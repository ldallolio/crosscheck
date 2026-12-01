// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "PotSynth.hpp"

#include <z3++.h>

#include <cstdlib>
#include <iostream>
#include <memory>
#include <set>
#include <vector>

#include "Z3Limits.hpp"

namespace crosscheck::cert {

namespace {

std::int64_t at(const Vec& v, std::size_t i) { return i < v.size() ? v[i] : 0; }

/// A potential of the template: a slot of the linear program, possibly with an assignment
/// substituted (`B[a/x]`).
struct Term {
  int slot = 0;
  bool sub = false;
  std::size_t x = 0;
  PExp a;
};

/// `w + max(0, B) <= max(0, A)` under `prem` (Lean `potLe`).
struct Ob {
  Assn prem;
  std::uint64_t w = 0;
  Term B, A;
};

/// The certificate with unknown potentials (slots) and obligations (indices into `obs`).
struct Skel {
  PNode::Kind kind = PNode::Skip;
  std::uint64_t w = 0;
  std::size_t x = 0;
  PExp a, g;
  std::vector<PExp> gs;
  Assn mid, pre, post;
  int sMid = -1, sA1 = -1, sA2 = -1, sAb = -1, sPot = -1, sPotAfter = -1;
  int ob1 = -1, ob2 = -1;
  Assn entP, entQ;  // Weaken: the assertions that entail `pre` and the postcondition
  Assn postQ;       // Weaken: the postcondition to entail
  Assn deadP;
  std::unique_ptr<Skel> c1, c2;
  std::shared_ptr<const PNode> plain;  // Dead: the program, unchecked
};

struct Builder {
  std::set<std::size_t> ghosts;
  std::vector<Ob> obs;
  int slots = 0;
  std::vector<std::pair<int, std::size_t>> zeroSv;  // slot, variable: coefficient 0
  std::string why;

  int slot() { return slots++; }
  int ob(Assn prem, std::uint64_t w, Term B, Term A) {
    obs.push_back(Ob{std::move(prem), w, std::move(B), std::move(A)});
    return static_cast<int>(obs.size()) - 1;
  }
  Assn filt(const Assn& p) const {
    Assn out;
    for (const Lin& e : p) {
      bool ghost = false;
      for (std::size_t j : ghosts) ghost = ghost || at(e.lv, j) != 0;
      if (!ghost) out.push_back(e);
    }
    return out;
  }
  void collectGhosts(const Node& n) {
    if ((n.kind == Node::While || n.kind == Node::WhileAnd) && n.j != kNoGhost) ghosts.insert(n.j);
    if (n.c1) collectGhosts(*n.c1);
    if (n.c2) collectGhosts(*n.c2);
  }
  std::unique_ptr<Skel> fail(const std::string& w) {
    if (why.empty()) why = w;
    return nullptr;
  }

  /// The program of a node as a certificate with potentials, unchecked (under a dead mark).
  std::shared_ptr<const PNode> plain(const Node& n) {
    PNode p;
    switch (n.kind) {
      case Node::Skip: p.kind = PNode::Skip; break;
      case Node::Assign: p.kind = PNode::Assign; p.w = n.w; p.x = n.x; p.a = n.a; break;
      case Node::Havoc: p.kind = PNode::Havoc; p.w = n.w; p.x = n.x; break;
      case Node::HavocC: p.kind = PNode::HavocC; p.w = n.w; p.x = n.x; p.gs = n.gs; break;
      case Node::Assume: p.kind = PNode::Assume; p.w = n.w; p.gs = n.gs; break;
      case Node::Seq: p.kind = PNode::Seq; p.mid = n.mid; break;
      case Node::Ite: p.kind = PNode::Ite; p.w = n.w; p.g = n.a; break;
      case Node::While: p.kind = PNode::While; p.w = n.w; p.g = n.a; break;
      case Node::WhileAnd: p.kind = PNode::WhileAnd; p.w = n.w; p.gs = n.gs; break;
      case Node::Weaken: p.kind = PNode::Weaken; p.pre = n.pre; p.post = n.post; break;
      case Node::Dead: p.kind = PNode::Dead; break;
      default: return nullptr;
    }
    if (n.kind == Node::Weaken || n.kind == Node::Dead) {
      if (!n.c1) return nullptr;
      return plain(*n.c1);  // the program of a weakening or a dead mark is its child's
    }
    if (n.c1) {
      p.c1 = plain(*n.c1);
      if (!p.c1) return nullptr;
    }
    if (n.c2) {
      p.c2 = plain(*n.c2);
      if (!p.c2) return nullptr;
    }
    return std::make_shared<const PNode>(std::move(p));
  }

  std::unique_ptr<Skel> conv(const Node& n, const Assn& P, int A, const Assn& Q, int B) {
    auto s = std::make_unique<Skel>();
    switch (n.kind) {
      case Node::Skip:
        s->kind = PNode::Skip;
        s->ob1 = ob(P, 0, Term{B}, Term{A});
        return s;
      case Node::Assign:
        s->kind = PNode::Assign; s->w = n.w; s->x = n.x; s->a = n.a;
        s->ob1 = ob(P, n.w, Term{B, true, n.x, n.a}, Term{A});
        return s;
      case Node::Havoc:
        s->kind = PNode::Havoc; s->w = n.w; s->x = n.x;
        zeroSv.push_back({B, n.x});
        s->ob1 = ob(P, n.w, Term{B}, Term{A});
        return s;
      case Node::HavocC:
        s->kind = PNode::HavocC; s->w = n.w; s->x = n.x; s->gs = n.gs;
        zeroSv.push_back({A, n.x});
        s->ob1 = ob(Q, n.w, Term{B}, Term{A});
        return s;
      case Node::Assume:
        s->kind = PNode::Assume; s->w = n.w; s->gs = n.gs;
        s->ob1 = ob(Q, n.w, Term{B}, Term{A});
        return s;
      case Node::Seq: {
        if (!n.c1 || !n.c2) return fail("internal: a sequence without its parts");
        s->kind = PNode::Seq;
        s->mid = filt(n.mid);
        s->sMid = slot();
        s->c1 = conv(*n.c1, P, A, s->mid, s->sMid);
        if (!s->c1) return nullptr;
        s->c2 = conv(*n.c2, s->mid, s->sMid, Q, B);
        if (!s->c2) return nullptr;
        return s;
      }
      case Node::Ite: {
        if (!n.c1 || !n.c2) return fail("internal: a conditional without its branches");
        s->kind = PNode::Ite; s->w = n.w; s->g = n.a;
        s->sA1 = slot(); s->sA2 = slot();
        Assn p1 = P, p2 = P;
        p1.insert(p1.begin(), toLin(n.a));
        p2.insert(p2.begin(), negLin(n.a));
        s->c1 = conv(*n.c1, p1, s->sA1, Q, B);
        if (!s->c1) return nullptr;
        s->c2 = conv(*n.c2, p2, s->sA2, Q, B);
        if (!s->c2) return nullptr;
        s->ob1 = ob(p1, n.w, Term{s->sA1}, Term{A});
        s->ob2 = ob(p2, n.w, Term{s->sA2}, Term{A});
        return s;
      }
      case Node::While:
      case Node::WhileAnd: {
        if (!n.c1) return fail("internal: a loop without its body");
        // weaken (P to the invariant) around the loop, whose precondition is its invariant
        const Assn inv = filt(n.inv);
        const int I = slot();
        s->kind = PNode::Weaken;
        s->pre = inv; s->post = Q; s->postQ = Q;
        s->sPot = I; s->sPotAfter = B;
        s->entP = P; s->entQ = Q;
        s->ob1 = ob(P, 0, Term{I}, Term{A});
        s->ob2 = ob(Q, 0, Term{B}, Term{B});
        auto l = std::make_unique<Skel>();
        l->w = n.w;
        l->sAb = slot();
        Assn bodyPre = inv;
        if (n.kind == Node::While) {
          l->kind = PNode::While; l->g = n.a;
          bodyPre.insert(bodyPre.begin(), toLin(n.a));
          Assn exitP = inv;
          exitP.insert(exitP.begin(), negLin(n.a));
          l->ob1 = ob(bodyPre, n.w, Term{l->sAb}, Term{I});
          l->ob2 = ob(exitP, n.w, Term{B}, Term{I});
        } else {
          l->kind = PNode::WhileAnd; l->gs = n.gs;
          Assn gl;
          for (const PExp& g : n.gs) gl.push_back(toLin(g));
          bodyPre.insert(bodyPre.begin(), gl.begin(), gl.end());
          l->ob1 = ob(bodyPre, n.w, Term{l->sAb}, Term{I});
          l->ob2 = ob(inv, n.w, Term{B}, Term{I});
        }
        l->c1 = conv(*n.c1, bodyPre, l->sAb, inv, I);
        if (!l->c1) return nullptr;
        s->c1 = std::move(l);
        return s;
      }
      case Node::Weaken: {
        if (!n.c1) return fail("internal: a weakening without its command");
        s->kind = PNode::Weaken;
        s->pre = filt(n.pre); s->post = filt(n.post); s->postQ = Q;
        s->sPot = slot(); s->sPotAfter = slot();
        s->entP = P; s->entQ = s->post;
        s->ob1 = ob(P, 0, Term{s->sPot}, Term{A});
        s->ob2 = ob(s->post, 0, Term{B}, Term{s->sPotAfter});
        s->c1 = conv(*n.c1, s->pre, s->sPot, s->post, s->sPotAfter);
        if (!s->c1) return nullptr;
        return s;
      }
      case Node::Dead: {
        if (!n.c1) return fail("internal: dead code without its command");
        s->kind = PNode::Dead;
        s->deadP = P;
        s->plain = plain(*n.c1);
        if (!s->plain) return fail("a node not yet in certificates with potentials (in dead code)");
        return s;
      }
      default: {
        static const char* names[] = {"skip", "assign", "havoc", "havocC", "seq", "ite", "iteEq", "while",
                                      "whileAnd", "whileLog", "whileGrow", "whileUp", "whileSz", "whileNe",
                                      "whileNeD", "whileOr", "whileCase", "assume", "weaken", "dead", "call"};
        return fail(std::string("node '") + names[n.kind] + "' not yet in certificates with potentials");
      }
    }
  }
};

Lin linOf(const std::vector<std::int64_t>& sv, const std::vector<std::int64_t>& lv, std::int64_t c) {
  Lin e{sv, lv, c};
  while (!e.sv.empty() && e.sv.back() == 0) e.sv.pop_back();
  while (!e.lv.empty() && e.lv.back() == 0) e.lv.pop_back();
  return e;
}

Pot applyTerm(const std::vector<Pot>& val, const Term& t) {
  const Pot& b = val[t.slot];
  return t.sub ? Pot{b.k, subst(b.e, t.x, t.a)} : b;
}

std::int64_t kDiff(std::uint64_t w, const Pot& B, const Pot& A) {
  return static_cast<std::int64_t>(w) + static_cast<std::int64_t>(B.k) - static_cast<std::int64_t>(A.k);
}
/// `B.e + (w + B.k - A.k) - A.e` and `(w + B.k - A.k) - A.e` (Lean `potGoal`, `potFloor`).
Lin goalOf(const Pot& B, std::uint64_t w, const Pot& A) {
  return Lin{vadd(B.e.sv, vsmul(-1, A.e.sv)), vadd(B.e.lv, vsmul(-1, A.e.lv)), B.e.c + kDiff(w, B, A) - A.e.c};
}
Lin floorOf(std::uint64_t w, const Pot& B, const Pot& A) {
  return Lin{vsmul(-1, A.e.sv), vsmul(-1, A.e.lv), kDiff(w, B, A) - A.e.c};
}

}  // namespace

std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why) {
  Builder b;
  b.collectGhosts(body);
  const int A0 = b.slot(), Bz = b.slot();
  const Assn P0 = b.filt(pre), Q0 = b.filt(post);
  std::unique_ptr<Skel> sk = b.conv(body, P0, A0, Q0, Bz);
  if (!sk) {
    if (why) *why = b.why;
    return std::nullopt;
  }
  // The dimensions: program and logical variables mentioned anywhere.
  std::size_t n = 0, m = 0;
  for (const Ob& o : b.obs) {
    for (const Lin& e : o.prem) n = std::max(n, e.sv.size()), m = std::max(m, e.lv.size());
    if (o.B.sub) n = std::max({n, o.B.a.sv.size(), o.B.x + 1});
  }
  for (std::size_t j : b.ghosts) m = std::max(m, j + 1);
  for (const auto& [s, x] : b.zeroSv) n = std::max(n, x + 1);

  std::vector<Pot> val(b.slots);
  try {
    z3::context ctx;
    z3::solver opt(ctx);
    z3::params prm(ctx);
    z3limits::apply(prm);
    opt.set(prm);
    // Each potential `k + max(0, sv.x + lv.gamma + c)`.
    struct SlotV { std::vector<z3::expr> sv, lv; z3::expr c, k; };
    // The old form first (`k = 0`, the first alternative of each test of `potLe`): a linear
    // program, much faster; the alternatives only if it has no solution.
    std::vector<z3::expr> simple;
    std::vector<SlotV> sl;
    for (int s = 0; s < b.slots; ++s) {
      SlotV v{{}, {}, ctx.int_const(("c" + std::to_string(s)).c_str()), ctx.int_const(("k" + std::to_string(s)).c_str())};
      opt.add(v.k >= 0);
      simple.push_back(v.k == 0);
      for (std::size_t i = 0; i < n; ++i)
        v.sv.push_back(ctx.int_const(("s" + std::to_string(s) + "_" + std::to_string(i)).c_str()));
      for (std::size_t i = 0; i < m; ++i) {
        v.lv.push_back(ctx.int_const(("l" + std::to_string(s) + "_" + std::to_string(i)).c_str()));
        if (b.ghosts.count(i)) opt.add(v.lv.back() == 0);
      }
      sl.push_back(std::move(v));
    }
    for (std::size_t i = 0; i < n; ++i) opt.add(sl[Bz].sv[i] == 0);
    for (std::size_t i = 0; i < m; ++i) opt.add(sl[Bz].lv[i] == 0);
    opt.add(sl[Bz].c == 0);
    opt.add(sl[Bz].k == 0);
    for (const auto& [s, x] : b.zeroSv) opt.add(sl[s].sv[x] == 0);
    auto I = [&](std::int64_t k) { return ctx.int_val(static_cast<int64_t>(k)); };
    // The coefficient of variable i (program: part 0, logical: part 1) of a term, and its constant.
    auto coef = [&](const Term& t, int part, std::size_t i) -> z3::expr {
      const SlotV& v = sl[t.slot];
      z3::expr base = part == 0 ? v.sv[i] : v.lv[i];
      if (!t.sub || part == 1) return base;
      // B[a/x]: sv' = sv + sv[x] * (a.sv - e_x)
      std::int64_t d = at(t.a.sv, i) - (i == t.x ? 1 : 0);
      return d == 0 ? base : base + v.sv[t.x] * I(d);
    };
    auto cst = [&](const Term& t) -> z3::expr {
      const SlotV& v = sl[t.slot];
      return t.sub && t.a.c != 0 ? v.c + v.sv[t.x] * I(t.a.c) : v.c;
    };
    unsigned fresh = 0;
    int curOb = -1;
    std::vector<std::pair<int, z3::expr>> tagged;  // the obligations' constraints (debugging)
    auto addC = [&](const z3::expr& e) {
      opt.add(e);
      tagged.push_back({curOb, e});
    };
    // Farkas conditions of `goal <= 0` under `prem`, when `on` holds.
    auto farkasCons = [&](const Assn& prem, const std::function<z3::expr(int, std::size_t)>& goalCoef,
                          const z3::expr& goalConst, const z3::expr& on) {
      std::vector<z3::expr> lam;
      for (std::size_t k = 0; k < prem.size(); ++k) {
        lam.push_back(ctx.real_const(("m" + std::to_string(fresh++)).c_str()));
        addC(lam.back() >= 0);
      }
      for (int part = 0; part < 2; ++part)
        for (std::size_t i = 0; i < (part == 0 ? n : m); ++i) {
          z3::expr sum = ctx.real_val(0);
          for (std::size_t k = 0; k < prem.size(); ++k) {
            std::int64_t c = at(part == 0 ? prem[k].sv : prem[k].lv, i);
            if (c != 0) sum = sum + lam[k] * ctx.real_val(static_cast<int64_t>(c));
          }
          addC(z3::implies(on, z3::to_real(goalCoef(part, i)) == sum));
        }
      z3::expr q = ctx.real_val(0);
      for (std::size_t k = 0; k < prem.size(); ++k)
        if (prem[k].c != 0) q = q + lam[k] * ctx.real_val(static_cast<int64_t>(prem[k].c));
      addC(z3::implies(on, z3::to_real(goalConst) - q <= 0));
    };
    for (const Ob& o : b.obs) {
      curOb = static_cast<int>(&o - b.obs.data());
      const z3::expr kd = I(static_cast<std::int64_t>(o.w)) + sl[o.B.slot].k - sl[o.A.slot].k;
      // B.e + (w + B.k - A.k) - A.e <= 0, or B.e <= 0
      z3::expr negB = ctx.bool_const(("negb" + std::to_string(curOb)).c_str());
      farkasCons(o.prem, [&](int part, std::size_t i) { return coef(o.B, part, i) - coef(o.A, part, i); },
                 cst(o.B) + kd - cst(o.A), !negB);
      farkasCons(o.prem, [&](int part, std::size_t i) { return coef(o.B, part, i); }, cst(o.B), negB);
      // w + B.k <= A.k, or (w + B.k - A.k) - A.e <= 0
      z3::expr byK = ctx.bool_const(("byk" + std::to_string(curOb)).c_str());
      simple.push_back(!negB);
      simple.push_back(o.w == 0 ? byK : !byK);
      addC(z3::implies(byK, kd <= 0));
      farkasCons(o.prem, [&](int part, std::size_t i) { return -coef(o.A, part, i); }, kd - cst(o.A), !byK);
    }
    // Objective: the entry potential with the smallest coefficients, then the smallest constant.
    z3::expr size = I(0);
    for (std::size_t i = 0; i < n + m; ++i) {
      const z3::expr& v = i < n ? sl[A0].sv[i] : sl[A0].lv[i - n];
      z3::expr a = ctx.int_const(("abs" + std::to_string(i)).c_str());
      opt.add(a >= v && a >= -v);
      size = size + a;
    }
    // One objective, the coefficients first: W * size + k + max(0, c) (the bound where the
    // variables are 0).
    const std::int64_t W = std::int64_t(1) << 24, cLow = 0;
    z3::expr cPos = ctx.int_const("cpos");
    opt.add(cPos >= 0 && cPos >= sl[A0].c);
    const z3::expr obj = size * I(W) + sl[A0].k + cPos;
    if (std::getenv("CROSSCHECK_POT_DEBUG")) {
      auto term = [](const Term& t) {
        return "A" + std::to_string(t.slot) + (t.sub ? "[x" + std::to_string(t.x) + ":=..]" : "");
      };
      for (std::size_t k = 0; k < b.obs.size(); ++k) {
        const Ob& o = b.obs[k];
        std::cerr << "ob" << k << ": " << o.w << " + " << term(o.B) << " <= " << term(o.A) << " under";
        for (const Lin& e : o.prem) std::cerr << " [" << linString(e, {}) << " <= 0]";
        std::cerr << "\n";
      }
    }
    auto objOf = [&](const z3::model& md) -> std::optional<std::int64_t> {
      int64_t v;
      if (!md.eval(obj, true).is_numeral_i64(v)) return std::nullopt;
      return v;
    };
    // A feasible solution, then a binary search on the objective (each call within the
    // solver's work limit; the best model found is kept).
    auto search = [&]() -> std::optional<z3::model> {
      if (z3limits::check(opt) != z3::sat) return std::nullopt;
      z3::model md = opt.get_model();
      std::optional<std::int64_t> hi = objOf(md);
      std::int64_t lo = cLow;
      for (int it = 0; hi && lo < *hi && it < 40; ++it) {
        const std::int64_t mid = lo + (*hi - lo) / 2;
        opt.push();
        opt.add(obj <= I(mid));
        if (z3limits::check(opt) == z3::sat) {
          md = opt.get_model();
          hi = objOf(md);
        } else {
          lo = mid + 1;  // unsat, or the solver gave up below `mid`: search above it
        }
        opt.pop();
      }
      return md;
    };
    opt.push();
    for (const z3::expr& e : simple) opt.add(e);
    std::optional<z3::model> found = search();
    opt.pop();
    if (!found) found = search();
    if (!found) {
      if (std::getenv("CROSSCHECK_POT_DEBUG")) {
        std::cerr << "potentials: " << "no solution" << "\n";
        // an infeasible subset of the obligations
        z3::solver sv(ctx);
        for (int s2 = 0; s2 < b.slots; ++s2) {
          for (std::size_t i = 0; i < m; ++i)
            if (b.ghosts.count(i)) sv.add(sl[s2].lv[i] == 0);
        }
        for (int s2 = 0; s2 < b.slots; ++s2) sv.add(sl[s2].k >= 0);
        sv.add(sl[Bz].k == 0);
        for (std::size_t i = 0; i < n; ++i) sv.add(sl[Bz].sv[i] == 0);
        for (std::size_t i = 0; i < m; ++i) sv.add(sl[Bz].lv[i] == 0);
        sv.add(sl[Bz].c == 0);
        for (const auto& [s2, x] : b.zeroSv) sv.add(sl[s2].sv[x] == 0);
        z3::expr_vector lits(ctx);
        for (std::size_t k = 0; k < b.obs.size(); ++k) lits.push_back(ctx.bool_const(("ob" + std::to_string(k)).c_str()));
        for (const auto& [k, e] : tagged) sv.add(z3::implies(lits[k], e));
        if (sv.check(lits) == z3::unsat) {
          z3::expr_vector core = sv.unsat_core();
          std::vector<z3::expr> keep;
          for (unsigned i = 0; i < core.size(); ++i) keep.push_back(core[i]);
          for (std::size_t i = 0; i < keep.size();) {
            z3::expr_vector without(ctx);
            for (std::size_t k = 0; k < keep.size(); ++k)
              if (k != i) without.push_back(keep[k]);
            if (sv.check(without) == z3::unsat) keep.erase(keep.begin() + static_cast<long>(i));
            else ++i;
          }
          std::cerr << "infeasible:";
          for (const z3::expr& e : keep) std::cerr << " " << e;
          std::cerr << "\n";
        } else {
          std::cerr << "feasible without the objective\n";
        }
      }
      if (why) *why = "no potentials satisfy the rules (or the solver gave up)";
      return std::nullopt;
    }
    z3::model mdl = *found;
    auto num = [&](const z3::expr& e) -> std::optional<std::int64_t> {
      z3::expr v = mdl.eval(e, true);
      int64_t k;
      if (!v.is_numeral_i64(k)) return std::nullopt;
      return k;
    };
    for (int s = 0; s < b.slots; ++s) {
      std::vector<std::int64_t> sv, lv;
      for (const z3::expr& e : sl[s].sv) {
        auto k = num(e);
        if (!k) { if (why) *why = "a potential coefficient out of range"; return std::nullopt; }
        sv.push_back(*k);
      }
      for (const z3::expr& e : sl[s].lv) {
        auto k = num(e);
        if (!k) { if (why) *why = "a potential coefficient out of range"; return std::nullopt; }
        lv.push_back(*k);
      }
      auto c = num(sl[s].c), k = num(sl[s].k);
      if (!c || !k || *k < 0) { if (why) *why = "a potential constant out of range"; return std::nullopt; }
      val[s] = Pot{static_cast<std::uint64_t>(*k), linOf(sv, lv, *c)};
    }
  } catch (const z3::exception& e) {
    if (why) *why = std::string("solver error: ") + e.msg();
    return std::nullopt;
  }

  // The certificate: the potentials found, and the Farkas certificates of every obligation.
  std::string err;
  auto potCert = [&](int k) -> PotCert {
    PotCert pc;
    if (k < 0) return pc;
    const Ob& o = b.obs[k];
    const Pot Bv = applyTerm(val, o.B), Av = applyTerm(val, o.A);
    if (auto f = farkas(o.prem, goalOf(Bv, o.w, Av))) pc.le = *f;
    else if (auto g = farkas(o.prem, Bv.e)) pc.le = *g;
    else if (err.empty()) err = "a potential inequality without a Farkas certificate";
    if (kDiff(o.w, Bv, Av) > 0) {
      if (auto f = farkas(o.prem, floorOf(o.w, Bv, Av))) pc.floor = *f;
      else if (err.empty()) err = "a potential lower bound without a Farkas certificate";
    }
    return pc;
  };
  std::function<std::shared_ptr<const PNode>(const Skel&)> inst = [&](const Skel& s) -> std::shared_ptr<const PNode> {
    PNode p;
    p.kind = s.kind; p.w = s.w; p.x = s.x; p.a = s.a; p.g = s.g; p.gs = s.gs;
    switch (s.kind) {
      case PNode::Skip: case PNode::Assign: case PNode::Havoc: case PNode::HavocC: case PNode::Assume:
        p.cert = potCert(s.ob1);
        break;
      case PNode::Seq:
        p.mid = s.mid; p.midPot = val[s.sMid];
        p.c1 = inst(*s.c1); p.c2 = inst(*s.c2);
        break;
      case PNode::Ite:
        p.A1 = val[s.sA1]; p.A2 = val[s.sA2];
        p.cert = potCert(s.ob1); p.cert2 = potCert(s.ob2);
        p.c1 = inst(*s.c1); p.c2 = inst(*s.c2);
        break;
      case PNode::While: case PNode::WhileAnd:
        p.Ab = val[s.sAb];
        p.cert = potCert(s.ob1); p.cert2 = potCert(s.ob2);
        p.c1 = inst(*s.c1);
        break;
      case PNode::Weaken:
        p.pre = s.pre; p.post = s.post; p.pot = val[s.sPot]; p.potAfter = val[s.sPotAfter];
        for (const Lin& e : s.pre) {
          if (auto f = farkas(s.entP, e)) p.certsPre.push_back(*f);
          else if (err.empty()) err = "a weakening of the precondition without a Farkas certificate";
        }
        for (const Lin& e : s.postQ) {
          if (auto f = farkas(s.entQ, e)) p.certsPost.push_back(*f);
          else if (err.empty()) err = "a weakening of the postcondition without a Farkas certificate";
        }
        p.cert = potCert(s.ob1); p.cert2 = potCert(s.ob2);
        p.c1 = inst(*s.c1);
        break;
      case PNode::Dead: {
        if (auto f = farkas(s.deadP, Lin{{}, {}, 1})) p.deadCert = *f;
        else if (err.empty()) err = "dead code not shown dead";
        p.c1 = s.plain;
        break;
      }
    }
    return std::make_shared<const PNode>(std::move(p));
  };
  std::shared_ptr<const PNode> prog = inst(*sk);
  if (!err.empty()) {
    if (why) *why = err;
    return std::nullopt;
  }
  return PotResult{*prog, val[A0]};
}

}  // namespace crosscheck::cert
