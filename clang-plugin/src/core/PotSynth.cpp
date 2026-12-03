// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "PotSynth.hpp"

#include <z3++.h>

#include <algorithm>
#include <functional>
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
  std::size_t f = 0;  // Call
  bool hasNe = false, sT = true;  // IteEq
  std::vector<int> obExit;  // WhileAnd: one per test
  Assn entP, entQ;  // Weaken: the assertions that entail `pre` and the postcondition
  Assn postQ;       // Weaken: the postcondition to entail
  Assn deadP;
  std::unique_ptr<Skel> c1, c2;
  std::shared_ptr<const PNode> plain;  // Dead: the program, unchecked
};

struct Builder {
  std::vector<std::optional<std::uint64_t>> contracts;
  std::set<std::size_t> calls;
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
      case Node::Call:
        if (n.f >= contracts.size() || !contracts[n.f] || !n.inst.empty()) return nullptr;
        calls.insert(n.f);
        p.kind = PNode::Call; p.w = n.w; p.f = n.f;
        break;
      case Node::IteEq: p.kind = PNode::IteEq; p.w = n.w; p.g = n.a; break;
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
      case Node::Call:
        if (n.f >= contracts.size() || !contracts[n.f] || !n.inst.empty())
          return fail("a call of a function without a constant contract");
        if (P != Q) return fail("a call that changes what is known of the variables");
        calls.insert(n.f);
        s->kind = PNode::Call; s->w = n.w; s->f = n.f;
        s->ob1 = ob(P, n.w + *contracts[n.f], Term{B}, Term{A});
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
      case Node::IteEq: {
        if (!n.c1 || !n.c2) return fail("internal: a conditional without its branches");
        s->kind = PNode::IteEq; s->w = n.w; s->g = n.a;
        s->hasNe = n.hasNe; s->sT = n.sT; s->entP = P;
        s->sA1 = slot(); s->sA2 = slot();
        Assn p1 = P, p2 = P;
        p1.insert(p1.begin(), toLin(n.a));
        p1.insert(p1.begin(), nonnegLin(n.a));
        if (n.hasNe) p2.insert(p2.begin(), n.sT ? neLin(n.a) : neNegLin(n.a));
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
          for (const PExp& g : n.gs) {
            Assn exitP = inv;
            exitP.insert(exitP.begin(), negLin(g));
            l->obExit.push_back(ob(exitP, n.w, Term{B}, Term{I}));
          }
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
  Pot b = val[t.slot];
  if (t.sub) {
    for (Lin& e : b.es) e = subst(e, t.x, t.a);
    for (Pot& h : b.hi)
      for (Lin& e : h.es) e = subst(e, t.x, t.a);
  }
  return b;
}

/// The sublists of `T` terms as bit masks, in the order of Lean `subs`.
std::vector<unsigned> sublists(std::size_t T) {
  std::vector<unsigned> r{0};
  for (std::size_t i = T; i-- > 0;) {
    const std::size_t n = r.size();
    for (std::size_t j = 0; j < n; ++j) r.push_back(r[j] | (1u << i));
  }
  return r;
}

/// `sum_S B + (w + B.k - A.k) - sum_M A` (Lean `potGoal`, scale 1, weights 0 or 1).
Lin goalOf(const Pot& B, unsigned S, std::uint64_t w, const Pot& A, unsigned M) {
  Lin g;
  g.c = static_cast<std::int64_t>(w) + static_cast<std::int64_t>(B.k) - static_cast<std::int64_t>(A.k);
  auto add = [&](const Lin& e, std::int64_t k) {
    g = Lin{vadd(g.sv, vsmul(k, e.sv)), vadd(g.lv, vsmul(k, e.lv)), g.c + k * e.c};
  };
  for (std::size_t i = 0; i < B.es.size(); ++i)
    if (S >> i & 1) add(B.es[i], 1);
  for (std::size_t i = 0; i < A.es.size(); ++i)
    if (M >> i & 1) add(A.es[i], -1);
  return g;
}

/// Solver work (Z3 resource units) of one query, of one function, and of each of the two stages
/// that improve a solution found (on TPDB with Z3 5.1: a few seconds for most). The clock is only an emergency stop, far
/// above, so that a slow or busy machine gives the same answer.
constexpr unsigned kClockMs = 120000;
std::uint64_t& clockStops() {
  static thread_local std::uint64_t n = 0;
  return n;
}

constexpr std::uint64_t kQueryWork = 150000000, kFunctionWork = 160000000, kImproveWork = 1000000;
constexpr std::uint64_t kProductWork = 80000000;  ///< of the search with multipliers (on TPDB successes need at most 72 million)
constexpr std::size_t kSmall = 60;  ///< obligations up to which these limits hold as they are
/// Less for a larger program: each unit costs more time there.
std::uint64_t scaled(std::uint64_t work, std::size_t obligations) {
  const std::uint64_t n = std::max(kSmall, obligations);
  return work * kSmall / n * kSmall / n;
}

/// The potentials with `T` terms each, by one mixed linear program over the Farkas conditions
/// of every `potLe`; `fixed`: each sublist matched with the same terms (a linear program),
/// else the solver chooses the terms.
std::optional<std::vector<Pot>> solve(const Builder& b, int A0, int Bz, std::size_t n, std::size_t m,
                                      std::size_t T, bool fixed, std::uint64_t& work, std::string* why) {
  const unsigned all = (1u << T) - 1;
  z3::context ctx;
  z3::solver opt(ctx);
  z3::params prm(ctx);
  z3limits::apply(prm);
  // Z3's older simplex: on these programs several times faster than the default.
  prm.set("arith.solver", 2u);
  opt.set(prm);
  // The work of each query, in the solver's own units (the same on every machine): at most
  // what is left of the function's budget.
  auto check = [&]() -> z3::check_result {
    const unsigned lim = static_cast<unsigned>(
        std::min<std::uint64_t>(work, scaled(kQueryWork, b.obs.size())));
    if (lim == 0) return z3::unknown;
    z3::params p(ctx);
    p.set("rlimit", lim);
    p.set("timeout", kClockMs);
    opt.set(p);
    const std::uint64_t before = z3limits::used(opt);
    const z3::check_result r = z3limits::check(opt);
    if (r == z3::unknown && z3limits::used(opt) - before < lim) clockStops() += 1;
    const std::uint64_t used = z3limits::used(opt) - before;
    work -= std::min(work, std::max<std::uint64_t>(used, 1));
    return r;
  };
  struct TermV { std::vector<z3::expr> sv, lv; z3::expr c; };
  struct SlotV { std::vector<TermV> t; z3::expr k; };
  std::vector<SlotV> sl;
  auto iv = [&](const std::string& s) { return ctx.int_const(s.c_str()); };
  auto I = [&](std::int64_t k) { return ctx.int_val(static_cast<int64_t>(k)); };
  // A potential bounded below by one step only (`w + B <= A`) is taken equal to what the step
  // needs: `w` more than `B`, the assignment substituted. The others are unknowns.
  std::vector<int> uses(b.slots, 0), def(b.slots, -1);
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (o.A.sub) return std::nullopt;
    if (++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot) def[o.A.slot] = static_cast<int>(k);
    else def[o.A.slot] = -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  for (int s = 0; s < b.slots; ++s) {  // no cycle of definitions
    std::set<int> seen;
    for (int t = s; def[t] >= 0; t = b.obs[def[t]].B.slot)
      if (!seen.insert(t).second) { def[t] = -1; break; }
  }
  for (int s = 0; s < b.slots; ++s) {
    SlotV v{{}, iv("k" + std::to_string(s))};
    if (def[s] < 0) opt.add(v.k >= 0);
    for (std::size_t q = 0; q < T; ++q) {
      const std::string id = std::to_string(s) + "_" + std::to_string(q);
      TermV t{{}, {}, iv("c" + id)};
      for (std::size_t i = 0; i < n; ++i) t.sv.push_back(iv("s" + id + "_" + std::to_string(i)));
      for (std::size_t i = 0; i < m; ++i) {
        t.lv.push_back(iv("l" + id + "_" + std::to_string(i)));
        if (def[s] < 0 && b.ghosts.count(i)) opt.add(t.lv.back() == 0);
      }
      if (s == Bz) {
        for (const z3::expr& e : t.sv) opt.add(e == 0);
        for (const z3::expr& e : t.lv) opt.add(e == 0);
        opt.add(t.c == 0);
      }
      v.t.push_back(std::move(t));
    }
    if (s == Bz) opt.add(v.k == 0);
    sl.push_back(std::move(v));
  }
  // The coefficient of variable i (program: part 0, logical: part 1) of a term, its constant.
  auto coef = [&](const Term& t, std::size_t q, int part, std::size_t i) -> z3::expr {
    const TermV& v = sl[t.slot].t[q];
    z3::expr base = part == 0 ? v.sv[i] : v.lv[i];
    if (!t.sub || part == 1) return base;
    const std::int64_t d = at(t.a.sv, i) - (i == t.x ? 1 : 0);
    return d == 0 ? base : base + v.sv[t.x] * I(d);
  };
  auto cst = [&](const Term& t, std::size_t q) -> z3::expr {
    const TermV& v = sl[t.slot].t[q];
    return t.sub && t.a.c != 0 ? v.c + v.sv[t.x] * I(t.a.c) : v.c;
  };
  // The defined potentials, as expressions of the others.
  std::vector<bool> done(b.slots, false);
  std::function<void(int)> expand = [&](int s) {
    if (def[s] < 0 || done[s]) return;
    done[s] = true;
    const Ob& o = b.obs[def[s]];
    expand(o.B.slot);
    sl[s].k = sl[o.B.slot].k + I(static_cast<std::int64_t>(o.w));
    for (std::size_t q = 0; q < T; ++q) {
      std::vector<z3::expr> sv, lv;
      for (std::size_t i = 0; i < n; ++i) sv.push_back(coef(o.B, q, 0, i).simplify());
      for (std::size_t i = 0; i < m; ++i) lv.push_back(coef(o.B, q, 1, i).simplify());
      z3::expr c = cst(o.B, q).simplify();
      sl[s].t[q].sv = std::move(sv);
      sl[s].t[q].lv = std::move(lv);
      sl[s].t[q].c = c;
    }
  };
  for (int s = 0; s < b.slots; ++s) expand(s);
  for (const auto& [s, x] : b.zeroSv)
    for (std::size_t q = 0; q < T; ++q) opt.add(sl[s].t[q].sv[x] == 0);
  std::vector<z3::expr> choices;  // which terms of the larger potential each sublist uses
  unsigned fresh = 0;
  auto farkasCons = [&](const Ob& o, unsigned S, unsigned M, const z3::expr& on) {
    std::vector<z3::expr> lam;
    for (std::size_t k = 0; k < o.prem.size(); ++k) {
      lam.push_back(ctx.real_const(("m" + std::to_string(fresh++)).c_str()));
      opt.add(lam.back() >= 0);
    }
    for (int part = 0; part < 2; ++part)
      for (std::size_t i = 0; i < (part == 0 ? n : m); ++i) {
        z3::expr g = I(0), sum = ctx.real_val(0);
        for (std::size_t q = 0; q < T; ++q) {
          if (S >> q & 1) g = g + coef(o.B, q, part, i);
          if (M >> q & 1) g = g - coef(o.A, q, part, i);
        }
        for (std::size_t k = 0; k < o.prem.size(); ++k) {
          const std::int64_t c = at(part == 0 ? o.prem[k].sv : o.prem[k].lv, i);
          if (c != 0) sum = sum + lam[k] * ctx.real_val(static_cast<int64_t>(c));
        }
        opt.add(z3::implies(on, z3::to_real(g) == sum));
      }
    z3::expr g = I(static_cast<std::int64_t>(o.w)) + sl[o.B.slot].k - sl[o.A.slot].k, r = ctx.real_val(0);
    for (std::size_t q = 0; q < T; ++q) {
      if (S >> q & 1) g = g + cst(o.B, q);
      if (M >> q & 1) g = g - cst(o.A, q);
    }
    for (std::size_t k = 0; k < o.prem.size(); ++k)
      if (o.prem[k].c != 0) r = r + lam[k] * ctx.real_val(static_cast<int64_t>(o.prem[k].c));
    opt.add(z3::implies(on, z3::to_real(g) <= r));
  };
  for (std::size_t k = 0; k < b.obs.size(); ++k)
    for (unsigned S = 0; S <= all; ++S) {
      const Ob& o = b.obs[k];
      if (def[o.A.slot] == static_cast<int>(k) || (!o.B.sub && o.A.slot == o.B.slot && o.w == 0)) continue;
      if (fixed) {
        farkasCons(o, S, T == 1 && S == 0 && o.w > 0 ? 1u : S, ctx.bool_val(true));
        continue;
      }
      if (T == 1) {
        z3::expr on = ctx.bool_const(("u" + std::to_string(k) + "_" + std::to_string(S)).c_str());
        choices.push_back(on);
        farkasCons(o, S, 1, on);
        farkasCons(o, S, 0, !on);
        continue;
      }
      z3::expr_vector any(ctx);
      for (unsigned M = 0; M <= all; ++M) {
        // Not the other term alone: the same potentials with the two terms exchanged.
        if (T == 2 && (S == 1 || S == 2) && M == (all ^ S)) continue;
        z3::expr on = ctx.bool_const(("u" + std::to_string(k) + "_" + std::to_string(S) + "_" + std::to_string(M)).c_str());
        any.push_back(on);
        choices.push_back(on);
        farkasCons(o, S, M, on);
      }
      opt.add(z3::mk_or(any));
    }
  // The coefficients of the entry potential first, then its constants `k + max(0, c)`.
  z3::expr size = I(0), cons = sl[A0].k;
  for (std::size_t q = 0; q < T; ++q) {
    const TermV& t = sl[A0].t[q];
    for (std::size_t i = 0; i < n + m; ++i) {
      const z3::expr& v = i < n ? t.sv[i] : t.lv[i - n];
      z3::expr a = iv("abs" + std::to_string(q) + "_" + std::to_string(i));
      opt.add(a >= v && a >= -v);
      size = size + a;
    }
    z3::expr cp = iv("cpos" + std::to_string(q));
    opt.add(cp >= 0 && cp >= t.c);
    cons = cons + cp;
  }
  auto num = [](const z3::model& md, const z3::expr& e) -> std::optional<std::int64_t> {
    int64_t k;
    if (!md.eval(e, true).is_numeral_i64(k)) return std::nullopt;
    return k;
  };
  // A feasible solution, then a binary search on each goal (each call within the solver's
  // work limit; the best model found is kept).
  if (check() != z3::sat) return std::nullopt;
  z3::model md = opt.get_model();
  // Smaller coefficients with other choices, while the budget allows; then the choices of the
  // best solution are kept: what is left is linear, and quick to improve.
  const std::uint64_t left = work;
  work = std::min(work, kImproveWork);
  if (!choices.empty())
    for (std::optional<std::int64_t> hi = num(md, size); hi && *hi > 1;) {
      opt.push();
      opt.add(size <= I(*hi * 3 / 4));
      const bool sat = check() == z3::sat;
      if (sat) md = opt.get_model();
      opt.pop();
      if (!sat) break;
      hi = num(md, size);
    }
  work = std::max<std::uint64_t>(std::min(left, kImproveWork), 1);
  for (const z3::expr& c : choices) opt.add(md.eval(c, true).is_true() ? c : !c);
  for (const z3::expr& goal : {size, cons}) {
    std::optional<std::int64_t> hi = num(md, goal);
    std::int64_t lo = 0;
    for (int it = 0; hi && lo < *hi && it < 40; ++it) {
      const std::int64_t mid = lo + (*hi - lo) / 2;
      opt.push();
      opt.add(goal <= I(mid));
      const bool sat = check() == z3::sat;
      if (sat) {
        md = opt.get_model();
        hi = num(md, goal);
      }
      opt.pop();
      if (!sat) lo = mid + 1;  // none, or the solver gave up below `mid`: search above it
    }
    if (hi) opt.add(goal <= I(*hi));
  }
  std::vector<Pot> val(b.slots);
  for (int s = 0; s < b.slots; ++s) {
    std::optional<std::int64_t> k = num(md, sl[s].k);
    if (!k || *k < 0) { if (why) *why = "a potential out of range"; return std::nullopt; }
    val[s].k = static_cast<std::uint64_t>(*k);
    for (const TermV& t : sl[s].t) {
      std::vector<std::int64_t> sv, lv;
      std::optional<std::int64_t> c = num(md, t.c);
      bool ok = c.has_value();
      for (const auto& [from, to] : {std::pair{&t.sv, &sv}, std::pair{&t.lv, &lv}})
        for (const z3::expr& e : *from) {
          std::optional<std::int64_t> v = num(md, e);
          ok = ok && v;
          to->push_back(v.value_or(0));
        }
      if (!ok) { if (why) *why = "a potential out of range"; return std::nullopt; }
      val[s].es.push_back(linOf(sv, lv, *c));
    }
  }
  return val;
}

/// Potentials with multipliers (Lean `QPot`): the logical variables `0 .. R-1`, constant during
/// a run, each multiply a potential of one term; the base has one term too. At a branch or loop
/// the multiplied parts may give a constant number of times their multiplier to the base
/// (`d`, Lean `qLe`), so that an iteration of an outer loop pays for a whole inner loop.
struct QSolution {
  std::vector<Pot> val;
  std::vector<std::vector<std::uint64_t>> d;  // per obligation
};
std::optional<QSolution> solveQ(const Builder& b, int A0, int Bz, std::size_t n, std::size_t m, std::size_t R,
                                std::uint64_t& work) {
  const std::size_t C = R + 1;  // component 0: the base
  z3::context ctx;
  z3::solver opt(ctx);
  z3::params prm(ctx);
  prm.set("arith.solver", 2u);
  opt.set(prm);
  auto check = [&]() -> z3::check_result {
    const unsigned lim = static_cast<unsigned>(
        std::min<std::uint64_t>(work, scaled(kQueryWork, b.obs.size())));
    if (lim == 0) return z3::unknown;
    z3::params p(ctx);
    p.set("rlimit", lim);
    p.set("timeout", kClockMs);
    opt.set(p);
    const std::uint64_t before = z3limits::used(opt);
    const z3::check_result r = z3limits::check(opt);
    const std::uint64_t used = z3limits::used(opt) - before;
    if (r == z3::unknown && used < lim) clockStops() += 1;
    work -= std::min(work, std::max<std::uint64_t>(used, 1));
    return r;
  };
  struct TermV { std::vector<z3::expr> sv, lv; z3::expr c, k; };
  std::vector<std::vector<TermV>> sl;  // slot, component
  auto iv = [&](const std::string& s) { return ctx.int_const(s.c_str()); };
  auto I = [&](std::int64_t k) { return ctx.int_val(static_cast<int64_t>(k)); };
  std::vector<int> uses(b.slots, 0), def(b.slots, -1);
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (o.A.sub) return std::nullopt;
    def[o.A.slot] = ++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot ? static_cast<int>(k) : -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  for (int s = 0; s < b.slots; ++s) {
    std::set<int> seen;
    for (int t = s; def[t] >= 0; t = b.obs[def[t]].B.slot)
      if (!seen.insert(t).second) { def[t] = -1; break; }
  }
  for (int s = 0; s < b.slots; ++s) {
    std::vector<TermV> comps;
    for (std::size_t q = 0; q < C; ++q) {
      const std::string id = std::to_string(s) + "_" + std::to_string(q);
      TermV t{{}, {}, iv("c" + id), iv("k" + id)};
      for (std::size_t i = 0; i < n; ++i) t.sv.push_back(iv("s" + id + "_" + std::to_string(i)));
      for (std::size_t i = 0; i < m; ++i) {
        t.lv.push_back(iv("l" + id + "_" + std::to_string(i)));
        if (def[s] < 0 && b.ghosts.count(i)) opt.add(t.lv.back() == 0);
      }
      if (def[s] < 0) opt.add(t.k >= 0);
      if (s == Bz) {
        for (const z3::expr& e : t.sv) opt.add(e == 0);
        for (const z3::expr& e : t.lv) opt.add(e == 0);
        opt.add(t.c == 0 && t.k == 0);
      }
      comps.push_back(std::move(t));
    }
    sl.push_back(std::move(comps));
  }
  auto coef = [&](const Term& t, std::size_t q, int part, std::size_t i) -> z3::expr {
    const TermV& v = sl[t.slot][q];
    z3::expr base = part == 0 ? v.sv[i] : v.lv[i];
    if (!t.sub || part == 1) return base;
    const std::int64_t d = at(t.a.sv, i) - (i == t.x ? 1 : 0);
    return d == 0 ? base : base + v.sv[t.x] * I(d);
  };
  auto cst = [&](const Term& t, std::size_t q) -> z3::expr {
    const TermV& v = sl[t.slot][q];
    return t.sub && t.a.c != 0 ? v.c + v.sv[t.x] * I(t.a.c) : v.c;
  };
  std::vector<bool> done(b.slots, false);
  std::function<void(int)> expand = [&](int s) {
    if (def[s] < 0 || done[s]) return;
    done[s] = true;
    const Ob& o = b.obs[def[s]];
    expand(o.B.slot);
    for (std::size_t q = 0; q < C; ++q) {
      TermV t = sl[s][q];
      t.k = q == 0 ? sl[o.B.slot][q].k + I(static_cast<std::int64_t>(o.w)) : sl[o.B.slot][q].k;
      for (std::size_t i = 0; i < n; ++i) t.sv[i] = coef(o.B, q, 0, i).simplify();
      for (std::size_t i = 0; i < m; ++i) t.lv[i] = coef(o.B, q, 1, i).simplify();
      t.c = cst(o.B, q).simplify();
      sl[s][q] = t;
    }
  };
  for (int s = 0; s < b.slots; ++s) expand(s);
  for (const auto& [s, x] : b.zeroSv)
    for (std::size_t q = 0; q < C; ++q) opt.add(sl[s][q].sv[x] == 0);
  unsigned fresh = 0;
  std::vector<z3::expr> choices;
  // `[S] B + w + B.k - A.k - [M] A - [D] sum d_j gamma_j <= 0` in component q, when `on`;
  // `extra`: the multiplier is at least 1.
  auto farkasCons = [&](const Ob& o, std::size_t q, bool S, bool M, const z3::expr& w,
                        const std::vector<z3::expr>* d, const z3::expr& on) {
    Assn prem = o.prem;
    if (q > 0) {
      Lin e;
      e.lv.assign(q, 0);
      e.lv[q - 1] = -1;
      e.c = 1;
      prem.insert(prem.begin(), e);
    }
    std::vector<z3::expr> lam;
    for (std::size_t k = 0; k < prem.size(); ++k) {
      lam.push_back(ctx.real_const(("m" + std::to_string(fresh++)).c_str()));
      opt.add(lam.back() >= 0);
    }
    for (int part = 0; part < 2; ++part)
      for (std::size_t i = 0; i < (part == 0 ? n : m); ++i) {
        z3::expr g = I(0), sum = ctx.real_val(0);
        if (S) g = g + coef(o.B, q, part, i);
        if (M) g = g - coef(o.A, q, part, i);
        if (d && part == 1 && i < d->size()) g = g - (*d)[i];
        for (std::size_t k = 0; k < prem.size(); ++k) {
          const std::int64_t c = at(part == 0 ? prem[k].sv : prem[k].lv, i);
          if (c != 0) sum = sum + lam[k] * ctx.real_val(static_cast<int64_t>(c));
        }
        opt.add(z3::implies(on, z3::to_real(g) == sum));
      }
    z3::expr g = w + sl[o.B.slot][q].k - sl[o.A.slot][q].k, r = ctx.real_val(0);
    if (S) g = g + cst(o.B, q);
    if (M) g = g - cst(o.A, q);
    for (std::size_t k = 0; k < prem.size(); ++k)
      if (prem[k].c != 0) r = r + lam[k] * ctx.real_val(static_cast<int64_t>(prem[k].c));
    opt.add(z3::implies(on, z3::to_real(g) <= r));
  };
  std::vector<std::vector<z3::expr>> ds(b.obs.size());
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (def[o.A.slot] == static_cast<int>(k) || (!o.B.sub && o.A.slot == o.B.slot && o.w == 0)) continue;
    for (std::size_t j = 0; j < R; ++j) {
      ds[k].push_back(iv("d" + std::to_string(k) + "_" + std::to_string(j)));
      opt.add(ds[k].back() >= 0);
    }
    for (std::size_t q = 0; q < C; ++q)
      for (const bool S : {false, true}) {
        const std::string id = std::to_string(k) + "_" + std::to_string(q) + (S ? "t" : "f");
        const z3::expr w = q == 0 ? I(static_cast<std::int64_t>(o.w)) : ds[k][q - 1];
        z3::expr u = ctx.bool_const(("u" + id).c_str());
        choices.push_back(u);
        if (q > 0) {
          farkasCons(o, q, S, true, w, nullptr, u);
          farkasCons(o, q, S, false, w, nullptr, !u);
        } else {
          z3::expr v = ctx.bool_const(("v" + id).c_str());
          choices.push_back(v);
          farkasCons(o, q, S, true, w, &ds[k], u && v);
          farkasCons(o, q, S, true, w, nullptr, u && !v);
          farkasCons(o, q, S, false, w, &ds[k], !u && v);
          farkasCons(o, q, S, false, w, nullptr, !u && !v);
        }
      }
  }
  z3::expr size = I(0), cons = I(0);
  for (std::size_t q = 0; q < C; ++q) {
    const TermV& t = sl[A0][q];
    for (std::size_t i = 0; i < n + m; ++i) {
      const z3::expr& v = i < n ? t.sv[i] : t.lv[i - n];
      z3::expr a = iv("abs" + std::to_string(q) + "_" + std::to_string(i));
      opt.add(a >= v && a >= -v);
      size = size + a * I(q == 0 ? 1 : 1000);  // products only where needed
    }
    z3::expr cp = iv("cpos" + std::to_string(q));
    opt.add(cp >= 0 && cp >= t.c);
    cons = cons + (cp + t.k) * I(q == 0 ? 1 : 1000);
  }
  auto num = [](const z3::model& md, const z3::expr& e) -> std::optional<std::int64_t> {
    int64_t k;
    if (!md.eval(e, true).is_numeral_i64(k)) return std::nullopt;
    return k;
  };
  if (check() != z3::sat) return std::nullopt;
  z3::model md = opt.get_model();
  work = std::min(work, kImproveWork);
  for (const z3::expr& c : choices) opt.add(md.eval(c, true).is_true() ? c : !c);
  for (const z3::expr& goal : {size, cons}) {
    std::optional<std::int64_t> hi = num(md, goal);
    std::int64_t lo = 0;
    for (int it = 0; hi && lo < *hi && it < 40; ++it) {
      const std::int64_t mid = lo + (*hi - lo) / 2;
      opt.push();
      opt.add(goal <= I(mid));
      const bool sat = check() == z3::sat;
      if (sat) {
        md = opt.get_model();
        hi = num(md, goal);
      }
      opt.pop();
      if (!sat) lo = mid + 1;
    }
    if (hi) opt.add(goal <= I(*hi));
  }
  QSolution r;
  bool ok = true;
  auto get = [&](const z3::expr& e) {
    std::optional<std::int64_t> v = num(md, e);
    ok = ok && v;
    return v.value_or(0);
  };
  for (int s = 0; s < b.slots; ++s) {
    auto potOf = [&](std::size_t q) {
      const TermV& t = sl[s][q];
      std::vector<std::int64_t> sv, lv;
      for (const z3::expr& e : t.sv) sv.push_back(get(e));
      for (const z3::expr& e : t.lv) lv.push_back(get(e));
      const std::int64_t k = get(t.k);
      ok = ok && k >= 0;
      return Pot{static_cast<std::uint64_t>(std::max<std::int64_t>(0, k)), {linOf(sv, lv, get(t.c))}};
    };
    Pot p = potOf(0);
    for (std::size_t q = 1; q < C; ++q) p.hi.push_back(potOf(q));
    r.val.push_back(std::move(p));
  }
  for (const auto& d : ds) {
    std::vector<std::uint64_t> v;
    for (const z3::expr& e : d) v.push_back(static_cast<std::uint64_t>(std::max<std::int64_t>(0, get(e))));
    r.d.push_back(std::move(v));
  }
  if (!ok) return std::nullopt;
  return r;
}

}  // namespace

std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why,
                                              const std::vector<std::optional<std::uint64_t>>& contracts) {
  const std::uint64_t stopsBefore = clockStops();
  Builder b;
  b.contracts = contracts;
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

  // One term and a linear program first, then one term with choices, then two terms.
  std::vector<Pot> val;
  std::vector<Lin> mults;
  std::vector<std::vector<std::uint64_t>> obD;  // what each comparison's multiplied parts give
  std::uint64_t work = scaled(kFunctionWork, b.obs.size());
  try {
    for (const auto& [T, fixed] : {std::pair<std::size_t, bool>{1, true}, {1, false}, {2, false}})
      if (std::optional<std::vector<Pot>> r = solve(b, A0, Bz, n, m, T, fixed, work, why)) {
        val = std::move(*r);
        break;
      }
    // A logical variable (a parameter's value) times a potential.
    if (val.empty()) {
      for (std::size_t i = 0; i < m && mults.size() < 3; ++i)
        if (!b.ghosts.count(i)) {
          Lin e;
          e.lv.assign(i + 1, 0);
          e.lv[i] = 1;
          mults.push_back(e);
        } else {
          break;  // (the parameters' come first)
        }
      std::uint64_t workQ = scaled(kProductWork, b.obs.size());
      std::optional<QSolution> r;
      if (!mults.empty()) r = solveQ(b, A0, Bz, n, m, mults.size(), workQ);
      if (r) {
        val = std::move(r->val);
        obD = std::move(r->d);
      } else {
        mults.clear();
      }
    }
  } catch (const z3::exception& e) {
    if (why) *why = std::string("solver error: ") + e.msg();
    return std::nullopt;
  }
  if (val.empty()) {
    if (why) {
      *why = work == 0 ? "the search reached its work limit" : "no potentials satisfy the rules (or the solver gave up)";
      if (clockStops() != stopsBefore) *why += "; a query was stopped by the clock: another machine may differ";
    }
    return std::nullopt;
  }

  // The certificate: the potentials found, and the Farkas certificates of every obligation.
  std::string err;
  auto compare = [&](const Assn& prem, std::uint64_t w, const Pot& Bv, const Pot& Av) {
    PotCert pc;
    const unsigned all = (1u << Av.es.size()) - 1;
    for (unsigned S : sublists(Bv.es.size())) {
      std::vector<unsigned> tries{S & all, all};
      for (unsigned M = 0; M < all; ++M) tries.push_back(M);
      bool found = false;
      for (unsigned M : tries)
        if (auto f = farkas(prem, goalOf(Bv, S, w, Av, M))) {
          PotCase c;
          for (std::size_t i = 0; i < Av.es.size(); ++i) c.m.push_back(M >> i & 1);
          c.f = *f;
          pc.push_back(std::move(c));
          found = true;
          break;
        }
      if (!found && err.empty()) err = "a potential inequality without a Farkas certificate";
    }
    return pc;
  };
  auto potCert = [&](int k) -> QCert {
    if (k < 0) return {};
    const Ob& o = b.obs[k];
    const Pot Bv = applyTerm(val, o.B);
    Pot Av = applyTerm(val, o.A);
    if (mults.empty()) return compare(o.prem, o.w, Bv, Av);
    QCert qc;
    qc.d = k < static_cast<int>(obD.size()) ? obD[k] : std::vector<std::uint64_t>{};
    qc.d.resize(mults.size(), 0);
    for (std::size_t i = 0; i < mults.size(); ++i) {
      // where the multiplier is at least 1 (Lean `hiLe`)
      Assn prem = o.prem;
      prem.insert(prem.begin(), Lin{{}, vsmul(-1, mults[i].lv), 1 - mults[i].c});
      qc.hi.push_back(compare(prem, qc.d[i], i < Bv.hi.size() ? Bv.hi[i] : Pot{}, i < Av.hi.size() ? Av.hi[i] : Pot{}));
    }
    std::vector<Lin> given;  // Lean `mulTerms`
    for (std::size_t i = 0; i < mults.size(); ++i) {
      const std::int64_t d = static_cast<std::int64_t>(qc.d[i]);
      given.push_back(Lin{{}, vsmul(d, mults[i].lv), d * mults[i].c});
    }
    Av.es.insert(Av.es.begin(), given.begin(), given.end());
    qc.base = compare(o.prem, o.w, Bv, Av);
    return qc;
  };
  std::function<std::shared_ptr<const PNode>(const Skel&)> inst = [&](const Skel& s) -> std::shared_ptr<const PNode> {
    PNode p;
    p.kind = s.kind; p.w = s.w; p.x = s.x; p.a = s.a; p.g = s.g; p.gs = s.gs;
    switch (s.kind) {
      case PNode::Skip: case PNode::Assign: case PNode::Havoc: case PNode::HavocC: case PNode::Assume: case PNode::Call:
        p.f = s.f;
        p.cert = potCert(s.ob1);
        break;
      case PNode::Seq:
        p.mid = s.mid; p.midPot = val[s.sMid];
        p.c1 = inst(*s.c1); p.c2 = inst(*s.c2);
        break;
      case PNode::IteEq:
        p.hasNe = s.hasNe; p.sT = s.sT;
        if (s.hasNe) {
          if (auto f = farkas(s.entP, s.sT ? nonnegLin(s.g) : toLin(s.g))) p.sgnCert = *f;
          else if (err.empty()) err = "the sign of an equality test without a Farkas certificate";
        }
        [[fallthrough]];
      case PNode::Ite:
        p.A1 = val[s.sA1]; p.A2 = val[s.sA2];
        p.cert = potCert(s.ob1); p.cert2 = potCert(s.ob2);
        p.c1 = inst(*s.c1); p.c2 = inst(*s.c2);
        break;
      case PNode::While: case PNode::WhileAnd:
        p.Ab = val[s.sAb];
        for (int k : s.obExit) p.certsExit.push_back(potCert(k));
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
  return PotResult{*prog, b.calls, mults, val[A0]};
}

}  // namespace crosscheck::cert
