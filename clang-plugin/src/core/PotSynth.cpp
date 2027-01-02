// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "PotSynth.hpp"

#include <signal.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#include <z3++.h>

#include <cerrno>
#include <sstream>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <memory>
#include <set>
#include <utility>
#include <vector>

#include "BigLp.hpp"
#include "CostLog.hpp"
#include "PolyCert.hpp"
#include "Z3Limits.hpp"

namespace crosscheck::cert {

namespace {

/// The arrays of the function certified (Lean `ACtx`), while `synthesizePotentials` runs: an
/// assignment moves the cells whose index it changes to their partners (Lean `Lin.substA`).
const ArraysC* gArrays = nullptr;
Lin substT(const Lin& e, std::size_t x, const PExp& a) {
  Lin r = gArrays ? substA(*gArrays, e, x, a) : subst(e, x, a);
  r.alts.clear(), r.fn = e.fn, r.base = e.base;
  for (const Lin& f : e.alts) r.alts.push_back(substT(f, x, a));  // (a maximum: every form)
  return r;
}
/// Logarithms `log2 max(1, e)` are cells of a pretend array: a variable that follows `e` through
/// assignments as an array element follows its index (`substT`).
constexpr std::size_t kLogArr = static_cast<std::size_t>(-2);
/// Whether the search has cells of arrays other than logarithms.
bool realArrays() {
  if (gArrays)
    for (const CellC& c : gArrays->cells)
      if (c.arr != kLogArr && c.arr != kQuotArr) return true;
  return false;
}
/// Whether the search has quotients (Lean `Cell.den`): the retry of graph certificates for loops
/// that step by a variable amount.
bool quotMode() { return gArrays && gArrays->hasQuot(); }
/// Large product programs: with quotients, or in the retry of deep nests (`WideScope`).
bool wideMode() { return gWide || quotMode(); }
/// `substOk`, but for the quotients: where one has no partner its coefficient is 0 (`zeroSv`).
bool substOkT(const Lin& e, std::size_t x, const PExp& a) {
  for (const CellC& c : depCells(*gArrays, x))
    if (c.arr != kQuotArr && c.code < e.sv.size() && e.sv[c.code] != 0 && !partnerCell(*gArrays, x, a, c)) return false;
  return true;
}
/// The logarithm cell whose variable is `v`, if `v` is one.
const CellC* logCellOf(std::size_t v) {
  if (gArrays)
    for (const CellC& c : gArrays->cells)
      if (c.arr == kLogArr && c.code == v) return &c;
  return nullptr;
}
/// `e` without trailing zero coefficients.
PExp trimP(PExp e) {
  while (!e.sv.empty() && e.sv.back() == 0) e.sv.pop_back();
  return e;
}
/// The logarithm cell of the quotient `e / d`, if there is one.
std::optional<std::size_t> logCellFor(const PExp& e, const PExp& d = PExp{{}, 1}, std::int64_t base = 2) {
  if (gArrays) {
    const PExp t = trimP(e), td = trimP(d);
    for (const CellC& c : gArrays->cells) {
      const PExp u = trimP(c.idx), ud = trimP(c.den);
      if (c.arr == kLogArr && c.base == base && u.sv == t.sv && u.c == t.c && ud.sv == td.sv && ud.c == td.c) return c.code;
    }
  }
  return std::nullopt;
}
/// `p` with its terms `k max(0, log cell)` written as logarithmic terms (Lean `Fac.lg`); false if a
/// term mixes a logarithm with anything else.
bool splitLg(Pot& p) {
  bool ok = true;
  auto pure = [&](const Lin& e, std::uint64_t& k, const CellC*& c) {
    c = nullptr;
    for (std::size_t v = 0; v < e.sv.size(); ++v)
      if (e.sv[v] != 0) {
        const CellC* lc = logCellOf(v);
        if (!lc) return false;
        if (c || e.sv[v] < 0) return ok = false, false;
        c = lc;
        k = static_cast<std::uint64_t>(e.sv[v]);
      }
    return c != nullptr && (std::all_of(e.lv.begin(), e.lv.end(), [](std::int64_t x) { return x == 0; }) && e.c == 0
                                ? true : (ok = false, false));
  };
  std::vector<Lin> es;
  for (const Lin& e : p.es) {
    std::uint64_t k = 0;
    const CellC* c = nullptr;
    if (pure(e, k, c)) p.lg.push_back(LgTermC{k, Lin{c->idx.sv, {}, c->idx.c}, Lin{c->den.sv, {}, c->den.c}, c->base});
    else es.push_back(e);
  }
  p.es = es;
  std::vector<std::pair<std::uint64_t, std::vector<Lin>>> po;
  for (const auto& t : p.po) {
    std::uint64_t k = 0;
    const CellC* c = nullptr;
    if (t.second.size() == 1 && pure(t.second[0], k, c))
      p.lg.push_back(LgTermC{t.first * k, Lin{c->idx.sv, {}, c->idx.c}, Lin{c->den.sv, {}, c->den.c}, c->base});
    else po.push_back(t);
  }
  p.po = po;
  return ok;
}

/// The variable `x` and the cells whose index mentions it (Lean `Lin.freeA`).
std::vector<std::size_t> withCells(std::size_t x) {
  std::vector<std::size_t> out{x};
  if (gArrays)
    for (const CellC& c : depCells(*gArrays, x)) out.push_back(c.code);
  return out;
}

std::int64_t at(const Vec& v, std::size_t i) { return i < v.size() ? v[i] : 0; }

/// A potential of the template: a slot of the linear program, possibly with an assignment
/// substituted (`B[a/x]`).
struct Term {
  int slot = 0;
  bool sub = false;
  std::size_t x = 0;
  PExp a;
};

/// `w + max(0, B) + extra <= max(0, A)` under `prem` (Lean `potLe`); `extra`: the terms
/// `q · max(0, e)` of a callee's bound at the arguments of a call (Lean `QPot.addCall`).
struct Ob {
  Assn prem;
  std::uint64_t w = 0;
  Term B, A;
  std::vector<std::pair<std::uint64_t, Lin>> extra;
  /// The quadratic terms `q · max(0, e₁) · max(0, e₂)` of the callee's bound at the arguments
  /// (Lean `qTerms`); only the polynomial search (`refit`) reads them.
  std::vector<std::tuple<std::uint64_t, Lin, Lin>> extra2;
  /// A frame's entry (Lean `PCmd.frame`): the smaller side also has the kept part of the
  /// potential after the frame (slot `keptFrom`): its terms over the variables put back.
  int keptFrom = -1;
  /// The potential before is a slot of its own, not the one after copied back (an array fact:
  /// the comparison is made where the fact is known, not before the reads that give it).
  bool cut = false;
  /// The premises that are the certificate's assertion (the facts of logarithms come after them).
  std::size_t premN = static_cast<std::size_t>(-1);
};

/// The program variables of `e` (its nonzero coefficients).
bool touches(const Lin& e, const std::vector<std::size_t>& xs) {
  for (std::size_t x : xs)
    if (x < e.sv.size() && e.sv[x] != 0) return true;
  return std::any_of(e.alts.begin(), e.alts.end(), [&](const Lin& f) { return touches(f, xs); });
}
/// `e` mentions program variables of `xs` only (Lean `onlyIn`).
bool onlyInXs(const Lin& e, const std::vector<std::size_t>& xs) {
  for (std::size_t x = 0; x < e.sv.size(); ++x)
    if (e.sv[x] != 0 && std::find(xs.begin(), xs.end(), x) == xs.end()) return false;
  return std::all_of(e.alts.begin(), e.alts.end(), [&](const Lin& f) { return onlyInXs(f, xs); });
}

/// The `j`-th argument of a call as a constraint expression (Lean `argLin`).
Lin argLin(const std::vector<PExp>& inst, std::size_t j) {
  return j < inst.size() ? Lin{inst[j].sv, {}, inst[j].c} : Lin{{}, {}, 0};
}

/// A callee's constraint read at the call (Lean `Lin.inst`).
Lin instLinP(const Lin& e, const std::vector<PExp>& inst) {
  Lin r{e.sv, {}, e.c};
  for (std::size_t j = 0; j < e.lv.size() && j < inst.size(); ++j) {
    r.sv = vadd(r.sv, vsmul(e.lv[j], inst[j].sv));
    r.c += e.lv[j] * inst[j].c;
  }
  return r;
}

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
  std::vector<PExp> inst;          // Call: the arguments
  std::vector<Farkas> preCerts;    // Call: the callee's precondition
  bool hasNe = false, sT = true;  // IteEq
  std::vector<int> obExit;  // WhileAnd: one per test
  std::vector<std::size_t> xs;  // Frame: the variables put back
  int sAfter = -1;              // Frame: the potential after it
  Assn entP, entQ;  // Weaken: the assertions that entail `pre` and the postcondition
  Assn postQ;       // Weaken: the postcondition to entail
  Assn deadP;
  std::vector<QuotRuleC> rules;  // QuotFact
  std::unique_ptr<Skel> c1, c2;
  std::shared_ptr<const PNode> plain;  // Dead: the program, unchecked
};

struct Builder {
  /// Candidate terms of the potentials, by kind: tests of loops, tests of conditionals,
  /// relations kept by loops.
  std::vector<Lin> loopTerms, testTerms, invTerms;
  std::vector<Lin> constTerms;  ///< last, kept apart from a term with the same linear part (graph: a test plus one)
  /// The terms of the callees' bounds at the arguments of each call (sizes of the parts of a
  /// divide and conquer function: `p - lo`, `hi - p - 1`).
  std::vector<Lin> callTerms;
  std::vector<std::pair<std::size_t, std::size_t>> callTermOf;  ///< (call, term of the callee's bound)
  std::size_t callCount = 0;
  /// Arrays: what the facts of the arrays bound by a logical variable leave (`nnz - a[i]`).
  std::vector<Lin> factTerms;
  std::vector<int> loopTermDepth;  ///< the loops around each loop of `loopTerms`
  int loopDepth = 0;
  std::vector<std::pair<std::size_t, PExp>> assigns;
  static Lin gap(const PExp& g) { return Lin{vsmul(-1, g.sv), {}, 1 - g.c}; }  // >= 1 iff `g <= 0`
  static Lin same(const PExp& g) { return Lin{g.sv, {}, g.c}; }
  std::vector<std::optional<CallSummary>> contracts;
  const RecCtxC* rec = nullptr;
  /// Frames (Lean `PCmd.frame`): the potential after the body (`B0`) is the part of the
  /// potential after the frame (`Bf`) that does not touch `xs`; it is not an unknown of its own.
  struct FrameC {
    int B0, Bf;
    std::vector<std::size_t> xs;
  };
  std::vector<FrameC> frames;
  /// The cells of the function's own logarithmic terms (`RecCtxC::logTerms`), in order.
  std::vector<std::size_t> ownLogs;
  /// The potential before an `assume` is a slot of its own (graph certificates): copied back
  /// from the one after it, it would be compared where the assumption is not known (the test
  /// of a loop at its head), and no potential would fit.
  bool cutGuards = false;
  std::set<std::size_t> calls;
  std::set<std::size_t> ghosts;
  std::vector<Ob> obs;
  int slots = 0;
  std::vector<std::pair<int, std::size_t>> zeroSv;  // slot, variable: coefficient 0
  std::string why;

  int slot() { return slots++; }
  int ob(Assn prem, std::uint64_t w, Term B, Term A) {
    obs.push_back(Ob{std::move(prem), w, std::move(B), std::move(A), {}, {}, -1});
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
        if (n.f >= contracts.size() || !contracts[n.f]) return nullptr;
        calls.insert(n.f);
        p.kind = PNode::Call; p.w = n.w; p.f = n.f; p.inst = n.inst;
        break;
      case Node::IteEq: p.kind = PNode::IteEq; p.w = n.w; p.g = n.a; break;
      case Node::Ite: p.kind = PNode::Ite; p.w = n.w; p.g = n.a; break;
      case Node::While: p.kind = PNode::While; p.w = n.w; p.g = n.a; break;
      case Node::WhileAnd: p.kind = PNode::WhileAnd; p.w = n.w; p.gs = n.gs; break;
      case Node::Weaken: p.kind = PNode::Weaken; p.pre = n.pre; p.post = n.post; break;
      case Node::Dead: p.kind = PNode::Dead; break;
      case Node::Read: p.kind = PNode::Read; p.w = n.w; p.x = n.x; p.a = n.a; p.arr = n.arr; break;
      case Node::ArrFact: case Node::QuotFact: return nullptr;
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
    if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '2')
      std::fprintf(stderr, "[conv] kind %d x%zu |P|=%zu |Q|=%zu A=%d B=%d\n", static_cast<int>(n.kind), n.x,
                   P.size(), Q.size(), A, B);
    auto s = std::make_unique<Skel>();
    switch (n.kind) {
      case Node::Skip:
        s->kind = PNode::Skip;
        s->ob1 = ob(P, 0, Term{B}, Term{A});
        return s;
      case Node::Assign:
        s->kind = PNode::Assign; s->w = n.w; s->x = n.x; s->a = n.a;
        assigns.push_back({n.x, n.a});
        // a quotient without a cell for what it was before the assignment: not in the potential after it
        if (gArrays)
          for (const CellC& c : depCells(*gArrays, n.x))
            if (c.arr == kQuotArr && !partnerCell(*gArrays, n.x, n.a, c)) zeroSv.push_back({B, c.code});
        s->ob1 = ob(P, n.w, Term{B, true, n.x, n.a}, Term{A});
        return s;
      case Node::QuotFact:
        s->kind = PNode::QuotFact; s->rules = n.rules;
        s->ob1 = ob(Q, 0, Term{B}, Term{A});
        obs[s->ob1].cut = true;
        return s;
      case Node::Read: {
        // with the cell of the element: an assignment of that cell; without: an unknown value
        s->kind = PNode::Read; s->w = n.w; s->x = n.x; s->a = n.a; s->f = n.arr;
        std::optional<std::size_t> k;
        if (gArrays)
          for (const CellC& c : gArrays->cells)
            if (c.arr == n.arr && c.idx.sv == n.a.sv && c.idx.c == n.a.c) { k = c.code; break; }
        if (k) {
          const PExp cellV{unitVec(*k), 0};
          assigns.push_back({n.x, cellV});
          s->ob1 = ob(P, n.w, Term{B, true, n.x, cellV}, Term{A});
        } else {
          for (std::size_t v : withCells(n.x)) zeroSv.push_back({B, v});
          s->ob1 = ob(P, n.w, Term{B}, Term{A});
        }
        return s;
      }
      case Node::ArrFact:
        // a fact of the arrays, which costs nothing; what it bounds is a candidate term
        s->kind = PNode::ArrFact; s->f = n.arr; s->a = n.a; s->xs = n.cells; s->preCerts = n.preCerts;
        if (!n.post.empty()) {
          const Lin& f = n.post.back();
          if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1')
            std::fprintf(stderr, "[arr] fact %s\n", linString(f, {}).c_str());
          // only a bound by a logical variable (`a[i] <= nnz`): what is left of it pays for work
          // across iterations; orders between elements and signs are facts, not terms
          if (std::any_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v != 0; }))
            factTerms.push_back(Lin{vsmul(-1, f.sv), vsmul(-1, f.lv), -f.c});
        }
        s->ob1 = ob(Q, 0, Term{B}, Term{A});
        obs[s->ob1].cut = true;
        return s;
      case Node::Havoc:
        s->kind = PNode::Havoc; s->w = n.w; s->x = n.x;
        for (std::size_t v : withCells(n.x)) zeroSv.push_back({B, v});
        s->ob1 = ob(P, n.w, Term{B}, Term{A});
        return s;
      case Node::HavocC:
        s->kind = PNode::HavocC; s->w = n.w; s->x = n.x; s->gs = n.gs;
        for (std::size_t v : withCells(n.x)) zeroSv.push_back({A, v});
        s->ob1 = ob(Q, n.w, Term{B}, Term{A});
        return s;
      case Node::Call: {
        if (n.f >= contracts.size() || !contracts[n.f]) return fail("a call of a function without a summary");
        const CallSummary& F = *contracts[n.f];
        const std::vector<PExp> ext = instX(F, n.inst);  // with the callee's defined variables
        for (const QT& t : F.bound.q)
          if (t.a != 0 && (t.i >= ext.size() || t.j >= ext.size()))
            return fail("a call without the arguments of its bound");
        for (std::size_t j = 0; j < F.bound.co.size(); ++j)
          if (F.bound.co[j] != 0 && j >= ext.size()) return fail("a call without the argument of its bound");
        // what is known after the call: the facts that mention no variable the callee may change
        Assn fr;
        for (const Lin& e : P) {
          bool keep = true;
          for (std::size_t x : F.mods)
            for (std::size_t v : withCells(x)) keep = keep && at(e.sv, v) == 0;
          if (keep) fr.push_back(e);
        }
        if (Q != fr) return fail("a call whose postcondition is not the frame of its precondition");
        std::vector<Farkas> pc;
        for (const Lin& e : F.pre) {
          std::optional<Farkas> f = farkas(P, instLinP(e, ext));
          if (!f) return fail("the precondition of a callee at the call");
          pc.push_back(*f);
        }
        // a call in the recursive group: the rank falls (Lean `rankGoals`, `rankPos`, `rankDec`)
        if (rec)
          for (const auto& [g, rk] : rec->grp)
            if (g == n.f) {
              const Lin a = instLinP(rk, ext);
              for (const Lin& goal : {Lin{{}, vsmul(-1, rec->cur.lv), 1 - rec->cur.c},
                                      Lin{a.sv, vsmul(-1, rec->cur.lv), a.c - rec->cur.c + 1}}) {
                std::optional<Farkas> f = farkas(P, goal);
                if (!f) {
                  if (std::getenv("CROSSCHECK_REC_DEBUG")) {
                    std::string pr;
                    for (const Lin& e : P) pr += linString(e, {}) + " <= 0; ";
                    std::fprintf(stderr, "[rec] goal %s <= 0 not proved from %s\n", linString(goal, {}).c_str(), pr.c_str());
                  }
                  return fail("the rank does not fall at a recursive call");
                }
                pc.push_back(*f);
              }
              break;
            }
        calls.insert(n.f);
        s->kind = PNode::Call; s->w = n.w; s->f = n.f; s->inst = n.inst; s->preCerts = pc;
        for (std::size_t x : F.mods)
          for (std::size_t v : withCells(x)) zeroSv.push_back({B, v});
        s->ob1 = ob(P, n.w + F.bound.c, Term{B}, Term{A});
        for (std::size_t j = 0; j < F.bound.co.size(); ++j)
          if (F.bound.co[j] != 0) {
            obs[s->ob1].extra.push_back({F.bound.co[j], argLin(ext, j)});
            testTerms.push_back(argLin(ext, j));
            callTerms.push_back(argLin(ext, j));
            callTermOf.push_back({callCount, j});
          }
        // the callee's logarithmic terms at the arguments (Lean `QPot.addLg`), as cells
        for (const auto& [a, j] : F.lgb) {
          if (a == 0) continue;
          std::optional<std::size_t> lc = j < ext.size() ? logCellFor(ext[j]) : std::nullopt;
          if (!lc) return fail("a call of a function with a logarithmic bound at an argument without a cell");
          obs[s->ob1].extra.push_back({a, Lin{unitVec(*lc), {}, 0}});
        }
        ++callCount;
        for (const QT& t : F.bound.q)
          if (t.a != 0) {
            obs[s->ob1].extra2.push_back({t.a, argLin(ext, t.i), argLin(ext, t.j)});
            testTerms.push_back(argLin(ext, t.i));
            testTerms.push_back(argLin(ext, t.j));
          }
        return s;
      }
      case Node::Assume:
        s->kind = PNode::Assume; s->w = n.w; s->gs = n.gs;
        s->ob1 = ob(Q, n.w, Term{B}, Term{A});
        if (cutGuards && !n.gs.empty()) obs[s->ob1].cut = true;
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
        testTerms.push_back(gap(n.a));
        testTerms.push_back(same(n.a));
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
        testTerms.push_back(same(n.a));
        testTerms.push_back(Lin{vsmul(-1, n.a.sv), {}, -n.a.c});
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
        if (n.kind == Node::While) loopTerms.push_back(gap(n.a)), loopTermDepth.push_back(loopDepth);
        else
          for (const PExp& g : n.gs) loopTerms.push_back(gap(g)), loopTermDepth.push_back(loopDepth);
        for (const Lin& e : inv)
          if (e.lv.empty() || std::all_of(e.lv.begin(), e.lv.end(), [](std::int64_t v) { return v == 0; }))
            if (std::count_if(e.sv.begin(), e.sv.end(), [](std::int64_t v) { return v != 0; }) >= 2)
              invTerms.push_back(Lin{vsmul(-1, e.sv), {}, -e.c});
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
        ++loopDepth;
        l->c1 = conv(*n.c1, bodyPre, l->sAb, inv, I);
        --loopDepth;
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
      case Node::Frame: {
        if (!n.c1) return fail("internal: a frame without its command");
        if (!frames.empty() && frames.front().xs != n.keep) return fail("frames putting back different variables");
        s->kind = PNode::Frame;
        s->xs = n.keep;
        s->mid = filt(n.mid);
        s->sA1 = slot();  // the potential before the body
        s->sA2 = slot();  // after it: the part of `B` that does not touch `xs`
        s->sAfter = B;
        frames.push_back(FrameC{s->sA2, B, n.keep});
        // after the frame: what the body leaves about the other variables, and what was known
        // about `xs` alone (Lean `frameOf`, `keptOf`)
        Assn after;
        for (const Lin& e : s->mid)
          if (!touches(e, n.keep)) after.push_back(e);
        for (const Lin& e : P)
          if (onlyInXs(e, n.keep)) after.push_back(e);
        if (after != Q) return fail("a frame whose postcondition is not what it keeps");
        s->ob1 = ob(P, 0, Term{s->sA1}, Term{A});
        obs[s->ob1].keptFrom = B;
        s->c1 = conv(*n.c1, P, s->sA1, s->mid, s->sA2);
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
                                      "whileAnd", "whileNe",
                                      "whileNeD", "whileOr", "whileCase", "assume", "weaken", "dead", "call", "whileCases",
                                      "frame", "read", "arrFact", "quotFact"};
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
    for (Lin& e : b.es) e = substT(e, t.x, t.a);
    for (Pot& h : b.hi)
      for (Lin& e : h.es) e = substT(e, t.x, t.a);
    for (ExpTerm& x : b.ex) {
      x.e = substT(x.e, t.x, t.a);
      for (Lin& e : x.pes) e = substT(e, t.x, t.a);
    }
    for (MonoPotC& m : b.mo)
      for (Lin& e : m.pes) e = substT(e, t.x, t.a);
  }
  return b;
}

/// How an exponential term of `B` is compared with that of `A` , from the
/// exponents alone, so that the search and the certificate make the same choice: both at most
/// `0` (`Flat`: both count as their `p` in the bases, `split true (some (0, _))`); one step down
/// from at least `1` (`Step`); not larger (`Same`); otherwise `A`'s counts as its `p` and `B`'s must
/// be `0` (`Drop`).
enum class XMode { Flat, Step, Same, Drop };
XMode xmode(const Assn& prem, const Lin& eA, const Lin& eB) {
  const Lin d{vadd(eB.sv, vsmul(-1, eA.sv)), vadd(eB.lv, vsmul(-1, eA.lv)), eB.c - eA.c};
  if (farkas(prem, eA) && farkas(prem, eB)) return XMode::Flat;
  if (farkas(prem, Lin{d.sv, d.lv, d.c + 1}) && farkas(prem, Lin{vsmul(-1, eA.sv), vsmul(-1, eA.lv), 1 - eA.c}))
    return XMode::Step;
  if (farkas(prem, d)) return XMode::Same;
  return XMode::Drop;
}

/// The shape of the exponential terms that `solveE` looks for: `b^max(0, e) * sum q_j max(0, p_j)`.
struct ExpShape {
  std::uint64_t b = 2;
  Lin e;
  std::vector<Lin> p;
};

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
/// A query or solve stopped by the clock rather than by its work limit: counted, and with
/// `CROSSCHECK_CLOCK_LOG=FILE` one line per stop appended to FILE (the source line of the stop),
/// so that a run can show that no answer depended on the machine's speed.
void noteClockStop(int line) {
  clockStops() += 1;
  if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); f && *f)
    if (std::FILE* out = std::fopen(f, "a")) {
      std::fprintf(out, "clock stop at PotSynth.cpp:%d\n", line);
      std::fclose(out);
    }
}

/// The stage a linear search's process is in (`runBounded`): shared with the parent, which names it
/// in the log when the clock stops the process. A string literal has the same address in both.
struct StageC {
  const char* name;
  double since;  ///< processor time of the process at its start
  double work;   ///< of HiGHS so far (`BigLp::progress`)
};
StageC*& stageCell() {
  static StageC* p = [] {
    void* m = mmap(nullptr, sizeof(StageC), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    return m == MAP_FAILED ? nullptr : static_cast<StageC*>(m);
  }();
  return p;
}
double cpuNow() {
  rusage u{};
  getrusage(RUSAGE_SELF, &u);
  return static_cast<double>(u.ru_utime.tv_sec) + static_cast<double>(u.ru_utime.tv_usec) * 1e-6;
}
void stage(const char* name) {
  if (StageC* p = stageCell()) *p = {name, cpuNow(), 0};
}
/// One line per stage of a second or more, with the solver's count of its work.
void stageEnd(double work, const char* what, double least = 1) {
  const StageC* p = stageCell();
  if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); p && f && *f)
    if (const double t = cpuNow() - p->since; t >= least)
      if (std::FILE* out = std::fopen(f, "a")) {
        std::fprintf(out, "stage %s: %.1f s, work %.4g, %s\n", p->name, t, work, what);
        std::fclose(out);
      }
}
void noteStage(double cpu, int obs, int pid) {
  const StageC* p = stageCell();
  if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); p && p->name && f && *f)
    if (std::FILE* out = std::fopen(f, "a")) {
      std::fprintf(out, "  in stage %s: %.1f s, work %.4g (%d comparisons, process %d)\n", p->name, cpu - p->since, p->work, obs, pid);
      std::fclose(out);
    }
}
std::string sizeOf(const BigLp& lp, long n) {
  return std::to_string(lp.vars()) + " columns, " + std::to_string(lp.rows()) + " rows, " + std::to_string(lp.nonzeros()) +
         " nonzeros, " + std::to_string(n) + " iterations or nodes";
}
/// A check of a linear search by Z3, its time and resource units in the log.
template <class S>
z3::check_result stageCheck(const char* name, S& s) {
  stage(name);
  const std::uint64_t before = z3limits::used(s);
  const z3::check_result r = z3limits::check(s);
  stageEnd(static_cast<double>(z3limits::used(s) - before), r == z3::sat ? "sat" : r == z3::unsat ? "unsat" : "unknown");
  return r;
}

/// A search that ended with an answer (a solution, or that there is none) after `seconds` of processor
/// time, in the same log: the margin left by its clock.
void noteSlowAnswer(double seconds) {
  if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); f && *f && seconds >= 5)
    if (std::FILE* out = std::fopen(f, "a")) {
      std::fprintf(out, "slow answer %.0f s\n", seconds);
      std::fclose(out);
    }
}

constexpr std::uint64_t kQueryWork = 150000000, kFunctionWork = 160000000, kImproveWork = 1000000;
constexpr std::uint64_t kLinearWork = 20000000;   ///< of each linear search
/// Of the first step (is there a solution?) of the one with products over more than `kShortTerms`
/// terms; when it ends without an answer, the search over fewer terms follows. Z3's simplex method
/// does not look at its limits while its fractions grow: on TPDB's ComplxStruc, the only program of
/// the 553 where it did not come back, this happens between 2.0 and 2.3 million units (Z3 5.1).
constexpr std::uint64_t kLinearProductWork = 1950000;
/// Cases (Farkas systems) of the linear search, without and with multipliers: on the four TPDB
/// programs above these where Z3 5.1 did not answer, it obeyed no limit either.
constexpr rlim_t kLinearSeconds = 60;             ///< of processor time: an emergency stop (answers after up to 52 seen on a busy machine, where 20 lost bounds)
/// The one in force: `CROSSCHECK_LINEAR_SECONDS` lowers or raises it (to see what a slower machine loses).
rlim_t linearSeconds() {
  static const rlim_t s = [] {
    const char* e = std::getenv("CROSSCHECK_LINEAR_SECONDS");
    const long v = e ? std::strtol(e, nullptr, 10) : 0;
    return v > 0 ? static_cast<rlim_t>(v) : kLinearSeconds;
  }();
  return s;
}
/// Of one solve by HiGHS in that search: iterations times rows, close to its time (7.7e6 per second on TPDB
/// counterex1a, 4.2e8, and on TACLeBench fft, 7.8e8; iterations times nonzeros differ by a factor of 50 there).
constexpr double kHighsWork = 7e8;
constexpr rlim_t kHighsSeconds = 120;             ///< of processor time for that solve, not counted in `linearSeconds`: a stop for the few whose work does not follow the time (TACLeBench fft: 350 s, for nothing)
/// Processor time of solves limited by their own work, given to this search process on top of its seconds.
double gFreeSeconds = 0;
constexpr double kPatience = 20;               ///< seconds of that solve before another method is asked whether there is a solution at all (almost every answer comes within 20 s)
constexpr rlim_t kAfterWhole = 30;                ///< more, once whole coefficients are searched: for the fractions if that search is stopped
constexpr std::size_t kPlainCases = 250, kProductCases = 900;
constexpr std::size_t kPlainCasesLight = 900;  ///< with signs split before matching (`gOpenBeforeMatch`)
constexpr std::int64_t kLarge = 100;              ///< a coefficient above which another search is tried
constexpr std::size_t kQuotLargeObs = 200;      ///< comparisons from which a product search with quotients is solved with room at once
constexpr double kQuotWork = 6e10;               ///< of a product search with quotients (few functions): iterations times nonzeros
constexpr std::size_t kQuotTerms = 16;           ///< terms of the product search with quotients (no products of two terms, only the chosen ones)
constexpr std::size_t kTerms = 8;                 ///< candidate terms of the linear search
constexpr std::size_t kOpenBeforeMatch = 0;      ///< graph: open signs split as cases before matching terms
constexpr std::size_t kOpenBeforeMatchLight = 2; ///< the same in the light attempts (copies by signs, refinement)
/// The one in force (`synthesizeSegments`): matching an open term with the term of the larger side
/// that has its linear part saves cases but is a restriction: after an unknown value of `x`, the
/// larger side may have no term in `x`, and `max(0, x) <= max(0, y)` under `x < y` needs the cases
thread_local std::size_t gOpenBeforeMatch = kOpenBeforeMatch;
thread_local SignSplit gSignSplit = SignSplit::Retry;  ///< `SignSplitScope`
thread_local const std::map<int, Pot>* gFixedSlots = nullptr;  ///< `FixedSlotsScope`
thread_local const std::map<std::size_t, std::int64_t>* gEntryValues = nullptr;  ///< `FixedSlotsScope`
thread_local const std::set<std::size_t>* gEntrySeen = nullptr;  ///< `FixedSlotsScope`: constrained at the entry
constexpr double kVanishingCost = 1e-3;          ///< graph: of a potential without its coefficients below 1/1000, the cost it may add, relative
constexpr double kExactBasisWork = 1e8;           ///< graph: of an exact basic solution, updates of entries
constexpr std::int64_t kExactDivisorMax = std::int64_t(1) << 32;  ///< graph: the largest divisor of an exact solution
constexpr long double kExactValueMax = 1e17L;  ///< graph: the largest number of a potential times its divisor
thread_local std::uint64_t gWeightUnits = 1;  ///< `FixedSlotsScope`: the weights in units of 1/d
thread_local const std::vector<std::pair<std::size_t, std::int64_t>>* gConstVars = nullptr;  ///< `ConstVarsScope`
constexpr std::size_t kConstOverCap = 2;        ///< graph: extra terms of the retry beyond the cap
constexpr std::int64_t kMatchGainMax = 8;        ///< graph: the largest gain credited to a matched term
constexpr std::size_t kGraphTerms = 12;           ///< graph certificates: tried again with this many when `kTerms` were not enough
thread_local std::size_t gTermCap = 0;            ///< the cap of the linear search's terms in this search (0: `kTerms`)
thread_local bool gNoMatch = false;               ///< graph, the last stage: matches only where they cost nothing, with credit
thread_local bool gConstOver = false;             ///< graph, the last stage: the extra terms beyond the cap
thread_local bool gLoopConsts = false;            ///< graph, the refinement for precision: loop terms kept by constant
thread_local bool gDominance = false;             ///< graph, the second refinement: payment by larger terms (`DominanceScope`)
thread_local bool gMaxShapes = false;  ///< graph: potentials with maxima of loop terms only (`MaxTermsScope`)
thread_local std::size_t gMaxModeTerms = 4;  ///< the loops' terms that search has besides
thread_local const std::vector<std::vector<Lin>>* gNestShapes = nullptr;  ///< graph: products of summed loop counts (`NestShapesScope`)
thread_local const std::vector<LogQuot>* gLogTerms = nullptr;  ///< graph: logarithms of what loops divide or multiply (`LogTermsScope`)
thread_local double gMargin = 0;                  ///< `refitQ`: room for rounding in every comparison
thread_local std::int64_t gMarginDen = 0;         ///< and the denominator it is rounded to
thread_local bool gTermCapHit = false;            ///< some term was left out by the cap
thread_local const std::vector<Lin>* gOnlyTerms = nullptr;  ///< graph: the search over these terms only
thread_local bool gMatchTerms = false;  ///< `refit`: unchanged terms matched first (its fallback)
thread_local bool gLargerFlows = false;          ///< graph: programs by flows up to twice `kRefitWeights`
thread_local bool gLargePairs = false;           ///< graph: `LargePairsScope`
thread_local bool gMoreTerms = false;            ///< graph: `LargePairsScope(true)`
thread_local bool gTermsCut = false;             ///< graph: a search that `LargePairsScope(true)` would change
thread_local bool gPairsWanted = false;          ///< graph: a search that `LargePairsScope` would change
thread_local bool gLargeNest = false;            ///< graph: `NestShapesScope` searches up to `kRefitWeights`
thread_local bool gLinearOnly = false;            ///< graph: the linear searches only
thread_local bool gPreferFractions = false;      ///< `FractionsScope`
thread_local bool gWholeLost = false;             ///< `wholeLost`
thread_local bool gLateTerms = false;  ///< `LateTermsScope`
thread_local const std::vector<Lin>* gLoopGuards = nullptr;  ///< `LoopGuardsScope`
thread_local const std::vector<int>* gLoopGuardDepths = nullptr;
thread_local bool gLoopwiseFound = false;  ///< the search loop by loop found potentials since `loopwiseReset`
thread_local bool gLinearScope = false;           ///< `LinearOnlyScope`
thread_local const std::vector<int>* gLoopDepths = nullptr;  ///< graph: the loops around each loop term
thread_local bool gDeepTried = false;             ///< graph: the inner loops' ranges tried in this attempt
constexpr std::size_t kArrayTerms = 4;            ///< more of them for a function that reads arrays
constexpr std::size_t kShortTerms = 6, kSecondTerms = 10;
constexpr std::uint64_t kAfterNone = 10;  ///< the share of the limits of the later searches when the linear one has no solution
constexpr std::uint64_t kProductWork = 80000000;  ///< of the search with multipliers (on TPDB successes need at most 72 million)
constexpr std::size_t kSmall = 60;  ///< obligations up to which these limits hold as they are
/// Less for a larger program: each unit costs more time there.
std::uint64_t scaled(std::uint64_t work, std::size_t obligations) {
  const std::uint64_t n = std::max(kSmall, obligations);
  return work * kSmall / n * kSmall / n;
}

/// An obligation pays a callee's bound in its arguments (only `solveL` counts such terms).
bool hasExtra(const Builder& b) {
  for (const Ob& o : b.obs)
    if (!o.extra.empty() || !o.extra2.empty()) return true;
  return false;
}

/// The potentials with `T` terms each, by one mixed linear program over the Farkas conditions
/// of every `potLe`; `fixed`: each sublist matched with the same terms (a linear program),
/// else the solver chooses the terms.
std::optional<std::vector<Pot>> solve(const Builder& b, int A0, int Bz, std::size_t n, std::size_t m,
                                      std::size_t T, bool fixed, std::uint64_t& work, std::string* why) {
  if (!b.frames.empty()) return std::nullopt;  // frames: only `solveL`
  if (hasExtra(b)) return std::nullopt;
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
    if (r == z3::unknown && z3limits::used(opt) - before < lim) noteClockStop(__LINE__);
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
    if (++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot && o.extra.empty() && o.extra2.empty() && o.keptFrom < 0 && !o.cut) def[o.A.slot] = static_cast<int>(k);
    else def[o.A.slot] = -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  if (quotMode()) def[A0] = -1;  // (the entry has no quotient: its own unknown, paid by their facts)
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
  // The coefficients of the entry potential first, then its constants `k + max(0, c)`. A variable
  // of one known value where runs enter (a part's entry, `FixedSlotsScope`) is not a coefficient to
  // keep small: its term's value there counts with the constants (else a part entered at `max = 2`
  // gets the smallest coefficients, not the smallest value: `twoNests`)
  z3::expr size = I(0), cons = sl[A0].k;
  for (std::size_t q = 0; q < T; ++q) {
    const TermV& t = sl[A0].t[q];
    z3::expr at = t.c;
    for (std::size_t i = 0; i < n + m; ++i) {
      const z3::expr& v = i < n ? t.sv[i] : t.lv[i - n];
      // a part's entry: no term over a variable not yet assigned there (no number, and the part
      // before it cannot pay for it)
      if (i < n && gEntrySeen && gEntrySeen->count(i) == 0) opt.add(v == 0);
      if (i < n && gEntryValues)
        if (const auto it = gEntryValues->find(i); it != gEntryValues->end()) {
          at = at + v * I(it->second);
          continue;
        }
      z3::expr a = iv("abs" + std::to_string(q) + "_" + std::to_string(i));
      opt.add(a >= v && a >= -v);
      size = size + a;
    }
    z3::expr cp = iv("cpos" + std::to_string(q));
    opt.add(cp >= 0 && cp >= at);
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
  if (!b.frames.empty()) return std::nullopt;  // frames: only `solveL`
  if (hasExtra(b)) return std::nullopt;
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
    if (r == z3::unknown && used < lim) noteClockStop(__LINE__);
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
    def[o.A.slot] = ++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot && o.extra.empty() && o.extra2.empty() && o.keptFrom < 0 && !o.cut ? static_cast<int>(k) : -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  if (quotMode()) def[A0] = -1;  // (the entry has no quotient: its own unknown, paid by their facts)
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

/// The potentials over fixed terms (`Builder::loopTerms`, ...): `k + sum q_j max(0, t_j)`, with
/// multipliers `gamma_0 .. gamma_{R-1}` each times such a potential. Only `k`, `q_j`, the
/// weights and the Farkas multipliers are unknown, and every condition is linear: for a set `S`
/// of terms of `B`, `w + B.k + sum_S q_i b_i <= A.k + sum nu_j a_j` with `0 <= nu_j <= q_j` (the
/// weight `mu_j` of Lean `potLe` times `q_j`). Terms whose sign the assertion gives need no
/// case. A rational solution is multiplied by its common denominator `D`: `D A >= w + D B`
/// follows from `A >= w + B`.
struct LSolution {
  std::vector<Pot> val;
  std::uint64_t scale = 1;  ///< the divisor of `val` (graph certificates: fractions kept exact)
  bool wholeLost = false;   ///< whole coefficients taken that cost more than the fractions (`wholeLost`)
  std::vector<std::vector<std::uint64_t>> d;
  /// Weights found: per obligation, component and set of terms of `B` (as a mask of its terms
  /// as listed in `val`), `(n, m_j)` over the terms of `A` (those given by `d` first).
  std::map<std::tuple<int, std::size_t, unsigned>, std::pair<std::uint64_t, std::vector<std::uint64_t>>> weights;
};

bool rationalValue(const z3::expr& v, std::int64_t& num, std::int64_t& den) {
  if (!v.is_numeral()) return false;
  if (v.is_int()) {
    den = 1;
    return v.is_numeral_i64(num);
  }
  return v.numerator().is_numeral_i64(num) && v.denominator().is_numeral_i64(den);
}

/// The search for polynomial potentials (`refit`): the largest linear program (unknowns), the time
/// of its solver, the multipliers tried.
const std::size_t kRefitWeights = [] {  // (debugging: `CROSSCHECK_REFIT_WEIGHTS`)
  const char* e = std::getenv("CROSSCHECK_REFIT_WEIGHTS");
  return e ? static_cast<std::size_t>(std::atol(e)) : std::size_t{400000};
}();
// the terms of B left without a payer in a comparison by flows that are still compared by cases
constexpr std::size_t kRestTerms = 8;
// the pools a demand may draw from in a comparison by flows (the closest ones), 0 = every pool:
// capped at 4, deep1's 87-shape program had 81,646 unknowns instead of 168,072, an optimum of
// 30,020,018 instead of 13,536,518, and the refinement's programs stopped at their iteration limit
// (3,088 s CPU instead of 374 s); capped at 8 or 16, the same (the size of the programs is limited
// by `kRefitWeights` anyway)
constexpr std::size_t kPoolDraws = 0;
// (`CROSSCHECK_POOL_DRAWS=N`, debugging: another cap, 0 = none)
const std::size_t poolDraws = [] {
  const char* e = std::getenv("CROSSCHECK_POOL_DRAWS");
  if (!e || !*e) return kPoolDraws == 0 ? static_cast<std::size_t>(-1) : kPoolDraws;
  const std::size_t n = std::strtoul(e, nullptr, 10);
  return n == 0 ? static_cast<std::size_t>(-1) : n;
}();
// a hash of integer vectors (the keys of linear parts in the comparison by flows)
struct VecHash {
  std::size_t operator()(const Vec& v) const {
    std::uint64_t h = 0x9e3779b97f4a7c15ull ^ v.size();
    for (const std::int64_t x : v) {
      h ^= static_cast<std::uint64_t>(x) + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
      h *= 0xff51afd7ed558ccdull;
    }
    return static_cast<std::size_t>(h ^ (h >> 33));
  }
};
const long kRefitIterations = std::getenv("CROSSCHECK_REFIT_WEIGHTS") ? 2000000 : 200000;
const double kRefitSeconds = std::getenv("CROSSCHECK_REFIT_WEIGHTS") ? 1500 : 300;  // a backstop only: the iterations decide
constexpr double kRefitGraphWork = 5e8;  ///< graph certificates: iterations times rows
thread_local double gRefitWorkLeft = -1; ///< when not negative, what `refit` may still use (iterations times unknowns)
constexpr double kDeepWork = 1.5e9;        ///< of the last product search (`deepRetry`) over all attempts of a function
thread_local double gDeepWork = kDeepWork;  ///< what is left of it
constexpr double kDeepMin = 2e7;            ///< below this, spent
thread_local std::size_t gDeepTooLarge = 99;  ///< the number of multipliers found too large in this function
constexpr std::int64_t kExactAbove = 1000000;  ///< constants for which the linear search keeps Z3
constexpr std::size_t kPolyMults = 2;
constexpr std::size_t kFlowVars = 16;       ///< variables followed back from the loops' counters, at most
constexpr std::size_t kPolyMultsGraph = 3;  ///< graph certificates: a value a loop may be reset to too
/// The largest linear program of the search with products of two terms (`refit`'s `pairs`): they
/// matter on small nests, and larger programs took minutes (TPDB).
constexpr std::size_t kPairWeights = 20000;
/// The largest linear program of a search with the products of summed loop counts
/// (`NestShapesScope`); larger ones run without them. Nests of two nests inside a loop (LU
/// decomposition) need up to 60,000 unknowns; such programs above `kPairWeights` are first
/// tested at sample points (`sampleCheck`), solved within `kNestWork` iterations times nonzeros
/// (their iterations cost up to 20 ms each; 3e9: two nests followed by a triangle, test `twoPhase`, needs 2.04e9 in 3 s; at 1e10, other searches of 50,000 unknowns ran 10 s each) and, when stopped, made again without the shapes.
constexpr std::size_t kNestWeights = 60000;
/// The same for products of two terms alone while a `LargePairsScope` lives (graph certificates: their
/// edges are cut at each test, so about twice the comparisons): a program above `kPairWeights` is
/// solved within the work of `kNestWork` too (a triangle in a nest with input ranges, TPDB `perfect`:
/// 24,574 unknowns, 0.1 s). A search of its own, kept when lower: as the usual limit, an answer found so
/// ended the search before lower ones (TPDB `subsetdump` `3 + 26 n` to `4 + 30 n`).
std::size_t pairWeights() { return gMoreTerms ? 2 * kNestWeights : gLargePairs ? kNestWeights : kPairWeights; }
constexpr double kNestWork = 3e9;
/// the same with more terms (`LargePairsScope(true)`): those that find a lower bound take up to 1.9e9 and
/// 4 s; the time stops a solve that stalls (TPDB ChenFlurMukhopadhyay Ex3.09, 82,223 unknowns: 300 s within
/// 1.75e9)
constexpr double kMoreTermsWork = 2e9;
constexpr double kMoreTermsSeconds = 30;
constexpr double kFlowWork = 4e9;  ///< a program by flows: iterations times rows
// a program by flows of at least this many unknowns: the interior point method first
// (`BigLp::solveInterior`: analyse_other's program of 475,071 unknowns in about 80 s, where the
// simplex had no answer after 20 minutes); below, the simplex (`deep1`, 168,072 unknowns)
constexpr std::size_t kInteriorVars = 300000;

/// `max(0, e)` with `e` divided by the gcd of its coefficients and constant: the factor of a term,
/// its content going to the term's coefficient.
std::pair<std::int64_t, Lin> primitive(const Lin& e) {
  if (!e.alts.empty() || e.fn != Lin::Max) return {1, e};
  std::int64_t g = 0;
  for (std::int64_t v : e.sv) g = std::gcd(g, v < 0 ? -v : v);
  for (std::int64_t v : e.lv) g = std::gcd(g, v < 0 ? -v : v);
  g = std::gcd(g, e.c < 0 ? -e.c : e.c);
  if (g <= 1) return {1, e};
  Lin f = e;
  for (auto& v : f.sv) v /= g;
  for (auto& v : f.lv) v /= g;
  f.c /= g;
  return {g, f};
}


/// The degree of a flat potential: the most factors that are not constants in one term.
std::size_t potDegree(const Pot& p) {
  auto constant = [](const Lin& f) {
    return std::all_of(f.sv.begin(), f.sv.end(), [](std::int64_t c) { return c == 0; }) &&
           std::all_of(f.lv.begin(), f.lv.end(), [](std::int64_t c) { return c == 0; });
  };
  std::size_t d = p.es.empty() ? 0 : 1;
  for (const auto& t : p.po)
    d = std::max<std::size_t>(d, std::count_if(t.second.begin(), t.second.end(), [&](const Lin& f) { return !constant(f); }));
  return d;
}

/// A sample point of the premises `prem` where `w + B <= A` is false, if one of those near 0 shows it
/// (`samplePoints`; its last entry: where the logical variables start): then no certificate exists,
/// and `polyCertificate`, which may take long to fail, need not be asked.
std::optional<std::vector<double>> refutedNear(const Assn& prem, std::uint64_t w, const Pot& B, const Pot& A);

/// Every comparison of `b` proved for the flat potentials `v` as the certificate will prove it
/// (`polyCertificate`); for a search without call terms and without substitutions in `A`.
bool provedAll(const Builder& b, const std::vector<Pot>& v, std::uint64_t scale = 1) {
  for (const Ob& o : b.obs) {
    if (o.A.sub || !o.extra.empty()) return false;
    Pot Bv = v[o.B.slot];
    if (o.B.sub) {
      for (Lin& e : Bv.es) e = substT(e, o.B.x, o.B.a);
      for (auto& t : Bv.po)
        for (Lin& e : t.second) e = substT(e, o.B.x, o.B.a);
    }
    std::string pw;
    const bool refuted = refutedNear(o.prem, o.w * scale, Bv, v[o.A.slot]).has_value();
    if (refuted) pw = "false at a sample point";
    if (refuted || !polyCertificate(o.prem, o.w * scale, toPP({}, Bv), toPP({}, v[o.A.slot]), &pw)) {
      if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "PROVEDALL fails (comparison %zu, scale %llu, w %llu): %s\n",
                     static_cast<std::size_t>(&o - b.obs.data()), (unsigned long long)scale, (unsigned long long)o.w, pw.c_str());
      return false;
    }
  }
  return true;
}

/// The answer of a linear program snapped to fractions may miss a comparison by a few units of the
/// divisor (`scale`): floating point (TACLeBench `ludcmp_test`'s nests, 1 in 22,308 at `n = 99`).
/// Each comparison not proved gets the smallest power of two up to `8 scale` added to the constant
/// of its larger side that proves it, and the comparisons with that slot on their smaller side are
/// proved again (the constants propagate towards the entry); `v` changed only when all are proved. The number grows by a few
/// units at most; the certificates prove every comparison as before.
bool repairConstants(const Builder& b, std::vector<Pot>& v, std::uint64_t scale) {
  std::vector<Pot> r = v;
  auto proves = [&](const Ob& o, const Pot& A) {
    Pot Bv = r[o.B.slot];
    if (o.B.sub) {
      for (Lin& e : Bv.es) e = substT(e, o.B.x, o.B.a);
      for (auto& t : Bv.po)
        for (Lin& e : t.second) e = substT(e, o.B.x, o.B.a);
    }
    if (refutedNear(o.prem, o.w * scale, Bv, A)) return std::shared_ptr<const CaseTreeC>();
    return polyCertificate(o.prem, o.w * scale, toPP({}, Bv), toPP({}, A), nullptr);
  };
  // a worklist: raising the constant of a slot can only break the comparisons where it is the
  // smaller side
  std::vector<std::vector<std::size_t>> below(static_cast<std::size_t>(b.slots));
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (o.A.sub || !o.extra.empty()) return false;
    below[static_cast<std::size_t>(o.B.slot)].push_back(k);
  }
  std::vector<std::size_t> work;
  std::vector<bool> queued(b.obs.size(), true);
  for (std::size_t k = b.obs.size(); k-- > 0;) work.push_back(k);
  std::uint64_t added = 0;
  std::size_t proofs = 0;
  const std::size_t maxProofs = 2 * b.obs.size() + 256;  // a repair is for a few comparisons
  while (!work.empty()) {
    const std::size_t k = work.back();
    work.pop_back();
    queued[k] = false;
    const Ob& o = b.obs[k];
    if (++proofs > maxProofs) return false;
    if (proves(o, r[o.A.slot])) continue;
    if (o.A.slot == o.B.slot) return false;
    // one unit first (most often enough), then the largest constant (a comparison it does not prove
    // is no rounding loss: given up at once), then the smallest power of two by bisection
    auto provesWith = [&](int e) {
      Pot A = r[o.A.slot];
      A.k += std::uint64_t{1} << e;
      ++proofs;
      return proves(o, A);
    };
    int hi = 0;
    while ((std::uint64_t{1} << (hi + 1)) <= 8 * scale && hi < 60) ++hi;
    int lo = 0;  // not proved with 2^lo
    if (provesWith(0)) hi = 0, lo = -1;  // most often one unit is missing
    else if (hi == 0 || !provesWith(hi)) return false;
    while (hi - lo > 1) {
      if (proofs > maxProofs) return false;
      const int mid = (lo + hi) / 2;
      (provesWith(mid) ? hi : lo) = mid;
    }
    r[o.A.slot].k += std::uint64_t{1} << hi, added += std::uint64_t{1} << hi;
    for (std::size_t q : below[static_cast<std::size_t>(o.A.slot)])
      if (!queued[q]) queued[q] = true, work.push_back(q);
  }
  if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1' && added > 0)
    std::fprintf(stderr, "REPAIR constants: %llu added over the divisor %llu (%zu proofs)\n", (unsigned long long)added,
                 (unsigned long long)scale, proofs);
  v = std::move(r);
  return true;
}

/// Every comparison proved, else proved after `repairConstants` (which then changes `v`).
bool provedOrRepaired(const Builder& b, std::vector<Pot>& v, std::uint64_t scale) {
  return provedAll(b, v, scale) || (scale > 1 && repairConstants(b, v, scale));
}

/// Polynomial potentials (flat: `k`, `es`, `po`; Lean `QPot`, Paper I `prop:pot-poly`), in the
/// manner of Carbonneaux et al. (CAV 2017): at each slot, the terms whose variables have a value
/// there (`terms`) times products of at most `deg` multipliers (`mults`), and those products
/// alone; one linear program (HiGHS, `BigLp`) chooses every coefficient together with the weights
/// of every comparison's certificate (`polyConstraints`), the potential at the entry as small as
/// possible. The slots are those of `solveL`: a slot defined by one comparison is the next one's
/// potential plus its cost. The answer is rounded to fractions; the certificates prove it again.
/// A test of `refit`'s linear program before it is solved (a necessary condition): the comparisons
/// `w + B <= A` required only at whole points that satisfy each one's premises, a linear program
/// over the potentials' coefficients alone, with no certificate weights. A certificate proves its
/// comparison at every whole point of its premises, so if this program has no solution, neither
/// has `refit`'s (the coefficients of both are at least 0). On large programs whose templates do
/// not fit, it answers in a fraction of the time (TACLeBench `minver`: 46 of 64 such programs).
/// The points: interval bounds propagated through the premises, then the variables fixed one by
/// one (at the least, largest or middle value of their interval, by a direction: none, each
/// variable up and down, then pseudo-random), within `kSampleBox` of 0 (larger values make the
/// program numerically hard: products of three factors). Points are cached by premises.
constexpr int kSamplePoints = 30;
constexpr double kSampleBox = 20;
/// The sample program's limits; stopped there, it gives no answer and the full program is solved,
/// so they change the time only, never the result. Iterations: at most `kSampleIterations` and
/// `kSampleWork` iterations times nonzeros (its refutations took at most 2,007 iterations and
/// 5.4e8 work). Seconds: a backstop for programs where HiGHS is slow per iteration (TPDB
/// `Pure3Phase`: 25 ms an iteration on 58,000 nonzeros). No retry of a numerical failure.
constexpr long kSampleIterations = 3000;
constexpr double kSampleWork = 1e9;
constexpr double kSampleSeconds = 2;
constexpr std::size_t kSampleMinVars = 2000;  ///< `refit` programs below this many unknowns are solved directly
thread_local std::map<std::string, std::vector<std::vector<double>>> gSamplePoints;
/// Programs of `refit` found without a solution, by `BigLp::matrixKey`: how many times, and the
/// proof (multipliers of the rows) once it came twice.
struct RaySeen {
  int infeasible = 0;
  std::uint64_t program = 0;  ///< the last of them (`BigLp::programKey`): the same again has none either
  long iters = 0;  ///< ... and what its solve used, charged again to the limits by work when it is reused
  std::vector<double> ray;
};
thread_local std::map<std::uint64_t, RaySeen> gRays;
/// The growing search of `refit` (after Gonnord, Monniaux and Radanne, PLDI 2015): the comparisons are
/// required at sample points alone; each point where the answer does not satisfy one is added and
/// the program solved again. It only rules programs out: no answer at the points, none for the whole
/// program with the conditions of the certificates (`polyConstraints`, thousands of unknowns).
enum class AtPoints { Off, Only, Done };  ///< `refit` by points: not tried, being tried, tried
thread_local AtPoints gAtPoints = AtPoints::Off;
// (programs ruled out by added points, 2027-01-01: 7 of 341, each within 4 solves and iterations of
// 0.08 times its rows and unknowns; without these limits TPDB `nestedLoop` took twice as long)
constexpr int kLazySolves = 8;           ///< solves of one program grown by points
constexpr long kLazyGrowth = 4;          ///< their iterations: at most rows and unknowns divided by this, and 500
constexpr double kLazyTol = 1e-7;        ///< a row (entries at most 1) missed by more is refuted
constexpr std::size_t kLazyPerRound = 3;  ///< points added per comparison and solve
constexpr double kLazyBoxes[] = {200, 3000};  ///< farther points, tried once those near 0 hold
constexpr double kLazySpan = 1e-6;       ///< a farther point whose row has entries smaller than this times its largest is left out: below the solver's tolerance

/// Whole points that satisfy the premises, within `box` of 0 (`sampleCheck`), kept by premises.
const std::vector<std::vector<double>>& samplePoints(const Assn& prem, std::size_t nx, std::size_t ng, double box) {
  auto& cache = gSamplePoints;
  std::string key = std::to_string(nx) + "/" + std::to_string(ng) + "/" + std::to_string(static_cast<long>(box));
  for (const Lin& f : prem) {
    key += "|";
    for (std::int64_t v : f.sv) key += std::to_string(v) + ",";
    key += ";";
    for (std::int64_t v : f.lv) key += std::to_string(v) + ",";
    key += ";" + std::to_string(f.c);
  }
  auto it = cache.find(key);
  if (it != cache.end()) return it->second;
  std::vector<std::vector<double>> out;
  std::vector<char> used(nx + ng, 0);
  for (const Lin& f : prem) {
    for (std::size_t i = 0; i < f.sv.size(); ++i) used[i] = used[i] || f.sv[i] != 0;
    for (std::size_t j = 0; j < f.lv.size(); ++j) used[nx + j] = used[nx + j] || f.lv[j] != 0;
  }
  std::vector<std::vector<double>> dirs{std::vector<double>(nx + ng, 0.0)};
  for (std::size_t i = 0; i < nx + ng; ++i)
    if (used[i])
      for (double sg : {1.0, -1.0}) {
        std::vector<double> d(nx + ng, 0.0);
        d[i] = sg;
        dirs.push_back(d);
      }
  std::uint64_t seed = 0x9E3779B97F4A7C15ULL * (prem.size() + 1);
  while (static_cast<int>(dirs.size()) < kSamplePoints) {
    std::vector<double> d(nx + ng, 0.0);
    for (std::size_t i = 0; i < nx + ng; ++i) {
      seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
      d[i] = static_cast<double>(static_cast<std::int64_t>((seed >> 33) % 5) - 2);
    }
    dirs.push_back(d);
  }
  if (static_cast<int>(dirs.size()) > std::max(kSamplePoints, 1)) dirs.resize(static_cast<std::size_t>(std::max(kSamplePoints, 1)));
  // without a solver: interval bounds propagated through the premises (`sum a x + c <= 0`),
  // then the variables fixed one by one at a value of their interval (least, largest or middle
  // by the direction's sign), propagating again; a point kept if every premise holds
  const std::size_t nv = nx + ng;
  auto coef = [&](const Lin& f, std::size_t v) -> double {
    if (v < nx) return v < f.sv.size() ? static_cast<double>(f.sv[v]) : 0.0;
    return v - nx < f.lv.size() ? static_cast<double>(f.lv[v - nx]) : 0.0;
  };
  auto propagate = [&](std::vector<double>& lo, std::vector<double>& hi) {
    for (int round = 0; round < 8; ++round) {
      bool changed = false;
      for (const Lin& f : prem) {
        // sum a x <= -c: each variable's bound from the others' least contributions
        double rest = -static_cast<double>(f.c), minSum = 0;
        int inf = 0;
        for (std::size_t v = 0; v < nv; ++v) {
          const double a = coef(f, v);
          if (a == 0) continue;
          const double m = a > 0 ? a * lo[v] : a * hi[v];
          if (std::isinf(m)) ++inf; else minSum += m;
        }
        if (inf > 1) continue;
        for (std::size_t v = 0; v < nv; ++v) {
          const double a = coef(f, v);
          if (a == 0) continue;
          const double mv = a > 0 ? a * lo[v] : a * hi[v];
          if (std::isinf(mv) ? inf != 1 : inf != 0) continue;
          const double others = std::isinf(mv) ? minSum : minSum - mv;
          const double bnd = (rest - others) / a;
          if (a > 0) {
            const double nb = std::floor(bnd + 1e-9);
            if (nb < hi[v]) hi[v] = nb, changed = true;
          } else {
            const double nb = std::ceil(bnd - 1e-9);
            if (nb > lo[v]) lo[v] = nb, changed = true;
          }
        }
      }
      if (!changed) break;
    }
    for (std::size_t v = 0; v < nv; ++v)
      if (lo[v] > hi[v]) return false;
    return true;
  };
  std::vector<double> lo0(nv, -box), hi0(nv, box);
  if (propagate(lo0, hi0))
    for (const std::vector<double>& d : dirs) {
      std::vector<double> lo = lo0, hi = hi0;
      bool ok = true;
      for (std::size_t v = 0; v < nv && ok; ++v) {
        const double x = d[v] > 0 ? hi[v] : d[v] < 0 ? lo[v] : std::floor((lo[v] + hi[v]) / 2);
        lo[v] = hi[v] = x;
        ok = propagate(lo, hi);
      }
      if (!ok) continue;
      bool holds = true;
      for (const Lin& f : prem) {
        double e = static_cast<double>(f.c);
        for (std::size_t v = 0; v < nv; ++v) e += coef(f, v) * lo[v];
        holds = holds && e <= 1e-9;
      }
      if (holds && std::find(out.begin(), out.end(), lo) == out.end()) out.push_back(lo);
    }
  return cache.emplace(key, std::move(out)).first->second;
}

/// The value of a factor (Lean `Fac`) at a point.
double factorAt(const Lin& f, const std::vector<double>& xs, const std::vector<double>& gs) {
  double v = static_cast<double>(f.c);
  for (std::size_t i = 0; i < f.sv.size(); ++i) v += static_cast<double>(f.sv[i]) * (i < xs.size() ? xs[i] : 0.0);
  for (std::size_t j = 0; j < f.lv.size(); ++j) v += static_cast<double>(f.lv[j]) * (j < gs.size() ? gs[j] : 0.0);
  if (f.fn != Lin::Max) {  // a power, a logarithm
    if (f.fn == Lin::Pow) return std::pow(static_cast<double>(f.base), std::max(0.0, v));
    double q = std::floor(std::max(0.0, v) / std::max(1.0, factorAt(f.alts.at(0), xs, gs))), k = 0;
    for (; q >= static_cast<double>(f.base); q = std::floor(q / static_cast<double>(f.base))) ++k;
    return k;
  }
  for (const Lin& g : f.alts) v = std::max(v, factorAt(g, xs, gs));
  return std::max(0.0, v);
}

/// The comparison `w + B <= A` at one point, as a row over the coefficients (`row >= 0`), scaled to
/// entries of at most 1.
LinX rowAt(const Ob& o, const SymPot& B, const SymPot& A, std::size_t nx, const std::vector<double>& x) {
  const std::vector<double> xs(x.begin(), x.begin() + static_cast<long>(nx)), gs(x.begin() + static_cast<long>(nx), x.end());
  LinX row(-static_cast<double>(o.w));
  for (const double m : {1.0, -1.0}) {
    const SymPot& p = m > 0 ? A : B;
    row.add(p.k, m);
    for (const SymTerm& t : p.ts) {
      double v = 1;
      for (const Lin& f : t.fs)
        if (v != 0) v *= factorAt(f, xs, gs);
      if (v != 0) row.add(t.q, m * v);
    }
  }
  double top = 0;
  for (auto it = row.c.begin(); it != row.c.end();) {
    if (it->second == 0) it = row.c.erase(it);
    else top = std::max(top, std::abs(it->second)), ++it;
  }
  if (top > 1) {
    LinX r;
    r.add(row, 1 / top);
    return r;
  }
  return row;
}
/// The numbers of program and logical variables that a comparison mentions.
std::pair<std::size_t, std::size_t> widthOf(const Ob& o, const SymPot& B, const SymPot& A) {
  std::size_t nx = 0, ng = 0;
  std::function<void(const Lin&)> see = [&](const Lin& f) {
    nx = std::max(nx, f.sv.size()), ng = std::max(ng, f.lv.size());
    for (const Lin& g : f.alts) see(g);
  };
  for (const Lin& f : o.prem) see(f);
  for (const SymPot* p : {&A, &B})
    for (const SymTerm& t : p->ts)
      for (const Lin& f : t.fs) see(f);
  return {nx, ng};
}

std::optional<std::vector<double>> refutedNear(const Assn& prem, std::uint64_t w, const Pot& B, const Pot& A) {
  const CostScope cost("points before proofs");
  // (cells: what ties a quotient or a logarithm to its variables is no premise, and a point may
  // give it a value that it never has)
  if (const ArraysC* ac = currentArrays(); ac && !ac->empty()) return std::nullopt;
  if (!B.hi.empty() || !B.ex.empty() || !B.mo.empty() || !B.lg.empty() || !A.hi.empty() || !A.ex.empty() || !A.mo.empty() || !A.lg.empty())
    return std::nullopt;
  std::size_t nx = 0, ng = 0;
  std::function<void(const Lin&)> see = [&](const Lin& f) {
    nx = std::max(nx, f.sv.size()), ng = std::max(ng, f.lv.size());
    for (const Lin& g : f.alts) see(g);
  };
  for (const Lin& f : prem) see(f);
  for (const Pot* p : {&A, &B}) {
    for (const Lin& f : p->es) see(f);
    for (const auto& t : p->po)
      for (const Lin& f : t.second) see(f);
  }
  auto value = [&](const Pot& p, const std::vector<double>& xs, const std::vector<double>& gs) {
    double v = static_cast<double>(p.k);
    for (const Lin& f : p.es) v += factorAt(f, xs, gs);
    for (const auto& [q, fs] : p.po) {
      double t = static_cast<double>(q);
      for (const Lin& f : fs)
        if (t != 0) t *= factorAt(f, xs, gs);
      v += t;
    }
    return v;
  };
  for (const double box : {kSampleBox, kLazyBoxes[0]})
    for (const std::vector<double>& x : samplePoints(prem, nx, ng, box)) {
      const std::vector<double> xs(x.begin(), x.begin() + static_cast<long>(nx)), gs(x.begin() + static_cast<long>(nx), x.end());
      const double a = value(A, xs, gs), b = value(B, xs, gs) + static_cast<double>(w);
      if (b - a > 0.5 && b - a > 1e-12 * b) {  // (whole numbers: beyond what rounding in `double` explains)
        std::vector<double> r = x;
        r.push_back(static_cast<double>(nx));
        return r;
      }
    }
  return std::nullopt;
}

/// With `into`: no solve; the rows of the comparisons not in `skip` are added to `*into`, over its own
/// variables (the lazy search, `gAtPoints`).
BigLp::Result sampleCheck(const Builder& b, const std::vector<SymPot>& sl, const std::vector<SymPot>& Bs,
                          std::string* info, BigLp* into = nullptr, const std::set<std::size_t>* skip = nullptr) {
  const CostScope cost(into ? "products: sample rows" : "products: sample");
  if (gSamplePoints.size() > 20000) gSamplePoints.clear();
  BigLp own;
  BigLp& slp = into ? *into : own;
  std::map<int, int> vmap;  // refit's coefficient -> slp's
  auto mapX = [&](const LinX& e, double m, LinX& out) {
    for (const auto& [v, x] : e.c) {
      if (into) {
        out.c[v] += m * x;
        continue;
      }
      auto it = vmap.find(v);
      if (it == vmap.end()) it = vmap.emplace(v, slp.var()).first;
      out.c[it->second] += m * x;
    }
    out.k += m * e.k;
  };
  auto potAt = [&](const SymPot& p, double m, const std::vector<double>& xs, const std::vector<double>& gs, LinX& out) {
    mapX(p.k, m, out);
    for (const SymTerm& t : p.ts) {
      double v = 1;
      for (const Lin& f : t.fs) v *= factorAt(f, xs, gs);
      if (v != 0) mapX(t.q, m * v, out);
    }
  };
  long pts = 0;
  std::vector<std::pair<std::size_t, std::vector<double>>> rowOf;  // each row's comparison and point
  auto pointsOf = [&](const Assn& prem, std::size_t nx, std::size_t ng) -> const std::vector<std::vector<double>>& {
    return samplePoints(prem, nx, ng, kSampleBox);
  };
  for (std::size_t k = 0; k < Bs.size(); ++k) {
    if (skip && skip->count(k)) continue;
    const Ob& o = b.obs[k];
    const SymPot& B = Bs[k];
    const SymPot& A = sl[o.A.slot];
    const auto [nx, ng] = widthOf(o, B, A);
    if (into) {
      for (const std::vector<double>& x : pointsOf(o.prem, nx, ng)) slp.geq(rowAt(o, B, A, nx, x));
      continue;
    }
    for (const std::vector<double>& x : pointsOf(o.prem, nx, ng)) {
      std::vector<double> xs(x.begin(), x.begin() + static_cast<long>(nx)), gs(x.begin() + static_cast<long>(nx), x.end());
      LinX row(-static_cast<double>(o.w));
      potAt(A, 1, xs, gs, row);
      potAt(B, -1, xs, gs, row);
      slp.geq(row);
      rowOf.push_back({k, x});
      ++pts;
    }
  }
  if (into) return BigLp::Result::Unknown;
  long iters = 0;
  const long limit = std::min<long>(kSampleIterations,
                                    static_cast<long>(kSampleWork / static_cast<double>(std::max<std::size_t>(slp.nonzeros(), 1))));
  const BigLp::Result r = slp.solve(std::max<long>(limit, 1), kSampleSeconds, nullptr, &iters, nullptr, false);
  // diagnosis (`CROSSCHECK_SAMPLE_WHY=1`): the comparisons that the proof of no solution combines,
  // with the weight of each and the point of its largest row: those whose shapes cannot meet
  if (const char* d = std::getenv("CROSSCHECK_SAMPLE_WHY"); r == BigLp::Result::Infeasible && d && *d == '1') {
    std::vector<double> y;
    if (slp.farkasRay(kSampleIterations, kSampleSeconds, y)) {
      std::map<std::size_t, std::pair<double, std::size_t>> byOb;  // comparison -> total, largest row
      for (std::size_t i = 0; i < y.size() && i < rowOf.size(); ++i) {
        if (std::abs(y[i]) < 1e-9) continue;
        auto& e = byOb[rowOf[i].first];
        if (std::abs(y[i]) > (e.first == 0 ? 0 : std::abs(y[e.second]))) e.second = i;
        e.first += std::abs(y[i]);
      }
      std::fprintf(stderr, "WHY %zu comparisons in the proof of no solution\n", byOb.size());
      for (const auto& [k, e] : byOb) {
        const Ob& o = b.obs[k];
        std::fprintf(stderr, "WHY  comparison %zu: slot %d -> %d, cost %llu, weight %.3g, at", k, o.A.slot, o.B.slot,
                     static_cast<unsigned long long>(o.w), e.first);
        for (double v : rowOf[e.second].second) std::fprintf(stderr, " %g", v);
        std::fprintf(stderr, "\n");
        std::string pr, ta, tb;
        for (const Lin& f : o.prem) pr += linString(f, {}) + " <= 0; ";
        auto terms = [](const SymPot& p) {
          std::string t;
          for (const SymTerm& u : p.ts) {
            t += "(";
            for (const Lin& f : u.fs) t += linString(f, {}) + " ";
            t += ") ";
          }
          return t;
        };
        if (o.B.sub) pr += " [x" + std::to_string(o.B.x) + " := " + linString(toLin(o.B.a), {}) + "]";
        std::fprintf(stderr, "WHY    premises %s\nWHY    before: %s\nWHY    after: %s\n", pr.c_str(),
                     terms(sl[o.A.slot]).c_str(), terms(Bs[k]).c_str());
      }
    } else {
      std::fprintf(stderr, "WHY no proof obtained\n");
    }
  }
  if (info) {
    char buf[160];
    std::snprintf(buf, sizeof buf, "%zu coefficients, %ld points, %zu nonzeros, %ld iterations", vmap.size(), pts,
                  slp.nonzeros(), iters);
    *info = buf;
  }
  return r;
}
/// What `refit` reuses in the current `RefitCacheScope` (one graph certificate or one
/// `synthesizePotentials`): the refinements for precision often build and solve the very same
/// programs again (`deep1`, a function of `analyse_other`'s size: two programs of about 40 s each
/// to build, found too large or without a certificate, then one of 11 s to build and 112 s to
/// solve, in each of three attempts). Only the time changes:
/// - a program built (`RefitBuilt`), by `refitKey`: an exact serialization of everything the
///   building reads (the comparisons, slots, frames, recursive cap, the arguments, and the
///   thread's settings it reads: products of summed loop counts, their size limit, flows,
///   `gEqProducts`, the arrays' cells); the same key builds the same program, or fails the same
///   way. What comes after (the size limit, sample test, rays, costs, solve, rounding, proofs,
///   the work charged, the retries) runs again on it as before;
/// - a solve (`RefitSolved`): only for the same program bit for bit (`BigLp::sameProgram`:
///   matrix, bounds, costs) and the same limits (iterations, retries after a numerical failure),
///   and only when no clock stopped it: HiGHS, on one thread, then gives the same answer again.
struct RefitBuilt {
  int outcome = 0;     ///< `buildProgram`'s
  bool wrote = false;  ///< ... with this reason
  std::string why;
  std::size_t nShapes = 0, nvars = 0;
  bool nestUsed = false;
  BigLp lp;  ///< (built and within the size limit only)
  std::vector<SymPot> sl;
  std::vector<std::size_t> rowStart;
};
struct RefitSolved {
  BigLp lp;
  long iterLimit;
  bool retry;
  BigLp::Result res;
  std::vector<double> x;
  long iters;
  bool stopped;  ///< stopped by the clock: the same program would be stopped again
  double seconds;
  bool interior;  ///< by `BigLp::solveInterior`
};
struct RefitCache {
  int depth = 0;
  std::size_t nonzeros = 0;  ///< of the programs kept (a bound on the memory)
  std::map<std::string, RefitBuilt> built;
  std::multimap<std::uint64_t, RefitSolved> solved;  ///< by `BigLp::programKey`
  /// The linear searches' answers (`solveLBounded`), by two hashes and the length of all they read.
  struct Linear {
    std::optional<LSolution> r;
    bool none, wholeLost;
    bool stopped = false;  ///< by the clock (`gWideStops` counts them, also when the answer is reused)
  };
  std::map<std::tuple<std::size_t, std::uint64_t, std::size_t>, Linear> linear;
  void clear() { built.clear(), solved.clear(), nonzeros = 0; }
};
thread_local RefitCache gRefitCache;
constexpr std::size_t kRefitCacheNonzeros = 50000000;  ///< of the programs kept, at most; cleared beyond
constexpr std::size_t kRefitCacheEntries = 200;        ///< programs built kept, at most; cleared beyond
/// Below this many nonzeros a solve is made again rather than kept (cheap either way); a program
/// built is kept only when building it took at least this long (the measure decides only what is
/// kept, never what is reused: the key is exact).
constexpr std::size_t kRefitCacheMinNonzeros = 100000;
constexpr double kRefitCacheMinSeconds = 0.5;

/// The key of `refit`'s program (`RefitBuilt`): an exact serialization of what its building reads
/// (and its costs: `pre`, `cutGuards`).
std::string refitKey(const Builder& b, int A0, int Bz, const std::set<std::size_t>& known, const std::vector<Lin>& terms,
                     const std::vector<Lin>& mults, std::size_t deg, bool pairs, const Assn* pre) {
  std::string k;
  auto num = [&](std::int64_t v) { k.append(reinterpret_cast<const char*>(&v), sizeof v); };
  auto vec = [&](const Vec& v) {
    num(static_cast<std::int64_t>(v.size()));
    for (std::int64_t x : v) num(x);
  };
  std::function<void(const Lin&)> lin = [&](const Lin& e) {
    vec(e.sv), vec(e.lv), num(e.c), num(e.fn), num(e.base), num(static_cast<std::int64_t>(e.alts.size()));
    for (const Lin& f : e.alts) lin(f);
  };
  auto lins = [&](const std::vector<Lin>& es) {
    num(static_cast<std::int64_t>(es.size()));
    for (const Lin& e : es) lin(e);
  };
  auto pexp = [&](const PExp& e) { vec(e.sv); num(e.c); };
  auto term = [&](const Term& t) {
    num(t.slot);
    num(t.sub);
    if (t.sub) num(static_cast<std::int64_t>(t.x)), pexp(t.a);
  };
  auto arrays = [&](const ArraysC* a) {
    num(a ? 1 : 0);
    if (!a) return;
    num(static_cast<std::int64_t>(a->cells.size()));
    for (const CellC& c : a->cells) num(static_cast<std::int64_t>(c.code)), num(static_cast<std::int64_t>(c.arr)), pexp(c.idx), pexp(c.den), num(c.base);
    num(static_cast<std::int64_t>(a->pres.size()));
    for (const ArrPreC& p : a->pres) {
      num(static_cast<std::int64_t>(p.elems.size()));
      for (const auto& [arr, off] : p.elems) num(static_cast<std::int64_t>(arr)), num(off);
      lins(p.guards);
      lin(p.fact);
    }
  };
  num(A0), num(Bz), num(static_cast<std::int64_t>(deg)), num(pairs), num(b.slots), num(b.cutGuards);
  num(static_cast<std::int64_t>(known.size()));
  for (std::size_t x : known) num(static_cast<std::int64_t>(x));
  lins(terms);
  lins(mults);
  num(pre ? 1 : 0);
  if (pre) lins(*pre);
  num(static_cast<std::int64_t>(b.obs.size()));
  for (const Ob& o : b.obs) {
    lins(o.prem);
    num(static_cast<std::int64_t>(o.w));
    term(o.B), term(o.A);
    num(static_cast<std::int64_t>(o.extra.size()));
    for (const auto& [q, e] : o.extra) num(static_cast<std::int64_t>(q)), lin(e);
    num(static_cast<std::int64_t>(o.extra2.size()));
    for (const auto& [q, e1, e2] : o.extra2) num(static_cast<std::int64_t>(q)), lin(e1), lin(e2);
    num(o.keptFrom), num(o.cut), num(static_cast<std::int64_t>(o.premN)), num(std::llround(gMargin * 1e6));
  }
  num(gWide ? 1 : 0), num(static_cast<std::int64_t>(gWeightUnits));
  num(gFixedSlots ? static_cast<std::int64_t>(gFixedSlots->size()) : -1);
  if (gFixedSlots)
    for (const auto& [s, p] : *gFixedSlots) {
      num(static_cast<std::int64_t>(p.po.size()));
      for (const auto& [q, fs] : p.po) num(static_cast<std::int64_t>(q)), lins(fs);
      num(s), num(static_cast<std::int64_t>(p.k)), lins(p.es), num(static_cast<std::int64_t>(p.lg.size()));
      for (const LgTermC& t : p.lg) num(static_cast<std::int64_t>(t.q)), lin(t.e), lin(t.d), num(t.base);
    }
  num(static_cast<std::int64_t>(b.frames.size()));
  for (const Builder::FrameC& f : b.frames) {
    num(f.B0), num(f.Bf);
    num(static_cast<std::int64_t>(f.xs.size()));
    for (std::size_t x : f.xs) num(static_cast<std::int64_t>(x));
  }
  num(static_cast<std::int64_t>(b.zeroSv.size()));
  for (const auto& [s, x] : b.zeroSv) num(s), num(static_cast<std::int64_t>(x));
  num(b.rec && b.rec->cap ? 1 : 0);
  if (b.rec && b.rec->cap) {
    const SB& c = *b.rec->cap;
    num(static_cast<std::int64_t>(c.c));
    num(static_cast<std::int64_t>(c.co.size()));
    for (std::uint64_t v : c.co) num(static_cast<std::int64_t>(v));
    num(static_cast<std::int64_t>(c.q.size()));
    for (const QT& t : c.q) num(static_cast<std::int64_t>(t.a)), num(static_cast<std::int64_t>(t.i)), num(static_cast<std::int64_t>(t.j));
    lins(b.rec->pre);
  }
  num(gNestShapes ? 1 : 0);
  if (gNestShapes) {
    num(static_cast<std::int64_t>(gNestShapes->size()));
    for (const std::vector<Lin>& fs : *gNestShapes) lins(fs);
  }
  num(gLargeNest), num(gLargePairs), num(gMoreTerms), num(gLargerFlows), num(gEqProducts), num(gMoreCases), num(gMatchTerms);
  arrays(gArrays);
  arrays(currentArrays());
  return k;
}

/// What a linear program of a `WideScope` used, taken from what is left (all of it after a numerical
/// failure of a large one).
void chargeWide(const BigLp& lp, BigLp::Result res, long used, long iterLimit) {
  if (!gWide) return;
  gWideWork -= static_cast<double>(used) * static_cast<double>(lp.nonzeros());
  if (res == BigLp::Result::Unknown && used < iterLimit && lp.vars() >= kWideLarge) gWideWork = 0;
}

/// `lp.solve(...)`, or the answer of the same solve made before in the current `RefitCacheScope`.
BigLp::Result solveCached(const BigLp& lp, long iterLimit, double seconds, std::vector<double>* x, long* iters,
                          bool* stopped, bool retry, bool* reused, bool interior = false) {
  static const bool noCache = std::getenv("CROSSCHECK_NO_REFIT_CACHE") != nullptr;
  *reused = false;
  const bool use = gRefitCache.depth > 0 && !noCache && lp.nonzeros() >= kRefitCacheMinNonzeros;
  std::uint64_t key = 0;
  if (use) {
    key = lp.programKey();
    for (auto [it, end] = gRefitCache.solved.equal_range(key); it != end; ++it) {
      const RefitSolved& v = it->second;
      if (v.iterLimit == iterLimit && v.retry == retry && v.interior == interior && (!v.stopped || v.seconds == seconds) && v.lp.sameProgram(lp)) {
        *reused = true;
        if (x) *x = v.x;
        if (iters) *iters = v.iters;
        if (stopped) *stopped = v.stopped;
        return v.res;
      }
    }
  }
  std::vector<double> xs;
  long used = 0;
  bool stop = false;
  const BigLp::Result res = interior ? lp.solveInterior(iterLimit, seconds, &xs, &used, &stop)
                                     : wideMode() ? lp.solveScaled(iterLimit, seconds, &xs, &used, &stop)
                                     : lp.solve(iterLimit, seconds, &xs, &used, &stop, retry);
  // (a solve stopped by the clock too: analyse_other's 204-shape program ran to the clock three
  // times in one certificate, about 600 s CPU)
  chargeWide(lp, res, used, iterLimit);
  if (use) {
    if (gRefitCache.nonzeros + lp.nonzeros() > kRefitCacheNonzeros) gRefitCache.clear();
    gRefitCache.solved.emplace(key, RefitSolved{lp, iterLimit, retry, res, xs, used, stop, seconds, interior});
    gRefitCache.nonzeros += lp.nonzeros();
  }
  if (x) *x = std::move(xs);
  if (iters) *iters = used;
  if (stopped) *stopped = stop;
  return res;
}

std::optional<std::vector<Pot>> refit(const Builder& b, int A0, int Bz, const std::set<std::size_t>& known,
                                      const std::vector<Lin>& terms, const std::vector<Lin>& mults,
                                      std::size_t deg, std::string* why, bool pairs = false,
                                      const Assn* pre = nullptr, std::uint64_t* scaleOut = nullptr) {
  // The comparisons at sample points alone first, growing by the points that the answer misses
  // (`gAtPoints`). No answer there: none for the whole program, which is then not built. Otherwise
  // the whole program is searched as if this had not run: it alone decides the potentials found.
  static const bool noPoints = std::getenv("CROSSCHECK_NO_LAZY") != nullptr;
  if (!noPoints && gAtPoints == AtPoints::Off && !gMatchTerms && !wideMode() && gMargin == 0 && b.frames.empty() && !b.rec &&
      std::all_of(b.obs.begin(), b.obs.end(), [](const Ob& o) {
        return !o.A.sub && o.extra.empty() && o.extra2.empty() && o.keptFrom < 0;
      })) {
    struct Mode { ~Mode() { gAtPoints = AtPoints::Off; } } mode;
    const double workLeft = gRefitWorkLeft;
    std::string w;
    gAtPoints = AtPoints::Only;
    refit(b, A0, Bz, known, terms, mults, deg, &w, pairs, pre, nullptr);
    if (w == "no polynomial potentials of these shapes") {
      // (a test, `CROSSCHECK_POINTS_CHECK=1`: the whole program too; it must have no answer)
      if (std::getenv("CROSSCHECK_POINTS_CHECK")) {
        gRefitWorkLeft = workLeft;
        gAtPoints = AtPoints::Done;
        std::uint64_t sc = scaleOut ? *scaleOut : 1;
        if (auto r = refit(b, A0, Bz, known, terms, mults, deg, nullptr, pairs, pre, scaleOut ? &sc : nullptr)) {
          std::size_t bad = 0;
          for (const Ob& o : b.obs) {
            Pot Bv = (*r)[o.B.slot];
            if (o.B.sub) {
              for (Lin& e : Bv.es) e = substT(e, o.B.x, o.B.a);
              for (auto& t : Bv.po)
                for (Lin& e : t.second) e = substT(e, o.B.x, o.B.a);
            }
            bad += refutedNear(o.prem, o.w * sc, Bv, (*r)[o.A.slot]).has_value();
          }
          std::fprintf(stderr, "POINTS CHECK FAILED: an answer of divisor %llu, %zu of %zu comparisons false at a point\n",
                       static_cast<unsigned long long>(sc), bad, b.obs.size());
        }
      }
      if (why) *why = w;
      return std::nullopt;
    }
    gRefitWorkLeft = workLeft;
    gAtPoints = AtPoints::Done;
    return refit(b, A0, Bz, known, terms, mults, deg, why, pairs, pre, scaleOut);
  }
  const bool lazy = gAtPoints == AtPoints::Only && !gMatchTerms;
  std::set<std::size_t> lazyDone;  // (then: the comparisons whose conditions are in the program, those term by term)
  CostScope cost("products: build", [&] { return refitKey(b, A0, Bz, known, terms, mults, deg, pairs, pre); });
  // frames (Lean `PCmd.frame`): the potential after a frame's body is derived from the one after
  // the frame (`Builder::FrameC`), not an unknown of its own
  std::map<int, const Builder::FrameC*> derivedOf;
  for (const Builder::FrameC& f : b.frames) derivedOf[f.B0] = &f;
  auto termTouches = [](const std::vector<Lin>& fs, const std::vector<std::size_t>& xs) {
    return std::any_of(fs.begin(), fs.end(), [&](const Lin& f) { return touches(f, xs); });
  };
  auto termOnly = [](const std::vector<Lin>& fs, const std::vector<std::size_t>& xs) {
    return std::all_of(fs.begin(), fs.end(), [&](const Lin& f) { return onlyInXs(f, xs); });
  };
  if (gWide && gWideWork <= 0) {
    if (why) *why = "the search gave up";
    return std::nullopt;
  }
  // the program (`RefitBuilt`), built here or reused
  const auto t0 = std::chrono::steady_clock::now();
  std::vector<std::vector<Lin>> shapes;
  bool nestUsed = false;  // a product of summed loop counts offered somewhere
  BigLp lp;
  std::vector<SymPot> sl(b.slots);
  std::vector<std::size_t> rowStart(b.obs.size() + 1, 0);  // diagnosis: each comparison's rows
  struct MatchOnly { bool was; ~MatchOnly() { gMatchTerms = was; } } matchOnly{gMatchTerms};
  // (debugging: the comparisons as flows only)
  auto matchOnlyNow = [&]() { if (std::getenv("CROSSCHECK_MATCH_ONLY") && gLargeNest && nestUsed) gMatchTerms = true; };
  auto limitOf = [&]() -> std::size_t {
    // (a program by flows: twice as large, its solve limited by work, `kFlowWork`)
    if (gMatchTerms && gLargerFlows) return 2 * kRefitWeights;
    return nestUsed ? (gLargeNest ? kRefitWeights : kNestWeights) : pairs ? pairWeights() : kRefitWeights;
  };
  auto sameFs = [](const std::vector<Lin>& x, const std::vector<Lin>& y) {
    return x.size() == y.size() && std::equal(x.begin(), x.end(), y.begin(), [](const Lin& a, const Lin& c) {
             return a == c;
           });
  };
  // the smaller potential of comparison `k`, with what its step adds
  auto smallerOf = [&](std::size_t k) {
    const Ob& o = b.obs[k];
    SymPot B = sl[o.B.slot];
    if (o.B.sub)
      for (SymTerm& t : B.ts)
        for (Lin& f : t.fs) f = substT(f, o.B.x, o.B.a);
    // a call: the callee's bound at the arguments (Lean `QPot.addCall`)
    for (const auto& [q, e] : o.extra) B.ts.push_back(SymTerm{LinX(static_cast<double>(q)), {e}});
    for (const auto& [q, e1, e2] : o.extra2) B.ts.push_back(SymTerm{LinX(static_cast<double>(q)), {e1, e2}});
    // a frame's entry: the kept part of the potential after it too (Lean `QPot.add`)
    if (o.keptFrom >= 0) {
      for (const Builder::FrameC& f : b.frames)
        if (f.Bf == o.keptFrom)
          for (const SymTerm& t : sl[o.keptFrom].ts)
            if (termTouches(t.fs, f.xs)) B.ts.push_back(t);
      B.k.add(sl[o.keptFrom].k);
    }
    return B;
  };
  // a program refused for its size or its cases, in the last retry of graph certificates
  // (`LargeNestScope`): built again with the unchanged terms matched first (`gMatchTerms`)
  auto matchedAgain = [&]() -> std::optional<std::optional<std::vector<Pot>>> {
    if (lazy || gMatchTerms || !gLargeNest || !nestUsed) return std::nullopt;
    if (std::getenv("CROSSCHECK_MATCH_ONLY")) return std::optional<std::vector<Pot>>{};  // (debugging: the flow alone)
    gMatchTerms = true;
    std::string w2;
    auto r = refit(b, A0, Bz, known, terms, mults, deg, &w2, pairs, pre, scaleOut);
    gMatchTerms = false;
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "REFIT with unchanged terms matched first: %s\n", r ? "found" : w2.c_str());
    if (r) return r;
    return std::nullopt;
  };
  // the comparison as a flow (`gMatchTerms`, below)
  auto flowCmp = [&](BigLp& lp, std::size_t k, const SymPot& B, const SymPot& A) {
    const Ob& o = b.obs[k];
    auto isConst = [](const Lin& f) {
      return std::all_of(f.sv.begin(), f.sv.end(), [](std::int64_t v) { return v == 0; }) &&
             std::all_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v == 0; });
    };
    // a linear part as a key, without trailing zeros: `[|sv|, sv..., lv...]`
    auto keyOf = [](const Vec& sv, const Vec& lv) {
      std::size_t n = sv.size();
      while (n > 0 && sv[n - 1] == 0) --n;
      std::size_t m = lv.size();
      while (m > 0 && lv[m - 1] == 0) --m;
      Vec r;
      r.reserve(1 + n + m);
      r.push_back(static_cast<std::int64_t>(n));
      r.insert(r.end(), sv.begin(), sv.begin() + static_cast<std::ptrdiff_t>(n));
      r.insert(r.end(), lv.begin(), lv.begin() + static_cast<std::ptrdiff_t>(m));
      return r;
    };
    // the bounds the premises give by one, two or three of them added (`L <= -c` for each linear part
    // `L`, the tightest `c`): a table looked up instead of a solver call per question
    std::unordered_map<Vec, std::int64_t, VecHash> implied;
    {
      auto note = [&](const Vec& sv, const Vec& lv, std::int64_t c) {
        auto [it, fresh] = implied.emplace(keyOf(sv, lv), c);
        if (!fresh && c > it->second) it->second = c;
      };
      for (std::size_t a = 0; a < o.prem.size(); ++a) {
        const Lin& p = o.prem[a];
        note(p.sv, p.lv, p.c);
        for (std::size_t c2 = a + 1; c2 < o.prem.size(); ++c2) {
          const Lin& q = o.prem[c2];
          note(vadd(p.sv, q.sv), vadd(p.lv, q.lv), p.c + q.c);
          if (o.prem.size() <= 40)  // (and three: `g0 >= x9 >= j + 1 >= 1`)
            for (std::size_t c3 = c2 + 1; c3 < o.prem.size(); ++c3) {
              const Lin& r = o.prem[c3];
              note(vadd(vadd(p.sv, q.sv), r.sv), vadd(vadd(p.lv, q.lv), r.lv), p.c + q.c + r.c);
            }
        }
      }
    }
    // `L + c' <= 0` implied for `L`'s linear part: the largest such `c'`
    auto impliedC = [&](const Vec& sv, const Vec& lv) -> std::optional<std::int64_t> {
      auto it = implied.find(keyOf(sv, lv));
      if (it == implied.end()) return std::nullopt;
      return it->second;
    };
    // the factors' linear parts (without the constant), numbered: `match` reads a pair of factors
    // through its two linear parts and the constants only
    std::unordered_map<Vec, int, VecHash> groupAt;
    std::vector<const Vec*> groupKey;
    auto groupOf = [&](const Lin& f) {
      auto [it, fresh] = groupAt.emplace(keyOf(f.sv, f.lv), static_cast<int>(groupKey.size()));
      if (fresh) groupKey.push_back(&it->first);
      return it->second;
    };
    auto groupsOf = [&](const std::vector<Lin>& fs) {
      std::vector<int> g;
      g.reserve(fs.size());
      for (const Lin& f : fs) g.push_back(groupOf(f));
      return g;
    };
    // for two linear parts `X != Y`: the implied constants of `X - Y` and of `Y - X`
    struct PairC {
      std::optional<std::int64_t> xy, yx;
    };
    std::unordered_map<std::uint64_t, PairC> pairAt;
    auto pairOf = [&](int X, int Y) -> const PairC& {
      const std::uint64_t key = (static_cast<std::uint64_t>(static_cast<std::uint32_t>(X)) << 32) | static_cast<std::uint32_t>(Y);
      if (auto it = pairAt.find(key); it != pairAt.end()) return it->second;
      const Vec& a = *groupKey[static_cast<std::size_t>(X)];
      const Vec& c = *groupKey[static_cast<std::size_t>(Y)];
      const std::size_t na = static_cast<std::size_t>(a[0]), nc = static_cast<std::size_t>(c[0]);
      const std::size_t la = a.size() - 1 - na, lc = c.size() - 1 - nc;
      Vec sv(std::max(na, nc), 0), lv(std::max(la, lc), 0);
      for (std::size_t i = 0; i < na; ++i) sv[i] += a[1 + i];
      for (std::size_t i = 0; i < nc; ++i) sv[i] -= c[1 + i];
      for (std::size_t i = 0; i < la; ++i) lv[i] += a[1 + na + i];
      for (std::size_t i = 0; i < lc; ++i) lv[i] -= c[1 + nc + i];
      PairC p;
      p.xy = impliedC(sv, lv);
      for (auto& v : sv) v = -v;
      for (auto& v : lv) v = -v;
      p.yx = impliedC(sv, lv);
      return pairAt.emplace(key, p).first->second;
    };
    // a demand's factor `x` (linear part `gx`) against A's `y`: 0 no pair, 1 equal, 2 a constant
    // gap, 3 `y = x + h` with `h >= 0` by one to three premises, 4 `x = y + h` likewise
    auto relOf = [&](int gx, const Lin& x, int gy, const Lin& y) -> int {
      if (gx == gy) return x.c == y.c ? 1 : 2;
      const PairC& p = pairOf(gx, gy);
      if (p.xy && (y.c - x.c) + *p.xy >= 0) return 3;
      if (p.yx && (x.c - y.c) + *p.yx >= 0) return 4;
      return 0;
    };
    // `x` (a demand's factors) against `y` (A's): each factor of `y` paired with one of `x`
    // differing by a constant, or larger by one premise (no credit, no debit); the pairs
    // `(position in y, y - x)` with a constant gap, the equal ones left out
    // (a factor larger in the demand by a linear amount `h >= 0`: `second` 0 and `h` set);
    // of the pairings with the fewest such pairs, the first in the order of permutations
    struct Sh {
      std::size_t first;
      std::int64_t second;
      std::optional<Lin> h;
      bool down = false;  // (`h` the amount by which the demand's factor is smaller)
    };
    using Shifts = std::vector<Sh>;
    auto match = [&](const std::vector<Lin>& x, const std::vector<int>& xg, const std::vector<Lin>& y,
                     const std::vector<int>& yg) -> std::optional<Shifts> {
      if (x.size() != y.size() || x.size() > 4) return std::nullopt;
      const std::size_t n = x.size();
      int rel[4][4];  // y[a] against x[j]
      for (std::size_t a = 0; a < n; ++a) {
        bool any = false;
        for (std::size_t j = 0; j < n; ++j) any = (rel[a][j] = relOf(xg[j], x[j], yg[a], y[a])) != 0 || any;
        if (!any) return std::nullopt;
      }
      std::array<std::size_t, 4> perm{0, 1, 2, 3}, bestPerm{};
      std::size_t bestN = 0;
      bool found = false;
      do {
        std::size_t cnt = 0;
        bool ok = true;
        for (std::size_t a = 0; a < n && ok; ++a) {
          const int r = rel[a][perm[a]];
          if (r == 0) ok = false;
          else if (r != 1) ++cnt;
        }
        if (ok && (!found || cnt < bestN)) found = true, bestN = cnt, bestPerm = perm;
      } while (std::next_permutation(perm.begin(), perm.begin() + static_cast<std::ptrdiff_t>(n)));
      if (!found) return std::nullopt;
      Shifts sh;
      for (std::size_t a = 0; a < n; ++a) {
        const Lin& xa = x[bestPerm[a]];
        switch (rel[a][bestPerm[a]]) {
          case 2: sh.push_back({a, y[a].c - xa.c, std::nullopt, false}); break;
          case 3: {  // y = x + h, h >= 0: a credit of `h R` when x >= 0
            Lin h = y[a];
            h.sv.resize(std::max(h.sv.size(), xa.sv.size()), 0);
            h.lv.resize(std::max(h.lv.size(), xa.lv.size()), 0);
            for (std::size_t i = 0; i < xa.sv.size(); ++i) h.sv[i] -= xa.sv[i];
            for (std::size_t i = 0; i < xa.lv.size(); ++i) h.lv[i] -= xa.lv[i];
            h.c -= xa.c;
            sh.push_back({a, 0, h, true});
            break;
          }
          case 4: {  // x = y + h, h >= 0: a debit of `h R`
            Lin h = xa;
            h.sv.resize(std::max(h.sv.size(), y[a].sv.size()), 0);
            h.lv.resize(std::max(h.lv.size(), y[a].lv.size()), 0);
            for (std::size_t i = 0; i < y[a].sv.size(); ++i) h.sv[i] -= y[a].sv[i];
            for (std::size_t i = 0; i < y[a].lv.size(); ++i) h.lv[i] -= y[a].lv[i];
            h.c -= y[a].c;
            sh.push_back({a, 0, h, false});
            break;
          }
          default: break;
        }
      }
      return sh;
    };
    // the terms (of A, or the pools) of each number of factors by the linear parts of their factors:
    // a demand is matched only against the terms with a factor that may pair with a given one of
    // its own (of the same linear part, or of one that differs by an implied linear part), in order
    struct TermIndex {
      std::array<std::unordered_map<int, std::vector<std::size_t>>, 5> at;  // terms with a factor of that part
      std::array<std::unordered_map<int, std::vector<int>>, 5> near;         // parts that may pair with it
    };
    auto indexAdd = [](TermIndex& ix, std::size_t t, const std::vector<int>& g) {
      if (g.empty() || g.size() > 4) return;
      for (int x : g) {
        std::vector<std::size_t>& v = ix.at[g.size()][x];
        if (v.empty() || v.back() != t) v.push_back(t);
      }
    };
    auto candidates = [&](TermIndex& ix, const std::vector<int>& xg, std::vector<std::size_t>& out) {
      out.clear();
      const std::size_t n = xg.size();
      if (n == 0 || n > 4) return;
      const auto& at = ix.at[n];
      auto nearOf = [&](int X) -> const std::vector<int>& {
        if (auto it = ix.near[n].find(X); it != ix.near[n].end()) return it->second;
        std::vector<int> r;
        for (const auto& [L, _] : at)
          if (L == X) r.push_back(L);
          else if (const PairC& p = pairOf(X, L); p.xy || p.yx) r.push_back(L);
        return ix.near[n].emplace(X, std::move(r)).first->second;
      };
      const std::vector<int>* pick = nullptr;
      std::size_t best = 0;
      for (int X : xg) {
        const std::vector<int>& r = nearOf(X);
        std::size_t tot = 0;
        for (int L : r) tot += at.find(L)->second.size();
        if (!pick || tot < best) pick = &r, best = tot;
        if (best == 0) return;
      }
      for (int L : *pick) {
        const auto& v = at.find(L)->second;
        out.insert(out.end(), v.begin(), v.end());
      }
      std::sort(out.begin(), out.end());
      out.erase(std::unique(out.begin(), out.end()), out.end());
    };
    std::map<std::pair<std::string, std::int64_t>, bool> atLeast;
    auto proves = [&](const Lin& f, std::int64_t d) {  // f >= d from the premises
      auto key = std::make_pair(linString(f, {}), d);
      if (auto it = atLeast.find(key); it != atLeast.end()) return it->second;
      Lin g{vsmul(-1, f.sv), vsmul(-1, f.lv), d - f.c};
      return atLeast[key] = farkas(o.prem, g).has_value();
    };
    // a constant bound of a factor from one premise (`f <= c` or `f >= c`), read syntactically
    auto boundOf = [&](const Lin& f, bool upper) -> std::optional<std::int64_t> {
      if (upper) {  // f_lin + c' <= 0: f <= f.c - c'
        const auto c = impliedC(f.sv, f.lv);
        if (!c) return std::nullopt;
        return f.c - *c;
      }
      const auto c = impliedC(vsmul(-1, f.sv), vsmul(-1, f.lv));  // -f_lin + c' <= 0: f >= f.c + c'
      if (!c) return std::nullopt;
      return f.c + *c;
    };
    auto without = [](const std::vector<Lin>& fs, std::size_t i) {
      std::vector<Lin> r;
      for (std::size_t c = 0; c < fs.size(); ++c)
        if (c != i) r.push_back(fs[c]);
      return r;
    };
    struct Dem {
      std::vector<Lin> fs;
      LinX amt;
      bool shift;  // (a term of B, or a debit up to depth 2, routed with shifts; deeper: equal shapes only)
      int depth = 0;
      LinX paid;
      std::vector<int> g;  // (the factors' linear parts, `groupOf`)
    };
    std::vector<Dem> dems;
    // a demand of a shape already demanded adds to it (else the debits of debits multiply)
    // (found by a key of the shape: the factors' linear parts and constants sorted, one lookup
    // instead of a scan)
    using ShapeKey = std::vector<std::pair<int, std::int64_t>>;
    auto shapeKey = [&](const std::vector<Lin>& fs, const std::vector<int>& g) {
      ShapeKey r;
      r.reserve(fs.size());
      for (std::size_t i = 0; i < fs.size(); ++i) r.push_back({g[i], fs[i].c});
      std::sort(r.begin(), r.end());
      return r;
    };
    std::map<ShapeKey, std::size_t> demAt;
    auto pushDem = [&](Dem&& d) {
      d.g = groupsOf(d.fs);
      ShapeKey key = shapeKey(d.fs, d.g);
      if (auto it = demAt.find(key); it != demAt.end()) {
        dems[it->second].amt.add(d.amt);
        return;
      }
      demAt.emplace(std::move(key), dems.size());
      dems.push_back(std::move(d));
    };
    for (const SymTerm& t : B.ts) {
      Dem d;
      double m = 1;
      for (const Lin& f : t.fs)
        if (isConst(f)) m *= static_cast<double>(std::max<std::int64_t>(f.c, 0));
        else d.fs.push_back(f);
      if (m == 0) continue;
      // a factor at most 0 by a premise: the term is 0
      if (std::any_of(d.fs.begin(), d.fs.end(), [&](const Lin& f) { auto c = boundOf(f, true); return c && *c <= 0; })) continue;
      d.amt.add(t.q, m);
      d.shift = true;
      pushDem(std::move(d));
    }
    std::vector<LinX> usedA(A.ts.size());
    std::vector<std::pair<std::vector<Lin>, LinX>> pools;  // shape, supply
    LinX constSupply, constDemand;
    std::vector<std::vector<int>> poolG;  // (the pools' linear parts)
    std::map<ShapeKey, std::size_t> poolAt;
    auto addSupply = [&](std::vector<Lin> R, const LinX& v) {
      if (R.empty()) return void(constSupply.add(v));
      std::vector<int> g = groupsOf(R);
      ShapeKey key = shapeKey(R, g);
      if (auto it = poolAt.find(key); it != poolAt.end()) return void(pools[it->second].second.add(v));
      poolAt.emplace(std::move(key), pools.size());
      pools.push_back({std::move(R), v});
      poolG.push_back(std::move(g));
    };
    std::vector<std::vector<int>> gA;
    TermIndex ixA;
    for (std::size_t u = 0; u < A.ts.size(); ++u) {
      gA.push_back(groupsOf(A.ts[u].fs));
      indexAdd(ixA, u, gA[u]);
    }
    std::vector<std::size_t> cand;
    auto routeA = [&](std::size_t di) {
      candidates(ixA, dems[di].g, cand);
      for (const std::size_t u : cand) {
        const auto sh = match(dems[di].fs, dems[di].g, A.ts[u].fs, gA[u]);
        if (!sh || (!dems[di].shift && !sh->empty())) continue;
        const int depth = dems[di].depth;
        const int v = lp.var();
        const LinX fv = LinX::var(v);
        dems[di].paid.add(fv);
        usedA[u].add(fv);
        std::vector<Lin> cur = A.ts[u].fs;
        for (const Sh& q : *sh)  // larger in B first: debits over A's own factors
          if (q.second < 0 || (q.h && !q.down)) {
            const std::size_t a = q.first;
            std::vector<Lin> R;
            for (std::size_t c = 0; c < cur.size(); ++c)
              if (c != a) R.push_back(cur[c]);
            Dem dd;
            if (q.h) R.push_back(*q.h);
            dd.fs = std::move(R);
            dd.amt.add(fv, q.h ? 1.0 : static_cast<double>(-q.second));
            dd.shift = depth + 1 <= 2;
            dd.depth = depth + 1;
            pushDem(std::move(dd));
            if (q.h) {
              cur[a].sv.resize(std::max(cur[a].sv.size(), q.h->sv.size()), 0);
              cur[a].lv.resize(std::max(cur[a].lv.size(), q.h->lv.size()), 0);
              for (std::size_t i = 0; i < q.h->sv.size(); ++i) cur[a].sv[i] += q.h->sv[i];
              for (std::size_t i = 0; i < q.h->lv.size(); ++i) cur[a].lv[i] += q.h->lv[i];
              cur[a].c += q.h->c;
            } else
              cur[a].c -= q.second;
          }
        for (const Sh& q : *sh)  // a factor smaller in the demand by a linear amount: a credit `h R`
          if (q.h && q.down) {
            const std::size_t a = q.first;
            Lin xf = cur[a];  // the demand's factor: cur - h
            xf.sv.resize(std::max(xf.sv.size(), q.h->sv.size()), 0);
            xf.lv.resize(std::max(xf.lv.size(), q.h->lv.size()), 0);
            for (std::size_t i = 0; i < q.h->sv.size(); ++i) xf.sv[i] -= q.h->sv[i];
            for (std::size_t i = 0; i < q.h->lv.size(); ++i) xf.lv[i] -= q.h->lv[i];
            xf.c -= q.h->c;
            if (auto c = boundOf(xf, false); c && *c >= 0) {
              std::vector<Lin> R;
              for (std::size_t c2 = 0; c2 < cur.size(); ++c2)
                if (c2 != a) R.push_back(cur[c2]);
              R.push_back(*q.h);
              addSupply(std::move(R), fv);
            }
            cur[a] = xf;
          }
        for (const Sh& q : *sh)
          if (!q.h && q.second > 0) {
            const std::size_t a = q.first;
            const std::int64_t g = q.second;
            if (proves(cur[a], g)) {
              std::vector<Lin> R;
              for (std::size_t c = 0; c < cur.size(); ++c)
                if (c != a) R.push_back(cur[c]);
              LinX cr;
              cr.add(fv, static_cast<double>(g));
              addSupply(std::move(R), cr);
            }
            cur[a].c -= g;
          }
      }
    };
    // a factor of a term of B at most `c >= 1` by a premise: the term paid as `c R` (another demand)
    const std::size_t v0 = lp.vars();
    const std::size_t nB0 = dems.size();
    for (std::size_t di = 0; di < nB0; ++di)
      for (std::size_t i = 0; i < dems[di].fs.size(); ++i)
        if (auto c = boundOf(dems[di].fs[i], true); c && *c >= 1) {
          const int v = lp.var();
          dems[di].paid.add(LinX::var(v));
          Dem dd;
          dd.fs = without(dems[di].fs, i);
          dd.amt.add(LinX::var(v), static_cast<double>(*c));
          dd.shift = true;
          pushDem(std::move(dd));
        }
    // a factor of a term of A at least `c >= 1` by a premise: part of the term pays as `c R`
    for (std::size_t u = 0; u < A.ts.size(); ++u)
      for (std::size_t i = 0; i < A.ts[u].fs.size(); ++i)
        if (auto c = boundOf(A.ts[u].fs[i], false); c && *c >= 1) {
          const int v = lp.var();
          usedA[u].add(LinX::var(v));
          LinX sv;
          sv.add(LinX::var(v), static_cast<double>(*c));
          addSupply(without(A.ts[u].fs, i), sv);
        }
    const std::size_t v1 = lp.vars();
    const std::size_t nB = dems.size();
    for (std::size_t di = 0; di < nB; ++di)
      if (!dems[di].fs.empty()) routeA(di);
    for (std::size_t di = nB; di < dems.size(); ++di)  // the debits (and theirs, to depth 2)
      if (!dems[di].fs.empty()) routeA(di);
    const std::size_t v2 = lp.vars();
    // a pool with a factor at least `c >= 1`: part of it pays as `c R`
    std::map<std::size_t, LinX> poolDraw;
    for (std::size_t p = 0; p < pools.size(); ++p) {
      const std::vector<Lin> shape = pools[p].first;
      for (std::size_t i = 0; i < shape.size(); ++i)
        if (auto c = boundOf(shape[i], false); c && *c >= 1) {
          const int v = lp.var();
          poolDraw[p].add(LinX::var(v));
          LinX sv;
          sv.add(LinX::var(v), static_cast<double>(*c));
          addSupply(without(shape, i), sv);
        }
    }
    std::vector<LinX> drawn(pools.size());
    for (auto& [p, e] : poolDraw) drawn[p].add(e);
    TermIndex ixP;
    for (std::size_t p = 0; p < pools.size(); ++p) indexAdd(ixP, p, poolG[p]);
    // the linear layer: one-factor demands, pools and terms of A whose factor is at least 0 by
    // the premises (so `max(0, f) = f`) put shares into one inequality `sum y s + K - sum z d >= 0`,
    // proved by a combination of the premises (Farkas: `- sum lambda p` with the same linear part,
    // `lambda >= 0`), K taken from the constant
    struct LinPart { LinX amt; Lin f; };
    std::vector<LinPart> linSup, linDem;
    auto nonneg = [&](const Lin& f) { auto c = boundOf(f, false); return c && *c >= 0; };
    for (std::size_t u = 0; u < A.ts.size(); ++u)
      if (A.ts[u].fs.size() == 1 && nonneg(A.ts[u].fs[0])) {
        const int v = lp.var();
        usedA[u].add(LinX::var(v));
        linSup.push_back({LinX::var(v), A.ts[u].fs[0]});
      }
    for (std::size_t p = 0; p < pools.size(); ++p)
      if (pools[p].first.size() == 1 && nonneg(pools[p].first[0])) {
        const int v = lp.var();
        drawn[p].add(LinX::var(v));
        linSup.push_back({LinX::var(v), pools[p].first[0]});
      }
    for (Dem& d : dems)
      if (d.fs.size() == 1 && nonneg(d.fs[0])) {
        const int v = lp.var();
        d.paid.add(LinX::var(v));
        linDem.push_back({LinX::var(v), d.fs[0]});
      }
    LinX linK;
    if (!linDem.empty()) {
      linK = LinX::var(lp.var(-BigLp::kInf));
      std::size_t nsv = 0, nlv = 0;
      for (const auto* side : {&linSup, &linDem})
        for (const LinPart& q : *side) nsv = std::max(nsv, q.f.sv.size()), nlv = std::max(nlv, q.f.lv.size());
      for (const Lin& p : o.prem) nsv = std::max(nsv, p.sv.size()), nlv = std::max(nlv, p.lv.size());
      std::vector<LinX> co(nsv + nlv);
      LinX cst = linK;
      auto put = [&](const Lin& f, const LinX& a, double sg) {
        for (std::size_t i = 0; i < f.sv.size(); ++i)
          if (f.sv[i]) co[i].add(a, sg * static_cast<double>(f.sv[i]));
        for (std::size_t i = 0; i < f.lv.size(); ++i)
          if (f.lv[i]) co[nsv + i].add(a, sg * static_cast<double>(f.lv[i]));
        cst.add(a, sg * static_cast<double>(f.c));
      };
      for (const LinPart& q : linSup) put(q.f, q.amt, 1);
      for (const LinPart& q : linDem) put(q.f, q.amt, -1);
      for (const Lin& p : o.prem) put(p, LinX::var(lp.var()), 1);  // + lambda p (cancelling the variables)
      for (const LinX& e : co)
        if (!e.c.empty()) lp.eq(e);
      lp.geq(cst);
    }
    const std::size_t v3 = lp.vars();
    std::size_t unpaid = 0;
    SymPot restB, restA;  // the demands without a payer, compared by cases with A's related terms
    for (Dem& d : dems) {
      if (d.fs.empty()) { constDemand.add(d.amt); continue; }
      // the closest pools only (an equal shape first, then the fewest factors larger in the pool):
      // a demand may be smaller than thousands of pools
      // (then, among those with as many factors that differ, the fewest shifts by a linear part
      // and the smallest constant shifts: before, ties went by the pools' order)
      std::vector<std::tuple<std::size_t, std::int64_t, std::size_t, std::size_t>> near;  // (differ, shifts, linear, pool)
      candidates(ixP, d.g, cand);
      for (const std::size_t p : cand)
        if (pools[p].first.size() == d.fs.size())
          if (auto sh = match(d.fs, d.g, pools[p].first, poolG[p]);
              sh && std::all_of(sh->begin(), sh->end(), [](const Sh& q) { return q.second >= 0 && (!q.h || q.down); })) {  // (smaller in the demand)
            std::int64_t sum = 0;
            std::size_t lin = 0;
            for (const Sh& q : *sh) sum += q.second, lin += q.h ? 1 : 0;
            near.emplace_back(sh->size(), sum, lin, p);
          }
      std::stable_sort(near.begin(), near.end(), [](const auto& x, const auto& y) {
        return std::tie(std::get<0>(x), std::get<2>(x), std::get<1>(x)) < std::tie(std::get<0>(y), std::get<2>(y), std::get<1>(y));
      });
      if (near.size() > poolDraws) near.resize(poolDraws);
      for (const auto& t : near) {
        const std::size_t p = std::get<3>(t);
        const int v = lp.var();
        d.paid.add(LinX::var(v));
        drawn[p].add(LinX::var(v));
      }
      if (d.paid.c.empty()) {
        ++unpaid;
        restB.ts.push_back(SymTerm{d.amt, d.fs});
        continue;
      }
      LinX e = d.paid;
      e.add(d.amt, -1);
      lp.eq(e);
    }
    const std::size_t v4 = lp.vars();
    LinX restK;
    if (!restB.ts.empty()) {
      std::set<std::size_t> vars;
      for (const SymTerm& t : restB.ts)
        for (const Lin& f : t.fs)
          for (std::size_t x = 0; x < f.sv.size(); ++x)
            if (f.sv[x] != 0) vars.insert(x);
      for (std::size_t u = 0; u < A.ts.size(); ++u) {
        bool rel = false;
        for (const Lin& f : A.ts[u].fs)
          for (std::size_t x = 0; x < f.sv.size() && !rel; ++x) rel = f.sv[x] != 0 && vars.count(x);
        if (!rel) continue;
        const int r = lp.var();
        restA.ts.push_back(SymTerm{LinX::var(r), A.ts[u].fs});
        usedA[u].add(LinX::var(r));
      }
      restK = LinX::var(lp.var());
      restA.k = restK;
      std::string w3;
      // (by cases only when small: else one comparison may take a million unknowns)
      const bool small = restB.ts.size() <= kRestTerms && restA.ts.size() <= 2 * kRestTerms;
      if (!small) w3 = "too many terms left";
      const bool restOk = small && polyConstraints(lp, o.prem, 0, restB, restA, &w3);
      if (const char* d = std::getenv("CROSSCHECK_MATCH_OBS"); d && ("," + std::string(d) + ",").find("," + std::to_string(k) + ",") != std::string::npos)
        std::fprintf(stderr, "MATCHOB %zu rest: %zu terms of B, %zu of A: %s\n", k, restB.ts.size(), restA.ts.size(), restOk ? "compared" : w3.c_str());
      if (!restOk) {
        // too many cases: those demands unpaid (their amounts 0)
        for (const SymTerm& t : restB.ts) lp.eq(t.q);
        for (const SymTerm& t : restA.ts) lp.eq(t.q);
        restK = LinX{};
      }
    }
    for (std::size_t u = 0; u < A.ts.size(); ++u) {
      LinX e = A.ts[u].q;
      e.add(usedA[u], -1);
      lp.geq(e);
    }
    for (std::size_t p = 0; p < pools.size(); ++p) {
      LinX e = pools[p].second;
      e.add(drawn[p], -1);
      lp.geq(e);
    }
    lp.geq(LinX(A.k).add(B.k, -1).add(LinX(-static_cast<double>(o.w))).add(constSupply).add(constDemand, -1).add(restK, -1).add(linK, -1));
    if (const char* d = std::getenv("CROSSCHECK_MATCH_OBS"); d && ("," + std::string(d) + ",").find("," + std::to_string(k) + ",") != std::string::npos) {
      auto shp = [](const std::vector<Lin>& fs) {
        std::string r = "(";
        for (const Lin& f : fs) r += linString(f, {}) + ";";
        return r + ")";
      };
      std::string pr;
      for (const Lin& e : o.prem) pr += linString(e, {}) + " <= 0; ";
      std::fprintf(stderr, "MATCHOB %zu slot %d -> %d cost %llu%s | %s\n", k, o.A.slot, o.B.slot, (unsigned long long)o.w,
                   o.B.sub ? (" [x" + std::to_string(o.B.x) + " := " + linString(toLin(o.B.a), {}) + "]").c_str() : "", pr.c_str());
      for (std::size_t u = 0; u < A.ts.size(); ++u) std::fprintf(stderr, "MATCHOB   A %s\n", shp(A.ts[u].fs).c_str());
      for (std::size_t di = 0; di < dems.size(); ++di)
        std::fprintf(stderr, "MATCHOB   demand %s%s: %zu payers\n", shp(dems[di].fs).c_str(), di < nB ? "" : " (debit)", dems[di].paid.c.size());
      for (const auto& [q, sup] : pools) std::fprintf(stderr, "MATCHOB   pool %s\n", shp(q).c_str());
      std::fprintf(stderr, "MATCHOB   constant supply from %zu\n", constSupply.c.size());
    }
    if (const char* d = std::getenv("CROSSCHECK_MATCH_SIZE"); d && *d == '1')
      std::fprintf(stderr, "MATCHPARTS ob %zu: bounds %zu, routes %zu (%zu demands, %zu pools), pool bounds and linear %zu, pool draws %zu, rest %zu\n", k,
                   v1 - v0, v2 - v1, dems.size(), pools.size(), v3 - v2, v4 - v3, lp.vars() - v4);
    if (const char* d = std::getenv("CROSSCHECK_MATCH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "MATCH ob %zu slot %d -> %d: %zu demands (%zu of B, %zu without a payer), A %zu, %zu pools\n", k,
                   o.A.slot, o.B.slot, dems.size(), nB, unpaid, A.ts.size(), pools.size());
  };
  // 0: built; 1: no program; 2: a comparison without a certificate of the form searched (then
  // `matchedAgain`); `*bwhy` set (`wrote`) when `polyConstraints` gave the reason
  // with quotients, the premises that the others imply left out (every premise multiplies the
  // pieces of every term, and the quotients' facts add tens of them); the certificates use them all
  std::vector<std::pair<Assn, Assn>> reduced;
  auto withoutImplied = [&](const Assn& p) -> Assn {
    for (const auto& [a, r] : reduced)
      if (a == p) return r;
    Assn r = p;
    if (gArrays) for (const CellC& c : gArrays->cells)  // (a quotient at least 0 is known to every comparison)
      if (c.arr == kQuotArr) r.push_back(Lin{vsmul(-1, unitVec(c.code)), {}, 0});
    const std::size_t extra = r.size() - p.size();
    for (std::size_t i = p.size(); i-- > 0;) {
      Assn rest = r;
      rest.erase(rest.begin() + static_cast<long>(i));
      if (farkas(rest, r[i])) r = std::move(rest);
    }
    r.resize(r.size() - extra);
    reduced.emplace_back(p, r);
    return r;
  };
  auto buildProgram = [&](std::string* bwhy, bool& wrote) -> int {
  // the shapes: lists of factors
  auto addShape = [&](std::vector<Lin> fs) {
    for (Lin& f : fs) f = primitive(f).second;
    for (const auto& q : shapes)
      if (q.size() == fs.size() && std::equal(q.begin(), q.end(), fs.begin(), [](const Lin& a, const Lin& c) {
            return a == c;
          }))
        return;
    shapes.push_back(std::move(fs));
  };
  std::vector<int> uses(b.slots, 0), def(b.slots, -1);
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (o.A.sub) return 1;
    def[o.A.slot] = ++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot && o.extra.empty() && o.extra2.empty() && o.keptFrom < 0 && !o.cut ? static_cast<int>(k) : -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  if (quotMode()) def[A0] = -1;  // (the entry has no quotient: its own unknown, paid by their facts)
  // (the potentials given, `FixedSlotsScope`: not defined by the next one)
  if (gFixedSlots)
    for (const auto& [s, p] : *gFixedSlots) def[s] = -1;
  for (int s = 0; s < b.slots; ++s) {
    std::set<int> seen;
    for (int t = s; def[t] >= 0; t = b.obs[def[t]].B.slot)
      if (!seen.insert(t).second) { def[t] = -1; break; }
  }
  // the program variables that have a value at each slot: those its assertion constrains (the
  // premises of the comparisons whose larger potential is that slot's)
  std::vector<std::set<std::size_t>> defined(b.slots);
  for (const Ob& o : b.obs)
    for (const Lin& e : o.prem)
      for (std::size_t x = 0; x < e.sv.size(); ++x)
        if (e.sv[x] != 0) defined[o.A.slot].insert(x);
  // ... and those assigned on every path to it: a variable that the loops change freely may have no
  // fact at a loop's head (`x = x + r` around, then `while (x > 0) x--`: `max(0, x)` is needed there)
  static const bool noAssigned = std::getenv("CROSSCHECK_NO_ASSIGNED") != nullptr;
  if (!noAssigned && gLateTerms && b.cutGuards) {
    std::vector<std::optional<std::set<std::size_t>>> on(b.slots);  // none: not reached yet
    on[A0] = defined[A0];
    for (bool changed = true; changed;) {
      changed = false;
      for (const Ob& o : b.obs) {
        if (!on[o.A.slot] || o.B.slot == A0) continue;
        std::set<std::size_t> out = *on[o.A.slot];
        out.insert(defined[o.A.slot].begin(), defined[o.A.slot].end());
        if (o.B.sub) out.insert(o.B.x);
        std::optional<std::set<std::size_t>>& to = on[o.B.slot];
        if (!to) {
          to = std::move(out), changed = true;
        } else {
          changed |= std::erase_if(*to, [&](std::size_t x) { return !out.count(x); }) > 0;
        }
      }
    }
    for (int q = 0; q < b.slots; ++q)
      if (on[q]) defined[q].insert(on[q]->begin(), on[q]->end());
  }
  // a quotient has a value where its variables have one (its facts are not at every slot)
  if (quotMode())
    for (std::set<std::size_t>& ds : defined)
      for (const CellC& c : gArrays->cells) {
        if (c.arr != kQuotArr) continue;
        bool all = true;
        for (const PExp* e : {&c.idx, &c.den})
          for (std::size_t x = 0; x < e->sv.size() && all; ++x) all = e->sv[x] == 0 || ds.count(x);
        if (all) ds.insert(c.code);
      }
  auto meaningful = [&](int s, const std::vector<Lin>& fs) {
    for (const Lin& f : fs) {
      for (std::size_t x = 0; x < f.sv.size(); ++x)
        if (f.sv[x] != 0 && !defined[s].count(x)) return false;
      for (const Lin& g : f.alts)
        for (std::size_t x = 0; x < g.sv.size(); ++x)
          if (g.sv[x] != 0 && !defined[s].count(x)) return false;
    }
    return true;
  };
  // the shapes of each free slot (indices into `shapes`)
  std::vector<std::vector<std::size_t>> slotShapes(b.slots);
  // the products of `p` multipliers (multisets of their indices)
  auto multisets = [&](std::size_t p) {
    std::vector<std::vector<Lin>> out;
    if (mults.empty()) return p == 0 ? std::vector<std::vector<Lin>>{{}} : out;
    std::vector<std::size_t> ix(p, 0);
    for (;;) {
      std::vector<Lin> fs;
      for (std::size_t i : ix) fs.push_back(mults[i]);
      out.push_back(std::move(fs));
      std::size_t i = p;
      while (i > 0 && ix[i - 1] == mults.size() - 1) --i;
      if (i == 0) break;
      ++ix[i - 1];
      for (std::size_t j = i; j < p; ++j) ix[j] = ix[i - 1];
    }
    return out;
  };
  for (int s = 0; s < b.slots; ++s) {
    if (def[s] >= 0 || s == Bz || derivedOf.count(s)) continue;
    auto note = [&](const std::vector<Lin>& fs) {
      addShape(fs);
      std::vector<Lin> pf;
      for (const Lin& f : fs) pf.push_back(primitive(f).second);
      for (std::size_t j = 0; j < shapes.size(); ++j)
        if (shapes[j].size() == pf.size() && std::equal(pf.begin(), pf.end(), shapes[j].begin(), [](const Lin& a, const Lin& c) {
              return a == c;
            })) {
          if (std::find(slotShapes[s].begin(), slotShapes[s].end(), j) == slotShapes[s].end()) slotShapes[s].push_back(j);
          break;
        }
    };
    for (const Lin& t : terms)
      if (meaningful(s, {t}))
        for (std::size_t p = 0; p <= deg; ++p)
          for (std::vector<Lin> fs : multisets(p)) {
            fs.push_back(t);
            note(fs);
          }
    for (std::size_t p = 1; p <= deg + 1; ++p)
      for (const std::vector<Lin>& fs : multisets(p)) note(fs);
    // products of two terms (`pairs`): a potential that shrinks with the loops' own variables,
    // such as the triangle `x (x + 1) / 2` of a nest whose inner loop runs up to the outer counter
    if (pairs && !wideMode())  // (with quotients only the chosen products, `gNestShapes`)
      for (std::size_t i = 0; i < terms.size(); ++i)
        for (std::size_t j = i; j < terms.size(); ++j)
          if (meaningful(s, {terms[i], terms[j]})) note({terms[i], terms[j]});
    // graph certificates: the products of summed loop counts (`NestShapesScope`); a search that
    // they make larger than `kPairWeights` unknowns runs without them (below)
    if (gNestShapes)
      for (const std::vector<Lin>& fs : *gNestShapes)
        if (meaningful(s, fs)) note(fs), nestUsed = true;
  }
  if (shapes.empty()) return 1;
  for (int s = 0; s < b.slots; ++s) {
    if (def[s] >= 0 || s == Bz || derivedOf.count(s)) continue;
    if (gFixedSlots && gFixedSlots->count(s)) {  // given, in units of 1 / gWeightUnits
      const Pot& p = gFixedSlots->at(s);
      const double u = static_cast<double>(gWeightUnits);
      sl[s].k = LinX(static_cast<double>(p.k) / u);
      for (const Lin& e : p.es) {
        const auto [g, l] = primitive(e);
        sl[s].ts.push_back(SymTerm{LinX(static_cast<double>(g) / u), {l}});
      }
      for (const LgTermC& t : p.lg)
        if (const auto c = logCellFor(PExp{t.e.sv, t.e.c}, PExp{t.d.sv, t.d.c}, t.base))
          sl[s].ts.push_back(SymTerm{LinX(static_cast<double>(t.q) / u), {Lin{unitVec(*c), {}, 0}}});
      continue;
    }
    sl[s].k = LinX::var(lp.var());
    for (std::size_t j : slotShapes[s]) {
      bool free = true;
      std::vector<Lin> forms;  // (of each factor, `Lin::alts`)
      for (const Lin& f : shapes[j]) forms.push_back(f), forms.insert(forms.end(), f.alts.begin(), f.alts.end());
      for (const Lin& f : forms) {
        for (const auto& [z, x] : b.zeroSv) free = free && (z != s || at(f.sv, x) == 0);
        if (s == A0)
          for (std::size_t x = 0; x < f.sv.size(); ++x) free = free && (f.sv[x] == 0 || known.count(x));
      }
      if (free) sl[s].ts.push_back(SymTerm{LinX::var(lp.var()), shapes[j]});
    }
  }
  std::vector<bool> done(b.slots, false);
  std::function<void(int)> expand = [&](int s) {
    if (done[s]) return;
    if (auto d = derivedOf.find(s); d != derivedOf.end()) {
      // the part of the potential after the frame that does not touch the variables put back
      done[s] = true;
      expand(d->second->Bf);
      SymPot p;
      for (const SymTerm& t : sl[d->second->Bf].ts)
        if (!termTouches(t.fs, d->second->xs)) p.ts.push_back(t);
      sl[s] = std::move(p);
      return;
    }
    if (def[s] < 0) return;
    done[s] = true;
    const Ob& o = b.obs[def[s]];
    expand(o.B.slot);
    sl[s] = sl[o.B.slot];
    sl[s].k.k += static_cast<double>(o.w);
    if (o.B.sub)
      for (SymTerm& t : sl[s].ts)
        for (Lin& f : t.fs) f = substT(f, o.B.x, o.B.a);
  };
  for (int s = 0; s < b.slots; ++s) expand(s);
  // after a frame: no term over both the variables put back and others
  for (const Builder::FrameC& f : b.frames)
    for (const SymTerm& t : sl[f.Bf].ts)
      if (termTouches(t.fs, f.xs) && !termOnly(t.fs, f.xs)) lp.eq(t.q);
  // a recursive function: the potential at the entry at most its summary's bound
  if (b.rec && b.rec->cap) {
    const SB& c = *b.rec->cap;
    SymPot cap;
    cap.k = LinX(static_cast<double>(c.c));
    auto g = [](std::size_t j) { return Lin{{}, unitVec(j), 0}; };
    for (std::size_t j = 0; j < c.co.size(); ++j)
      if (c.co[j]) cap.ts.push_back(SymTerm{LinX(static_cast<double>(c.co[j])), {g(j)}});
    for (const QT& t : c.q)
      if (t.a) cap.ts.push_back(SymTerm{LinX(static_cast<double>(t.a)), {g(t.i), g(t.j)}});
    if (!polyConstraints(lp, b.rec->pre, 0, sl[A0], cap, bwhy)) return wrote = true, 1;
  }
  matchOnlyNow();
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    rowStart[k] = lp.rows();
    const Ob& o = b.obs[k];
    const SymPot B = smallerOf(k);
    const SymPot& A = sl[o.A.slot];
    // the same factors on both sides (a potential carried over): term by term, every term being
    // at least 0 (a sufficient condition, with no case and no product of facts)
    bool termwise = true;
    for (const SymTerm& t : B.ts) {
      bool found = false;
      for (const SymTerm& u : A.ts) found = found || sameFs(t.fs, u.fs);
      termwise = termwise && found;
    }
    // the fallback of a program too large or with too many cases (`gMatchTerms`): the comparison
    // as a flow, with no case and no product of facts. Each term of B (constant factors folded
    // into its coefficient) is paid by terms of A with the same factors up to constant shifts,
    // one factor at a time: a factor larger in B by `d` (`max(0, f + d) R <= max(0, f) R + d R`)
    // adds a demand `d R` paid by terms of A of shape `R` exactly (or a pool, or the constant); a
    // factor smaller in B by `d`, where the premises give `f >= d`, frees `d R` (`max(0, f) R -
    // max(0, f - d) R = d R`): a pool of shape `R` that pays demands of that shape, the constant
    // ones and the step's cost for `R = 1`. Terms of A left over are at least 0. Stricter than
    // the comparison by cases (no other fact used); every certificate is proved again later.
    if (lazy && !termwise) continue;  // at sample points (below)
    if (lazy) lazyDone.insert(k);
    if (gMatchTerms && !termwise) {
      const std::size_t before = lp.vars();
      flowCmp(lp, k, B, A);
      if (const char* d = std::getenv("CROSSCHECK_MATCH_SIZE"); d && *d == '1')
        std::fprintf(stderr, "MATCHSIZE ob %zu: %zu unknowns (A %zu terms, B %zu terms)\n", k, lp.vars() - before, A.ts.size(), B.ts.size());
      if (lp.vars() > limitOf()) break;  // (incomplete: refused below, `nvars > limitOf()`)
      continue;
    }
    if (termwise) {
      lp.geq(LinX(A.k).add(B.k, -1).add(LinX(-static_cast<double>(o.w))));
      for (const SymTerm& t : B.ts) {
        LinX d;  // the same terms of A, minus this one of B
        d.add(t.q, -1);
        for (const SymTerm& u : A.ts)
          if (sameFs(t.fs, u.fs)) d.add(u.q);
        lp.geq(d);
      }
      continue;
    }
    if (!polyConstraints(lp, wideMode() ? withoutImplied(o.prem) : o.prem, o.w, B, A, bwhy, gMargin)) return wrote = true, 2;
    static const bool fullSize = std::getenv("CROSSCHECK_REFIT_SIZE") != nullptr;  // debugging: the whole size
    if (!fullSize && lp.vars() > (nestUsed ? (gLargeNest ? kRefitWeights : kNestWeights) : pairs ? pairWeights() : kRefitWeights)) break;
  }
  if (lazy && lp.vars() <= limitOf()) {
    std::vector<SymPot> Bs;
    Bs.reserve(b.obs.size());
    for (std::size_t k = 0; k < b.obs.size(); ++k) Bs.push_back(smallerOf(k));
    sampleCheck(b, sl, Bs, nullptr, &lp, &lazyDone);
  }
    return 0;
  };
  std::string bwhy;
  bool wrote = false;
  int built = 0;
  std::size_t nShapes = 0, nvars = 0;
  static const bool noCache = std::getenv("CROSSCHECK_NO_REFIT_CACHE") != nullptr;
  std::string key;
  if (gRefitCache.depth > 0 && !noCache) key = refitKey(b, A0, Bz, known, terms, mults, deg, pairs, pre);
  if (!key.empty() && lazy) {
    key += "lazy";
  }
  if (auto it = key.empty() ? gRefitCache.built.end() : gRefitCache.built.find(key); it != gRefitCache.built.end()) {
    const RefitBuilt& e = it->second;
    built = e.outcome, wrote = e.wrote, bwhy = e.why;
    nShapes = e.nShapes, nvars = e.nvars, nestUsed = e.nestUsed;
    if (built != 1) matchOnlyNow();  // (before the limit, as when the program was built)
    if (built != 0 || nvars <= limitOf()) lp = e.lp, sl = e.sl, rowStart = e.rowStart;
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "REFIT program built before: %zu unknowns\n", nvars);
  } else {
    built = buildProgram(&bwhy, wrote);
    nShapes = shapes.size(), nvars = lp.vars();
    // kept when it took a while to build (a program solved and too large alike): the key is exact,
    // the measure decides only what is kept
    const double took = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!key.empty() && took >= kRefitCacheMinSeconds) {
      const bool keepLp = built == 0 && nvars <= limitOf();
      if (gRefitCache.built.size() >= kRefitCacheEntries ||
          gRefitCache.nonzeros + (keepLp ? lp.nonzeros() : 0) > kRefitCacheNonzeros)
        gRefitCache.clear();
      RefitBuilt& e = gRefitCache.built[key];
      e.outcome = built, e.wrote = wrote, e.why = bwhy, e.nShapes = nShapes, e.nvars = nvars, e.nestUsed = nestUsed;
      if (keepLp) e.lp = lp, e.sl = sl, e.rowStart = rowStart, gRefitCache.nonzeros += lp.nonzeros();
    }
  }
  if (built != 0) {
    cost.retag(built == 1 ? "products: built, no program" : "products: built, a comparison refused");
    if (why && wrote) *why = bwhy;
    if (built == 2)
      if (auto m = matchedAgain()) return *m;
    return std::nullopt;
  }
  if (nvars > limitOf()) {
    cost.retag("products: built, too large");
    if (std::getenv("CROSSCHECK_REFIT_SIZE"))
      std::fprintf(stderr, "REFIT too large: %zu shapes, %d slots, %zu comparisons, %zu unknowns\n", nShapes, b.slots,
                   b.obs.size(), nvars);
    if (gMatchTerms) {
      if (why) *why = "too large";
      return std::nullopt;
    }
    if (auto m = matchedAgain()) return *m;
    if (nestUsed) {  // again without the products of summed loop counts
      const std::vector<std::vector<Lin>>* saved = gNestShapes;
      gNestShapes = nullptr;
      auto r = refit(b, A0, Bz, known, terms, mults, deg, why, pairs, pre, scaleOut);
      gNestShapes = saved;
      return r;
    }
    if (pairs && b.cutGuards) gPairsWanted = true;
    if (why) *why = "too large";
    return std::nullopt;
  }
  // a program seen before with other numbers on the right (the guesses of a recursive function's
  // bound, `RecCtxC::cap`): the proof that it had no solution, if it still holds (`refutedBy`)
  static const bool noRays = std::getenv("CROSSCHECK_NO_RAYS") != nullptr;
  if (gRays.size() > 2000) gRays.clear();
  const std::uint64_t mkey = noRays ? 0 : lp.matrixKey(), pkey = noRays ? 0 : lp.programKey();  // (no costs yet)
  if (!noRays)
    if (auto it = gRays.find(mkey); it != gRays.end() && it->second.infeasible > 0 && it->second.program == pkey) {
      // (else a retry limited by work goes on searching with what it saves: TACLeBench `minver`, 136 s to 304 s)
      if (lp.nonzeros() < kRefitCacheMinNonzeros) chargeWide(lp, BigLp::Result::Infeasible, it->second.iters, it->second.iters);
      if (gRefitWorkLeft >= 0)
        gRefitWorkLeft = std::max(0.0, gRefitWorkLeft - static_cast<double>(it->second.iters) * static_cast<double>(lp.vars()));
      if (why) *why = "no polynomial potentials of these shapes";
      return std::nullopt;
    }
  if (!noRays)
    if (auto it = gRays.find(mkey); it != gRays.end() && !it->second.ray.empty() && lp.refutedBy(it->second.ray)) {
      if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "RAY %zu unknowns, %zu rows: no solution by an earlier proof\n", lp.vars(), lp.rows());
      if (why) *why = "no polynomial potentials of these shapes";
      return std::nullopt;
    }
  // a large program: first the comparisons at sample points (`sampleCheck`); no solution there, none here
  static const bool noSample = std::getenv("CROSSCHECK_NO_SAMPLE") != nullptr;
  // (not with quotients: the points know nothing of `q d <= e`)
  if (!noSample && !lazy && !quotMode() && lp.vars() >= kSampleMinVars) {
    std::vector<SymPot> Bs;
    Bs.reserve(b.obs.size());
    for (std::size_t k = 0; k < b.obs.size(); ++k) Bs.push_back(smallerOf(k));
    std::string info;
    const auto ts = std::chrono::steady_clock::now();
    const BigLp::Result sr = sampleCheck(b, sl, Bs, &info);
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "SAMPLE %zu unknowns: %s (%s, %.2f s)\n", lp.vars(),
                   sr == BigLp::Result::Optimal ? "feasible" : sr == BigLp::Result::Infeasible ? "no solution" : "unknown",
                   info.c_str(), std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count());
    if (sr == BigLp::Result::Infeasible) {
      if (why) *why = "no polynomial potentials of these shapes";
      return std::nullopt;
    }
  }
  // the potential at the entry as small as possible, products only where needed, and of as few
  // factors as possible (each factor that is not a constant 100 times dearer: `2 x x x` is not
  // below `4 x x`)
  // With `pre` giving a largest value to every factor at the entry, each term costs its largest
  // value instead (the number `numericBound` will report: `5 * 100 * 100` is not cheap).
  std::vector<double> numCost;
  if (pre)
    for (const SymTerm& t : sl[A0].ts) {
      double c = 1;
      for (const Lin& f : t.fs) {
        const std::optional<std::int64_t> u = supOf(*pre, f);
        if (!u) { c = -1; break; }
        c *= static_cast<double>(std::max<std::int64_t>(1, *u));
      }
      if (c < 0) { numCost.clear(); break; }
      numCost.push_back(c);
    }
  const bool numeric = !numCost.empty() && numCost.size() == sl[A0].ts.size();
  lp.setCost(sl[A0].k.c.begin()->first, 1);
  for (std::size_t i = 0; i < sl[A0].ts.size(); ++i) {
    const SymTerm& t = sl[A0].ts[i];
    if (!pairs && !(gMaxShapes && numeric)) {  // without products of two terms: products 100 times dearer than terms
      double c = t.fs.size() <= 1 ? 10 : 1000;
      // graph certificates: each further factor that is not a constant 100 times dearer again (else
      // `n m` and `gamma_n gamma_m n` cost the same, and the solver may take the cubic one)
      if (b.cutGuards) {
        std::size_t vf = 0;
        for (const Lin& f : t.fs)
          vf += !std::all_of(f.sv.begin(), f.sv.end(), [](std::int64_t v) { return v == 0; }) ||
                !std::all_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v == 0; });
        for (std::size_t f = 2; f < vf; ++f) c *= 100;
      }
      lp.setCost(t.q.c.begin()->first, c);
      continue;
    }
    if (numeric) {
      lp.setCost(t.q.c.begin()->first, numCost[i]);
      continue;
    }
    double c = 10;
    std::size_t vf = 0;  // the factors that are not constants (`i` after `i = 1`)
    for (const Lin& f : t.fs) vf += !std::all_of(f.sv.begin(), f.sv.end(), [](std::int64_t v) { return v == 0; }) ||
                                    !std::all_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v == 0; });
    for (std::size_t f = 1; f < vf; ++f) c *= 100;
    lp.setCost(t.q.c.begin()->first, c);
  }
  const double buildS = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  std::vector<double> x;
  const auto t1 = std::chrono::steady_clock::now();
  long iters = 0;
  bool stopped = false;
  // graph certificates: also at most `kRefitGraphWork` iterations times rows (the largest programs
  // otherwise run to the clock)
  long iterLimit =
      b.cutGuards ? std::min<long>(kRefitIterations, static_cast<long>(kRefitGraphWork / std::max<std::size_t>(lp.rows(), 1)))
                  : kRefitIterations;
  if (gRefitWorkLeft >= 0)
    iterLimit = std::min<long>(iterLimit, static_cast<long>(gRefitWorkLeft / std::max<std::size_t>(lp.vars(), 1)));
  const bool bigNest = (nestUsed || pairs) && lp.vars() > kPairWeights;  // limited by work (`kNestWork`)
  if (bigNest && !gMatchTerms)
    iterLimit = std::min<long>(wideMode() ? kRefitIterations : iterLimit,
                               static_cast<long>((wideMode() ? kQuotWork : gMoreTerms ? kMoreTermsWork : kNestWork) / std::max<std::size_t>(lp.nonzeros(), 1)));
  // a program by flows (far smaller than the one by cases it replaces): the iterations of any
  // program, not the work of one that size (measuring how many it needs; `CROSSCHECK_MATCH_ITERS`)
  // and at most `kFlowWork` iterations times rows: analyse_other's 204-shape program (107,497 rows)
  // ran to the clock, 1,204 s, at 112,815 iterations without an answer; deep1's 87-shape program
  // (32,755 rows) needs 62,564 of its 122,000
  if (gWide)  // (of the whole retry, `WideScope`)
    iterLimit = std::min<long>(iterLimit, static_cast<long>(std::max(0.0, gWideWork) / std::max<std::size_t>(lp.nonzeros(), 1)));
  if (gMatchTerms) {
    iterLimit = std::min<long>(kRefitIterations, static_cast<long>(kFlowWork / std::max<std::size_t>(lp.rows(), 1)));
    if (const char* d = std::getenv("CROSSCHECK_MATCH_ITERS")) iterLimit = std::atol(d);
    if (gRefitWorkLeft >= 0)
      iterLimit = std::min<long>(iterLimit, static_cast<long>(gRefitWorkLeft / std::max<std::size_t>(lp.vars(), 1)));
  }
  if (lazy)  // (small programs: one that needs more is stuck on its numbers, and built whole instead)
    iterLimit = std::min<long>(iterLimit, 2000 + static_cast<long>(lp.rows() + lp.vars()));
  if (iterLimit <= 0) {
    if (why) *why = "the search gave up";
    return std::nullopt;
  }
  // (a program by flows solved again after a numerical failure: without presolve, then by interior point)
  bool reused = false;
  // (a program by flows: the clock four times later, so that its iterations decide even on a loaded
  // machine: at 200,000 iterations such a program takes up to about 300 s alone)
  std::optional<CostScope> solving;
  solving.emplace("products: solve");
  BigLp::Result res = solveCached(lp, iterLimit, gMatchTerms ? 4 * kRefitSeconds : gMoreTerms ? kMoreTermsSeconds : kRefitSeconds, &x, &iters, &stopped,
                                        !bigNest || gMatchTerms, &reused,
                                        gMatchTerms && lp.vars() >= kInteriorVars);
  // the growing search: the points where the answer misses a comparison added, solved again
  if (lazy && res == BigLp::Result::Optimal) {
    std::vector<SymPot> Bs;
    std::vector<std::pair<std::size_t, LinX>> pool;  // rows at farther points
    std::vector<char> in;
    std::size_t box = 0, solves = 1, rows = 0;
    const long growLimit = iters + 500 + static_cast<long>(lp.rows() + lp.vars()) / kLazyGrowth;
    for (bool again = true; again && solves < static_cast<std::size_t>(kLazySolves) && !stopped;) {
      again = false;
      std::map<std::size_t, std::vector<std::pair<double, std::size_t>>> miss;
      for (std::size_t q = 0; q < pool.size(); ++q) {
        if (in[q]) continue;
        double v = pool[q].second.k;
        for (const auto& [c, m] : pool[q].second.c) v += m * x[static_cast<std::size_t>(c)];
        if (v < -kLazyTol) miss[pool[q].first].push_back({v, q});
      }
      for (auto& [k, ms] : miss) {
        std::sort(ms.begin(), ms.end());
        for (std::size_t i = 0; i < ms.size() && i < kLazyPerRound; ++i) lp.geq(pool[ms[i].second].second), in[ms[i].second] = 1, ++rows;
      }
      if (miss.empty()) {
        if (box == std::size(kLazyBoxes)) break;
        const CostScope farther("products: farther points");
        if (Bs.empty())
          for (std::size_t k = 0; k < b.obs.size(); ++k) Bs.push_back(smallerOf(k));
        for (std::size_t k = 0; k < b.obs.size(); ++k) {
          if (lazyDone.count(k)) continue;
          const SymPot& A = sl[b.obs[k].A.slot];
          const auto [nx, ng] = widthOf(b.obs[k], Bs[k], A);
          for (const std::vector<double>& pt : samplePoints(b.obs[k].prem, nx, ng, kLazyBoxes[box])) {
            LinX row = rowAt(b.obs[k], Bs[k], A, nx, pt);
            bool plain = !row.c.empty() && (row.k == 0 || std::abs(row.k) >= kLazySpan);
            for (const auto& [c, m] : row.c) plain = plain && std::abs(m) >= kLazySpan;
            if (plain) pool.push_back({k, std::move(row)});
          }
        }
        in.resize(pool.size(), 0);
        ++box, again = true;
        continue;
      }
      long it2 = 0;
      const long left = growLimit - iters;
      if (left <= 0) { res = BigLp::Result::Unknown; break; }
      res = solveCached(lp, left, kRefitSeconds, &x, &it2, &stopped, true, &reused);
      iters += it2, ++solves;
      if (res != BigLp::Result::Optimal) break;
      again = true;
    }
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "LAZY %zu solves, %zu farther points of %zu added\n", solves, rows, pool.size());
  }
  solving->found(res == BigLp::Result::Optimal);
  if (gRefitWorkLeft >= 0)
    gRefitWorkLeft = std::max(0.0, gRefitWorkLeft - static_cast<double>(iters) * static_cast<double>(lp.vars()));
  solving.reset();
  cost.retag(res == BigLp::Result::Optimal ? "products: after an answer" : "products: after no answer");
  if (stopped) noteClockStop(__LINE__);
  if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
    std::fprintf(stderr, "REFIT %zu shapes, %d slots, %zu comparisons, %zu unknowns, %zu rows, %zu nonzeros; built in %.2f s, solved in %.2f s, %ld iterations: %s%s\n",
                 nShapes, b.slots, b.obs.size(), lp.vars(), lp.rows(), lp.nonzeros(), buildS,
                 std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count(), iters,
                 res == BigLp::Result::Optimal ? "optimal" : res == BigLp::Result::Infeasible ? "no solution" : "unknown",
                 reused ? " (the same program solved before)" : "");
  // the second time a program has no solution, the proof of it kept (by a solve without presolve,
  // which gives HiGHS's dual ray) for the next time it comes with other numbers
  // diagnosis (`CROSSCHECK_REFIT_WHY=1`): the comparisons that HiGHS's proof of no solution combines
  if (const char* d = std::getenv("CROSSCHECK_REFIT_WHY"); res == BigLp::Result::Infeasible && d && *d == '1') {
    std::vector<double> y;
    std::string rayWhy;
    // (without presolve: more iterations; `CROSSCHECK_REFIT_WHY_SECONDS` more time)
    const char* ws = std::getenv("CROSSCHECK_REFIT_WHY_SECONDS");
    if (lp.farkasRay(ws ? 100 * kRefitIterations : std::max(iterLimit, kRefitIterations), ws ? std::atof(ws) : kRefitSeconds, y, &rayWhy)) {
      std::fprintf(stderr, "RWHY ray: %s\n", rayWhy.c_str());
      std::map<std::size_t, double> byOb;
      double other = 0;
      for (std::size_t i = 0; i < y.size(); ++i) {
        if (std::abs(y[i]) < 1e-9) continue;
        const auto it = std::upper_bound(rowStart.begin(), rowStart.begin() + static_cast<long>(b.obs.size()), i);
        const std::size_t k = static_cast<std::size_t>(it - rowStart.begin());
        if (k == 0 || i >= lp.rows()) other += std::abs(y[i]);
        else byOb[k - 1] += std::abs(y[i]);
      }
      std::fprintf(stderr, "RWHY %zu comparisons in the proof of no solution (rows before them: %.3g)\n", byOb.size(), other);
      auto terms = [](const SymPot& p) {
        std::string t;
        for (const SymTerm& u : p.ts) {
          t += "(";
          for (std::size_t q = 0; q < u.fs.size(); ++q) t += (q ? " * " : "") + linString(u.fs[q], {});
          t += ") ";
        }
        return t;
      };
      for (const auto& [k, wgt] : byOb) {
        const Ob& o = b.obs[k];
        std::string pr;
        for (const Lin& f : o.prem) pr += linString(f, {}) + " <= 0; ";
        if (o.B.sub) pr += " [x" + std::to_string(o.B.x) + " := " + linString(toLin(o.B.a), {}) + "]";
        std::fprintf(stderr, "RWHY  comparison %zu: slot %d -> %d, cost %llu, weight %.3g\nRWHY    premises %s\n",
                     k, o.A.slot, o.B.slot, static_cast<unsigned long long>(o.w), wgt, pr.c_str());
        if (d[1] == '2')  // (`=2`: also the slots' terms)
          std::fprintf(stderr, "RWHY    before: %s\nRWHY    after: %s\n", terms(sl[o.A.slot]).c_str(), terms(smallerOf(k)).c_str());
      }
    } else {
      std::fprintf(stderr, "RWHY no proof obtained: %s\n", rayWhy.c_str());
      // `CROSSCHECK_REFIT_WHY_FILTER=N`: for the first three programs of at least N shapes without
      // a ray (not solved before), a set of comparisons that has no solution alone and has one
      // without any of them (each comparison's rows freed in turn, by halves, quarters, ..., then
      // one by one)
      static int filtered = 0;
      if (const char* f = std::getenv("CROSSCHECK_REFIT_WHY_FILTER"); f && filtered < 3 && !reused && nShapes >= static_cast<std::size_t>(std::atol(f))) {
        ++filtered;
        const std::size_t n = b.obs.size();
        auto rowsOf = [&](std::size_t k) {
          return std::make_pair(rowStart[k], k + 1 < n && rowStart[k + 1] >= rowStart[k] ? rowStart[k + 1] : lp.rows());
        };
        std::vector<char> dropped(n, 0);
        long solves = 0;
        auto infeasible = [&]() {
          BigLp c = lp;
          for (std::size_t k = 0; k < n; ++k)
            if (dropped[k])
              for (auto [i, e] = rowsOf(k); i < e; ++i) c.freeRow(i);
          ++solves;
          return c.solve(kRefitIterations, kRefitSeconds, nullptr) == BigLp::Result::Infeasible;
        };
        std::vector<std::size_t> cand;
        for (std::size_t k = 0; k < n; ++k) cand.push_back(k);
        for (std::size_t chunk = std::max<std::size_t>(1, cand.size() / 2);; chunk = std::max<std::size_t>(1, chunk / 2)) {
          std::vector<std::size_t> kept;
          for (std::size_t s0 = 0; s0 < cand.size(); s0 += chunk) {
            const std::size_t e = std::min(cand.size(), s0 + chunk);
            for (std::size_t q = s0; q < e; ++q) dropped[cand[q]] = 1;
            if (!infeasible())
              for (std::size_t q = s0; q < e; ++q) dropped[cand[q]] = 0, kept.push_back(cand[q]);
          }
          cand = kept;
          std::fprintf(stderr, "RWHY filter: %zu comparisons left (pieces of %zu, %ld solves)\n", cand.size(), chunk, solves);
          if (chunk == 1) break;
        }
        for (std::size_t k : cand) {
          const Ob& o = b.obs[k];
          std::string pr;
          for (const Lin& g : o.prem) pr += linString(g, {}) + " <= 0; ";
          if (o.B.sub) pr += " [x" + std::to_string(o.B.x) + " := " + linString(toLin(o.B.a), {}) + "]";
          std::fprintf(stderr, "RWHY  comparison %zu: slot %d -> %d, cost %llu\nRWHY    premises %s\n", k, o.A.slot, o.B.slot,
                       static_cast<unsigned long long>(o.w), pr.c_str());
        }
      }
    }
  }
  if (lazy) {
    if (why) *why = res == BigLp::Result::Infeasible ? "no polynomial potentials of these shapes" : "an answer at the points, or none found";
    return std::nullopt;
  }
  if (res == BigLp::Result::Infeasible && !noRays) {
    RaySeen& r = gRays[mkey];
    r.program = pkey, r.iters = iters;
    if (++r.infeasible == 2 && !lp.farkasRay(iterLimit, kRefitSeconds, r.ray)) r.ray.clear();
  }
  if (res == BigLp::Result::Unknown && bigNest && nestUsed) {  // again without the products of summed loop counts
    const std::vector<std::vector<Lin>>* saved = gNestShapes;
    gNestShapes = nullptr;
    auto r = refit(b, A0, Bz, known, terms, mults, deg, why, pairs, pre, scaleOut);
    gNestShapes = saved;
    return r;
  }
  if (res != BigLp::Result::Optimal) {
    if (why) *why = res == BigLp::Result::Infeasible ? "no polynomial potentials of these shapes" : "the search gave up";
    return std::nullopt;
  }
  // debugging (`CROSSCHECK_MATCH_CHECK=1`): each comparison as a flow with the coefficients found
  // here fixed; the comparisons whose flow has no solution
  if (std::getenv("CROSSCHECK_MATCH_CHECK") && !gMatchTerms && nestUsed) {
    auto fixedOf = [&](const SymPot& P) {
      SymPot r;
      double kv = P.k.k;
      for (const auto& [c, m] : P.k.c) kv += m * x[static_cast<std::size_t>(c)];
      r.k = LinX(kv);
      for (const SymTerm& t : P.ts) {
        double v = t.q.k;
        for (const auto& [c, m] : t.q.c) v += m * x[static_cast<std::size_t>(c)];
        if (std::abs(v) > 1e-9) r.ts.push_back(SymTerm{LinX(v), t.fs});
      }
      return r;
    };
    std::size_t bad = 0;
    for (std::size_t k = 0; k < b.obs.size(); ++k) {
      BigLp one;
      const SymPot B = fixedOf(smallerOf(k)), A = fixedOf(sl[b.obs[k].A.slot]);
      flowCmp(one, k, B, A);
      std::vector<double> xs1;
      const auto r1 = one.solve(100000, 10.0, &xs1);
      if (r1 == BigLp::Result::Optimal) continue;
      ++bad;
      auto shp = [](const SymTerm& t) {
        std::string r = std::to_string(t.q.k) + " (";
        for (const Lin& f : t.fs) r += linString(f, {}) + ";";
        return r + ")";
      };
      const Ob& o = b.obs[k];
      std::string pr;
      for (const Lin& e : o.prem) pr += linString(e, {}) + " <= 0; ";
      std::fprintf(stderr, "FLOWCHECK ob %zu slot %d -> %d cost %llu%s: %s | %s\n", k, o.A.slot, o.B.slot,
                   (unsigned long long)o.w, o.B.sub ? (" [x" + std::to_string(o.B.x) + " := " + linString(toLin(o.B.a), {}) + "]").c_str() : "",
                   r1 == BigLp::Result::Infeasible ? "no flow" : "unknown", pr.c_str());
      std::fprintf(stderr, "FLOWCHECK   A k=%g:", A.k.k);
      for (const SymTerm& t : A.ts) std::fprintf(stderr, " %s", shp(t).c_str());
      std::fprintf(stderr, "\nFLOWCHECK   B k=%g:", B.k.k);
      for (const SymTerm& t : B.ts) std::fprintf(stderr, " %s", shp(t).c_str());
      std::fprintf(stderr, "\n");
    }
    std::fprintf(stderr, "FLOWCHECK %zu of %zu comparisons without a flow\n", bad, b.obs.size());
  }
  // the coefficients as fractions (the solver works in floating point; the certificates prove
  // the result again, exactly), then all over a common denominator
  std::int64_t maxDen = 1000;
  auto frac = [&maxDen](double v) -> std::pair<std::int64_t, std::int64_t> {
    if (std::abs(v) < 1e-7) return {0, 1};
    // continued fractions, denominators up to `maxDen` (1000, then 100,000: below)
    std::int64_t h0 = 0, h1 = 1, k0 = 1, k1 = 0;
    double r = v;
    for (int it = 0; it < 30; ++it) {
      const double a = std::floor(r);
      const std::int64_t ai = static_cast<std::int64_t>(a);
      const std::int64_t h2 = ai * h1 + h0, k2 = ai * k1 + k0;
      if (k2 > maxDen) break;
      h0 = h1, h1 = h2, k0 = k1, k1 = k2;
      if (std::abs(v - static_cast<double>(h1) / static_cast<double>(k1)) < 1e-7 || r - a < 1e-12) break;
      r = 1 / (r - a);
    }
    return {h1, k1};
  };
  auto valueOf = [&](const LinX& e) {
    double v = e.k;
    for (const auto& [c, m] : e.c) v += m * x[static_cast<std::size_t>(c)];
    return v;
  };
  auto denominator = [&]() -> std::optional<std::int64_t> {
    std::int64_t D = 1;
    for (int s = 0; s < b.slots; ++s) {
      D = std::lcm(D, frac(valueOf(sl[s].k)).second);
      for (const SymTerm& t : sl[s].ts) D = std::lcm(D, frac(valueOf(t.q)).second);
      if (D > 1000000) return std::nullopt;
    }
    return D;
  };
  // (`refitQ`: solved with room for rounding, every coefficient goes to the nearest multiple of
  // 1 / `gMarginDen`; the caller proves the comparisons)
  if (gMargin > 0) {
    // First the coefficients of the products, whose rounding is multiplied by their large values: to
    // multiples of 1/20, held there while the others are solved again (nearest, else upwards).
    {
      std::vector<std::pair<int, double>> held;
      std::set<int> seen;
      for (int s = 0; s < b.slots; ++s)
        for (const SymTerm& t : sl[s].ts) {
          std::size_t vf = 0;
          for (const Lin& f : t.fs) vf += !std::all_of(f.sv.begin(), f.sv.end(), [](std::int64_t v) { return v == 0; }) ||
                                          !std::all_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v == 0; });
          if (vf < 2) continue;
          for (const auto& [c, m] : t.q.c)
            if (seen.insert(c).second) held.push_back({c, x[static_cast<std::size_t>(c)]});
        }
      BigLp::Result again = BigLp::Result::Unknown;
      for (const bool up : {false, true}) {
        BigLp l2 = lp;
        for (const auto& [c, v] : held) l2.fix(c, (up ? std::ceil(v * 20 - 1e-6) : std::round(v * 20)) / 20);
        std::vector<double> x2;
        long it2 = 0;
        bool st2 = false;
        const long lim = gWide ? std::min<long>(iterLimit, static_cast<long>(std::max(0.0, gWideWork) / std::max<std::size_t>(l2.nonzeros(), 1))) : iterLimit;
        if (lim <= 0) break;
        again = l2.solveScaled(lim, kRefitSeconds, &x2, &it2, &st2);
        chargeWide(l2, again, it2, lim);
        if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "REFIT %zu product coefficients held at multiples of 1/20%s: %s, %ld iterations\n", held.size(), up ? " (up)" : "",
                       again == BigLp::Result::Optimal ? "optimal" : again == BigLp::Result::Infeasible ? "no solution" : "unknown", it2);
        if (again == BigLp::Result::Optimal) { x = std::move(x2); break; }
      }
      if (again != BigLp::Result::Optimal) {
        if (why) *why = "no answer with the products' coefficients rounded";
        return std::nullopt;
      }
    }
    std::vector<Pot> out;
    auto near = [&](const LinX& e) { return std::llround(std::max(0.0, valueOf(e)) * static_cast<double>(gMarginDen)); };
    for (int s = 0; s < b.slots; ++s) {
      Pot pt;
      if (valueOf(sl[s].k) > 1e12) return std::nullopt;
      pt.k = static_cast<std::uint64_t>(near(sl[s].k));
      for (const SymTerm& t : sl[s].ts) {
        if (valueOf(t.q) > 1e9) return std::nullopt;
        const std::int64_t q = near(t.q);
        if (q <= 0) continue;
        if (t.fs.size() == 1 && t.fs[0].alts.empty()) pt.es.push_back(linOf(vsmul(q, t.fs[0].sv), vsmul(q, t.fs[0].lv), q * t.fs[0].c));
        else pt.po.push_back({static_cast<std::uint64_t>(q), t.fs});
      }
      out.push_back(std::move(pt));
    }
    if (scaleOut) *scaleOut = static_cast<std::uint64_t>(gMarginDen);
    return out;
  }
  const std::optional<std::int64_t> D0 = denominator();
  if (!D0) {
    if (why) *why = "a coefficient out of range";
    return std::nullopt;
  }
  std::int64_t D = *D0;
  auto scaledOf = [&](const LinX& e) {
    const auto [n, d] = frac(valueOf(e));
    return n * (D / d);
  };
  // each coefficient rounded up (`up`), else all over the common denominator `D`
  auto build = [&](bool up) {
    auto coef = [&](const LinX& e) -> std::int64_t {
      // rounded up from the fraction the answer is snapped to: a few millionths of floating point
      // noise are 0, not a whole term (`(n - j + 1)^2` at 2e-6)
      if (up) {
        const auto [n, d] = frac(valueOf(e));
        return n <= 0 ? 0 : (n + d - 1) / d;
      }
      return scaledOf(e);
    };
    std::vector<Pot> out;
    for (int s = 0; s < b.slots; ++s) {
      Pot pt;
      pt.k = static_cast<std::uint64_t>(std::max<std::int64_t>(0, coef(sl[s].k)));
      for (const SymTerm& t : sl[s].ts) {
        const std::int64_t q = coef(t.q);
        if (q <= 0) continue;
        if (t.fs.size() == 1 && t.fs[0].alts.empty()) pt.es.push_back(linOf(vsmul(q, t.fs[0].sv), vsmul(q, t.fs[0].lv), q * t.fs[0].c));
        else pt.po.push_back({static_cast<std::uint64_t>(q), t.fs});
      }
      out.push_back(std::move(pt));
    }
    return out;
  };
  // Rounding up keeps every comparison only sometimes: it is kept if each is proved again as the
  // certificate will prove it (`polyCertificate`); scaling by `D` multiplies the bound by `D`.
  // Only with products of two terms (small programs, `kPairWeights`).
  if (D > 1 && pairs) {
    std::vector<Pot> up = build(true);
    // a slot that is a constant only (a number before what follows it: the entry's bound) raised to
    // the largest value of the potential after it, under that comparison's premises, plus its cost:
    // rounding the coefficients up raised that potential (`210 n^2` for 209.98 with `n <= 99`)
    for (int round = 0; round < b.slots; ++round) {
      bool changed = false;
      for (const Ob& o : b.obs) {
        Pot& A = up[static_cast<std::size_t>(o.A.slot)];
        if (o.A.sub || !o.extra.empty() || !o.extra2.empty() || o.keptFrom >= 0 || !A.es.empty() || !A.po.empty() ||
            !A.hi.empty() || !A.mo.empty() || !A.ex.empty() || !A.lg.empty())
          continue;
        Pot Bv = up[static_cast<std::size_t>(o.B.slot)];
        if (o.B.sub) {
          for (Lin& e : Bv.es) e = substT(e, o.B.x, o.B.a);
          for (auto& t : Bv.po)
            for (Lin& e : t.second) e = substT(e, o.B.x, o.B.a);
        }
        const auto nb = numericBound(o.prem, Bv);
        if (nb && nb->first + o.w > A.k && nb->first + o.w >= nb->first) A.k = nb->first + o.w, changed = true;
      }
      if (!changed) break;
    }
    if (provedAll(b, up)) {
      // unless the exact coefficients over `D` give a lower number (test `bubble`: 9.5 per square
      // rounded up to 10, 99,805 instead of 94,845)
      if (pre && scaleOut) {
        const std::vector<Pot> ex = build(false);
        const auto nu = numericBound(*pre, up[A0]), ne = numericBound(*pre, ex[A0]);
        if (nu && ne && (ne->first + static_cast<std::uint64_t>(D) - 1) / static_cast<std::uint64_t>(D) < nu->first &&
            provedAll(b, ex, static_cast<std::uint64_t>(D))) {
          *scaleOut = static_cast<std::uint64_t>(D);
          return ex;
        }
      }
      return up;
    }
  }
  // over the common denominator, as a certificate with that divisor (Lean
  // `MiniC.scaledValidated_sound`; the checker multiplies the contracts' bounds too)
  // the coefficients snapped to denominators up to 1000 may miss a comparison with no slack (the
  // linear program's answer needs a finer one): with denominators up to 100,000 when they differ,
  // kept if every comparison is proved and the coarser are not (test `insertion`: 177,609 by the
  // linear search instead of the triangle's 90,296)
  if (pairs) {
    bool finer = false;
    maxDen = 100000;
    for (int s = 0; s < b.slots && !finer; ++s) {
      std::int64_t keep = maxDen;
      auto differ = [&](const LinX& e) {
        maxDen = 1000;
        const auto a = frac(valueOf(e));
        maxDen = keep;
        return frac(valueOf(e)) != a;
      };
      finer = differ(sl[s].k);
      for (const SymTerm& t : sl[s].ts) finer = finer || differ(t.q);
    }
    const std::optional<std::int64_t> D1 = finer ? denominator() : std::nullopt;
    maxDen = 1000;
    if (D1 && *D1 != D && !provedAll(b, build(false), static_cast<std::uint64_t>(D))) {
      maxDen = 100000;
      D = *D1;
      std::vector<Pot> fine = build(false);
      if (provedAll(b, fine, static_cast<std::uint64_t>(D)) || repairConstants(b, fine, static_cast<std::uint64_t>(D))) {
        if (scaleOut && D > 1) *scaleOut = static_cast<std::uint64_t>(D);
        return fine;
      }
      maxDen = 1000;
      D = *D0;
    }
  }
  if (scaleOut && D > 1) *scaleOut = static_cast<std::uint64_t>(D);
  return build(false);
}

/// `refit` with quotients: when the answer has no small common denominator or a comparison misses
/// after rounding, solved again with a little room in every comparison, the coefficients rounded to
/// a fixed denominator (more room or a finer one where products of large values multiply the
/// rounding), kept when all are proved.
std::optional<std::vector<Pot>> refitQ(const Builder& b, int A0, int Bz, const std::set<std::size_t>& known,
                                       const std::vector<Lin>& terms, const std::vector<Lin>& mults, std::size_t deg,
                                       std::string* why, bool pairs, const Assn* pre, std::uint64_t* scaleOut) {
  // (large programs: at once with room, each solve takes tens of seconds)
  const bool large = wideMode() && scaleOut && (b.obs.size() >= kQuotLargeObs || gWeightUnits > 1);
  std::optional<std::vector<Pot>> r;
  if (!large) r = refit(b, A0, Bz, known, terms, mults, deg, why, pairs, pre, scaleOut);
  else if (why) *why = "a coefficient out of range";
  if (!wideMode() || !scaleOut) return r;
  if (r ? provedOrRepaired(b, *r, *scaleOut) : !(why && *why == "a coefficient out of range")) return r;
  for (const auto& [m, den0] : {std::pair<double, std::int64_t>{0.25, 201600}, {2, 100800}}) {
    // (in the units asked, `FixedSlotsScope`)
    const std::int64_t den = gWeightUnits > 1 ? static_cast<std::int64_t>(gWeightUnits) : den0;
    gMargin = m, gMarginDen = den;
    std::uint64_t sc = 1;
    std::string w;
    std::optional<std::vector<Pot>> q = refit(b, A0, Bz, known, terms, mults, deg, &w, pairs, pre, &sc);
    gMargin = 0, gMarginDen = 0;
    const bool ok = q && provedAll(b, *q, sc);
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "REFIT with room %g over %lld: %s\n", m, (long long)den, !q ? w.c_str() : ok ? "proved" : "not proved");
    if (ok) {
      *scaleOut = sc;
      return q;
    }
  }
  return std::nullopt;
}

/// The linear search of graph certificates by HiGHS (`BigLp`) instead of Z3: the constraints and
/// the goal that `solveL` gives Z3 are linear over the reals; HiGHS stops after a number of
/// iterations, where Z3's simplex method may not look at its limits (and runs to the clock).
/// Its answer, in floating point, is rounded to fractions; the certificates prove it again.
struct Z3ToLp {
  BigLp lp;
  std::map<unsigned, int> vars;  // Z3 constant -> variable of the program
  bool ok = true, frozen = false;
  /// `out += m * e`
  void lin(const z3::expr& e, double m, LinX& out) {
    if (!ok) return;
    if (e.is_numeral()) {
      std::int64_t n = 0, d = 1;
      if (!rationalValue(e, n, d)) { ok = false; return; }
      out.k += m * static_cast<double>(n) / static_cast<double>(d);
      return;
    }
    if (e.is_const()) {
      const unsigned id = e.decl().id();
      auto it = vars.find(id);
      if (it == vars.end()) {
        if (frozen) return;  // after the solution: a constant no constraint mentions is 0
        it = vars.emplace(id, lp.var(-BigLp::kInf, BigLp::kInf, 0)).first;
      }
      out.c[it->second] += m;
      return;
    }
    if (!e.is_app()) { ok = false; return; }
    switch (e.decl().decl_kind()) {
      case Z3_OP_ADD:
        for (unsigned i = 0; i < e.num_args(); ++i) lin(e.arg(i), m, out);
        return;
      case Z3_OP_SUB:
        for (unsigned i = 0; i < e.num_args(); ++i) lin(e.arg(i), i == 0 ? m : -m, out);
        return;
      case Z3_OP_UMINUS: lin(e.arg(0), -m, out); return;
      case Z3_OP_TO_REAL: lin(e.arg(0), m, out); return;
      case Z3_OP_MUL: {
        // a product with one factor that is not a number
        double k = m;
        int other = -1;
        for (unsigned i = 0; i < e.num_args(); ++i) {
          if (e.arg(i).is_numeral()) {
            std::int64_t n = 0, d = 1;
            if (!rationalValue(e.arg(i), n, d)) { ok = false; return; }
            k *= static_cast<double>(n) / static_cast<double>(d);
          } else if (other < 0) {
            other = static_cast<int>(i);
          } else {
            ok = false;
            return;
          }
        }
        if (other < 0) out.k += k;
        else lin(e.arg(static_cast<unsigned>(other)), k, out);
        return;
      }
      default: ok = false; return;
    }
  }
  void assertion(const z3::expr& a) {
    if (!ok) return;
    if (a.is_app() && a.decl().decl_kind() == Z3_OP_AND) {
      for (unsigned i = 0; i < a.num_args(); ++i) assertion(a.arg(i));
      return;
    }
    if (!a.is_app() || a.num_args() != 2) { ok = false; return; }
    LinX e;
    lin(a.arg(0), 1, e);
    lin(a.arg(1), -1, e);
    switch (a.decl().decl_kind()) {
      case Z3_OP_LE: lp.row(e, -BigLp::kInf, 0); return;
      case Z3_OP_GE: lp.row(e, 0, BigLp::kInf); return;
      case Z3_OP_EQ: lp.row(e, 0, 0); return;
      default: ok = false; return;
    }
  }
  /// The value of a linear expression at the solution `x`.
  double value(const z3::expr& e, const std::vector<double>& x) {
    LinX l;
    lin(e, 1, l);
    double v = l.k;
    for (const auto& [i, c] : l.c) v += c * x[static_cast<std::size_t>(i)];
    return v;
  }
};

/// The fraction closest to `v` with a denominator at most `maxDen` (continued fractions), if it is
/// within `1e-6` of `v`.
std::optional<std::pair<std::int64_t, std::int64_t>> fractionOf(double v, std::int64_t maxDen = 10000) {
  if (!std::isfinite(v) || std::fabs(v) > 1e12) return std::nullopt;
  const double r = std::round(v);
  if (std::fabs(v - r) < 1e-7) return std::make_pair(static_cast<std::int64_t>(r), std::int64_t{1});
  std::int64_t p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  double x = v;
  for (int i = 0; i < 40; ++i) {
    const double a = std::floor(x);
    const std::int64_t ai = static_cast<std::int64_t>(a);
    const std::int64_t p2 = ai * p1 + p0, q2 = ai * q1 + q0;
    if (q2 > maxDen) break;
    p0 = p1, q0 = q1, p1 = p2, q1 = q2;
    if (std::fabs(v - static_cast<double>(p1) / static_cast<double>(q1)) < 1e-9) break;
    const double f = x - a;
    if (f < 1e-12) break;
    x = 1 / f;
  }
  if (q1 == 0 || std::fabs(v - static_cast<double>(p1) / static_cast<double>(q1)) > 1e-6) return std::nullopt;
  return std::make_pair(p1, q1);
}

/// Set in the search process (`runBounded`): an answer the parent keeps if the clock stops the process.
std::function<void(const LSolution&)> gInterim;
void moreCpu(rlim_t seconds);
/// While it lives, the search process has `kHighsSeconds` more; after it, what was used is added to its
/// seconds, so that the other steps have as many as without it.
struct WorkLimited {
  double from = now();
  WorkLimited() { moreCpu(kHighsSeconds); }
  ~WorkLimited() {
    gFreeSeconds += now() - from;
    moreCpu(1);
  }
  static double now() {
    rusage u{};
    getrusage(RUSAGE_SELF, &u);
    return static_cast<double>(u.ru_utime.tv_sec + u.ru_stime.tv_sec) + static_cast<double>(u.ru_utime.tv_usec + u.ru_stime.tv_usec) * 1e-6;
  }
  WorkLimited(const WorkLimited&) = delete;
  WorkLimited& operator=(const WorkLimited&) = delete;
};

/// `none`: set when the linear program is shown to have no solution.
std::optional<LSolution> solveL(const Builder& b, int A0, int Bz, std::size_t R, const std::vector<Lin>& base,
                                const std::set<std::size_t>& known, std::uint64_t& work, bool& none,
                                const std::vector<std::vector<std::size_t>>& prods = {}) {
  // Components: 0 the base, 1..R the multipliers, then the products of multipliers (Lean
  // `MonoPot`), each giving to its parent (the product without its last factor).
  const std::size_t C = R + 1 + prods.size();
  // frames (Lean `PCmd.frame`): without multipliers; the potential after a frame's body is
  // derived from the one after the frame (`Builder::FrameC`)
  const bool dbg = [] { const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); return d && *d == '1'; }();
  if (!b.frames.empty() && C > 1) return dbg && std::fprintf(stderr, "[lin] frames\n"), std::nullopt;
  // weights in units (`FixedSlotsScope`): not with the costs of callees
  if (gWeightUnits > 1)
    for (const Ob& o : b.obs)
      if (!o.extra.empty()) return dbg && std::fprintf(stderr, "[lin] units with calls\n"), std::nullopt;
  // quadratic terms of a callee's bound: only `refit`
  for (const Ob& o : b.obs)
    if (!o.extra2.empty()) return dbg && std::fprintf(stderr, "[lin] quadratic call terms\n"), std::nullopt;
  std::map<int, const Builder::FrameC*> derivedOf;
  for (const Builder::FrameC& f : b.frames) derivedOf[f.B0] = &f;
  auto factors = [&](std::size_t c) -> std::vector<std::size_t> {
    if (c == 0) return {};
    if (c <= R) return {c - 1};
    return prods[c - R - 1];
  };
  auto parent = [&](std::size_t c) -> std::size_t {
    std::vector<std::size_t> f = factors(c);
    f.pop_back();
    for (std::size_t q = 0; q < C; ++q)
      if (factors(q) == f) return q;
    return C;  // none: the product is not given (it gives nothing)
  };
  struct Coef { Lin t; z3::expr q; };
  struct Comp { std::vector<Coef> cs; z3::expr k; };
  std::size_t systems = 0;
  z3::context ctx;
  z3::optimize opt(ctx);
  auto rv = [&](const std::string& s) { return ctx.real_const(s.c_str()); };
  auto R_ = [&](std::int64_t k) { return ctx.real_val(static_cast<int64_t>(k)); };
  std::vector<int> uses(b.slots, 0), def(b.slots, -1);
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (o.A.sub) return std::nullopt;
    def[o.A.slot] = ++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot && o.extra.empty() && o.extra2.empty() && o.keptFrom < 0 && !o.cut ? static_cast<int>(k) : -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  if (quotMode()) def[A0] = -1;  // (the entry has no quotient: its own unknown, paid by their facts)
  if (gFixedSlots)
    for (const auto& [fs, fp] : *gFixedSlots)
      if (fs >= 0 && fs < b.slots) def[fs] = -1;
  // `CROSSCHECK_LIN_DEBUG=1`: why a linear search ends without a solution
  auto linDebug = [&](const char* why) {
    if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1') {
      std::fprintf(stderr, "[lin] %zu multipliers, %zu terms, %zu obligations, %zu cases: %s\n", R, base.size(),
                   b.obs.size(), systems, why);
      if (d[1] == 'v')
        for (const Lin& t : base) std::fprintf(stderr, "[lin]   term %s\n", linString(t, {}).c_str());
      if (d[1] == 'o')
        for (std::size_t k = 0; k < b.obs.size(); ++k) {
          const Ob& o = b.obs[k];
          std::string pr;
          for (const Lin& e : o.prem) pr += linString(e, {}) + " <= 0; ";
          std::fprintf(stderr, "[lin] ob %zu: %zu + slot %d%s <= slot %d%s | %s\n", k, static_cast<std::size_t>(o.w),
                       o.B.slot, o.B.sub ? (" [x" + std::to_string(o.B.x) + " := " + linString(toLin(o.B.a), {}) + "]").c_str() : "",
                       o.A.slot, def[o.A.slot] == static_cast<int>(k) ? " (defined)" : "", pr.c_str());
        }
    }
  };
  for (int s = 0; s < b.slots; ++s) {
    std::set<int> seen;
    for (int t = s; def[t] >= 0; t = b.obs[def[t]].B.slot)
      if (!seen.insert(t).second) { def[t] = -1; break; }
  }
  std::vector<std::vector<Comp>> sl(b.slots);
  for (int s = 0; s < b.slots; ++s)
    for (std::size_t c = 0; c < C; ++c) {
      const std::string id = std::to_string(s) + "_" + std::to_string(c);
      Comp p{{}, R_(0)};
      const auto fx = gFixedSlots ? gFixedSlots->find(s) : std::map<int, Pot>::const_iterator{};
      if (gFixedSlots && fx != gFixedSlots->end()) {
        // a slot whose potential is given (`FixedSlotsScope`): its terms with whole coefficients
        // (in units of 1/gWeightUnits: the search itself in whole units, exact rationals)
        auto U_ = [&](std::int64_t v) {
          return gWeightUnits > 1 ? ctx.real_val((std::to_string(v) + "/" + std::to_string(gWeightUnits)).c_str()) : R_(v);
        };
        if (c == 0) {
          p.k = U_(static_cast<std::int64_t>(fx->second.k));
          for (const Lin& e : fx->second.es) {
            // the factor of its variables (the terms of the search have coefficients without one:
            // `78 (2049 - i)`, not `6 (26637 - 13 i)`, so that comparisons pair it with `2049 - i`)
            std::int64_t g = 0;
            for (std::int64_t v : e.sv) g = std::gcd(g, std::llabs(v));
            for (std::int64_t v : e.lv) g = std::gcd(g, std::llabs(v));
            if (g == 0) g = std::llabs(e.c);  // a constant
            if (g == 0) {  // `max(0, 0)`: kept as it is given (the parts' potentials compared as written)
              p.cs.push_back(Coef{linOf(e.sv, e.lv, 0), U_(1)});
              continue;
            }
            if (e.c % g != 0) g = 1;
            Lin t = e;
            t.c /= g;
            for (std::int64_t& v : t.sv) v /= g;
            for (std::int64_t& v : t.lv) v /= g;
            p.cs.push_back(Coef{linOf(t.sv, t.lv, t.c), U_(g)});
          }
          // its logarithms, as their cells
          for (const LgTermC& t : fx->second.lg) {
            const std::uint64_t q = t.q;
            const std::optional<std::size_t> cell = logCellFor(PExp{t.e.sv, t.e.c}, PExp{t.d.sv, t.d.c}, t.base);
            if (!cell) return linDebug("a logarithm given without its cell"), std::nullopt;
            Vec v(*cell + 1, 0);
            v[*cell] = 1;
            p.cs.push_back(Coef{Lin{v, {}, 0}, U_(static_cast<std::int64_t>(q))});
          }
        }
      } else if (def[s] < 0 && s != Bz && !derivedOf.count(s)) {
        p.k = rv("k" + id);
        opt.add(p.k >= 0);
        for (std::size_t j = 0; j < base.size(); ++j) {
          bool free = true;
          for (const auto& [z, x] : b.zeroSv) free = free && (z != s || at(base[j].sv, x) == 0);
          if (s == A0)
            for (std::size_t x = 0; x < base[j].sv.size(); ++x) free = free && (base[j].sv[x] == 0 || known.count(x));
          if (!free) continue;
          p.cs.push_back(Coef{base[j], rv("q" + id + "_" + std::to_string(j))});
          opt.add(p.cs.back().q >= 0);
        }
      }
      sl[s].push_back(std::move(p));
    }
  std::vector<bool> done(b.slots, false);
  std::function<void(int)> expand = [&](int s) {
    if (done[s]) return;
    if (auto d = derivedOf.find(s); d != derivedOf.end()) {
      // the part of the potential after the frame that does not touch the variables put back
      done[s] = true;
      expand(d->second->Bf);
      Comp p{{}, R_(0)};
      for (const Coef& q : sl[d->second->Bf][0].cs)
        if (!touches(q.t, d->second->xs)) p.cs.push_back(q);
      sl[s][0] = std::move(p);
      return;
    }
    if (def[s] < 0) return;
    done[s] = true;
    const Ob& o = b.obs[def[s]];
    expand(o.B.slot);
    for (std::size_t c = 0; c < C; ++c) {
      sl[s][c] = sl[o.B.slot][c];
      if (c == 0) sl[s][c].k = sl[s][c].k + R_(static_cast<std::int64_t>(o.w));
      if (o.B.sub)
        for (Coef& q : sl[s][c].cs) q.t = substT(q.t, o.B.x, o.B.a);
    }
  };
  for (int s = 0; s < b.slots; ++s) expand(s);
  // after a frame: no term over both the variables put back and others (Lean: the part after
  // the body is free of them, the kept part over them only)
  for (const Builder::FrameC& f : b.frames)
    for (const Coef& q : sl[f.Bf][0].cs)
      if (touches(q.t, f.xs) && !onlyInXs(q.t, f.xs)) opt.add(q.q == 0);
  for (std::size_t c = 0; c < C; ++c)
    for (const Coef& q : sl[A0][c].cs)
      for (std::size_t x = 0; x < q.t.sv.size(); ++x)
        if (q.t.sv[x] != 0 && !known.count(x)) opt.add(q.q == 0);
  struct Case {
    int k; std::size_t c; std::vector<bool> in; std::vector<z3::expr> nu; std::vector<z3::expr> nuD;
    std::vector<std::pair<std::size_t, std::size_t>> nuDsrc;  // child, its last factor
  };
  std::vector<Case> cases;
  std::vector<std::vector<z3::expr>> ds(b.obs.size());
  unsigned fresh = 0;
  // CROSSCHECK_LIN_CORE=1: each obligation's constraints recorded, for an unsat core when there is
  // no solution (debugging only)
  const char* coreLevel = std::getenv("CROSSCHECK_LIN_CORE");
  const bool coreDbg = coreLevel && (*coreLevel == '1' || *coreLevel == '2');
  std::vector<std::vector<z3::expr>> obCons(b.obs.size());
  std::size_t curOb = 0;
  auto addG = [&](const z3::expr& e) {
    opt.add(e);
    if (coreDbg) obCons[curOb].push_back(e);
  };
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    curOb = k;
    if (def[o.A.slot] == static_cast<int>(k) || (!o.B.sub && o.A.slot == o.B.slot && o.w == 0)) continue;
    for (std::size_t j = 0; j + 1 < C; ++j) {
      ds[k].push_back(rv("d" + std::to_string(k) + "_" + std::to_string(j)));
      addG(ds[k].back() >= 0);
      if (parent(j + 1) == C) addG(ds[k].back() == 0);
    }
    for (std::size_t c = 0; c < C; ++c) {
      Assn prem = o.prem;
      {
        // its factors at least 1 (Lean: `1 - M :: P` for a multiplier, `ms.map (1 - M) ++ P` for a product)
        Assn fs;
        for (std::size_t fct : factors(c)) {
          Lin e;
          e.lv.assign(fct + 1, 0);
          e.lv[fct] = -1;
          e.c = 1;
          fs.push_back(e);
        }
        prem.insert(prem.begin(), fs.begin(), fs.end());
      }
      Comp Bc = sl[o.B.slot][c];
      if (o.B.sub)
        for (Coef& q : Bc.cs) q.t = substT(q.t, o.B.x, o.B.a);
      if (c == 0)
        for (const auto& [q, e] : o.extra) Bc.cs.push_back(Coef{e, R_(static_cast<std::int64_t>(q))});
      if (c == 0 && o.keptFrom >= 0) {  // a frame's entry: the kept part too, and the constant
        const Builder::FrameC* fr = nullptr;
        for (const Builder::FrameC& f : b.frames) if (f.Bf == o.keptFrom) fr = &f;
        for (const Coef& q : sl[o.keptFrom][0].cs)
          if (fr && touches(q.t, fr->xs)) Bc.cs.push_back(q);
        Bc.k = Bc.k + sl[o.keptFrom][0].k;
      }
      const Comp& Ac = sl[o.A.slot][c];
      // the sign of each term of B under the assertion: 1 (>= 0), -1 (<= 0), 0 unknown
      std::vector<int> sign;
      std::size_t open = 0;
      // Graph certificates: a term of unknown sign with the linear part of a term of A is paid by
      // that term, `max(0, t + d) <= max(0, t) + max(0, d)`, instead of a case per sign (2: matched)
      std::vector<int> match(Bc.cs.size(), -1);
      std::vector<z3::expr> rho(Ac.cs.size(), R_(0));
      z3::expr matchedK = R_(0);
      // the sign of each term first; then, only if too many are open, the open terms whose linear
      // part is that of a term of A are paid by those terms (graph certificates), the rest split
      // (a case per sign is exact; paying by A is a restriction that saves cases)
      for (std::size_t i = 0; i < Bc.cs.size(); ++i) {
        const Coef& q = Bc.cs[i];
        const int sg = farkas(prem, q.t) ? -1 : farkas(prem, Lin{vsmul(-1, q.t.sv), vsmul(-1, q.t.lv), -q.t.c}) ? 1 : 0;
        sign.push_back(sg);
        open += sg == 0;
      }
      if (b.cutGuards && open > gOpenBeforeMatch)
        for (std::size_t i = 0; i < Bc.cs.size(); ++i) {
          if (sign[i] != 0) continue;
          const Coef& q = Bc.cs[i];
          // paid by any of the terms of A with the same linear part, in parts the program chooses
          // (`max(0, t + d) <= max(0, t + d_j) + max(0, d - d_j)`)
          const Lin lb = linOf(q.t.sv, q.t.lv, 0);
          std::vector<std::size_t> js;
          for (std::size_t j = 0; j < Ac.cs.size(); ++j) {
            const Lin la = linOf(Ac.cs[j].t.sv, Ac.cs[j].t.lv, 0);
            if (la.sv == lb.sv && la.lv == lb.lv) js.push_back(j);
          }
          // (the last stage: only with a term of A whose constant is at least B's, the others by cases)
          if (gNoMatch)
            js.erase(std::remove_if(js.begin(), js.end(), [&](std::size_t j) { return Ac.cs[j].t.c < q.t.c; }), js.end());
          // (the second refinement for precision, `DominanceScope`) also the terms of A at least it under
          // the premises, `max(0, e) <= max(0, e')` for `e <= e'` (`x - y` below `x` with `y >= 1`:
          // a loop stepped by a variable); else the term of A with its linear part is forced at the
          // loop's head
          const std::size_t sameLin = js.size();
          if (gDominance && !gNoMatch)
            for (std::size_t j = 0; j < Ac.cs.size(); ++j)
              if (std::find(js.begin(), js.end(), j) == js.end() &&
                  farkas(prem, Lin{vadd(q.t.sv, vsmul(-1, Ac.cs[j].t.sv)), vadd(q.t.lv, vsmul(-1, Ac.cs[j].t.lv)), q.t.c - Ac.cs[j].t.c}))
                js.push_back(j);
          if (js.empty()) continue;
          match[i] = static_cast<int>(js[0]);
          z3::expr parts = R_(0);
          for (std::size_t ji = 0; ji < js.size(); ++ji) {
            const std::size_t j = js[ji];
            const z3::expr r = rv("mp" + std::to_string(fresh++));
            addG(r >= 0);
            parts = parts + r;
            rho[j] = rho[j] + r;
            if (ji >= sameLin) {
              // a larger term of another linear part: credited with `m` where `e + m <= e'` and
              // `e' >= m` (`max(0, e) + m <= max(0, e')`)
              const Lin& ea = Ac.cs[j].t;
              for (std::int64_t m = kMatchGainMax; m >= 1; --m)
                if (farkas(prem, Lin{vadd(q.t.sv, vsmul(-1, ea.sv)), vadd(q.t.lv, vsmul(-1, ea.lv)), q.t.c - ea.c + m}) &&
                    farkas(prem, Lin{vsmul(-1, ea.sv), vsmul(-1, ea.lv), m - ea.c})) {
                  matchedK = matchedK - r * R_(m);
                  break;
                }
              continue;
            }
            const std::int64_t dj = Ac.cs[j].t.c;
            if (q.t.c > dj) matchedK = matchedK + r * R_(q.t.c - dj);
            // (the last stage) a smaller constant where A's term is at least m >= 1: `max(0, t + d) +
            // min(d_j - d, m) <= max(0, t + d_j)` (a counter stepped by more than one, `k += 3` below
            // `k < run`); not in the first search: its objective would take such credits for gains
            if (q.t.c < dj && (gNoMatch || gLoopConsts))
              for (std::int64_t m = std::min<std::int64_t>(dj - q.t.c, kMatchGainMax); m >= 1; --m)
                if (farkas(prem, Lin{vsmul(-1, q.t.sv), vsmul(-1, q.t.lv), m - dj})) {
                  matchedK = matchedK - r * R_(m);
                  break;
                }
          }
          addG(parts == q.q);
          sign[i] = 2;
          --open;
        }
      for (std::size_t j = 0; j < Ac.cs.size(); ++j) addG(rho[j] <= Ac.cs[j].q);
      // an open term over a program variable that neither a premise nor a term of A mentions (a
      // variable not yet assigned there) is unbounded with the comparison's other sides fixed: its
      // coefficient is 0, without a case per sign (the Farkas rows of its cases would force it)
      // (without multipliers only: with them, a search that would have stopped at its cases may
      // find a potential with products that the comparisons' certificates then fail to prove, and
      // the polynomial search after it no longer runs; TPDB textbook_ex3)
      if (open > 0 && R == 0) {
        auto mentions = [](const Lin& e, std::size_t x) { return x < e.sv.size() && e.sv[x] != 0; };
        for (std::size_t i = 0; i < Bc.cs.size(); ++i) {
          if (sign[i] != 0) continue;
          const Lin& t = Bc.cs[i].t;
          bool free = false;
          for (std::size_t x = 0; x < t.sv.size() && !free; ++x) {
            if (t.sv[x] == 0) continue;
            free = std::none_of(prem.begin(), prem.end(), [&](const Lin& e) { return mentions(e, x); }) &&
                   std::none_of(Ac.cs.begin(), Ac.cs.end(), [&](const Coef& a) { return mentions(a.t, x); });
          }
          if (!free) continue;
          addG(Bc.cs[i].q == 0);
          sign[i] = 3;  // (in no case)
          --open;
        }
      }
      if (open > 6) {
        if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '2') {
          std::string t;
          for (std::size_t i = 0; i < Bc.cs.size(); ++i)
            if (sign[i] == 0) t += linString(Bc.cs[i].t, {}) + "; ";
          std::string pr;
          for (const Lin& e : prem) pr += linString(e, {}) + " <= 0; ";
          std::fprintf(stderr, "[lin] open terms (obligation %zu, slot %d -> %d): %s| %s\n", k, o.A.slot, o.B.slot, t.c_str(), pr.c_str());
        }
        return linDebug("more than 6 open signs in one comparison"), std::nullopt;
      }
      for (unsigned mask = 0; mask < (1u << open); ++mask) {
        if (++systems > (R == 0 ? (gOpenBeforeMatch > 0 ? kPlainCasesLight : kPlainCases) : kProductCases))
          return linDebug("too many cases"), std::nullopt;
        Case cs{static_cast<int>(k), c, {}, {}, {}, {}};
        std::size_t bit = 0;
        for (int sg : sign) cs.in.push_back(sg == 1 || (sg == 0 && (mask >> bit++ & 1)));
        std::vector<z3::expr> lam;
        for (std::size_t p = 0; p < prem.size(); ++p) {
          lam.push_back(rv("m" + std::to_string(fresh++)));
          addG(lam.back() >= 0);
        }
        for (std::size_t j = 0; j < Ac.cs.size(); ++j) {
          cs.nu.push_back(rv("v" + std::to_string(fresh++)));
          addG(cs.nu.back() >= 0 && cs.nu.back() <= Ac.cs[j].q - rho[j]);
        }
        // what the children give (`d · M_last` on the larger side)
        for (std::size_t ch = 1; ch < C; ++ch)
          if (parent(ch) == c) {
            cs.nuD.push_back(rv("v" + std::to_string(fresh++)));
            cs.nuDsrc.push_back({ch, factors(ch).back()});
            addG(cs.nuD.back() >= 0 && cs.nuD.back() <= ds[k][ch - 1]);
          }
        std::size_t N = 0, M = R;
        auto dims = [&](const Lin& e) { N = std::max(N, e.sv.size()); M = std::max(M, e.lv.size()); };
        for (const Lin& e : prem) dims(e);
        for (const Coef& q : Bc.cs) dims(q.t);
        for (const Coef& q : Ac.cs) dims(q.t);
        auto row = [&](const std::function<std::int64_t(const Lin&)>& f, bool cst) {
          z3::expr g = R_(0);
          for (std::size_t i = 0; i < Bc.cs.size(); ++i)
            if (cs.in[i] && f(Bc.cs[i].t) != 0) g = g + Bc.cs[i].q * R_(f(Bc.cs[i].t));
          for (std::size_t i = 0; i < Ac.cs.size(); ++i)
            if (f(Ac.cs[i].t) != 0) g = g - cs.nu[i] * R_(f(Ac.cs[i].t));
          z3::expr r = R_(0);
          for (std::size_t p = 0; p < prem.size(); ++p)
            if (f(prem[p]) != 0) r = r + lam[p] * R_(f(prem[p]));
          if (cst) {
            // (with quotients, a part whose end is given in fixed units: room for rounding its answer)
            if (c == 0 && wideMode() && gFixedSlots && gWeightUnits > 1) g = g + ctx.real_val("1/20");
            g = g + Bc.k + matchedK - Ac.k + (c == 0 ? R_(static_cast<std::int64_t>(o.w)) : ds[k][c - 1]);
            addG(g <= r);
          }
          return std::make_pair(g, r);
        };
        for (std::size_t i = 0; i < N; ++i) {
          auto [g, r] = row([&](const Lin& e) { return at(e.sv, i); }, false);
          addG(g == r);
        }
        for (std::size_t i = 0; i < M; ++i) {
          auto [g, r] = row([&](const Lin& e) { return at(e.lv, i); }, false);
          for (std::size_t z = 0; z < cs.nuD.size(); ++z)
            if (cs.nuDsrc[z].second == i) g = g - cs.nuD[z];  // `d M_last`
          addG(g == r);
        }
        row([](const Lin& e) { return e.c; }, true);
        cases.push_back(std::move(cs));
      }
    }
  }
  // a recursive function: the potential at the entry at most its summary's bound (`RecCtxC::cap`)
  if (b.rec && b.rec->cap) {
    const SB& cap = *b.rec->cap;
    const std::vector<std::size_t>& vars = b.rec->vars;
    for (std::size_t c = 1; c < C; ++c) {
      opt.add(sl[A0][c].k == 0);
      for (const Coef& q : sl[A0][c].cs) opt.add(q.q == 0);
    }
    z3::expr k = sl[A0][0].k;
    const std::vector<Lin>& defs = b.rec->defTerms;
    std::vector<z3::expr> co(vars.size() + defs.size(), R_(0));
    std::vector<z3::expr> lgCo(b.ownLogs.size(), R_(0));
    for (const Coef& q : sl[A0][0].cs) {
      const Lin& t = q.t;
      // a term that is one of the function's own logarithms: at most the summary's coefficient
      bool isLog = false;
      for (std::size_t d = 0; d < b.ownLogs.size() && !isLog; ++d) {
        const Lin a = linOf(t.sv, t.lv, t.c);
        if (a.sv == unitVec(b.ownLogs[d]) && a.lv.empty() && a.c == 0) {
          lgCo[d] = lgCo[d] + q.q;
          isLog = true;
        }
      }
      if (isLog) continue;
      // a term that is a defined variable's expression (`hi - lo`), with a constant
      bool isDef = false;
      for (std::size_t d = 0; d < defs.size() && !isDef; ++d) {
        Lin a = linOf(t.sv, t.lv, 0), e = linOf(defs[d].sv, defs[d].lv, 0);
        if (a.sv == e.sv && a.lv == e.lv) {
          if (t.c - defs[d].c > 0) k = k + q.q * R_(t.c - defs[d].c);
          co[vars.size() + d] = co[vars.size() + d] + q.q;
          isDef = true;
        }
      }
      if (isDef) continue;
      std::optional<std::size_t> j;
      bool ok = std::all_of(t.lv.begin(), t.lv.end(), [](std::int64_t v) { return v == 0; });
      for (std::size_t x = 0; ok && x < t.sv.size(); ++x)
        if (t.sv[x] != 0) {
          auto it = std::find(vars.begin(), vars.end(), x);
          ok = !j && t.sv[x] > 0 && it != vars.end();
          if (ok) j = static_cast<std::size_t>(it - vars.begin());
        }
      if (!ok) {
        opt.add(q.q == 0);
        continue;
      }
      if (t.c > 0) k = k + q.q * R_(t.c);
      if (j) co[*j] = co[*j] + q.q * R_(t.sv[vars[*j]]);
    }
    opt.add(k <= R_(static_cast<std::int64_t>(cap.c)));
    for (std::size_t j = 0; j < co.size(); ++j)
      opt.add(co[j] <= R_(static_cast<std::int64_t>(j < cap.co.size() ? cap.co[j] : 0)));
    for (std::size_t d = 0; d < lgCo.size(); ++d)
      opt.add(lgCo[d] <= R_(static_cast<std::int64_t>(d < b.rec->capLg.size() ? b.rec->capLg[d] : 0)));
  }
  z3::expr goal = R_(0);
  for (std::size_t c = 0; c < C; ++c) {
    const std::int64_t wt = c == 0 ? 1 : 1000;  // products only where needed
    goal = goal + sl[A0][c].k * R_(wt);
    // a term's constant counts too in graph certificates (`y - x + 1` is worth more than `y - x`)
    for (const Coef& q : sl[A0][c].cs) {
      // a term over variables of known values at the entry (`FixedSlotsScope`): its value there
      if (gEntryValues && c == 0 && q.t.lv.empty()) {
        std::int64_t v = q.t.c;
        bool all = true;
        for (std::size_t x = 0; x < q.t.sv.size() && all; ++x)
          if (q.t.sv[x] != 0) {
            const auto it = gEntryValues->find(x);
            if (it == gEntryValues->end()) all = false;
            else v += q.t.sv[x] * it->second;
          }
        if (all) {
          goal = goal + q.q * R_(std::max<std::int64_t>(v, 0) + 1);
          continue;
        }
      }
      // a term over a variable not yet assigned where runs enter: no number there (any value)
      if (gEntrySeen && c == 0) {
        bool free = false;
        for (std::size_t x = 0; x < q.t.sv.size() && !free; ++x) free = q.t.sv[x] != 0 && gEntrySeen->count(x) == 0;
        if (free) {
          goal = goal + q.q * R_(100000);
          continue;
        }
      }
      goal = goal + q.q * R_((10 + (b.cutGuards ? std::max<std::int64_t>(0, std::min<std::int64_t>(q.t.c, 1000)) : 0)) * wt);
    }
  }
  // First whether there is a solution at all, the equalities solved beforehand.
  bool ok = true;
  std::function<std::pair<std::int64_t, std::int64_t>(const z3::expr&)> rat;
  std::optional<z3::model> md;
  Z3ToLp tl;
  std::vector<double> xs;
  BigLp::Basis basis;
  // HiGHS works in floating point: with large constants (the limits of 32-bit types) its tolerances
  // let a small multiplier hide whole units, so those programs go to Z3, exactly
  bool bigConstants = false;
  for (const Ob& o : b.obs)
    for (const Lin& e : o.prem) bigConstants = bigConstants || std::llabs(e.c) > kExactAbove;
  for (const Lin& t : base) bigConstants = bigConstants || std::llabs(t.c) > kExactAbove;
  if (gFixedSlots)  // and the potentials given
    for (const auto& [fs, fp] : *gFixedSlots) {
      const std::int64_t u = static_cast<std::int64_t>(gWeightUnits);
      bigConstants = bigConstants || fp.k / gWeightUnits > static_cast<std::uint64_t>(kExactAbove);
      for (const Lin& e : fp.es) {
        bigConstants = bigConstants || std::llabs(e.c) / u > kExactAbove;
        for (std::int64_t v : e.sv) bigConstants = bigConstants || std::llabs(v) / u > kExactAbove;
      }
    }
  if (b.cutGuards && !bigConstants) {
    // graph certificates: HiGHS, limited in iterations
    for (const z3::expr& e : opt.assertions()) tl.assertion(e);
    LinX g;
    tl.lin(goal, 1, g);
    if (!tl.ok) return linDebug("not a linear program"), std::nullopt;
    for (const auto& [v, c] : g.c) tl.lp.setCost(v, c);
    long iters = 0;
    bool stopped = false;
    // (the parts of a search by parts are small: ten times the iterations)
    stage("highs");
    BigLp::Result res;
    {
      const WorkLimited free;
      const long byWork = static_cast<long>(kHighsWork / static_cast<double>(std::max<std::size_t>(tl.lp.rows(), 1)));
      res = tl.lp.solve(std::min(gFixedSlots ? 10 * kRefitIterations : kRefitIterations, byWork), 3 * kRefitSeconds, &xs, &iters, &stopped, true, &basis,
                        std::getenv("CROSSCHECK_NO_PATIENCE") ? 0 : kPatience);
    }
    if (stageCell()) stageEnd(stageCell()->work, sizeOf(tl.lp, iters).c_str());
    // fractions in the potentials: whole coefficients by branch and bound (a certificate's
    // potentials are integers; over a common denominator the bound would be multiplied by it)
    if (res == BigLp::Result::Optimal) {
      std::vector<int> coefVars;
      for (int s = 0; s < b.slots; ++s)
        for (std::size_t c = 0; c < C; ++c) {
          auto see = [&](const z3::expr& e) {
            if (!e.is_const() || e.is_numeral()) return;
            LinX l;
            tl.lin(e, 1, l);
            for (const auto& [v, x] : l.c) coefVars.push_back(v);
          };
          see(sl[s][c].k);
          for (const Coef& q : sl[s][c].cs) see(q.q);
        }
      for (const auto& v : ds)
        for (const z3::expr& e : v) {
          LinX l;
          tl.lin(e, 1, l);
          for (const auto& [i, x] : l.c) coefVars.push_back(i);
        }
      bool fractional = false;
      for (int v : coefVars) {
        const double x = xs[static_cast<std::size_t>(v)];
        fractional = fractional || std::fabs(x - std::round(x)) > 1e-7;
      }
      if (fractional && !std::getenv("CROSSCHECK_NO_WHOLE")) {  // (`CROSSCHECK_NO_WHOLE`: a measurement)
        BigLp mip = tl.lp;
        for (int v : coefVars) mip.integer(v);
        std::vector<double> xi;
        long nodes = 0;
        bool stoppedI = false;
        stage("highs whole");
        if (!std::getenv("CROSSCHECK_NO_CLOCK_FALLBACK")) {
          BigLp::mipCpu = static_cast<double>(linearSeconds());
          moreCpu(kAfterWhole);
        }
        const BigLp::Result ri = mip.solve(kRefitIterations, kRefitSeconds, &xi, &nodes, &stoppedI);
        if (stageCell()) stageEnd(stageCell()->work, sizeOf(mip, nodes).c_str());
        if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "[lin] fractions: whole coefficients %s (%ld nodes)\n",
                       ri == BigLp::Result::Optimal ? "found" : "not found", nodes);
        // the solver may stop at its limits with a whole solution far from the best: then the
        // fractions are rounded up instead (and proved again)
        auto cost = [&](const std::vector<double>& v) {
          double t = 0;
          for (const auto& [i, c] : g.c) t += c * v[static_cast<std::size_t>(i)];
          return t;
        };
        if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1' && ri == BigLp::Result::Optimal)
          std::fprintf(stderr, "[lin] fractions: cost %.3f, whole %.3f\n", cost(xs), cost(xi)), linDebug("solved");
        // (`FractionsScope`: only when they cost no more; else a loss noted, `wholeLost`)
        const bool tie = ri == BigLp::Result::Optimal && cost(xi) <= cost(xs) + 1e-6 * (1 + std::fabs(cost(xs)));
        if (ri == BigLp::Result::Optimal && (gPreferFractions ? tie : cost(xi) <= cost(xs) * 2 + 10)) {
          gWholeLost = gWholeLost || !tie;
          xs = std::move(xi);
        }
        else if (ri == BigLp::Result::Optimal) {
          if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1')
            std::fprintf(stderr, "[lin] whole coefficients cost %.0f against %.0f: fractions rounded instead\n",
                         cost(xi), cost(xs));
        }
        if (stoppedI) noteClockStop(__LINE__);
      }
    }
    tl.frozen = true;
    if (stopped) noteClockStop(__LINE__);
    work -= std::min<std::uint64_t>(work, static_cast<std::uint64_t>(iters) * 100 + 1);
    none = res == BigLp::Result::Infeasible;
    if (none && coreDbg) {
      z3::solver sv(ctx);
      std::set<unsigned> tagged;
      for (const auto& v : obCons) for (const z3::expr& e : v) tagged.insert(e.id());
      z3::expr_vector as = opt.assertions();
      for (unsigned i = 0; i < as.size(); ++i)
        if (!tagged.count(as[i].id())) sv.add(as[i]);
      z3::expr_vector gs(ctx);
      for (std::size_t k = 0; k < obCons.size(); ++k) {
        if (obCons[k].empty()) continue;
        z3::expr g = ctx.bool_const(("ob" + std::to_string(k)).c_str());
        for (const z3::expr& e : obCons[k]) sv.add(z3::implies(g, e));
        gs.push_back(g);
      }
      if (sv.check(gs) == z3::unsat) {
        z3::expr_vector core = sv.unsat_core();
        std::fprintf(stderr, "[lin] core:");
        for (unsigned i = 0; i < core.size(); ++i) std::fprintf(stderr, " %s", core[i].to_string().c_str());
        std::fprintf(stderr, "\n");
        if (*coreLevel == '2')  // each obligation of the core: slots, weight, substitution, premises
          for (unsigned i = 0; i < core.size(); ++i) {
            const std::size_t k = std::stoul(core[i].to_string().substr(2));
            const Ob& o = b.obs[k];
            std::string pr;
            for (const Lin& e : o.prem) pr += linString(e, {}) + " <= 0; ";
            std::fprintf(stderr, "[lin]   ob%zu: w %llu + slot %d%s <= slot %d | %s\n", k, (unsigned long long)o.w, o.B.slot,
                         o.B.sub ? (" [x" + std::to_string(o.B.x) + " := " + linString(Lin{o.B.a.sv, {}, o.B.a.c}, {}) + "]").c_str() : "",
                         o.A.slot, pr.c_str());
            if (coreLevel[1] == 'c')  // and its constraints
              for (const z3::expr& e : obCons[k]) std::fprintf(stderr, "[lin]     %s\n", e.to_string().c_str());
          }
      }
    }
    if (res != BigLp::Result::Optimal)
      return linDebug(none ? "no solution" : "no answer (iteration limit)"), std::nullopt;
    rat = [&](const z3::expr& e) -> std::pair<std::int64_t, std::int64_t> {
      const auto f = fractionOf(tl.value(e, xs));
      if (!f) {
        ok = false;
        return {0, 1};
      }
      return *f;
    };
  } else {
    {
      z3::tactic pre = z3::tactic(ctx, "simplify") & z3::tactic(ctx, "propagate-values") & z3::tactic(ctx, "solve-eqs") &
                       z3::tactic(ctx, "smt");
      z3::solver first = pre.mk_solver();
      z3::params fp(ctx);
      fp.set("rlimit", static_cast<unsigned>(R > 0 && base.size() > kShortTerms ? std::min(work, kLinearProductWork) : work));
      fp.set("timeout", kClockMs);
      first.set(fp);
      for (const z3::expr& e : opt.assertions()) first.add(e);
      const z3::check_result any = stageCheck("z3 first", first);
      none = any == z3::unsat;
      if (any != z3::sat) return linDebug(any == z3::unsat ? "no solution" : "no answer"), std::nullopt;
    }
    opt.minimize(goal);
    z3::params p(ctx);
    p.set("rlimit", static_cast<unsigned>(work));
    p.set("timeout", kClockMs);
    opt.set(p);
    const std::uint64_t before = z3limits::used(opt);
    const z3::check_result res = stageCheck("z3 minimize", opt);
    const std::uint64_t used = z3limits::used(opt) - before;
    if (res == z3::unknown && used < work) noteClockStop(__LINE__);
    work -= std::min(work, std::max<std::uint64_t>(used, 1));
    if (res != z3::sat) return linDebug(res == z3::unsat ? "no solution (z3)" : "no answer (z3)"), std::nullopt;
    md = opt.get_model();
    // Coefficients such as 1/2^32 (a term `x` of a 32-bit value is then worth less than 1) give
    // denominators that no certificate can hold: the same program with these terms at 0, a few times.
    for (int round = 0; b.cutGuards && C == 1 && round < 3 && !std::getenv("CROSSCHECK_NO_Z3_FRACTIONS"); ++round) {
      std::vector<z3::expr> vanishing;
      for (int s = 0; s < b.slots; ++s)
        for (const Coef& q : sl[s][0].cs) {
          const z3::expr v = md->eval(q.q, true);
          if (v.is_numeral() && v.as_double() > 0 && v.as_double() < 1e-3) vanishing.push_back(q.q);
        }
      if (vanishing.empty() || work < 2) break;
      opt.push();
      for (const z3::expr& e : vanishing) opt.add(e == 0);
      z3::params pv(ctx);
      pv.set("rlimit", static_cast<unsigned>(work));
      pv.set("timeout", kClockMs);
      opt.set(pv);
      const std::uint64_t beforeV = z3limits::used(opt);
      const z3::check_result rv = stageCheck("z3 minimize without vanishing terms", opt);
      const std::uint64_t usedV = z3limits::used(opt) - beforeV;
      if (rv == z3::unknown && usedV < work) noteClockStop(__LINE__);
      work -= std::min(work - 1, std::max<std::uint64_t>(usedV, 1));
      if (rv != z3::sat) {
        opt.pop();
        break;
      }
      md = opt.get_model();
    }
    rat = [&](const z3::expr& e) -> std::pair<std::int64_t, std::int64_t> {
      z3::expr v = md->eval(e, true);
      std::int64_t n = 0, d = 1;
      if (!rationalValue(v, n, d)) ok = false;
      return {n, d};
    };
  }
  stage("after solve");
  std::int64_t D = 1;
  bool bigD = false;
  auto denominators = [&](const z3::expr& e) {
    auto [n, d] = rat(e);
    D = std::lcm(D, d);
    if (D > 1000000) ok = false, D = 1, bigD = true;
  };
  for (int s = 0; s < b.slots; ++s)
    for (std::size_t c = 0; c < C; ++c) {
      denominators(sl[s][c].k);
      for (const Coef& q : sl[s][c].cs) denominators(q.q);
    }
  // graph certificates: the comparisons are proved again by the certificate step (`polyCertificate`),
  // so the weights found here are not needed; potentials with large denominators (conditions with
  // large constants) rounded up, kept if every comparison is proved again
  if (b.cutGuards && C == 1 && (ok || bigD)) {
    if (ok && D == 1) {
      LSolution r;
      for (int s = 0; s < b.slots; ++s) {
        Pot out;
        out.k = static_cast<std::uint64_t>(std::max<std::int64_t>(0, rat(sl[s][0].k).first));
        for (const Coef& q : sl[s][0].cs)
          if (const std::int64_t v = rat(q.q).first; v != 0)
            out.es.push_back(linOf(vsmul(v, q.t.sv), vsmul(v, q.t.lv), v * q.t.c));
        r.val.push_back(std::move(out));
      }
      return r;
    }
    // (Z3's answer is exact already: its fractions, else rounded, before the search for whole
    // coefficients below, which does not look at its work limit: 60 s on `crc_table`)
    const bool z3Answer = xs.empty() && md && !std::getenv("CROSSCHECK_NO_Z3_FRACTIONS");
    if (bigD && (!xs.empty() || z3Answer) && !b.rec && b.frames.empty() && !realArrays()) {
      // large denominators (the floating point answer of HiGHS): the answer rounded up onto a grid
      // of small denominators, kept if every comparison is proved again with that divisor (Lean
      // `GraphCert.scale`)
      // first an exact solution of the same program, in fractions, over their common denominator as the
      // divisor: the vertex HiGHS found, computed exactly (`BigLp::exactBasic`); if it is not usable or
      // not proved, Z3's simplex over the rationals, within what is left of the work
      using Frac = std::pair<std::int64_t, std::int64_t>;
      auto withFractions = [&](const std::function<Frac(const z3::expr&, bool&)>& value, const char* from) -> std::optional<LSolution> {
        std::int64_t D3 = 1;
        bool fine = true;
        const char* why = "divisor";
        auto q3 = [&](const z3::expr& e) { return value(e, fine); };
        for (int s = 0; s < b.slots && fine; ++s) {
          auto also = [&](std::int64_t d) {
            const __int128 l = static_cast<__int128>(D3 / std::gcd(D3, d)) * d;
            if (l > kExactDivisorMax) fine = false;
            else D3 = static_cast<std::int64_t>(l);
          };
          also(q3(sl[s][0].k).second);
          for (const Coef& q : sl[s][0].cs) also(q3(q.q).second);
        }
        if (fine) why = "size";
        LSolution r;
        // the potentials times the divisor stay well inside 64 bits (`kExactValueMax`)
        for (int s = 0; s < b.slots && fine; ++s) {
          auto big = [&](std::int64_t n, std::int64_t d) {
            return static_cast<long double>(std::llabs(n)) * static_cast<long double>(D3 / d) > kExactValueMax;
          };
          const auto [kn0, kd0] = q3(sl[s][0].k);
          fine = !big(kn0, kd0);
          for (const Coef& q : sl[s][0].cs) {
            const auto [n, d] = q3(q.q);
            long double m = 1;
            for (std::int64_t v : q.t.sv) m = std::max<long double>(m, std::llabs(v));
            m = std::max<long double>(m, std::llabs(q.t.c));
            fine = fine && static_cast<long double>(std::llabs(n)) * static_cast<long double>(D3 / d) * m <= kExactValueMax;
          }
        }
        for (int s = 0; s < b.slots && fine; ++s) {
          Pot out;
          const auto [kn, kd] = q3(sl[s][0].k);
          fine = kn >= 0;
          if (!fine) why = "negative";
          out.k = static_cast<std::uint64_t>(std::max<std::int64_t>(0, kn * (D3 / kd)));
          for (const Coef& q : sl[s][0].cs) {
            const auto [n, d] = q3(q.q);
            if (n <= 0) continue;
            const std::int64_t w = n * (D3 / d);
            out.es.push_back(linOf(vsmul(w, q.t.sv), vsmul(w, q.t.lv), w * q.t.c));
          }
          r.val.push_back(std::move(out));
        }
        stage("prove exact fractions");
        const bool proved = fine && provedAll(b, r.val, static_cast<std::uint64_t>(D3));
        stageEnd(static_cast<double>(D3), (std::string(from) + (!fine ? std::string(", not usable: ") + why : std::string(proved ? ", proved" : ", not proved"))).c_str(), 0);
        if (const char* dd = std::getenv("CROSSCHECK_LIN_DEBUG"); dd && *dd == '1')
          std::fprintf(stderr, "[lin] large denominators: exact solution (%s) over %lld%s\n", from, static_cast<long long>(D3),
                       !fine ? ", not usable" : proved ? ", proved" : ", not proved");
        if (proved) {
          r.scale = static_cast<std::uint64_t>(D3);
          return r;
        }
        return std::nullopt;
      };
      if (z3Answer) {
        auto value = [&](const z3::expr& e, bool& fine) -> Frac {
          std::int64_t n = 0, d = 1;
          if (!rationalValue(md->eval(e, true), n, d)) fine = false;
          return {n, d};
        };
        if (std::optional<LSolution> r = withFractions(value, "z3 minimize")) return r;
      }
      auto approx = [&](const z3::expr& e) -> double {
        if (!z3Answer) return tl.value(e, xs);
        const z3::expr v = md->eval(e, true);
        return v.is_numeral() ? v.as_double() : 1e18;  // (1e18: refused below)
      };
      auto exactly = [&](const BigLp& lp, const BigLp::Basis& at, const char* from) -> std::optional<LSolution> {
        stage("exact basis");
        double steps = 0;
        const auto xe = lp.exactBasic(at, kExactBasisWork, &steps);
        stageEnd(steps, xe ? "found" : "none", 0);
        if (xe) {
          auto value = [&](const z3::expr& e, bool& fine) -> Frac {
            LinX l;
            tl.lin(e, 1, l);
            if (l.k != std::floor(l.k) || std::fabs(l.k) > 1e15) return fine = false, Frac{0, 1};
            __int128 n = static_cast<std::int64_t>(l.k), d = 1;
            for (const auto& [i, c] : l.c) {
              if (c != std::floor(c) || std::fabs(c) > 1e6) return fine = false, Frac{0, 1};
              const auto [xn, xd] = (*xe)[static_cast<std::size_t>(i)];
              n = n * xd + static_cast<__int128>(static_cast<std::int64_t>(c)) * xn * d;
              d *= xd;
              __int128 g = d, h = n < 0 ? -n : n;
              while (h != 0) std::swap(g, h), h %= g;
              n /= g, d /= g;
              if (d > kExactDivisorMax || n > INT64_MAX / 2 || n < -(INT64_MAX / 2)) return fine = false, Frac{0, 1};
            }
            return {static_cast<std::int64_t>(n), static_cast<std::int64_t>(d)};
          };
          return withFractions(value, from);
        }
        linDebug("large denominators: no exact basic solution");
        return std::nullopt;
      };
      if (!basis.col.empty() && !std::getenv("CROSSCHECK_NO_EXACT_BASIS")) {
        if (std::optional<LSolution> r = exactly(tl.lp, basis, "basis")) return r;
        // coefficients such as 1/2^32 give denominators that no certificate can hold: the same program
        // with these terms at 0, a few times, as for Z3's answers above; kept when it costs no more but
        // for `kVanishingCost`
        BigLp less = tl.lp;
        std::vector<double> x = xs;
        auto costOf = [&](const std::vector<double>& v) {
          LinX g;
          tl.lin(goal, 1, g);
          double t = g.k;
          for (const auto& [i, c] : g.c) t += c * v[static_cast<std::size_t>(i)];
          return t;
        };
        for (int round = 0; round < 3 && !std::getenv("CROSSCHECK_NO_VANISHING"); ++round) {
          bool any = false;
          for (int s = 0; s < b.slots; ++s)
            for (const Coef& q : sl[s][0].cs) {
              LinX l;
              tl.lin(q.q, 1, l);
              double v = l.k;
              for (const auto& [i, c] : l.c) v += c * x[static_cast<std::size_t>(i)];
              if (v <= 0 || v >= 1e-3 || l.k != 0) continue;
              any = true;
              less.row(l, -BigLp::kInf, 0);
            }
          if (!any) break;
          stage("highs without vanishing terms");
          std::vector<double> x2;
          BigLp::Basis basis2;
          long it2 = 0;
          bool stop2 = false;
          // (its seconds come on top of what the steps after it have, `kAfterWhole` included)
          rlimit had{};
          const bool limited = getrlimit(RLIMIT_CPU, &had) == 0 && had.rlim_cur != RLIM_INFINITY;
          const double from = WorkLimited::now();
          auto atMost = [&](double more) {
            rlimit l = had;
            l.rlim_cur = std::min<rlim_t>(had.rlim_cur + static_cast<rlim_t>(std::ceil(more)), had.rlim_max);
            if (limited) setrlimit(RLIMIT_CPU, &l);
          };
          atMost(2 * kPatience);
          const BigLp::Result r2 = less.solve(static_cast<long>(kHighsWork / static_cast<double>(std::max<std::size_t>(less.rows(), 1))),
                                              kPatience, &x2, &it2, &stop2, false, &basis2);
          atMost(WorkLimited::now() - from);
          gFreeSeconds += WorkLimited::now() - from;
          if (stageCell()) stageEnd(stageCell()->work, (sizeOf(less, it2) + (r2 == BigLp::Result::Optimal ? ", cost " + std::to_string(costOf(x2)) + " for " + std::to_string(costOf(xs)) : ", none")).c_str());
          if (r2 != BigLp::Result::Optimal || costOf(x2) > costOf(xs) * (1 + kVanishingCost) + kVanishingCost) break;
          x = std::move(x2);
          if (basis2.col.empty()) break;
          if (std::optional<LSolution> r = exactly(less, basis2, "basis without vanishing terms")) return r;
        }
      }
      std::optional<LSolution> rounded;
      for (const std::int64_t d : {1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64}) {
        if (gFixedSlots || rounded) break;  // (rounding would change the given)
        LSolution r;
        bool fine = true;
        for (int s = 0; s < b.slots && fine; ++s) {
          Pot out;
          const double k = std::ceil(approx(sl[s][0].k) * static_cast<double>(d) - 1e-6);
          fine = k >= 0 && k < 9e15;
          out.k = static_cast<std::uint64_t>(std::max(0.0, k));
          for (const Coef& q : sl[s][0].cs) {
            const double v = std::ceil(approx(q.q) * static_cast<double>(d) - 1e-6);
            if (v > 9e15) fine = false;
            if (v >= 1) {
              const std::int64_t w = static_cast<std::int64_t>(v);
              out.es.push_back(linOf(vsmul(w, q.t.sv), vsmul(w, q.t.lv), w * q.t.c));
            }
          }
          r.val.push_back(std::move(out));
        }
        stage("prove rounded");
        const bool provedD = fine && provedAll(b, r.val, static_cast<std::uint64_t>(d));
        if (const char* dd = std::getenv("CROSSCHECK_LIN_DEBUG"); dd && *dd == '1' && !provedD)
          std::fprintf(stderr, "[lin] large denominators: rounded up onto 1/%lld, not proved\n", static_cast<long long>(d));
        if (provedD) {
          r.scale = static_cast<std::uint64_t>(d);
          if (const char* dd = std::getenv("CROSSCHECK_LIN_DEBUG"); dd && *dd == '1')
            std::fprintf(stderr, "[lin] large denominators: rounded up onto 1/%lld and proved\n", static_cast<long long>(d));
          rounded = std::move(r);
        }
      }
      // kept by the parent process if the clock stops the next step
      if (rounded && gInterim && !std::getenv("CROSSCHECK_NO_CLOCK_FALLBACK")) gInterim(*rounded);
      if (!z3Answer) {
        z3::optimize ex(ctx);
        for (const z3::expr& e : opt.assertions()) ex.add(e);
        ex.minimize(goal);
        z3::params pe(ctx);
        pe.set("rlimit", static_cast<unsigned>(std::max<std::uint64_t>(work, 1)));
        pe.set("timeout", kClockMs);
        ex.set(pe);
        const std::uint64_t before3 = z3limits::used(ex);
        const z3::check_result r3 = stageCheck("z3 exact fractions", ex);
        if (r3 == z3::unknown && z3limits::used(ex) - before3 < work) noteClockStop(__LINE__);
        work -= std::min(work, std::max<std::uint64_t>(z3limits::used(ex) - before3, 1));
        if (r3 == z3::sat) {
          const z3::model m3 = ex.get_model();
          auto value = [&](const z3::expr& e, bool& fine) -> Frac {
            std::int64_t n = 0, d = 1;
            if (!rationalValue(m3.eval(e, true), n, d)) fine = false;
            return {n, d};
          };
          if (std::optional<LSolution> r = withFractions(value, "z3")) return r;
        } else if (const char* dd = std::getenv("CROSSCHECK_LIN_DEBUG"); dd && *dd == '1')
          std::fprintf(stderr, "[lin] large denominators: no exact solution (%s)\n", r3 == z3::unsat ? "none" : "no answer");
      }
      if (rounded) return rounded;
    }
    if (bigD) {
      // whole coefficients, exactly: each coefficient equal to an integer unknown, solved again by
      // Z3 within what is left of the work; then every comparison proved again
      int ix = 0;
      for (int s = 0; s < b.slots; ++s) {
        auto whole = [&](const z3::expr& e) {
          if (!e.is_const() || e.is_numeral()) return;
          opt.add(e == z3::to_real(ctx.int_const(("w" + std::to_string(ix++)).c_str())));
        };
        whole(sl[s][0].k);
        for (const Coef& q : sl[s][0].cs) whole(q.q);
      }
      z3::params p2(ctx);
      p2.set("rlimit", static_cast<unsigned>(std::max<std::uint64_t>(work, 1)));
      p2.set("timeout", kClockMs);
      opt.set(p2);
      const std::uint64_t before2 = z3limits::used(opt);
      const z3::check_result r2 = stageCheck("z3 whole", opt);
      const std::uint64_t used2 = z3limits::used(opt) - before2;
      if (r2 == z3::unknown && used2 < work) noteClockStop(__LINE__);
      work -= std::min(work, std::max<std::uint64_t>(used2, 1));
      if (r2 != z3::sat)
        return linDebug(r2 == z3::unsat ? "fractions too large; no whole coefficients"
                                        : "fractions too large; whole coefficients: no answer"),
               std::nullopt;
      const z3::model m2 = opt.get_model();
      LSolution r;
      bool fine = true;
      auto val = [&](const z3::expr& e) -> std::optional<std::int64_t> {
        std::int64_t n = 0, d = 1;
        if (!rationalValue(m2.eval(e, true), n, d) || d != 1) return std::nullopt;
        return n;
      };
      for (int s = 0; s < b.slots && fine; ++s) {
        Pot out;
        const std::optional<std::int64_t> k = val(sl[s][0].k);
        fine = k && *k >= 0;
        out.k = fine ? static_cast<std::uint64_t>(*k) : 0;
        for (const Coef& q : sl[s][0].cs) {
          const std::optional<std::int64_t> v = val(q.q);
          if (!v) { fine = false; break; }
          if (*v > 0) out.es.push_back(linOf(vsmul(*v, q.t.sv), vsmul(*v, q.t.lv), *v * q.t.c));
        }
        r.val.push_back(std::move(out));
      }
      stage("prove whole");
      const bool proved = fine && provedAll(b, r.val);
      linDebug(proved ? "fractions too large; whole coefficients proved" : "fractions too large; whole coefficients not proved");
      if (proved) return r;
      return std::nullopt;
    }
  }
  for (const auto& v : ds)
    for (const z3::expr& e : v) denominators(e);
  if (!ok) return linDebug("fractions too large (potentials)"), std::nullopt;
  auto scaled = [&](const z3::expr& e) {
    auto [n, d] = rat(e);
    return n * (D / d);
  };
  LSolution r;
  std::vector<std::vector<std::vector<std::size_t>>> kept(b.slots);  // slot, component: terms kept
  for (int s = 0; s < b.slots; ++s) {
    kept[s].resize(C);
    auto potOf = [&](std::size_t c) {
      Pot out;
      const std::int64_t k = scaled(sl[s][c].k);
      ok = ok && k >= 0;
      out.k = static_cast<std::uint64_t>(std::max<std::int64_t>(0, k));
      for (std::size_t j = 0; j < sl[s][c].cs.size(); ++j) {
        const std::int64_t q = scaled(sl[s][c].cs[j].q);
        if (q == 0) continue;
        const Lin& t = sl[s][c].cs[j].t;
        out.es.push_back(linOf(vsmul(q, t.sv), vsmul(q, t.lv), q * t.c));
        kept[s][c].push_back(j);
      }
      return out;
    };
    Pot pt = potOf(0);
    for (std::size_t c = 1; c <= R; ++c) pt.hi.push_back(potOf(c));
    for (std::size_t c = R + 1; c < C; ++c) {
      Pot q = potOf(c);
      pt.mo.push_back(MonoPotC{factors(c), q.k, q.es});
    }
    r.val.push_back(std::move(pt));
  }
  // HiGHS (graph certificates), fractions: each coefficient rounded up, kept if every comparison is
  // proved again as the certificate will prove it; else all over their common denominator `D`,
  // which multiplies the bound by `D`
  bool rounded = false;
  if (b.cutGuards && !bigConstants && D > 1 && C == 1 && ok && !gFixedSlots) {  // (rounding would change the given)
    std::vector<double> up = xs;
    for (double& v : up) v = std::ceil(v - 1e-6);
    std::vector<Pot> val2;
    bool fine = true;
    for (int s = 0; s < b.slots && fine; ++s) {
      Pot out;
      const double k = std::round(tl.value(sl[s][0].k, up));
      fine = k >= 0;
      out.k = static_cast<std::uint64_t>(std::max(0.0, k));
      for (std::size_t j = 0; j < sl[s][0].cs.size(); ++j) {
        const std::int64_t q = static_cast<std::int64_t>(std::round(tl.value(sl[s][0].cs[j].q, up)));
        if (q <= 0) continue;
        const Lin& t = sl[s][0].cs[j].t;
        out.es.push_back(linOf(vsmul(q, t.sv), vsmul(q, t.lv), q * t.c));
      }
      val2.push_back(std::move(out));
    }
    const bool proved = fine && provedAll(b, val2);
    if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[lin] denominator %lld: rounded up %s\n", static_cast<long long>(D),
                   proved ? "and proved" : "but not proved");
    if (proved) {
      r.val = std::move(val2);
      for (int s = 0; s < b.slots; ++s) {
        kept[s][0].clear();
        for (std::size_t j = 0; j < sl[s][0].cs.size(); ++j)
          if (std::round(tl.value(sl[s][0].cs[j].q, up)) > 0) kept[s][0].push_back(j);
      }
      rounded = true;
    }
  }
  // else the fractions exactly, over their common denominator as the certificate's divisor (Lean
  // `GraphCert.scale`: the weights multiplied by it), not a bound multiplied by it
  if (b.cutGuards && D > 1 && C == 1 && ok && !rounded && !b.rec && b.frames.empty() && !realArrays()) {
    r.scale = static_cast<std::uint64_t>(D);
    if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[lin] denominator %lld: kept as the divisor\n", static_cast<long long>(D));
  }
  for (const auto& v : ds) {
    std::vector<std::uint64_t> o;
    for (const z3::expr& e : v) o.push_back(static_cast<std::uint64_t>(std::max<std::int64_t>(0, scaled(e))));
    r.d.push_back(std::move(o));
  }
  for (const Case& cs : cases) {
    const Ob& o = b.obs[cs.k];
    unsigned mask = 0;
    const std::vector<std::size_t>&kb = kept[o.B.slot][cs.c], &ka = kept[o.A.slot][cs.c];
    for (std::size_t i = 0; i < kb.size(); ++i)
      if (cs.in[kb[i]]) mask |= 1u << i;
    // weights nu / q over a common denominator
    std::int64_t n = 1;
    std::vector<std::pair<std::int64_t, std::int64_t>> mu;
    auto weight = [&](const z3::expr& nu, const z3::expr& q) {
      auto [a, ad] = rat(nu);
      auto [c, cd] = rat(q);
      std::int64_t num = c == 0 ? 0 : a * cd, den = c == 0 ? 1 : ad * c;
      const std::int64_t g = std::gcd(num, den);
      if (g > 1) num /= g, den /= g;
      mu.push_back({num, den});
      n = std::lcm(n, den);
      if (n > 1000000) ok = false, n = 1;
    };
    // the order of Lean: what the children give first in the base (`mulTerms ++ es`), after the
    // terms elsewhere (`es ++ recvTerms`)
    if (cs.c == 0)
      for (std::size_t i = 0; i < cs.nuD.size(); ++i) weight(cs.nuD[i], ds[cs.k][cs.nuDsrc[i].first - 1]);
    for (std::size_t j : ka) weight(cs.nu[j], sl[o.A.slot][cs.c].cs[j].q);
    if (cs.c != 0)
      for (std::size_t i = 0; i < cs.nuD.size(); ++i) weight(cs.nuD[i], ds[cs.k][cs.nuDsrc[i].first - 1]);
    if (!ok) return linDebug("fractions too large (weights)"), std::nullopt;
    std::vector<std::uint64_t> m;
    for (auto [a, dn] : mu) m.push_back(static_cast<std::uint64_t>(a * (n / dn)));
    r.weights.emplace(std::make_tuple(cs.k, cs.c, mask), std::make_pair(static_cast<std::uint64_t>(n), std::move(m)));
  }
  if (!ok) return linDebug("negative constant or fractions too large"), std::nullopt;
  return r;
}

/// `solveL` without multipliers, each potential with one exponential term of the shape `xs`
/// (Lean `ExpTerm`), its coefficients `q_j` unknown too. Each obligation compares the exponential
/// terms as `xmode` decides: in the bases (`Flat`, `Drop`), or `p_B <= p_A` (`Same`) or
/// `p_B <= b p_A` (`Step`), the weights recorded under component `1`. Every condition is linear.
std::optional<LSolution> solveE(const Builder& b, int A0, int Bz, const std::vector<Lin>& base,
                                const std::set<std::size_t>& known, const ExpShape& xs, std::uint64_t& work,
                                bool& none) {
  if (!b.frames.empty()) return std::nullopt;  // frames: only `solveL`
  if (hasExtra(b)) return std::nullopt;
  struct Coef { Lin t; z3::expr q; int comp; std::size_t j; };
  struct Comp { std::vector<Coef> cs; z3::expr k; Lin e; };
  std::size_t systems = 0;
  // `CROSSCHECK_LIN_DEBUG=1`: why a linear search ends without a solution
  auto linDebug = [&](const char* why) {
    if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1') {
      std::fprintf(stderr, "[exp] %zu terms, %zu obligations, %zu cases: %s\n", base.size(),
                   b.obs.size(), systems, why);
      if (d[1] == 'v')
        for (const Lin& t : base) std::fprintf(stderr, "[exp]   term %s\n", linString(t, {}).c_str());
    }
  };
  z3::context ctx;
  z3::optimize opt(ctx);
  auto rv = [&](const std::string& s) { return ctx.real_const(s.c_str()); };
  auto R_ = [&](std::int64_t k) { return ctx.real_val(static_cast<int64_t>(k)); };
  std::vector<int> uses(b.slots, 0), def(b.slots, -1);
  for (std::size_t k = 0; k < b.obs.size(); ++k) {
    const Ob& o = b.obs[k];
    if (o.A.sub) return std::nullopt;
    def[o.A.slot] = ++uses[o.A.slot] == 1 && o.A.slot != Bz && o.A.slot != o.B.slot && o.extra.empty() && o.extra2.empty() && o.keptFrom < 0 && !o.cut ? static_cast<int>(k) : -1;
  }
  for (const auto& zs : b.zeroSv) def[zs.first] = -1;
  if (quotMode()) def[A0] = -1;  // (the entry has no quotient: its own unknown, paid by their facts)
  for (int s = 0; s < b.slots; ++s) {
    std::set<int> seen;
    for (int t = s; def[t] >= 0; t = b.obs[def[t]].B.slot)
      if (!seen.insert(t).second) { def[t] = -1; break; }
  }
  // component 0: the base; component 1: the exponential term
  std::vector<std::array<Comp, 2>> sl;
  for (int s = 0; s < b.slots; ++s) {
    std::array<Comp, 2> v{Comp{{}, R_(0), Lin{}}, Comp{{}, R_(0), xs.e}};
    if (def[s] < 0 && s != Bz)
      for (int c = 0; c < 2; ++c) {
        const std::string id = std::to_string(s) + "_" + std::to_string(c);
        if (c == 0) {
          v[0].k = rv("k" + id);
          opt.add(v[0].k >= 0);
        }
        const std::vector<Lin>& terms = c == 0 ? base : xs.p;
        for (std::size_t j = 0; j < terms.size(); ++j) {
          bool free = true;
          for (const auto& [z, x] : b.zeroSv) free = free && (z != s || at(terms[j].sv, x) == 0);
          if (s == A0)
            for (std::size_t x = 0; x < terms[j].sv.size(); ++x) free = free && (terms[j].sv[x] == 0 || known.count(x));
          if (c == 1 && s == A0)
            for (std::size_t x = 0; x < xs.e.sv.size(); ++x) free = free && (xs.e.sv[x] == 0 || known.count(x));
          if (!free) continue;
          v[c].cs.push_back(Coef{terms[j], rv("q" + id + "_" + std::to_string(j)), c, j});
          opt.add(v[c].cs.back().q >= 0);
        }
      }
    sl.push_back(std::move(v));
  }
  std::vector<bool> done(b.slots, false);
  std::function<void(int)> expand = [&](int s) {
    if (def[s] < 0 || done[s]) return;
    done[s] = true;
    const Ob& o = b.obs[def[s]];
    expand(o.B.slot);
    for (int c = 0; c < 2; ++c) {
      sl[s][c] = sl[o.B.slot][c];
      if (c == 0) sl[s][c].k = sl[s][c].k + R_(static_cast<std::int64_t>(o.w));
      if (o.B.sub) {
        for (Coef& q : sl[s][c].cs) q.t = substT(q.t, o.B.x, o.B.a);
        if (c == 1) sl[s][c].e = substT(sl[s][c].e, o.B.x, o.B.a);
      }
    }
  };
  for (int s = 0; s < b.slots; ++s) expand(s);
  struct Case { int k; int c; std::vector<bool> in; std::vector<z3::expr> nu; std::vector<std::pair<int, std::size_t>> bs, as; };
  std::vector<Case> cases;
  unsigned fresh = 0;
  bool tooMany = false;
  // `w + sum_B <= sum_A` under `prem`, one linear system per choice of the B terms of unknown sign
  auto addCases = [&](int k, int c, const Assn& prem, const Comp& Bc, const Comp& Ac, std::int64_t w) {
    std::vector<int> sign;
    std::size_t open = 0;
    for (const Coef& q : Bc.cs) {
      int sg = farkas(prem, q.t) ? -1 : farkas(prem, Lin{vsmul(-1, q.t.sv), vsmul(-1, q.t.lv), -q.t.c}) ? 1 : 0;
      sign.push_back(sg);
      open += sg == 0;
    }
    if (open > 12) { tooMany = true; return; }
    // `max(0, t)` and `max(0, -t)` are not both positive: those choices are skipped (the
    // certificate's comparison for them is that of the choice without both)
    auto opposite = [](const Lin& a, const Lin& b) {
      return linOf(vsmul(-1, a.sv), vsmul(-1, a.lv), -a.c).sv == linOf(b.sv, b.lv, b.c).sv &&
             linOf(vsmul(-1, a.sv), vsmul(-1, a.lv), -a.c).lv == linOf(b.sv, b.lv, b.c).lv && a.c == -b.c;
    };
    for (unsigned mask = 0; mask < (1u << open); ++mask) {
      Case cs{k, c, {}, {}, {}, {}};
      std::size_t bit = 0;
      for (int sg : sign) cs.in.push_back(sg > 0 || (sg == 0 && (mask >> bit++ & 1)));
      bool both = false;
      for (std::size_t i = 0; i < Bc.cs.size() && !both; ++i)
        for (std::size_t j = i + 1; j < Bc.cs.size() && !both; ++j)
          both = cs.in[i] && cs.in[j] && opposite(Bc.cs[i].t, Bc.cs[j].t);
      if (both) continue;
      if (++systems > kProductCases) { tooMany = true; return; }
      for (const Coef& q : Bc.cs) cs.bs.push_back({q.comp, q.j});
      for (const Coef& q : Ac.cs) cs.as.push_back({q.comp, q.j});
      std::vector<z3::expr> lam;
      for (std::size_t p = 0; p < prem.size(); ++p) {
        lam.push_back(rv("m" + std::to_string(fresh++)));
        opt.add(lam.back() >= 0);
      }
      for (const Coef& q : Ac.cs) {
        cs.nu.push_back(rv("v" + std::to_string(fresh++)));
        opt.add(cs.nu.back() >= 0 && cs.nu.back() <= q.q);
      }
      std::size_t N = 0, M = 0;
      auto dims = [&](const Lin& e) { N = std::max(N, e.sv.size()); M = std::max(M, e.lv.size()); };
      for (const Lin& e : prem) dims(e);
      for (const Coef& q : Bc.cs) dims(q.t);
      for (const Coef& q : Ac.cs) dims(q.t);
      auto row = [&](const std::function<std::int64_t(const Lin&)>& f, bool cst) {
        z3::expr g = R_(0);
        for (std::size_t i = 0; i < Bc.cs.size(); ++i)
          if (cs.in[i] && f(Bc.cs[i].t) != 0) g = g + Bc.cs[i].q * R_(f(Bc.cs[i].t));
        for (std::size_t i = 0; i < Ac.cs.size(); ++i)
          if (f(Ac.cs[i].t) != 0) g = g - cs.nu[i] * R_(f(Ac.cs[i].t));
        z3::expr r = R_(0);
        for (std::size_t p = 0; p < prem.size(); ++p)
          if (f(prem[p]) != 0) r = r + lam[p] * R_(f(prem[p]));
        if (cst) opt.add(g + Bc.k - Ac.k + R_(w) <= r);
        else opt.add(g == r);
      };
      for (std::size_t i = 0; i < N; ++i) row([&](const Lin& e) { return at(e.sv, i); }, false);
      for (std::size_t i = 0; i < M; ++i) row([&](const Lin& e) { return at(e.lv, i); }, false);
      row([](const Lin& e) { return e.c; }, true);
      cases.push_back(std::move(cs));
    }
  };
  for (std::size_t k = 0; k < b.obs.size() && !tooMany; ++k) {
    const Ob& o = b.obs[k];
    if (def[o.A.slot] == static_cast<int>(k) || (!o.B.sub && o.A.slot == o.B.slot && o.w == 0)) continue;
    std::array<Comp, 2> Bv = sl[o.B.slot];
    if (o.B.sub) {
      for (int c = 0; c < 2; ++c)
        for (Coef& q : Bv[c].cs) q.t = substT(q.t, o.B.x, o.B.a);
      Bv[1].e = substT(Bv[1].e, o.B.x, o.B.a);
    }
    // the potential after the function has no exponential term (its certificate's is written
    // without one): its exponent is that of the term 0
    if (o.B.slot == Bz) Bv[1].e = Lin{};
    const std::array<Comp, 2>& Av = sl[o.A.slot];
    Comp Bc = Bv[0], Ac = Av[0];
    Ac.e = Lin{};
    switch (xmode(o.prem, Av[1].e, Bv[1].e)) {
      case XMode::Flat:
        Bc.cs.insert(Bc.cs.end(), Bv[1].cs.begin(), Bv[1].cs.end());
        Ac.cs.insert(Ac.cs.end(), Av[1].cs.begin(), Av[1].cs.end());
        addCases(static_cast<int>(k), 0, o.prem, Bc, Ac, static_cast<std::int64_t>(o.w));
        break;
      case XMode::Drop:
        for (const Coef& q : Bv[1].cs) opt.add(q.q == 0);
        Ac.cs.insert(Ac.cs.end(), Av[1].cs.begin(), Av[1].cs.end());
        addCases(static_cast<int>(k), 0, o.prem, Bc, Ac, static_cast<std::int64_t>(o.w));
        break;
      case XMode::Step: case XMode::Same: {
        addCases(static_cast<int>(k), 0, o.prem, Bc, Ac, static_cast<std::int64_t>(o.w));
        Comp Ax = Av[1];
        if (xmode(o.prem, Av[1].e, Bv[1].e) == XMode::Step)
          for (Coef& q : Ax.cs) {
            const std::int64_t m = static_cast<std::int64_t>(xs.b);
            q.t = Lin{vsmul(m, q.t.sv), vsmul(m, q.t.lv), m * q.t.c};
          }
        addCases(static_cast<int>(k), 1, o.prem, Bv[1], Ax, 0);
        break;
      }
    }
  }
  if (tooMany) return std::nullopt;
  z3::expr goal = sl[A0][0].k;
  // (a term over a variable not yet assigned where runs enter has no number there: dear)
  auto entryFree = [&](const Lin& t) {
    if (!gEntrySeen) return false;
    for (std::size_t x = 0; x < t.sv.size(); ++x)
      if (t.sv[x] != 0 && gEntrySeen->count(x) == 0) return true;
    return false;
  };
  for (const Coef& q : sl[A0][0].cs) goal = goal + q.q * R_(entryFree(q.t) ? 100000 : 10);
  for (const Coef& q : sl[A0][1].cs) goal = goal + q.q * R_(10);
  {
    z3::tactic pre = z3::tactic(ctx, "simplify") & z3::tactic(ctx, "propagate-values") & z3::tactic(ctx, "solve-eqs") &
                     z3::tactic(ctx, "smt");
    z3::solver first = pre.mk_solver();
    z3::params fp(ctx);
    fp.set("rlimit", static_cast<unsigned>(std::min(work, kLinearProductWork)));
    fp.set("timeout", kClockMs);
    first.set(fp);
    for (const z3::expr& e : opt.assertions()) first.add(e);
    const z3::check_result any = stageCheck("exp z3 first", first);
    none = any == z3::unsat;
    if (any != z3::sat) return linDebug(any == z3::unsat ? "no solution" : "no answer"), std::nullopt;
  }
  opt.minimize(goal);
  z3::params p(ctx);
  p.set("rlimit", static_cast<unsigned>(work));
  p.set("timeout", kClockMs);
  opt.set(p);
  const std::uint64_t before = z3limits::used(opt);
  const z3::check_result res = stageCheck("exp z3 minimize", opt);
  const std::uint64_t used = z3limits::used(opt) - before;
  if (res == z3::unknown && used < work) noteClockStop(__LINE__);
  work -= std::min(work, std::max<std::uint64_t>(used, 1));
  if (res != z3::sat) return std::nullopt;
  z3::model md = opt.get_model();
  bool ok = true;
  auto rat = [&](const z3::expr& e) -> std::pair<std::int64_t, std::int64_t> {
    z3::expr v = md.eval(e, true);
    std::int64_t n = 0, d = 1;
    if (!rationalValue(v, n, d)) ok = false;
    return {n, d};
  };
  std::int64_t D = 1;
  auto denominators = [&](const z3::expr& e) {
    auto [n, d] = rat(e);
    D = std::lcm(D, d);
    if (D > 1000000) ok = false, D = 1;
  };
  for (int s = 0; s < b.slots; ++s)
    for (int c = 0; c < 2; ++c) {
      denominators(sl[s][c].k);
      for (const Coef& q : sl[s][c].cs) denominators(q.q);
    }
  if (!ok) return std::nullopt;
  auto scaledQ = [&](const z3::expr& e) {
    auto [n, d] = rat(e);
    return n * (D / d);
  };
  LSolution r;
  // the common denominator as the certificate's divisor where it can be one, as in `solveL`
  // (else the potentials times it stand, a bound `D` times higher)
  if (b.cutGuards && D > 1 && !b.rec && b.frames.empty() && !realArrays() && gWeightUnits <= 1)
    r.scale = static_cast<std::uint64_t>(D);
  // the terms kept in each slot, in the order of its potential: base terms, then the exponential
  // term's, as (component, index of the term in its list)
  std::vector<std::vector<std::pair<int, std::size_t>>> kept(b.slots);
  for (int s = 0; s < b.slots; ++s) {
    Pot pt;
    const std::int64_t k = scaledQ(sl[s][0].k);
    ok = ok && k >= 0;
    pt.k = static_cast<std::uint64_t>(std::max<std::int64_t>(0, k));
    ExpTerm x;
    x.b = xs.b;
    x.e = linOf(sl[s][1].e.sv, sl[s][1].e.lv, sl[s][1].e.c);
    for (int c = 0; c < 2; ++c)
      for (const Coef& q : sl[s][c].cs) {
        const std::int64_t v = scaledQ(q.q);
        if (v == 0) continue;
        const Lin t = linOf(vsmul(v, q.t.sv), vsmul(v, q.t.lv), v * q.t.c);
        (c == 0 ? pt.es : x.pes).push_back(t);
        kept[s].push_back({c, q.j});
      }
    if (s != Bz) pt.ex.push_back(std::move(x));
    r.val.push_back(std::move(pt));
  }
  r.d.assign(b.obs.size(), {});
  for (const Case& cs : cases) {
    const Ob& o = b.obs[cs.k];
    // the order of the terms in the certificate's comparison: base kept then exponential kept
    // (component 0 with the exponential terms appended; component 1 alone)
    auto order = [&](int slot, const std::vector<std::pair<int, std::size_t>>& present) {
      std::vector<std::pair<int, std::size_t>> out;
      for (int c : {0, 1})
        for (const auto& kc : kept[slot])
          if (kc.first == c && std::find(present.begin(), present.end(), kc) != present.end()) out.push_back(kc);
      return out;
    };
    const auto bo = order(o.B.slot, cs.bs), ao = order(o.A.slot, cs.as);
    unsigned mask = 0;
    bool fits = true;
    for (std::size_t i = 0; i < bo.size(); ++i) {
      auto it = std::find(cs.bs.begin(), cs.bs.end(), bo[i]);
      if (it == cs.bs.end()) continue;
      if (cs.in[static_cast<std::size_t>(it - cs.bs.begin())]) mask |= 1u << i;
    }
    std::int64_t n = 1;
    std::vector<std::pair<std::int64_t, std::int64_t>> mu;
    for (const auto& a : ao) {
      auto it = std::find(cs.as.begin(), cs.as.end(), a);
      if (it == cs.as.end()) { fits = false; break; }
      const std::size_t i = static_cast<std::size_t>(it - cs.as.begin());
      const Coef* qa = nullptr;
      for (const Coef& q : sl[o.A.slot][a.first].cs)
        if (q.j == a.second) qa = &q;
      if (!qa) { fits = false; break; }
      auto [na, ad] = rat(cs.nu[i]);
      auto [nc, cd] = rat(qa->q);
      std::int64_t num = nc == 0 ? 0 : na * cd, den = nc == 0 ? 1 : ad * nc;
      const std::int64_t g = std::gcd(num, den);
      if (g > 1) num /= g, den /= g;
      mu.push_back({num, den});
      n = std::lcm(n, den);
      if (n > 1000000) ok = false, n = 1;
    }
    if (!ok) return std::nullopt;
    if (!fits) continue;
    std::vector<std::uint64_t> m;
    for (auto [a, dn] : mu) m.push_back(static_cast<std::uint64_t>(a * (n / dn)));
    r.weights.emplace(std::make_tuple(cs.k, static_cast<std::size_t>(cs.c), mask),
                      std::make_pair(static_cast<std::uint64_t>(n), std::move(m)));
  }
  if (!ok) return std::nullopt;
  return r;
}

/// `solveL` in a child process with a limit of processor time: on some programs Z3 obeys neither
/// its work limit nor its clock. A search stopped this way counts as stopped by the clock.
std::string pack(const LSolution& r) {
  std::ostringstream o;
  std::function<void(const Pot&)> pot = [&](const Pot& p) {
    o << p.k << ' ' << p.es.size() << ' ';
    for (const Lin& e : p.es) {
      o << e.sv.size() << ' ';
      for (auto v : e.sv) o << v << ' ';
      o << e.lv.size() << ' ';
      for (auto v : e.lv) o << v << ' ';
      o << e.c << ' ';
    }
    o << p.hi.size() << ' ';
    for (const Pot& h : p.hi) pot(h);
    o << p.mo.size() << ' ';
    for (const MonoPotC& m : p.mo) {
      o << m.ms.size() << ' ';
      for (auto v : m.ms) o << v << ' ';
      o << m.pk << ' ' << m.pes.size() << ' ';
      for (const Lin& e : m.pes) {
        o << e.sv.size() << ' ';
        for (auto v : e.sv) o << v << ' ';
        o << e.lv.size() << ' ';
        for (auto v : e.lv) o << v << ' ';
        o << e.c << ' ';
      }
    }
    o << p.ex.size() << ' ';
    for (const ExpTerm& x : p.ex) {
      o << x.b << ' ' << x.pk << ' ';
      for (const Lin* e : {&x.e}) {
        o << e->sv.size() << ' ';
        for (auto v : e->sv) o << v << ' ';
        o << e->lv.size() << ' ';
        for (auto v : e->lv) o << v << ' ';
        o << e->c << ' ';
      }
      o << x.pes.size() << ' ';
      for (const Lin& e : x.pes) {
        o << e.sv.size() << ' ';
        for (auto v : e.sv) o << v << ' ';
        o << e.lv.size() << ' ';
        for (auto v : e.lv) o << v << ' ';
        o << e.c << ' ';
      }
    }
  };
  o << r.val.size() << ' ';
  for (const Pot& p : r.val) pot(p);
  o << r.d.size() << ' ';
  for (const auto& d : r.d) {
    o << d.size() << ' ';
    for (auto v : d) o << v << ' ';
  }
  o << r.weights.size() << ' ';
  for (const auto& [key, nm] : r.weights) {
    o << std::get<0>(key) << ' ' << std::get<1>(key) << ' ' << std::get<2>(key) << ' ' << nm.first << ' ' << nm.second.size() << ' ';
    for (auto v : nm.second) o << v << ' ';
  }
  o << r.scale << ' ' << (r.wholeLost ? 1 : 0) << " end";
  return o.str();
}

std::optional<LSolution> unpack(const std::string& text) {
  std::istringstream in(text);
  LSolution r;
  auto size = [&]() -> std::size_t {
    std::size_t n = 0;
    in >> n;
    return in && n < 1000000 ? n : 0;
  };
  auto lin = [&] {
    Lin e;
    e.sv.resize(size());
    for (auto& v : e.sv) in >> v;
    e.lv.resize(size());
    for (auto& v : e.lv) in >> v;
    in >> e.c;
    return e;
  };
  std::function<Pot()> pot = [&] {
    Pot p;
    in >> p.k;
    for (std::size_t i = size(); i > 0; --i) p.es.push_back(lin());
    for (std::size_t i = size(); i > 0; --i) p.hi.push_back(pot());
    for (std::size_t i = size(); i > 0; --i) {
      MonoPotC m;
      m.ms.resize(size());
      for (auto& v : m.ms) in >> v;
      in >> m.pk;
      for (std::size_t j = size(); j > 0; --j) m.pes.push_back(lin());
      p.mo.push_back(std::move(m));
    }
    for (std::size_t i = size(); i > 0; --i) {
      ExpTerm x;
      in >> x.b >> x.pk;
      x.e = lin();
      for (std::size_t j = size(); j > 0; --j) x.pes.push_back(lin());
      p.ex.push_back(std::move(x));
    }
    return p;
  };
  for (std::size_t i = size(); i > 0; --i) r.val.push_back(pot());
  for (std::size_t i = size(); i > 0; --i) {
    std::vector<std::uint64_t> d(size());
    for (auto& v : d) in >> v;
    r.d.push_back(std::move(d));
  }
  for (std::size_t i = size(); i > 0; --i) {
    int k = 0;
    std::size_t c = 0;
    unsigned mask = 0;
    std::uint64_t n = 0;
    in >> k >> c >> mask >> n;
    std::vector<std::uint64_t> m(size());
    for (auto& v : m) in >> v;
    r.weights.emplace(std::make_tuple(k, c, mask), std::make_pair(n, std::move(m)));
  }
  in >> r.scale;
  int lost = 0;
  in >> lost;
  r.wholeLost = lost != 0;
  std::string end;
  in >> end;
  if (end != "end" || r.scale == 0) return std::nullopt;
  return r;
}

/// The search process may use `seconds` more of processor time.
void moreCpu(rlim_t seconds) {
  rlimit cpu{};
  if (getrlimit(RLIMIT_CPU, &cpu) != 0 || cpu.rlim_cur == RLIM_INFINITY) return;
  cpu.rlim_cur = std::min<rlim_t>(linearSeconds() + static_cast<rlim_t>(gFreeSeconds) + seconds, cpu.rlim_max);
  setrlimit(RLIMIT_CPU, &cpu);
}

bool writeAll(int fd, const std::string& text) {
  for (std::size_t done = 0; done < text.size();) {
    const ssize_t n = write(fd, text.data() + done, text.size() - done);
    if (n <= 0) return false;
    done += static_cast<std::size_t>(n);
  }
  return true;
}

std::optional<LSolution> runBounded(const std::function<std::optional<LSolution>(bool&)>& search, bool& none, int obs) {
  none = false;
  if (gWide && gWideStops <= 0) return std::nullopt;
  int fd[2];
  if (pipe(fd) != 0) return std::nullopt;
  stageCell();
  const pid_t child = fork();
  if (child < 0) {
    close(fd[0]);
    close(fd[1]);
    return std::nullopt;
  }
  if (child == 0) {
    close(fd[0]);
    rlimit core{0, 0}, cpu{linearSeconds(), linearSeconds() + kAfterWhole + kHighsSeconds + 1};
    setrlimit(RLIMIT_CORE, &core);
    setrlimit(RLIMIT_CPU, &cpu);
    signal(SIGXCPU, SIG_DFL);
    if (StageC* p = stageCell()) BigLp::progress = &p->work;
    // an answer to keep if the clock stops the process later, on a line of its own
    gInterim = [&fd](const LSolution& r) {
      LSolution c = r;
      c.wholeLost = gWholeLost;
      writeAll(fd[1], pack(c) + "\n");
    };
    stage("build");
    std::string out;
    try {
      bool shown = false;
      if (std::optional<LSolution> r = search(shown)) r->wholeLost = gWholeLost, out = pack(*r);
      else if (shown) out = "none";
    } catch (const z3::exception& e) {
      if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[lin] z3 exception: %s\n", e.msg());
      out.clear();
    } catch (const std::exception& e) {
      if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[lin] exception: %s\n", e.what());
      out.clear();
    } catch (...) {
      out.clear();
    }
    _exit(writeAll(fd[1], out) ? 0 : 1);
  }
  close(fd[1]);
  std::string text;
  char buf[65536];
  for (;;) {
    const ssize_t n = read(fd[0], buf, sizeof buf);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break;
    text.append(buf, static_cast<std::size_t>(n));
  }
  close(fd[0]);
  int status = 0;
  rusage used{};
  while (wait4(child, &status, 0, &used) < 0 && errno == EINTR) {
  }
  if (WIFSIGNALED(status)) noteClockStop(__LINE__), noteStage(static_cast<double>(used.ru_utime.tv_sec) + static_cast<double>(used.ru_utime.tv_usec) * 1e-6, obs, static_cast<int>(child)), --gWideStops;
  if (!text.empty()) noteSlowAnswer(static_cast<double>(used.ru_utime.tv_sec + used.ru_stime.tv_sec));
  if (const char* d = std::getenv("CROSSCHECK_LIN_DEBUG"); d && *d == '1' && (!WIFEXITED(status) || WEXITSTATUS(status) != 0))
    std::fprintf(stderr, "[lin] search process: %s %d\n", WIFSIGNALED(status) ? "signal" : "exit", WIFSIGNALED(status) ? WTERMSIG(status) : WEXITSTATUS(status));
  const bool ended = WIFEXITED(status) && WEXITSTATUS(status) == 0;
  if (const std::size_t line = text.rfind('\n'); line != std::string::npos)
    text = ended && line + 1 < text.size() ? text.substr(line + 1) : text.substr(0, line);  // the final answer, or the one kept
  else if (!ended)
    return std::nullopt;
  none = text == "none";
  if (none) return std::nullopt;
  std::optional<LSolution> r = unpack(text);
  if (r && r->wholeLost) gWholeLost = true;  // (noted in the search process)
  return r;
}

std::optional<LSolution> solveLBounded(const Builder& b, int A0, int Bz, std::size_t R, const std::vector<Lin>& base,
                                       const std::set<std::size_t>& known, std::uint64_t& work, bool& none,
                                       const std::vector<std::vector<std::size_t>>& prods = {}) {
  const std::string key = [&] {
    std::string k = refitKey(b, A0, Bz, known, base, {}, R, false, nullptr) + std::to_string(gOpenBeforeMatch) +
                    (gPreferFractions ? "f" : "") + (gLinearOnly ? "l" : "") + (gDominance ? "d" : "") + (gConstOver ? "c" : "") + (gNoMatch ? "n" : "") +
                    (gLoopConsts ? "o" : "");
    for (const auto& p : prods) {
      k += ";";
      for (std::size_t i : p) k += "," + std::to_string(i);
    }
    k += "L";
    for (std::size_t x : b.ownLogs) k += std::to_string(x) + ",";
    k += gEntrySeen ? "S" : "";
    if (gEntrySeen)
      for (std::size_t x : *gEntrySeen) k += std::to_string(x) + ",";
    k += gEntryValues ? "V" : "";
    if (gEntryValues)
      for (const auto& [x, v] : *gEntryValues) k += std::to_string(x) + "=" + std::to_string(v) + ",";
    return k + "W" + std::to_string(work);
  }();
  CostScope cost("linear", [&] { return key; });
  // The same question again: the answer given before. The search runs in a process of its own and
  // changes nothing here but what is noted below, and all that it reads is in the key (not for
  // recursive groups, which have more). A search that the clock stopped is kept as well, as in
  // `solveCached`: it would be stopped again (TACLeBench `fft`: 561 s of 20 searches).
  static const bool noMemo = std::getenv("CROSSCHECK_NO_LINEAR_CACHE") != nullptr;
  static const bool check = std::getenv("CROSSCHECK_LINEAR_CHECK") != nullptr;  // (a test: searched again and compared)
  const bool keep = gRefitCache.depth > 0 && !noMemo && !b.rec;
  std::uint64_t fnv = 1469598103934665603ULL;
  for (const char c : key) fnv = (fnv ^ static_cast<unsigned char>(c)) * 1099511628211ULL;
  const auto id = std::make_tuple(std::hash<std::string>{}(key), fnv, key.size());
  const auto it = keep ? gRefitCache.linear.find(id) : gRefitCache.linear.end();
  const bool again = it != gRefitCache.linear.end();
  if (again && !check) {
    none = it->second.none;
    if (gWide && gWideStops <= 0) return none = false, std::nullopt;  // (as `runBounded`)
    if (it->second.stopped) --gWideStops;
    if (it->second.wholeLost) gWholeLost = true;
    cost.found(it->second.r.has_value());
    return it->second.r;
  }
  const bool lost = std::exchange(gWholeLost, false);
  const int stops = gWideStops;
  const bool given = gWide && gWideStops <= 0;  // (not searched at all)
  std::optional<LSolution> r = runBounded([&](bool& shown) { return solveL(b, A0, Bz, R, base, known, work, shown, prods); }, none, static_cast<int>(b.obs.size()));
  if (again) {
    const RefitCache::Linear& o = it->second;
    auto same = [](const Pot& p, const Pot& q) { return p.k == q.k && p.es == q.es && p.po == q.po && p.lg == q.lg; };
    if (o.none != none || o.r.has_value() != r.has_value() || o.wholeLost != gWholeLost ||
        (r && (o.r->scale != r->scale || o.r->d != r->d || !std::equal(r->val.begin(), r->val.end(), o.r->val.begin(), o.r->val.end(), same))))
      std::fprintf(stderr, "LINEAR CHECK FAILED: another answer to the same question\n");
    else
      std::fprintf(stderr, "LINEAR CHECK ok\n");
  } else if (keep && !given) {
    gRefitCache.linear.emplace(id, RefitCache::Linear{r, none, gWholeLost, gWideStops < stops});
  }
  gWholeLost = gWholeLost || lost;
  cost.found(r.has_value());
  cost.rename(r ? "linear: found" : none ? "linear: none" : "linear: gave up");
  return r;
}

std::optional<LSolution> solveEBounded(const Builder& b, int A0, int Bz, const std::vector<Lin>& base,
                                       const std::set<std::size_t>& known, const ExpShape& xs, std::uint64_t& work,
                                       bool& none) {
  CostScope cost("exponential");
  std::optional<LSolution> r = runBounded([&](bool& shown) { return solveE(b, A0, Bz, base, known, xs, work, shown); }, none, static_cast<int>(b.obs.size()));
  cost.found(r.has_value());
  return r;
}

}  // namespace

/// The search over a list of segments between slots (`SegC`): slot 0 is the potential at the
/// entry (`pre`), slot 1 the potential 0 at the end; `synthesizePotentials` is one segment from
/// slot 0 to slot 1, `synthesizeSegments` one per edge of a graph certificate.
static std::optional<PotResult> synthImpl(const std::vector<SegC>& segs, int nslots, const Assn& pre,
                                          std::string* why,
                                          const std::vector<std::optional<CallSummary>>& contracts,
                                          const RecCtxC* rec, const ArraysC* arrays,
                                          std::vector<PNodeP>* progsOut, std::vector<Pot>* potsOut,
                                          const std::vector<Lin>& loopTermsIn = {},
                                          const std::vector<Lin>& testTermsIn = {}, bool cutGuards = false,
                                          bool light = false, const std::vector<Lin>& constTermsIn = {}) {
  const CostScope cost("search: rest");
  std::optional<EqProductsScope> eqProducts;  // see `gEqProducts`
  const std::uint64_t stopsBefore = clockStops();
  // Logarithms `log2 max(1, e)` as cells of a pretend array (`kLogArr`): the function's own terms,
  // the callees' at the arguments of each call, and what they become before each assignment.
  ArraysC logAc = arrays ? *arrays : ArraysC{};
  std::vector<std::size_t> ownLogs;
  {
    std::size_t top = 0;  // a variable number above every variable of the program
    auto see = [&](const Vec& v) { top = std::max(top, v.size()); };
    auto seeA = [&](const Assn& a) { for (const Lin& e : a) see(e.sv); };
    std::vector<std::pair<std::size_t, PExp>> asg;
    std::vector<PExp> callArgs;
    std::function<void(const Node&)> walk = [&](const Node& m) {
      see(m.a.sv);
      top = std::max(top, m.x + 1);
      for (const PExp& g : m.gs) see(g.sv);
      for (const PExp& g : m.inst) see(g.sv);
      seeA(m.pre); seeA(m.post); seeA(m.mid); seeA(m.inv);
      if (m.kind == Node::Assign) asg.push_back({m.x, m.a});
      if (m.kind == Node::Call && m.f < contracts.size() && contracts[m.f] && !contracts[m.f]->lgb.empty()) {
        const std::vector<PExp> ext = instX(*contracts[m.f], m.inst);
        for (const auto& [a, j] : contracts[m.f]->lgb)
          if (j < ext.size()) callArgs.push_back(ext[j]);
      }
      if (m.c1) walk(*m.c1);
      if (m.c2) walk(*m.c2);
      for (const CaseBody& cb : m.cases)
        if (cb.body) walk(*cb.body);
    };
    for (const SegC& sg : segs) {
      walk(*sg.body);
      seeA(sg.P); seeA(sg.Q);
    }
    seeA(pre);
    for (const CellC& c : logAc.cells) top = std::max(top, c.code + 1);
    auto cellFor = [&](PExp e, PExp d = PExp{{}, 1}, std::int64_t base = 2) {
      e = trimP(e), d = trimP(d);
      for (const CellC& c : logAc.cells)
        if (c.arr == kLogArr && c.base == base && c.idx.sv == e.sv && c.idx.c == e.c && trimP(c.den).sv == d.sv && c.den.c == d.c) return c.code;
      logAc.cells.push_back(CellC{top, kLogArr, e, d, base});
      return top++;
    };
    if (rec)
      for (const Lin& t : rec->logTerms) ownLogs.push_back(cellFor(PExp{t.sv, t.c}));
    if (gLogTerms)
      for (const auto& [t, d, base] : *gLogTerms) ownLogs.push_back(cellFor(PExp{t.sv, t.c}, PExp{d.sv, d.c}, base));
    for (const PExp& e : callArgs) cellFor(e);
    // the logarithms of the potentials given (`FixedSlotsScope`)
    if (gFixedSlots)
      for (const auto& [fs, fp] : *gFixedSlots)
        for (const LgTermC& t : fp.lg) ownLogs.push_back(cellFor(PExp{t.e.sv, t.e.c}, PExp{t.d.sv, t.d.c}, t.base));
    // what each becomes before an assignment, and for quotients before a second one (a value doubled
    // through a copy: `level = 2 max; max = level`; only those: more cells, more comparisons)
    std::size_t from = 0;
    for (int round = 0; round < 2; ++round) {
    const std::vector<CellC> first = logAc.cells;
    for (const auto& [x, a] : asg)
      for (std::size_t ci = from; ci < first.size(); ++ci)
        if (const CellC& c = first[ci]; c.arr == kLogArr && (round == 0 || !isOne(Lin{c.den.sv, {}, c.den.c})) &&
                                        (coeff(c.idx.sv, x) != 0 || coeff(c.den.sv, x) != 0)) {
          const Lin moved = subst(Lin{c.idx.sv, {}, c.idx.c}, x, a);
          const Lin movedD = subst(Lin{c.den.sv, {}, c.den.c}, x, a);
          bool noCell = true;
          for (const CellC& d : logAc.cells)
            noCell = noCell && coeff(moved.sv, d.code) == 0 && coeff(movedD.sv, d.code) == 0;
          if (noCell) cellFor(PExp{moved.sv, moved.c}, PExp{movedD.sv, movedD.c}, c.base);
        }
      if (logAc.cells.size() == first.size()) break;
      from = first.size();
    }
  }
  struct ArraysGuard {
    explicit ArraysGuard(const ArraysC* a) { gArrays = a && !a->empty() ? a : nullptr; }
    ~ArraysGuard() { gArrays = nullptr; }
  } arraysGuard(&logAc);
  Builder b;
  b.contracts = contracts;
  b.rec = rec;
  b.ownLogs = ownLogs;
  b.cutGuards = cutGuards;
  for (const SegC& sg : segs) b.collectGhosts(*sg.body);
  for (int i = 0; i < nslots; ++i) b.slot();
  const int A0 = 0, Bz = 1;
  const Assn P0 = b.filt(pre);
  std::vector<std::unique_ptr<Skel>> sks;
  for (const SegC& sg : segs) {
    sks.push_back(b.conv(*sg.body, b.filt(sg.P), sg.A, b.filt(sg.Q), sg.B));
    if (!sks.back()) {
      if (why) *why = b.why;
      return std::nullopt;
    }
  }
  for (std::size_t i = 0; i < loopTermsIn.size(); ++i)
    b.loopTerms.push_back(loopTermsIn[i]),
        b.loopTermDepth.push_back(gLoopDepths && i < gLoopDepths->size() ? (*gLoopDepths)[i] : 0);
  for (const Lin& t : testTermsIn) b.testTerms.push_back(t);
  for (const Lin& t : constTermsIn) b.constTerms.push_back(t);
  std::optional<CostScope> logFacts(std::in_place, "logarithm facts");
  // The facts of the logarithms, from the premises (Lean `LgCert`): each at least 0; at most `k`
  // where its argument is below `2^(k+1)` (`bound`); `k` below another whose argument is at least
  // `2^k` and at least `2^k` times its own (`down`); at most `k` above another whose argument is at
  // least its own divided by `2^k` (`up`). Only the searches read them: the
  // certificate's comparisons prove them again (`potCert`).
  std::vector<CellC> logs;
  {
    for (const CellC& c : logAc.cells)
      if (c.arr == kLogArr) logs.push_back(c);
    for (Ob& o : b.obs) {
      o.premN = o.prem.size();
      if (logs.empty()) continue;
      const Assn P(o.prem.begin(), o.prem.end());
      auto el = [](const CellC& c) { return Lin{c.idx.sv, {}, c.idx.c}; };
      auto dl = [](const CellC& c) { return Lin{c.den.sv, {}, c.den.c}; };
      for (const CellC& ci : logs) {
        o.prem.push_back(Lin{vsmul(-1, unitVec(ci.code)), {}, 0});
        // at most `k` where the argument is below `2^(k+1)`
        if (const std::optional<std::int64_t> u = supOf(P, el(ci))) {
          std::int64_t k = 0;
          for (auto p = powOf(ci.base, 1); p && *p <= *u; p = powOf(ci.base, k + 1)) ++k;
          o.prem.push_back(Lin{unitVec(ci.code), {}, -k});
        }
        for (const CellC& cj : logs) {
          if (ci.code == cj.code || ci.base != cj.base) continue;
          // quotients of different values by different denominators: not compared (the pairs that
          // matter are those of one division or one doubling; each pair costs proofs in every
          // obligation and premises in every later proof)
          const bool sameD = sameDen(dl(ci), dl(cj)), sameE = trimLin(el(ci)) == trimLin(el(cj));
          if (!sameD && !sameE) continue;
          const Lin d{vadd(unitVec(ci.code), vsmul(-1, unitVec(cj.code))), {}, 0};
          // `k` below where `2^k x <= y` and `2^k <= y` (the largest `k` up to a few), else at
          // most `k` above where `x <= 2^k y` (the smallest)
          // (with denominators: Lean `lgOne`, `lgDown`, `lgUp`)
          bool down = false;
          // (a shift on the denominators between quotients of the same value: the step `x = 2 x`)
          const std::int64_t bmax = sameD ? 0 : kLgDenShift;
          for (std::int64_t k = 6; k >= 1 && !down; --k)
            for (std::int64_t bb = 0; bb <= std::min(k, bmax) && !down; ++bb)
              if (lgDown(P, el(ci), dl(ci), el(cj), dl(cj), k, bb, ci.base)) o.prem.push_back(Lin{d.sv, {}, k}), down = true;
          for (std::int64_t k = 0; k <= 2 && !down; ++k)
            if (lgUp(P, el(ci), dl(ci), el(cj), dl(cj), k, ci.base)) {
              o.prem.push_back(Lin{d.sv, {}, -k});
              break;
            }
        }
      }
    }
  }
  logFacts.reset();
  // The dimensions: program and logical variables mentioned anywhere.
  std::size_t n = 0, m = 0;
  for (const Ob& o : b.obs) {
    for (const Lin& e : o.prem) n = std::max(n, e.sv.size()), m = std::max(m, e.lv.size());
    if (o.B.sub) n = std::max({n, o.B.a.sv.size(), o.B.x + 1});
    for (const auto& e : o.extra) n = std::max(n, e.second.sv.size());
  }
  for (std::size_t j : b.ghosts) m = std::max(m, j + 1);
  for (const auto& [s, x] : b.zeroSv) n = std::max(n, x + 1);

  // One term and a linear program first, then one term with choices, then two terms.
  std::vector<Pot> val;
  std::uint64_t scale = 1;  // the divisor of `val` (`refit`; Lean `MiniC.scaledValidated_sound`)
  // a linear solution in the units asked (`FixedSlotsScope`): its divisor must divide them; its
  // potentials multiplied to them
  auto inUnits = [](LSolution& r) {
    if (gWeightUnits <= 1) return true;
    if (gWeightUnits % r.scale != 0) return false;
    const std::uint64_t f = gWeightUnits / r.scale;
    std::vector<Pot> v = r.val;
    for (Pot& x : v)
      if (!scalePotBy(x, f)) return false;
    r.val = std::move(v);
    r.scale = gWeightUnits;
    return true;
  };
  bool undecided = false;  // the linear search could not say that it has no solution
  std::vector<Lin> mults;
  std::map<std::tuple<int, std::size_t, unsigned>, std::pair<std::uint64_t, std::vector<std::uint64_t>>> lweights;
  std::uint64_t work = scaled(kFunctionWork, b.obs.size());
  // The candidate terms: the tests of the loops, what they become before the assignments of
  // the program (`p = r`: the term of `r`), the other tests, the relations kept by loops. A
  // term with the linear part of an earlier one is left out.
  std::vector<Lin> base;
  std::vector<Lin> written;  // each term of `base` as given, before one-value variables are folded
  auto addTerm = [&](const Lin& t1, bool keepConst = false) {
    Lin t0 = t1;
    const Lin w = linOf(t1.sv, t1.lv, t1.c);
    if (gConstVars)  // a variable with one constant value is that value (`ConstVarsScope`)
      for (const auto& [x, v] : *gConstVars)
        if (x < t0.sv.size() && t0.sv[x] != 0) t0.c += t0.sv[x] * v, t0.sv[x] = 0;
    const Lin t = linOf(t0.sv, t0.lv, t0.c);
    // with arrays, room for the terms over cells too (only functions that read arrays)
    if (t.sv.empty() && t.lv.empty()) return;
    // (the last stage: its first extra terms, `keepConst`, beyond the cap)
    if (base.size() >= (gTermCap ? gTermCap : kTerms) + (gArrays ? kArrayTerms : 0) +
                           (keepConst && gConstOver ? kConstOverCap : 0)) {
      gTermCapHit = true;
      return;
    }
    if (gArrays)
      for (const auto& [x, a] : b.assigns)
        if (!substOkT(t, x, a)) {
          if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1')
            std::fprintf(stderr, "[arr] term %s left out: no partner for x%zu\n", linString(t, {}).c_str(), x);
          return;
        }
    // (a term that only the folding made one of another's linear part is kept apart: `2n - max`
    // of a doubled limit is not `n - max`, though with n = 2048 they are `4096 - max`, `2048 - max`)
    for (std::size_t i = 0; i < base.size(); ++i) {
      const Lin& q = base[i];
      if (q.sv == t.sv && q.lv == t.lv && (!keepConst || q.c == t.c) &&
          (q.c == t.c || (written[i].sv == w.sv && written[i].lv == w.lv)))
        return;
    }
    base.push_back(t);
    written.push_back(w);
  };
  // graph certificates of a recursive function: the summary's terms before each assignment and the
  // calls' arguments before their stores, kept apart from terms that differ by a constant
  // (`n - j - 1` left to the loop after `n = n - j - 1`, and `j` of the call, not `n - j`, `j + 1`
  // of the tests: a constant too many per round is more than the summary has); last, where there is
  // room, and in the retry with more terms (`gTermCap`) right after the summary's own terms
  auto recTerms = [&] {
    if (!rec || !b.cutGuards) return;
    for (const Lin& t : rec->terms)
      for (const auto& [x, a] : b.assigns)
        if (at(t.sv, x) != 0) addTerm(substT(t, x, a), true);
    for (const Lin& t : b.callTerms)
      for (const auto& [x, a] : b.assigns)
        if (at(t.sv, x) != 0) addTerm(substT(t, x, a), true);
  };
  if (rec)  // a recursive function: the terms of its summary's bound first
    for (const Lin& t : rec->terms) addTerm(t);
  if (gTermCap) recTerms();
  for (std::size_t c : ownLogs) addTerm(Lin{unitVec(c), {}, 0});  // its own logarithms
  // The sizes of two calls added up, when a variable cancels: `(p - lo) + (hi - p - 1) = hi - lo - 1`,
  // the size of all the parts, known before the split point is chosen. A call's arguments are
  // stored into the callee's parameters first (`hi := p`), so its sizes are taken as they are
  // before those assignments.
  {
    // the same term of the callee's bound (its size) at two different calls
    std::vector<Lin> sizes;
    std::vector<std::pair<std::size_t, std::size_t>> of;
    for (std::size_t k = 0; k < b.callTerms.size(); ++k)
      for (const auto& [x, a] : b.assigns)
        if (at(b.callTerms[k].sv, x) != 0) sizes.push_back(substT(b.callTerms[k], x, a)), of.push_back(b.callTermOf[k]);
    for (std::size_t i = 0; i < sizes.size(); ++i)
      for (std::size_t j = i + 1; j < sizes.size(); ++j) {
        if (of[i].first == of[j].first || of[i].second != of[j].second) continue;
        const Lin& u = sizes[i];
        const Lin& v = sizes[j];
        const Lin sum{vadd(u.sv, v.sv), vadd(u.lv, v.lv), u.c + v.c};
        bool cancels = false;
        for (std::size_t x = 0; x < u.sv.size() && !cancels; ++x) cancels = u.sv[x] != 0 && at(sum.sv, x) == 0;
        if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '2')
          std::fprintf(stderr, "[arr] call sizes %s + %s: %s\n", linString(u, {}).c_str(), linString(v, {}).c_str(),
                       cancels ? "added" : "no");
        if (cancels) addTerm(sum, true);  // kept apart from `hi - lo`: the parts are one shorter
      }
  }
  for (const Lin& t : b.loopTerms) addTerm(t, gLoopConsts);
  // (the refinement for precision) each loop term less one, inside the loop after its test: the test
  // edge pays an iteration from the term (`3 - f` after `f < 4` below `4 - f`), not the constant
  if (gLoopConsts)
    for (const Lin& t : b.loopTerms) {
      bool quot = false;  // (not a quotient less one)
      if (quotMode())
        for (const CellC& c : gArrays->cells) quot = quot || (c.arr == kQuotArr && at(t.sv, c.code) != 0);
      if (!quot) addTerm(Lin{t.sv, t.lv, t.c - 1}, true);
    }
  for (std::size_t k = 0, end = base.size(); k < end; ++k)
    for (const auto& [x, a] : b.assigns)
      if (at(base[k].sv, x) != 0) addTerm(substT(base[k], x, a));
  // with arrays: the terms of the facts, and what the terms over cells were before the
  // assignments that move their cells (`nnz - a[i]` before `i = i + 1` is `nnz - a[i + 1]`), right
  // after the loop terms (the search with fewer terms keeps the first ones)
  if (gArrays) {
    const std::size_t from = base.size();
    for (const Lin& t : b.factTerms) addTerm(t);
    for (std::size_t k = from, end = base.size(); k < end; ++k)
      for (const auto& [x, a] : b.assigns)
        if (at(base[k].sv, x) == 0 && !freeA(*gArrays, base[k], x)) addTerm(substT(base[k], x, a));
  }
  // the logarithms of quotients before each assignment that moves them (`log2(U / (2 len))` before
  // `len = 2 len`): between the test and the step the logarithm has fallen already, so that the costs
  // there are paid from it, not from a constant kept for them (`doubling`: one unit)
  for (std::size_t c : ownLogs)
    if (const CellC* q = logCellOf(c); q && !isOne(Lin{q->den.sv, {}, q->den.c})) {
      const Lin t{unitVec(c), {}, 0};
      for (const auto& [x, a] : b.assigns)
        if ((at(q->idx.sv, x) != 0 || at(q->den.sv, x) != 0) && substOkT(t, x, a)) addTerm(substT(t, x, a));
    }
  for (const Lin& t : b.invTerms) addTerm(t);
  for (const Lin& t : b.testTerms) addTerm(t);
  if (gOnlyTerms) base.clear();  // the last stage of graph certificates: these terms alone
  for (const Lin& t : b.constTerms) addTerm(t, true);
  if (!gTermCap) recTerms();
  // debugging: CROSSCHECK_LIN_ADD="x4:1,x5:-2,c:1;..." adds terms over program variables
  if (const char* add = std::getenv("CROSSCHECK_LIN_ADD"); add && *add) {
    std::string all = add;
    std::size_t p0 = 0;
    while (p0 <= all.size()) {
      const std::size_t e = std::min(all.find(';', p0), all.size());
      const std::string one = all.substr(p0, e - p0);
      Lin t;
      std::size_t q = 0;
      while (q < one.size()) {
        const std::size_t f = std::min(one.find(',', q), one.size());
        const std::string kv = one.substr(q, f - q);
        const std::size_t c = kv.find(':');
        if (c != std::string::npos) {
          const std::int64_t v = std::stoll(kv.substr(c + 1));
          if (kv[0] == 'c') t.c = v;
          else {
            const std::size_t x = std::stoul(kv.substr(1, c - 1));  // `x<i>` is variable i, as `linString` prints it
            if (t.sv.size() <= x) t.sv.resize(x + 1, 0);
            t.sv[x] = v;
          }
        }
        q = f + 1;
      }
      base.push_back(t);
      p0 = e + 1;
    }
  }
  // debugging: CROSSCHECK_LIN_ONLY="t1;t2" keeps only these terms (as `linString` prints them)
  if (const char* only = std::getenv("CROSSCHECK_LIN_ONLY"); only && *only) {
    const std::string want = std::string(";") + only + ";";
    std::vector<Lin> kept;
    for (const Lin& t : base)
      if (want.find(";" + linString(t, {}) + ";") != std::string::npos) kept.push_back(t);
    base = kept;
  }
  // Frames: the terms over the variables put back last, so that the potential after a frame is
  // written as the part after its body followed by the kept part (Lean `QPot.add`)
  if (!b.frames.empty())
    std::stable_partition(base.begin(), base.end(), [&](const Lin& t) { return !touches(t, b.frames.front().xs); });
  if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1') {
    std::fprintf(stderr, "[arr] %zu obligations, %zu cells, terms:\n", b.obs.size(), gArrays ? gArrays->cells.size() : 0);
    for (const Lin& t : base) std::fprintf(stderr, "[arr]   %s\n", linString(t, {}).c_str());
  }
  // At the entry, only variables of which the precondition says something (the parameters).
  std::set<std::size_t> known;
  for (const Lin& e : P0)
    for (std::size_t x = 0; x < e.sv.size(); ++x)
      if (e.sv[x] != 0) known.insert(x);
  for (std::size_t c : ownLogs) known.insert(c);  // its own logarithms (of its parameters)
  // and the cells at a constant index: a fixed element of an array the function does not write
  if (gArrays)
    for (const CellC& c : gArrays->cells)
      if (c.arr != kQuotArr && std::all_of(c.idx.sv.begin(), c.idx.sv.end(), [](std::int64_t v) { return v == 0; })) known.insert(c.code);
  std::vector<Lin> params;
  // a recursive function with variables defined from its parameters (`hi - lo`): those first
  if (rec && rec->rankDef) {
    const std::size_t g = rec->vars.size() + *rec->rankDef;
    Lin e;
    e.lv.assign(g + 1, 0);
    e.lv[g] = 1;
    params.push_back(e);
    m = std::max(m, g + 1);
  }
  // maxima of loop terms (`MaxTermsScope`): the search with products alone, first with them only, then
  // with a few of the loops' terms besides (each open sign doubles the cases)
  if (gMaxShapes) {
    std::string mwhy = "not for arrays, frames or recursion";
    if (!gArrays && !rec && b.frames.empty() && !gFixedSlots)
      for (const std::size_t more : std::set<std::size_t>{0, 4, gMaxModeTerms}) {
        if (more == 0 && gNestShapes->empty()) continue;
        std::vector<Lin> some(base.begin(), base.begin() + static_cast<std::ptrdiff_t>(std::min(more, base.size())));
        std::uint64_t sc = 1;
        std::optional<std::vector<Pot>> r = refit(b, A0, Bz, known, some, {}, 0, &mwhy, false, &P0, &sc);
        if (!r || !provedOrRepaired(b, *r, sc)) continue;
        // the first answer, unless one with more terms has a lower number
        const auto n0 = val.empty() ? std::nullopt : numericBound(P0, val[A0]), n1 = numericBound(P0, (*r)[A0]);
        if (val.empty() || (n0 && n1 && (n1->first + sc - 1) / sc < (n0->first + scale - 1) / scale)) val = std::move(*r), scale = sc;
        if (!n1) break;
      }
    if (val.empty()) {
      if (why) *why = "no potentials with these maxima: " + mwhy;
      return std::nullopt;
    }
  }
  for (std::size_t i = 0; i < m && params.size() < 3 && !b.ghosts.count(i); ++i) {
    Lin e;
    e.lv.assign(i + 1, 0);
    e.lv[i] = 1;
    params.push_back(e);
  }
  try {
    // A second set of terms: the tests of the loops and the variables of the terms.
    std::vector<Lin> second;
    auto addSecond = [&](const Lin& t0) {
      const Lin t = linOf(t0.sv, t0.lv, t0.c);
      if ((t.sv.empty() && t.lv.empty()) || second.size() >= kSecondTerms) return;
      for (const Lin& q : second)
        if (q.sv == t.sv && q.lv == t.lv) return;
      second.push_back(t);
    };
    for (std::size_t k = 0; k < b.loopTerms.size() && second.size() < kShortTerms; ++k) addSecond(b.loopTerms[k]);
    std::set<std::size_t> vars;
    for (const Lin& t : base)
      for (std::size_t x = 0; x < t.sv.size(); ++x)
        if (t.sv[x] != 0) vars.insert(x);
    for (const auto& [x, a] : b.assigns)
      if (vars.count(x))
        for (std::size_t y = 0; y < a.sv.size(); ++y)
          if (a.sv[y] != 0) vars.insert(y);
    auto variable = [](std::size_t x, std::int64_t c) {
      Lin e;
      e.sv.assign(x + 1, 0);
      e.sv[x] = c;
      return e;
    };
    for (std::size_t x : vars)
      if (known.count(x)) addSecond(variable(x, 1)), addSecond(variable(x, -1));
    for (std::size_t x : vars) addSecond(variable(x, 1));
    for (const std::size_t R : params.empty() ? std::vector<std::size_t>{0} : std::vector<std::size_t>{0, params.size()}) {
      auto linear = [&](const std::vector<Lin>& terms) {
        std::uint64_t workL = kLinearWork;
        bool none = false;
        std::optional<LSolution> r = solveLBounded(b, A0, Bz, R, terms, known, workL, none);
        if (!r) return none;
        val = std::move(r->val);
        scale = r->scale;
        lweights = std::move(r->weights);
        if (R > 0) {
          mults.assign(params.begin(), params.end());
        }
        return false;
      };
      // graph certificates: also without terms (constant potentials per copy: no loop, or loops
      // whose tests are not linear)
      if ((base.empty() && !(b.cutGuards && R == 0)) || !val.empty()) continue;
      const bool none = linear(base);
      if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[arr] linear search, %zu multipliers, %zu terms: %s\n", R, base.size(),
                     !val.empty() ? "found" : none ? "no solution" : "undecided (work limit or too many cases)");
      if (!none) undecided = true;
      // Too many cases: fewer terms (with no solution over all of them there is none over some).
      if (!none && val.empty() && base.size() > kShortTerms)
        linear(std::vector<Lin>(base.begin(), base.begin() + kShortTerms));
      if (val.empty() && R == 0 && !second.empty()) linear(second);
      // with arrays: the loop terms and the terms of the facts of the arrays only
      if (val.empty() && gArrays && !b.factTerms.empty()) {
        std::vector<Lin> small;
        auto put = [&](const Lin& t0) {
          const Lin t = linOf(t0.sv, t0.lv, t0.c);
          if (t.sv.empty() && t.lv.empty()) return;
          for (const Lin& q : small)
            if (q.sv == t.sv && q.lv == t.lv) return;
          for (const auto& [x, a] : b.assigns)
            if (!substOkT(t, x, a)) return;
          small.push_back(t);
        };
        for (const Lin& t : b.loopTerms) put(t);
        const std::size_t from = small.size();
        for (const Lin& t : b.factTerms) put(t);
        for (std::size_t k = from, end = small.size(); k < end; ++k)
          for (const auto& [x, a] : b.assigns)
            if (at(small[k].sv, x) == 0 && !freeA(*gArrays, small[k], x)) put(substT(small[k], x, a));
        const bool noneSmall = linear(small);
        if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1')
        {
          std::fprintf(stderr, "[arr] linear search over the array terms (%zu): %s\n", small.size(),
                       !val.empty() ? "found" : noneSmall ? "no solution" : "undecided");
          for (const Lin& t : small) std::fprintf(stderr, "[arr]     %s\n", linString(t, {}).c_str());
        }
      }
    }
    // Products of multipliers (Lean `MonoPot`): with one or two parameters, every product of two
    // or three of them, each giving to its parent; the base and the multipliers as above.
    if (val.empty() && !light && !(gLinearOnly || gLinearScope || gFixedSlots) && !base.empty() && !params.empty() && params.size() <= 2) {
      std::vector<std::vector<std::size_t>> prods;
      const std::size_t R = params.size();
      for (std::size_t deg = 2; deg <= 3; ++deg) {
        std::vector<std::size_t> f(deg, 0);
        for (;;) {
          prods.push_back(f);
          std::size_t i = deg;
          while (i > 0 && f[i - 1] == R - 1) --i;
          if (i == 0) break;
          ++f[i - 1];
          for (std::size_t j = i; j < deg; ++j) f[j] = f[i - 1];
        }
      }
      std::uint64_t workL = kLinearWork;
      bool none = false;
      if (std::optional<LSolution> r = solveLBounded(b, A0, Bz, R, base, known, workL, none, prods)) {
        val = std::move(r->val), scale = r->scale;
        lweights = std::move(r->weights);
        mults.assign(params.begin(), params.end());
      }
    }
    std::optional<std::vector<Pot>> polyFallback;  // see `refit`'s `pairs` below
    std::function<std::optional<std::pair<std::vector<Pot>, std::uint64_t>>()> deepRetry;
    std::uint64_t fallbackScale = 1;
    // the number of a potential with a divisor: the precondition's bound, divided and rounded up
    auto numOf = [&](const Pot& A, std::uint64_t d) -> std::optional<std::uint64_t> {
      const auto nb = numericBound(P0, A);
      if (!nb) return std::nullopt;
      return (nb->first + d - 1) / d;
    };
    // A large coefficient: the one-term search may find a smaller one.
    auto largest = [](const Pot& p) {
      std::int64_t v = 0;
      for (const Lin& e : p.es) {
        for (std::int64_t c : e.sv) v = std::max(v, std::abs(c));
        for (std::int64_t c : e.lv) v = std::max(v, std::abs(c));
      }
      return v;
    };
    auto retryLarge = [&] {
      if (!val.empty() && mults.empty() && largest(val[A0]) >= kLarge && !(gLinearOnly || gLinearScope || gFixedSlots))
        for (const bool fixed : {true, false})
          if (std::optional<std::vector<Pot>> r = [&] {
                CostScope cs("free terms: large coefficient");
                auto q = solve(b, A0, Bz, n, m, 1, fixed, work, why);
                cs.found(q.has_value());
                return q;
              }()) {
            // smaller coefficients, but never a larger number (`scale`: the divisor of `val`)
            const auto nr = numericBound(P0, (*r)[A0]), nv = numericBound(P0, val[A0]);
            const bool larger = nr && nv && nr->first > (nv->first + scale - 1) / scale;
            if (largest((*r)[A0]) < largest(val[A0]) && !larger) {
              val = std::move(*r);
              lweights.clear();
              scale = 1;
            }
            break;
          }
    };
    retryLarge();  // before the products, which compare their number with this one
    bool fromRefit = false;  // the potential found by the products: the retry once more
    // Polynomial potentials (Lean `polyCheck`, Paper I `prop:pot-poly`; `refit`): multipliers over
    // the inputs (the ranges of the inner loops at their entry, pushed out to the inputs), the
    // loops' tests as terms. Also after a potential of the loops' terms times the parameters
    // (`mults`), which pays a nest as a rectangle: with products of two terms (`refit`'s
    // `pairs`), a triangle may cost less.
    // also after a linear potential with a large coefficient (the ranges of the inputs paying
    // an inner loop as a constant): kept if its number is smaller
    auto largeConst = [](const Pot& p) {
      return p.k >= static_cast<std::uint64_t>(kLarge) ||
             std::any_of(p.es.begin(), p.es.end(), [](const Lin& e) { return std::abs(e.c) >= kLarge; });
    };
    if (!(gLinearOnly || gLinearScope) && (val.empty() || !mults.empty() ||
         (largest(val[A0]) >= kLarge || largeConst(val[A0])) && numericBound(P0, val[A0])) && !base.empty()) {
      std::map<std::size_t, std::size_t> logOf;  // program variable -> its logical variable
      for (const Lin& e : P0) {
        std::size_t nx = 0, ng = 0, x = 0, g = 0;
        bool ok = e.c == 0;
        for (std::size_t i = 0; i < e.sv.size(); ++i)
          if (e.sv[i] != 0) { ++nx; x = i; ok = ok && e.sv[i] == 1; }
        for (std::size_t i = 0; i < e.lv.size(); ++i)
          if (e.lv[i] != 0) { ++ng; g = i; ok = ok && e.lv[i] == -1; }
        if (ok && nx == 1 && ng == 1 && !b.ghosts.count(g)) logOf[x] = g;
      }
      std::vector<Lin> cands;
      auto addCand = [&](const Lin& t0) {
        const Lin t = linOf(t0.sv, t0.lv, t0.c);
        if (t.lv.empty() || !t.sv.empty()) return;
        // the same inputs with another constant: keep the larger constant (never smaller)
        for (Lin& q : cands)
          if (q.lv == t.lv) {
            q.c = std::max(q.c, t.c);
            return;
          }
        if (cands.size() < (b.cutGuards ? kPolyMultsGraph : kPolyMults)) cands.push_back(t);
      };
      // A loop variable out of a range: by its loop's limit where its coefficient is positive
      // (`x <= x + t - 1` for a loop term `t` with `-x`, at least 1 in the loop), by its first value
      // where it is negative (a counter that only grows: a guess, which the certificates check).
      auto pushOut = [&](Lin t) -> Lin {
        for (int round = 0; round < 4; ++round) {
          bool changed = false;
          for (std::size_t x = 0; x < t.sv.size(); ++x) {
            const std::int64_t a = t.sv[x];
            if (a == 0 || logOf.count(x)) continue;
            if (a > 0) {
              for (const Lin& lt : b.loopTerms)
                if (at(lt.sv, x) == -1) {
                  t = linOf(vadd(t.sv, vsmul(a, lt.sv)), vadd(t.lv, vsmul(a, lt.lv)), t.c + a * (lt.c - 1));
                  changed = true;
                  break;
                }
            } else {
              for (const auto& [y, e] : b.assigns)
                if (y == x) {
                  t = substT(t, x, e);
                  changed = true;
                  break;
                }
            }
            if (changed) break;
          }
          if (!changed) break;
        }
        return t;
      };
      auto overInputs = [&](const Lin& t0) -> std::optional<Lin> {
        const Lin t = pushOut(t0);
        Lin out{{}, t.lv, t.c};
        for (std::size_t x = 0; x < t.sv.size(); ++x) {
          if (t.sv[x] == 0) continue;
          auto it = logOf.find(x);
          if (it == logOf.end()) return std::nullopt;
          if (out.lv.size() <= it->second) out.lv.resize(it->second + 1, 0);
          out.lv[it->second] += t.sv[x];
        }
        return out;
      };
      std::vector<Lin> resets;  // candidates from an assignment that resets a variable (`y = z`)
      for (std::size_t q = 0; q < b.loopTerms.size(); ++q)
        if (q < b.loopTermDepth.size() && b.loopTermDepth[q] > 0)
          for (const auto& [x, a] : b.assigns)
            if (at(b.loopTerms[q].sv, x) != 0)
              if (std::optional<Lin> l = overInputs(substT(b.loopTerms[q], x, a))) {
                addCand(*l);
                if (at(a.sv, x) == 0) resets.push_back(*l);
              }
      auto single = [&](std::size_t i) {
        Lin e;
        e.lv.assign(i + 1, 0);
        e.lv[i] = 1;
        addCand(e);
      };
      // a recursive function's variables defined from its parameters (`hi - lo`): multipliers first
      if (rec && rec->rankDef) single(rec->vars.size() + *rec->rankDef);
      const std::vector<Lin> forms = cands;
      for (const Lin& f : forms)
        for (std::size_t i = 0; i < f.lv.size(); ++i)
          if (f.lv[i] > 0 && !b.ghosts.count(i)) single(i);
      for (std::size_t i = 0; i < m && (forms.empty() || (rec && rec->rankDef && forms.size() == 1)); ++i)
        if (!b.ghosts.count(i)) single(i);
      // graph certificates: first the parameters, as before the loops' nesting was known; the
      // ranges of the inner loops (`deepCands`, up to three) only when these give nothing (they
      // change the bounds found before, and three make the linear program much larger)
      std::vector<Lin> deepCands, altCands;
      if (b.cutGuards && gLoopDepths) {
        deepCands = std::move(cands);
        cands.clear();
        if (rec && rec->rankDef) single(rec->vars.size() + *rec->rankDef);
        const std::vector<Lin> before = cands;
        for (std::size_t i = 0; i < m && cands.size() < kPolyMults; ++i)
          if (!b.ghosts.count(i)) single(i);
        if (deepCands == cands) deepCands.clear();
        // when these give nothing, the parameters that the function never writes first (`n`, not
        // `i` of `i = 0`: the value a written parameter had at the entry measures nothing after
        // the write; first, they changed bounds found before)
        std::set<std::size_t> written;
        for (const auto& [x, g] : logOf)
          for (const auto& asg : b.assigns)
            if (asg.first == x) written.insert(g);
        std::vector<Lin> usual = std::move(cands);
        cands = before;
        for (const bool w : {false, true})
          for (std::size_t i = 0; i < m && cands.size() < kPolyMults; ++i)
            if (!b.ghosts.count(i) && written.count(i) == static_cast<std::size_t>(w)) single(i);
        if (cands != usual) altCands = std::move(cands);
        cands = std::move(usual);
      }
      std::vector<Lin> pterms;
      auto addP = [&](const Lin& t0) {
        const Lin t = linOf(t0.sv, t0.lv, t0.c);
        if (t.sv.empty() && t.lv.empty()) return;
        for (const Lin& q : pterms)
          if (q.sv == t.sv && q.lv == t.lv && q.c == t.c) return;
        if (pterms.size() >= (wideMode() ? kQuotTerms : gMoreTerms ? kGraphTerms : kTerms)) {
          // (`LargePairsScope(true)` takes more: `n - i - 1`, left out behind the tests that leave the loops,
          // makes `n (n + 1)` of the rounds of a triangle, not `n (n + 2)`)
          gTermsCut = gTermsCut || (b.cutGuards && !wideMode());
          return;
        }
        pterms.push_back(t);
      };
      // the terms of the search without products of two terms: the loops' tests and what they
      // are before the assignments (one per linear part)
      std::vector<Lin> pterms0;
      for (const Lin& t : b.loopTerms) pterms0.push_back(linOf(t.sv, t.lv, t.c));
      for (std::size_t k = 0, end = pterms0.size(); k < end; ++k)
        for (const auto& [x, a] : b.assigns)
          if (at(pterms0[k].sv, x) != 0) {
            const Lin t = substT(pterms0[k], x, a);
            pterms0.push_back(linOf(t.sv, t.lv, t.c));
          }
      {
        std::vector<Lin> u;
        for (const Lin& t : pterms0)
          if (!(t.sv.empty() && t.lv.empty()) && u.size() < kTerms &&
              std::none_of(u.begin(), u.end(), [&](const Lin& q) { return q.sv == t.sv && q.lv == t.lv; }))
            u.push_back(t);
        pterms0 = std::move(u);
      }
      // with products of two terms: every term of the linear searches (`base`)
      // (with quotients the loops' terms, and each less one: an assignment has a potential of its own
      // before and after it, so the terms it makes are never chosen)
      if (wideMode())
        for (const int less : {0, 1})
          for (const Lin& t0 : b.loopTerms) {
            Lin t = t0;
            if (gConstVars)
              for (const auto& [x, v] : *gConstVars)
                if (x < t.sv.size() && t.sv[x] != 0) t.c += t.sv[x] * v, t.sv[x] = 0;
            bool quot = false;
            if (gArrays) for (const CellC& c : gArrays->cells) quot = quot || (c.arr == kQuotArr && at(t.sv, c.code) != 0);
            t.c -= less;
            if (!(quot && less)) addP(t);
          }
      if (wideMode())
        for (std::size_t c : b.ownLogs) addP(Lin{unitVec(c), {}, 0});
      if (!wideMode())
      for (const Lin& t : base) addP(t);
      // the loops' tests after each assignment, also those that differ only by a constant
      // (`n - i - 1` after `i++`: a triangle is `t (t - 1) / 2`, a product of the two)
      for (std::size_t k = 0, end = wideMode() ? 0 : b.loopTerms.size(); k < end; ++k)
        for (const auto& [x, a] : b.assigns)
          if (at(b.loopTerms[k].sv, x) != 0) addP(substT(b.loopTerms[k], x, a));
      if (cands.size() > kPolyMults) cands.resize(kPolyMults);
      const std::size_t R = cands.size();
      if (const char* dbg = std::getenv("CROSSCHECK_POLY_DEBUG"); dbg && *dbg == '1') {
        std::fprintf(stderr, "POLYSEARCH %zu multipliers:", R);
        for (const Lin& c : cands) {
          std::fprintf(stderr, " [");
          for (std::size_t i = 0; i < c.lv.size(); ++i)
            if (c.lv[i]) std::fprintf(stderr, "%lld*g%zu ", static_cast<long long>(c.lv[i]), i);
          std::fprintf(stderr, "%lld]", static_cast<long long>(c.c));
        }
        std::fprintf(stderr, "; %zu terms:", pterms.size());
        for (const Lin& t : pterms) {
          std::fprintf(stderr, " [");
          for (std::size_t i = 0; i < t.sv.size(); ++i)
            if (t.sv[i]) std::fprintf(stderr, "%lld*x%zu ", static_cast<long long>(t.sv[i]), i);
          for (std::size_t i = 0; i < t.lv.size(); ++i)
            if (t.lv[i]) std::fprintf(stderr, "%lld*g%zu ", static_cast<long long>(t.lv[i]), i);
          std::fprintf(stderr, "%lld]", static_cast<long long>(t.c));
        }
        std::fprintf(stderr, "\n");
      }
      if (!pterms.empty()) {
        // Shapes at each program point from the loops' terms and the multipliers (with none,
        // the products of two terms only), every
        // coefficient chosen with the certificates' conditions of every comparison (`refit`).
        const std::size_t deg = R == 1 ? 3 : 2;  // multipliers per term
        std::string rwhy;
        // Products of two terms in two steps: first without multipliers (small: a triangle needs
        // none), then with them (often too large). With both, the one whose comparisons are all
        // proved; with both proved, the smaller number; else the second.
        std::uint64_t vScale = 1, wScale = 1;
        // Loop by loop, first: the loops' guards alone (not the tests that leave them, nor other
        // tests), less one, and where the loops are entered (`LoopGuardsScope`; `N - i` from `N - k`
        // after `k = i`: one loop moves another's counter), times the inputs that limit the inner
        // loops. All of these in one small program: the searches below have some of them each,
        // behind the cap of terms.
        std::optional<std::vector<Pot>> v;
        if (gLoopGuards && !gLoopGuards->empty() && val.empty() && !wideMode() && !rec && !gFixedSlots) {
          std::vector<Lin> own, ms;
          auto addO = [&](const Lin& t0) {
            const Lin t = linOf(t0.sv, t0.lv, t0.c);
            if (!t.sv.empty() && std::find(own.begin(), own.end(), t) == own.end()) own.push_back(t);
          };
          for (const Lin& t : *gLoopGuards) addO(t);
          for (std::size_t k = 0; k < gLoopGuards->size(); ++k)
            if ((*gLoopGuardDepths)[k] > 0)
              for (const auto& [x, g] : logOf)
                if (at((*gLoopGuards)[k].sv, x) > 0 &&
                    std::none_of(b.assigns.begin(), b.assigns.end(), [&, x = x](const auto& s) { return s.first == x; })) {
                  const Lin e{{}, unitVec(g), 0};
                  if (std::find(ms.begin(), ms.end(), e) == ms.end()) ms.push_back(e);
                }
          auto attempt = [&](const char* name, std::size_t degree) {
            if (ms.empty() || ms.size() > kPolyMultsGraph) return;
            CostScope cs(name);
            gMoreCases = true;
            v = refit(b, A0, Bz, known, own, ms, degree, &rwhy, false, nullptr, &vScale);
            if (v && !provedOrRepaired(b, *v, vScale)) v.reset();
            gMoreCases = false;
            gLoopwiseFound = gLoopwiseFound || v;
            cs.found(v.has_value());
            if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1') {
              std::string t;
              for (const Lin& c : own) t += linString(c, {}) + "; ";
              t += "times ";
              for (const Lin& c : ms) t += linString(c, {}) + "; ";
              std::fprintf(stderr, "LOOPWISE %s: %s: %s\n", name, t.c_str(), v ? "found" : rwhy.c_str());
            }
          };
          attempt("loop by loop", std::min<std::size_t>(ms.size(), 2));
          // Then also what reaches the loops' counters through assignments: `while (x > 0)` after
          // `a = y; r = a; x = x + r` is limited by `y`, which no test mentions. Each variable found,
          // with the sign it has in the counter, is a term; each input found, a multiplier.
          if (!v && gLateTerms && !std::getenv("CROSSCHECK_NO_FLOW_TERMS")) {
            const std::size_t nOwn = own.size(), nMs = ms.size();
            std::vector<std::pair<std::size_t, int>> work;
            auto reach = [&](std::size_t x, int sign) {
              if (std::find(work.begin(), work.end(), std::pair(x, sign)) == work.end()) work.push_back({x, sign});
            };
            for (const Lin& t : *gLoopGuards)
              for (std::size_t x = 0; x < t.sv.size(); ++x)
                if (t.sv[x] != 0) reach(x, t.sv[x] > 0 ? 1 : -1);
            const std::size_t fromGuards = work.size();
            for (std::size_t k = 0; k < work.size() && work.size() < kFlowVars; ++k) {
              for (const auto& [x, a] : b.assigns)
                if (x == work[k].first)
                  for (std::size_t y = 0; y < a.sv.size(); ++y)
                    if (y != x && a.sv[y] != 0) reach(y, a.sv[y] > 0 ? work[k].second : -work[k].second);
              // (an unknown value limited by what it was: `z = x; x = ?` with `2 x <= z`, a division)
              const auto [v0, sg] = work[k];
              for (const auto& [z, a] : b.assigns)
                if (z != v0 && at(a.sv, v0) == 1 &&
                    std::any_of(b.obs.begin(), b.obs.end(), [&, z = z, v0 = v0, sg = sg](const Ob& o) {
                      return std::any_of(o.prem.begin(), o.prem.end(), [&](const Lin& f) { return sg * at(f.sv, v0) > 0 && sg * at(f.sv, z) < 0; });
                    }))
                  reach(z, sg);
            }
            for (std::size_t k = 0; k < work.size(); ++k) {
              const auto [x, sign] = work[k];
              const bool written = std::any_of(b.assigns.begin(), b.assigns.end(), [&, x = x](const auto& q) { return q.first == x; });
              if (const auto g = logOf.find(x); g != logOf.end() && !written) {
                const Lin e{{}, unitVec(g->second), 0};
                if (sign > 0 && std::find(ms.begin(), ms.end(), e) == ms.end()) ms.push_back(e);
              } else if (k >= fromGuards) {
                addO(Lin{vsmul(sign, unitVec(x)), {}, 0});
              }
            }
            if (own.size() > nOwn || ms.size() > nMs || ms.size() == 1) {
              // (several factors: one at a time first, a much smaller program)
              if (ms.size() > 1) attempt("loop by loop, through assignments", 1);
              if (!v) attempt("loop by loop, through assignments", ms.size() == 1 ? 3 : 2);
            }
          }
        }
        const bool loopwise = v.has_value();
        if (!v) v = refitQ(b, A0, Bz, known, pterms, {}, 0, &rwhy, true, &P0, &vScale);
        // (with quotients and no multiplier, the same program)
        if (std::optional<std::vector<Pot>> w = loopwise || (wideMode() && cands.empty()) ? std::nullopt : refitQ(b, A0, Bz, known, pterms, cands, deg, &rwhy, true, &P0, &wScale)) {
          // the first only when it has a number and is proved, unless the second is proved too
          // and has a smaller number
          bool first = false;
          if (const auto n1 = v ? numOf((*v)[A0], vScale) : std::nullopt; n1 && provedOrRepaired(b, *v, vScale)) {
            const auto n2 = numOf((*w)[A0], wScale);
            first = !(n2 && *n2 < *n1 && provedOrRepaired(b, *w, wScale));
          }
          if (!first) v = std::move(w), vScale = wScale;
        } else if (!v && !altCands.empty() && altCands.size() <= kPolyMults) {
          const std::size_t degA = altCands.size() == 1 ? 3 : 2;
          eqProducts.emplace();  // on for the rest of the search of this function
          if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1') {
            std::string t;
            for (const Lin& c : altCands) t += linString(c, {}) + "; ";
            std::fprintf(stderr, "REFIT again with the parameters never written first: %s\n", t.c_str());
          }
          // without products of two terms first (smaller), then with them
          if (std::optional<std::vector<Pot>> w2 = refit(b, A0, Bz, known, pterms0, altCands, degA, &rwhy, false, nullptr, &wScale))
            v = std::move(w2), vScale = wScale;
          else if (std::optional<std::vector<Pot>> w3 = refit(b, A0, Bz, known, pterms, altCands, degA, &rwhy, true, &P0, &wScale))
            v = std::move(w3), vScale = wScale;
        }
        if (val.empty() && !loopwise && !(wideMode() && v)) {  // (with quotients: proved, `refitQ`)
          // with nothing found before: the search without products of two terms as before (used
          // at once), unless the products give a smaller number; the products otherwise kept for
          // after the searches below (`polyFallback`), which may find a linear potential
          std::optional<std::vector<Pot>> v0;
          std::uint64_t v0Scale = 1;
          if (R > 0) v0 = refit(b, A0, Bz, known, pterms0, cands, deg, &rwhy, false, nullptr, &v0Scale);
          bool pairsFirst = !v0;
          if (v && v0) {
            const auto n1 = numOf((*v)[A0], vScale), n0 = numOf((*v0)[A0], v0Scale);
            // without numbers (inputs without ranges), the lower at sample values: a triangle
            // `2 x^2` below the rectangle `4 x n` (in a search of its own, kept when lower)
            const bool below = !n1 && !n0 && lowerAtPoints((*v0)[A0], v0Scale, (*v)[A0], vScale, potWeights(P0));
            if (below && b.cutGuards) gPairsWanted = true;
            pairsFirst = (n1 && n0 ? *n1 < *n0 : below && gLargePairs) && provedOrRepaired(b, *v, vScale);
          }
          if (pairsFirst) polyFallback = std::move(v), fallbackScale = vScale;
          v = pairsFirst ? std::nullopt : std::move(v0);
          if (!pairsFirst) vScale = v0Scale;
        }
        // with a number for both, the smaller; else the products (the linear program of `refit`
        // also has the shapes of the multipliers' potential)
        if (v && !val.empty()) {
          const auto nNew = numOf((*v)[A0], vScale);
          const auto nOld = numOf(flatten(mults, val[A0]), scale);
          if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
            std::fprintf(stderr, "REFIT compare: new %lld old %lld (mults %zu)\n", nNew ? (long long)*nNew : -1LL,
                         nOld ? (long long)*nOld : -1LL, mults.size());
          if (nOld && (!nNew || *nNew >= *nOld)) v.reset();
          else if (!nOld && !nNew && potDegree((*v)[A0]) > potDegree(flatten(mults, val[A0]))) v.reset();
          else if (!provedOrRepaired(b, *v, vScale)) v.reset();  // never a proved potential for an unproved one
        }
        if (v) {
          val = std::move(*v);
          lweights.clear();
          mults.clear();
          scale = vScale;
          fromRefit = true;
        } else if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1') {
          std::fprintf(stderr, "REFIT failed: %s\n", rwhy.c_str());
        }
        // the ranges of the inner loops as multipliers: after every other search (`deepRetry`)
        if (!deepCands.empty())
          deepRetry = [&b, A0, Bz, &known, pterms0, deepCands, resets]() -> std::optional<std::pair<std::vector<Pot>, std::uint64_t>> {
            std::string rwhy;
            for (std::size_t k = kPolyMults; k <= kPolyMultsGraph; ++k) {
              std::vector<Lin> dc = deepCands;
              if (dc.size() > k) dc.resize(k);
              if (k > kPolyMults && dc.size() < k) break;
              // three only when one of them is a value that a variable is reset to (the linear
              // program grows with the square of their number)
              if (k > kPolyMults && std::none_of(dc.begin(), dc.end(), [&](const Lin& c) {
                    return std::any_of(resets.begin(), resets.end(), [&](const Lin& r) { return r.lv == c.lv; });
                  }))
                break;
              std::uint64_t mScale = 1;
              // without products of two terms (with them the linear program is several times larger)
              // spent (a few hundred iterations are left), or too large in an earlier attempt of the
              // function (the later attempts have more copies)
              if (gDeepWork < kDeepMin || k >= gDeepTooLarge) break;
              gRefitWorkLeft = gDeepWork;
              const auto tD = std::chrono::steady_clock::now();
              std::optional<std::vector<Pot>> m3 = refit(b, A0, Bz, known, pterms0, dc, 2, &rwhy, false, nullptr, &mScale);
              if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
                std::fprintf(stderr, "DEEP %zu multipliers (%s), %.2f s, work left %.3g: %s\n", dc.size(),
                             [&] {
                               std::string t;
                               for (const Lin& c : dc) t += linString(c, {}) + "; ";
                               return t;
                             }().c_str(),
                             std::chrono::duration<double>(std::chrono::steady_clock::now() - tD).count(), gRefitWorkLeft,
                             m3 ? "found" : rwhy.c_str());
              gDeepWork = gRefitWorkLeft;
              if (!m3 && rwhy == "too large") gDeepTooLarge = std::min(gDeepTooLarge, k);
              gRefitWorkLeft = -1;
              if (m3) return std::make_pair(std::move(*m3), mScale);
            }
            return std::nullopt;
          };
      }
    }
    if (fromRefit) retryLarge();
    if (val.empty() && !(gLinearOnly || gLinearScope || gFixedSlots))
    for (const auto& [T, fixed] : {std::pair<std::size_t, bool>{1, true}, {1, false}, {2, false}}) {
      // No potentials over the program's terms: seldom others, and those soon.
      // (graph certificates: the full work, their linear search has more cases and fails more often)
      if (T == 2 && !undecided && !base.empty() && !b.cutGuards) work = std::min(work, scaled(kFunctionWork, b.obs.size()) / kAfterNone);
      const auto tS = std::chrono::steady_clock::now();
      const std::uint64_t work0 = work;
      std::optional<CostScope> cs(std::in_place, T == 1 ? fixed ? "free terms: one, fixed" : "free terms: one" : "free terms: two");
      std::optional<std::vector<Pot>> r = solve(b, A0, Bz, n, m, T, fixed, work, why);
      cs->found(r.has_value());
      cs.reset();
      if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "SOLVE T=%zu%s, %d slots, %zu obligations, %.2f s, work %llu used %llu: %s\n", T,
                     fixed ? " fixed" : "", b.slots, b.obs.size(),
                     std::chrono::duration<double>(std::chrono::steady_clock::now() - tS).count(),
                     (unsigned long long)work0, (unsigned long long)(work0 - work), r ? "found" : (why ? why->c_str() : ""));
      if (r) {
        val = std::move(*r);
        break;
      }
    }
    // with a number for both, the smaller (`mults` is empty here: the linear searches above)
    if (!val.empty() && polyFallback && mults.empty()) {
      const auto nP = numOf((*polyFallback)[A0], fallbackScale);
      const auto nL = numOf(val[A0], scale);
      if (nP && nL && *nP < *nL && provedOrRepaired(b, *polyFallback, fallbackScale)) val.clear();
    }
    if (val.empty() && polyFallback) {
      val = std::move(*polyFallback);
      lweights.clear();
      mults.clear();
      scale = fallbackScale;
    }
    // A logical variable (a parameter's value) times a potential.
    if (val.empty() && !light && !(gLinearOnly || gLinearScope || gFixedSlots)) {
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
      if (!undecided && !base.empty()) workQ /= kAfterNone;
      std::optional<QSolution> r;
      const std::uint64_t workQ0 = workQ;
      if (!mults.empty()) {
        CostScope cs("free terms: products");
        r = solveQ(b, A0, Bz, n, m, mults.size(), workQ);
        cs.found(r.has_value());
      }
      if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "SOLVEQ %zu multipliers, work %llu, used %llu: %s\n", mults.size(),
                     (unsigned long long)workQ0, (unsigned long long)(workQ0 - workQ), r ? "found" : "none");
      if (r) {
        val = std::move(r->val);
      } else {
        mults.clear();
      }
    }
    // An exponential term (Lean `ExpTerm`), when an assignment may multiply a value: a loop's
    // counter as the exponent, `p` over the variables of such assignments (at most three, both
    // signs), bases 2, 4, 8 in that order.
    if (val.empty() && !light && !(gLinearOnly || gLinearScope || gFixedSlots)) {
      std::vector<std::size_t> vars;
      auto add = [&](std::size_t y) {
        if (vars.size() < 4 && !b.ghosts.count(y) && std::find(vars.begin(), vars.end(), y) == vars.end())
          vars.push_back(y);
      };
      auto growing = [](const PExp& a) {
        std::int64_t norm = 0;
        for (std::int64_t v : a.sv) norm += v < 0 ? -v : v;
        return norm >= 2;
      };
      for (const auto& [x, a] : b.assigns)
        if (growing(a)) add(x);
      for (const auto& [x, a] : b.assigns)
        if (growing(a))
          for (std::size_t y = 0; y < a.sv.size(); ++y)
            if (a.sv[y] != 0) add(y);
      std::vector<Lin> pts;
      for (std::size_t x : vars)
        for (std::int64_t sg : {1, -1}) {
          Lin e;
          e.sv.assign(x + 1, 0);
          e.sv[x] = sg;
          pts.push_back(e);
        }
      std::vector<Lin> exps;
      for (const Lin& t : b.loopTerms) {
        const Lin l = linOf(t.sv, t.lv, t.c);
        if (exps.size() < 3 && !(l.sv.empty() && l.lv.empty()) &&
            std::none_of(exps.begin(), exps.end(), [&](const Lin& q) { return q.sv == l.sv && q.lv == l.lv; }))
          exps.push_back(l);
      }
      // the base over the loops' tests only: `p` is carried by the exponential term, which
      // compares as a plain potential once its exponent is at most 0 (`Flat`); fewer terms of
      // unknown sign, fewer cases
      std::vector<Lin> terms;
      for (const Lin& t : b.loopTerms) {
        const Lin l = linOf(t.sv, t.lv, t.c);
        if (!(l.sv.empty() && l.lv.empty()) &&
            std::none_of(terms.begin(), terms.end(), [&](const Lin& q) { return q.sv == l.sv && q.lv == l.lv; }))
          terms.push_back(l);
      }
      for (std::size_t i = 0; i < exps.size() && val.empty() && !pts.empty(); ++i)
        for (std::uint64_t bs : {2u, 4u, 8u}) {
          std::uint64_t workE = scaled(kProductWork, b.obs.size()) / kAfterNone;
          bool none = false;
          std::optional<LSolution> r = solveEBounded(b, A0, Bz, terms, known, ExpShape{bs, exps[i], pts}, workE, none);
          if (r) {
            val = std::move(r->val);
            scale = r->scale;
            lweights = std::move(r->weights);
            break;
          }
        }
    }
    // once per attempt: the retries with more terms do not change these multipliers
    if (val.empty() && deepRetry && !gDeepTried && (gDeepTried = true) && !std::getenv("CROSSCHECK_NO_DEEP"))
      if (auto r = deepRetry()) {
        val = std::move(r->first);
        lweights.clear();
        mults.clear();
        scale = r->second;
      }
  } catch (const z3::exception& e) {
    if (why) *why = std::string("solver error: ") + e.msg();
    return std::nullopt;
  }
  if (val.empty()) {
    if (why) {
      *why = work != 0       ? "no potentials satisfy the rules (or the solver gave up)"
             : undecided ? "the search reached its work limit"
                         : "no linear potential, and the other searches reached their work limit";
      if (clockStops() != stopsBefore) *why += "; a query was stopped by the clock: another machine may differ";
    }
    return std::nullopt;
  }

  const CostScope assembling("certificate: rest");
  // The certificate: the potentials found, and the Farkas certificates of every obligation.
  std::string err;
  // `w + B <= A` for potentials `k + sum max(0, e)` (Lean `potLeT`): a tree of cases.
  auto compare = [&](const Assn& prem, std::uint64_t w, const Pot& Bv, const Pot& Av) -> std::shared_ptr<const CaseTreeC> {
    std::string why;
    std::shared_ptr<const CaseTreeC> t = polyCertificate(prem, w, toPP({}, Bv), toPP({}, Av), &why);
    if (!t && err.empty()) err = "a potential inequality without a certificate (" + why + ")";
    return t;
  };
  // A comparison (Lean `qLe`): as polynomials (a tree of cases) without exponential terms; with
  // exponential terms, term by term and the linear parts. `CROSSCHECK_POLY_CERTS=1` prints
  // whether each tree was found (a test of that route).
  // the part of the potential after a frame over the variables it puts back (with the constant)
  auto keptPart = [&](int after) {
    Pot K;
    const Pot V = flatten(mults, val[after]);
    K.k = V.k;
    for (const Builder::FrameC& f : b.frames)
      if (f.Bf == after) {
        for (const Lin& e : V.es)
          if (touches(e, f.xs)) K.es.push_back(e);
        for (const auto& t : V.po)
          if (std::any_of(t.second.begin(), t.second.end(), [&](const Lin& e) { return touches(e, f.xs); }))
            K.po.push_back(t);
      }
    return K;
  };
  // a potential as written: its logarithm cells as logarithmic terms (Lean `Fac.lg`)
  auto flatL = [&](const auto& v) {
    Pot q = flatten(mults, v);
    if (!logs.empty() && !splitLg(q) && err.empty()) err = "a logarithm mixed with other terms";
    return q;
  };
  auto potCert = [&](int k) -> QCert {
    if (k < 0) return {};
    const Ob& o = b.obs[k];
    // the premises the checker has: not the facts of the logarithms added for the search
    const Assn prem(o.prem.begin(), o.prem.begin() + static_cast<std::ptrdiff_t>(std::min(o.premN, o.prem.size())));
    // flat first, then the substitution of an assignment on every factor (Lean `QPot.subst` of
    // the potential written in the certificate: the checker compares the factors as written)
    Pot Bv = flatten(mults, val[o.B.slot]);
    if (o.B.sub) {
      for (Lin& e : Bv.es) e = substT(e, o.B.x, o.B.a);
      for (ExpTerm& t : Bv.ex) {
        t.e = substT(t.e, o.B.x, o.B.a);
        for (Lin& e : t.pes) e = substT(e, o.B.x, o.B.a);
      }
      for (auto& t : Bv.po)
        for (Lin& e : t.second) e = substT(e, o.B.x, o.B.a);
    }
    // a call: the callee's bound at the arguments, as the checker adds it (Lean `QPot.addCall`),
    // times the divisor (the checker's contracts are `FunCert.scaleB`)
    for (const auto& [q, e] : o.extra) Bv.po.push_back({q * scale, {e}});
    for (const auto& [q, e1, e2] : o.extra2) Bv.po.push_back({q * scale, {e1, e2}});
    // a frame's entry: its body's potential plus the kept part (Lean `QPot.add`)
    if (o.keptFrom >= 0) {
      const Pot K = keptPart(o.keptFrom);
      Bv.k += K.k;
      Bv.es.insert(Bv.es.end(), K.es.begin(), K.es.end());
      Bv.po.insert(Bv.po.end(), K.po.begin(), K.po.end());
    }
    Pot Av = flatten(mults, applyTerm(val, o.A));
    // the logarithms' cells written as logarithms (under the assertion alone, not the facts of the
    // logarithms added for the search), then one comparison (Lean `qLe`)
    if (!logs.empty() && (!splitLg(Bv) || !splitLg(Av))) {
      if (err.empty()) err = "a logarithm mixed with other terms";
      return {};
    }
    QCert qc;
    qc.poly = compare(prem, o.w * scale, Bv, Av);
    return qc;
  };
  std::function<std::shared_ptr<const PNode>(const Skel&)> inst = [&](const Skel& s) -> std::shared_ptr<const PNode> {
    PNode p;
    p.kind = s.kind; p.w = s.w; p.x = s.x; p.a = s.a; p.g = s.g; p.gs = s.gs;
    switch (s.kind) {
      case PNode::Skip: case PNode::Assign: case PNode::Havoc: case PNode::HavocC: case PNode::Assume: case PNode::Call:
        p.f = s.f;
        p.inst = s.inst;
        p.preCerts = s.preCerts;
        p.cert = potCert(s.ob1);
        break;
      case PNode::Seq:
        p.mid = s.mid; p.midPot = flatL(val[s.sMid]);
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
        p.A1 = flatL(val[s.sA1]); p.A2 = flatL(val[s.sA2]);
        p.cert = potCert(s.ob1); p.cert2 = potCert(s.ob2);
        p.c1 = inst(*s.c1); p.c2 = inst(*s.c2);
        break;
      case PNode::While: case PNode::WhileAnd:
        p.Ab = flatL(val[s.sAb]);
        for (int k : s.obExit) p.certsExit.push_back(potCert(k));
        p.cert = potCert(s.ob1); p.cert2 = potCert(s.ob2);
        p.c1 = inst(*s.c1);
        break;
      case PNode::Weaken:
        p.pre = s.pre; p.post = s.post; p.pot = flatL(val[s.sPot]); p.potAfter = flatL(val[s.sPotAfter]);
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
      case PNode::Frame:
        p.xs = s.xs;
        p.post = s.mid;
        p.pot = flatL(val[s.sA1]);
        p.potAfter = flatL(val[s.sA2]);
        p.kept = keptPart(s.sAfter);
        p.cert = potCert(s.ob1);
        p.c1 = inst(*s.c1);
        break;
      case PNode::Read:
        p.arr = s.f;
        p.cert = potCert(s.ob1);
        break;
      case PNode::ArrFact:
        p.arr = s.f; p.cells = s.xs; p.preCerts = s.preCerts;
        p.cert = potCert(s.ob1);
        break;
      case PNode::QuotFact:
        p.rules = s.rules;
        p.cert = potCert(s.ob1);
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
  // With a divisor `d`, the number `N` is the bound `M` of the potential at the entry divided by
  // `d` and rounded up; the checker asks for `potential <= d N` (Lean `scaled_num_le`), so the
  // difference `d N - M` is added to the entry's constant, when no comparison ends there.
  // in the units asked (`FixedSlotsScope`): the divisor must divide them, the potentials multiplied
  if (gWeightUnits > 1 && !val.empty()) {
    LSolution u;
    u.val = std::move(val);
    u.scale = scale;
    bool fits = inUnits(u);
    // with quotients (the part after this one rounded to a fixed denominator): every coefficient to
    // the nearest multiple of 1 / units, else upwards, when every comparison is proved again
    if (!fits && wideMode() && std::all_of(u.val.begin(), u.val.end(), [](const Pot& p) {
          return p.hi.empty() && p.mo.empty() && p.ex.empty() && p.po.empty() && p.lg.empty(); }))
      for (const bool up : {false, true}) {
        auto conv = [&](std::uint64_t v) {
          const unsigned __int128 a = static_cast<unsigned __int128>(v) * gWeightUnits;
          return static_cast<std::int64_t>((a + (up ? u.scale - 1 : u.scale / 2)) / u.scale);
        };
        std::vector<Pot> w;
        for (std::size_t s = 0; s < u.val.size(); ++s) {
          if (gFixedSlots && gFixedSlots->count(static_cast<int>(s))) {  // given: exact
            Pot g = gFixedSlots->at(static_cast<int>(s));
            for (const LgTermC& t : g.lg)
              if (const auto c = logCellFor(PExp{t.e.sv, t.e.c}, PExp{t.d.sv, t.d.c}, t.base)) g.es.push_back(Lin{vsmul(static_cast<std::int64_t>(t.q), unitVec(*c)), {}, 0});
            g.lg.clear();
            w.push_back(std::move(g));
            continue;
          }
          Pot p;
          p.k = static_cast<std::uint64_t>(conv(u.val[s].k));
          for (const Lin& e : u.val[s].es) {
            const auto [g, l] = primitive(e);
            if (const std::int64_t q = conv(static_cast<std::uint64_t>(g)); q > 0) p.es.push_back(linOf(vsmul(q, l.sv), vsmul(q, l.lv), q * l.c));
          }
          w.push_back(std::move(p));
        }
        if (provedOrRepaired(b, w, gWeightUnits)) {
          u.val = std::move(w), u.scale = gWeightUnits, fits = true;
          lweights.clear();
          break;
        }
      }
    if (!fits) {
      if (why) *why = "a divisor (" + std::to_string(u.scale) + ") that does not divide the one asked (" + std::to_string(gWeightUnits) + ")";
      return std::nullopt;
    }
    val = std::move(u.val);
    scale = u.scale;
  }
  bool scaledNumber = false;
  if (scale > 1) {
    bool entryIsTarget = false;
    for (const Ob& o : b.obs) entryIsTarget = entryIsTarget || o.B.slot == A0;
    if (const auto nb = numericBound(pre, val[A0]); nb && !entryIsTarget) {
      const std::uint64_t N = (nb->first + scale - 1) / scale;
      val[A0].k += scale * N - nb->first;
      scaledNumber = true;
    }
  }
  // after each frame, the potential written as the part after its body followed by the kept part
  // (Lean `QPot.add`): its terms that touch the variables put back last, in the same order
  for (const Builder::FrameC& f : b.frames) {
    Pot& v = val[f.Bf];
    std::stable_partition(v.es.begin(), v.es.end(), [&](const Lin& e) { return !touches(e, f.xs); });
    std::stable_partition(v.po.begin(), v.po.end(), [&](const std::pair<std::uint64_t, std::vector<Lin>>& t) {
      return std::none_of(t.second.begin(), t.second.end(), [&](const Lin& e) { return touches(e, f.xs); });
    });
  }
  std::shared_ptr<const PNode> prog;
  for (const auto& sk : sks) {
    PNodeP pr = inst(*sk);
    if (!prog) prog = pr;
    if (progsOut) progsOut->push_back(pr);
  }
  if (potsOut)
    for (int i = 0; i < nslots; ++i) potsOut->push_back(flatL(val[i]));
  Pot entryPot = flatL(val[A0]);
  if (!err.empty()) {
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1') std::fprintf(stderr, "POTCERT %s\n", err.c_str());
    if (why) *why = err;
    return std::nullopt;
  }
  PotResult res{*prog, b.calls, clockStops() != stopsBefore, entryPot, std::nullopt};
  res.scale = scale;
  res.numeric = numericBound(pre, res.potential);
  if (scale > 1) {
    if (res.numeric && scaledNumber && res.numeric->first % scale == 0) res.numeric->first /= scale;
    else res.numeric.reset();
  }
  return res;
}

std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why,
                                              const std::vector<std::optional<CallSummary>>& contracts,
                                              const RecCtxC* rec, const ArraysC* arrays) {
  RefitCacheScope refitCache;
  const std::vector<SegC> segs{SegC{std::make_shared<const Node>(body), pre, 0, post, 1}};
  return synthImpl(segs, 2, pre, why, contracts, rec, arrays, nullptr, nullptr);
}

RefitCacheScope::RefitCacheScope() {
  if (gRefitCache.depth++ == 0) gRefitCache.clear();
}
RefitCacheScope::~RefitCacheScope() {
  if (--gRefitCache.depth == 0) gRefitCache.clear();
}
LoopConstsScope::LoopConstsScope() { gLoopConsts = true; }
LoopGuardsScope::LoopGuardsScope(const std::vector<Lin>* g, const std::vector<int>* d) : oldG(gLoopGuards), oldD(gLoopGuardDepths) {
  gLoopGuards = g, gLoopGuardDepths = d;
}
void loopwiseReset() { gLoopwiseFound = false; }
bool loopwiseFound() { return gLoopwiseFound; }
LateTermsScope::LateTermsScope() { gLateTerms = true; }
LateTermsScope::~LateTermsScope() { gLateTerms = false; }
LoopGuardsScope::~LoopGuardsScope() { gLoopGuards = oldG, gLoopGuardDepths = oldD; }
LinearOnlyScope::LinearOnlyScope() : was(gLinearScope) { gLinearScope = true; }
LinearOnlyScope::~LinearOnlyScope() { gLinearScope = was; }
LargeNestScope::LargeNestScope(bool flows) : was(gLargeNest), wasFlows(gLargerFlows) { gLargeNest = true, gLargerFlows = flows; }
LargeNestScope::~LargeNestScope() { gLargeNest = was, gLargerFlows = wasFlows; }
std::uint64_t searchClockStops() { return clockStops(); }
FractionsScope::FractionsScope() : was(gPreferFractions) { gPreferFractions = true; }
FractionsScope::~FractionsScope() { gPreferFractions = was; }
bool wholeLost(bool clear) {
  const bool w = gWholeLost;
  if (clear) gWholeLost = false;
  return w;
}
LargePairsScope::LargePairsScope(bool moreTerms) { gLargePairs = true, gMoreTerms = moreTerms; }
LargePairsScope::~LargePairsScope() { gLargePairs = gMoreTerms = false; }
bool termsCut(bool reset) {
  const bool w = gTermsCut;
  if (reset) gTermsCut = false;
  return w;
}
bool pairsWanted(bool reset) {
  const bool w = gPairsWanted;
  if (reset) gPairsWanted = false;
  return w;
}
DominanceScope::DominanceScope() { gDominance = true; }
DominanceScope::~DominanceScope() { gDominance = false; }
SignSplitScope::SignSplitScope(SignSplit mode) { gSignSplit = mode; }
bool scalePotBy(Pot& x, std::uint64_t f) {
  if (!x.hi.empty() || !x.mo.empty() || !x.ex.empty() || (!x.po.empty() && !gWide)) return false;
  constexpr std::uint64_t kMax = std::uint64_t{1} << 62;
  if (f == 0 || f > kMax) return false;
  auto ok = [&](std::uint64_t a) { return a <= kMax / f; };
  Pot y = x;
  if (!ok(y.k)) return false;
  y.k *= f;
  for (Lin& e : y.es) {
    for (std::vector<std::int64_t>* vs : {&e.sv, &e.lv})
      for (std::int64_t& v : *vs) {
        if (!ok(static_cast<std::uint64_t>(std::llabs(v)))) return false;
        v *= static_cast<std::int64_t>(f);
      }
    if (!ok(static_cast<std::uint64_t>(std::llabs(e.c)))) return false;
    e.c *= static_cast<std::int64_t>(f);
  }
  for (auto& t : y.po) {
    if (!ok(t.first)) return false;
    t.first *= f;
  }
  for (LgTermC& t : y.lg) {
    if (!ok(t.q)) return false;
    t.q *= f;
  }
  x = std::move(y);
  return true;
}

FixedSlotsScope::FixedSlotsScope(const std::map<int, Pot>& fixed, const std::map<std::size_t, std::int64_t>& entry,
                                 std::uint64_t units, const std::set<std::size_t>* seen) {
  gFixedSlots = fixed.empty() ? nullptr : &fixed;
  gEntryValues = entry.empty() ? nullptr : &entry;
  gEntrySeen = seen;
  gWeightUnits = std::max<std::uint64_t>(units, 1);
  gLinearOnly = gFixedSlots != nullptr && !gWide;  // the other searches do not know the potentials given
}
FixedSlotsScope::~FixedSlotsScope() {
  gFixedSlots = nullptr, gEntryValues = nullptr, gEntrySeen = nullptr, gWeightUnits = 1, gLinearOnly = false;
}
ConstVarsScope::ConstVarsScope(const std::vector<std::pair<std::size_t, std::int64_t>>& vals) { gConstVars = &vals; }
ConstVarsScope::~ConstVarsScope() { gConstVars = nullptr; }
SignSplitScope::~SignSplitScope() { gSignSplit = SignSplit::Retry; }
LoopConstsScope::~LoopConstsScope() { gLoopConsts = false; }
NestShapesScope::NestShapesScope(const std::vector<std::vector<Lin>>& shapes) { gNestShapes = &shapes; }
NestShapesScope::~NestShapesScope() { gNestShapes = nullptr; }
MaxTermsScope::MaxTermsScope(const std::vector<std::vector<Lin>>& shapes, std::size_t terms) : old(gNestShapes) {
  gNestShapes = &shapes, gMaxShapes = true, gMaxModeTerms = terms;
}
MaxTermsScope::~MaxTermsScope() { gNestShapes = old, gMaxShapes = false; }
LogTermsScope::LogTermsScope(const std::vector<LogQuot>& terms) { gLogTerms = &terms; }
LogTermsScope::~LogTermsScope() { gLogTerms = nullptr; }

namespace {
constexpr int kCycleChecks = 400, kCycleChecksPerHead = 32;  ///< `mayRepeatForever`: queries in all, per loop head
constexpr unsigned kCycleWork = 200000;                       ///< and the work of one
constexpr std::int64_t kCycleRounds = 1000000000000000;       ///< rounds that no potential with usable numbers pays ...
constexpr std::int64_t kCycleBox = 10000000000;               ///< ... from a state with values up to this
constexpr std::int64_t kCycleStep = 1000;                     ///< steps of the variables that are followed

/// A loop-free command run on symbolic values: `st` the variables, `cs` what must hold, `w` the cost;
/// false if it has a construct that is not followed.
struct PathRun {
  z3::context& ctx;
  std::map<std::size_t, z3::expr> st;
  std::vector<z3::expr> cs;
  std::uint64_t w = 0;
  int* fresh;
  std::size_t* vars;     ///< above every variable met
  std::size_t* logical;  ///< above every logical variable met
  const std::vector<std::optional<CallSummary>>* contracts;
  z3::expr start(std::size_t x) {
    *vars = std::max(*vars, x + 1);
    return ctx.int_const(("s" + std::to_string(x)).c_str());
  }
  z3::expr at(std::size_t x) {
    auto it = st.find(x);
    return it == st.end() ? start(x) : it->second;
  }
  z3::expr num(std::int64_t v) { return ctx.int_val(v); }
  z3::expr value(const PExp& a) {
    z3::expr e = num(a.c);
    for (std::size_t x = 0; x < a.sv.size(); ++x)
      if (a.sv[x] != 0) e = e + num(a.sv[x]) * at(x);
    return e;
  }
  z3::expr value(const Lin& a) {
    z3::expr e = value(PExp{a.sv, a.c});
    for (std::size_t j = 0; j < a.lv.size(); ++j)
      if (a.lv[j] != 0) *logical = std::max(*logical, j + 1), e = e + num(a.lv[j]) * ctx.int_const(("g" + std::to_string(j)).c_str());
    return e;
  }
  void forget(std::size_t x) { st.insert_or_assign(x, ctx.int_const(("h" + std::to_string((*fresh)++)).c_str())); }
  bool run(const Node& n) {
    switch (n.kind) {
      case Node::Skip: return true;
      case Node::Assign: {
        const z3::expr v = value(n.a);
        st.insert_or_assign(n.x, v);
        break;
      }
      case Node::Havoc: forget(n.x); break;
      case Node::HavocC:
        forget(n.x);
        for (const PExp& g : n.gs) cs.push_back(value(g) <= 0);
        break;
      case Node::Assume:
        for (const PExp& g : n.gs) cs.push_back(value(g) <= 0);
        break;
      case Node::Seq: return run(*n.c1) && run(*n.c2);
      case Node::Weaken: return run(*n.c1);
      case Node::Call:
        if (n.f >= contracts->size() || !(*contracts)[n.f]) return false;
        for (std::size_t x : (*contracts)[n.f]->mods) forget(x);
        w += (*contracts)[n.f]->bound.c;
        break;
      default: return false;
    }
    w += n.w;
    return true;
  }
};
}  // namespace

bool mayRepeatForever(const std::vector<SegC>& segs, int nslots,
                      const std::vector<std::optional<CallSummary>>& contracts) {
  const std::size_t S = static_cast<std::size_t>(nslots);
  std::vector<std::vector<std::size_t>> out(S), in(S);
  for (std::size_t i = 0; i < segs.size(); ++i)
    if (segs[i].A >= 2 && segs[i].B >= 2) {
      out[static_cast<std::size_t>(segs[i].A)].push_back(i);
      in[static_cast<std::size_t>(segs[i].B)].push_back(i);
    }
  // the loop heads: where a depth-first walk comes back to a slot of its path
  std::vector<std::size_t> heads;
  {
    std::vector<int> mark(S, 0);
    for (std::size_t r = 2; r < S; ++r) {
      if (mark[r] != 0) continue;
      std::vector<std::pair<std::size_t, std::size_t>> stack{{r, 0}};
      mark[r] = 1;
      while (!stack.empty()) {
        auto& [x, k] = stack.back();
        if (k == out[x].size()) {
          mark[x] = 2;
          stack.pop_back();
          continue;
        }
        const std::size_t y = static_cast<std::size_t>(segs[out[x][k++]].B);
        if (mark[y] == 1 && std::find(heads.begin(), heads.end(), y) == heads.end()) heads.push_back(y);
        if (mark[y] == 0) mark[y] = 1, stack.push_back({y, 0});
      }
    }
  }
  z3::context ctx;
  int checks = 0, fresh = 0;
  std::size_t vars = 0, logical = 0;
  for (const std::size_t h : heads) {
    // distances to the head, to try the shortest ways back first
    std::vector<int> dist(S, -1);
    std::vector<std::size_t> queue{h};
    dist[h] = 0;
    for (std::size_t q = 0; q < queue.size(); ++q)
      for (std::size_t i : in[queue[q]])
        if (const std::size_t a = static_cast<std::size_t>(segs[i].A); dist[a] < 0) dist[a] = dist[queue[q]] + 1, queue.push_back(a);
    z3::solver sv(ctx);
    z3::params p(ctx);
    p.set("rlimit", kCycleWork);
    sv.set(p);
    int here = 0;
    std::vector<bool> onPath(S, false);
    std::function<bool(std::size_t, const PathRun&)> go = [&](std::size_t x, const PathRun& at) -> bool {
      std::vector<std::size_t> next;
      for (std::size_t i : out[x]) {
        const std::size_t y = static_cast<std::size_t>(segs[i].B);
        if (dist[y] >= 0 && (y == h || !onPath[y])) next.push_back(i);
      }
      std::stable_sort(next.begin(), next.end(), [&](std::size_t a, std::size_t c) {
        return dist[static_cast<std::size_t>(segs[a].B)] < dist[static_cast<std::size_t>(segs[c].B)];
      });
      for (std::size_t i : next) {
        if (checks >= kCycleChecks || here >= kCycleChecksPerHead) return false;
        const std::size_t y = static_cast<std::size_t>(segs[i].B);
        PathRun r = at;
        const std::size_t known = r.cs.size();
        if (!r.run(*segs[i].body)) continue;
        if (y == h && r.w == 0) continue;
        sv.push();
        for (std::size_t c = known; c < r.cs.size(); ++c) sv.add(r.cs[c]);
        if (y == h) {
          // each variable has its value again, or moves by a constant: then the cycle must be possible
          // `kCycleRounds` times from a state of moderate numbers. What must hold is linear in the
          // round, so it is asked of the first and of the last.
          z3::expr_vector from(ctx), to(ctx);
          std::vector<z3::expr> back;
          for (const auto& [v, e] : r.st) {
            const z3::expr s = r.start(v), d = (e - s).simplify();
            std::int64_t by = 0;
            if (d.is_numeral() && d.is_numeral_i64(by) && by != 0) {
              if (std::llabs(by) > kCycleStep) by = 0, back.push_back(e == s);
              else from.push_back(s), to.push_back(s + ctx.int_val(by) * ctx.int_val(kCycleRounds));
            } else back.push_back(e == s);
          }
          for (const z3::expr& e : back) sv.add(e);
          if (from.size() > 0) {
            for (int k = 0; k < fresh; ++k) {  // (what is read as unknown is read again in each round)
              from.push_back(ctx.int_const(("h" + std::to_string(k)).c_str()));
              to.push_back(ctx.int_const(("l" + std::to_string(k)).c_str()));
            }
            const z3::expr far = ctx.int_val(kCycleBox);
            for (std::size_t x = 0; x < vars; ++x) sv.add(r.start(x) <= far && r.start(x) >= -far);
            for (std::size_t j = 0; j < logical; ++j) {
              const z3::expr g = ctx.int_const(("g" + std::to_string(j)).c_str());
              sv.add(g <= far && g >= -far);
            }
            for (z3::expr e : r.cs) sv.add(e.substitute(from, to));
            for (z3::expr e : back) sv.add(e.substitute(from, to));
          }
        }
        ++checks, ++here;
        const z3::check_result ans = sv.check();
        bool found = false;
        if (ans == z3::sat) {
          if (y == h) found = true;
          else {
            onPath[y] = true;
            found = go(y, r);
            onPath[y] = false;
          }
        }
        sv.pop();
        if (found) return true;
      }
      return false;
    };
    PathRun r0{ctx, {}, {}, 0, &fresh, &vars, &logical, &contracts};
    for (const std::size_t i : out[h]) {  // the assertion of the head (the same in every segment from it)
      for (const Lin& e : segs[i].P) sv.add(r0.value(e) <= 0);
      break;
    }
    if (go(h, r0)) return true;
  }
  return false;
}


std::optional<SegResult> synthesizeSegments(const std::vector<SegC>& segs, int nslots, const Assn& pre,
                                            std::string* why,
                                            const std::vector<std::optional<CallSummary>>& contracts,
                                            const std::vector<Lin>& loopTerms, const std::vector<Lin>& testTerms,
                                            bool light, const std::vector<Lin>& constTerms,
                                            const std::vector<Lin>& onlyTerms,
                                            const std::vector<int>& loopDepths, bool relaxed,
                                            const RecCtxC* rec) {
  gLoopDepths = &loopDepths;
  gDeepTried = false;
  // the arrays of a graph certificate (`graphCertificate`'s `ArraysScope`)
  const ArraysC* arrays = currentArrays();
  if (arrays && arrays->empty()) arrays = nullptr;
  if (!light) gDeepWork = kDeepWork, gDeepTooLarge = 99;  // the first attempt of a function: a new budget
  gOpenBeforeMatch = kOpenBeforeMatch;
  struct Reset { ~Reset() { gLoopDepths = nullptr; gOpenBeforeMatch = kOpenBeforeMatch; } } reset;
  SegResult out;
  gTermCap = 0;
  gTermCapHit = false;
  // `relaxed` (the last attempt of a function, after every other failed): one linear search with the
  // usual cap and the first extra terms beyond it (a full base leaves none of them), where an open
  // term is paid by a matched term of A only when that costs nothing, and is credited with what it
  // loses (`run - k - 3` against `run - k` below `k < run`); earlier, its solutions would come
  // before better ones of the other searches
  if (relaxed) {
    gConstOver = gNoMatch = gLinearOnly = true;
    struct Off { ~Off() { gConstOver = gNoMatch = gLinearOnly = false; } } off;
    std::optional<PotResult> r =
        synthImpl(segs, nslots, pre, why, contracts, rec, arrays, &out.progs, &out.pots, loopTerms, testTerms, true, light, constTerms);
    if (!r) return std::nullopt;
    out.scale = r->scale;
    out.potential = r->potential;
    out.numeric = r->numeric;
    out.calls = r->calls;
    out.clockStopped = r->clockStopped;
    return out;
  }
  std::optional<PotResult> r;
  if (!light || gSignSplit != SignSplit::Only)
    r = synthImpl(segs, nslots, pre, why, contracts, rec, arrays, &out.progs, &out.pots, loopTerms, testTerms, true, light);
  // the light attempts (copies by signs, refinement), when that fails: a linear search again with
  // the open signs split as cases before any is matched (`gOpenBeforeMatch`, `SignSplitScope`)
  if (!r && light && gSignSplit != SignSplit::Off) {
    out = SegResult{};
    gOpenBeforeMatch = kOpenBeforeMatchLight;
    gLinearOnly = true;
    r = synthImpl(segs, nslots, pre, why, contracts, rec, arrays, &out.progs, &out.pots, loopTerms, testTerms, true, light);
    gOpenBeforeMatch = kOpenBeforeMatch;
    gLinearOnly = false;
  }
  // the retry, only when the first search fails: up to 12 terms, and the extra terms (`constTerms`:
  // with their larger constants, the first search would find potentials as good by its objective
  // but higher, and more terms give more sign cases)
  if (!r && !light && (gTermCapHit || !constTerms.empty())) {  // not for the copies by signs (light)
    // the extra terms with the usual cap first (12 terms leave more signs open), then 12 terms
    if (!constTerms.empty()) {
      out = SegResult{};
      r = synthImpl(segs, nslots, pre, why, contracts, rec, arrays, &out.progs, &out.pots, loopTerms, testTerms, true, light, constTerms);
    }
    if (!r && gTermCapHit) {
      out = SegResult{};
      gTermCap = kGraphTerms;
      r = synthImpl(segs, nslots, pre, why, contracts, rec, arrays, &out.progs, &out.pots, loopTerms, testTerms, true, light, constTerms);
      gTermCap = 0;
    }
  }
  // last, a linear search over `onlyTerms` alone: with every term, a potential over few may be out
  // of reach (more than six signs open in a comparison)
  if (!r && !light && !onlyTerms.empty()) {
    out = SegResult{};
    gOnlyTerms = &onlyTerms;
    gLinearOnly = true;
    r = synthImpl(segs, nslots, pre, why, contracts, rec, arrays, &out.progs, &out.pots, loopTerms, testTerms, true, light, onlyTerms);
    gOnlyTerms = nullptr;
    gLinearOnly = false;
  }
  if (!r) return std::nullopt;
  out.scale = r->scale;
  out.potential = r->potential;
  out.numeric = r->numeric;
  out.calls = r->calls;
  out.clockStopped = r->clockStopped;
  return out;
}

namespace {


constexpr std::size_t kNumericTerms = 12;            ///< terms of one potential (a limit on the cases of its tree)
constexpr std::int64_t kNumericMax = std::int64_t(1) << 60;

/// `k + sum of max(0, largest value of each term)` under `p`, if every term has one.
std::optional<std::uint64_t> supPot(const Assn& p, const Pot& B) {
  __int128 t = B.k;
  for (const Lin& e : B.es) {
    const std::optional<std::int64_t> u = supOf(p, e);
    if (!u) return std::nullopt;
    t += std::max<std::int64_t>(0, *u);
    if (t > kNumericMax) return std::nullopt;
  }
  return static_cast<std::uint64_t>(t);
}

constexpr std::size_t kJointTerms = 6;  ///< terms whose largest sum is found over every set of them

/// The largest value of the sum of `q * max(0, e)` over the terms `(q, e)` under `p`: that of the sum of
/// the `q e` of some set of them (terms that are never large together, as `x` and `-x`, count once);
/// `each`, the sum of the terms' own largest values, when there are too many or a number does not fit.
std::uint64_t supSum(const Assn& p, const std::vector<std::pair<std::uint64_t, Lin>>& ts, std::uint64_t each) {
  std::vector<std::pair<std::int64_t, Lin>> open;  // the terms that are positive somewhere
  std::vector<std::uint64_t> own;                  // `q` times the term's own largest value
  std::uint64_t fixed = 0;
  for (const auto& [q, e] : ts) {
    if (!q) continue;
    const std::optional<std::int64_t> u = supOf(p, e);
    if (!u) return each;
    if (*u <= 0) continue;
    const bool constant = std::all_of(e.sv.begin(), e.sv.end(), [](std::int64_t c) { return c == 0; }) &&
                          std::all_of(e.lv.begin(), e.lv.end(), [](std::int64_t c) { return c == 0; });
    if (constant) {
      fixed += q * static_cast<std::uint64_t>(e.c);
      continue;
    }
    if (q > (std::uint64_t(1) << 40)) return each;
    for (const auto* v : {&e.sv, &e.lv})
      for (const std::int64_t c : *v)
        if (c > (std::int64_t(1) << 20) || c < -(std::int64_t(1) << 20)) return each;
    if (e.c > (std::int64_t(1) << 20) || e.c < -(std::int64_t(1) << 20)) return each;
    open.push_back({static_cast<std::int64_t>(q), e});
    own.push_back(q * static_cast<std::uint64_t>(*u));
  }
  if (open.size() < 2 || open.size() > kJointTerms) return each;
  // the sets by what they give at most: often the first, every term, already gives that
  std::vector<std::pair<std::uint64_t, std::size_t>> sets;
  for (std::size_t set = 1; set < (std::size_t(1) << open.size()); ++set) {
    std::uint64_t most = 0;
    for (std::size_t i = 0; i < open.size(); ++i)
      if (set >> i & 1) most += own[i];
    sets.push_back({most, set});
  }
  std::sort(sets.rbegin(), sets.rend());
  std::uint64_t best = 0;
  for (const auto& [most, set] : sets) {
    if (most <= best) break;
    Lin e;
    for (std::size_t i = 0; i < open.size(); ++i)
      if (set >> i & 1) e = lgComb(e, 1, open[i].second, open[i].first, 0);
    const std::optional<std::int64_t> u = supOf(p, e);
    if (!u) return each;
    if (*u > 0) best = std::max(best, static_cast<std::uint64_t>(*u));
  }
  return std::min(each, fixed + best);
}

/// `B <= N` under `p` (Lean `potLeT p 0 B ⟨N, []⟩`): a tree of cases.
std::shared_ptr<const CaseTreeC> belowConstant(const Assn& p, const Pot& B, std::uint64_t N) {
  if (B.es.size() > kNumericTerms) return nullptr;
  return polyCertificate(p, 0, toPP({}, B), toPP({}, Pot(N, {})));
}

}  // namespace

bool potReadable(const Node& n) {
  if (n.again) return false;
  switch (n.kind) {
    case Node::Skip: case Node::Assign: case Node::Havoc: case Node::HavocC: case Node::Assume:
    case Node::Seq: case Node::Ite: case Node::IteEq: case Node::While: case Node::WhileAnd:
    case Node::Weaken: case Node::Dead: case Node::Call: case Node::Frame: case Node::Read: case Node::ArrFact: case Node::QuotFact:
      return (!n.c1 || potReadable(*n.c1)) && (!n.c2 || potReadable(*n.c2));
    default:
      return false;
  }
}

/// A certificate of `w + B <= A` (Lean `qLe`), if one is found.
std::optional<QCert> potLeCert(const Assn& P, std::uint64_t w, Pot B, Pot A) {
  QCert qc;
  qc.poly = polyCertificate(P, w, toPP({}, B), toPP({}, A));
  if (!qc.poly) return std::nullopt;
  return qc;
}
/// The value of a potential with every variable at `v`; none for terms other than `max(0, e)`,
/// polynomial and logarithmic ones (only to choose between two certificates)
/// `p` with every variable at `v` times its weight (`wsv` for program variables, `wlv` for logical
/// ones, 1 where none is given).
std::optional<long double> potAt(const Pot& p, long double v, const std::vector<long double>& wsv,
                                 const std::vector<long double>& wlv) {
  if (!p.hi.empty() || !p.ex.empty() || !p.mo.empty()) return std::nullopt;
  auto lin = [&](const Lin& e) {
    long double r = static_cast<long double>(e.c);
    for (std::size_t i = 0; i < e.sv.size(); ++i)
      r += static_cast<long double>(e.sv[i]) * v * (i < wsv.size() ? wsv[i] : 1);
    for (std::size_t i = 0; i < e.lv.size(); ++i)
      r += static_cast<long double>(e.lv[i]) * v * (i < wlv.size() ? wlv[i] : 1);
    return r;
  };
  long double r = static_cast<long double>(p.k);
  for (const Lin& e : p.es) r += std::max<long double>(0, lin(e));
  for (const auto& [q, ls] : p.po) {
    long double t = static_cast<long double>(q);
    for (const Lin& e : ls) {
      long double v = std::max<long double>(0, lin(e));
      if (e.fn == Lin::Pow) v = std::pow(static_cast<long double>(e.base), v);
      else if (e.fn == Lin::Log) {
        long double q = std::floor(v / std::max<long double>(1, lin(e.alts.at(0))));
        for (v = 0; q >= static_cast<long double>(e.base); q = std::floor(q / static_cast<long double>(e.base))) ++v;
      } else
        for (const Lin& f : e.alts) v = std::max(v, lin(f));
      t *= v;
    }
    r += t;
  }
  for (const LgTermC& t : p.lg) {
    const long double e = std::max<long double>(0, lin(t.e)), d = std::max<long double>(1, lin(t.d)), b = static_cast<long double>(t.base);
    std::int64_t k = 0;
    for (long double q = std::floor(e / d); q >= b; q = std::floor(q / b)) ++k;
    r += static_cast<long double>(t.q) * static_cast<long double>(k);
  }
  return r;
}

/// Weights of the variables for comparing bounds at points where they differ: a parameter's
/// program variable and its logical variable (`x = gamma` in the precondition) get the same one,
/// the parameters 1, 2, 3, 1, ... in one point and 3, 2, 1, 3, ... in the other (at equal values
/// `n - i` is 0, and a product `gamma (n - i)` costs nothing)
PotWeights potWeights(const Assn& pre) {
  PotWeights weights;
  std::size_t nsv = 0, nlv = 0;
  for (const Lin& e : pre) nsv = std::max(nsv, e.sv.size()), nlv = std::max(nlv, e.lv.size());
  std::vector<int> idSv(nsv, -1), idLv(nlv, -1);
  int ids = 0;
  for (const Lin& e : pre) {
    int xs = -1, xl = -1, others = 0;
    for (std::size_t i = 0; i < e.sv.size(); ++i)
      if (e.sv[i] == 1 || e.sv[i] == -1) xs = xs < 0 ? static_cast<int>(i) : (++others, xs); else if (e.sv[i]) ++others;
    for (std::size_t i = 0; i < e.lv.size(); ++i)
      if (e.lv[i] == 1 || e.lv[i] == -1) xl = xl < 0 ? static_cast<int>(i) : (++others, xl); else if (e.lv[i]) ++others;
    if (others || xs < 0 || xl < 0 || e.c != 0 || e.sv[static_cast<std::size_t>(xs)] != -e.lv[static_cast<std::size_t>(xl)]) continue;
    int& a = idSv[static_cast<std::size_t>(xs)];
    int& c = idLv[static_cast<std::size_t>(xl)];
    if (a < 0 && c < 0) a = c = ids++;
    else if (a < 0) a = c;
    else if (c < 0) c = a;
  }
  for (int& a : idSv) if (a < 0) a = ids++;
  for (int& c : idLv) if (c < 0) c = ids++;
  for (const bool up : {true, false}) {
    auto w = [&](int id) { return static_cast<long double>(up ? 1 + id % 3 : 3 - id % 3); };
    std::vector<long double> ws, wl;
    for (int a : idSv) ws.push_back(w(a));
    for (int c : idLv) wl.push_back(w(c));
    weights.push_back({ws, wl});
  }
  return weights;
}

/// Whether `p / d` is lower than `p0 / d0` with every variable at 100 and 1000, and where they differ
/// (a bound a few units higher on small inputs and lower in its growth is lower)
bool lowerAtPoints(const Pot& p0, std::uint64_t d0, const Pot& p, std::uint64_t d, const PotWeights& weights) {
  bool lower = false;
  for (const long double v : {100.0L, 1000.0L}) {
    const std::optional<long double> a = potAt(p0, v), b = potAt(p, v);
    if (!a || !b) return false;
    const long double x = *a / static_cast<long double>(d0), y = *b / static_cast<long double>(d);
    if (y > x) return false;
    lower = lower || (v >= 1000 && y < x);
  }
  // also where the variables differ (only no higher there, and lower somewhere)
  for (const auto& [ws, wl] : weights)
    for (const long double v : {100.0L, 1000.0L}) {
      const std::optional<long double> a = potAt(p0, v, ws, wl), b = potAt(p, v, ws, wl);
      if (!a || !b) return false;
      const long double x = *a / static_cast<long double>(d0), y = *b / static_cast<long double>(d);
      if (y > x) return false;
      lower = lower || y < x;  // (also at 100: a product that vanishes for large values, `b (3570 - 14 x)`)
    }
  if (lower) return true;
  // the same everywhere there: at small values (1 and 10, and their weighted points), where terms
  // that fall as a variable grows still count (`258 - 6 y` under `y <= 42`: 0 from 43 on; TPDB twn16)
  for (const long double v : {1.0L, 10.0L}) {
    const std::optional<long double> a = potAt(p0, v), b = potAt(p, v);
    if (!a || !b) return false;
    const long double x = *a / static_cast<long double>(d0), y = *b / static_cast<long double>(d);
    if (y > x) return false;
    lower = lower || y < x;
    for (const auto& [ws, wl] : weights) {
      const std::optional<long double> e0 = potAt(p0, v, ws, wl), e = potAt(p, v, ws, wl);
      if (!e0 || !e) return false;
      const long double xx = *e0 / static_cast<long double>(d0), yy = *e / static_cast<long double>(d);
      if (yy > xx) return false;
      lower = lower || yy < xx;
    }
  }
  return lower;
}


std::optional<std::pair<std::uint64_t, QCert>> numericBound(const Assn& pre, const Pot& A) {
  if (!feasible(pre)) return std::nullopt;  // nothing runs: no number worth reporting
  QCert qc;
  if (const auto terms = termsOf(A); !terms.empty()) {
    // each factor at most its largest value, the comparison as polynomials
    unsigned __int128 N = A.k;
    auto top = [&](const Lin& e) -> std::optional<std::uint64_t> {
      const std::optional<std::int64_t> u = supOf(pre, e);
      if (!u) return std::nullopt;
      return static_cast<std::uint64_t>(std::max<std::int64_t>(0, *u));
    };
    // first the terms with one form (and powers, logarithms at their largest value) at the largest value
    // of their sum
    std::vector<std::pair<std::uint64_t, Lin>> linear;
    std::uint64_t each = 0;
    for (const Lin& e : A.es) {
      const auto t = top(e);
      if (!t) return std::nullopt;
      N += *t, each += *t, linear.push_back({1, e});
    }
    for (const auto& [q, fs] : terms) {
      unsigned __int128 v = q, other = q;
      const Lin* form = nullptr;
      std::size_t forms = 0;
      for (const Lin& f : fs) {
        const auto t = top(f);
        if (!t) return std::nullopt;
        v *= *t;
        if (f.fn == Lin::Max) form = &f, ++forms;
        else other *= *t;
        if (v > (static_cast<unsigned __int128>(1) << 62) || other > (static_cast<unsigned __int128>(1) << 62)) return std::nullopt;
      }
      N += v;
      if (forms == 1 && form->alts.empty()) linear.push_back({static_cast<std::uint64_t>(other), *form}), each += static_cast<std::uint64_t>(v);
    }
    if (N > (static_cast<unsigned __int128>(1) << 62)) return std::nullopt;
    const std::uint64_t n = static_cast<std::uint64_t>(N);
    for (const std::uint64_t m : {n - each + supSum(pre, linear, each), n}) {
      PPotC K;
      K.k = m;
      if (std::shared_ptr<const CaseTreeC> t = polyCertificate(pre, 0, toPP({}, A), K)) {
        qc.poly = t;
        return std::make_pair(m, std::move(qc));
      }
      if (m == n) break;
    }
    return std::nullopt;
  }
  const Pot base(A.k, A.es);
  const std::optional<std::uint64_t> N = supPot(pre, base);
  if (!N) return std::nullopt;
  std::uint64_t n = *N;
  std::vector<std::pair<std::uint64_t, Lin>> linear;
  for (const Lin& e : base.es) linear.push_back({1, e});
  n = base.k + supSum(pre, linear, *N - base.k);
  std::shared_ptr<const CaseTreeC> c = belowConstant(pre, base, n);
  if (!c && n != *N) n = *N, c = belowConstant(pre, base, n);
  if (!c) return std::nullopt;
  qc.poly = c;
  return std::make_pair(n, std::move(qc));
}

}  // namespace crosscheck::cert
