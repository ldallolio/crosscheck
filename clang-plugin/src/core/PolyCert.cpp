// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
//
// Certificates of comparisons of polynomial potentials (Lean `polyCheck`): the producer's side.
// Untrusted: every certificate is checked here as an identity of polynomials, and again by the
// checker.
#include "PolyCert.hpp"

#include "BigLp.hpp"
#include "CostLog.hpp"

#include <z3++.h>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>

#include "Z3Limits.hpp"

namespace crosscheck::cert {

thread_local bool gEqProducts = false;
thread_local bool gMoreCases = false;
thread_local bool gWide = false;
thread_local double gWideWork = 0;
thread_local int gWideStops = 0;
static thread_local bool gPremProducts = false;  ///< a leaf's last attempt: also any one premise times signs

namespace {

// --- polynomials, as in Lean `PolyCore` (variable codes: program 3i, logical 3i+1, atom 3i+2) ---

using Mono = std::vector<std::size_t>;
using Poly = std::map<Mono, __int128>;

std::size_t progCode(std::size_t i) { return 3 * i; }
std::size_t logCode(std::size_t i) { return 3 * i + 1; }
std::size_t atomCode(std::size_t i) { return 3 * i + 2; }

void addTo(Poly& p, const Mono& m, __int128 c) {
  if (c == 0) return;
  __int128& x = p[m];
  x += c;
  if (x == 0) p.erase(m);
}

Poly add(const Poly& a, const Poly& b, __int128 k = 1) {
  Poly r = a;
  for (const auto& [m, c] : b) addTo(r, m, k * c);
  return r;
}

Poly mul(const Poly& a, const Poly& b) {
  Poly r;
  for (const auto& [m, c] : a)
    for (const auto& [m2, c2] : b) {
      Mono mm = m;
      mm.insert(mm.end(), m2.begin(), m2.end());
      std::sort(mm.begin(), mm.end());
      addTo(r, mm, c * c2);
    }
  return r;
}

Poly constant(__int128 c) {
  Poly p;
  addTo(p, {}, c);
  return p;
}

Poly var(std::size_t code) { return Poly{{{code}, 1}}; }

/// Lean `Lin.toPoly`.
/// While a comparison with powers or logarithms is proved, its atoms are also variables of the linear
/// expressions: the atom `j` is the program variable `gFnVar0 + j` (never written: those of the
/// certificate are the polynomials' atoms).
constexpr std::size_t kNoFn = static_cast<std::size_t>(-1);
thread_local std::size_t gFnVar0 = kNoFn;
struct FnVarScope {
  std::size_t old = gFnVar0;
  explicit FnVarScope(std::size_t v) { gFnVar0 = v; }
  ~FnVarScope() { gFnVar0 = old; }
};

Poly linPoly(const Lin& e) {
  Poly p;
  for (std::size_t i = 0; i < e.sv.size(); ++i) addTo(p, {(i >= gFnVar0 ? atomCode(i - gFnVar0) : progCode(i))}, e.sv[i]);
  for (std::size_t i = 0; i < e.lv.size(); ++i) addTo(p, {logCode(i)}, e.lv[i]);
  addTo(p, {}, e.c);
  return p;
}

Lin negLin(const Lin& e) { return Lin{vsmul(-1, e.sv), vsmul(-1, e.lv), -e.c}; }

bool sameLin(const Lin& a, const Lin& b) { return a == b; }

/// The forms of a factor, in the checker's order (`Lin::alts`).
std::vector<Lin> formsOf(const Lin& f) {
  std::vector<Lin> r{Lin{f.sv, f.lv, f.c}};
  r.insert(r.end(), f.alts.begin(), f.alts.end());
  return r;
}
/// `e - g`, as Lean's `decGe` writes it (`e.add (g.smul (-1))`).
Lin diffOf(const Lin& e, const Lin& g) {
  return Lin{vadd(e.sv, vsmul(-1, g.sv)), vadd(e.lv, vsmul(-1, g.lv)), e.c - g.c};
}
/// What a comparison decides of a factor: the sign of each form, then which of two is larger.
void addSigns(const Lin& f, const std::function<void(const Lin&)>& add) {
  const std::vector<Lin> fs = formsOf(f);
  if (f.fn != Lin::Max) return;  // (a power or a logarithm is an atom)
  for (const Lin& e : fs) add(e);
  for (std::size_t i = 0; i < fs.size(); ++i)
    for (std::size_t j = i + 1; j < fs.size(); ++j) add(diffOf(fs[i], fs[j]));
}

std::size_t degree(const Poly& p) {
  std::size_t d = 0;
  for (const auto& [m, c] : p) d = std::max(d, m.size());
  return d;
}

constexpr std::size_t kMaxLeaves = 64;
constexpr std::size_t kMaxProducts = 3000;
/// The cases per comparison in the search for potentials (`polyConstraints`).
constexpr std::size_t kRefitLeaves = 64;
constexpr std::int64_t kMaxScale = 1000000;
/// The largest whole-number weight (products of ranges up to a thousand need more than a million).
constexpr std::int64_t kMaxWhole = 1000000000000;
/// The largest scale of a proof over chosen products (128-bit identities, facts up to about 10^7 each).
constexpr std::int64_t kMaxChosen = 4000000000000000000;

/// The signs decided in a case, most recent first (Lean's list `dec`).
using Dec = std::vector<std::pair<Lin, bool>>;

/// The variables of the quotients, in the checker's order (Lean `ACtx.quots`).
std::vector<std::size_t> quotVars() {
  std::vector<std::size_t> r;
  if (const ArraysC* ac = currentArrays())
    for (const CellC& c : ac->cells)
      if (c.arr == kQuotArr) r.push_back(c.code);
  return r;
}

/// Large product programs (`gWide`, or quotients).
bool wideProofs() { return gWide || !quotVars().empty(); }

/// The numerators of the quotients that the factors `order` mention, to be decided too (`caseFacts`).
void addNumerators(std::vector<Lin>& order) {
  const ArraysC* ac = currentArrays();
  if (!ac || !ac->hasQuot()) return;
  const std::size_t n = order.size();
  for (const CellC& c : ac->cells) {
    if (c.arr != kQuotArr) continue;
    bool used = false;
    for (std::size_t i = 0; i < n && !used; ++i) used = c.code < order[i].sv.size() && order[i].sv[c.code] != 0;
    const Lin e{c.idx.sv, {}, c.idx.c};
    if (used && std::none_of(order.begin(), order.end(), [&](const Lin& o) { return sameLin(o, e); })) order.push_back(e);
  }
}

/// Lean `lookup`: the first sign decided for `e`.
const bool* lookup(const Dec& dec, const Lin& e) {
  for (const auto& d : dec)
    if (sameLin(d.first, e)) return &d.second;
  return nullptr;
}

/// The index of a fact `e >= 0` among the signs (the first one decided `true`), if any.
std::optional<std::size_t> posFact(const Dec& dec, const Lin& e) {
  for (std::size_t i = 0; i < dec.size(); ++i)
    if (sameLin(dec[i].first, e)) return dec[i].second ? std::optional<std::size_t>(i) : std::nullopt;
  return std::nullopt;
}

/// The value of a factor in a case (Lean `factorPoly`): `Zero` (every form at most 0), a form `e` that is at
/// least 0 and at least each other one, or not decided.
struct FacVal {
  enum { Open, Zero, Form } kind = Open;
  Lin e;
  std::size_t at = 0;  // its place among the forms
};
FacVal factorValue(const Dec& dec, const Lin& f) {
  if (f.alts.empty()) {
    const bool* s = lookup(dec, f);
    return !s ? FacVal{} : *s ? FacVal{FacVal::Form, f, 0} : FacVal{FacVal::Zero, {}, 0};
  }
  const std::vector<Lin> fs = formsOf(f);
  auto is = [&](const Lin& e, bool b) {
    const bool* s = lookup(dec, e);
    return s && *s == b;
  };
  if (std::all_of(fs.begin(), fs.end(), [&](const Lin& e) { return is(e, false); })) return {FacVal::Zero, {}, 0};
  for (std::size_t i = 0; i < fs.size(); ++i) {
    if (!is(fs[i], true)) continue;
    bool top = true;
    for (std::size_t j = 0; j < fs.size() && top; ++j)
      top = sameLin(fs[j], fs[i]) || is(fs[j], false) || is(diffOf(fs[i], fs[j]), true) || is(diffOf(fs[j], fs[i]), false);
    if (top) return {FacVal::Form, fs[i], i};
  }
  return {};
}
/// Of a factor of the larger potential: a form known to be at least 0, the largest where that is decided.
std::optional<std::pair<Lin, std::size_t>> positiveForm(const Dec& dec, const Lin& f) {
  if (const FacVal v = factorValue(dec, f); v.kind == FacVal::Form) return std::make_pair(v.e, v.at);
  const std::vector<Lin> fs = formsOf(f);
  for (std::size_t i = 0; i < fs.size(); ++i)
    if (posFact(dec, fs[i])) return std::make_pair(fs[i], i);
  return std::nullopt;
}
/// `sum c * product of facts`, the products as lists of indices.
Poly combination(const std::vector<Poly>& facts, const std::vector<std::pair<std::uint64_t, std::vector<std::size_t>>>& cs) {
  Poly r;
  for (const auto& [c, idx] : cs) {
    Poly p = constant(1);
    for (std::size_t i : idx) p = mul(p, i < facts.size() ? facts[i] : Poly{});
    r = add(r, p, static_cast<__int128>(c));
  }
  return r;
}

struct Ctx {
  const Assn& P;
  std::uint64_t w;
  const PPotC& B;
  const PPotC& A;
  /// Lean `atomsOf`: the factors of `A` in order, then the powers and logarithms of `B`; `first`: the first
  /// place of the same factor (Lean `atomIdx`), whose variable stands for it.
  std::vector<Lin> atoms;
  std::vector<std::size_t> first;
  std::vector<FnRuleC> rules;  ///< facts about the powers and logarithms, and what they say (at least 0)
  std::vector<Lin> ruleFacts;
  std::size_t leaves = 0;
  std::string why;
  std::optional<Lin> rest;  // the last leaf's rest, when linear
};

/// Lean `Fac.same`.
bool sameFac(const Lin& a, const Lin& b) {
  if (a.fn != b.fn || a.fn == Lin::Max) return a == b;
  return a.base == b.base && trimLin(Lin{a.sv, a.lv, a.c}) == trimLin(Lin{b.sv, b.lv, b.c}) &&
         (a.fn == Lin::Pow || sameDen(a.alts.at(0), b.alts.at(0)));
}
/// The atom `j` as a linear expression, `a t_j + c`.
Lin atomLin(std::size_t j, std::int64_t a = 1, std::int64_t c = 0) {
  Lin e;
  e.sv.assign(gFnVar0 + j + 1, 0);
  e.sv.back() = a, e.c = c;
  return e;
}
/// The number of facts of an atom (Lean `atomFact`): `t >= 0`; `t - e >= 0` for each form of a maximum;
/// `t - 1 >= 0` for a power.
std::size_t atomSize(const Lin& f) { return f.fn == Lin::Max ? 2 + f.alts.size() : f.fn == Lin::Pow ? 2 : 1; }
/// Where the facts of the atom `j` start, after those of the atoms before it.
std::size_t atomOffset(const Ctx& cx, std::size_t j) {
  std::size_t n = 0;
  for (std::size_t i = 0; i < j; ++i) n += atomSize(cx.atoms[i]);
  return n;
}
std::size_t atomsEnd(const Ctx& cx) { return atomOffset(cx, cx.atoms.size()); }
/// The atom of a power or logarithm of the comparison.
std::size_t atomOf(const Ctx& cx, const Lin& f) {
  for (std::size_t i = 0; i < cx.atoms.size(); ++i)
    if (sameFac(cx.atoms[i], f)) return i;
  return cx.atoms.size();
}

/// Lean `quotFacts`: `q >= 0` for each quotient, then `e - q d >= 0` for those whose numerator is decided
/// nonnegative.
std::vector<Poly> quotFacts(const Dec& dec) {
  std::vector<Poly> fs;
  for (std::size_t q : quotVars()) fs.push_back(var(progCode(q)));
  if (const ArraysC* ac = currentArrays())
    for (const CellC& c : ac->cells) {
      if (c.arr != kQuotArr) continue;
      const Lin e{c.idx.sv, {}, c.idx.c};
      if (std::any_of(dec.begin(), dec.end(), [&](const auto& d) { return d.second && d.first.sv == e.sv && d.first.lv.empty() && d.first.c == e.c; }))
        fs.push_back(add(linPoly(e), mul(var(progCode(c.code)), linPoly(Lin{c.den.sv, {}, c.den.c})), -1));
    }
  return fs;
}

/// Lean `caseFacts`: the premises (`-p` for `p <= 0`), the signs, the atoms' facts, the quotients', those
/// of the rules.
std::vector<Poly> caseFacts(const Ctx& cx, const Dec& dec) {
  std::vector<Poly> fs;
  for (const Lin& p : cx.P) fs.push_back(linPoly(negLin(p)));
  for (const auto& [e, b] : dec) fs.push_back(linPoly(b ? e : negLin(e)));
  for (std::size_t j = 0; j < cx.atoms.size(); ++j) {
    fs.push_back(var(atomCode(j)));
    if (cx.atoms[j].fn == Lin::Max)
      for (const Lin& e : formsOf(cx.atoms[j])) fs.push_back(add(var(atomCode(j)), linPoly(e), -1));
    else if (cx.atoms[j].fn == Lin::Pow)
      fs.push_back(add(var(atomCode(j)), constant(1), -1));
  }
  for (Poly& p : quotFacts(dec)) fs.push_back(std::move(p));
  for (const Lin& f : cx.ruleFacts) fs.push_back(linPoly(f));
  return fs;
}

/// The premises of a case as `p <= 0` (for Farkas certificates): the premises, the signs, the quotients'
/// (`-q <= 0`), then the powers' and logarithms' (`-t <= 0`, `1 - t <= 0` for a power) and the rules'.
Assn casePremises(const Ctx& cx, const Dec& dec) {
  Assn q = cx.P;
  for (const auto& [e, b] : dec) q.push_back(b ? negLin(e) : e);
  for (std::size_t v : quotVars()) q.push_back(Lin{vsmul(-1, unitVec(v)), {}, 0});
  for (std::size_t j = 0; j < cx.atoms.size(); ++j)
    if (cx.atoms[j].fn != Lin::Max && cx.first[j] == j) {
      q.push_back(atomLin(j, -1));
      if (cx.atoms[j].fn == Lin::Pow) q.push_back(atomLin(j, -1, 1));
    }
  for (const Lin& f : cx.ruleFacts) q.push_back(negLin(f));
  return q;
}
/// The index among the facts (`caseFacts`) of the premise `i` of a case (`casePremises`).
std::size_t factOf(const Ctx& cx, const Dec& dec, std::size_t i) {
  const std::size_t n = cx.P.size() + dec.size(), nq = quotVars().size();
  if (i < n) return i;
  i -= n;
  if (i < nq) return n + atomsEnd(cx) + i;
  i -= nq;
  for (std::size_t j = 0; j < cx.atoms.size(); ++j)
    if (cx.atoms[j].fn != Lin::Max && cx.first[j] == j) {
      if (i < atomSize(cx.atoms[j])) return n + atomOffset(cx, j) + i;
      i -= atomSize(cx.atoms[j]);
    }
  return n + atomsEnd(cx) + quotFacts(dec).size() + i;
}

/// `factorValue` for every factor: a power or a logarithm is its atom.
FacVal valueOf(const Ctx& cx, const Dec& dec, const Lin& f) {
  if (f.fn == Lin::Max) return factorValue(dec, f);
  return {FacVal::Form, atomLin(atomOf(cx, f)), 0};
}
/// Of a factor: a value known to be at least 0, its place among the forms, and the index of that fact.
struct PosVal {
  Lin e;
  std::size_t at = 0, fact = 0;
};
std::optional<PosVal> positiveOf(const Ctx& cx, const Dec& dec, const Lin& f) {
  if (f.fn != Lin::Max) {
    const std::size_t j = atomOf(cx, f);
    return PosVal{atomLin(j), 0, cx.P.size() + dec.size() + atomOffset(cx, j)};
  }
  const auto v = positiveForm(dec, f);
  if (!v) return std::nullopt;
  const auto i = posFact(dec, v->first);
  if (!i) return std::nullopt;
  return PosVal{v->first, v->second, cx.P.size() + *i};
}

/// The atoms of a comparison, and what is known of its powers and logarithms: of each one of `B` that `A`
/// has not, against each one of `A` of the same base, and its largest value under the premises.
void setAtoms(Ctx& cx) {
  for (const auto& t : cx.A.ts) cx.atoms.insert(cx.atoms.end(), t.second.begin(), t.second.end());
  const std::size_t nA = cx.atoms.size();
  for (const auto& t : cx.B.ts)
    for (const Lin& f : t.second)
      if (f.fn != Lin::Max) cx.atoms.push_back(f);
  for (std::size_t j = 0; j < cx.atoms.size(); ++j) cx.first.push_back(atomOf(cx, cx.atoms[j]));
  auto rule = [&](FnRuleC g, std::size_t i, std::size_t j, Lin fact) {
    g.i = i, g.j = j;
    cx.rules.push_back(std::move(g)), cx.ruleFacts.push_back(std::move(fact));
  };
  auto diff = [&](std::size_t j, std::size_t i, std::int64_t k, std::int64_t c) {  // t_j - k t_i + c
    Lin a = atomLin(j), b = atomLin(i, -k, c);
    return Lin{vadd(a.sv, b.sv), {}, c};
  };
  for (std::size_t i = nA; i < cx.atoms.size(); ++i) {
    if (cx.first[i] != i) continue;
    const Lin& x = cx.atoms[i];
    const Lin xe{x.sv, x.lv, x.c};
    for (std::size_t j = 0; j < nA; ++j) {
      const Lin& y = cx.atoms[j];
      if (y.fn != x.fn || y.base != x.base || cx.first[j] != j) continue;
      const Lin ye{y.sv, y.lv, y.c};
      if (x.fn == Lin::Log) {
        std::optional<FnRuleC> g;
        const std::int64_t bmax = sameDen(x.alts.at(0), y.alts.at(0)) ? 0 : kLgDenShift;
        for (std::int64_t k = static_cast<std::int64_t>(kLgShift); k >= 1 && !g; --k)
          for (std::int64_t b = 0; b <= std::min(k, bmax) && !g; ++b) g = lgDown(cx.P, xe, x.alts[0], ye, y.alts[0], k, b, x.base);
        if (g) {
          rule(*g, i, j, diff(j, i, 1, -static_cast<std::int64_t>(g->k)));
          continue;
        }
        for (std::int64_t k = 0; k <= static_cast<std::int64_t>(kLgShift) && !g; ++k) g = lgUp(cx.P, xe, x.alts[0], ye, y.alts[0], k, x.base);
        if (g) rule(*g, i, j, diff(j, i, 1, static_cast<std::int64_t>(g->k)));
      } else {
        for (std::int64_t k : {4, 3, 2, 1, 0}) {
          const std::optional<std::int64_t> p = powOf(x.base, k);
          if (!p) continue;
          FnRuleC g;
          g.kind = FnRuleC::PowLe, g.k = static_cast<std::uint64_t>(k);
          const std::optional<Farkas> c1 = farkas(cx.P, lgComb(xe, 1, ye, -1, k));
          const std::optional<Farkas> c2 = k ? farkas(cx.P, lgComb(ye, -1, Lin{}, 0, k)) : std::optional<Farkas>(Farkas{});
          if (!c1 || !c2) continue;
          g.c1 = *c1, g.c2 = *c2;
          rule(g, i, j, diff(j, i, *p, 0));
          break;
        }
      }
    }
    const std::optional<std::int64_t> u = supOf(cx.P, xe);
    if (!u) continue;
    FnRuleC g;
    if (x.fn == Lin::Log) {
      g.kind = FnRuleC::LgUb;
      for (auto p = powOf(x.base, 1); p && *p <= *u; p = powOf(x.base, static_cast<std::int64_t>(g.k) + 1)) ++g.k;
      const auto p = powOf(x.base, static_cast<std::int64_t>(g.k) + 1);
      const auto c = p ? farkas(cx.P, lgComb(xe, 1, Lin{}, 0, 1 - *p)) : std::nullopt;
      if (c) g.c1 = *c, rule(g, i, 0, atomLin(i, -1, static_cast<std::int64_t>(g.k)));
    } else {
      g.kind = FnRuleC::PowUb;
      g.k = static_cast<std::uint64_t>(std::max<std::int64_t>(0, *u));
      const auto p = powOf(x.base, static_cast<std::int64_t>(g.k));
      const auto c = p ? farkas(cx.P, lgComb(xe, 1, Lin{}, 0, -static_cast<std::int64_t>(g.k))) : std::nullopt;
      if (c) g.c1 = *c, rule(g, i, 0, atomLin(i, -1, *p));
    }
  }
}
/// The first variable of the linear expressions that no comparison `w + B <= A` under `P` mentions, for its
/// atoms; none without powers and logarithms.
std::size_t fnVar0(const Assn& P, const PPotC& B, const PPotC& A) {
  std::size_t n = 0;
  bool any = false;
  for (const Lin& p : P) n = std::max(n, p.sv.size());
  for (const PPotC* q : {&B, &A})
    for (const auto& t : q->ts)
      for (const Lin& f : t.second) {
        any = any || f.fn != Lin::Max, n = std::max(n, f.sv.size());
        for (const Lin& e : f.alts) n = std::max(n, e.sv.size());
      }
  for (std::size_t v : quotVars()) n = std::max(n, v + 1);
  if (const ArraysC* ac = any ? currentArrays() : nullptr)
    for (const CellC& c : ac->cells) n = std::max({n, c.code + 1, c.idx.sv.size(), c.den.sv.size()});
  return any ? n : kNoFn;
}

/// A dead case: a Farkas certificate of `1 <= 0` from the premises gives `n (-1) = sum lambda (-p)`.
std::shared_ptr<const CaseTreeC> deadLeaf(const Ctx& cx, const Dec& dec) {
  const Assn q = casePremises(cx, dec);
  std::optional<Farkas> f = farkas(q, Lin{{}, {}, 1});
  if (!f) return nullptr;
  auto t = std::make_shared<CaseTreeC>();
  t->kind = CaseTreeC::Dead;
  __int128 n = 0;
  for (std::size_t i = 0; i < f->lam.size() && i < q.size(); ++i) {
    if (f->lam[i] == 0) continue;
    t->cs.push_back({f->lam[i], {factOf(cx, dec, i)}});
    n += static_cast<__int128>(f->lam[i]) * q[i].c;
  }
  if (n < 1) return nullptr;
  t->n = static_cast<std::uint64_t>(n);
  const std::vector<Poly> facts = caseFacts(cx, dec);
  if (combination(facts, t->cs) != constant(-n)) return nullptr;
  return t;
}

/// A certificate of `f >= 0` for a linear `f`, from the premises and signs of a case: the
/// checker's Farkas certificate (with its rounding over the integers) written as
/// `n f + r = sum c * facts`, `r < n`, a constant term on the empty product.
struct LinCert {
  std::uint64_t n = 1, r = 0;
  std::vector<std::pair<std::uint64_t, std::vector<std::size_t>>> cs;
};
std::optional<LinCert> linCert(const Ctx& cx, const Dec& dec, const Lin& f) {
  const Assn q = casePremises(cx, dec);
  std::optional<Farkas> fk = farkas(q, negLin(f));
  if (!fk || fk->mu == 0) return std::nullopt;
  LinCert c;
  c.n = fk->mu;
  for (std::size_t i = 0; i < fk->lam.size() && i < q.size(); ++i)
    if (fk->lam[i] != 0) c.cs.push_back({fk->lam[i], {factOf(cx, dec, i)}});
  const std::vector<Poly> facts = caseFacts(cx, dec);
  Poly d;  // n f - sum: a constant
  for (const auto& [m, v] : linPoly(f)) addTo(d, m, v * static_cast<__int128>(c.n));
  d = add(d, combination(facts, c.cs), -1);
  __int128 k = 0;
  for (const auto& [m, v] : d) {
    if (!m.empty()) return std::nullopt;
    k = v;
  }
  if (k > static_cast<__int128>(UINT64_MAX)) return std::nullopt;
  if (k > 0) c.cs.push_back({static_cast<std::uint64_t>(k), {}});
  else if (k < 0) {
    if (-k >= static_cast<__int128>(c.n)) return std::nullopt;
    c.r = static_cast<std::uint64_t>(-k);
  }
  return c;
}

/// A polynomial of degree at most 1 without atoms as a `Lin` (none otherwise).
std::optional<Lin> polyLin(const Poly& p) {
  Lin e;
  auto fits = [](__int128 v) { return v >= INT64_MIN && v <= INT64_MAX; };
  for (const auto& [m, v] : p) {
    if (!fits(v) || m.size() > 1) return std::nullopt;
    const auto c = static_cast<std::int64_t>(v);
    if (m.empty()) {
      e.c = c;
      continue;
    }
    const std::size_t code = m[0], i = code / 3;
    if (code % 3 == 2) {
      if (gFnVar0 == kNoFn) return std::nullopt;
      if (e.sv.size() <= gFnVar0 + i) e.sv.resize(gFnVar0 + i + 1, 0);
      e.sv[gFnVar0 + i] = c;
      continue;
    }
    Vec& vv = code % 3 == 0 ? e.sv : e.lv;
    if (vv.size() <= i) vv.resize(i + 1, 0);
    vv[i] = c;
  }
  return e;
}

/// Whole numbers at least 0 of any size, as decimal digits (the weights of a proof, which the checker
/// reads in full): the product is all that is needed.
std::string bigMul(const std::string& a, const std::string& b) {
  std::vector<int> r(a.size() + b.size(), 0);
  for (std::size_t i = a.size(); i-- > 0;)
    for (std::size_t j = b.size(); j-- > 0;) {
      const int v = (a[i] - '0') * (b[j] - '0') + r[i + j + 1];
      r[i + j + 1] = v % 10, r[i + j] += v / 10;
    }
  std::string s;
  for (int d : r)
    if (!s.empty() || d != 0) s += static_cast<char>('0' + d);
  return s.empty() ? "0" : s;
}

/// A whole number in full, also beyond 64 bits.
std::string wholeText(__int128 v) {
  const bool neg = v < 0;
  unsigned __int128 u = neg ? static_cast<unsigned __int128>(-(v + 1)) + 1 : static_cast<unsigned __int128>(v);
  std::string t;
  do t.insert(t.begin(), static_cast<char>('0' + static_cast<int>(u % 10))), u /= 10;
  while (u != 0);
  if (neg) t.insert(t.begin(), '-');
  return t;
}

/// Above this many products of facts, `leafWith` finds the exact weights over a few of them, added in
/// at most `kGenRounds` rounds of `kGenAdded`.
constexpr std::size_t kManyProducts = 100;
constexpr int kGenRounds = 60;
constexpr std::size_t kGenAdded = 20;

/// A leaf: the terms of `A` telescoped against the atoms' facts, then what is left: by the
/// checker's Farkas certificates when it is linear, else by a linear program over products of
/// facts, a polynomial in the program's and the logical variables.
/// With `needed`, only the terms of `A` that share a monomial with `B` in this case, directly or
/// through another such term, are telescoped; the others stay as they are, nonnegative (none when
/// that is every term).
std::shared_ptr<const CaseTreeC> leafWith(Ctx& cx, const Dec& dec, bool needed) {
  cx.rest.reset();
  const std::vector<Poly> facts = caseFacts(cx, dec);
  const std::size_t nP = cx.P.size(), nD = dec.size(), atom0 = nP + nD;
  // `B` in this case (Lean `bPoly`)
  Poly bp = constant(static_cast<__int128>(cx.B.k));
  for (const auto& [q, fs] : cx.B.ts) {
    Poly t = constant(static_cast<__int128>(q));
    for (const Lin& f : fs) {
      const FacVal s = valueOf(cx, dec, f);
      if (s.kind == FacVal::Open) return cx.why = "a factor of the smaller potential without a sign", nullptr;
      t = mul(t, s.kind == FacVal::Form ? linPoly(s.e) : Poly{});
    }
    bp = add(bp, t);
  }
  std::vector<char> use(cx.A.ts.size(), 1);
  if (needed) {
    std::set<Mono> seen;
    for (const auto& [m, c] : bp)
      if (!m.empty() && c != 0) seen.insert(m);
    std::vector<Poly> ex;
    for (const auto& [q, fs] : cx.A.ts) {
      Poly p = constant(1);
      for (const Lin& f : fs) {
        const auto v = positiveOf(cx, dec, f);
        p = mul(p, linPoly(v ? v->e : f));
      }
      ex.push_back(std::move(p));
    }
    std::fill(use.begin(), use.end(), 0);
    for (bool more = true; more;) {
      more = false;
      for (std::size_t i = 0; i < ex.size(); ++i) {
        if (use[i] || std::none_of(ex[i].begin(), ex[i].end(), [&](const auto& mc) { return mc.second != 0 && seen.count(mc.first); }))
          continue;
        use[i] = 1, more = true;
        for (const auto& [m, c] : ex[i])
          if (!m.empty() && c != 0) seen.insert(m);
      }
    }
    if (std::find(use.begin(), use.end(), 0) == use.end()) return nullptr;
  }
  // `A`: each term telescoped when all its factors are known nonnegative, else nonnegative as it is
  std::vector<std::pair<std::uint64_t, std::vector<std::size_t>>> tele;  // weight q (before scaling)
  Poly rest = add(constant(static_cast<__int128>(cx.A.k) - static_cast<__int128>(cx.w)), bp, -1);
  std::size_t pos = 0, term = 0;
  for (const auto& [q, fs] : cx.A.ts) {
    std::vector<PosVal> pv;  // the value that stands for each factor
    bool all = use[term++] != 0;
    for (const Lin& f : fs) {
      const auto v = positiveOf(cx, dec, f);
      pv.push_back(v ? *v : PosVal{f, 0, 0});
      all = all && v;
    }
    if (all) {
      // prod t - prod a = sum_k (prod_{j<k} a_j) (t_k - a_k) (prod_{j>k} t_j)
      for (std::size_t k = 0; k < fs.size(); ++k) {
        if (fs[k].fn != Lin::Max) continue;  // (its value is its atom)
        std::vector<std::size_t> idx;
        for (std::size_t j = 0; j < k; ++j) idx.push_back(pv[j].fact);
        idx.push_back(atom0 + atomOffset(cx, cx.first[pos + k]) + 1 + pv[k].at);
        for (std::size_t j = k + 1; j < fs.size(); ++j) idx.push_back(atom0 + atomOffset(cx, cx.first[pos + j]));
        tele.push_back({q, idx});
      }
      Poly pa = constant(static_cast<__int128>(q));
      for (const auto& v : pv) pa = mul(pa, linPoly(v.e));
      rest = add(rest, pa);
    } else {
      std::vector<std::size_t> idx;
      for (std::size_t j = 0; j < fs.size(); ++j) idx.push_back(atom0 + atomOffset(cx, cx.first[pos + j]));
      tele.push_back({q, idx});
    }
    pos += fs.size();
  }
  // the identity, as the checker will check it: `n (A - w - B) + r = sum c * facts`
  auto verified = [&](const std::shared_ptr<CaseTreeC>& t) -> std::shared_ptr<const CaseTreeC> {
    Poly ap = constant(static_cast<__int128>(cx.A.k));
    std::size_t at = 0;
    for (const auto& [q, fs] : cx.A.ts) {
      Poly p = constant(static_cast<__int128>(q));
      for (std::size_t j = 0; j < fs.size(); ++j) p = mul(p, var(atomCode(cx.first[at + j])));
      ap = add(ap, p);
      at += fs.size();
    }
    Poly lhs = add(add(ap, constant(static_cast<__int128>(cx.w)), -1), bp, -1);
    Poly scaled;
    for (const auto& [m, c] : lhs) addTo(scaled, m, c * static_cast<__int128>(t->n));
    addTo(scaled, {}, static_cast<__int128>(t->r));
    if (scaled != combination(facts, t->cs)) return cx.why = "internal: a certificate that is not an identity", nullptr;
    return t;
  };
  // a linear rest: the checker's Farkas certificates, exact over the integers
  cx.rest = polyLin(rest);
  if (std::optional<Lin> lr = cx.rest)
    if (std::optional<LinCert> lc = linCert(cx, dec, *lr)) {
      auto t = std::make_shared<CaseTreeC>();
      t->kind = CaseTreeC::Leaf;
      t->n = lc->n;
      t->r = lc->r;
      bool fits = true;  // the weights are 64 bits: a product beyond them is no certificate
      for (const auto& [q, idx] : tele)
        if (q != 0) {
          const unsigned __int128 c = static_cast<unsigned __int128>(q) * lc->n;
          fits = fits && c <= UINT64_MAX;
          t->cs.push_back({static_cast<std::uint64_t>(c), idx});
        }
      for (const auto& c : lc->cs) t->cs.push_back(c);
      if (!fits) {
        if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "POLYCERT weights beyond 64 bits (n = %llu)\n", static_cast<unsigned long long>(lc->n));
      } else if (auto v = verified(t)) {
        return v;
      }
    }
  // `rest = sum c * product of facts` over the premises and the signs (no atom)
  // (and the quotients' facts, after the atoms', used as the signs are)
  std::vector<std::size_t> F;
  for (std::size_t i = 0; i < nP + nD; ++i) F.push_back(i);
  for (std::size_t j = 0; j < cx.atoms.size(); ++j)
    if (cx.atoms[j].fn != Lin::Max && cx.first[j] == j)
      for (std::size_t i = 0; i < atomSize(cx.atoms[j]); ++i) F.push_back(atom0 + atomOffset(cx, j) + i);
  for (std::size_t i = atom0 + atomsEnd(cx); i < facts.size(); ++i) F.push_back(i);
  // with quotients, only the facts linked to what is left by a chain of shared variables (not the
  // facts among the logarithms, which cancelled out)
  if (wideProofs()) {
    std::set<std::size_t> linked;
    for (const auto& [m, c] : rest) linked.insert(m.begin(), m.end());
    auto touches = [&](std::size_t i) {
      for (const auto& [m, c] : facts[i])
        for (std::size_t v : m)
          if (linked.count(v)) return true;
      return false;
    };
    for (bool more = true; more;) {
      more = false;
      for (std::size_t i : F)
        if (touches(i))
          for (const auto& [m, c] : facts[i])
            for (std::size_t v : m) more = linked.insert(v).second || more;
    }
    F.erase(std::remove_if(F.begin(), F.end(), [&](std::size_t i) { return !touches(i); }), F.end());
  }
  const std::size_t nF = F.size(), d = std::max<std::size_t>(degree(rest), 1);
  std::vector<std::vector<std::size_t>> prods{{}};
  std::function<void(std::vector<std::size_t>&, std::size_t, std::size_t, bool)> gen =
      [&](std::vector<std::size_t>& cur, std::size_t from, std::size_t left, bool signsOnly) {
        if (prods.size() > kMaxProducts) return;
        for (std::size_t i = from; i < nF && prods.size() <= kMaxProducts; ++i) {
          if (signsOnly && i < nP) continue;
          cur.push_back(F[i]);
          prods.push_back(cur);
          if (left > 1) gen(cur, i, left - 1, signsOnly);
          cur.pop_back();
        }
      };
  {
    std::vector<std::size_t> cur;
    gen(cur, 0, d, false);
    if (prods.size() > kMaxProducts) {  // fewer: products of two or more facts among the signs only
      prods = {{}};
      gen(cur, 0, 1, false);
      if (d > 1) {
        std::vector<std::vector<std::size_t>> keep = prods;
        prods.clear();
        gen(cur, nP, d, true);
        for (auto& p : prods)
          if (p.size() > 1) keep.push_back(p);
        // and products of fewer signs with one premise of an equality (`n^2 (n - x) = 0` from
        // `x = n` times two signs; both inequalities of the equality are premises)
        auto inEquality = [&](std::size_t i) {
          return std::any_of(cx.P.begin(), cx.P.end(), [&](const Lin& q) {
            return sameLin(q, negLin(cx.P[i]));
          });
        };
        std::vector<std::vector<std::size_t>> fewer{{}};
        for (const auto& p : prods)
          if (p.size() < d) fewer.push_back(p);
        for (const auto& p : fewer)
          if (!p.empty() && (gEqProducts || gPremProducts))
            for (std::size_t i = 0; i < nP && keep.size() <= 2 * kMaxProducts; ++i) {
              if (!gPremProducts && !inEquality(i)) continue;
              std::vector<std::size_t> q = p;
              q.insert(q.begin(), i);
              keep.push_back(std::move(q));
            }
        prods = std::move(keep);
      }
    }
  }
  // with quotients also each fact times two others: the search multiplies the facts by the factors of
  // each of its candidate terms (`polyConstraints`), of which only those with a coefficient are left
  // here. The two: the quotients mentioned, the premises over the comparison's variables, and its
  // factors, with small coefficients only (the potentials' rounded ones make the weights' fractions
  // too large).
  auto sizeOf = [&](std::size_t f) {
    double b = 1;
    for (const auto& [m, c] : facts[f]) b = std::max(b, std::abs(static_cast<double>(c)));
    return b;
  };
  if (wideProofs()) {
    std::set<std::size_t> vars;
    for (const auto* side : {&cx.B.ts, &cx.A.ts})
      for (const auto& [q, fs] : *side)
        for (const Lin& f : fs)
          for (std::size_t x = 0; x < f.sv.size(); ++x)
            if (f.sv[x] != 0) vars.insert(x);
    std::vector<std::size_t> L;
    const std::vector<std::size_t> qv = quotVars();
    for (std::size_t k = 0; k < qv.size(); ++k)
      if (vars.count(qv[k])) L.push_back(atom0 + atomsEnd(cx) + k);
    auto add = [&](std::size_t f) {
      if (L.size() >= 11 || sizeOf(f) > 5000 || facts[f].size() < 2) return;
      for (std::size_t g : L)
        if (facts[g] == facts[f]) return;
      L.push_back(f);
    };
    // (the signs decided in this case first: they are what sets it apart)
    for (std::size_t i = nP; i < nP + nD; ++i) add(i);
    for (std::size_t i = 0; i < nP; ++i) {
      bool in = !cx.P[i].sv.empty();
      for (std::size_t x = 0; x < cx.P[i].sv.size(); ++x) in = in && (cx.P[i].sv[x] == 0 || (vars.count(x) && std::find(qv.begin(), qv.end(), x) == qv.end()));
      if (in) add(i);
    }
    std::set<std::vector<std::size_t>> all;
    for (std::vector<std::size_t> p : prods) std::sort(p.begin(), p.end()), all.insert(std::move(p));
    for (std::size_t a = 0; a < L.size(); ++a)
      for (std::size_t c = a; c < L.size(); ++c)
        for (std::size_t f : F) {
          std::vector<std::size_t> p{L[a], L[c], f};
          std::sort(p.begin(), p.end());
          if (all.size() < 2 * kMaxProducts) all.insert(std::move(p));
        }
    prods.assign(all.begin(), all.end());
  }
  std::map<Mono, std::vector<std::pair<std::size_t, __int128>>> rows;
  auto makeRows = [&] {
    rows.clear();
    for (std::size_t i = 0; i < prods.size(); ++i) {
      Poly p = constant(1);
      for (std::size_t j : prods[i]) p = mul(p, facts[j]);
      for (const auto& [m, c] : p) rows[m].push_back({i, c});
    }
    for (const auto& [m, c] : rest) rows[m];
    rows[{}];
  };
  makeRows();
  // With quotients (their facts give many products): the products that an answer in floating point
  // uses, and the exact weights over those alone (Z3 over all of them stops at its work limit).
  const std::vector<std::vector<std::size_t>> every = prods;
  const bool chosen = wideProofs() && prods.size() > 40;
  // the products used by an answer over `from` (none without an answer)
  using Prods = std::vector<std::vector<std::size_t>>;
  // (`slack`: the constant may miss by less than 1, as in the exact search; `*none`: HiGHS shows that
  // there is no answer, on the program with all its entries)
  auto choose = [&](const Prods& from, bool slack = false, bool* none = nullptr) -> std::optional<Prods> {
    prods = from;
    makeRows();
    // (rows and columns scaled to entries of at most 1: the coefficients span nine orders of magnitude)
    std::vector<double> col(prods.size(), 1);
    std::map<Mono, double> row;
    for (int round = 0; round < 4; ++round) {
      for (const auto& [m, cs] : rows) {
        double b = 0;
        for (const auto& [i, c] : cs) b = std::max(b, std::abs(static_cast<double>(c)) * col[i]);
        row[m] = b > 0 ? 1 / b : 1;
      }
      std::vector<double> b(prods.size(), 0);
      for (const auto& [m, cs] : rows)
        for (const auto& [i, c] : cs) b[i] = std::max(b[i], std::abs(static_cast<double>(c)) * row[m]);
      for (std::size_t i = 0; i < prods.size(); ++i) col[i] = b[i] > 0 ? 1 / b[i] : 1;
    }
    double big = 1e-300;
    for (const auto& [m, c] : rest) big = std::max(big, std::abs(static_cast<double>(c)) * row[m]);
    BigLp lp;
    std::vector<int> cv;
    bool full = true;
    const int sl = slack ? lp.var(0, 1023.0 / 1024 * row[{}] / big) : -1;
    for (std::size_t i = 0; i < prods.size(); ++i) {
      double cost = 1;  // few factors, of small coefficients
      for (std::size_t f : prods[i]) cost += 1 + std::log2(sizeOf(f)) * (sizeOf(f) > 5000 ? 10 : 1);
      cv.push_back(lp.var()), lp.setCost(cv.back(), cost);
    }
    for (const auto& [m, cs] : rows) {
      LinX e;
      for (const auto& [i, c] : cs)  // (HiGHS refuses a model with entries below 1e-9)
        if (const double v = static_cast<double>(c) * col[i] * row[m]; std::abs(v) > 1e-8) e.c[cv[i]] += v;
        else full = full && v == 0;
      if (slack && m.empty()) e.c[sl] -= 1;
      auto it = rest.find(m);
      e.k = -(it == rest.end() ? 0.0 : static_cast<double>(it->second) * row[m]) / big;
      lp.eq(e);
    }
    std::vector<double> x;
    long its = 0;
    bool stopped = false;
    BigLp::Result found = lp.solveScaled(20000, 30, &x, &its, &stopped);
    if (found == BigLp::Result::Unknown) found = lp.solve(20000, 30, &x);
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1' && found != BigLp::Result::Optimal)
      std::fprintf(stderr, "POLYCERT products chosen: %s of %zu\n", found == BigLp::Result::Infeasible ? "no solution" : "unknown", prods.size());
    if (none) *none = full && found == BigLp::Result::Infeasible;
    if (found != BigLp::Result::Optimal) return std::nullopt;
    Prods keep;
    for (std::size_t i = 0; i < prods.size(); ++i)
      if (prods[i].empty() || x[static_cast<std::size_t>(cv[i])] > 1e-12) keep.push_back(prods[i]);
    return keep;
  };
  // The weights: whole numbers first (no slack; small numbers, as most identities have them),
  // then rationals with a slack below 1 (Lean `handelmanOk`'s `r`, divided by `n`), scaled to
  // whole numbers.
  std::vector<std::pair<std::int64_t, std::int64_t>> val;
  std::vector<std::pair<std::string, std::string>> bigVal;  // (chosen products: the same, of any size)
  bool isBig = false;
  std::int64_t n = 1;
  auto solve = [&](bool whole) -> bool {
    z3::context ctx;
    z3::solver sol(ctx);
    z3::params prm(ctx);
    z3limits::apply(prm);
    if (!whole) prm.set("arith.solver", 2u);
    prm.set("rlimit", 20000000u);
    sol.set(prm);
    auto num = [&](__int128 v) {
      const std::string t = wholeText(v);
      return whole ? ctx.int_val(t.c_str()) : ctx.real_val(t.c_str());
    };
    std::vector<z3::expr> cv;
    for (std::size_t i = 0; i < prods.size(); ++i) {
      const std::string name = "c" + std::to_string(i);
      cv.push_back(whole ? ctx.int_const(name.c_str()) : ctx.real_const(name.c_str()));
      sol.add(cv.back() >= num(0));
      if (whole) sol.add(cv.back() <= num(kMaxWhole));
    }
    z3::expr slack = whole ? ctx.int_val(0) : ctx.real_const("slack");
    if (!whole) sol.add(slack >= 0 && slack * 1024 <= 1023);
    for (const auto& [m, cs] : rows) {
      z3::expr sum = num(0);
      for (const auto& [i, c] : cs) sum = sum + cv[i] * num(c);
      auto it = rest.find(m);
      z3::expr rhs = num(it == rest.end() ? 0 : it->second);
      if (m.empty()) rhs = rhs + slack;
      sol.add(sum == rhs);
    }
    const z3::check_result found = z3limits::check(sol);
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); chosen && d && *d == '1' && found != z3::sat)
      std::fprintf(stderr, "POLYCERT %s weights over %zu of %zu products: %s\n", whole ? "whole" : "rational", prods.size(), every.size(),
                   found == z3::unsat ? "none" : "work limit");
    if (found != z3::sat) {
      cx.why = "a case without a certificate";
      return false;
    }
    z3::model md = sol.get_model();
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); chosen && d && *d == '1') {
      std::string t;
      for (std::size_t i = 0; i < cv.size(); ++i) {
        const z3::expr v = md.eval(cv[i], true);
        if (z3::eq(v, whole ? ctx.int_val(0) : ctx.real_val(0))) continue;
        std::string u;
        for (std::size_t f : prods[i]) {
          u += "(";
          for (const auto& [m, c] : facts[f]) {
            u += (c < 0 ? "-" : "+") + std::to_string(static_cast<long long>(c < 0 ? -c : c));
            for (std::size_t q : m) u += (q % 3 == 0 ? "x" : q % 3 == 1 ? "g" : "t") + std::to_string(q / 3);
          }
          u += ")";
        }
        t += "\n    " + v.to_string() + " " + u;
      }
      std::fprintf(stderr, "POLYCERT weights over %zu products:%s\n", prods.size(), t.c_str());
    }
    val.clear();
    n = 1;
    std::vector<z3::expr> all = cv;
    all.push_back(slack);
    if (chosen && !whole) {
      bigVal.clear();
      isBig = true;
      for (const z3::expr& c : all) {
        const z3::expr v = md.eval(c, true);
        if (!v.is_numeral()) return cx.why = "a weight that is not a number", false;
        bigVal.push_back({v.numerator().to_string(), v.denominator().to_string()});
        for (const std::string* s : {&bigVal.back().first, &bigVal.back().second})
          if (s->empty() || !std::all_of(s->begin(), s->end(), [](char ch) { return ch >= '0' && ch <= '9'; }))
            return cx.why = "a weight that is not a number", false;
      }
    }
    for (const z3::expr& c : all) {
      z3::expr v = md.eval(c, true);
      std::int64_t a = 0, d = 1;
      if (v.is_int()) {
        if (!v.is_numeral_i64(a)) return cx.why = "a weight out of range", false;
      } else if (!v.numerator().is_numeral_i64(a) || !v.denominator().is_numeral_i64(d)) {
        return cx.why = "a weight out of range", false;
      }
      val.push_back({a, d});
      if (d > kMaxChosen) return cx.why = "a weight out of range", false;
      if (static_cast<__int128>(n / std::gcd(n, d)) * d > kMaxChosen) return cx.why = "a weight out of range", false;
      n = std::lcm(n, d);
      if (n > (chosen ? kMaxChosen : kMaxScale)) return cx.why = "a weight out of range", false;
    }
    if (chosen)  // (the weights as written, 64 bits: else another choice of products)
      for (const auto& [a, d] : val)
        if (static_cast<__int128>(a) * (n / d) > static_cast<__int128>(UINT64_MAX)) return cx.why = "a weight out of range", false;
    return true;
  };
  // Column generation, for many products: exact weights over a few of them; when there are none, Z3's
  // values for the monomials (a solution of the dual program: at least 0 on each product taken, below
  // 0 on what is to be proved) tell which other products could help; the worst of them are added.
  // With no such product there is no answer over all of them.
  enum class Gen { Found, None, Open };
  auto generate = [&](const Prods& start) -> Gen {
    std::map<std::vector<std::size_t>, std::size_t> at;
    for (std::size_t i = 0; i < every.size(); ++i) at.emplace(every[i], i);
    std::vector<char> in(every.size(), 0);
    for (const auto& p : start)
      if (auto it = at.find(p); it != at.end()) in[it->second] = 1;
    for (std::size_t i = 0; i < every.size(); ++i)
      if (every[i].size() <= 1) in[i] = 1;
    prods = every;
    makeRows();
    std::map<Mono, std::size_t> id;
    std::vector<std::vector<std::pair<std::size_t, __int128>>> cols(every.size());
    for (const auto& [m, cs] : rows) {
      const std::size_t k = id.emplace(m, id.size()).first->second;
      for (const auto& [i, c] : cs) cols[i].push_back({k, c});
    }
    for (int round = 0; round < kGenRounds; ++round) {
      std::vector<double> y(id.size(), 0);
      {
        z3::context ctx;
        z3::solver sol(ctx);
        z3::params prm(ctx);
        z3limits::apply(prm);
        prm.set("arith.solver", 2u);
        prm.set("rlimit", 20000000u);
        sol.set(prm);
        auto num = [&](__int128 v) { return ctx.real_val(wholeText(v).c_str()); };
        std::vector<z3::expr> yv;
        for (std::size_t k = 0; k < id.size(); ++k) yv.push_back(ctx.real_const(("y" + std::to_string(k)).c_str()));
        for (std::size_t i = 0; i < every.size(); ++i) {
          if (!in[i]) continue;
          z3::expr sum = num(0);
          for (const auto& [k, c] : cols[i]) sum = sum + yv[k] * num(c);
          sol.add(sum >= 0);
        }
        z3::expr goal = num(0);
        for (const auto& [m, c] : rest) goal = goal + yv[id.at(m)] * num(c);
        sol.add(goal <= -1 && goal * 1024 + yv[id.at({})] * 1023 <= -1024);
        const z3::check_result found = z3limits::check(sol);
        if (found == z3::unknown) return Gen::Open;
        if (found == z3::unsat) {
          prods.clear();
          for (std::size_t i = 0; i < every.size(); ++i)
            if (in[i]) prods.push_back(every[i]);
          makeRows();
          return solve(true) || solve(false) ? Gen::Found : Gen::Open;
        }
        z3::model md = sol.get_model();
        for (std::size_t k = 0; k < y.size(); ++k) y[k] = md.eval(yv[k], true).as_double();
      }
      std::vector<std::pair<double, std::size_t>> worst;
      for (std::size_t i = 0; i < every.size(); ++i) {
        if (in[i]) continue;
        double sum = 0, size = 0;
        for (const auto& [k, c] : cols[i]) sum += y[k] * static_cast<double>(c), size += std::abs(y[k] * static_cast<double>(c));
        if (sum < -1e-9 * size) worst.push_back({sum / size, i});
      }
      if (worst.empty()) return Gen::None;
      std::sort(worst.begin(), worst.end());
      for (std::size_t w = 0; w < worst.size() && w < kGenAdded; ++w) in[worst[w].second] = 1;
    }
    return Gen::Open;
  };
  if (!chosen) {
    // many products: exact weights over a few of them (over all, Z3's fractions grow until its work
    // limit, minutes for one case: TPDB `nested_loop` with ranges)
    bool ok = false;
    if (every.size() > kManyProducts) {
      bool none = false;
      const std::optional<Prods> c = choose(every, true, &none);
      if (none) return cx.why = "a case without a certificate", nullptr;
      const Gen g = generate(c ? *c : Prods{});
      if (g == Gen::None) return cx.why = "a case without a certificate", nullptr;
      ok = g == Gen::Found;
      if (!ok) prods = every, makeRows();
    }
    if (!ok && !solve(true) && !solve(false)) return nullptr;
  } else {
    // first without the facts of large coefficients (the potentials' factors, rounded: they make the
    // weights' fractions too large), then with them; each with the products chosen, then also with
    // every fact alone (the solver's tolerance leaves out what balances the last units); last, all
    Prods small;
    for (const auto& p : every)
      if (std::all_of(p.begin(), p.end(), [&](std::size_t f) { return sizeOf(f) <= 5000; })) small.push_back(p);
    bool ok = false;
    for (const Prods* from : std::initializer_list<const Prods*>{&small, &every}) {
      if (ok || (from == &every && small.size() == every.size())) break;
      const std::optional<Prods> c = choose(*from);
      if (!c) continue;
      std::set<std::vector<std::size_t>> more(c->begin(), c->end());
      for (const auto& p : *from)
        if (p.size() <= 1) more.insert(p);
      for (const Prods& t : std::vector<Prods>{*c, Prods(more.begin(), more.end()), *from}) {
        if (t.size() > 800) continue;  // (all of many: Z3 reaches its work limit)
        prods = t;
        makeRows();
        isBig = false;
        const bool fits = solve(false);
        if (fits) isBig = false;
        if (fits || isBig) { ok = true; break; }
      }
    }
    if (!ok) return nullptr;
    if (isBig) {
      // over the product of the different denominators; the identity is exact by Z3's arithmetic (and
      // the checker's, which decides)
      std::vector<std::string> dens;
      for (const auto& [a, d] : bigVal)
        if (d != "1" && std::find(dens.begin(), dens.end(), d) == dens.end()) dens.push_back(d);
      std::string N = "1";
      for (const std::string& d : dens) N = bigMul(N, d);
      auto over = [&](const std::pair<std::string, std::string>& v) {
        std::string r = v.first;
        bool skipped = v.second == "1";
        for (const std::string& d : dens)
          if (!skipped && d == v.second) skipped = true;
          else r = bigMul(r, d);
        return r;
      };
      auto t = std::make_shared<CaseTreeC>();
      t->kind = CaseTreeC::Leaf;
      t->big = {N, over(bigVal.back())};
      for (const auto& [q, idx] : tele)
        if (q != 0) t->cs.push_back({0, idx}), t->big.push_back(bigMul(std::to_string(q), N));
      for (std::size_t i = 0; i < prods.size(); ++i)
        if (bigVal[i].first != "0") t->cs.push_back({0, prods[i]}), t->big.push_back(over(bigVal[i]));
      return t;
    }
  }
  auto t = std::make_shared<CaseTreeC>();
  t->kind = CaseTreeC::Leaf;
  t->n = static_cast<std::uint64_t>(n);
  t->r = static_cast<std::uint64_t>(val.back().first * (n / val.back().second));
  val.pop_back();
  if (t->r >= t->n) return cx.why = "internal: a slack that is not below the scale", nullptr;
  // the weights are 64 bits: a product beyond them is no certificate
  auto weight = [&](__int128 c) -> std::optional<std::uint64_t> {
    if (c < 0 || c > static_cast<__int128>(UINT64_MAX)) return std::nullopt;
    return static_cast<std::uint64_t>(c);
  };
  for (const auto& [q, idx] : tele)
    if (q != 0) {
      const auto c = weight(static_cast<__int128>(q) * n);
      if (!c) return cx.why = "a weight out of range", nullptr;
      t->cs.push_back({*c, idx});
    }
  for (std::size_t i = 0; i < prods.size(); ++i)
    if (val[i].first != 0) {
      const auto c = weight(static_cast<__int128>(val[i].first) * (n / val[i].second));
      if (!c) return cx.why = "a weight out of range", nullptr;
      t->cs.push_back({*c, prods[i]});
    }
  return verified(t);
}

/// The sign of `e` proved from the facts of a case (Lean `CaseTree.fix`): a Farkas certificate of
/// `-f <= 0`, `f` being `e` or `-e`, as `n f + r = sum c * facts` (a constant term on the empty
/// product). None if the sign does not follow.
std::shared_ptr<CaseTreeC> fixSign(const Ctx& cx, const Dec& dec, const Lin& e, bool s) {
  const Lin f = s ? e : negLin(e);
  std::optional<LinCert> lc = linCert(cx, dec, f);
  if (!lc) return nullptr;
  auto t = std::make_shared<CaseTreeC>();
  t->kind = CaseTreeC::Fix;
  t->e = e;
  t->sgn = s;
  t->n = lc->n;
  t->r = lc->r;
  t->cs = lc->cs;
  const std::vector<Poly> facts = caseFacts(cx, dec);
  Poly lhs;
  for (const auto& [m, c] : linPoly(f)) addTo(lhs, m, c * static_cast<__int128>(t->n));
  addTo(lhs, {}, static_cast<__int128>(t->r));
  if (lhs != combination(facts, t->cs)) return nullptr;
  return t;
}

/// A leaf where the larger potential is a number and the smaller has products: written down, without a
/// search. Each factor `f` of a product is at most its largest value `M` under the premises, proved first
/// (a `fix` node of `M - f >= 0`), and `M1 M2 - f1 f2 = (M1 - f1) f2 + M1 (M2 - f2)`; what is left, the
/// terms of one factor against the rest of the number, is linear.
std::shared_ptr<const CaseTreeC> constantLeaf(const Ctx& cx, const Dec& dec) {
  constexpr __int128 kMax = static_cast<__int128>(1) << 62;
  if (!cx.A.ts.empty() ||
      std::none_of(cx.B.ts.begin(), cx.B.ts.end(), [](const auto& t) { return t.second.size() > 1; }) ||
      std::any_of(cx.B.ts.begin(), cx.B.ts.end(), [](const auto& t) {
        return std::any_of(t.second.begin(), t.second.end(), [](const Lin& f) { return !f.alts.empty() || f.fn != Lin::Max; });
      }))
    return nullptr;
  Dec d2 = dec;
  std::vector<std::shared_ptr<CaseTreeC>> chain;
  __int128 left = static_cast<__int128>(cx.A.k) - cx.w - cx.B.k;
  Poly line;  // the terms of one factor
  struct Prod {
    __int128 q;
    std::vector<Lin> fs, gap;  // the factors, `M - f` for each
    std::vector<__int128> top;
  };
  std::vector<Prod> prods;
  for (const auto& [q, fs] : cx.B.ts) {
    bool zero = q == 0;
    for (const Lin& f : fs) {
      const bool* s = lookup(dec, f);
      if (!s) return nullptr;
      zero = zero || !*s;
    }
    if (zero) continue;
    if (fs.size() == 1) {
      line = add(line, linPoly(fs[0]), static_cast<__int128>(q));
      continue;
    }
    Prod p{static_cast<__int128>(q), fs, {}, {}};
    __int128 v = p.q;
    for (const Lin& f : fs) {
      const std::optional<std::int64_t> u = supOf(cx.P, f);
      if (!u) return nullptr;
      const std::int64_t m = std::max<std::int64_t>(0, *u);
      Lin g = negLin(f);
      if (__builtin_add_overflow(g.c, m, &g.c)) return nullptr;
      if (!lookup(d2, g)) {
        std::shared_ptr<CaseTreeC> t = fixSign(cx, d2, g, true);
        if (!t) return nullptr;
        chain.push_back(t);
        d2.insert(d2.begin(), {g, true});
      }
      p.gap.push_back(g);
      p.top.push_back(m);
      if (m != 0 && v > kMax / m) return nullptr;
      v *= m;
    }
    left -= v;
    prods.push_back(std::move(p));
  }
  if (left < 0) return nullptr;
  const std::optional<Lin> rest = polyLin(add(constant(left), line, -1));
  if (!rest) return nullptr;
  const std::optional<LinCert> lc = linCert(cx, d2, *rest);
  if (!lc) return nullptr;
  auto t = std::make_shared<CaseTreeC>();
  t->kind = CaseTreeC::Leaf;
  t->n = lc->n;
  t->r = lc->r;
  t->cs = lc->cs;
  Poly lhs = constant((static_cast<__int128>(cx.A.k) - cx.w - cx.B.k) * lc->n + lc->r);
  lhs = add(lhs, line, -static_cast<__int128>(lc->n));
  for (const Prod& p : prods) {
    __int128 c = p.q * static_cast<__int128>(lc->n);
    Poly whole = constant(c);
    for (const Lin& f : p.fs) whole = mul(whole, linPoly(f));
    lhs = add(lhs, whole, -1);
    for (std::size_t i = 0; i < p.fs.size() && c != 0; ++i) {
      if (c > kMax) return nullptr;  // (the weights are 64 bits)
      std::vector<std::size_t> idx;
      for (std::size_t j = i; j < p.fs.size(); ++j) {
        const auto at = posFact(d2, j == i ? p.gap[j] : p.fs[j]);
        if (!at) return nullptr;
        idx.push_back(cx.P.size() + *at);
      }
      t->cs.push_back({static_cast<std::uint64_t>(c), idx});
      c *= p.top[i];
    }
  }
  if (lhs != combination(caseFacts(cx, d2), t->cs)) return nullptr;
  std::shared_ptr<const CaseTreeC> r = t;
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    (*it)->pos = r;
    r = *it;
  }
  return r;
}

/// A leaf with every term of `A` telescoped, else with the needed ones only: with large
/// coefficients the solver finds no small weights for terms that the comparison does not need
/// (`2000 <= 2000 + max(0, 3520528500 (n - k)) + ...`, TPDB `CPU2006_analyse_other`).
std::shared_ptr<const CaseTreeC> leaf(Ctx& cx, const Dec& dec) {
  if (auto t = constantLeaf(cx, dec)) return t;
  if (auto t = leafWith(cx, dec, false)) return t;
  const std::string why = cx.why;
  const std::optional<Lin> rest = cx.rest;
  if (auto t = leafWith(cx, dec, true)) return t;
  // last, products of three factors or more: also any one premise times the signs (`n g^2 = g^3`
  // from `n = g`; `i g^2 <= (m - 1) g^2` from `i < m`)
  std::size_t deg = 0;
  for (const PPotC* p : {&cx.A, &cx.B})
    for (const auto& [q, fs] : p->ts) deg = std::max(deg, fs.size());
  if (deg >= 3) {
    gPremProducts = true;
    auto t = leafWith(cx, dec, false);
    gPremProducts = false;
    if (t) return t;
  }
  cx.why = why, cx.rest = rest;
  return nullptr;
}

/// The premises and signs of a case rounded over the integers: `g p' + c <= 0`, `g` the gcd of the
/// coefficients, gives `p' + ceil(c / g) <= 0`, as facts `e >= 0` (those that differ).
std::vector<Lin> rounded(const Ctx& cx, const Dec& dec) {
  std::vector<Lin> out;
  Assn q0 = casePremises(cx, dec);
  q0.resize(cx.P.size() + dec.size() + quotVars().size());  // (no atom: these become signs of the case)
  // variables of known value first (`x - c <= 0` and `c - x <= 0`), put into the other premises
  std::vector<std::pair<std::size_t, std::int64_t>> sv, lv;  // index, value
  auto single = [](const Lin& p, bool& prog, std::size_t& i, std::int64_t& a) {
    int n = 0;
    for (std::size_t k = 0; k < p.sv.size(); ++k)
      if (p.sv[k]) ++n, prog = true, i = k, a = p.sv[k];
    for (std::size_t k = 0; k < p.lv.size(); ++k)
      if (p.lv[k]) ++n, prog = false, i = k, a = p.lv[k];
    return n == 1 && (a == 1 || a == -1);
  };
  for (const Lin& p : q0)
    for (const Lin& o : q0)
      if (sameLin(o, negLin(p))) {
        bool prog = false;
        std::size_t i = 0;
        std::int64_t a = 0;
        if (single(p, prog, i, a)) (prog ? sv : lv).push_back({i, -p.c * a});  // a x + c = 0
      }
  Assn q;
  for (Lin p : q0) {
    for (const auto& [i, v] : sv)
      if (i < p.sv.size() && p.sv[i]) p.c += p.sv[i] * v, p.sv[i] = 0;
    for (const auto& [i, v] : lv)
      if (i < p.lv.size() && p.lv[i]) p.c += p.lv[i] * v, p.lv[i] = 0;
    q.push_back(p);
  }
  for (const Lin& p : q) {
    std::int64_t g = 0;
    for (std::int64_t v : p.sv) g = std::gcd(g, v < 0 ? -v : v);
    for (std::int64_t v : p.lv) g = std::gcd(g, v < 0 ? -v : v);
    if (g <= 1 || p.c % g == 0) continue;
    Lin q{p.sv, p.lv, 0};
    for (auto& v : q.sv) v /= g;
    for (auto& v : q.lv) v /= g;
    q.c = p.c >= 0 ? (p.c + g - 1) / g : -((-p.c) / g);  // ceil(c / g)
    out.push_back(negLin(q));
  }
  return out;
}

/// A leaf, retried with the rounded facts of the case proved first (`fix` nodes).
std::shared_ptr<const CaseTreeC> leafRounded(Ctx& cx, const Dec& dec) {
  if (auto t = leaf(cx, dec)) return t;
  if (cx.why != "a case without a certificate") return nullptr;
  std::vector<std::shared_ptr<CaseTreeC>> chain;
  Dec d2 = dec;
  std::vector<Lin> cands = rounded(cx, dec);
  // a linear rest `g e + c` with g > 1: `e + floor(c / g) >= 0` proved first, by a rounding of its own
  // (`2 mid - 2 low >= 0` from `2 mid - low - up + 1 >= 0` and `up - low >= 0`: `mid - low >= 0`)
  if (cx.rest && cx.rest->sv.size() <= gFnVar0) {
    std::int64_t g = 0;
    for (std::int64_t v : cx.rest->sv) g = std::gcd(g, v < 0 ? -v : v);
    for (std::int64_t v : cx.rest->lv) g = std::gcd(g, v < 0 ? -v : v);
    if (g > 1) {
      Lin e{cx.rest->sv, cx.rest->lv, 0};
      for (auto& v : e.sv) v /= g;
      for (auto& v : e.lv) v /= g;
      const std::int64_t c = cx.rest->c;
      e.c = c >= 0 ? c / g : -((-c + g - 1) / g);  // floor(c / g)
      cands.push_back(e);
    }
  }
  for (const Lin& e : cands) {
    if (lookup(d2, e)) continue;
    std::shared_ptr<CaseTreeC> f = fixSign(cx, d2, e, true);
    if (!f) continue;
    chain.push_back(f);
    d2.insert(d2.begin(), {e, true});
  }
  if (chain.empty()) return nullptr;
  std::shared_ptr<const CaseTreeC> t = leaf(cx, d2);
  if (!t) return nullptr;
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    (*it)->pos = t;
    t = *it;
  }
  return t;
}

std::shared_ptr<const CaseTreeC> build(Ctx& cx, const Dec& dec, const std::vector<Lin>& order, std::size_t i) {
  while (i < order.size() && lookup(dec, order[i])) ++i;
  if (i == order.size()) {
    if (++cx.leaves > (gMoreCases ? 4 : 1) * kMaxLeaves) return cx.why = "too many cases", nullptr;
    return leafRounded(cx, dec);
  }
  const Lin& e = order[i];
  // a sign that follows from the case: no split
  for (bool s : {true, false})
    if (std::shared_ptr<CaseTreeC> t = fixSign(cx, dec, e, s)) {
      Dec d2 = dec;
      d2.insert(d2.begin(), {e, s});
      t->pos = build(cx, d2, order, i + 1);
      if (!t->pos) return nullptr;
      return t;
    }
  Dec dp = dec, dn = dec;
  dp.insert(dp.begin(), {e, true});
  dn.insert(dn.begin(), {e, false});
  auto t = std::make_shared<CaseTreeC>();
  t->kind = CaseTreeC::Split;
  t->e = e;
  t->pos = deadLeaf(cx, dp);
  if (!t->pos) t->pos = build(cx, dp, order, i + 1);
  if (!t->pos) return nullptr;
  t->neg = deadLeaf(cx, dn);
  if (!t->neg) t->neg = build(cx, dn, order, i + 1);
  if (!t->neg) return nullptr;
  return t;
}

/// The cases of a comparison, as `build` makes them, without their certificates: the signs
/// decided at each leaf that is not dead. The factors from `split` on (those of the larger
/// potential only) get a sign only when it is proved, never by cases.
bool leavesOf(Ctx& cx, const Dec& dec, const std::vector<Lin>& order, std::size_t split, std::size_t i,
              std::vector<Dec>& out) {
  while (i < order.size() && lookup(dec, order[i])) ++i;
  if (i == order.size()) {
    if (++cx.leaves > (gMoreCases ? 4 : 1) * kRefitLeaves) return cx.why = "too many cases", false;
    out.push_back(dec);
    return true;
  }
  const Lin& e = order[i];
  for (bool s : {true, false})
    if (fixSign(cx, dec, e, s)) {
      Dec d2 = dec;
      d2.insert(d2.begin(), {e, s});
      return leavesOf(cx, d2, order, split, i + 1, out);
    }
  if (i >= split) return leavesOf(cx, dec, order, split, i + 1, out);
  for (bool s : {true, false}) {
    Dec d2 = dec;
    d2.insert(d2.begin(), {e, s});
    if (!deadLeaf(cx, d2) && !leavesOf(cx, d2, order, split, i + 1, out)) return false;
  }
  return true;
}

}  // namespace

/// `base^k`, none above `2^31`, the largest that base 2 is tried with (`kLgShift`): the coefficients
/// of the comparisons' forms, whose Farkas multipliers are computed in 64 bits (at `10^18` they
/// overflowed in a dead branch, and the checker refused the certificate).
std::optional<std::int64_t> powOf(std::int64_t base, std::int64_t k) {
  std::int64_t p = 1;
  for (; k > 0; --k) {
    if (p > (std::int64_t(1) << 31) / base) return std::nullopt;
    p *= base;
  }
  return p;
}

Lin lgComb(const Lin& a, std::int64_t ka, const Lin& c, std::int64_t kc, std::int64_t k) {
  return Lin{vadd(vsmul(ka, a.sv), vsmul(kc, c.sv)), vadd(vsmul(ka, a.lv), vsmul(kc, c.lv)), ka * a.c + kc * c.c + k};
}

/// Lean `FnRule.lgDown`: `x / dx` has a logarithm at least `k` below that of `y / dy`,
/// by `2^(k-b) x <= y`, `2^k <= y`, the denominators (`2^b dy <= dx`, `2^b <= dx`, unless `b = 0` and
/// they are the same) and `2^k dy <= y` (unless `dy` is 1).
std::optional<FnRuleC> lgDown(const Assn& P, const Lin& x, const Lin& dx, const Lin& y, const Lin& dy, std::int64_t k,
                              std::int64_t b, std::int64_t base) {
  if (b < 0 || b > k) return std::nullopt;
  const std::optional<std::int64_t> top = powOf(base, k);
  if (!top) return std::nullopt;
  const std::int64_t pk = *top, pb = *powOf(base, b), pa = *powOf(base, k - b);
  const bool same = sameDen(dx, dy);
  if (b > 0 && same) return std::nullopt;
  FnRuleC g;
  g.kind = FnRuleC::LgDown, g.k = static_cast<std::uint64_t>(k), g.b = static_cast<std::uint64_t>(b);
  std::optional<Farkas> f2 = farkas(P, lgComb(y, -1, Lin{}, 0, pk));
  if (!f2) return std::nullopt;
  std::optional<Farkas> f1 = farkas(P, lgComb(x, pa, y, -1, 0));
  if (!f1) return std::nullopt;
  g.c1 = *f1, g.c2 = *f2;
  if (!(b == 0 && same)) {
    g.d1 = farkas(P, lgComb(dy, pb, dx, -1, 0));
    g.d2 = farkas(P, lgComb(dx, -1, Lin{}, 0, pb));
    if (!g.d1 || !g.d2) return std::nullopt;
  }
  if (!isOne(dy)) {
    g.cy = farkas(P, lgComb(dy, pk, y, -1, 0));
    if (!g.cy) return std::nullopt;
  }
  return g;
}

/// Lean `FnRule.lgUp`: `x / dx` has a logarithm at most `k` above that of `y / dy`, by
/// `x <= 2^k y` and `dy <= dx` (unless they are the same).
std::optional<FnRuleC> lgUp(const Assn& P, const Lin& x, const Lin& dx, const Lin& y, const Lin& dy, std::int64_t k,
                            std::int64_t base) {
  const std::optional<std::int64_t> pk = powOf(base, k);
  if (!pk) return std::nullopt;
  FnRuleC g;
  g.kind = FnRuleC::LgUp, g.k = static_cast<std::uint64_t>(k);
  std::optional<Farkas> f1 = farkas(P, lgComb(x, 1, y, -*pk, 0));
  if (!f1) return std::nullopt;
  g.c1 = *f1;
  if (!sameDen(dx, dy)) {
    g.d1 = farkas(P, lgComb(dy, 1, dx, -1, 0));
    if (!g.d1) return std::nullopt;
  }
  return g;
}

PPotC toPP(const std::vector<Lin>& mults, const Pot& A) {
  PPotC r;
  r.k = A.k;
  for (const Lin& e : A.es) r.ts.push_back({1, {e}});
  auto mlin = [](const Lin& M) { return Lin{{}, M.lv, M.c}; };
  for (std::size_t i = 0; i < mults.size() && i < A.hi.size(); ++i) {
    const Lin M = mlin(mults[i]);
    r.ts.push_back({A.hi[i].k, {M}});
    for (const Lin& e : A.hi[i].es) r.ts.push_back({1, {M, e}});
  }
  for (const MonoPotC& m : A.mo) {
    std::vector<Lin> fs;
    for (std::size_t i : m.ms) fs.push_back(i < mults.size() ? mlin(mults[i]) : Lin{{}, {}, 0});
    r.ts.push_back({m.pk, fs});
    for (const Lin& e : m.pes) {
      std::vector<Lin> g = fs;
      g.push_back(e);
      r.ts.push_back({1, g});
    }
  }
  for (const auto& t : termsOf(A)) r.ts.push_back(t);
  // the terms of coefficient 0 left out, as Lean's `toPP` does
  r.ts.erase(std::remove_if(r.ts.begin(), r.ts.end(), [](const auto& t) { return t.first == 0; }), r.ts.end());
  return r;
}

Pot flatten(const std::vector<Lin>& mults, const Pot& A) {
  Pot r(A.k, A.es);
  r.ex = A.ex, r.lg = A.lg;
  Pot h = A;
  h.k = 0;
  h.es.clear();
  h.ex.clear(), h.lg.clear();
  for (const auto& t : toPP(mults, h).ts) r.po.push_back(t);
  return r;
}

/// The least integer `k` with `p |- e <= k`, for `e` over program and logical variables
/// (the logical variables numbered after the program variables); none if `e` has no largest value.
std::optional<std::int64_t> supOf(const Assn& p, const Lin& e) {
  if (e.fn != Lin::Max) {  // a power or a logarithm, at the largest value of its form
    const std::optional<std::int64_t> u = supOf(p, Lin{e.sv, e.lv, e.c});
    if (!u) return std::nullopt;
    if (e.fn == Lin::Pow) {
      const auto v = powOf(e.base, std::max<std::int64_t>(0, *u));
      return v && *v <= 1000000 ? v : std::nullopt;
    }
    std::int64_t k = 0;
    for (auto v = powOf(e.base, 1); v && *v <= *u; v = powOf(e.base, k + 1)) ++k;
    return powOf(e.base, k + 1) ? std::optional<std::int64_t>(k) : std::nullopt;
  }
  if (!e.alts.empty()) {  // a maximum: the largest of its forms' largest values
    std::optional<std::int64_t> top;
    for (const Lin& f : formsOf(e)) {
      const std::optional<std::int64_t> u = supOf(p, f);
      if (!u) return std::nullopt;
      top = top ? std::max(*top, *u) : *u;
    }
    return top;
  }
  std::size_t n = e.sv.size();
  for (const Lin& c : p) n = std::max(n, c.sv.size());
  auto flat = [&](const Lin& l) {
    Vec v = l.sv;
    v.resize(n, 0);
    v.insert(v.end(), l.lv.begin(), l.lv.end());
    return v;
  };
  Assn q;
  for (const Lin& c : p) q.push_back(Lin{flat(c), {}, c.c});
  return upperBound(q, PExp{flat(e), e.c});
}

std::shared_ptr<const CaseTreeC> withPremises(const std::shared_ptr<const CaseTreeC>& t, const Assn& from,
                                              const Assn& to, std::uint64_t more) {
  if (!t || to.size() < from.size()) return nullptr;
  std::vector<std::size_t> at;
  for (const Lin& p : from) {
    const auto it = std::find_if(to.begin(), to.end(), [&](const Lin& o) { return sameLin(o, p); });
    if (it == to.end()) return nullptr;
    at.push_back(static_cast<std::size_t>(it - to.begin()));
  }
  std::function<std::shared_ptr<const CaseTreeC>(const CaseTreeC&)> again =
      [&](const CaseTreeC& o) -> std::shared_ptr<const CaseTreeC> {
    auto r = std::make_shared<CaseTreeC>(o);
    // (the rules' proofs: a weight per premise)
    auto moved = [&](Farkas& f) {
      std::vector<std::uint64_t> lam(to.size(), 0);
      for (std::size_t i = 0; i < f.lam.size() && i < at.size(); ++i) lam[at[i]] += f.lam[i];
      f.lam = std::move(lam);
    };
    for (FnRuleC& g : r->rules) {
      moved(g.c1), moved(g.c2);
      for (auto* f : {&g.d1, &g.d2, &g.cy})
        if (*f) moved(**f);
    }
    // (the signs, the atoms' facts and the quotients' come after the premises)
    for (auto& [c, idx] : r->cs)
      for (std::size_t& i : idx) i = i < at.size() ? at[i] : i + (to.size() - from.size());
    if (o.kind == CaseTreeC::Leaf && more != 0) {
      std::uint64_t c = 0;
      if (!o.big.empty() || __builtin_mul_overflow(o.n, more, &c)) return nullptr;
      r->cs.push_back({c, {}});
    }
    for (auto* side : {&r->pos, &r->neg})
      if (*side && !(*side = again(**side))) return nullptr;
    return r;
  };
  return again(*t);
}

static std::shared_ptr<const CaseTreeC> proofOf(const Assn& prem, std::uint64_t w, const PPotC& B, const PPotC& A,
                                                std::string* why) {
  const FnVarScope fnVars(fnVar0(prem, B, A));
  Ctx cx{prem, w, B, A, {}, {}, {}, {}, 0, {}, {}};
  setAtoms(cx);
  // the factors to decide: those of `B` (for its value), then those of `A` (for the telescoping)
  std::vector<Lin> order;
  auto addOrder = [&](const Lin& e) {
    for (const Lin& o : order)
      if (sameLin(o, e)) return;
    order.push_back(e);
  };
  for (const auto& t : B.ts)
    for (const Lin& f : t.second) addSigns(f, addOrder);
  for (const auto& t : A.ts)
    for (const Lin& f : t.second) addSigns(f, addOrder);
  addNumerators(order);
  std::shared_ptr<const CaseTreeC> t = build(cx, {}, order, 0);
  if (t && !cx.rules.empty()) {
    auto root = std::make_shared<CaseTreeC>(*t);
    root->rules = cx.rules;
    t = root;
  }
  if (!t && why) *why = cx.why;
  // `CROSSCHECK_POLY_DEBUG=1`: what a failed comparison was made of
  if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); !t && d && *d == '1') {
    auto show = [](const Lin& e) {
      std::string o = "[";
      for (std::size_t i = 0; i < e.sv.size(); ++i)
        if (e.sv[i]) o += std::to_string(e.sv[i]) + "*x" + std::to_string(i) + " ";
      for (std::size_t i = 0; i < e.lv.size(); ++i)
        if (e.lv[i]) o += std::to_string(e.lv[i]) + "*g" + std::to_string(i) + " ";
      return o + std::to_string(e.c) + "]";
    };
    std::fprintf(stderr, "POLYFAIL %s: w=%llu, %zu premises, %zu factors, %zu leaves\n", cx.why.c_str(),
                 (unsigned long long)w, prem.size(), order.size(), cx.leaves);
    for (const Lin& p : prem) std::fprintf(stderr, "  premise %s <= 0\n", show(p).c_str());
    for (const Lin& e : order) {
      const bool pos = farkas(prem, Lin{vsmul(-1, e.sv), vsmul(-1, e.lv), 1 - e.c}).has_value();  // e >= 1
      const bool neg = farkas(prem, Lin{e.sv, e.lv, e.c + 1}).has_value();                       // e <= -1
      std::fprintf(stderr, "  factor %s %s\n", show(e).c_str(), pos ? ">=1" : neg ? "<=-1" : "unknown");
    }
    for (const char* side : {"B", "A"}) {
      const PPotC& P = *side == 'B' ? B : A;
      std::fprintf(stderr, "  %s k=%llu:", side, (unsigned long long)P.k);
      for (const auto& [q, fs] : P.ts) {
        std::fprintf(stderr, " %llu", (unsigned long long)q);
        for (const Lin& f : fs) std::fprintf(stderr, "%s", show(f).c_str());
      }
      std::fprintf(stderr, "\n");
    }
  }
  return t;
}

/// The proofs searched, found or not, by all that the search reads: the same comparisons come back in every
/// attempt (1.0 of 1.35 million in two runs over TPDB). Not with cells, whose meaning is not in the key.
struct ProofC {
  std::shared_ptr<const CaseTreeC> t;
  std::string why;
};
constexpr std::size_t kProofsKept = 100000;
thread_local std::unordered_map<std::string, ProofC> gProofs;

std::shared_ptr<const CaseTreeC> polyCertificate(const Assn& prem, std::uint64_t w, const PPotC& B, const PPotC& A,
                                                 std::string* why) {
  const std::string key = [&] {
    std::string k = std::to_string(w) + (gEqProducts ? "e" : "") + (gPremProducts ? "p" : "") + (gMoreCases ? "m" : "") + (gWide ? "w" : "");
    std::function<void(const Lin&)> lin = [&](const Lin& e) {
      auto vec = [&](const Vec& v) {
        for (std::int64_t c : v) k += ' ' + std::to_string(c);
        k += ';';
      };
      vec(e.sv), vec(e.lv), k += std::to_string(e.c) + (e.fn == Lin::Max ? "" : "f" + std::to_string(int(e.fn)) + "b" + std::to_string(e.base));
      for (const Lin& f : e.alts) k += '|', lin(f);
      k += '/';
    };
    for (const Lin& e : prem) lin(e);
    for (const PPotC* p : {&B, &A}) {
      k += "P" + std::to_string(p->k);
      for (const auto& t : p->ts) {
        k += "*" + std::to_string(t.first);
        for (const Lin& f : t.second) lin(f);
      }
    }
    return k;
  }();
  const CostScope cost("proofs", [&] { return key; });
  static const bool noCache = std::getenv("CROSSCHECK_NO_PROOF_CACHE") != nullptr;
  const ArraysC* ac = currentArrays();
  const bool keep = !noCache && (!ac || ac->empty());
  if (const auto it = keep ? gProofs.find(key) : gProofs.end(); it != gProofs.end()) {
    if (!it->second.t && why) *why = it->second.why;
    return it->second.t;
  }
  ProofC p;
  p.t = proofOf(prem, w, B, A, &p.why);
  if (!p.t && why) *why = p.why;
  if (keep) {
    if (gProofs.size() >= kProofsKept) gProofs.clear();
    gProofs.emplace(key, p);
  }
  return p.t;
}

/// The conditions of a comparison (`polyConstraints`), each `= 0`, over numbered unknowns: first those of
/// the caller (`slack`, what `A - w - B` has besides its terms, then the coefficients of `B`'s terms and
/// of `A`'s), then the weights of the products, at least 0.
struct ConditionsC {
  bool ok = false;
  std::string why;
  int given = 0, weights = 0;
  std::vector<LinX> rows;
};

static bool conditionsOf(const Assn& prem, std::uint64_t w, const SymPot& B, const SymPot& A, ConditionsC& out, std::string* why) {
  // the factors, as `polyCertificate` orders them, with the potentials' coefficients left out
  PPotC pb, pa;
  for (const SymTerm& t : B.ts) pb.ts.push_back({1, t.fs});
  for (const SymTerm& t : A.ts) pa.ts.push_back({1, t.fs});
  const FnVarScope fnVars(fnVar0(prem, pb, pa));
  Ctx cx{prem, w, pb, pa, {}, {}, {}, {}, 0, {}, {}};
  setAtoms(cx);
  std::vector<Lin> order;
  auto addOrder = [&](const Lin& e) {
    for (const Lin& o : order)
      if (sameLin(o, e)) return;
    order.push_back(e);
  };
  std::size_t deg = 1;
  for (const auto* side : {&pb, &pa})
    for (const auto& t : side->ts) {
      for (const Lin& f : t.second) addSigns(f, addOrder);
      deg = std::max(deg, t.second.size());
    }
  addNumerators(order);
  out.given = 1 + static_cast<int>(B.ts.size() + A.ts.size());
  // every factor split or proved, as `polyCertificate` does (a term of `A` counts in a case only
  // if its factors are known nonnegative there)
  std::vector<Dec> leaves;
  if (!leavesOf(cx, {}, order, order.size(), 0, leaves)) {
    // (debugging, `CROSSCHECK_POLY_DEBUG=1`: the factors whose sign is open)
    if (const char* d = std::getenv("CROSSCHECK_POLY_DEBUG"); d && *d == '1') {
      std::string t;
      for (const Lin& e : order)
        if (!fixSign(cx, {}, e, true) && !fixSign(cx, {}, e, false)) t += " (" + linString(e, {}) + ")";
      std::fprintf(stderr, "OPENSIGNS %zu factors, open:%s\n", order.size(), t.c_str());
    }
    if (why) *why = cx.why;
    return false;
  }
  for (const Dec& dec : leaves) {
    // `A - w - B` in this case, a polynomial whose coefficients are linear in the unknowns: `B`
    // exact; `A`'s terms whose factors are all known nonnegative as the product of the factors
    // (the rest of `A` is at least 0: left out, as the telescoping of `polyCertificate` leaves it)
    std::map<Mono, LinX> rest;
    rest[{}].add(LinX::var(0));
    int id = 0;  // (the coefficient of the term, as a given unknown)
    for (const SymTerm& t : B.ts) {
      ++id;
      Poly p = constant(1);
      bool zeroTerm = false;
      for (const Lin& f : t.fs) {
        const FacVal sg = valueOf(cx, dec, f);
        if (sg.kind == FacVal::Open) {
          if (why) *why = "a factor of the smaller potential without a sign";
          return false;
        }
        if (sg.kind == FacVal::Zero) zeroTerm = true;
        else p = mul(p, linPoly(sg.e));
      }
      if (zeroTerm) continue;
      for (const auto& [m, c] : p) rest[m].add(LinX::var(id), -static_cast<double>(c));
    }
    for (const SymTerm& t : A.ts) {
      ++id;
      Poly p = constant(1);
      bool all = true;
      for (const Lin& f : t.fs) {
        const auto v = positiveOf(cx, dec, f);
        all = all && v;
        p = mul(p, linPoly(v ? v->e : f));
      }
      if (!all) continue;
      for (const auto& [m, c] : p) rest[m].add(LinX::var(id), static_cast<double>(c));
    }
    // `rest = sum c * product of facts`, `c >= 0`, over the premises and the signs
    const std::vector<Poly> facts = caseFacts(cx, dec);
    std::vector<std::size_t> usable;  // (all but the facts of the maxima's atoms, telescoped away)
    for (std::size_t i = 0; i < prem.size() + dec.size(); ++i) usable.push_back(i);
    for (std::size_t j = 0; j < cx.atoms.size(); ++j)
      if (cx.atoms[j].fn != Lin::Max && cx.first[j] == j)
        for (std::size_t i = 0; i < atomSize(cx.atoms[j]); ++i) usable.push_back(prem.size() + dec.size() + atomOffset(cx, j) + i);
    for (std::size_t i = prem.size() + dec.size() + atomsEnd(cx); i < facts.size(); ++i) usable.push_back(i);
    // The products: one fact times a piece of a term (a product of some of its factors known
    // nonnegative here), as the rewrite functions of Carbonneaux et al. (CAV 2017).
    std::vector<std::vector<std::size_t>> prods;
    {
      std::set<std::vector<std::size_t>> pieces{{}};
      for (const auto* side : {&B.ts, &A.ts})
        for (const SymTerm& t : *side) {
          std::vector<std::size_t> L;  // the term's factors known nonnegative, as fact indices
          for (const Lin& f : t.fs)
            if (const auto v = positiveOf(cx, dec, f)) L.push_back(v->fact);
          std::sort(L.begin(), L.end());
          // every sub-multiset of L of size at most deg - 1 (and L itself, without a fact)
          const std::size_t n = L.size();
          for (unsigned mask = 1; mask < (1u << std::min<std::size_t>(n, 12)); ++mask) {
            std::vector<std::size_t> sub;
            for (std::size_t b = 0; b < n && b < 12; ++b)
              if (mask >> b & 1) sub.push_back(L[b]);
            if (sub.size() <= deg) pieces.insert(sub);
          }
        }
      std::set<std::vector<std::size_t>> out;
      for (const auto& piece : pieces) {
        out.insert(piece);
        if (piece.size() + 1 > deg + 1) continue;
        for (const std::size_t f : usable) {
          std::vector<std::size_t> pr = piece;
          pr.push_back(f);
          std::sort(pr.begin(), pr.end());
          out.insert(std::move(pr));
        }
      }
      prods.assign(out.begin(), out.end());
    }
    for (const auto& pr : prods) {
      Poly p = constant(1);
      for (std::size_t j : pr) p = mul(p, facts[j]);
      const int c = out.given + out.weights++;
      for (const auto& [m, v] : p) rest[m].c[c] -= static_cast<double>(v);
    }
    for (auto& [m, e] : rest) out.rows.push_back(std::move(e));
  }
  return true;
}

/// Conditions found before, by what they are read from: a search expands the same comparison in many
/// programs (more terms elsewhere, other attempts), 86% of them on the test files (2027-01-01).
constexpr std::size_t kConditionsKept = 20000000;  ///< nonzeros
thread_local std::unordered_map<std::string, ConditionsC> gConditions;
thread_local std::size_t gConditionsSize = 0;

bool polyConstraints(BigLp& lp, const Assn& prem, std::uint64_t w, const SymPot& B, const SymPot& A,
                     std::string* why, double margin) {
  const ArraysC* ac = currentArrays();
  const bool keep = !ac || ac->empty();  // (cells: their meaning is not in the key)
  const std::string key = [&] {
    std::string k = std::string() + (gEqProducts ? "e" : "") + (gPremProducts ? "p" : "") + (gMoreCases ? "m" : "");
    std::function<void(const Lin&)> lin = [&](const Lin& e) {
      auto vec = [&](const Vec& v) {
        std::size_t n = v.size();
        while (n > 0 && v[n - 1] == 0) --n;
        for (std::size_t i = 0; i < n; ++i) k += ' ' + std::to_string(v[i]);
        k += ';';
      };
      vec(e.sv), vec(e.lv), k += std::to_string(e.c) + (e.fn == Lin::Max ? "" : "f" + std::to_string(int(e.fn)) + "b" + std::to_string(e.base));
      for (const Lin& f : e.alts) k += '|', lin(f);
      k += '/';
    };
    for (const Lin& e : prem) lin(e);
    for (const SymPot* p : {&B, &A}) {
      k += "P";
      for (const SymTerm& t : p->ts) {
        k += "*";
        for (const Lin& f : t.fs) lin(f);
      }
    }
    return k;
  }();
  const CostScope cost("products: comparison", [&] { return key; });
  const ConditionsC* cs = nullptr;
  ConditionsC fresh;
  if (auto it = keep ? gConditions.find(key) : gConditions.end(); it != gConditions.end()) cs = &it->second;
  else {
    fresh.ok = conditionsOf(prem, w, B, A, fresh, &fresh.why);
    if (!fresh.ok) fresh.rows.clear();
    if (keep) {
      std::size_t size = key.size() / 8;
      for (const LinX& e : fresh.rows) size += e.c.size();
      if (gConditionsSize + size > kConditionsKept) gConditions.clear(), gConditionsSize = 0;
      gConditionsSize += size;
      cs = &gConditions.emplace(key, std::move(fresh)).first->second;
    } else {
      cs = &fresh;
    }
  }
  if (!cs->ok) {
    if (why) *why = cs->why;
    return false;
  }
  std::vector<LinX> given{LinX(A.k)};
  given[0].add(B.k, -1).k -= static_cast<double>(w) + margin;
  for (const SymTerm& t : B.ts) given.push_back(t.q);
  for (const SymTerm& t : A.ts) given.push_back(t.q);
  const int first = static_cast<int>(lp.vars());
  for (int i = 0; i < cs->weights; ++i) lp.var();
  for (const LinX& row : cs->rows) {
    LinX e(row.k);
    for (const auto& [v, m] : row.c)
      if (v < cs->given) e.add(given[static_cast<std::size_t>(v)], m);
      else e.c[first + v - cs->given] += m;
    lp.eq(e);
  }
  return true;
}

}  // namespace crosscheck::cert
