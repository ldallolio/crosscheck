// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "Cert.hpp"

#include <z3++.h>

#include "SmallLp.hpp"
#include "Z3Limits.hpp"

#include <algorithm>
#include <functional>
#include <limits>
#include <memory>
#include <numeric>
#include <cstring>
#include <map>
#include <set>
#include <sstream>

namespace crosscheck::cert {

namespace {

constexpr std::size_t kMaxConstraints = 64;
/// Work charged for each query sent to Z3, besides Z3's own resource count (`charge`): the
/// building of the query.
constexpr std::uint64_t kQueryWork = 1000;
/// Entries of `SmallLp`'s tables for one unit of work (16 since 2026-12-04: with 4 the work of a
/// program was about three times its Z3 count before SmallLp, and `CPU2006_ApplyBndRobin`
/// exceeded the default `cert-budget`).
constexpr std::uint64_t kCells = 16;

/// One Z3 context per thread for the generator's queries (each query has its own solver),
/// renewed now and then so that its tables do not grow without limit; a context per query
/// dominated the generator's time (most queries are small), as in core/Solver.cpp.
/// Z3's resource count of the shared context so far (`rlimit count`, cumulative over the
/// context's queries), as last read by `charge`.
std::uint64_t& lastCount() {
  static thread_local std::uint64_t n = 0;
  return n;
}

z3::context& sharedContext() {
  static thread_local std::unique_ptr<z3::context> ctx;
  static thread_local unsigned uses = 0;
  if (!ctx || ++uses > 20000) {
    ctx.reset();
    ctx = z3limits::limitedContext();
    uses = 0;
    lastCount() = 0;
  }
  return *ctx;
}

/// Answers of the generator's queries, by query: the generator asks the same question
/// many times (tiers of candidate invariants, cases of an entry, retries). A key is the
/// exact query (premises in order, since multipliers are indexed by premise; trailing
/// zero coefficients dropped), so a cached answer is the one the query would get.
/// Cleared when it grows large, so that memory stays bounded.
/// A number appended to a key as its 8 bytes (not in decimal: writing the keys' numbers out
/// in decimal took a third of the generator's time on `statemate`). Every part of a key has a
/// fixed size or a count before it, so different queries have different keys.
void keyNum(std::string& k, std::int64_t v) {
  char b[sizeof v];
  std::memcpy(b, &v, sizeof v);
  k.append(b, sizeof v);
}
void keyVec(std::string& k, const Vec& v) {
  std::size_t n = v.size();
  while (n > 0 && v[n - 1] == 0) --n;
  keyNum(k, static_cast<std::int64_t>(n));
  for (std::size_t i = 0; i < n; ++i) keyNum(k, v[i]);
}
void keyLin(std::string& k, const Lin& e) {
  keyVec(k, e.sv);
  keyVec(k, e.lv);
  keyNum(k, e.c);
}
std::string keyOf(char kind, const Assn& p, const Lin* g, const PExp* e) {
  std::string k(1, kind);
  keyNum(k, static_cast<std::int64_t>(p.size()));
  for (const Lin& x : p) keyLin(k, x);
  k += g ? 'g' : '-';
  if (g) keyLin(k, *g);
  k += e ? 'e' : '-';
  if (e) {
    keyVec(k, e->sv);
    keyNum(k, e->c);
  }
  return k;
}
template <class T>
std::map<std::string, T>& memo() {
  static thread_local std::map<std::string, T> m;
  if (m.size() > 200000) m.clear();
  return m;
}

std::int64_t at(const Vec& v, std::size_t i) { return i < v.size() ? v[i] : 0; }

void trim(Vec& v) {
  while (!v.empty() && v.back() == 0) v.pop_back();
}

/// All variables (program: 0..; logical: offset) mentioned by a list of constraints.
std::size_t width(const Assn& p, bool logical) {
  std::size_t n = 0;
  for (const Lin& e : p) n = std::max(n, logical ? e.lv.size() : e.sv.size());
  return n;
}

z3::expr linExpr(z3::context& ctx, const Vec& v, const char* pfx) {
  z3::expr acc = ctx.real_val(0);
  for (std::size_t i = 0; i < v.size(); ++i)
    if (v[i] != 0)
      acc = acc + ctx.real_val(static_cast<int64_t>(v[i])) *
                      ctx.real_const((std::string(pfx) + std::to_string(i)).c_str());
  return acc;
}

z3::expr eval(z3::context& ctx, const Lin& e) {
  return linExpr(ctx, e.sv, "x") + linExpr(ctx, e.lv, "g") +
         ctx.real_val(static_cast<int64_t>(e.c));
}

bool rational(const z3::expr& v, std::int64_t& num, std::int64_t& den) {
  if (!v.is_numeral()) return false;
  if (v.is_int()) {
    den = 1;
    return v.is_numeral_i64(num);
  }
  return v.numerator().is_numeral_i64(num) && v.denominator().is_numeral_i64(den);
}

bool checkedMul(std::int64_t a, std::int64_t b, std::int64_t& r) {
  return !__builtin_mul_overflow(a, b, &r);
}

}  // namespace

// --- the checker's vector operations ------------------------------------------

Vec vadd(const Vec& a, const Vec& b) {
  Vec r(std::max(a.size(), b.size()), 0);
  for (std::size_t i = 0; i < r.size(); ++i) r[i] = at(a, i) + at(b, i);
  return r;
}

Vec vsmul(std::int64_t k, const Vec& a) {
  Vec r(a.size());
  for (std::size_t i = 0; i < a.size(); ++i) r[i] = k * a[i];
  return r;
}

Vec unitVec(std::size_t i) {
  Vec r(i + 1, 0);
  r[i] = 1;
  return r;
}

std::int64_t coeff(const Vec& a, std::size_t i) { return at(a, i); }

Lin toLin(const PExp& g) { return Lin{g.sv, {}, g.c}; }

Lin negLin(const PExp& g) { return Lin{vsmul(-1, g.sv), {}, 1 - g.c}; }

Lin nonnegLin(const PExp& g) { return Lin{vsmul(-1, g.sv), {}, -g.c}; }

Lin neLin(const PExp& g) { return Lin{vsmul(-1, g.sv), {}, 1 - g.c}; }

Lin neNegLin(const PExp& g) { return Lin{g.sv, {}, g.c + 1}; }

namespace {
thread_local const ArraysC* tlArrays = nullptr;
Lin substPlain(const Lin& e, std::size_t x, const PExp& a) {
  std::int64_t k = coeff(e.sv, x);
  return Lin{vadd(e.sv, vsmul(k, vadd(a.sv, vsmul(-1, unitVec(x))))), e.lv, e.c + k * a.c};
}
}  // namespace

const ArraysC* currentArrays() { return tlArrays; }
ArraysScope::ArraysScope(const ArraysC* a) : prev(tlArrays) { tlArrays = a; }
ArraysScope::~ArraysScope() { tlArrays = prev; }

Lin subst(const Lin& e, std::size_t x, const PExp& a) {
  if (tlArrays && !tlArrays->cells.empty()) return substA(*tlArrays, e, x, a);
  return substPlain(e, x, a);
}

std::vector<PExp> instX(const CallSummary& F, const std::vector<PExp>& inst) {
  std::vector<PExp> out = inst;
  for (const Lin& d : F.defs) {
    PExp r{{}, d.c};  // Lean `instLv`: the coefficients paired with the arguments
    for (std::size_t j = 0; j < d.lv.size() && j < inst.size(); ++j) {
      r.sv = vadd(vsmul(d.lv[j], inst[j].sv), r.sv);
      r.c += d.lv[j] * inst[j].c;
    }
    out.push_back(r);
  }
  return out;
}

std::vector<CellC> depCells(const ArraysC& ac, std::size_t x) {
  std::vector<CellC> out;
  for (const CellC& c : ac.cells)
    if (coeff(c.idx.sv, x) != 0 || coeff(c.den.sv, x) != 0) out.push_back(c);
  return out;
}

namespace {
// Lean `PExp.subst` and `PExp.same`.
PExp substP(const PExp& e, std::size_t x, const PExp& a) {
  std::int64_t k = coeff(e.sv, x);
  return PExp{vadd(e.sv, vsmul(k, vadd(a.sv, vsmul(-1, unitVec(x))))), e.c + k * a.c};
}
bool sameP(const PExp& a, const PExp& b) {
  for (std::int64_t v : vadd(a.sv, vsmul(-1, b.sv)))
    if (v != 0) return false;
  return a.c == b.c;
}
}  // namespace

std::optional<CellC> partnerCell(const ArraysC& ac, std::size_t x, const PExp& a, const CellC& c) {
  PExp moved = substP(c.idx, x, a);
  PExp movedD = substP(c.den, x, a);
  for (const CellC& p : ac.cells)
    if (p.arr == c.arr && p.base == c.base && sameP(moved, p.idx) && sameP(movedD, p.den)) return p;
  return std::nullopt;
}

Lin substA(const ArraysC& ac, const Lin& e, std::size_t x, const PExp& a) {
  Lin acc = e;
  for (const CellC& c : depCells(ac, x)) {
    std::int64_t k = coeff(e.sv, c.code);  // e's coefficient, read before any move
    if (k == 0) continue;
    std::optional<CellC> p = partnerCell(ac, x, a, c);
    if (!p) continue;
    acc.sv = vadd(acc.sv, vsmul(k, vadd(unitVec(p->code), vsmul(-1, unitVec(c.code)))));
  }
  return substPlain(acc, x, a);
}

bool substOk(const ArraysC& ac, const Lin& e, std::size_t x, const PExp& a) {
  for (const CellC& c : depCells(ac, x))
    if (coeff(e.sv, c.code) != 0 && !partnerCell(ac, x, a, c)) return false;
  return true;
}

bool freeA(const ArraysC& ac, const Lin& e, std::size_t x) {
  if (coeff(e.sv, x) != 0) return false;
  for (const CellC& c : depCells(ac, x))
    if (coeff(e.sv, c.code) != 0) return false;
  return true;
}

Assn eliminateA(const ArraysC& ac, const Assn& p, std::size_t x) {
  ArraysScope plain(nullptr);
  Assn q = p;
  for (const CellC& c : depCells(ac, x)) q = eliminate(q, c.code);
  return eliminate(q, x);
}

namespace {
const CellC* quotCell(const ArraysC& ac, std::size_t v) {
  for (const CellC& c : ac.cells)
    if (c.arr == kQuotArr && c.code == v) return &c;
  return nullptr;
}
// Lean `Lin.smul`, `Lin.add`, `Lin.const`, `Lin.var`, `PExp.toLin` (the checker compares the facts as written)
Lin qSmul(std::int64_t k, const Lin& e) { return Lin{vsmul(k, e.sv), vsmul(k, e.lv), k * e.c}; }
Lin qAdd(const Lin& a, const Lin& b) { return Lin{vadd(a.sv, b.sv), vadd(a.lv, b.lv), a.c + b.c}; }
Lin qConst(std::int64_t k) { return Lin{{}, {}, k}; }
Lin qVar(std::size_t v) { return Lin{unitVec(v), {}, 0}; }
Lin qLin(const PExp& e) { return Lin{e.sv, {}, e.c}; }
}  // namespace

std::optional<QuotRuleC> proveQuot(const ArraysC& ac, const Assn& P, QuotRuleC r) {
  const CellC* z = quotCell(ac, r.c);
  if (!z) return std::nullopt;
  std::vector<Lin> goals;
  switch (r.kind) {
    case QuotRuleC::NonNeg: break;
    case QuotRuleC::Le: {
      const CellC* y = quotCell(ac, r.c2);
      if (!y) return std::nullopt;
      const Lin d = qLin(y->den), e = qLin(y->idx);
      goals = {qAdd(qSmul(r.a, d), qSmul(-1, qLin(z->den))), qAdd(qAdd(qLin(z->idx), qSmul(r.k, d)), qSmul(-1, e)),
               qAdd(qSmul(r.k, d), qSmul(-1, e)), qAdd(qConst(1), qSmul(-1, d))};
      break;
    }
    case QuotRuleC::Ub: goals = {qAdd(qAdd(qLin(z->idx), qConst(1)), qSmul(-(r.k + 1), qLin(z->den)))}; break;
    case QuotRuleC::Mul: goals = {qAdd(qConst(r.a), qSmul(-1, qLin(z->den))), qSmul(-1, qLin(z->idx))}; break;
  }
  r.certs.clear();
  for (const Lin& g : goals) {
    std::optional<Farkas> f = farkas(P, g);
    if (!f) return std::nullopt;
    r.certs.push_back(*f);
  }
  return r;
}

Lin quotFactLin(const ArraysC& ac, const QuotRuleC& r) {
  switch (r.kind) {
    case QuotRuleC::NonNeg: return qSmul(-1, qVar(r.c));
    case QuotRuleC::Le: return qAdd(qAdd(qSmul(r.a, qVar(r.c)), qConst(r.k)), qSmul(-1, qVar(r.c2)));
    case QuotRuleC::Ub: return qAdd(qVar(r.c), qConst(-r.k));
    case QuotRuleC::Mul: break;
  }
  return qAdd(qSmul(r.a, qVar(r.c)), qSmul(-1, qLin(quotCell(ac, r.c)->idx)));
}

Lin slotsLin(const Lin& f, const std::vector<PExp>& sl) {
  // Lean `instLv`: the coefficients paired with the expressions, the rest dropped
  Vec sv;
  std::int64_t c = 0;
  for (std::size_t i = 0; i < f.sv.size() && i < sl.size(); ++i) {
    sv = vadd(sv, vsmul(f.sv[i], sl[i].sv));
    c += f.sv[i] * sl[i].c;
  }
  return Lin{sv, f.lv, f.c + c};
}

Lin ghost(const PExp& pot, std::size_t j, std::int64_t extra) {
  return Lin{pot.sv, vsmul(-1, unitVec(j)), pot.c + extra};
}

Lin ghostMul(const PExp& pot, std::size_t j, std::uint64_t b) {
  return Lin{vsmul(static_cast<std::int64_t>(b), pot.sv), vsmul(-1, unitVec(j)),
             static_cast<std::int64_t>(b) * pot.c};
}

Lin growEntry(const PExp& pot) { return Lin{vsmul(-1, pot.sv), {}, 1 - pot.c}; }

Lin ghostLow(const PExp& pot, std::size_t j) { return Lin{vsmul(-1, pot.sv), unitVec(j), -pot.c}; }
Lin upLo(const PExp& pot, std::size_t j, std::int64_t k) {
  return Lin{vsmul(-1, pot.sv), vsmul(-1, unitVec(j)), k - pot.c};
}
Lin upHi(const PExp& pot, std::size_t j, std::int64_t k, std::int64_t extra) {
  return Lin{pot.sv, unitVec(j), pot.c - k + extra};
}

Lin ghostGrow(const PExp& pot, std::size_t j, std::uint64_t b) {
  return Lin{vsmul(-1, pot.sv), vsmul(static_cast<std::int64_t>(b), unitVec(j)), -pot.c};
}

std::uint64_t ilog(std::uint64_t b, std::uint64_t n) {
  std::uint64_t r = 0;
  while (b > 1 && n >= b) {
    n /= b;
    ++r;
  }
  return r;
}

std::uint64_t logIters(std::uint64_t b, std::int64_t k) {
  return k <= 0 ? 0 : ilog(b, static_cast<std::uint64_t>(k)) + 1;
}

bool SB::constant() const {
  return q.empty() && std::all_of(co.begin(), co.end(), [](std::uint64_t x) { return x == 0; });
}
bool SB::operator==(const SB& o) const {
  if (c != o.c || !(q == o.q)) return false;
  for (std::size_t i = 0; i < std::max(co.size(), o.co.size()); ++i)
    if ((i < co.size() ? co[i] : 0) != (i < o.co.size() ? o.co[i] : 0)) return false;
  return true;
}
SB operator+(const SB& a, const SB& b) {
  SB r(a.c + b.c);
  r.co.resize(std::max(a.co.size(), b.co.size()), 0);
  for (std::size_t i = 0; i < a.co.size(); ++i) r.co[i] += a.co[i];
  for (std::size_t i = 0; i < b.co.size(); ++i) r.co[i] += b.co[i];
  r.q = a.q;
  r.q.insert(r.q.end(), b.q.begin(), b.q.end());
  return r;
}
SB smax(const SB& a, const SB& b) {
  SB r(std::max(a.c, b.c));
  r.co.resize(std::max(a.co.size(), b.co.size()), 0);
  for (std::size_t i = 0; i < r.co.size(); ++i)
    r.co[i] = std::max(i < a.co.size() ? a.co[i] : 0, i < b.co.size() ? b.co[i] : 0);
  // Both lists of quadratic terms, so that each is a subsequence (one copy if equal).
  r.q = a.q;
  if (!(a.q == b.q)) r.q.insert(r.q.end(), b.q.begin(), b.q.end());
  return r;
}
SB scale(std::uint64_t k, const SB& a) {
  SB r(k * a.c);
  for (std::uint64_t x : a.co) r.co.push_back(k * x);
  for (const QT& t : a.q) r.q.push_back(QT{k * t.a, t.i, t.j});
  return r;
}
bool sbLe(const SB& a, const SB& b) {
  if (a.c > b.c) return false;
  for (std::size_t i = 0; i < a.co.size(); ++i)
    if (a.co[i] > (i < b.co.size() ? b.co[i] : 0)) return false;
  std::size_t p = 0;  // Lean `qsub`: greedy subsequence
  for (const QT& t : a.q) {
    while (p < b.q.size() && !(b.q[p] == t)) ++p;
    if (p == b.q.size()) return false;
    ++p;
  }
  return true;
}
SB sbMul(const SB& a, const SB& b, bool trimB) {
  std::vector<std::uint64_t> ac = a.co, bc = b.co;
  while (!ac.empty() && ac.back() == 0) ac.pop_back();
  while (trimB && !bc.empty() && bc.back() == 0) bc.pop_back();
  SB r(a.c * b.c);
  r.co.assign(std::max(ac.size(), bc.size()), 0);
  for (std::size_t i = 0; i < bc.size(); ++i) r.co[i] += a.c * bc[i];
  for (std::size_t i = 0; i < ac.size(); ++i) r.co[i] += b.c * ac[i];
  for (std::size_t i = 0; i < ac.size(); ++i)
    for (std::size_t j = 0; j < bc.size(); ++j) r.q.push_back(QT{ac[i] * bc[j], i, j});
  return r;
}
std::uint64_t sbAt(const SB& a, const std::vector<std::uint64_t>& v) {
  std::uint64_t r = a.c;
  for (std::size_t i = 0; i < a.co.size(); ++i) r += a.co[i] * (i < v.size() ? v[i] : 0);
  for (const QT& t : a.q) r += t.a * (t.i < v.size() ? v[t.i] : 0) * (t.j < v.size() ? v[t.j] : 0);
  return r;
}
std::string sbString(const SB& a, const std::vector<std::string>& names) {
  std::string s;
  for (std::size_t i = 0; i < a.co.size(); ++i) {
    if (!a.co[i]) continue;
    std::string g = i < names.size() ? names[i] : "g" + std::to_string(i);
    s += (s.empty() ? "" : " + ") + (a.co[i] == 1 ? "" : std::to_string(a.co[i]) + "*") + "max(0," + g + ")";
  }
  for (const QT& t : a.q) {
    if (!t.a) continue;
    std::string gi = t.i < names.size() ? names[t.i] : "g" + std::to_string(t.i);
    std::string gj = t.j < names.size() ? names[t.j] : "g" + std::to_string(t.j);
    s += (s.empty() ? "" : " + ") + (t.a == 1 ? "" : std::to_string(t.a) + "*") + "max(0," + gi +
         ")*max(0," + gj + ")";
  }
  if (a.c || s.empty()) s = std::to_string(a.c) + (s.empty() ? "" : " + " + s);
  return s;
}

SB whileBound(std::int64_t k, std::uint64_t d, std::uint64_t w, const SB& wb) {
  // Lean: `(k / d).toNat` with Euclidean division; for d > 0 this is floor(k/d), then max 0.
  std::int64_t q = k >= 0 ? k / static_cast<std::int64_t>(d)
                          : -((-k + static_cast<std::int64_t>(d) - 1) / static_cast<std::int64_t>(d));
  std::uint64_t n = q > 0 ? static_cast<std::uint64_t>(q) : 0;
  return scale(n, SB(w) + wb) + SB(w);
}

std::optional<std::uint64_t> triBound(std::int64_t k, std::uint64_t d, std::uint64_t w,
                                      std::uint64_t a, std::uint64_t c) {
  // Lean `triBound2 w d a c k / 2` (the doubled value is even), with N = (k / d).toNat.
  std::int64_t q = k >= 0 ? k / static_cast<std::int64_t>(d)
                          : -((-k + static_cast<std::int64_t>(d) - 1) / static_cast<std::int64_t>(d));
  __int128 N = q > 0 ? q : 0;
  __int128 t2 = 2 * ((N + 1) * static_cast<__int128>(w) + N * static_cast<__int128>(a)) +
                static_cast<__int128>(c) * (2 * N * k - static_cast<__int128>(d) * N * (N - 1));
  if (t2 < 0 || t2 / 2 > static_cast<__int128>(std::numeric_limits<std::int64_t>::max())) return std::nullopt;
  return static_cast<std::uint64_t>(t2 / 2);
}

std::optional<std::uint64_t> upBound(std::int64_t k, std::uint64_t d, std::uint64_t w,
                                     std::uint64_t a, std::uint64_t c) {
  // Lean `upBound2 w d a c k / 2` (the doubled value is even), with N = (k / d).toNat.
  std::int64_t q = k >= 0 ? k / static_cast<std::int64_t>(d)
                          : -((-k + static_cast<std::int64_t>(d) - 1) / static_cast<std::int64_t>(d));
  __int128 N = q > 0 ? q : 0;
  __int128 t2 = 2 * ((N + 1) * static_cast<__int128>(w) + N * static_cast<__int128>(a)) +
                static_cast<__int128>(c) * (2 * N * k - static_cast<__int128>(d) * N * (N + 1));
  if (t2 < 0 || t2 / 2 > static_cast<__int128>(std::numeric_limits<std::int64_t>::max())) return std::nullopt;
  return static_cast<std::uint64_t>(t2 / 2);
}

SB whileBoundSym(std::int64_t k, const std::vector<std::uint64_t>& kl, std::uint64_t d,
                 std::uint64_t w, std::uint64_t wb) {
  auto ceilDiv = [](std::int64_t a, std::int64_t b) { return a >= 0 ? (a + b - 1) / b : -((-a) / b); };
  std::int64_t W = static_cast<std::int64_t>(w + wb), D = static_cast<std::int64_t>(d);
  SB r(w + static_cast<std::uint64_t>(std::max<std::int64_t>(0, ceilDiv(W * k, D))));
  for (std::uint64_t x : kl) r.co.push_back(static_cast<std::uint64_t>(ceilDiv(W * static_cast<std::int64_t>(x), D)));
  return r;
}

namespace {

/// `p` with every program variable but `t` eliminated (logical variables kept). A variable
/// that an equality of `p` defines (`x + r <= 0` and `-x - r <= 0`, coefficient 1) is
/// replaced by its value, which adds no constraint; the others by Fourier-Motzkin, the one
/// with the fewest combinations first, so that the cap of `eliminate` (`kMaxConstraints`)
/// is reached as late as possible.
Assn projectOnto(Assn q, std::size_t t) {
  q = normalize(q);
  for (;;) {
    std::size_t nv = 0;
    for (const Lin& l : q) nv = std::max(nv, l.sv.size());
    std::optional<std::size_t> pick;
    std::size_t pickCost = 0;
    std::optional<std::pair<std::size_t, std::size_t>> eqPick;  // (variable, row)
    for (std::size_t x = 0; x < nv && !eqPick; ++x) {
      if (x == t || !mentions(q, x)) continue;
      std::size_t np = 0, nn = 0;
      for (std::size_t i = 0; i < q.size(); ++i) {
        const std::int64_t c = at(q[i].sv, x);
        np += c > 0, nn += c < 0;
        if (c != 1) continue;
        const Lin neg{vsmul(-1, q[i].sv), vsmul(-1, q[i].lv), -q[i].c};
        for (const Lin& o : q)
          if (o.sv.size() >= 1 && normalize({o}) == normalize({neg})) { eqPick = {x, i}; break; }
        if (eqPick) break;
      }
      if (!eqPick && (!pick || np * nn < pickCost)) pick = x, pickCost = np * nn;
    }
    if (eqPick) {
      const auto [x, i] = *eqPick;
      const Lin def = q[i];  // x + r <= 0 and its negation: x = -r
      Assn out;
      for (const Lin& l : q) {
        const std::int64_t c = at(l.sv, x);
        if (c == 0) { out.push_back(l); continue; }
        // l - c * def has no x; the rows of the definition become trivial and are dropped.
        // A row whose coefficients could overflow is dropped (only weakens the projection).
        auto small = [](const Lin& z) {
          constexpr std::int64_t kLim = std::int64_t{1} << 30;
          for (std::int64_t v : z.sv) if (v > kLim || v < -kLim) return false;
          for (std::int64_t v : z.lv) if (v > kLim || v < -kLim) return false;
          return z.c <= kLim && z.c >= -kLim;
        };
        if (!small(l) || !small(def) || c > (std::int64_t{1} << 30) || c < -(std::int64_t{1} << 30)) continue;
        Lin r{vadd(l.sv, vsmul(-c, def.sv)), vadd(l.lv, vsmul(-c, def.lv)), l.c - c * def.c};
        if (x < r.sv.size()) r.sv[x] = 0;
        out.push_back(r);
      }
      q = normalize(out);
      continue;
    }
    if (!pick) return q;
    q = eliminate(q, *pick);
  }
}

}  // namespace

std::optional<std::pair<std::int64_t, std::vector<std::uint64_t>>>
symbolicUpper(const Assn& p, const PExp& e, std::size_t t, std::size_t gammas, std::size_t lo) {
  Lin up{vadd(e.sv, vsmul(-1, unitVec(t))), {}, e.c};    // e - t <= 0
  Lin down{vadd(vsmul(-1, e.sv), unitVec(t)), {}, -e.c};  // t - e <= 0
  // The best bound among the rows of `q` that mention `t` and no other program variable.
  auto bestOf = [&](const Assn& q) {
    std::optional<std::pair<std::int64_t, std::vector<std::uint64_t>>> best;
    for (const Lin& l : q) {
      std::int64_t a = coeff(l.sv, t);
      if (a <= 0) continue;
      bool other = false;
      for (std::size_t x = 0; x < l.sv.size(); ++x)
        if (x != t && l.sv[x] != 0) other = true;
      if (other) continue;
      // a*t + sum b_j g_j + c <= 0, i.e. t <= (-c - sum b_j g_j) / a, with every b_j <= 0.
      if (-l.c % a != 0) continue;
      std::vector<std::uint64_t> kl;
      bool ok = true;
      for (std::size_t g = 0; g < l.lv.size(); ++g) {
        std::int64_t b = l.lv[g];
        if (b != 0 && (g >= gammas || g < lo)) { ok = false; break; }
        if (b > 0 || (-b) % a != 0) { ok = false; break; }
        kl.push_back(static_cast<std::uint64_t>(-b / a));
      }
      if (!ok) continue;
      while (!kl.empty() && kl.back() == 0) kl.pop_back();
      if (kl.empty()) continue;  // a constant bound: upperBound finds the best one
      std::int64_t k = -l.c / a;
      // Prefer bounds with fewer symbolic terms, then smaller constants.
      auto key = [](const std::pair<std::int64_t, std::vector<std::uint64_t>>& b) {
        std::uint64_t s = 0;
        for (std::uint64_t x : b.second) s += x;
        return std::make_pair(s, b.first);
      };
      std::pair<std::int64_t, std::vector<std::uint64_t>> cand{k, kl};
      if (!best || key(cand) < key(*best)) best = cand;
    }
    return best;
  };
  Assn q = p;
  q.push_back(up);
  q.push_back(down);
  {
    std::size_t nv = 0;
    for (const Lin& l : q) nv = std::max(nv, l.sv.size());
    for (std::size_t x = 0; x < nv; ++x)
      if (x != t && mentions(q, x)) q = eliminate(q, x);
  }
  if (auto b = bestOf(q)) return b;
  // Fourier-Motzkin in the order of the variables may reach the cap of `eliminate` with many
  // facts (the parameters' logical variables and their differences): then the projection
  // that substitutes the variables defined by equalities first (`projectOnto`), each row
  // rewritten with the equalities between logical variables (`g5 = g1 - g0`) to remove its
  // positive coefficients on them (`t + g0 - g1 + 1 <= 0` becomes `t - g5 + 1 <= 0`).
  Assn r = p;
  r.push_back(up);
  r.push_back(down);
  r = projectOnto(r, t);
  Assn lvEq;  // logical rows whose negation is also a row: equalities
  for (const Lin& l : r) {
    bool prog = false;
    for (std::int64_t v : l.sv) prog = prog || v != 0;
    if (prog || l.lv.empty()) continue;
    const Assn n1 = normalize({Lin{{}, vsmul(-1, l.lv), -l.c}});
    for (const Lin& o : r)
      if (!n1.empty() && normalize({o}) == n1) { lvEq.push_back(l); break; }
  }
  Assn more;
  for (const Lin& l : r) {
    if (coeff(l.sv, t) <= 0) continue;
    for (const Lin& eq : lvEq)
      for (std::int64_t sg : {1, -1}) {
        Lin w{l.sv, vadd(l.lv, vsmul(sg, eq.lv)), l.c + sg * eq.c};
        more.push_back(w);
        for (const Lin& eq2 : lvEq)
          for (std::int64_t sg2 : {1, -1})
            more.push_back(Lin{w.sv, vadd(w.lv, vsmul(sg2, eq2.lv)), w.c + sg2 * eq2.c});
      }
  }
  r.insert(r.end(), more.begin(), more.end());
  return bestOf(r);
}

std::int64_t symbolicScale(const Assn& p, const PExp& e, std::size_t t, std::size_t gammas) {
  Assn q = p;
  q.push_back(Lin{vadd(e.sv, vsmul(-1, unitVec(t))), {}, e.c});
  q.push_back(Lin{vadd(vsmul(-1, e.sv), unitVec(t)), {}, -e.c});
  std::size_t nv = 0;
  for (const Lin& l : q) nv = std::max(nv, l.sv.size());
  for (std::size_t x = 0; x < nv; ++x)
    if (x != t && mentions(q, x)) q = eliminate(q, x);
  std::int64_t best = 0;
  for (const Lin& l : q) {
    std::int64_t a = coeff(l.sv, t);
    if (a <= 1) continue;
    bool ok = true, sym = false;
    for (std::size_t x = 0; x < l.sv.size(); ++x)
      if (x != t && l.sv[x] != 0) ok = false;
    for (std::size_t g = 0; g < l.lv.size(); ++g) {
      if (l.lv[g] != 0 && g >= gammas) ok = false;
      if (l.lv[g] > 0) ok = false;
      if (l.lv[g] < 0) sym = true;
    }
    if (ok && sym && (!best || a < best)) best = a;
  }
  return best;
}

std::vector<std::size_t> writes(const Node& n, const std::vector<std::vector<std::size_t>>& mods) {
  std::vector<std::size_t> out;
  std::function<void(const Node&)> go = [&](const Node& m) {
    switch (m.kind) {
      case Node::Assign:
      case Node::Havoc:
      case Node::HavocC: out.push_back(m.x); break;
      case Node::Seq:
      case Node::Ite:
      case Node::IteEq:
      case Node::WhileNeD:
      case Node::WhileOr:
      case Node::WhileCase: go(*m.c1); go(*m.c2); break;
      case Node::WhileCases:
        for (const CaseBody& cb : m.cases) go(*cb.body);
        break;
      case Node::While:
      case Node::WhileAnd:
      case Node::WhileLog:
      case Node::WhileGrow:
      case Node::WhileUp:
      case Node::WhileNe:
      case Node::Weaken:
      case Node::Dead: go(*m.c1); break;
      case Node::Call:
        if (m.f < mods.size()) out.insert(out.end(), mods[m.f].begin(), mods[m.f].end());
        break;
      case Node::Frame: {  // what the body writes, but the variables put back
        std::vector<std::size_t> inner = writes(*m.c1, mods);
        for (std::size_t x : inner)
          if (std::find(m.keep.begin(), m.keep.end(), x) == m.keep.end()) out.push_back(x);
        break;
      }
      case Node::Read: out.push_back(m.x); break;
      case Node::Skip:
      case Node::ArrFact:
      case Node::QuotFact:
      case Node::Assume: break;
    }
  };
  go(n);
  std::sort(out.begin(), out.end());
  out.erase(std::unique(out.begin(), out.end()), out.end());
  return out;
}

// --- reasoning -------------------------------------------------------------------

/// Adds the resources of the query just checked by `s` (Z3's `rlimit count`, the counter its
/// `rlimit` limits; deterministic for a given Z3 version) to the generator's work.
template <class S>
static void charge(S& s) {
  std::uint64_t now = z3limits::used(s);
  if (now >= lastCount()) certStats().work += now - lastCount();
  lastCount() = now;
}

/// The multipliers `lam >= 0` with the linear part of `sum lam_i p_i` equal to the one of `g`
/// (nothing: zero) that make the constant of the sum largest, or at least `target`.
static SmallLp multipliers(const Assn& p, const Vec& sv, const Vec& lv, std::optional<std::int64_t> target) {
  const std::size_t nsv = std::max(width(p, false), sv.size()), nlv = std::max(width(p, true), lv.size());
  std::vector<std::vector<std::int64_t>> A;
  std::vector<std::int64_t> b, c;
  for (const Lin& e : p) c.push_back(e.c);
  for (int part = 0; part < 2; ++part)
    for (std::size_t v = 0; v < (part == 0 ? nsv : nlv); ++v) {
      std::vector<std::int64_t> row;
      for (const Lin& e : p) row.push_back(at(part == 0 ? e.sv : e.lv, v));
      A.push_back(std::move(row));
      b.push_back(at(part == 0 ? sv : lv, v));
    }
  SmallLp r = maximize(A, b, c, target);
  certStats().work += r.cells / kCells;
  return r;
}

static bool feasibleRaw(const Assn& p) {
  // Infeasible over the rationals exactly if the premises add up to a positive constant.
  if (const SmallLp r = multipliers(p, {}, {}, 1); r.kind != SmallLp::GaveUp) return r.kind != SmallLp::Reached;
  try {
    z3::context& ctx = sharedContext();
    z3::solver s(ctx, "QF_LRA");  // limits: the context's (`limitedContext`)
    for (const Lin& e : p) s.add(eval(ctx, e) <= 0);
    bool r = z3limits::check(s) != z3::unsat;
    charge(s);
    return r;
  } catch (const z3::exception&) {
    return true;
  }
}

std::uint64_t& z3Calls() {
  static std::uint64_t n = 0;
  return n;
}

static std::optional<Farkas> farkasRawMode(const Assn& p, const Lin& g, bool rounding) {
  // Fast paths: the goal is a premise, or a trivially true constant.
  for (std::size_t i = 0; i < p.size(); ++i)
    if (p[i] == g || (p[i].c == g.c && [&] {
          Vec a = p[i].sv, b = g.sv, c = p[i].lv, d = g.lv;
          trim(a), trim(b), trim(c), trim(d);
          return a == b && c == d;
        }())) {
      Farkas f;
      f.lam.assign(p.size(), 0);
      f.lam[i] = 1;
      return f;
    }
  {
    Vec a = g.sv, b = g.lv;
    trim(a), trim(b);
    if (a.empty() && b.empty() && g.c <= 0) {
      Farkas f;
      f.lam.assign(p.size(), 0);
      return f;
    }
  }
  try {
    // Find rational lam >= 0 with  g - sum lam_i p_i  = constant < 1: the variables are
    // integers, so scaled by the common denominator mu the constant is at most mu - 1 and
    // the checker rounds (Lean `entails1`, one Chvatal-Gomory rounding: `2y >= 1` gives `y >= 1`).
    z3::context& ctx = sharedContext();
    z3::solver s(ctx, "QF_LRA");  // limits: the context's (`limitedContext`)
    std::vector<z3::expr> lam;
    for (std::size_t i = 0; i < p.size(); ++i) {
      lam.push_back(ctx.real_const(("l" + std::to_string(i)).c_str()));
      s.add(lam.back() >= 0);
    }
    std::size_t nsv = std::max(width(p, false), g.sv.size());
    std::size_t nlv = std::max(width(p, true), g.lv.size());
    for (int part = 0; part < 2; ++part)
      for (std::size_t v = 0; v < (part == 0 ? nsv : nlv); ++v) {
        z3::expr sum = ctx.real_val(0);
        for (std::size_t i = 0; i < p.size(); ++i) {
          std::int64_t c = at(part == 0 ? p[i].sv : p[i].lv, v);
          if (c != 0) sum = sum + lam[i] * ctx.real_val(static_cast<int64_t>(c));
        }
        s.add(sum == ctx.real_val(static_cast<int64_t>(at(part == 0 ? g.sv : g.lv, v))));
      }
    z3::expr q = ctx.real_val(0);
    for (std::size_t i = 0; i < p.size(); ++i)
      if (p[i].c != 0) q = q + lam[i] * ctx.real_val(static_cast<int64_t>(p[i].c));
    if (rounding)
      s.add(ctx.real_val(static_cast<int64_t>(g.c)) - q < 1);
    else
      s.add(ctx.real_val(static_cast<int64_t>(g.c)) - q <= 0);
    z3::check_result res = z3limits::check(s);
    charge(s);
    if (res != z3::sat) return std::nullopt;
    z3::model m = s.get_model();
    std::vector<std::int64_t> num(p.size()), den(p.size());
    std::int64_t l = 1;
    for (std::size_t i = 0; i < p.size(); ++i) {
      z3::expr v = m.eval(lam[i], true);
      if (!rational(v, num[i], den[i]) || den[i] <= 0 || num[i] < 0) return std::nullopt;
      std::int64_t gcd = std::gcd(l, den[i]);
      if (!checkedMul(l / gcd, den[i], l)) return std::nullopt;
    }
    Farkas f;
    f.mu = static_cast<std::uint64_t>(l);
    for (std::size_t i = 0; i < p.size(); ++i) {
      std::int64_t li;
      if (!checkedMul(num[i], l / den[i], li)) return std::nullopt;
      f.lam.push_back(static_cast<std::uint64_t>(li));
    }
    // Re-check the integer identity (the checker will too).
    for (int part = 0; part < 2; ++part)
      for (std::size_t v = 0; v < (part == 0 ? nsv : nlv); ++v) {
        __int128 sum = 0;
        for (std::size_t i = 0; i < p.size(); ++i)
          sum += static_cast<__int128>(f.lam[i]) * at(part == 0 ? p[i].sv : p[i].lv, v);
        if (sum != static_cast<__int128>(f.mu) * at(part == 0 ? g.sv : g.lv, v)) return std::nullopt;
      }
    __int128 cq = 0;
    for (std::size_t i = 0; i < p.size(); ++i) cq += static_cast<__int128>(f.lam[i]) * p[i].c;
    if (static_cast<__int128>(f.mu) * g.c - cq > static_cast<__int128>(f.mu) - 1) return std::nullopt;
    return f;
  } catch (const z3::exception&) {
    return std::nullopt;
  }
}

// The rational question first (constant <= 0: Z3 answers with vertex solutions, small
// denominators), the integer rounding only when it fails (a strict bound lets Z3 answer with
// interior points, whose denominators may overflow once scaled).
static std::optional<Farkas> farkasRaw(const Assn& p, const Lin& g) {
  if (const SmallLp r = multipliers(p, g.sv, g.lv, g.c); r.kind != SmallLp::GaveUp) {
    if (r.kind != SmallLp::Reached && r.kind != SmallLp::Optimal) return std::nullopt;
    // g.c - value / den < 1
    if (static_cast<__int128>(g.c) * r.den - r.value > r.den - 1) return std::nullopt;
    std::int64_t l = r.den;
    for (std::int64_t v : r.x) l = std::gcd(l, v);
    Farkas f;
    f.mu = static_cast<std::uint64_t>(r.den / l);
    for (std::int64_t v : r.x) f.lam.push_back(static_cast<std::uint64_t>(v / l));
    return f;
  }
  if (std::optional<Farkas> f = farkasRawMode(p, g, false)) return f;
  return farkasRawMode(p, g, true);
}

static std::optional<std::int64_t> upperBoundRaw(const Assn& p, const PExp& e);

CertStats& certStats() {
  static thread_local CertStats st;
  return st;
}

/// Past the limit, a query that is not in the cache gets the answer "not proved" without
/// Z3 (and that answer is not cached); `spent` records it.
static bool overBudget() {
  CertStats& st = certStats();
  if (st.limit == 0 || st.work < st.limit) return false;
  st.spent = true;
  return true;
}

bool feasible(const Assn& p) {
  auto& m = memo<bool>();
  std::string k = keyOf('F', p, nullptr, nullptr);
  ++certStats().queries;
  if (auto it = m.find(k); it != m.end()) return it->second;
  if (overBudget()) return true;  // unknown counts as yes
  ++z3Calls();
  certStats().work += kQueryWork;
  bool r = feasibleRaw(p);
  memo<bool>().emplace(std::move(k), r);
  return r;
}

std::optional<Farkas> farkas(const Assn& p, const Lin& g) {
  auto& m = memo<std::optional<Farkas>>();
  std::string k = keyOf('K', p, &g, nullptr);
  ++certStats().queries;
  if (auto it = m.find(k); it != m.end()) return it->second;
  if (overBudget()) return std::nullopt;
  ++z3Calls();
  certStats().work += kQueryWork;
  std::optional<Farkas> r = farkasRaw(p, g);
  memo<std::optional<Farkas>>().emplace(std::move(k), r);
  return r;
}

std::optional<std::int64_t> upperBound(const Assn& p, const PExp& e) {
  auto& m = memo<std::optional<std::int64_t>>();
  std::string k = keyOf('U', p, nullptr, &e);
  ++certStats().queries;
  if (auto it = m.find(k); it != m.end()) return it->second;
  if (overBudget()) return std::nullopt;
  ++z3Calls();
  certStats().work += kQueryWork;
  std::optional<std::int64_t> r = upperBoundRaw(p, e);
  memo<std::optional<std::int64_t>>().emplace(std::move(k), r);
  return r;
}

std::optional<std::vector<Farkas>> farkasAll(const Assn& p, const Assn& goals) {
  std::vector<Farkas> out;
  for (const Lin& g : goals) {
    std::optional<Farkas> f = farkas(p, g);
    if (!f) return std::nullopt;
    out.push_back(*f);
  }
  return out;
}

static std::optional<std::int64_t> upperBoundRaw(const Assn& p, const PExp& e) {
  // (no largest value: none if the premises contradict each other, and none without a limit)
  if (const SmallLp r = multipliers(p, e.sv, {}, std::nullopt); r.kind != SmallLp::GaveUp) {
    if (r.kind != SmallLp::Optimal) return std::nullopt;
    const __int128 num = -static_cast<__int128>(r.value) + static_cast<__int128>(e.c) * r.den;
    __int128 k = num / r.den;
    if (num % r.den != 0 && num > 0) ++k;  // ceiling
    if (k < std::numeric_limits<std::int64_t>::min() || k > std::numeric_limits<std::int64_t>::max()) return std::nullopt;
    return static_cast<std::int64_t>(k);
  }
  try {
    z3::context& ctx = sharedContext();
    z3::optimize o(ctx);
    z3::params prm(ctx);
    z3limits::apply(prm);
    o.set(prm);
    for (const Lin& c : p) o.add(eval(ctx, c) <= 0);
    z3::expr t = linExpr(ctx, e.sv, "x") + ctx.real_val(static_cast<int64_t>(e.c));
    z3::optimize::handle h = o.maximize(t);
    z3::check_result res = z3limits::check(o);
    charge(o);
    if (res != z3::sat) return std::nullopt;
    z3::expr v = o.upper(h);
    std::int64_t num, den;
    if (!rational(v, num, den) || den <= 0) return std::nullopt;
    std::int64_t k = num / den;
    if (num % den != 0 && num > 0) ++k;  // ceiling
    return k;
  } catch (const z3::exception&) {
    return std::nullopt;
  }
}

Assn normalize(const Assn& p) {
  Assn out;
  for (Lin e : p) {
    trim(e.sv), trim(e.lv);
    std::int64_t g = 0;
    for (std::int64_t c : e.sv) g = std::gcd(g, c < 0 ? -c : c);
    for (std::int64_t c : e.lv) g = std::gcd(g, c < 0 ? -c : c);
    if (g == 0) {
      if (e.c <= 0) continue;  // trivially true
      out = {Lin{{}, {}, 1}};  // contradiction
      return out;
    }
    // Divide by the gcd only when the constant is divisible too: `normalize` keeps the
    // constraint's meaning over the rationals (assertions are compared syntactically by the
    // checker); the integer rounding is `tightened`, which the checker's Farkas test
    // justifies (Lean `entails1`, constant at most mu - 1).
    if (g > 1 && e.c % g == 0) {
      for (auto& c : e.sv) c /= g;
      for (auto& c : e.lv) c /= g;
      e.c /= g;
    }
    if (std::find(out.begin(), out.end(), e) == out.end()) out.push_back(e);
  }
  return out;
}

std::optional<Lin> tightened(const Lin& e0) {
  Lin e = e0;
  trim(e.sv), trim(e.lv);
  std::int64_t g = 0;
  for (std::int64_t c : e.sv) g = std::gcd(g, c < 0 ? -c : c);
  for (std::int64_t c : e.lv) g = std::gcd(g, c < 0 ? -c : c);
  if (g <= 1 || e.c % g == 0) return std::nullopt;
  for (auto& c : e.sv) c /= g;
  for (auto& c : e.lv) c /= g;
  e.c = e.c / g + (e.c > 0 ? 1 : 0);  // ceil(c / g)
  return e;
}

bool mentions(const Assn& p, std::size_t x) {
  for (const Lin& e : p)
    if (at(e.sv, x) != 0) return true;
  return false;
}

Assn eliminate(const Assn& p, std::size_t x) {
  // with arrays, the cells whose index mentions `x` are forgotten with it
  if (tlArrays && !depCells(*tlArrays, x).empty()) return eliminateA(*tlArrays, p, x);
  return eliminatePlain(p, x);
}

Assn eliminatePlain(const Assn& p, std::size_t x) {
  Assn keep, pos, neg;
  for (const Lin& e : p) {
    std::int64_t c = at(e.sv, x);
    (c > 0 ? pos : c < 0 ? neg : keep).push_back(e);
  }
  // cb * a + ca * b, dropped if a product or a sum overflows (dropping only weakens).
  auto combine = [](std::int64_t ka, const Vec& va, std::int64_t kb, const Vec& vb, Vec& out) {
    out.assign(std::max(va.size(), vb.size()), 0);
    for (std::size_t i = 0; i < out.size(); ++i) {
      std::int64_t p, q;
      if (__builtin_mul_overflow(ka, at(va, i), &p) || __builtin_mul_overflow(kb, at(vb, i), &q) ||
          __builtin_add_overflow(p, q, &out[i]))
        return false;
    }
    return true;
  };
  for (const Lin& a : pos)
    for (const Lin& b : neg) {
      std::int64_t ca = at(a.sv, x), cb = -at(b.sv, x);
      Lin r;
      std::int64_t p, q;
      if (!combine(cb, a.sv, ca, b.sv, r.sv) || !combine(cb, a.lv, ca, b.lv, r.lv) ||
          __builtin_mul_overflow(cb, a.c, &p) || __builtin_mul_overflow(ca, b.c, &q) ||
          __builtin_add_overflow(p, q, &r.c))
        continue;
      if (x < r.sv.size()) r.sv[x] = 0;
      keep.push_back(r);
    }
  keep = normalize(keep);
  if (keep.size() > kMaxConstraints) keep.resize(kMaxConstraints);
  return keep;
}

// --- JSON --------------------------------------------------------------------------

namespace {

std::string vec(const Vec& v) {
  std::string s = "[";
  for (std::size_t i = 0; i < v.size(); ++i) s += (i ? "," : "") + std::to_string(v[i]);
  return s + "]";
}
std::string uvec(const std::vector<std::uint64_t>& v) {
  std::string s = "[";
  for (std::size_t i = 0; i < v.size(); ++i) s += (i ? "," : "") + std::to_string(v[i]);
  return s + "]";
}
std::string pexp(const PExp& e) { return "{\"sv\":" + vec(e.sv) + ",\"c\":" + std::to_string(e.c) + "}"; }
std::string lin(const Lin& e) {
  return "{\"sv\":" + vec(e.sv) + ",\"lv\":" + vec(e.lv) + ",\"c\":" + std::to_string(e.c) + "}";
}
std::string assn(const Assn& a) {
  std::string s = "[";
  for (std::size_t i = 0; i < a.size(); ++i) s += (i ? "," : "") + lin(a[i]);
  return s + "]";
}
std::string fk(const Farkas& f) { return "{\"mu\":" + std::to_string(f.mu) + ",\"lam\":" + uvec(f.lam) + "}"; }
std::string fks(const std::vector<Farkas>& v) {
  std::string s = "[";
  for (std::size_t i = 0; i < v.size(); ++i) s += (i ? "," : "") + fk(v[i]);
  return s + "]";
}
std::string str(const std::string& t) {
  std::string s = "\"";
  for (char c : t) {
    if (c == '"' || c == '\\') s += '\\';
    if (static_cast<unsigned char>(c) < 0x20) continue;
    s += c;
  }
  return s + "\"";
}
std::string u(std::uint64_t n) { return std::to_string(n); }
std::string sb(const SB& b) {
  if (b.constant()) return u(b.c);
  std::vector<std::uint64_t> co = b.co;
  while (!co.empty() && co.back() == 0) co.pop_back();
  std::string q;
  for (const QT& t : b.q) q += (q.empty() ? "" : ",") + ("[" + u(t.a) + "," + u(t.i) + "," + u(t.j) + "]");
  return "{\"c\":" + u(b.c) + ",\"co\":" + uvec(co) + (b.q.empty() ? "" : ",\"q\":[" + q + "]") + "}";
}
std::string klField(const std::vector<std::uint64_t>& kl) {
  bool any = std::any_of(kl.begin(), kl.end(), [](std::uint64_t x) { return x != 0; });
  return any ? ",\"kl\":" + uvec(kl) : "";
}

std::string node(const Node& n);

// --- loops with cases (Lean `whileP`) ------------------------------------------------
// The four special loop nodes (`whileNe`, `whileNeD`, `whileOr`, `whileCase`) are written as
// the one general node `whileP`. Every certificate it needs is computed here, by the same
// prover; if one cannot be proved, the old node is written instead. The lists the checker
// compares by position (`testLins`, `failNegs`, `dispPaths`) are built in the checker's order.

/// An atom of a loop test: `e <= 0`, or `e != 0` (`ne`).
struct Atom {
  bool ne = false;
  PExp e;
};
using Test = std::vector<std::vector<Atom>>;

Assn cat(const Assn& a, const Assn& b) {
  Assn r = a;
  r.insert(r.end(), b.begin(), b.end());
  return r;
}

/// Lean `conjLins`: one linear alternative of each atom, in the checker's order.
std::vector<Assn> conjLins(const std::vector<Atom>& as, std::size_t i = 0) {
  if (i == as.size()) return {Assn{}};
  const std::vector<Assn> rest = conjLins(as, i + 1);
  std::vector<Assn> mine;
  if (as[i].ne) mine = {{neLin(as[i].e)}, {neNegLin(as[i].e)}};
  else mine = {{toLin(as[i].e)}};
  std::vector<Assn> out;
  for (const Assn& l : mine)
    for (const Assn& r : rest) out.push_back(cat(l, r));
  return out;
}

/// Lean `testLins`.
std::vector<Assn> testLins(const Test& t) {
  std::vector<Assn> out;
  for (const auto& as : t)
    for (Assn& l : conjLins(as)) out.push_back(std::move(l));
  return out;
}

/// Lean `failNegs`: one failing atom per conjunction.
std::vector<Assn> failNegs(const Test& t, std::size_t i = 0) {
  if (i == t.size()) return {Assn{}};
  const std::vector<Assn> rest = failNegs(t, i + 1);
  std::vector<Assn> out;
  for (const Atom& a : t[i]) {
    const Assn negs = a.ne ? Assn{toLin(a.e), nonnegLin(a.e)} : Assn{negLin(a.e)};
    for (const Assn& r : rest) out.push_back(cat(negs, r));
  }
  return out;
}

/// `ps |- g`, or `ps` contradictory (Lean `entailsOrNone`).
std::optional<Farkas> orNone(const Assn& ps, const Lin& g) {
  if (std::optional<Farkas> f = farkas(ps, g)) return f;
  return farkas(ps, Lin{{}, {}, 1});
}

/// The tree of tests of weight 0 that picks the case: a leaf (`leaf` its number) or a test
/// `g <= 0` with the two subtrees.
struct DTree {
  int leaf = -1;
  PExp g;
  std::shared_ptr<DTree> t, f;
};
std::shared_ptr<DTree> dleaf(int i) {
  auto d = std::make_shared<DTree>();
  d->leaf = i;
  return d;
}
std::shared_ptr<DTree> dsplit(const PExp& g, std::shared_ptr<DTree> t, std::shared_ptr<DTree> f) {
  auto d = std::make_shared<DTree>();
  d->g = g;
  d->t = std::move(t);
  d->f = std::move(f);
  return d;
}

/// A case of the loop: its body (an old body node, checked from `pre` to `post`), its
/// potential, and the facts `F` it is given from the test.
struct LeafSpec {
  NodeP body;
  Assn pre, post;
  PExp pot;
  Assn F;
};

/// Lean `dispPaths`: the path of each leaf, from the left.
void pathsOf(const DTree& t, const Assn& path, std::vector<Assn>& out) {
  if (t.leaf >= 0) {
    out.push_back(path);
    return;
  }
  Assn l = path, r = path;
  l.insert(l.begin(), toLin(t.g));
  r.insert(r.begin(), negLin(t.g));
  pathsOf(*t.t, l, out);
  pathsOf(*t.f, r, out);
}

std::string shapeJson(const DTree& t) {
  if (t.leaf >= 0) return "\"leaf\"";
  return "{\"split\":[" + shapeJson(*t.t) + "," + shapeJson(*t.f) + "]}";
}

std::uint64_t& whilePCount() {
  static std::uint64_t n = 0;
  return n;
}

/// The JSON of a `whileP` node, or nothing if a certificate is not found.
/// Why the last `whilePJson` failed (for the generator's message).
std::string& whilePWhy() {
  static thread_local std::string w;
  return w;
}
std::nullopt_t whilePFail(const char* why) {
  whilePWhy() = why;
  return std::nullopt;
}

std::optional<std::string> whilePJson(std::uint64_t w, const Test& test, const Assn& inv, const Assn& P,
                                      const Assn& E, std::uint64_t d, std::int64_t k,
                                      const std::vector<std::uint64_t>& kl, std::size_t j, const SB& Wb,
                                      const DTree& tree, const std::vector<LeafSpec>& leaves) {
  std::vector<Assn> paths;
  pathsOf(tree, {}, paths);
  if (paths.size() != leaves.size()) return whilePFail("internal: the tree of cases");
  const std::vector<Assn> alts = testLins(test);
  std::vector<Farkas> entryInv;
  for (const Lin& e : inv) {
    std::optional<Farkas> f = farkas(P, e);
    if (!f) return whilePFail("the invariant on entry");
    entryInv.push_back(*f);
  }
  std::string exitCerts = "[";
  const std::vector<Assn> fails = failNegs(test);
  for (std::size_t q = 0; q < E.size(); ++q) {
    std::vector<Farkas> cs;
    for (const Assn& N : fails) {
      std::optional<Farkas> f = orNone(cat(N, inv), E[q]);
      if (!f) return whilePFail("a fact after the loop");
      cs.push_back(*f);
    }
    exitCerts += (q ? "," : "") + fks(cs);
  }
  exitCerts += "]";
  Vec klv;
  for (std::uint64_t x : kl) klv.push_back(-static_cast<std::int64_t>(x));
  std::string cases = "[";
  std::vector<std::string> leafJson;
  for (std::size_t i = 0; i < leaves.size(); ++i) {
    const LeafSpec& L = leaves[i];
    const Assn base = cat(paths[i], inv);
    std::string fCerts = "[";
    for (std::size_t q = 0; q < L.F.size(); ++q) {
      std::vector<Farkas> cs;
      for (const Assn& A : alts) {
        std::optional<Farkas> f = orNone(cat(A, base), L.F[q]);
        if (!f) return whilePFail("a fact that the test gives to a case");
        cs.push_back(*f);
      }
      fCerts += (q ? "," : "") + fks(cs);
    }
    fCerts += "]";
    std::optional<Farkas> pos =
        farkas(cat(L.F, base), Lin{vsmul(-1, L.pot.sv), {}, static_cast<std::int64_t>(d) - L.pot.c});
    std::optional<Farkas> entry = orNone(cat(paths[i], P), Lin{L.pot.sv, klv, L.pot.c - k});
    if (!pos) return whilePFail("the potential of a case is not shown positive");
    if (!entry) return whilePFail("the potential of a case on entry");
    // At an end with the postcondition `Q`: the invariant, then every transition (Lean
    // `endFacts`).
    auto endCerts = [&](const Assn& Q) -> std::optional<std::vector<Farkas>> {
      std::vector<Farkas> cs;
      for (const Lin& e : inv) {
        std::optional<Farkas> f = farkas(Q, e);
        if (!f) return whilePFail("the invariant after the body of a case");
        cs.push_back(*f);
      }
      for (std::size_t q = 0; q < leaves.size(); ++q) {
        std::optional<Farkas> f = orNone(cat(paths[q], Q), ghost(leaves[q].pot, j, static_cast<std::int64_t>(d)));
        if (!f) return whilePFail("a transition between the cases does not lower the potential");
        cs.push_back(*f);
      }
      return cs;
    };
    // The body of the case from `pre` (Lean `checkEnd`): its ends, or one end around it.
    std::function<std::optional<std::string>(const Node&, const Assn&)> endJson =
        [&](const Node& n, const Assn& P) -> std::optional<std::string> {
      auto weakenJson = [&](const Assn& Pn, const SB& B, const Assn& Q, const std::string& c) -> std::optional<std::string> {
        std::vector<Farkas> pcs;
        for (const Lin& e : Pn) {
          std::optional<Farkas> f = farkas(P, e);
          if (!f) return whilePFail("the precondition of the body of a case");
          pcs.push_back(*f);
        }
        std::optional<std::vector<Farkas>> ec = endCerts(Q);
        if (!ec) return std::nullopt;
        return "{\"node\":\"weaken\",\"P\":" + assn(Pn) + ",\"preCerts\":" + fks(pcs) + ",\"B\":" + sb(B) +
               ",\"Q\":" + assn(Q) + ",\"postCerts\":" + fks(*ec) + ",\"c\":" + c + "}";
      };
      if (n.kind == Node::Weaken && n.isEnd) return weakenJson(n.pre, n.bound, n.post, node(*n.c1));
      if (n.kind == Node::Dead) {
        // code that is not reached: any postcondition, here the invariant and the transitions
        // themselves
        Assn Q = inv;
        for (const LeafSpec& Lq : leaves) Q.push_back(ghost(Lq.pot, j, static_cast<std::int64_t>(d)));
        return weakenJson(P, SB{}, Q, node(n));
      }
      if (n.kind == Node::Seq && n.c2 && hasEnds(*n.c2)) {
        std::optional<std::string> r = endJson(*n.c2, n.mid);
        if (!r) return std::nullopt;
        return "{\"node\":\"seq\",\"c1\":" + node(*n.c1) + ",\"mid\":" + assn(n.mid) + ",\"B1\":" + sb(n.b1) +
               ",\"B2\":" + sb(n.b2) + ",\"c2\":" + *r + "}";
      }
      if (n.kind == Node::Ite && hasEnds(n)) {
        Assn P1 = P, P2 = P;
        P1.insert(P1.begin(), toLin(n.a));
        P2.insert(P2.begin(), negLin(n.a));
        std::optional<std::string> r1 = endJson(*n.c1, P1);
        if (!r1) return std::nullopt;
        std::optional<std::string> r2 = endJson(*n.c2, P2);
        if (!r2) return std::nullopt;
        return "{\"node\":\"ite\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.a) + ",\"B1\":" + sb(n.b1) +
               ",\"B2\":" + sb(n.b2) + ",\"c1\":" + *r1 + ",\"c2\":" + *r2 + "}";
      }
      return whilePFail("internal: an end of a case");
    };
    Assn pre = cat(L.F, base);
    pre.insert(pre.begin(), ghost(L.pot, j, 0));
    cases += std::string(i ? "," : "") + "{\"pot\":" + pexp(L.pot) + ",\"F\":" + assn(L.F) +
             ",\"fCerts\":" + fCerts + ",\"posCert\":" + fk(*pos) + ",\"entry\":" + fk(*entry) + "}";
    if (hasEnds(*L.body)) {
      // the body was lowered from the checker's precondition of the case, so that its first
      // parts are checked from it as they are
      if (L.pre != pre) return whilePFail("internal: the precondition of a case with ends");
      std::optional<std::string> r = endJson(*L.body, pre);
      if (!r) return std::nullopt;
      leafJson.push_back(*r);
    } else {
      std::vector<Farkas> preCerts;
      for (const Lin& e : L.pre) {
        std::optional<Farkas> f = farkas(pre, e);
        if (!f) return whilePFail("the precondition of the body of a case");
        preCerts.push_back(*f);
      }
      std::optional<std::vector<Farkas>> ec = endCerts(L.post);
      if (!ec) return std::nullopt;
      leafJson.push_back("{\"node\":\"weaken\",\"P\":" + assn(L.pre) + ",\"preCerts\":" + fks(preCerts) +
                         ",\"B\":" + sb(Wb) + ",\"Q\":" + assn(L.post) + ",\"postCerts\":" + fks(*ec) +
                         ",\"c\":" + node(*L.body) + "}");
    }
  }
  cases += "]";
  std::function<std::string(const DTree&)> body = [&](const DTree& t) -> std::string {
    if (t.leaf >= 0) return leafJson[static_cast<std::size_t>(t.leaf)];
    return "{\"node\":\"ite\",\"w\":0,\"g\":" + pexp(t.g) + ",\"B1\":0,\"B2\":0,\"c1\":" + body(*t.t) +
           ",\"c2\":" + body(*t.f) + "}";
  };
  std::string tj = "[";
  for (std::size_t a = 0; a < test.size(); ++a) {
    tj += a ? ",[" : "[";
    for (std::size_t b = 0; b < test[a].size(); ++b)
      tj += std::string(b ? "," : "") + (test[a][b].ne ? "{\"ne\":" : "{\"le\":") + pexp(test[a][b].e) + "}";
    tj += "]";
  }
  tj += "]";
  ++whilePCount();
  return "{\"node\":\"whileP\",\"w\":" + u(w) + ",\"test\":" + tj + ",\"inv\":" + assn(inv) +
         ",\"cases\":" + cases + ",\"d\":" + u(d) + ",\"k\":" + std::to_string(k) + klField(kl) +
         ",\"j\":" + u(j) + ",\"entryInv\":" + fks(entryInv) + ",\"E\":" + assn(E) +
         ",\"exitCerts\":" + exitCerts + ",\"shape\":" + shapeJson(tree) + ",\"Wb\":" + sb(Wb) +
         ",\"body\":" + body(tree) + "}";
}

/// An old loop node with cases as a `whileP` node (nothing if it is not one, or a certificate
/// is missing).
std::optional<std::string> asWhileP(const Node& n) {
  auto les = [](const std::vector<PExp>& gs) {
    std::vector<Atom> as;
    for (const PExp& g : gs) as.push_back(Atom{false, g});
    return as;
  };
  auto toLins = [](const std::vector<PExp>& gs) {
    Assn r;
    for (const PExp& g : gs) r.push_back(toLin(g));
    return r;
  };
  Vec klv;
  for (std::uint64_t x : n.kl) klv.push_back(-static_cast<std::int64_t>(x));
  auto entryOf = [&](const PExp& pot) { return Lin{pot.sv, klv, pot.c - n.k}; };
  auto ghostPre = [&](const PExp& pot, const Assn& facts) {
    Assn r = cat(facts, n.inv);
    r.insert(r.begin(), ghost(pot, n.j, 0));
    return r;
  };
  Assn ghostPost{ghost(n.pot, n.j, static_cast<std::int64_t>(n.d))};
  ghostPost.insert(ghostPost.end(), n.inv.begin(), n.inv.end());
  Assn P{entryOf(n.pot)};
  P.insert(P.end(), n.inv.begin(), n.inv.end());
  switch (n.kind) {
    case Node::WhileNe: {
      std::vector<Atom> A{Atom{true, n.ne}};
      for (const Atom& a : les(n.gs)) A.push_back(a);
      Assn F{neLin(n.ne)};
      for (const Lin& l : toLins(n.gs)) F.push_back(l);
      const Assn E = n.gs.empty() ? Assn{toLin(n.ne)} : Assn{};
      return whilePJson(n.w, {A}, n.inv, P, E, n.d, n.k, n.kl, n.j, n.b1, *dleaf(0),
                        {LeafSpec{n.c1, ghostPre(n.pot, F), ghostPost, n.pot, F}});
    }
    case Node::WhileNeD: {
      std::vector<Atom> A{Atom{true, n.ne}};
      for (const Atom& a : les(n.gs)) A.push_back(a);
      Assn F1{neLin(n.ne)}, F2{neNegLin(n.ne)};
      for (const Lin& l : toLins(n.gs)) F1.push_back(l), F2.push_back(l);
      const PExp nePos{vsmul(-1, n.ne.sv), 1 - n.ne.c};
      return whilePJson(n.w, {A}, n.inv, P, {}, n.d, n.k, n.kl, n.j, n.b1,
                        *dsplit(nePos, dleaf(0), dleaf(1)),
                        {LeafSpec{n.c1, ghostPre(n.pot, F1), ghostPost, n.pot, toLins(n.gs)},
                         LeafSpec{n.c2, ghostPre(n.pot, F2), ghostPost, n.pot, F2}});
    }
    case Node::WhileOr: {
      // the inner test `gs1` (a conjunction) as a chain of tests: the first body where every
      // test of `gs1` holds, the second one where one fails
      std::vector<LeafSpec> leaves;
      const Assn pre1 = ghostPre(n.pot, toLins(n.gs)), pre2 = ghostPre(n.pot, toLins(n.gs2));
      std::function<std::shared_ptr<DTree>(std::size_t)> chain = [&](std::size_t i) -> std::shared_ptr<DTree> {
        if (i == n.gs.size()) {
          leaves.push_back(LeafSpec{n.c1, pre1, ghostPost, n.pot, {}});
          return dleaf(static_cast<int>(leaves.size()) - 1);
        }
        auto t = chain(i + 1);
        leaves.push_back(LeafSpec{n.c2, pre2, ghostPost, n.pot, toLins(n.gs2)});
        auto f = dleaf(static_cast<int>(leaves.size()) - 1);
        return dsplit(n.gs[i], t, f);
      };
      std::shared_ptr<DTree> tree = chain(0);
      return whilePJson(n.w, {les(n.gs), les(n.gs2)}, n.inv, P, {}, n.d, n.k, n.kl, n.j, n.b1, *tree, leaves);
    }
    case Node::WhileCase: {
      std::vector<Atom> A;
      if (n.hasNe) A.push_back(Atom{true, n.ne});
      for (const Atom& a : les(n.gs)) A.push_back(a);
      auto neF = [&](bool pos) { return n.hasNe ? Assn{pos ? neLin(n.ne) : neNegLin(n.ne)} : Assn{}; };
      const Assn FT = cat(neF(n.sT), toLins(n.gs)), FF = cat(neF(n.sF), toLins(n.gs));
      Assn preT = cat(FT, n.inv), preF = cat(FF, n.inv);
      preT.insert(preT.begin(), toLin(n.a));
      preT.insert(preT.begin(), ghost(n.pot, n.j, 0));
      preF.insert(preF.begin(), negLin(n.a));
      preF.insert(preF.begin(), ghost(n.pot2, n.j, 0));
      const PExp& start = n.startT ? n.pot : n.pot2;
      Assn Pc{entryOf(start), n.startT ? toLin(n.a) : negLin(n.a)};
      Pc.insert(Pc.end(), n.inv.begin(), n.inv.end());
      return whilePJson(n.w, {A}, n.inv, Pc, {}, n.d, n.k, n.kl, n.j, n.b1, *dsplit(n.a, dleaf(0), dleaf(1)),
                        {LeafSpec{n.c1, preT, n.pre, n.pot, FT}, LeafSpec{n.c2, preF, n.post, n.pot2, FF}});
    }
    case Node::WhileCases: {
      // the tree of tests over the forms, the first form at the root; a leaf per case
      Test test;
      if (n.orTest.empty()) {
        std::vector<Atom> A;
        if (n.hasNe) A.push_back(Atom{true, n.ne});
        for (const Atom& a : les(n.gs)) A.push_back(a);
        test.push_back(A);
      } else
        for (const auto& [g, ne] : n.orTest) {
          std::vector<Atom> A;
          if (ne) A.push_back(Atom{true, *ne});
          for (const Atom& a : les(g)) A.push_back(a);
          test.push_back(A);
        }
      const std::size_t m = n.forms.size();
      if (n.cases.size() != (std::size_t{1} << m)) return std::nullopt;
      std::vector<LeafSpec> leaves;
      std::function<std::shared_ptr<DTree>(std::size_t, std::size_t)> tree =
          [&](std::size_t i, std::size_t bits) -> std::shared_ptr<DTree> {
        if (i == m) {
          const CaseBody& cb = n.cases[bits];
          leaves.push_back(LeafSpec{cb.body, cb.pre, cb.post, cb.pot, cb.F});
          return dleaf(static_cast<int>(leaves.size()) - 1);
        }
        auto t = tree(i + 1, bits);
        auto f = tree(i + 1, bits | (std::size_t{1} << i));
        return dsplit(n.forms[i], t, f);
      };
      std::shared_ptr<DTree> t = tree(0, 0);
      return whilePJson(n.w, test, n.inv, n.entryP, {}, n.d, n.k, n.kl, n.j, n.b1, *t, leaves);
    }
    default: return std::nullopt;
  }
}

}  // namespace

bool hasEnds(const Node& n) {
  switch (n.kind) {
    case Node::Weaken: return n.isEnd;
    case Node::Seq: return n.c2 && hasEnds(*n.c2);
    case Node::Ite: {
      auto endable = [](const NodeP& b) { return b && (b->kind == Node::Dead || hasEnds(*b)); };
      return endable(n.c1) && endable(n.c2) && (hasEnds(*n.c1) || hasEnds(*n.c2));
    }
    default: return false;
  }
}

std::optional<std::string> whilePProblem(const Node& n) {
  whilePWhy().clear();
  if (asWhileP(n)) return std::nullopt;
  return whilePWhy().empty() ? std::string("a certificate of the loop with cases") : whilePWhy();
}

namespace {

std::string node(const Node& n) {
  // The loops with cases are written as `whileP`, the only such node the checker reads; if a
  // certificate of it cannot be found, the node is written under a name the checker refuses.
  if (n.kind == Node::WhileNe || n.kind == Node::WhileNeD || n.kind == Node::WhileOr ||
      n.kind == Node::WhileCase || n.kind == Node::WhileCases) {
    if (std::optional<std::string> p = asWhileP(n)) return *p;
    return "{\"node\":\"whileP-not-proved\"}";
  }
  switch (n.kind) {
    case Node::Frame: return "{\"node\":\"frame-not-in-program-certificates\"}";
    case Node::Read:
      return "{\"node\":\"read\",\"w\":" + std::to_string(n.w) + ",\"x\":" + std::to_string(n.x) +
             ",\"a\":" + std::to_string(n.arr) + ",\"e\":" + pexp(n.a) + "}";
    case Node::ArrFact: return "{\"node\":\"arrFact-not-in-program-certificates\"}";
    case Node::QuotFact: return "{\"node\":\"quotFact-not-in-program-certificates\"}";
    case Node::Skip: return "{\"node\":\"skip\"}";
    case Node::Assign:
      return "{\"node\":\"assign\",\"w\":" + u(n.w) + ",\"x\":" + u(n.x) + ",\"a\":" + pexp(n.a) + "}";
    case Node::Assume: {
      std::string cs = "[";
      for (std::size_t i = 0; i < n.gs.size(); ++i) cs += (i ? "," : "") + pexp(n.gs[i]);
      return "{\"node\":\"assume\",\"w\":" + u(n.w) + ",\"cs\":" + cs + "]}";
    }
    case Node::Havoc: return "{\"node\":\"havoc\",\"w\":" + u(n.w) + ",\"x\":" + u(n.x) + "}";
    case Node::HavocC: {
      std::string cs = "[";
      for (std::size_t i = 0; i < n.gs.size(); ++i) cs += (i ? "," : "") + pexp(n.gs[i]);
      return "{\"node\":\"havocC\",\"w\":" + u(n.w) + ",\"x\":" + u(n.x) + ",\"cs\":" + cs + "]}";
    }
    case Node::Seq:
      return "{\"node\":\"seq\",\"c1\":" + node(*n.c1) + ",\"mid\":" + assn(n.mid) + ",\"B1\":" +
             sb(n.b1) + ",\"B2\":" + sb(n.b2) + ",\"c2\":" + node(*n.c2) + "}";
    case Node::Ite:
      return "{\"node\":\"ite\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.a) + ",\"B1\":" + sb(n.b1) +
             ",\"B2\":" + sb(n.b2) + ",\"c1\":" + node(*n.c1) + ",\"c2\":" + node(*n.c2) + "}";
    case Node::IteEq:
      return "{\"node\":\"iteEq\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.a) +
             (n.hasNe ? std::string(",\"sgn\":") + (n.sT ? "true" : "false") + ",\"sgnCert\":" + fk(n.sgnCert) : "") +
             ",\"B1\":" + sb(n.b1) + ",\"B2\":" + sb(n.b2) + ",\"c1\":" + node(*n.c1) +
             ",\"c2\":" + node(*n.c2) + "}";
    case Node::While:
      return "{\"node\":\"while\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.a) + ",\"inv\":" + assn(n.inv) +
             ",\"pot\":" + pexp(n.pot) + ",\"d\":" + u(n.d) + ",\"k\":" + std::to_string(n.k) +
             klField(n.kl) + ",\"j\":" + u(n.j) + ",\"posCert\":" + fk(n.posCert) + ",\"Wb\":" + sb(n.b1) +
             ",\"body\":" + node(*n.c1) + "}";
    case Node::WhileAnd: {
      std::string g = "[";
      for (std::size_t i = 0; i < n.gs.size(); ++i) g += (i ? "," : "") + pexp(n.gs[i]);
      g += "]";
      return "{\"node\":\"whileAnd\",\"w\":" + u(n.w) + ",\"gs\":" + g + ",\"inv\":" + assn(n.inv) +
             ",\"pot\":" + pexp(n.pot) + ",\"d\":" + u(n.d) + ",\"k\":" + std::to_string(n.k) +
             klField(n.kl) + ",\"j\":" + u(n.j) + ",\"posCert\":" + fk(n.posCert) + ",\"Wb\":" + sb(n.b1) +
             ",\"body\":" + node(*n.c1) + "}";
    }
    case Node::WhileLog: {
      std::string g = "[";
      for (std::size_t i = 0; i < n.gs.size(); ++i) g += (i ? "," : "") + pexp(n.gs[i]);
      g += "]";
      // Lean `whileGeo` shrinking, `a·pot' + c ≤ pot` with `a = b`, `c = 0`
      return "{\"node\":\"whileGeo\",\"up\":false,\"w\":" + u(n.w) + ",\"gs\":" + g + ",\"inv\":" + assn(n.inv) +
             ",\"pot\":" + pexp(n.pot) + ",\"a\":" + u(n.d) + ",\"c\":0,\"k\":" + std::to_string(n.k) +
             ",\"j\":" + u(n.j) + ",\"cert\":" + fk(n.posCert) + ",\"Wb\":" + sb(n.b1) +
             ",\"body\":" + node(*n.c1) + "}";
    }
    case Node::WhileGrow: {
      std::string g = "[";
      for (std::size_t i = 0; i < n.gs.size(); ++i) g += (i ? "," : "") + pexp(n.gs[i]);
      g += "]";
      // Lean `whileGeo` growing, `a·pot + c ≤ pot'` with `a = b`, `c = 0`
      return "{\"node\":\"whileGeo\",\"up\":true,\"w\":" + u(n.w) + ",\"gs\":" + g + ",\"inv\":" + assn(n.inv) +
             ",\"pot\":" + pexp(n.pot) + ",\"a\":" + u(n.d) + ",\"c\":0,\"k\":" + std::to_string(n.k) +
             ",\"j\":" + u(n.j) + ",\"cert\":" + fk(n.posCert) + ",\"Wb\":" + sb(n.b1) +
             ",\"body\":" + node(*n.c1) + "}";
    }
    case Node::WhileUp: {
      std::string g = "[";
      for (std::size_t i = 0; i < n.gs.size(); ++i) g += (i ? "," : "") + pexp(n.gs[i]);
      g += "]";
      return "{\"node\":\"whileUp\",\"w\":" + u(n.w) + ",\"gs\":" + g + ",\"inv\":" + assn(n.inv) +
             ",\"pot\":" + pexp(n.pot) + ",\"d\":" + u(n.d) + ",\"k\":" + std::to_string(n.k) +
             ",\"j\":" + u(n.j) + ",\"posCert\":" + fk(n.posCert) + ",\"Wb\":" + sb(n.b1) +
             ",\"body\":" + node(*n.c1) + "}";
    }
    case Node::WhileNe:
    case Node::WhileNeD:
    case Node::WhileOr:
    case Node::WhileCase:
    case Node::WhileCases: return "";  // written above
    case Node::Weaken:
      return "{\"node\":\"weaken\",\"P\":" + assn(n.pre) + ",\"preCerts\":" + fks(n.preCerts) +
             ",\"B\":" + sb(n.bound) + ",\"Q\":" + assn(n.post) + ",\"postCerts\":" + fks(n.postCerts) +
             ",\"c\":" + node(*n.c1) + "}";
    case Node::Dead: return "{\"node\":\"dead\",\"cert\":" + fk(n.deadCert) + ",\"c\":" + node(*n.c1) + "}";
    case Node::Call: {
      std::string in = "[", ub = "[";
      for (std::size_t i = 0; i < n.inst.size(); ++i) in += (i ? "," : "") + pexp(n.inst[i]);
      for (std::size_t i = 0; i < n.ubs.size(); ++i) ub += (i ? "," : "") + sb(n.ubs[i]);
      return "{\"node\":\"call\",\"w\":" + u(n.w) + ",\"f\":" + u(n.f) + ",\"inst\":" + in +
             "],\"preCerts\":" + fks(n.preCerts) + ",\"ubs\":" + ub + "],\"ubCerts\":" +
             fks(n.postCerts) + "}";
    }
  }
  return "{}";
}

}  // namespace

std::string responseJson(const std::string& task,
                         const std::vector<std::tuple<std::string, std::uint64_t, std::uint64_t>>& handlers,
                         std::uint64_t R) {
  std::string hs = "[";
  for (std::size_t i = 0; i < handlers.size(); ++i)
    hs += std::string(i ? "," : "") + "{\"function\":" + str(std::get<0>(handlers[i])) +
          ",\"min_interarrival\":" + std::to_string(std::get<1>(handlers[i])) +
          ",\"overhead\":" + std::to_string(std::get<2>(handlers[i])) + "}";
  return "{\"name\":" + str(task + " under interrupts") + ",\"task\":" + str(task) +
         ",\"handlers\":" + hs + "],\"R\":" + std::to_string(R) + "}";
}

std::optional<std::uint64_t> responseTime(std::uint64_t C,
                                          const std::vector<std::pair<std::uint64_t, std::uint64_t>>& handlers,
                                          std::uint64_t limit) {
  for (const auto& [c, T] : handlers)
    if (T == 0) return std::nullopt;
  std::uint64_t R = C;
  for (int fuel = 0; fuel < 100000; ++fuel) {
    unsigned __int128 next = C;
    for (const auto& [c, T] : handlers) next += (unsigned __int128)c * ((R + T - 1) / T);
    if (next > limit) return std::nullopt;
    if (next == R) return R;
    R = static_cast<std::uint64_t>(next);
  }
  return std::nullopt;
}

std::string programJson(const std::string& name, const std::vector<std::string>& variables,
                        const std::vector<FunJson>& functions,
                        const std::vector<std::string>& responses) {
  std::string vs = "[";
  for (std::size_t i = 0; i < variables.size(); ++i) vs += (i ? "," : "") + str(variables[i]);
  vs += "]";
  std::string fs = "[";
  for (std::size_t i = 0; i < functions.size(); ++i) {
    const FunJson& f = functions[i];
    std::vector<std::uint64_t> mods(f.mods.begin(), f.mods.end());
    fs += std::string(i ? ",\n" : "\n") + "{\"name\":" + str(f.name) + ",\"pre\":" + assn(f.pre) +
          ",\"bound\":" + sb(f.bound) + ",\"post\":" + assn(f.post) + ",\"mods\":" + uvec(mods) +
          (f.body ? ",\"body\":" + node(*f.body) : std::string(",\"contract\":true")) +
          (f.source ? ",\"jsource\":" + *f.source : std::string()) +
          (f.sourceRefused.empty() ? std::string() : ",\"source_refused\":" + str(f.sourceRefused)) + "}";
  }
  std::string rs;
  if (!responses.empty()) {
    rs = ",\"responses\":[";
    for (std::size_t i = 0; i < responses.size(); ++i) rs += (i ? "," : "") + responses[i];
    rs += "]";
  }
  return "{\"name\":" + str(name) + ",\"variables\":" + vs + ",\"functions\":" + fs + "]" + rs + "}";
}

std::string fileJson(const std::vector<std::string>& programs) {
  std::string s = "{\"format\":\"crosscheck-certificates\",\"version\":2,\"programs\":[\n";
  for (std::size_t i = 0; i < programs.size(); ++i) s += (i ? ",\n" : "") + programs[i];
  return s + "\n]}\n";
}

namespace {
std::string pexps(const std::vector<PExp>& v) {
  std::string s = "[";
  for (std::size_t i = 0; i < v.size(); ++i) s += (i ? "," : "") + pexp(v[i]);
  return s + "]";
}
std::string pc(const QCert& c);
std::string pcs(const std::vector<QCert>& v) {
  std::string s = "[";
  for (std::size_t i = 0; i < v.size(); ++i) s += (i ? "," : "") + pc(v[i]);
  return s + "]";
}
std::string caseTree(const CaseTreeC& t) {
  auto hm = [](const CaseTreeC& x) {
    const bool big = x.big.size() == x.cs.size() + 2;
    std::string s = "{\"n\":" + (big ? x.big[0] : std::to_string(x.n)) +
                    (big ? ",\"r\":" + x.big[1] : x.r ? ",\"r\":" + std::to_string(x.r) : std::string()) + ",\"cs\":[";
    for (std::size_t i = 0; i < x.cs.size(); ++i) {
      s += std::string(i ? "," : "") + "{\"c\":" + (big ? x.big[i + 2] : std::to_string(x.cs[i].first)) + ",\"f\":[";
      for (std::size_t j = 0; j < x.cs[i].second.size(); ++j) s += (j ? "," : "") + std::to_string(x.cs[i].second[j]);
      s += "]}";
    }
    return s + "]}";
  };
  switch (t.kind) {
    case CaseTreeC::Leaf: return "{\"leaf\":" + hm(t) + "}";
    case CaseTreeC::Dead: return "{\"dead\":" + hm(t) + "}";
    case CaseTreeC::Split:
      return "{\"split\":{\"e\":" + lin(t.e) + ",\"pos\":" + caseTree(*t.pos) + ",\"neg\":" + caseTree(*t.neg) + "}}";
    case CaseTreeC::Fix:
      return "{\"fix\":{\"e\":" + lin(t.e) + ",\"s\":" + (t.sgn ? "1" : "0") + ",\"c\":" + hm(t) +
             ",\"t\":" + caseTree(*t.pos) + "}}";
  }
  return "{}";
}
/// A certificate that is never checked (in dead code): a tree with an empty leaf.
std::string unusedTree() { return "{\"leaf\":{\"n\":1,\"cs\":[]}}"; }
std::string treeOr(const std::shared_ptr<const CaseTreeC>& t) { return t ? caseTree(*t) : unusedTree(); }

std::string pc(const QCert& c) {
  // the comparisons of logarithmic terms, if any, then the rest
  std::string lg;
  if (!c.lg.empty()) {
    lg = ",\"lg\":[";
    for (std::size_t i = 0; i < c.lg.size(); ++i) {
      const LgCertC& g = c.lg[i];
      lg += i ? "," : "";
      switch (g.kind) {
        case LgCertC::Up:
          lg += "{\"up\":" + fk(g.c1) + ",\"k\":" + std::to_string(g.k) + (g.d1 ? ",\"d\":" + fk(*g.d1) : "") + "}";
          break;
        case LgCertC::Down:
          lg += "{\"down\":[" + fk(g.c1) + "," + fk(g.c2) + "],\"k\":" + std::to_string(g.k);
          if (g.b) lg += ",\"b\":" + std::to_string(g.b);
          if (g.d1 && g.d2) lg += ",\"d\":[" + fk(*g.d1) + "," + fk(*g.d2) + "]";
          if (g.cy) lg += ",\"y\":" + fk(*g.cy);
          lg += "}";
          break;
        case LgCertC::Bound: lg += "{\"bound\":" + fk(g.c1) + ",\"m\":" + std::to_string(g.k) + "}"; break;
      }
    }
    lg += "]";
  }
  if (c.poly) return "{\"poly\":" + caseTree(*c.poly) + lg + "}";
  if (c.ex.empty()) return "{\"poly\":" + treeOr(c.base) + lg + "}";
  std::string x;
  for (std::size_t i = 0; i < c.ex.size(); ++i) {
    const ExCert& t = c.ex[i];
    x += i ? "," : "";
    if (t.cmp)
      x += std::string("{\"cmp\":{\"step\":") + (t.step ? "true" : "false") + ",\"e\":" + fk(t.ce) +
           ",\"one\":" + fk(t.one) + ",\"p\":" + treeOr(t.p) + "}}";
    else
      x += std::string("{\"split\":{\"a\":") + (t.relA ? "true" : "false") + ",\"b\":" +
           (t.relB ? "{\"E\":" + std::to_string(t.relB->first) + ",\"f\":" + fk(t.relB->second) + "}" : "null") +
           "}}";
  }
  return "{\"base\":" + treeOr(c.base) + ",\"ex\":[" + x + "]" + lg + "}";
}
}  // namespace

static std::string potj(const Pot& p) {
  std::string s = "{\"k\":" + std::to_string(p.k) + ",\"es\":[";
  for (std::size_t i = 0; i < p.es.size(); ++i) s += (i ? "," : "") + lin(p.es[i]);
  s += "]";
  if (!p.ex.empty()) {
    s += ",\"ex\":[";
    for (std::size_t i = 0; i < p.ex.size(); ++i) {
      const ExpTerm& t = p.ex[i];
      s += std::string(i ? "," : "") + "{\"b\":" + std::to_string(t.b) + ",\"e\":" + lin(t.e) + ",\"p\":{\"k\":" +
           std::to_string(t.pk) + ",\"es\":[";
      for (std::size_t j = 0; j < t.pes.size(); ++j) s += (j ? "," : "") + lin(t.pes[j]);
      s += "]}}";
    }
    s += "]";
  }
  if (!p.po.empty()) {
    s += ",\"po\":[";
    for (std::size_t i = 0; i < p.po.size(); ++i) {
      s += std::string(i ? "," : "") + "{\"q\":" + std::to_string(p.po[i].first) + ",\"fs\":[";
      for (std::size_t j = 0; j < p.po[i].second.size(); ++j) s += (j ? "," : "") + lin(p.po[i].second[j]);
      s += "]}";
    }
    s += "]";
  }
  if (!p.lg.empty()) {
    s += ",\"lg\":[";
    for (std::size_t i = 0; i < p.lg.size(); ++i)
      s += std::string(i ? "," : "") + "{\"q\":" + std::to_string(p.lg[i].q) + ",\"e\":" + lin(p.lg[i].e) +
           (isOne(p.lg[i].d) ? std::string() : ",\"d\":" + lin(trimLin(p.lg[i].d))) +
           (p.lg[i].base == 2 ? std::string() : ",\"base\":" + std::to_string(p.lg[i].base)) + "}";
    s += "]";
  }
  return s + "}";
}

std::string linString(const Lin& e, const std::vector<std::string>& names,
                      const std::vector<std::string>& ghosts) {
  std::string out;
  auto term = [&](std::int64_t c, const std::string& v) {
    if (c == 0) return;
    if (!out.empty()) out += c < 0 ? " - " : " + ";
    else if (c < 0) out += "-";
    std::int64_t a = c < 0 ? -c : c;
    out += (a == 1 ? std::string() : std::to_string(a) + "*") + v;
  };
  for (std::size_t i = 0; i < e.sv.size(); ++i) term(e.sv[i], i < names.size() ? names[i] : "x" + std::to_string(i));
  for (std::size_t i = 0; i < e.lv.size(); ++i) term(e.lv[i], i < ghosts.size() ? ghosts[i] : "g" + std::to_string(i));
  if (e.c != 0 || out.empty()) {
    if (out.empty()) out = std::to_string(e.c);
    else out += (e.c < 0 ? " - " : " + ") + std::to_string(e.c < 0 ? -e.c : e.c);
  }
  return out;
}

std::string potString(const Pot& p, const std::vector<std::string>& names,
                      const std::vector<std::string>& ghosts) {
  std::string s = p.k || p.es.empty() ? std::to_string(p.k) : std::string();
  for (const Lin& e : p.es) s += (s.empty() ? "max(0, " : " + max(0, ") + linString(e, names, ghosts) + ")";
  for (const ExpTerm& t : p.ex)
    s += " + " + std::to_string(t.b) + "^max(0, " + linString(t.e, names, ghosts) + ") * (" +
         potString(Pot(t.pk, t.pes), names, ghosts) + ")";
  for (const auto& [q, fs] : p.po) {
    s += " + ";
    if (q != 1) s += std::to_string(q) + " * ";
    for (std::size_t j = 0; j < fs.size(); ++j) s += (j ? " * " : "") + std::string("max(0, ") + linString(fs[j], names, ghosts) + ")";
  }
  for (const LgTermC& t : p.lg)
    s += " + " + (t.q != 1 ? std::to_string(t.q) + " * " : std::string()) + "log" + std::to_string(t.base) + "(" + linString(t.e, names, ghosts) +
         (isOne(t.d) ? std::string() : " / " + linString(t.d, names, ghosts)) + ")";
  return s;
}

std::string potNodeJson(const PNode& n) {
  auto sub = [](const PNodeP& p) { return p ? potNodeJson(*p) : std::string("{\"node\":\"skip\"}"); };
  switch (n.kind) {
    case PNode::Skip: return "{\"node\":\"skip\",\"cert\":" + pc(n.cert) + "}";
    case PNode::Assign:
      return "{\"node\":\"assign\",\"w\":" + u(n.w) + ",\"x\":" + u(n.x) + ",\"a\":" + pexp(n.a) +
             ",\"cert\":" + pc(n.cert) + "}";
    case PNode::Havoc:
      return "{\"node\":\"havoc\",\"w\":" + u(n.w) + ",\"x\":" + u(n.x) + ",\"cert\":" + pc(n.cert) + "}";
    case PNode::HavocC:
      return "{\"node\":\"havocC\",\"w\":" + u(n.w) + ",\"x\":" + u(n.x) + ",\"cs\":" + pexps(n.gs) +
             ",\"cert\":" + pc(n.cert) + "}";
    case PNode::Assume:
      return "{\"node\":\"assume\",\"w\":" + u(n.w) + ",\"cs\":" + pexps(n.gs) + ",\"cert\":" + pc(n.cert) + "}";
    case PNode::WhileAnd:
      return "{\"node\":\"whileAnd\",\"w\":" + u(n.w) + ",\"gs\":" + pexps(n.gs) + ",\"Ab\":" + potj(n.Ab) +
             ",\"certTest\":" + pc(n.cert) + ",\"certsExit\":" + pcs(n.certsExit) + ",\"body\":" + sub(n.c1) + "}";
    case PNode::Dead:
      return "{\"node\":\"dead\",\"cert\":" + fk(n.deadCert) + ",\"c\":" + sub(n.c1) + "}";
    case PNode::Seq:
      return "{\"node\":\"seq\",\"c1\":" + sub(n.c1) + ",\"mid\":" + assn(n.mid) + ",\"midPot\":" +
             potj(n.midPot) + ",\"c2\":" + sub(n.c2) + "}";
    case PNode::Ite:
      return "{\"node\":\"ite\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.g) + ",\"A1\":" + potj(n.A1) +
             ",\"A2\":" + potj(n.A2) + ",\"cert1\":" + pc(n.cert) + ",\"cert2\":" + pc(n.cert2) +
             ",\"c1\":" + sub(n.c1) + ",\"c2\":" + sub(n.c2) + "}";
    case PNode::IteEq:
      return "{\"node\":\"iteEq\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.g) +
             (n.hasNe ? std::string(",\"sgn\":") + (n.sT ? "true" : "false") + ",\"sgnCert\":" + fk(n.sgnCert) : "") +
             ",\"A1\":" + potj(n.A1) + ",\"A2\":" + potj(n.A2) + ",\"cert1\":" + pc(n.cert) +
             ",\"cert2\":" + pc(n.cert2) + ",\"c1\":" + sub(n.c1) + ",\"c2\":" + sub(n.c2) + "}";
    case PNode::Call:
    {
      std::string is = "[";
      for (std::size_t j = 0; j < n.inst.size(); ++j) is += (j ? "," : "") + pexp(n.inst[j]);
      is += "]";
      return "{\"node\":\"call\",\"w\":" + u(n.w) + ",\"f\":" + std::to_string(n.f) + ",\"inst\":" + is +
             ",\"preCerts\":" + fks(n.preCerts) + ",\"cert\":" + pc(n.cert) + "}";
    }
    case PNode::While:
      return "{\"node\":\"while\",\"w\":" + u(n.w) + ",\"g\":" + pexp(n.g) + ",\"Ab\":" + potj(n.Ab) +
             ",\"certTest\":" + pc(n.cert) + ",\"certExit\":" + pc(n.cert2) + ",\"body\":" + sub(n.c1) + "}";
    case PNode::Frame: {
      std::string xs = "[";
      for (std::size_t i = 0; i < n.xs.size(); ++i) xs += (i ? "," : "") + std::to_string(n.xs[i]);
      return "{\"node\":\"frame\",\"xs\":" + xs + "],\"post\":" + assn(n.post) + ",\"pot\":" + potj(n.pot) +
             ",\"potAfter\":" + potj(n.potAfter) + ",\"kept\":" + potj(n.kept) + ",\"cert\":" + pc(n.cert) +
             ",\"c\":" + sub(n.c1) + "}";
    }
    case PNode::Read:
      return "{\"node\":\"read\",\"w\":" + u(n.w) + ",\"x\":" + std::to_string(n.x) + ",\"a\":" +
             std::to_string(n.arr) + ",\"e\":" + pexp(n.a) + ",\"cert\":" + pc(n.cert) + "}";
    case PNode::ArrFact: {
      std::string cs = "[";
      for (std::size_t i = 0; i < n.cells.size(); ++i) cs += (i ? "," : "") + std::to_string(n.cells[i]);
      return "{\"node\":\"arrFact\",\"i\":" + std::to_string(n.arr) + ",\"t\":" + pexp(n.a) +
             ",\"cells\":" + cs + "],\"certs\":" + fks(n.preCerts) + ",\"cert\":" + pc(n.cert) + "}";
    }
    case PNode::QuotFact: {
      std::string rs;
      for (const QuotRuleC& r : n.rules) {
        rs += std::string(rs.empty() ? "" : ",") + "{\"rule\":\"";
        switch (r.kind) {
          case QuotRuleC::NonNeg: rs += "nonneg\",\"q\":" + std::to_string(r.c); break;
          case QuotRuleC::Le:
            rs += "le\",\"q\":" + std::to_string(r.c) + ",\"q2\":" + std::to_string(r.c2) + ",\"a\":" + std::to_string(r.a) +
                  ",\"k\":" + std::to_string(r.k) + ",\"certs\":" + fks(r.certs);
            break;
          case QuotRuleC::Ub: rs += "ub\",\"q\":" + std::to_string(r.c) + ",\"k\":" + std::to_string(r.k) + ",\"certs\":" + fks(r.certs); break;
          case QuotRuleC::Mul: rs += "mul\",\"q\":" + std::to_string(r.c) + ",\"a\":" + std::to_string(r.a) + ",\"certs\":" + fks(r.certs); break;
        }
        rs += "}";
      }
      return "{\"node\":\"quotFact\",\"rules\":[" + rs + "],\"cert\":" + pc(n.cert) + "}";
    }
    case PNode::Weaken:
      return "{\"node\":\"weaken\",\"pre\":" + assn(n.pre) + ",\"pot\":" + potj(n.pot) + ",\"post\":" +
             assn(n.post) + ",\"potAfter\":" + potj(n.potAfter) + ",\"certsPre\":" + fks(n.certsPre) +
             ",\"certPot\":" + pc(n.cert) + ",\"certsPost\":" + fks(n.certsPost) +
             ",\"certPotAfter\":" + pc(n.cert2) + ",\"c\":" + sub(n.c1) + "}";
  }
  return "{}";
}

static std::string contractsJsonOf(
    const std::vector<std::optional<std::pair<std::string, CallSummary>>>& contracts) {
  std::string ks;
  for (std::size_t i = 0; i < contracts.size(); ++i) {
    if (!contracts[i]) {
      ks += std::string(i ? "," : "") + "null";
      continue;
    }
    const CallSummary& cs = contracts[i]->second;
    std::string mods = "[";
    for (std::size_t m = 0; m < cs.mods.size(); ++m) mods += (m ? "," : "") + std::to_string(cs.mods[m]);
    mods += "]";
    ks += std::string(i ? "," : "") + "{\"name\":" + str(contracts[i]->first) + ",\"pre\":" + assn(cs.pre) +
          ",\"bound\":" + sb(cs.bound) + ",\"mods\":" + mods +
          (cs.defs.empty() ? std::string() : ",\"defs\":" + assn(cs.defs)) + [&] {
            if (cs.lgb.empty()) return std::string();
            std::string l = ",\"lgb\":[";
            for (std::size_t m = 0; m < cs.lgb.size(); ++m)
              l += (m ? "," : "") + std::string("[") + std::to_string(cs.lgb[m].first) + "," +
                   std::to_string(cs.lgb[m].second) + "]";
            return l + "]";
          }() + "}";
  }
  return ks;
}

static std::string recJson(const std::optional<RecJson>& recursive) {
  std::string rs;
  if (recursive) {
    rs = ",\"recursive\":{\"group\":[";
    for (std::size_t i = 0; i < recursive->group.size(); ++i)
      rs += std::string(i ? "," : "") + "{\"index\":" + std::to_string(recursive->group[i].first) +
            ",\"rank\":" + lin(recursive->group[i].second) + "}";
    rs += "],\"index\":" + std::to_string(recursive->index) + ",\"rank\":" + lin(recursive->rank) +
          ",\"bound_cert\":" + pc(recursive->boundCert) + ",\"post_certs\":[]}";
  }
  return rs;
}

static std::string arraysJson(const ArraysC* arrays) {
  std::string as;
  if (arrays && !arrays->empty()) {
    as = ",\"arrays\":{\"names\":[";
    for (std::size_t i = 0; i < arrays->names.size(); ++i) as += (i ? "," : "") + str(arrays->names[i]);
    as += "],\"cells\":[";
    for (std::size_t i = 0; i < arrays->cells.size(); ++i) {
      const CellC& c = arrays->cells[i];
      as += std::string(i ? "," : "") + "{\"code\":" + std::to_string(c.code) +
            (c.arr == kQuotArr ? std::string() : ",\"arr\":" + std::to_string(c.arr)) + ",\"idx\":" + pexp(c.idx) +
            (c.arr == kQuotArr ? ",\"den\":" + pexp(c.den) : std::string()) + "}";
    }
    as += "],\"properties\":[";
    for (std::size_t i = 0; i < arrays->pres.size(); ++i) {
      const ArrPreC& pr = arrays->pres[i];
      std::string es = "[";
      for (std::size_t k = 0; k < pr.elems.size(); ++k)
        es += std::string(k ? "," : "") + "[" + std::to_string(pr.elems[k].first) + "," +
              std::to_string(pr.elems[k].second) + "]";
      as += std::string(i ? "," : "") + "{\"elems\":" + es + "],\"guards\":" + assn(pr.guards) +
            ",\"fact\":" + lin(pr.fact) + "}";
    }
    as += "]}";
  }
  return as;
}

std::string potCertificateJson(const std::string& function, const std::vector<std::string>& variables,
                               const Assn& pre, const Pot& potential, const Assn& post,
                               const Pot& potentialAfter, const PNode& program,
                               const std::optional<std::string>& source,
                               const std::vector<std::optional<std::pair<std::string, CallSummary>>>& contracts,
                               const std::optional<std::pair<std::uint64_t, QCert>>& numeric,
                               std::uint64_t scale, const std::optional<RecJson>& recursive,
                               const ArraysC* arrays) {
  const std::string as = arraysJson(arrays);
  const std::string rs = recJson(recursive);
  const std::string ks = contractsJsonOf(contracts);
  std::string vs = "[";
  for (std::size_t i = 0; i < variables.size(); ++i) vs += (i ? "," : "") + str(variables[i]);
  vs += "]";
  return "{\"function\":" + str(function) + ",\"variables\":" + vs + ",\"pre\":" + assn(pre) +
         ",\"potential\":" + potj(potential) + ",\"post\":" + assn(post) +
         ",\"potential_after\":" + potj(potentialAfter) + ",\"program\":" + potNodeJson(program) +
         (source ? ",\"jsource\":" + *source : std::string()) +
         (contracts.empty() ? std::string() : ",\"contracts\":[" + ks + "]") +
         (scale > 1 ? ",\"scale\":" + std::to_string(scale) : std::string()) +
         (numeric ? ",\"numeric\":{\"bound\":" + std::to_string(numeric->first) + ",\"cert\":" + pc(numeric->second) + "}"
                  : std::string()) +
         rs + as + "}";
}

static std::string gtreeJson(const GTreeC& t) {
  switch (t.kind) {
    case GTreeC::Leaf: return "{\"leaf\":" + std::to_string(t.v) + ",\"cert\":" + potNodeJson(*t.cert) + "}";
    case GTreeC::Dead: return "{\"dead\":" + potNodeJson(*t.cert) + "}";
    case GTreeC::Split: break;
  }
  return "{\"split\":" + pexp(t.g) + ",\"then\":" + gtreeJson(*t.t) + ",\"else\":" + gtreeJson(*t.f) + "}";
}

std::string graphCertificateJson(const std::string& function, const std::vector<std::string>& variables,
                                 const GraphCertC& c, const std::string& source,
                                 const std::vector<std::optional<std::pair<std::string, CallSummary>>>& contracts,
                                 const std::optional<std::pair<std::uint64_t, QCert>>& numeric,
                                 const ArraysC* arrays, const std::optional<RecJson>& recursive) {
  std::string vs = "[";
  for (std::size_t i = 0; i < variables.size(); ++i) vs += (i ? "," : "") + str(variables[i]);
  vs += "]";
  std::string ns = "[";
  for (std::size_t i = 0; i < c.nodes.size(); ++i)
    ns += std::string(i ? "," : "") + "{\"src\":" + std::to_string(c.nodes[i].src) + ",\"inv\":" +
          assn(c.nodes[i].inv) + ",\"pot\":" + potj(c.nodes[i].pot) + "}";
  ns += "]";
  std::string cs = "[";
  for (std::size_t i = 0; i < c.copies.size(); ++i)
    cs += std::string(i ? ",\n" : "") + "{\"node\":" + std::to_string(c.copies[i].node) + ",\"edge\":" +
          std::to_string(c.copies[i].edge) + ",\"tree\":" + gtreeJson(*c.copies[i].tree) + "}";
  cs += "]";
  std::string xs = "[";
  for (std::size_t i = 0; i < c.exits.size(); ++i)
    xs += std::string(i ? "," : "") + "{\"node\":" + std::to_string(c.exits[i].first) + ",\"cert\":" +
          potNodeJson(*c.exits[i].second) + "}";
  xs += "]";
  const std::string ks = contractsJsonOf(contracts);
  return "{\"function\":" + str(function) + ",\"variables\":" + vs + ",\"pre\":" + assn(c.pre) +
         ",\"bound\":" + potj(c.bound) + (c.scale == 1 ? std::string() : ",\"scale\":" + std::to_string(c.scale)) +
         ",\"post\":" + assn(c.post) + ",\"nodes\":" + ns +
         ",\"entry\":" + gtreeJson(*c.entry) + ",\"copies\":" + cs + ",\"exits\":" + xs +
         ",\"jsource\":" + source + (contracts.empty() ? std::string() : ",\"contracts\":[" + ks + "]") +
         (numeric ? ",\"numeric\":{\"bound\":" + std::to_string(numeric->first) + ",\"cert\":" + pc(numeric->second) + "}"
                  : std::string()) +
         arraysJson(arrays) + recJson(recursive) + "}";
}

std::string graphFileJson(const std::vector<std::string>& certificates) {
  std::string s = "{\"format\":\"crosscheck-graph-certificates\",\"version\":1,\"certificates\":[\n";
  for (std::size_t i = 0; i < certificates.size(); ++i) s += (i ? ",\n" : "") + certificates[i];
  return s + "\n]}\n";
}

std::string potFileJson(const std::vector<std::string>& certificates) {
  std::string s = "{\"format\":\"crosscheck-potential-certificates\",\"version\":2,\"certificates\":[\n";
  for (std::size_t i = 0; i < certificates.size(); ++i) s += (i ? ",\n" : "") + certificates[i];
  return s + "\n]}\n";
}

}  // namespace crosscheck::cert
