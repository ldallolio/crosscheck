// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "Solver.hpp"

#include <z3++.h>

#include "SmallLp.hpp"
#include "Z3Limits.hpp"

#include <cstring>
#include <limits>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>

namespace crosscheck {

namespace {


z3::expr intConst(z3::context& ctx, std::int64_t v) {
  return ctx.int_val(static_cast<int64_t>(v));
}

z3::expr realConst(z3::context& ctx, std::int64_t v) {
  return ctx.real_val(static_cast<int64_t>(v));
}

void collectSymbols(const LinExpr& e, std::set<SymId>& out) {
  for (const auto& [s, c] : e.terms()) out.insert(s);
}

/// Range facts `lo <= s <= hi` of the given symbols, as constraints.
std::vector<Constraint> rangeFacts(const SymbolTable& syms, const std::set<SymId>& used) {
  std::vector<Constraint> out;
  for (SymId s : used) {
    const Symbol& sym = syms[s];
    if (sym.lo) out.push_back(ge(LinExpr::symbol(s), LinExpr::constant(*sym.lo)));
    if (sym.hi) out.push_back(le(LinExpr::symbol(s), LinExpr::constant(*sym.hi)));
  }
  return out;
}

/// Integer encoding of `e` (must not be poisoned).
z3::expr encodeInt(z3::context& ctx, const LinExpr& e) {
  z3::expr acc = intConst(ctx, e.constantTerm());
  for (const auto& [s, c] : e.terms())
    acc = acc + intConst(ctx, c) * ctx.int_const(("s" + std::to_string(s)).c_str());
  return acc;
}

/// A constraint `g e' + c <= 0` whose coefficients have a common divisor `g > 1`, over
/// integer symbols, as `e' + ceil(c / g) <= 0` (one Chvatal-Gomory rounding: `2y >= 1`
/// gives `y >= 1`); the Farkas reasoning of the queries is over the rationals, where the
/// rounded form is stronger.
Constraint tightened(const Constraint& c) {
  std::int64_t g = 0;
  for (const auto& [id, co] : c.e.terms()) g = std::gcd(g, co < 0 ? -co : co);
  if (g <= 1) return c;
  const std::int64_t k = c.e.constantTerm();
  const std::int64_t ceilDiv = k / g + ((k % g != 0 && k > 0) ? 1 : 0);
  LinExpr e = LinExpr::constant(ceilDiv);
  for (const auto& [id, co] : c.e.terms()) e = e + LinExpr::symbol(id).scaled(co / g);
  return Constraint{e};
}

/// Drops poisoned constraints (dropping a premise is always sound), rounds the others
/// (`tightened`), and adds the ranges of every symbol mentioned, including those in `extra`.
std::vector<Constraint> closePremises(const SymbolTable& syms,
                                      const std::vector<Constraint>& facts,
                                      const std::vector<LinExpr>& extra) {
  std::vector<Constraint> out;
  std::set<SymId> used;
  for (const Constraint& c : facts) {
    if (c.e.poisoned()) continue;
    out.push_back(tightened(c));
    collectSymbols(c.e, used);
  }
  for (const LinExpr& e : extra) collectSymbols(e, used);
  for (Constraint& c : rangeFacts(syms, used)) out.push_back(std::move(c));
  return out;
}

// --- memoisation ----------------------------------------------------------------
// The queries below are functions of the closed premises (the facts with the ranges of
// their symbols) and the goal, so their answers are cached under a textual key: the
// analysis asks the same questions many times when it re-runs the bodies of nested
// loops. A cached answer is the answer Z3 gave the first time; the cache is cleared when
// it grows large.
constexpr std::size_t kCacheLimit = 1u << 20;

/// A number appended to a key as its 8 bytes (faster than decimal); every part has a fixed
/// size or a count before it, so different queries have different keys.
void keyNum(std::string& k, std::int64_t v) {
  char b[sizeof v];
  std::memcpy(b, &v, sizeof v);
  k.append(b, sizeof v);
}

void keyOf(std::string& k, const LinExpr& e) {
  keyNum(k, e.constantTerm());
  keyNum(k, static_cast<std::int64_t>(e.terms().size()));
  for (const auto& [s, c] : e.terms()) {
    keyNum(k, static_cast<std::int64_t>(s));
    keyNum(k, c);
  }
}

std::string keyOf(char kind, const std::vector<Constraint>& closed, const LinExpr* goal) {
  std::string k(1, kind);
  keyNum(k, static_cast<std::int64_t>(closed.size()));
  for (const Constraint& c : closed) keyOf(k, c.e);
  k += goal ? 'g' : '-';
  if (goal) keyOf(k, *goal);
  return k;
}

/// The symbols of a query numbered by their order in it. The analysis creates new symbols each time it
/// runs the body of a loop, in the same order, so the same question comes back with other numbers: after
/// this it has the same key. The answer to a query does not depend on the numbers of its symbols (their
/// ranges are among the premises).
struct Renumber {
  std::map<SymId, SymId> to;
  bool off = std::getenv("CROSSCHECK_NO_RENUMBER") != nullptr;  ///< to compare with the queries as they come
  explicit Renumber(const std::set<SymId>& used) {
    SymId n = 0;
    for (SymId s : used) to.emplace(s, n++);
  }
  LinExpr operator()(const LinExpr& e) const {
    if (off || e.poisoned()) return e;
    LinExpr out = LinExpr::constant(e.constantTerm());
    for (const auto& [s, c] : e.terms()) out = out + LinExpr::symbol(to.at(s)).scaled(c);
    return out;
  }
  std::vector<Constraint> operator()(std::vector<Constraint> cs) const {
    if (!off)
      for (Constraint& c : cs) c.e = (*this)(c.e);
    return cs;
  }
};
std::set<SymId> symbolsOf(const std::vector<Constraint>& cs, const std::vector<LinExpr>& es) {
  std::set<SymId> used;
  for (const Constraint& c : cs) collectSymbols(c.e, used);
  for (const LinExpr& e : es) collectSymbols(e, used);
  return used;
}

template <class V>
std::unordered_map<std::string, V>& cache() {
  static thread_local std::unordered_map<std::string, V> m;
  if (m.size() > kCacheLimit) m.clear();
  return m;
}

std::uint64_t& callCounter() {
  static thread_local std::uint64_t n = 0;
  return n;
}

bool feasibleClosedRaw(const std::vector<Constraint>& closed);

bool evalAt(const LinExpr& e, const std::map<SymId, std::int64_t>& m, __int128& out) {
  out = e.constantTerm();
  for (const auto& [s, c] : e.terms()) {
    auto it = m.find(s);
    if (it == m.end()) return false;
    out += static_cast<__int128>(c) * it->second;
  }
  return true;
}

/// What a linear program over the rationals (`SmallLp`) says of the largest value of `e` on the
/// integer points of `closed`. Each part is checked here by evaluation, so that the search for it
/// is not trusted: `upper` by its multipliers (Lean `farkas_sound`), `contradictory` by
/// multipliers of a positive constant, `point` by its values in the premises. `noLimit`: from
/// `point`, a direction along which no premise grows and `e` does.
struct Largest {
  bool contradictory = false, noLimit = false;
  std::optional<std::int64_t> upper;  // e <= upper
  std::optional<std::map<SymId, std::int64_t>> point;
};

/// The largest magnitude of a value of a point, so that the sums of `evalAt` cannot overflow.
constexpr std::int64_t kPoint = std::int64_t(1) << 40;

Largest largest(const std::vector<Constraint>& closed, const LinExpr& e) {
  Largest out;
  std::set<SymId> used;
  for (const Constraint& c : closed) collectSymbols(c.e, used);
  collectSymbols(e, used);
  const std::vector<SymId> syms(used.begin(), used.end());
  std::vector<std::vector<std::int64_t>> A;
  std::vector<std::int64_t> b, c;
  for (const Constraint& k : closed) c.push_back(k.e.constantTerm());
  for (SymId s : syms) {
    std::vector<std::int64_t> row;
    for (const Constraint& k : closed) row.push_back(k.e.coefficient(s));
    A.push_back(std::move(row));
    b.push_back(e.coefficient(s));
  }
  auto inside = [&](const std::map<SymId, std::int64_t>& m) {
    __int128 v = 0;
    for (const Constraint& k : closed)
      if (!evalAt(k.e, m, v) || v > 0) return false;
    return true;
  };
  // The values -y / den, if they are integers that satisfy the premises.
  auto pointOf = [&](const SmallLp& r) -> std::optional<std::map<SymId, std::int64_t>> {
    std::map<SymId, std::int64_t> m;
    for (std::size_t i = 0; i < syms.size(); ++i) {
      const std::int64_t y = i < r.y.size() ? r.y[i] : 0;
      if (y % r.den != 0 || y / r.den > kPoint || y / r.den < -kPoint) return std::nullopt;
      m[syms[i]] = -(y / r.den);
    }
    if (!inside(m)) return std::nullopt;
    return m;
  };
  // Multipliers x >= 0 of the premises whose sum has the linear part of `rhs`, and its constant.
  auto proved = [&](const SmallLp& r, const std::vector<std::int64_t>& rhs) {
    if (r.den <= 0) return false;
    for (std::int64_t v : r.x)
      if (v < 0) return false;
    __int128 sum = 0, part = 0;
    auto add = [&](std::int64_t a, std::int64_t v) {
      return !__builtin_mul_overflow(static_cast<__int128>(a), static_cast<__int128>(v), &part) &&
             !__builtin_add_overflow(sum, part, &sum);
    };
    for (std::size_t i = 0; i < syms.size(); ++i) {
      sum = 0;
      for (std::size_t j = 0; j < c.size(); ++j)
        if (!add(A[i][j], r.x[j])) return false;
      if (sum != static_cast<__int128>(rhs[i]) * r.den) return false;
    }
    sum = 0;
    for (std::size_t j = 0; j < c.size(); ++j)
      if (!add(c[j], r.x[j])) return false;
    return sum == r.value;
  };
  const SmallLp r = maximize(A, b, c, std::nullopt, true);
  if (r.kind == SmallLp::Optimal) {
    if (proved(r, b)) {
      // e <= e.c - value / den, rounded down
      const __int128 num = static_cast<__int128>(e.constantTerm()) * r.den - r.value;
      __int128 u = num / r.den;
      if (num % r.den != 0 && num < 0) --u;
      if (u <= std::numeric_limits<std::int64_t>::max() && u >= std::numeric_limits<std::int64_t>::min())
        out.upper = static_cast<std::int64_t>(u);
    }
    out.point = pointOf(r);
    return out;
  }
  if (r.kind == SmallLp::GaveUp) return out;
  // No multipliers, or of unlimited value: are the premises contradictory?
  const std::vector<std::int64_t> zero(syms.size(), 0);
  if (r.kind == SmallLp::Unbounded) {
    const SmallLp f = maximize(A, zero, c, 1);
    out.contradictory = f.kind == SmallLp::Reached && f.value > 0 && proved(f, zero);
    return out;
  }
  const SmallLp f = maximize(A, zero, c, std::nullopt, true);
  if (f.kind == SmallLp::Unbounded) {
    const SmallLp t = maximize(A, zero, c, 1);
    out.contradictory = t.kind == SmallLp::Reached && t.value > 0 && proved(t, zero);
  }
  if (f.kind != SmallLp::Optimal) return out;
  out.point = pointOf(f);
  if (!out.point || r.y.size() != syms.size()) return out;
  // The direction -y: no premise grows, `e` does.
  std::int64_t g = 0;
  for (std::int64_t v : r.y) g = std::gcd(g, v);
  if (g == 0) return out;
  std::map<SymId, std::int64_t> dir;
  for (std::size_t i = 0; i < syms.size(); ++i) {
    if (r.y[i] / g > kPoint || r.y[i] / g < -kPoint) return out;
    dir[syms[i]] = -(r.y[i] / g);
  }
  __int128 v = 0;
  for (const Constraint& k : closed)
    if (!evalAt(k.e, dir, v) || v - k.e.constantTerm() > 0) return out;
  if (!evalAt(e, dir, v) || v - e.constantTerm() <= 0) return out;
  const __int128 slope = v - e.constantTerm();
  out.noLimit = true;
  // Far enough along it for `e` to be positive.
  if (!evalAt(e, *out.point, v)) return out;
  if (v <= 0) {
    const __int128 steps = (-v) / slope + 1;
    std::map<SymId, std::int64_t> far;
    for (const auto& [s, x] : *out.point) {
      if (steps > kPoint) return out;
      const __int128 z = x + steps * dir[s];
      if (z > kPoint || z < -kPoint) return out;
      far[s] = static_cast<std::int64_t>(z);
    }
    if (inside(far)) out.point = std::move(far);
  }
  return out;
}

/// One Z3 context per thread for the cached queries (each query has its own solver),
/// renewed now and then so that its tables do not grow without limit; creating a
/// context per query dominated the time of small queries.
z3::context& sharedContext() {
  static thread_local std::unique_ptr<z3::context> ctx;
  static thread_local unsigned uses = 0;
  if (!ctx || ++uses > 20000) {
    ctx.reset();
    ctx = z3limits::limitedContext();
    uses = 0;
  }
  return *ctx;
}

bool feasibleClosed(const std::vector<Constraint>& asked) {
  callCounter() += asked.size() + 1;
  const std::vector<Constraint> closed = Renumber(symbolsOf(asked, {}))(asked);
  auto& m = cache<bool>();
  std::string k = keyOf('F', closed, nullptr);
  if (auto it = m.find(k); it != m.end()) return it->second;
  bool r = feasibleClosedRaw(closed);
  m.emplace(std::move(k), r);
  return r;
}

bool feasibleClosedRaw(const std::vector<Constraint>& closed) {
  if (const Largest l = largest(closed, LinExpr::constant(0)); l.contradictory || l.point) return !l.contradictory;
  try {
    z3::context& ctx = sharedContext();
    z3::solver solver(ctx, "QF_LIA");  // limits: the context's (`limitedContext`)
    for (const Constraint& c : closed) solver.add(encodeInt(ctx, c.e) <= 0);
    return z3limits::check(solver) != z3::unsat;
  } catch (const z3::exception&) {
    return true;
  }
}

std::optional<Rational> toRational(const z3::expr& v) {
  if (!v.is_numeral()) return std::nullopt;
  std::int64_t num = 0, den = 1;
  if (v.is_int()) {
    if (!v.is_numeral_i64(num)) return std::nullopt;
    return Rational{num, 1};
  }
  if (!v.numerator().is_numeral_i64(num) || !v.denominator().is_numeral_i64(den))
    return std::nullopt;
  return Rational{num, den};
}

/// One term `u * L` of a Farkas target, `u` being an unknown (or constant) of
/// the template and `L` a known affine expression.
struct TargetTerm {
  z3::expr u;
  LinExpr l;
};

/// Adds to `opt` the Farkas certificate constraints for
///   forall x.  (/\_i  P_i(x) <= 0)  ==>  sum_t u_t * L_t(x) + k <= 0.
/// Writing `P_i = p_i . x + q_i` and the target as `c . x + d`, the certificate
/// is a vector `lambda >= 0` with `sum_i lambda_i p_i = c` and
/// `d <= sum_i lambda_i q_i`. Soundness is the easy direction of Farkas' Lemma
/// (Lean: `farkas_sound`); it does not need the premises to be satisfiable.
void addFarkas(z3::context& ctx, z3::optimize& opt, const std::vector<Constraint>& premises,
               const std::vector<TargetTerm>& target, const z3::expr& k, unsigned& fresh) {
  std::set<SymId> used;
  for (const Constraint& c : premises) collectSymbols(c.e, used);
  for (const TargetTerm& t : target) collectSymbols(t.l, used);

  std::vector<z3::expr> lambda;
  for (std::size_t i = 0; i < premises.size(); ++i) {
    lambda.push_back(ctx.real_const(("l" + std::to_string(fresh++)).c_str()));
    opt.add(lambda.back() >= 0);
  }
  for (SymId s : used) {
    z3::expr lhs = realConst(ctx, 0);
    for (std::size_t i = 0; i < premises.size(); ++i) {
      std::int64_t c = premises[i].e.coefficient(s);
      if (c != 0) lhs = lhs + lambda[i] * realConst(ctx, c);
    }
    z3::expr rhs = realConst(ctx, 0);
    for (const TargetTerm& t : target) {
      std::int64_t c = t.l.coefficient(s);
      if (c != 0) rhs = rhs + t.u * realConst(ctx, c);
    }
    opt.add(lhs == rhs);
  }
  z3::expr d = k;
  for (const TargetTerm& t : target)
    if (t.l.constantTerm() != 0) d = d + t.u * realConst(ctx, t.l.constantTerm());
  z3::expr q = realConst(ctx, 0);
  for (std::size_t i = 0; i < premises.size(); ++i)
    if (premises[i].e.constantTerm() != 0)
      q = q + lambda[i] * realConst(ctx, premises[i].e.constantTerm());
  opt.add(d <= q);
}

}  // namespace

std::string Rational::str() const {
  return den == 1 ? std::to_string(num) : std::to_string(num) + "/" + std::to_string(den);
}

bool isFeasible(const SymbolTable& syms, const std::vector<Constraint>& facts) {
  return feasibleClosed(closePremises(syms, facts, {}));
}

std::uint64_t solverCalls() { return callCounter(); }

std::uint64_t solverTimeouts() { return z3limits::timeouts(); }

std::string solverVersion() { return Z3_get_full_version(); }

std::optional<std::string> solverVersionWarning() {
  unsigned major = 0, minor = 0, build = 0, rev = 0;
  Z3_get_version(&major, &minor, &build, &rev);
  const std::string v = std::to_string(major) + "." + std::to_string(minor) + "." + std::to_string(build);
  if (v == kTestedSolver) return std::nullopt;
  return "Z3 " + v + " in use; the published figures were made with Z3 " + kTestedSolver +
         ": a few bounds or certificates may differ (soundness does not depend on it)";
}

namespace {
/// Splits `closed` into the constraints linked to the symbols of `e` (sharing a symbol, directly
/// or through others), left in `closed`, and the rest. The two have no symbol in common, so that
/// the first decide a question about `e`, unless the rest is contradictory.
std::vector<Constraint> splitUnrelated(std::vector<Constraint>& closed, const LinExpr& e) {
  std::set<SymId> linked;
  collectSymbols(e, linked);
  std::vector<bool> in(closed.size(), false);
  for (bool more = true; more;) {
    more = false;
    for (std::size_t i = 0; i < closed.size(); ++i) {
      if (in[i]) continue;
      for (const auto& [s, _c] : closed[i].e.terms())
        if (linked.count(s)) { in[i] = true; break; }
      if (!in[i]) continue;
      more = true;
      collectSymbols(closed[i].e, linked);
    }
  }
  std::vector<Constraint> near, rest;
  for (std::size_t i = 0; i < closed.size(); ++i) (in[i] ? near : rest).push_back(std::move(closed[i]));
  closed = std::move(near);
  return rest;
}

/// Whether the facts left out of a question by `splitUnrelated` are satisfiable, one linked group
/// at a time. Not counted as work of its own: the caller has counted every fact of the question.
bool restFeasible(std::vector<Constraint> rest) {
  const std::uint64_t counted = callCounter();
  bool ok = true;
  while (ok && !rest.empty()) {
    const LinExpr seed = rest.front().e;
    std::vector<Constraint> others;
    if (seed.isConstant()) {
      ok = seed.constantTerm() <= 0;
      others.assign(rest.begin() + 1, rest.end());
    } else {
      others = splitUnrelated(rest, seed);
      ok = feasibleClosed(rest);
    }
    rest = std::move(others);
  }
  callCounter() = counted;
  return ok;
}

/// Counterexamples met for some premises: values of their symbols that satisfy them all (checked
/// here by evaluation, not taken from Z3 on trust). One that also violates another goal answers
/// it without Z3; the answer is the one Z3 gives, since the values are a countermodel.
struct Countermodels {
  std::vector<std::map<SymId, std::int64_t>> models;
};

}  // namespace

bool entails(const SymbolTable& syms, const std::vector<Constraint>& facts,
             const Constraint& goal) {
  if (goal.e.poisoned()) return false;
  if (goal.e.isConstant()) {
    if (goal.e.constantTerm() <= 0) return true;
    // A false goal is entailed only by contradictory facts.
  }
  std::vector<Constraint> closed = closePremises(syms, facts, {goal.e});
  callCounter() += closed.size() + 1;
  // Facts that have nothing to do with the goal matter only if they are contradictory.
  std::vector<Constraint> rest = splitUnrelated(closed, goal.e);
  const Renumber rn(symbolsOf(closed, {goal.e}));
  closed = rn(std::move(closed));
  const LinExpr q = rn(goal.e);
  auto settle = [&](bool r) { return r || !restFeasible(rest); };
  auto& m = cache<bool>();
  std::string key = keyOf('E', closed, &q);
  if (auto it = m.find(key); it != m.end()) return settle(it->second);
  // A premise with the goal's linear part, at least as strong.
  for (const Constraint& c : closed)
    if (c.e.terms() == q.terms() && c.e.constantTerm() >= q.constantTerm()) {
      m.emplace(std::move(key), true);
      return true;
    }
  Countermodels& known = cache<Countermodels>()[keyOf('C', closed, nullptr)];
  for (const auto& model : known.models) {
    __int128 v = 0;
    if (evalAt(q, model, v) && v > 0) {
      m.emplace(std::move(key), false);
      return settle(false);
    }
  }
  bool r = [&] {
  Largest l = largest(closed, q);
  if (l.contradictory || (l.upper && *l.upper <= 0)) return true;
  if (__int128 v = 0; l.point && evalAt(q, *l.point, v) && v > 0) {
    if (known.models.size() < 8) known.models.push_back(std::move(*l.point));
    return false;
  }
  try {
    z3::context& ctx = sharedContext();
    z3::solver solver(ctx, "QF_LIA");  // limits: the context's (`limitedContext`)
    for (const Constraint& c : closed) solver.add(encodeInt(ctx, c.e) <= 0);
    solver.add(encodeInt(ctx, q) > 0);
    const z3::check_result res = z3limits::check(solver);
    if (res == z3::sat && known.models.size() < 8) {
      std::set<SymId> used;
      for (const Constraint& c : closed) collectSymbols(c.e, used);
      collectSymbols(q, used);
      z3::model md = solver.get_model();
      std::map<SymId, std::int64_t> values;
      for (SymId s : used) {
        std::int64_t v = 0;
        // (small values only, so that the sums of `evalAt` cannot overflow)
        if (!md.eval(encodeInt(ctx, LinExpr::symbol(s)), true).is_numeral_i64(v) ||
            v > (std::int64_t(1) << 40) || v < -(std::int64_t(1) << 40))
          break;
        values[s] = v;
      }
      bool good = values.size() == used.size();
      for (const Constraint& c : closed) {
        __int128 v = 0;
        good = good && evalAt(c.e, values, v) && v <= 0;
      }
      if (good) known.models.push_back(std::move(values));
    }
    return res == z3::unsat;
  } catch (const z3::exception&) {
    return false;
  }
  }();
  m.emplace(std::move(key), r);
  return settle(r);
}

std::optional<Interval> boundsOf(const SymbolTable& syms, const std::vector<Constraint>& facts,
                                 const LinExpr& e) {
  if (e.poisoned()) return Interval{};
  if (e.isConstant()) return Interval{e.constantTerm(), e.constantTerm()};
  std::vector<Constraint> closed = closePremises(syms, facts, {e});
  callCounter() += closed.size() + 1;
  if (!restFeasible(splitUnrelated(closed, e))) return std::nullopt;
  const Renumber rn(symbolsOf(closed, {e}));
  closed = rn(std::move(closed));
  const LinExpr q = rn(e);
  auto& m = cache<std::optional<Interval>>();
  std::string key = keyOf('B', closed, &q);
  if (auto it = m.find(key); it != m.end()) return it->second;
  std::optional<Interval> res = [&]() -> std::optional<Interval> {
  Interval out;
  // A variable of `e` that no premise mentions makes `e` unbounded both ways when the premises
  // are satisfiable: answered without the optimiser, whose search for an end does not stop on
  // such an objective in some Z3 versions (4.8.12 runs to the backstop; 5.1.0 answers at once,
  // with no end on either side, as here).
  for (const auto& [s, _c] : q.terms()) {
    bool mentioned = false;
    for (const Constraint& c : closed)
      if (c.e.coefficient(s) != 0) { mentioned = true; break; }
    if (!mentioned) return feasibleClosed(closed) ? std::optional<Interval>(out) : std::nullopt;
  }
  for (bool upper : {true, false}) {
    std::optional<std::int64_t> end;
    const LinExpr side = upper ? q : -q;
    const Largest l = side.poisoned() ? Largest{} : largest(closed, side);
    if (l.contradictory) return std::nullopt;
    if (l.noLimit) continue;
    if (__int128 v = 0; l.upper && l.point && evalAt(side, *l.point, v) && v == *l.upper &&
                        *l.upper != std::numeric_limits<std::int64_t>::min()) {
      (upper ? out.hi : out.lo) = upper ? *l.upper : -*l.upper;
      continue;
    }
    try {
      z3::context& ctx = sharedContext();
      z3::optimize opt(ctx);
      z3::params p(ctx);
      z3limits::apply(p);
      opt.set(p);
      for (const Constraint& c : closed) opt.add(encodeInt(ctx, c.e) <= 0);
      z3::expr target = encodeInt(ctx, q);
      z3::optimize::handle h = upper ? opt.maximize(target) : opt.minimize(target);
      z3::check_result r = z3limits::check(opt);
      if (r == z3::unsat) return std::nullopt;
      if (r == z3::sat) {
        z3::expr v = upper ? opt.upper(h) : opt.lower(h);
        std::int64_t n = 0;
        if (v.is_numeral() && v.is_int() && v.is_numeral_i64(n)) end = n;
      }
    } catch (const z3::exception&) {
    }
    // Never trust the optimiser alone: the bound must be entailed.
    if (end) {
      Constraint goal = upper ? le(e, LinExpr::constant(*end)) : ge(e, LinExpr::constant(*end));
      if (!entails(syms, facts, goal)) end.reset();
    }
    (upper ? out.hi : out.lo) = end;
  }
  return out;
  }();
  m.emplace(std::move(key), res);
  return res;
}

std::optional<RankingResult> synthesizeRanking(const SymbolTable& syms,
                                               const RankingProblem& problem, bool unbounded) {
  const std::size_t n = problem.slots;
  RankingResult zero;
  zero.weights.assign(n, Rational{});

  if (problem.entry.size() != n) return std::nullopt;
  for (const LinExpr& e : problem.entry)
    if (e.poisoned()) return std::nullopt;

  // A loop that cannot be entered performs no step.
  std::vector<Constraint> entryFacts = closePremises(syms, problem.entryFacts, problem.entry);
  if (!feasibleClosed(entryFacts)) return zero;

  // Steps whose premises are contradictory are dead paths.
  struct LiveStep {
    const RankingProblem::Step* step;
    std::vector<Constraint> premises;
  };
  std::vector<LiveStep> live;
  for (const RankingProblem::Step& s : problem.steps) {
    if (s.pre.size() != n || s.post.size() != n) return std::nullopt;
    std::vector<LinExpr> mentioned = s.pre;
    mentioned.insert(mentioned.end(), s.post.begin(), s.post.end());
    for (const LinExpr& e : mentioned)
      if (e.poisoned()) return std::nullopt;
    std::vector<Constraint> closed = closePremises(syms, s.premises, mentioned);
    if (!feasibleClosed(closed)) continue;
    live.push_back(LiveStep{&s, std::move(closed)});
  }
  if (live.empty()) return zero;

  // The same loop met again in another round of the loops around it: the same program, its symbols
  // renumbered (a potential of one is a potential of the other).
  std::set<SymId> used = symbolsOf(entryFacts, problem.entry);
  for (const LiveStep& ls : live) {
    for (const Constraint& c : ls.premises) collectSymbols(c.e, used);
    for (const LinExpr& e : ls.step->pre) collectSymbols(e, used);
    for (const LinExpr& e : ls.step->post) collectSymbols(e, used);
  }
  const Renumber rn(used);
  std::string key = keyOf(unbounded ? 'U' : 'R', rn(entryFacts), nullptr);
  keyNum(key, static_cast<std::int64_t>(n));
  for (const LinExpr& e : problem.entry) keyOf(key, rn(e));
  for (const LiveStep& ls : live) {
    key += keyOf('s', rn(ls.premises), nullptr);
    for (const LinExpr& e : ls.step->pre) keyOf(key, rn(e));
    for (const LinExpr& e : ls.step->post) keyOf(key, rn(e));
  }
  auto& known = cache<std::optional<RankingResult>>();
  if (!rn.off)
    if (auto it = known.find(key); it != known.end()) return it->second;
  std::optional<RankingResult> answer = [&]() -> std::optional<RankingResult> {

  try {
    z3::context ctx;
    z3::optimize opt(ctx);
    z3::params p(ctx);
    z3limits::apply(p);
    opt.set(p);

    std::vector<z3::expr> w;
    for (std::size_t j = 0; j < n; ++j)
      w.push_back(ctx.real_const(("w" + std::to_string(j)).c_str()));
    z3::expr c0 = ctx.real_const("c0");
    z3::expr bound = ctx.real_const("K");
    unsigned fresh = 0;

    for (const LiveStep& ls : live) {
      // Descent: sum_j w_j * (post_j - pre_j) + 1 <= 0.
      std::vector<TargetTerm> descent;
      // Positivity: -sum_j w_j * pre_j - c0 + 1 <= 0.
      std::vector<TargetTerm> positivity;
      for (std::size_t j = 0; j < n; ++j) {
        LinExpr delta = ls.step->post[j] - ls.step->pre[j];
        if (delta.poisoned()) return std::nullopt;
        descent.push_back(TargetTerm{w[j], delta});
        positivity.push_back(TargetTerm{w[j], -ls.step->pre[j]});
      }
      addFarkas(ctx, opt, ls.premises, descent, realConst(ctx, 1), fresh);
      addFarkas(ctx, opt, ls.premises, positivity, realConst(ctx, 1) - c0, fresh);
    }

    // Bound: sum_j w_j * entry_j + c0 - K <= 0, with K >= 0 minimal.
    std::vector<TargetTerm> bounding;
    for (std::size_t j = 0; j < n; ++j) bounding.push_back(TargetTerm{w[j], problem.entry[j]});
    if (!unbounded) {
      addFarkas(ctx, opt, entryFacts, bounding, c0 - bound, fresh);
      opt.add(bound >= 0);
      opt.minimize(bound);
    } else {
      // No constant bound on entry is asked for; a small potential is preferred.
      z3::expr size = realConst(ctx, 0);
      for (std::size_t j = 0; j <= n; ++j) {
        z3::expr a = ctx.real_const(("a" + std::to_string(j)).c_str());
        const z3::expr& x = j < n ? w[j] : c0;
        opt.add(a >= x && a >= -x);
        size = size + a;
      }
      opt.add(bound == 0);
      opt.minimize(size);
    }

    if (z3limits::check(opt) != z3::sat) return std::nullopt;
    z3::model m = opt.get_model();

    RankingResult result;
    for (std::size_t j = 0; j < n; ++j) {
      std::optional<Rational> r = toRational(m.eval(w[j], true));
      if (!r) return std::nullopt;
      result.weights.push_back(*r);
    }
    std::optional<Rational> off = toRational(m.eval(c0, true));
    std::optional<Rational> k = toRational(m.eval(bound, true));
    if (!off || !k || k->den <= 0 || k->num < 0) return std::nullopt;
    result.offset = *off;
    result.bound = static_cast<std::uint64_t>(k->num / k->den);  // floor, K >= 0
    result.symbolic = unbounded;
    return result;
  } catch (const z3::exception&) {
    return std::nullopt;
  }
  }();
  known.emplace(std::move(key), answer);
  return answer;
}

std::optional<PiecewiseResult> synthesizePiecewise(const SymbolTable& syms, const RankingProblem& problem,
                                                   const std::vector<std::int64_t>& qw, std::int64_t qc,
                                                   bool unbounded) {
  const std::size_t n = problem.slots;
  if (problem.entry.size() != n || qw.size() != n) return std::nullopt;
  for (const LinExpr& e : problem.entry)
    if (e.poisoned()) return std::nullopt;
  auto qOf = [&](const std::vector<LinExpr>& x) {
    LinExpr q = LinExpr::constant(qc);
    for (std::size_t j = 0; j < n; ++j)
      if (qw[j] != 0) q = q + x[j].scaled(qw[j]);
    return q;
  };
  // The case `true` is q <= 0, the case `false` is 1 - q <= 0 (q is integer-valued).
  auto inCase = [](const LinExpr& q, bool t) { return t ? Constraint{q} : Constraint{LinExpr::constant(1) - q}; };

  struct Obligation {
    std::vector<Constraint> premises;
    const RankingProblem::Step* step;  // null for an entry fact
    bool before, after;
  };
  std::vector<Obligation> descents, positives, entries;
  {
    const LinExpr qe = qOf(problem.entry);
    for (bool t : {true, false}) {
      std::vector<Constraint> f = problem.entryFacts;
      f.push_back(inCase(qe, t));
      std::vector<Constraint> closed = closePremises(syms, f, problem.entry);
      if (feasibleClosed(closed)) entries.push_back(Obligation{std::move(closed), nullptr, t, t});
    }
  }
  if (entries.empty()) {
    PiecewiseResult z;
    z.t.weights.assign(n, Rational{});
    z.f.weights.assign(n, Rational{});
    return z;  // a loop that cannot be entered performs no step
  }
  for (const RankingProblem::Step& s : problem.steps) {
    if (s.pre.size() != n || s.post.size() != n) return std::nullopt;
    std::vector<LinExpr> mentioned = s.pre;
    mentioned.insert(mentioned.end(), s.post.begin(), s.post.end());
    for (const LinExpr& e : mentioned)
      if (e.poisoned()) return std::nullopt;
    const LinExpr qa = qOf(s.pre), qb = qOf(s.post);
    for (bool t : {true, false}) {
      std::vector<Constraint> f = s.premises;
      f.push_back(inCase(qa, t));
      std::vector<Constraint> closed = closePremises(syms, f, mentioned);
      if (!feasibleClosed(closed)) continue;
      positives.push_back(Obligation{closed, &s, t, t});
      for (bool u : {true, false}) {
        std::vector<Constraint> g = f;
        g.push_back(inCase(qb, u));
        std::vector<Constraint> closed2 = closePremises(syms, g, mentioned);
        if (feasibleClosed(closed2)) descents.push_back(Obligation{std::move(closed2), &s, t, u});
      }
    }
  }

  try {
    z3::context ctx;
    z3::optimize opt(ctx);
    z3::params p(ctx);
    z3limits::apply(p);
    opt.set(p);
    std::vector<z3::expr> wt, wf;
    for (std::size_t j = 0; j < n; ++j) {
      wt.push_back(ctx.real_const(("wt" + std::to_string(j)).c_str()));
      wf.push_back(ctx.real_const(("wf" + std::to_string(j)).c_str()));
    }
    z3::expr ct = ctx.real_const("ct"), cf = ctx.real_const("cf"), bound = ctx.real_const("K");
    auto W = [&](bool t) -> const std::vector<z3::expr>& { return t ? wt : wf; };
    auto C = [&](bool t) -> z3::expr { return t ? ct : cf; };
    unsigned fresh = 0;
    for (const Obligation& o : descents) {
      // V_after(post) - V_before(pre) + 1 <= 0
      std::vector<TargetTerm> tgt;
      for (std::size_t j = 0; j < n; ++j) {
        tgt.push_back(TargetTerm{W(o.after)[j], o.step->post[j]});
        tgt.push_back(TargetTerm{W(o.before)[j], -o.step->pre[j]});
      }
      addFarkas(ctx, opt, o.premises, tgt, C(o.after) - C(o.before) + realConst(ctx, 1), fresh);
    }
    for (const Obligation& o : positives) {
      // 1 - V_before(pre) <= 0
      std::vector<TargetTerm> tgt;
      for (std::size_t j = 0; j < n; ++j) tgt.push_back(TargetTerm{W(o.before)[j], -o.step->pre[j]});
      addFarkas(ctx, opt, o.premises, tgt, realConst(ctx, 1) - C(o.before), fresh);
    }
    if (!unbounded) {
      for (const Obligation& o : entries) {
        // V_case(entry) - K <= 0
        std::vector<TargetTerm> tgt;
        for (std::size_t j = 0; j < n; ++j) tgt.push_back(TargetTerm{W(o.before)[j], problem.entry[j]});
        addFarkas(ctx, opt, o.premises, tgt, C(o.before) - bound, fresh);
      }
      opt.add(bound >= 0);
      opt.minimize(bound);
    } else {
      z3::expr size = realConst(ctx, 0);
      unsigned a = 0;
      for (bool t : {true, false})
        for (std::size_t j = 0; j <= n; ++j) {
          z3::expr v = ctx.real_const(("a" + std::to_string(a++)).c_str());
          const z3::expr& x = j < n ? W(t)[j] : (t ? ct : cf);
          opt.add(v >= x && v >= -x);
          size = size + v;
        }
      opt.add(bound == 0);
      opt.minimize(size);
    }
    if (z3limits::check(opt) != z3::sat) return std::nullopt;
    z3::model m = opt.get_model();
    PiecewiseResult r;
    for (bool t : {true, false}) {
      RankingResult& piece = t ? r.t : r.f;
      for (std::size_t j = 0; j < n; ++j) {
        std::optional<Rational> x = toRational(m.eval(W(t)[j], true));
        if (!x) return std::nullopt;
        piece.weights.push_back(*x);
      }
      std::optional<Rational> off = toRational(m.eval(C(t), true));
      if (!off) return std::nullopt;
      piece.offset = *off;
    }
    std::optional<Rational> k = toRational(m.eval(bound, true));
    if (!k || k->den <= 0 || k->num < 0) return std::nullopt;
    r.bound = static_cast<std::uint64_t>(k->num / k->den);
    r.symbolic = unbounded;
    return r;
  } catch (const z3::exception&) {
    return std::nullopt;
  }
}

std::optional<PiecewiseNResult> synthesizePiecewiseN(
    const SymbolTable& syms, const RankingProblem& problem,
    const std::vector<std::pair<std::vector<std::int64_t>, std::int64_t>>& qs, bool unbounded) {
  const std::size_t n = problem.slots, m = qs.size();
  if (m == 0 || m > 3 || problem.entry.size() != n) return std::nullopt;
  for (const auto& q : qs)
    if (q.first.size() != n) return std::nullopt;
  for (const LinExpr& e : problem.entry)
    if (e.poisoned()) return std::nullopt;
  const unsigned P = 1u << m;
  auto qOf = [&](std::size_t i, const std::vector<LinExpr>& x) {
    LinExpr q = LinExpr::constant(qs[i].second);
    for (std::size_t j = 0; j < n; ++j)
      if (qs[i].first[j] != 0) q = q + x[j].scaled(qs[i].first[j]);
    return q;
  };
  // the case `c`: bit i clear for q_i <= 0, set for 1 - q_i <= 0
  auto inCase = [&](const std::vector<LinExpr>& x, unsigned c) {
    std::vector<Constraint> out;
    for (std::size_t i = 0; i < m; ++i) {
      const LinExpr q = qOf(i, x);
      out.push_back((c >> i & 1) ? Constraint{LinExpr::constant(1) - q} : Constraint{q});
    }
    return out;
  };
  struct Ob {
    std::vector<Constraint> premises;
    const RankingProblem::Step* step;
    unsigned before, after;
  };
  std::vector<Ob> descents, positives, entries;
  for (unsigned c = 0; c < P; ++c) {
    std::vector<Constraint> f = problem.entryFacts;
    for (Constraint& k : inCase(problem.entry, c)) f.push_back(std::move(k));
    std::vector<Constraint> closed = closePremises(syms, f, problem.entry);
    if (feasibleClosed(closed)) entries.push_back(Ob{std::move(closed), nullptr, c, c});
  }
  if (entries.empty()) {
    PiecewiseNResult z;
    z.pieces.assign(P, RankingResult{});
    for (RankingResult& r : z.pieces) r.weights.assign(n, Rational{});
    return z;
  }
  for (const RankingProblem::Step& s : problem.steps) {
    if (s.pre.size() != n || s.post.size() != n) return std::nullopt;
    std::vector<LinExpr> mentioned = s.pre;
    mentioned.insert(mentioned.end(), s.post.begin(), s.post.end());
    for (const LinExpr& e : mentioned)
      if (e.poisoned()) return std::nullopt;
    for (unsigned t = 0; t < P; ++t) {
      std::vector<Constraint> f = s.premises;
      for (Constraint& k : inCase(s.pre, t)) f.push_back(std::move(k));
      std::vector<Constraint> closed = closePremises(syms, f, mentioned);
      if (!feasibleClosed(closed)) continue;
      positives.push_back(Ob{closed, &s, t, t});
      for (unsigned u = 0; u < P; ++u) {
        std::vector<Constraint> g = f;
        for (Constraint& k : inCase(s.post, u)) g.push_back(std::move(k));
        std::vector<Constraint> closed2 = closePremises(syms, g, mentioned);
        if (feasibleClosed(closed2)) descents.push_back(Ob{std::move(closed2), &s, t, u});
      }
    }
  }
  try {
    z3::context ctx;
    z3::optimize opt(ctx);
    z3::params p(ctx);
    z3limits::apply(p);
    opt.set(p);
    std::vector<std::vector<z3::expr>> W(P);
    std::vector<z3::expr> C;
    for (unsigned c = 0; c < P; ++c) {
      for (std::size_t j = 0; j < n; ++j)
        W[c].push_back(ctx.real_const(("w" + std::to_string(c) + "_" + std::to_string(j)).c_str()));
      C.push_back(ctx.real_const(("c" + std::to_string(c)).c_str()));
    }
    z3::expr bound = ctx.real_const("K");
    unsigned fresh = 0;
    for (const Ob& o : descents) {
      std::vector<TargetTerm> tgt;
      for (std::size_t j = 0; j < n; ++j) {
        tgt.push_back(TargetTerm{W[o.after][j], o.step->post[j]});
        tgt.push_back(TargetTerm{W[o.before][j], -o.step->pre[j]});
      }
      addFarkas(ctx, opt, o.premises, tgt, C[o.after] - C[o.before] + realConst(ctx, 1), fresh);
    }
    for (const Ob& o : positives) {
      std::vector<TargetTerm> tgt;
      for (std::size_t j = 0; j < n; ++j) tgt.push_back(TargetTerm{W[o.before][j], -o.step->pre[j]});
      addFarkas(ctx, opt, o.premises, tgt, realConst(ctx, 1) - C[o.before], fresh);
    }
    if (!unbounded) {
      for (const Ob& o : entries) {
        std::vector<TargetTerm> tgt;
        for (std::size_t j = 0; j < n; ++j) tgt.push_back(TargetTerm{W[o.before][j], problem.entry[j]});
        addFarkas(ctx, opt, o.premises, tgt, C[o.before] - bound, fresh);
      }
      opt.add(bound >= 0);
      opt.minimize(bound);
    } else {
      z3::expr size = realConst(ctx, 0);
      unsigned a = 0;
      for (unsigned c = 0; c < P; ++c)
        for (std::size_t j = 0; j <= n; ++j) {
          z3::expr v = ctx.real_const(("a" + std::to_string(a++)).c_str());
          const z3::expr& x = j < n ? W[c][j] : C[c];
          opt.add(v >= x && v >= -x);
          size = size + v;
        }
      opt.add(bound == 0);
      opt.minimize(size);
    }
    if (z3limits::check(opt) != z3::sat) return std::nullopt;
    z3::model md = opt.get_model();
    PiecewiseNResult r;
    for (unsigned c = 0; c < P; ++c) {
      RankingResult piece;
      for (std::size_t j = 0; j < n; ++j) {
        std::optional<Rational> x = toRational(md.eval(W[c][j], true));
        if (!x) return std::nullopt;
        piece.weights.push_back(*x);
      }
      std::optional<Rational> off = toRational(md.eval(C[c], true));
      if (!off) return std::nullopt;
      piece.offset = *off;
      r.pieces.push_back(std::move(piece));
    }
    std::optional<Rational> k = toRational(md.eval(bound, true));
    if (!k || k->den <= 0 || k->num < 0) return std::nullopt;
    r.bound = static_cast<std::uint64_t>(k->num / k->den);
    r.symbolic = unbounded;
    return r;
  } catch (const z3::exception&) {
    return std::nullopt;
  }
}

std::optional<RankingResult> synthesizeSizePotential(const SymbolTable& syms,
                                                     const SizeProblem& problem) {
  const std::size_t n = problem.slots;
  if (problem.entry.size() != n) return std::nullopt;
  for (const LinExpr& e : problem.entry)
    if (e.poisoned()) return std::nullopt;

  std::vector<Constraint> entryFacts = closePremises(syms, problem.entryFacts, problem.entry);

  struct LivePath {
    const SizeProblem::Path* path;
    std::vector<Constraint> premises;
  };
  std::vector<LivePath> live;
  for (const SizeProblem::Path& p : problem.paths) {
    if (p.pre.size() != n) return std::nullopt;
    std::vector<LinExpr> mentioned = p.pre;
    for (const auto& call : p.calls) {
      if (call.size() != n) return std::nullopt;
      mentioned.insert(mentioned.end(), call.begin(), call.end());
    }
    for (const LinExpr& e : mentioned)
      if (e.poisoned()) return std::nullopt;
    std::vector<Constraint> closed = closePremises(syms, p.premises, mentioned);
    if (!feasibleClosed(closed)) continue;
    live.push_back(LivePath{&p, std::move(closed)});
  }

  try {
    z3::context ctx;
    z3::optimize opt(ctx);
    z3::params prm(ctx);
    z3limits::apply(prm);
    opt.set(prm);

    std::vector<z3::expr> w;
    for (std::size_t j = 0; j < n; ++j)
      w.push_back(ctx.real_const(("w" + std::to_string(j)).c_str()));
    z3::expr c0 = ctx.real_const("c0");
    z3::expr bound = ctx.real_const("K");
    unsigned fresh = 0;

    for (const LivePath& lp : live) {
      // sum_j w_j * (sum_i call_i[j] - pre[j]) + (k - 1) * c0 + 1 <= 0.
      std::vector<TargetTerm> target;
      for (std::size_t j = 0; j < n; ++j) {
        LinExpr delta = -lp.path->pre[j];
        for (const auto& call : lp.path->calls) delta = delta + call[j];
        if (delta.poisoned()) return std::nullopt;
        target.push_back(TargetTerm{w[j], delta});
      }
      std::int64_t k = static_cast<std::int64_t>(lp.path->calls.size());
      addFarkas(ctx, opt, lp.premises, target, realConst(ctx, k - 1) * c0 + realConst(ctx, 1),
                fresh);
    }

    std::vector<TargetTerm> bounding;
    for (std::size_t j = 0; j < n; ++j) bounding.push_back(TargetTerm{w[j], problem.entry[j]});
    addFarkas(ctx, opt, entryFacts, bounding, c0 - bound, fresh);
    opt.add(bound >= 1);
    opt.minimize(bound);

    if (z3limits::check(opt) != z3::sat) return std::nullopt;
    z3::model m = opt.get_model();

    RankingResult result;
    for (std::size_t j = 0; j < n; ++j) {
      std::optional<Rational> r = toRational(m.eval(w[j], true));
      if (!r) return std::nullopt;
      result.weights.push_back(*r);
    }
    std::optional<Rational> off = toRational(m.eval(c0, true));
    std::optional<Rational> k = toRational(m.eval(bound, true));
    if (!off || !k || k->den <= 0 || k->num < 0) return std::nullopt;
    result.offset = *off;
    result.bound = static_cast<std::uint64_t>(k->num / k->den);
    return result;
  } catch (const z3::exception&) {
    return std::nullopt;
  }
}

namespace {
struct Frac {
  __int128 p = 0, q = 1;
};
__int128 gcd128(__int128 a, __int128 b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b != 0) {
    __int128 t = a % b;
    a = b;
    b = t;
  }
  return a;
}
bool norm(Frac& f) {
  if (f.q < 0) {
    f.p = -f.p;
    f.q = -f.q;
  }
  __int128 g = gcd128(f.p, f.q);
  if (g > 1) {
    f.p /= g;
    f.q /= g;
  }
  const __int128 lim = static_cast<__int128>(1) << 62;
  return f.p < lim && f.p > -lim && f.q < lim;
}
}  // namespace

std::vector<std::vector<std::int64_t>> integerNullSpace(const std::vector<std::vector<std::int64_t>>& rows,
                                                        std::size_t n) {
  std::vector<std::vector<Frac>> m;
  for (const auto& r : rows) {
    if (r.size() != n) return {};
    std::vector<Frac> fr(n);
    for (std::size_t j = 0; j < n; ++j) fr[j].p = r[j];
    m.push_back(std::move(fr));
  }
  // Reduced row echelon form.
  std::vector<std::size_t> pivotCol;
  std::size_t row = 0;
  for (std::size_t col = 0; col < n && row < m.size(); ++col) {
    std::size_t piv = row;
    while (piv < m.size() && m[piv][col].p == 0) ++piv;
    if (piv == m.size()) continue;
    std::swap(m[piv], m[row]);
    Frac pv = m[row][col];
    for (Frac& x : m[row]) {
      x = Frac{x.p * pv.q, x.q * pv.p};
      if (!norm(x)) return {};
    }
    for (std::size_t r = 0; r < m.size(); ++r) {
      if (r == row || m[r][col].p == 0) continue;
      Frac f = m[r][col];
      for (std::size_t j = 0; j < n; ++j) {
        Frac t{f.p * m[row][j].p, f.q * m[row][j].q};
        if (!norm(t)) return {};
        Frac d{m[r][j].p * t.q - t.p * m[r][j].q, m[r][j].q * t.q};
        if (!norm(d)) return {};
        m[r][j] = d;
      }
    }
    pivotCol.push_back(col);
    ++row;
  }
  std::vector<bool> isPivot(n, false);
  for (std::size_t c : pivotCol) isPivot[c] = true;
  std::vector<std::vector<std::int64_t>> basis;
  for (std::size_t free = 0; free < n; ++free) {
    if (isPivot[free]) continue;
    std::vector<Frac> w(n);
    w[free] = Frac{1, 1};
    for (std::size_t i = 0; i < pivotCol.size(); ++i) w[pivotCol[i]] = Frac{-m[i][free].p, m[i][free].q};
    __int128 l = 1;
    for (const Frac& x : w) {
      __int128 g = gcd128(l, x.q);
      l = l / g * x.q;
      if (l > (static_cast<__int128>(1) << 62)) return {};
    }
    std::vector<__int128> v(n);
    __int128 g = 0;
    for (std::size_t j = 0; j < n; ++j) {
      v[j] = w[j].p * (l / w[j].q);
      g = gcd128(g, v[j]);
    }
    std::vector<std::int64_t> out(n);
    for (std::size_t j = 0; j < n; ++j) {
      __int128 x = g > 1 ? v[j] / g : v[j];
      if (x > INT64_MAX || x < -INT64_MAX) return {};
      out[j] = static_cast<std::int64_t>(x);
    }
    basis.push_back(std::move(out));
  }
  return basis;
}

}  // namespace crosscheck
