// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include <gtest/gtest.h>

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <random>

#include "core/Cost.hpp"
#include "core/LinExpr.hpp"
#include "core/SmallLp.hpp"
#include "core/Solver.hpp"

using namespace crosscheck;

namespace {

LinExpr sym(SymId s) { return LinExpr::symbol(s); }
LinExpr num(std::int64_t c) { return LinExpr::constant(c); }

TEST(LinExpr, Arithmetic) {
  SymbolTable t;
  SymId x = t.fresh("x"), y = t.fresh("y");
  LinExpr e = sym(x).scaled(2) + sym(y) - num(3);
  EXPECT_EQ(e.coefficient(x), 2);
  EXPECT_EQ(e.coefficient(y), 1);
  EXPECT_EQ(e.constantTerm(), -3);
  EXPECT_EQ((e - e), num(0));
  EXPECT_TRUE((e - e).isConstant());
  EXPECT_EQ(e.str(t), "2*x + y - 3");
}

TEST(LinExpr, OverflowPoisons) {
  SymbolTable t;
  SymId x = t.fresh("x");
  LinExpr big = sym(x).scaled(INT64_MAX);
  EXPECT_FALSE(big.poisoned());
  EXPECT_TRUE((big + big).poisoned());
  EXPECT_TRUE((num(INT64_MAX) + num(1)).poisoned());
  EXPECT_TRUE((big + big + num(1)).poisoned());
}

TEST(LinExpr, Substitute) {
  SymbolTable t;
  SymId x = t.fresh("x"), y = t.fresh("y");
  LinExpr e = sym(x).scaled(3) + num(1);
  EXPECT_EQ(e.substitute({{x, sym(y) + num(2)}}), sym(y).scaled(3) + num(7));
}

TEST(SmallLp, RandomProblemsAgreeWithTheirDuals) {
  std::mt19937 rng(7);
  int kinds[5] = {};
  for (int round = 0; round < 5000; ++round) {
    auto pick = [&](int lo, int hi) { return static_cast<std::int64_t>(lo + static_cast<int>(rng() % static_cast<unsigned>(hi - lo + 1))); };
    const std::size_t m = pick(1, 5), n = pick(1, 8);
    std::vector<std::vector<std::int64_t>> A(m, std::vector<std::int64_t>(n));
    std::vector<std::int64_t> b(m), c(n);
    for (auto& row : A)
      for (auto& v : row) v = pick(0, 1) ? pick(-4, 4) : 0;
    for (auto& v : b) v = pick(-6, 6);
    for (auto& v : c) v = pick(-9, 5);
    auto valid = [&](const SmallLp& r) {
      __int128 value = 0;
      for (std::size_t j = 0; j < n; ++j) {
        if (r.x[j] < 0) return false;
        value += static_cast<__int128>(c[j]) * r.x[j];
      }
      if (r.den <= 0 || value != r.value) return false;
      for (std::size_t i = 0; i < m; ++i) {
        __int128 sum = 0;
        for (std::size_t j = 0; j < n; ++j) sum += static_cast<__int128>(A[i][j]) * r.x[j];
        if (sum != static_cast<__int128>(b[i]) * r.den) return false;
      }
      return true;
    };
    const SmallLp r = maximize(A, b, c, std::nullopt, true);
    EXPECT_EQ(r.kind, maximize(A, b, c, std::nullopt).kind);
    if (r.kind == SmallLp::Optimal || r.kind == SmallLp::NoSolution) {
      const bool opt = r.kind == SmallLp::Optimal;
      __int128 by = 0;
      for (std::size_t i = 0; i < m; ++i)
        if (!r.y.empty()) by += static_cast<__int128>(b[i]) * r.y[i];
      if (opt) {
        EXPECT_TRUE(by == r.value);
      } else if (std::none_of(A.begin(), A.end(), [](const auto& a) { return std::all_of(a.begin(), a.end(), [](auto v) { return v == 0; }); })) {
        EXPECT_TRUE(by < 0);  // (an equation 0 = b is refused before the search)
      }
      for (std::size_t j = 0; j < n; ++j) {
        __int128 sum = 0;
        for (std::size_t i = 0; i < m; ++i)
          if (!r.y.empty()) sum += static_cast<__int128>(A[i][j]) * r.y[i];
        EXPECT_TRUE(sum >= (opt ? static_cast<__int128>(c[j]) * r.den : 0));
      }
    }
    ASSERT_NE(r.kind, SmallLp::GaveUp);
    ++kinds[r.kind];
    // Dual: the smallest b y with A' y >= c, as the largest -b (u - v) with A' (u - v) - s = c.
    std::vector<std::vector<std::int64_t>> D(n, std::vector<std::int64_t>(2 * m + n));
    std::vector<std::int64_t> e(2 * m + n);
    for (std::size_t i = 0; i < m; ++i) {
      for (std::size_t j = 0; j < n; ++j) D[j][i] = A[i][j], D[j][m + i] = -A[i][j];
      e[i] = -b[i], e[m + i] = b[i];
    }
    for (std::size_t j = 0; j < n; ++j) D[j][2 * m + j] = -1;
    const SmallLp d = maximize(D, c, e, std::nullopt);
    ASSERT_NE(d.kind, SmallLp::GaveUp);
    if (r.kind == SmallLp::Optimal) {
      EXPECT_TRUE(valid(r));
      ASSERT_EQ(d.kind, SmallLp::Optimal);
      EXPECT_EQ(static_cast<__int128>(r.value) * d.den, -static_cast<__int128>(d.value) * r.den);
    } else if (r.kind == SmallLp::Unbounded) {
      EXPECT_EQ(d.kind, SmallLp::NoSolution);
    } else {
      EXPECT_NE(d.kind, SmallLp::Optimal);
    }
    // With a target: reached exactly if the largest value is at least the target.
    const std::int64_t target = pick(-5, 5);
    const SmallLp t = maximize(A, b, c, target);
    ASSERT_NE(t.kind, SmallLp::GaveUp);
    if (t.kind == SmallLp::Reached) {
      EXPECT_TRUE(valid(t));
      EXPECT_GE(t.value, target * t.den);
      EXPECT_NE(r.kind, SmallLp::NoSolution);
      if (r.kind == SmallLp::Optimal) {
        EXPECT_GE(r.value, target * r.den);
      }
    } else {
      EXPECT_NE(r.kind, SmallLp::Unbounded);
      EXPECT_EQ(t.kind, r.kind);
      if (r.kind == SmallLp::Optimal) {
        EXPECT_LT(r.value, target * r.den);
      }
    }
  }
  EXPECT_GT(kinds[SmallLp::Optimal], 500);
  EXPECT_GT(kinds[SmallLp::Unbounded], 100);
  EXPECT_GT(kinds[SmallLp::NoSolution], 500);
}

TEST(SmallLp, GivesUpOnLargeNumbers) {
  EXPECT_EQ(maximize({{std::int64_t{1} << 62}}, {1}, {1}, std::nullopt).kind, SmallLp::GaveUp);
}

TEST(Sat, SaturatingArithmetic) {
  EXPECT_EQ((Sat::of(3) + Sat::of(4)).v, 7u);
  EXPECT_TRUE((Sat::of(UINT64_MAX) + Sat::of(1)).inf);
  EXPECT_TRUE((Sat::of(UINT64_MAX) * Sat::of(2)).inf);
  EXPECT_EQ((Sat::of(0) * Sat::infinite()).v, 0u);
  EXPECT_FALSE((Sat::of(0) * Sat::infinite()).inf);
  EXPECT_EQ(max(Sat::of(3), Sat::of(9)).v, 9u);
}

TEST(Sat, TreeNodes) {
  EXPECT_EQ(treeNodes(Sat::of(2), Sat::of(2)).v, 7u);    // 1 + 2 + 4
  EXPECT_EQ(treeNodes(Sat::of(3), Sat::of(2)).v, 13u);   // 1 + 3 + 9
  EXPECT_EQ(treeNodes(Sat::of(1), Sat::of(19)).v, 20u);  // linear recursion
  EXPECT_EQ(treeNodes(Sat::of(0), Sat::of(5)).v, 1u);
  EXPECT_TRUE(treeNodes(Sat::of(2), Sat::of(200)).inf);
}

TEST(Solver, Entailment) {
  SymbolTable t;
  SymId x = t.fresh("x", 0, 10), y = t.fresh("y");
  EXPECT_TRUE(entails(t, {}, le(sym(x), num(10))));  // from the symbol range
  EXPECT_FALSE(entails(t, {}, le(sym(x), num(9))));
  EXPECT_TRUE(entails(t, {lt(sym(y), sym(x))}, le(sym(y), num(9))));
  // Integer reasoning: 2y <= 1 and y >= 0 gives y = 0.
  EXPECT_TRUE(entails(t, {le(sym(y).scaled(2), num(1)), ge(sym(y), num(0))}, le(sym(y), num(0))));
  EXPECT_FALSE(entails(t, {}, le(LinExpr::poison(), num(0))));
}

TEST(Solver, Feasibility) {
  SymbolTable t;
  SymId x = t.fresh("x", 0, 10);
  EXPECT_TRUE(isFeasible(t, {ge(sym(x), num(5))}));
  EXPECT_FALSE(isFeasible(t, {ge(sym(x), num(11))}));
}

// for (i = 0; i < n; i += step) with 0 <= n <= N.
RankingProblem countingLoop(SymbolTable& t, std::int64_t N, std::int64_t step) {
  SymId n = t.fresh("n", 0, N), i = t.fresh("i");
  RankingProblem p;
  p.slots = 2;
  p.entry = {num(0), sym(n)};
  RankingProblem::Step s;
  s.pre = {sym(i), sym(n)};
  s.post = {sym(i) + num(step), sym(n)};
  s.premises = {ge(sym(i), num(0)), lt(sym(i), sym(n))};
  p.steps.push_back(s);
  return p;
}

TEST(Ranking, UnitStepIsExact) {
  SymbolTable t;
  auto r = synthesizeRanking(t, countingLoop(t, 100, 1));
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->bound, 100u);
}

TEST(Ranking, StrideGivesCeiling) {
  SymbolTable t;
  auto r = synthesizeRanking(t, countingLoop(t, 10, 4));
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->bound, 3u);  // ceil(10 / 4): i = 0, 4, 8
}

TEST(Ranking, NonTerminatingLoopHasNoPotential) {
  SymbolTable t;
  SymId i = t.fresh("i");
  RankingProblem p;
  p.slots = 1;
  p.entry = {num(0)};
  p.steps.push_back({{sym(i)}, {sym(i)}, {lt(sym(i), num(1))}});  // i unchanged
  EXPECT_FALSE(synthesizeRanking(t, p).has_value());
}

TEST(Ranking, UnboundedInputHasNoFiniteBound) {
  SymbolTable t;
  SymId n = t.fresh("n"), i = t.fresh("i");  // n has no range
  RankingProblem p;
  p.slots = 2;
  p.entry = {num(0), sym(n)};
  p.steps.push_back({{sym(i), sym(n)}, {sym(i) + num(1), sym(n)}, {lt(sym(i), sym(n))}});
  EXPECT_FALSE(synthesizeRanking(t, p).has_value());
}

TEST(Ranking, DeadLoopCostsNothing) {
  SymbolTable t;
  SymId i = t.fresh("i");
  RankingProblem p;
  p.slots = 1;
  p.entry = {num(0)};
  p.steps.push_back({{sym(i)}, {sym(i)}, {Constraint{num(1)}}});  // guard is false
  auto r = synthesizeRanking(t, p);
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->bound, 0u);
}

TEST(Ranking, TwoPathsNeedACommonPotential) {
  // while (x > 0 && y > 0) { either x--, or y-- } with x, y in [0, 5]: V = x + y.
  SymbolTable t;
  SymId x0 = t.fresh("x0", 0, 5), y0 = t.fresh("y0", 0, 5), x = t.fresh("x"), y = t.fresh("y");
  RankingProblem p;
  p.slots = 2;
  p.entry = {sym(x0), sym(y0)};
  std::vector<Constraint> guard = {gt(sym(x), num(0)), gt(sym(y), num(0))};
  p.steps.push_back({{sym(x), sym(y)}, {sym(x) - num(1), sym(y)}, guard});
  p.steps.push_back({{sym(x), sym(y)}, {sym(x), sym(y) - num(1)}, guard});
  auto r = synthesizeRanking(t, p);
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->bound, 9u);  // x + y - 1 at entry
}

TEST(SizePotential, BinarySplitIsLinear) {
  // f(lo, hi) with lo < hi: leaf if hi - lo <= 1, else f(lo, m) and f(m, hi), lo < m < hi.
  SymbolTable t;
  SymId lo = t.fresh("lo", 0, 100), hi = t.fresh("hi", 0, 100), m = t.fresh("m");
  SizeProblem p;
  p.slots = 2;
  p.entry = {sym(lo), sym(hi)};
  p.entryFacts = {lt(sym(lo), sym(hi))};
  std::vector<LinExpr> pre = {sym(lo), sym(hi)};
  p.paths.push_back({pre, {}, {lt(sym(lo), sym(hi)), le(sym(hi) - sym(lo), num(1))}});
  p.paths.push_back({pre,
                     {{sym(lo), sym(m)}, {sym(m), sym(hi)}},
                     {ge(sym(hi) - sym(lo), num(2)), lt(sym(lo), sym(m)), lt(sym(m), sym(hi))}});
  auto r = synthesizeSizePotential(t, p);
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->bound, 199u);  // 2 * (hi - lo) - 1 with hi - lo <= 100
}

TEST(SizePotential, UnboundedRecursionFails) {
  SymbolTable t;
  SymId n = t.fresh("n", 0, 10);
  SizeProblem p;
  p.slots = 1;
  p.entry = {sym(n)};
  p.paths.push_back({{sym(n)}, {{sym(n)}}, {}});  // f(n) calls f(n)
  EXPECT_FALSE(synthesizeSizePotential(t, p).has_value());
}

}  // namespace

// --- intervals ---------------------------------------------------------------

namespace {

TEST(Bounds, IntervalImpliedByFacts) {
  SymbolTable syms;
  LinExpr x = LinExpr::symbol(syms.fresh("x")), y = LinExpr::symbol(syms.fresh("y"));
  std::vector<Constraint> facts{ge(x, LinExpr::constant(2)), le(x, LinExpr::constant(5)),
                                ge(y, x), le(y, x + LinExpr::constant(3))};
  std::optional<Interval> b = boundsOf(syms, facts, y + x);
  ASSERT_TRUE(b.has_value());
  EXPECT_EQ(b->lo, std::optional<std::int64_t>(4));
  EXPECT_EQ(b->hi, std::optional<std::int64_t>(13));
}

TEST(Bounds, MissingEndsAndDeadStates) {
  SymbolTable syms;
  LinExpr x = LinExpr::symbol(syms.fresh("x"));
  std::optional<Interval> b = boundsOf(syms, {ge(x, LinExpr::constant(0))}, x);
  ASSERT_TRUE(b.has_value());
  EXPECT_EQ(b->lo, std::optional<std::int64_t>(0));
  EXPECT_FALSE(b->hi.has_value());
  // Contradictory facts: no interval at all.
  EXPECT_FALSE(boundsOf(syms, {ge(x, LinExpr::constant(1)), le(x, LinExpr::constant(0))}, x).has_value());
}

TEST(Bounds, VariableNoPremiseMentions) {
  // `z` occurs in no fact: `x + z` has no end on either side (answered without the optimiser,
  // which some Z3 versions do not stop on such an objective), unless the facts contradict.
  SymbolTable syms;
  LinExpr x = LinExpr::symbol(syms.fresh("x")), z = LinExpr::symbol(syms.fresh("z"));
  std::optional<Interval> b =
      boundsOf(syms, {ge(x, LinExpr::constant(0)), le(x, LinExpr::constant(5))}, x + z);
  ASSERT_TRUE(b.has_value());
  EXPECT_FALSE(b->lo.has_value());
  EXPECT_FALSE(b->hi.has_value());
  EXPECT_FALSE(boundsOf(syms, {ge(x, LinExpr::constant(1)), le(x, LinExpr::constant(0))}, x + z).has_value());
  // `x` alone keeps its ends.
  b = boundsOf(syms, {ge(x, LinExpr::constant(0)), le(x, LinExpr::constant(5))}, x);
  ASSERT_TRUE(b.has_value());
  EXPECT_EQ(b->hi, std::optional<std::int64_t>(5));
}

}  // namespace

// --- certificates (the checker's own operations, src/core/Cert.hpp) -------------

#include "core/Cert.hpp"
#include "core/PolyCert.hpp"
#include "core/PotSynth.hpp"

namespace {

using namespace crosscheck::cert;

TEST(Cert, SubstitutionMatchesTheChecker) {
  // e = -x0 + x1 <= 0; x0 := x0 + 1  gives  -x0 + x1 - 1 <= 0, vectors as in Lean.
  Lin e{{-1, 1}, {}, 0};
  Lin s = subst(e, 0, PExp{{1}, 1});
  EXPECT_EQ(s.sv, (Vec{-1, 1}));
  EXPECT_EQ(s.c, -1);
  EXPECT_EQ(negLin(PExp{{1, -1}, 1}).c, 0);
  EXPECT_EQ(ghost(PExp{{-1, 1}, 0}, 0, 1).lv, (Vec{-1}));
}

TEST(Cert, FarkasCertificates) {
  // i <= 0, -i <= 0, n - 10 <= 0  |-  n - i - 10 <= 0  with multipliers (0, 1, 1).
  Assn p{Lin{{1}, {}, 0}, Lin{{-1}, {}, 0}, Lin{{0, 1}, {}, -10}};
  std::optional<Farkas> f = farkas(p, Lin{{-1, 1}, {}, -10});
  ASSERT_TRUE(f.has_value());
  EXPECT_EQ(f->mu, 1u);
  EXPECT_EQ(f->lam, (std::vector<std::uint64_t>{0, 1, 1}));
  EXPECT_FALSE(farkas(p, Lin{{0, 1}, {}, -9}).has_value());  // n <= 9 does not follow
}

TEST(Cert, EliminationAndBounds) {
  // x - y <= 0, y - 5 <= 0: eliminating y gives x - 5 <= 0.
  Assn p{Lin{{1, -1}, {}, 0}, Lin{{0, 1}, {}, -5}};
  Assn q = eliminate(p, 1);
  ASSERT_EQ(q.size(), 1u);
  EXPECT_EQ(q[0], (Lin{{1}, {}, -5}));
  EXPECT_EQ(upperBound(p, PExp{{1}, 0}), std::optional<std::int64_t>(5));
  EXPECT_EQ(whileBound(10, 1, 1, 1), 21u);
  EXPECT_EQ(whileBound(-3, 2, 1, 1), 1u);
}

}  // namespace

TEST(NullSpace, AffineEqualities) {
  // x' = x - y, y' = y - z, z' = -z: the change is (-y, -z, -2z); w . change = 0 for every
  // x, y, z gives w = (0, -2, 1) up to scale (2y - z is preserved).
  // Rows: coefficient of y, of z in w . change.
  std::vector<std::vector<std::int64_t>> rows{{-1, 0, 0}, {0, -1, -2}};
  auto b = crosscheck::integerNullSpace(rows, 3);
  ASSERT_EQ(b.size(), 1u);
  EXPECT_EQ(b[0][0], 0);
  EXPECT_EQ(2 * b[0][2], -b[0][1]);
  EXPECT_TRUE(crosscheck::integerNullSpace({{1, 0}, {0, 1}}, 2).empty());
  EXPECT_EQ(crosscheck::integerNullSpace({}, 2).size(), 2u);
}

TEST(Cert, Tightened) {
  using crosscheck::cert::Lin;
  // 1 - 2y <= 0  ->  1 - y <= 0;  -2y + 0 <= 0 is already tight (no rounding).
  auto t = crosscheck::cert::tightened(Lin{{-2}, {}, 1});
  ASSERT_TRUE(t.has_value());
  EXPECT_EQ(t->sv, std::vector<std::int64_t>{-1});
  EXPECT_EQ(t->c, 1);
  EXPECT_FALSE(crosscheck::cert::tightened(Lin{{-2}, {}, 0}).has_value());
  auto u = crosscheck::cert::tightened(Lin{{3}, {}, -4});  // 3x <= 4  ->  x <= 1
  ASSERT_TRUE(u.has_value());
  EXPECT_EQ(u->c, -1);
}

// The amortised nest of Lean `PotChecker.nestCert` built with the plugin's structures for
// certificates with potentials: the JSON is written where CROSSCHECK_POT_OUT says (ctest
// `pot_certificates_accepted` then runs the Lean checker on it).
TEST(PotCert, NestJson) {
  using namespace crosscheck::cert;
  // (variables 0 and 1 are reserved by the comparison with the source: a = x2, b = x3)
  auto sh = [](Vec sv) { if (!sv.empty()) sv.insert(sv.begin(), {0, 0}); return sv; };
  auto L = [&](Vec sv, std::int64_t c) { return Lin{sh(std::move(sv)), {}, c}; };
  auto E = [&](Vec sv, std::int64_t c) { return PExp{sh(std::move(sv)), c}; };
  auto F = [](std::uint64_t mu, std::vector<std::uint64_t> lam) { return Farkas{mu, std::move(lam)}; };
  auto P = [&](std::int64_t c) { return L({5, 2}, c); };
  // a comparison `w + B <= A` under `prem`, certified by a tree of cases (Lean `potLeT`)
  auto C = [&](const Assn& prem, std::uint64_t w, const Lin& B, const Lin& A) {
    QCert q;
    q.poly = polyCertificate(prem, w, toPP({}, Pot(B)), toPP({}, Pot(A)));
    EXPECT_TRUE(q.poly != nullptr);
    return q;
  };
  const Lin x1 = L({-1, 0}, 1), x0 = L({-1, 0}, 0), y0 = L({0, -1}, 0), y1 = L({0, -1}, 1);
  const Lin xm = L({-1, 0}, -1), yp = L({0, 1}, 0), xp = L({1, 0}, 0);
  const Assn inv{L({-1, 0}, 0), L({0, -1}, 0)};
  auto mk = [](PNode n) { return std::make_shared<const PNode>(std::move(n)); };

  PNode innerAssign{PNode::Assign};
  innerAssign.w = 1; innerAssign.x = 3; innerAssign.a = E({0, 1}, -1);
  innerAssign.cert = C({x0, y1}, 1, P(0), P(1));
  PNode innerBody{PNode::Weaken};
  innerBody.pre = {L({-1, 0}, 0), L({0, -1}, 1)}; innerBody.pot = P(1);
  innerBody.post = inv; innerBody.potAfter = P(2);
  innerBody.certsPre = {F(1, {0, 1, 0}), F(1, {1, 0, 0})};
  innerBody.cert = C({y1, x0, y0}, 0, P(1), P(1));
  innerBody.certsPost = {F(1, {1, 0}), F(1, {0, 1})};
  innerBody.cert2 = C({x0, y0}, 0, P(2), P(2));
  innerBody.c1 = mk(innerAssign);
  PNode inner{PNode::While};
  inner.w = 1; inner.g = E({0, -1}, 1); inner.Ab = P(1);
  inner.cert = C({y1, x0, y0}, 1, P(1), P(2));
  inner.cert2 = C({yp, x0, y0}, 1, P(1), P(2));
  inner.c1 = mk(innerBody);
  PNode innerW{PNode::Weaken};
  innerW.pre = inv; innerW.pot = P(2);
  innerW.post = {L({0, 1}, 0), L({-1, 0}, 0), L({0, -1}, 0)}; innerW.potAfter = P(1);
  innerW.certsPre = {F(1, {1, 0, 0}), F(1, {0, 0, 1})};
  innerW.cert = C({x0, xm, y1}, 0, P(2), P(2));
  innerW.certsPost = {F(1, {0, 1, 0}), F(1, {0, 0, 1})};
  innerW.cert2 = C({yp, x0, y0}, 0, P(1), P(1));
  innerW.c1 = mk(inner);
  PNode decA{PNode::Assign};
  decA.w = 1; decA.x = 2; decA.a = E({1}, -1); decA.cert = C({x1, x0, y0}, 1, P(-1), P(0));
  PNode incB{PNode::Assign};
  incB.w = 0; incB.x = 3; incB.a = E({0, 1}, 1); incB.cert = C({x0, xm, y0}, 0, P(4), P(4));
  PNode seq2{PNode::Seq};
  seq2.c1 = mk(incB); seq2.mid = {L({-1, 0}, 0), L({-1, 0}, -1), L({0, -1}, 1)}; seq2.midPot = P(2);
  seq2.c2 = mk(innerW);
  PNode seq1{PNode::Seq};
  seq1.c1 = mk(decA); seq1.mid = {L({-1, 0}, 0), L({-1, 0}, -1), L({0, -1}, 0)}; seq1.midPot = P(4);
  seq1.c2 = mk(seq2);
  PNode outer{PNode::While};
  outer.w = 1; outer.g = E({-1, 0}, 1); outer.Ab = P(0);
  outer.cert = C({x1, x0, y0}, 1, P(0), P(1));
  outer.cert2 = C({xp, x0, y0}, 1, L({}, 0), P(1));
  outer.c1 = mk(seq1);

  const std::string json = potFileJson({potCertificateJson(
      "nest", {"?choice", "?cost", "a", "b"}, inv, P(1), {L({1, 0}, 0), L({-1, 0}, 0), L({0, -1}, 0)}, L({}, 0), outer,
      R"({"ret": 9, "body": {"j": "seq", "js": [{"j": "loop", "w": 1, "cs": [{"c": "cmp", "op": ">", "a": {"e": "var", "x": 2}, "b": {"e": "lit", "k": 0}}], "body": {"j": "seq", "js": [{"j": "basic", "s": {"s": "assign", "w": 1, "x": 2, "e": {"e": "sub", "a": {"e": "var", "x": 2}, "b": {"e": "lit", "k": 1}}}}, {"j": "basic", "s": {"s": "assign", "w": 0, "x": 3, "e": {"e": "add", "a": {"e": "var", "x": 3}, "b": {"e": "lit", "k": 1}}}}, {"j": "loop", "w": 1, "cs": [{"c": "cmp", "op": ">", "a": {"e": "var", "x": 3}, "b": {"e": "lit", "k": 0}}], "body": {"j": "seq", "js": [{"j": "basic", "s": {"s": "assign", "w": 1, "x": 3, "e": {"e": "sub", "a": {"e": "var", "x": 3}, "b": {"e": "lit", "k": 1}}}}]}}]}}]}})")});
  EXPECT_NE(json.find("\"format\":\"crosscheck-potential-certificates\""), std::string::npos);
  EXPECT_NE(json.find("\"node\":\"weaken\""), std::string::npos);
  if (const char* out = std::getenv("CROSSCHECK_POT_OUT")) {
    std::ofstream f(out);
    f << json;
  }
}

// A number from a potential (Lean `checkPot_num_le`): with `0 <= a, b <= 10`, the potential
// `max(0, 5a + 2b + 1)` is at most 71; with a multiplier `g0 <= 3` times `max(0, b)`, 30.
TEST(PotCert, NumericBound) {
  using namespace crosscheck::cert;
  const Assn range{Lin{{1, 0}, {}, -10}, Lin{{0, 1}, {}, -10}, Lin{{-1, 0}, {}, 0}, Lin{{0, -1}, {}, 0}};
  auto r = numericBound(range, Pot(Lin{{5, 2}, {}, 1}));
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->first, 71u);
  EXPECT_TRUE(r->second.poly != nullptr);  // a tree of cases
  // without an upper bound on b: no number
  EXPECT_FALSE(numericBound({range[0], range[2], range[3]}, Pot(Lin{{5, 2}, {}, 1})).has_value());
  // a product g0 * b, at most 3 * 10 = 30, proved as polynomials
  Assn withG = range;
  withG.push_back(Lin{{}, {1}, -3});
  Pot q;
  q.po.push_back({1, {Lin{{}, {1}, 0}, Lin{{0, 1}, {}, 0}}});
  r = numericBound(withG, q);
  ASSERT_TRUE(r.has_value());
  EXPECT_EQ(r->first, 30u);
  EXPECT_TRUE(r->second.poly != nullptr);
}
