// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// End-to-end tests of the analyser on small C++ programs. The cost figures in
// the comments are derived by hand from the cost model documented in
// clang-plugin/README.md (all weights 1).
#include <cstdio>

#include <gtest/gtest.h>

#include "test_support.hpp"

using namespace crosscheck;
using crosscheck::testing::anyAssumptionContains;
using crosscheck::testing::anyErrorContains;
using crosscheck::testing::check;

namespace {

const FunctionReport& fn(const Report& r, const char* name) {
  const FunctionReport* f = r.find(name);
  EXPECT_NE(f, nullptr) << "no report for " << name;
  static const FunctionReport empty;
  return f ? *f : empty;
}

// --- cost model ---------------------------------------------------------------

TEST(Cost, StraightLine) {
  // x + y: 1, * 2: 1, return: 1.
  Report r = check("CROSSCHECK_REALTIME int f(int x, int y) { return (x + y) * 2; }");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").wcet, 3u);
}

TEST(Cost, BranchTakesTheMaximum) {
  // test: 1 + 1; then: 3 assignments; else: 1 assignment; return: 1.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(int x) {
      int a = 0, b = 0, c = 0;           // 3
      if (x > 0) { a = 1; b = 2; c = 3; } // 2 + max(3, 1)
      else       { a = 4; }
      return a + b + c;                   // 3
    })");
  EXPECT_EQ(fn(r, "f").wcet, 3u + 2u + 3u + 3u);
}

TEST(Cost, GuardClauseIsNotAddedToTheRest) {
  // if (x < 0) return 0;   -> 2 + max(1, rest)
  // rest: return x * 2     -> 2
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(int x) {
      if (x < 0) return 0;
      return x * 2;
    })");
  EXPECT_EQ(fn(r, "f").wcet, 4u);
}

TEST(Cost, WeightsAreConfigurable) {
  Options o;
  ASSERT_TRUE(o.parse("weight-arith=10"));
  Report r = check("CROSSCHECK_REALTIME int f(int x, int y) { return (x + y) * 2; }", o);
  EXPECT_EQ(fn(r, "f").wcet, 21u);
}

TEST(Cost, CalleeCostIsAdded) {
  Report r = check(R"(
    static int twice(int x) { return x * 2; }           // 2
    CROSSCHECK_REALTIME int f(int x) { return twice(x) + 1; }  // call 1 + 2, + 1, return 1
    )");
  EXPECT_EQ(fn(r, "f").wcet, 5u);
}

// --- loops ----------------------------------------------------------------------

TEST(Loops, CountingLoopIsExact) {
  // init 1; 64 * (test 2 + body 3 + inc 2) + final test 2; s init 1; return 1.
  Report r = check(R"(
    CROSSCHECK_REALTIME int sum(const int* a, CROSSCHECK_RANGE(0, 64) int n) {
      int s = 0;
      for (int i = 0; i < n; ++i) s += a[i];
      return s;
    })");
  const FunctionReport& f = fn(r, "sum");
  EXPECT_TRUE(f.ok);
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_EQ(f.loops[0].bound, 64u);
  EXPECT_TRUE(f.loops[0].verified);
  EXPECT_EQ(f.wcet, 453u);
}

TEST(Loops, StrideGivesCeiling) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) {
      int s = 0;
      for (int i = 0; i < n; i += 4) ++s;
      return s;
    })");
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 3u);
}

TEST(Loops, CountingDown) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int n) {
      int s = 0;
      while (n > 0) { s += n; n -= 3; }
      return s;
    })");
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 34u);  // ceil(100 / 3)
}

TEST(Loops, DisequalityGuard) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 50) int n) {
      int s = 0;
      for (int i = 0; i != n; ++i) s += i;
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 50u);
}

TEST(Loops, DisequalityGuardThatCanBeJumpedOverIsRejected) {
  // i advances by 2: it may never be equal to n.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 50) int n) {
      int s = 0;
      for (int i = 0; i != n; i += 2) s += i;
      return s;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
  EXPECT_TRUE(anyErrorContains(fn(r, "f"), "cannot derive an iteration bound"));
}

TEST(Loops, NestedLoopsMultiply) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n, CROSSCHECK_RANGE(0, 20) int m) {
      int s = 0;
      for (int i = 0; i < n; ++i)
        for (int j = 0; j < m; ++j) ++s;
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_EQ(f.loops.size(), 2u);
  EXPECT_EQ(f.loops[0].bound, 10u);
  EXPECT_EQ(f.loops[1].bound, 20u);
  // inner: 1 + 20 * (2 + 2 + 2) + 2 = 123; outer: 1 + 10 * (2 + 123 + 2) + 2; s: 1; return: 1.
  EXPECT_EQ(f.wcet, 1u + 1u + 10u * 127u + 2u + 1u);
}

TEST(Loops, TriangularLoopUsesOuterInvariant) {
  // The inner bound n - i needs the invariant i >= 0.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) {
      int s = 0;
      for (int i = 0; i < n; ++i)
        for (int j = i; j < n; ++j) ++s;
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  ASSERT_EQ(f.loops.size(), 2u);
  EXPECT_EQ(f.loops[1].bound, 10u);
}

TEST(Loops, BranchInBodyNeedsACommonPotential) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 5) int x, CROSSCHECK_RANGE(0, 5) int y, const int* a) {
      int s = 0;
      while (x > 0 && y > 0) {
        if (a[s]) --x; else --y;
        ++s;
      }
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 9u);
}

TEST(Loops, UnboundedInputIsRejected) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(const int* a) {
      int i = 0;
      while (a[i] != 0) ++i;
      return i;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_TRUE(anyErrorContains(fn(r, "f"), "cannot derive an iteration bound"));
}

TEST(Loops, NonTerminatingLoopIsRejected) {
  // The paper's "infinite while loop" example.
  Report r = check(R"(
    CROSSCHECK_REALTIME void f() {
      int i = 0;
      while (i != 1) { i = 0; }
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Loops, AnnotatedBoundIsAnAssumption) {
  Report r = check(R"(
    bool ready();
    CROSSCHECK_COST(2) bool ready();
    CROSSCHECK_REALTIME int f() {
      int n = 0;
      while (ready()) {
        CROSSCHECK_LOOP_BOUND(16);
        ++n;
      }
      return n;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 16u);
  EXPECT_FALSE(f.loops.at(0).verified);
  EXPECT_TRUE(anyAssumptionContains(f, "runs at most 16 times"));
  EXPECT_TRUE(anyAssumptionContains(f, "CROSSCHECK_COST"));
}

TEST(Loops, BoundedAttributeOnLoopVariable) {
  Report r = check(R"(
    struct Buffer { CROSSCHECK_COST(1) unsigned size() const; };
    CROSSCHECK_REALTIME unsigned f(const Buffer& b) {
      unsigned s = 0;
      for (CROSSCHECK_BOUNDED(128) unsigned i = 0; i < b.size(); ++i) s += i;
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 128u);
  EXPECT_FALSE(f.loops.at(0).verified);
}

TEST(Loops, DerivedBoundBeatsALooserAnnotation) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f() {
      int s = 0;
      for (CROSSCHECK_BOUNDED(1000) int i = 0; i < 8; ++i) ++s;
      return s;
    })");
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 8u);
  EXPECT_TRUE(fn(r, "f").loops.at(0).verified);
}

TEST(Loops, AssumeMakesABoundProvable) {
  Report r = check(R"(
    CROSSCHECK_COST(4) int read_length();
    CROSSCHECK_REALTIME int f() {
      int n = read_length();
      CROSSCHECK_ASSUME(n <= 32);
      int s = 0;
      for (int i = 0; i < n; ++i) ++s;
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 32u);
  EXPECT_TRUE(f.loops.at(0).verified);
  EXPECT_TRUE(anyAssumptionContains(f, "CROSSCHECK_ASSUME"));
}

TEST(Loops, ClampedInputIsBoundedWithoutAssumption) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(int n, const int* a) {
      if (n > 8) n = 8;
      int s = 0;
      for (int i = 0; i < n; ++i) s += a[i];
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 8u);
  EXPECT_TRUE(f.assumptions.empty());
}

TEST(Loops, BreakAddsOnePartialIteration) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int find(const int* a, int key) {
      for (int i = 0; i < 10; ++i)
        if (a[i] == key) return i;
      return -1;
    })");
  const FunctionReport& f = fn(r, "find");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 10u);
}

TEST(Loops, DoWhile) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 20) int n) {
      int s = 0;
      do { s += n; --n; } while (n > 0);
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 20u);  // executions of the body (the first one included)
}

TEST(Loops, UnsignedCountdownThatWrapsIsRejected) {
  // `i >= 0` is always true for an unsigned variable: the loop never ends.
  Report r = check(R"(
    CROSSCHECK_REALTIME unsigned f(CROSSCHECK_RANGE(0, 10) unsigned n) {
      unsigned s = 0;
      for (unsigned i = n; i >= 0; --i) s += i;
      return s;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Loops, RangeForOverFixedArray) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(const int (&a)[12]) {
      int s = 0;
      for (int x : a) s += x;
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 12u);
}

TEST(Loops, SwitchInsideLoop) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(const int* op, CROSSCHECK_RANGE(0, 30) int n) {
      int acc = 0;
      for (int i = 0; i < n; ++i) {
        switch (op[i]) {
          case 0: acc += 1; break;
          case 1: acc -= 1; break;
          default: acc = 0; break;
        }
      }
      return acc;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 30u);
}

TEST(Loops, ContinueInSwitchThatSkipsTheIncrementIsRejected) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(const int* op, CROSSCHECK_RANGE(0, 30) int n) {
      int i = 0;
      while (i < n) {
        switch (op[i]) { case 0: continue; default: break; }
        ++i;
      }
      return i;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

// --- soundness regressions: loops that must NOT be given a bound -----------------

struct RejectCase {
  const char* name;
  const char* body;  // body of `int f(RANGE(0,9) int n, RANGE(0,9) int m, const int* c)`
};

class Unsound : public ::testing::TestWithParam<RejectCase> {};

TEST_P(Unsound, IsRejected) {
  std::string code = std::string("CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 9) int n, "
                                 "CROSSCHECK_RANGE(0, 9) int m, const int* c) {") +
                     GetParam().body + "}";
  Report r = check(code);
  EXPECT_FALSE(fn(r, "f").ok);
  EXPECT_FALSE(fn(r, "f").bounded);
}

INSTANTIATE_TEST_SUITE_P(
    Loops, Unsound,
    ::testing::Values(
        RejectCase{"ConditionalProgress", "int i = 0; while (i < n) { if (c[i]) i++; } return i;"},
        RejectCase{"MovingTarget", "int s = 0; for (int i = 0; i < n; i++) { n++; s++; } return s;"},
        RejectCase{"UnsignedWrap", "int s = 0; for (unsigned i = 10; i < 20; i -= 1) s++; return s;"},
        RejectCase{"StepMayBeZero", "int i = 0; while (i < n) i += m; return i;"},
        RejectCase{"AliasedBound",
                   "int k = 10; int* p = &k; int s = 0; for (int i = 0; i < k; i++) { (*p)++; s++; } return s;"},
        RejectCase{"InnerLoopUndoesProgress",
                   "int s = 0; for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) { i--; s++; } return s;"},
        RejectCase{"ContinueSkipsIncrement",
                   "int i = 0; while (i < n) { if (c[i]) continue; i++; } return i;"},
        RejectCase{"DoWhileDiverges", "int i = 0; do { i--; } while (i < n); return i;"},
        RejectCase{"CounterReset", "for (int i = 0; i < n; i++) { if (c[i]) i = 0; } return 0;"},
        RejectCase{"SwitchCaseWithoutProgress",
                   "int i = 0; while (i < n) { switch (c[i]) { case 1: i++; break; case 2: break; } } return i;"},
        RejectCase{"BoundGrowsInBody",
                   "int i = 0; while (i < n) { i++; if (c[i]) n = n + 2; } return i;"},
        RejectCase{"AssignmentThatIsNotAnIncrement",
                   "int x = 0; while (x < n) { if (c[x]) break; x = m - x; } "
                   "int s = 0; while (x != n) { x = x + 1; s++; } return s;"},
        RejectCase{"BoundFromIntLimitOnly", "int i = 0; while (c[i] != 0) ++i; return i;"}),
    [](const ::testing::TestParamInfo<RejectCase>& info) { return std::string(info.param.name); });

TEST(Loops, StepWithPositiveLowerBound) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 9) int n, CROSSCHECK_RANGE(1, 5) int step) {
      int i = 0;
      while (i < n) i += step;
      return i;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 9u);
}

TEST(Loops, InfiniteLoopWithBreak) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 9) int n) {
      int i = 0;
      while (true) { if (i >= n) break; i++; }
      return i;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 10u);  // executions of the body: the 10th breaks
}

TEST(Loops, ManyPathsAreJoined) {
  // 2^6 paths through the body: more than the path budget, so they are joined.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 90) int n, const int* c) {
      int i = 0;
      while (i < n) {
        if (c[0]) i += 1; else i += 2;
        if (c[1]) i += 1; else i += 2;
        if (c[2]) i += 1; else i += 2;
        if (c[3]) i += 1; else i += 2;
        if (c[4]) i += 1; else i += 2;
        if (c[5]) i += 1; else i += 2;
      }
      return i;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 15u);  // ceil(90 / 6)
}

// --- calling contexts -------------------------------------------------------------
// A callee is analysed again with the intervals of its arguments at the call
// site (Lean: `call_bound_of_context`). `cnt` alone has no bound.

const char* kCnt = "static int cnt(int n) { int s = 0; for (int i = 0; i < n; i++) s++; return s; }\n";

TEST(Contexts, ConstantArgumentBoundsTheCallee) {
  Report r = check(std::string(kCnt) + "CROSSCHECK_REALTIME int f() { return cnt(8); }");
  EXPECT_TRUE(fn(r, "f").ok);
  // Same cost as with the range declared on the parameter.
  Report d = check("static int cnt(CROSSCHECK_RANGE(8, 8) int n) { int s = 0; "
                   "for (int i = 0; i < n; i++) s++; return s; }\n"
                   "CROSSCHECK_REALTIME int f() { return cnt(8); }");
  EXPECT_EQ(fn(r, "f").wcet, fn(d, "f").wcet);
  EXPECT_TRUE(fn(r, "f").assumptions.empty());
}

TEST(Contexts, ArgumentRangeComesFromTheCallersFacts) {
  Report r = check(std::string(kCnt) +
                   "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 5) int n) { return cnt(n + 1); }");
  EXPECT_TRUE(fn(r, "f").ok);
  Report d = check("static int cnt(CROSSCHECK_RANGE(1, 6) int n) { int s = 0; "
                   "for (int i = 0; i < n; i++) s++; return s; }\n"
                   "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 5) int n) { return cnt(n + 1); }");
  EXPECT_EQ(fn(r, "f").wcet, fn(d, "f").wcet);
}

TEST(Contexts, CallInALoopUsesTheHullOfAllIterations) {
  // i ranges over [0, 8]: the callee must be bounded for 8, not for the
  // value of one iteration.
  const char* caller = "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 9) int n) {"
                       "  int s = 0; for (int i = 0; i < n; i++) s += cnt(i); return s; }";
  Report r = check(std::string(kCnt) + caller);
  EXPECT_TRUE(fn(r, "f").ok);
  Report d = check(std::string("static int cnt(CROSSCHECK_RANGE(0, 8) int n) { int s = 0; "
                               "for (int i = 0; i < n; i++) s++; return s; }\n") + caller);
  EXPECT_EQ(fn(r, "f").wcet, fn(d, "f").wcet);
}

TEST(Contexts, TwoPathsToOneCallAreJoined) {
  const char* caller = "CROSSCHECK_REALTIME int f(bool b) { int k = 3; if (b) k = 7; return cnt(k); }";
  Report r = check(std::string(kCnt) + caller);
  EXPECT_TRUE(fn(r, "f").ok);
  Report d = check(std::string("static int cnt(CROSSCHECK_RANGE(3, 7) int n) { int s = 0; "
                               "for (int i = 0; i < n; i++) s++; return s; }\n") + caller);
  EXPECT_EQ(fn(r, "f").wcet, fn(d, "f").wcet);
}

TEST(Contexts, ReportGivesTheInContextBounds) {
  Options o;
  o.analyzeAll = true;
  ASSERT_TRUE(o.parse("entry=f"));
  Report r = check(std::string(kCnt) + "int f() { return cnt(8) + cnt(3); }", o);
  const FunctionReport& c = fn(r, "cnt");
  EXPECT_FALSE(c.ok);  // alone, `n` is unbounded
  ASSERT_EQ(c.loops.size(), 1u);
  EXPECT_FALSE(c.loops[0].verified);
  ASSERT_TRUE(c.loops[0].inContext.has_value());
  EXPECT_EQ(*c.loops[0].inContext, 8u);
  EXPECT_EQ(c.contexts, 2u);
  EXPECT_TRUE(fn(r, "f").ok);
}

// A function that calls itself, passing a parameter along unchanged: that parameter has the
// outside call's value in every activation, so its range from the call site holds throughout.
TEST(Contexts, PassedThroughParameterOfARecursiveCallee) {
  Report r = check(R"(
    static int walk(CROSSCHECK_RANGE(0, 5) int n, int k) {
      if (n <= 0) return 0;
      int s = 0;
      for (int i = 0; i < k; i++) s++;
      return s + walk(n - 1, k);
    }
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 5) int n) { return walk(n, 8); })");
  EXPECT_TRUE(fn(r, "f").bounded);
}

// A parameter that only shrinks along the calls of itself keeps the caller's upper end in every
// activation: down(5) recurses at most 5 times.
TEST(Contexts, ShrinkingParameterOfARecursiveCallee) {
  Report r = check(R"(
    static int down(int n) { return n <= 0 ? 0 : 1 + down(n - 1); }
    CROSSCHECK_REALTIME int f() { return down(5); })");
  EXPECT_TRUE(fn(r, "f").bounded);
}

struct ContextRejectCase {
  const char* name;
  const char* code;  // defines CROSSCHECK_REALTIME f
};

class UnsoundContext : public ::testing::TestWithParam<ContextRejectCase> {};

TEST_P(UnsoundContext, IsRejected) {
  Report r = check(GetParam().code);
  EXPECT_FALSE(fn(r, "f").ok);
  EXPECT_FALSE(fn(r, "f").bounded);
}

INSTANTIATE_TEST_SUITE_P(
    Calls, UnsoundContext,
    ::testing::Values(
        ContextRejectCase{"UnboundedArgument",
                          "static int cnt(int n) { int s = 0; for (int i = 0; i < n; i++) s++; return s; }\n"
                          "CROSSCHECK_REALTIME int f(int n) { return cnt(n); }"},
        ContextRejectCase{"ArgumentUnknownInALoop",
                          "static int cnt(int n) { int s = 0; for (int i = 0; i < n; i++) s++; return s; }\n"
                          "CROSSCHECK_REALTIME int f(const int* c) { int s = 0, k = 1;"
                          "  for (int i = 0; i < 4; i++) { s += cnt(k); k += c[i]; } return s; }"},
        ContextRejectCase{"ArgumentWrapsInConversion",
                          "static int cnt(unsigned n) { int s = 0; for (unsigned i = 0; i < n; i++) s++; return s; }\n"
                          "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1, 3) int n) { return cnt(n); }"},
        // the argument grows at each call of itself (n + 1): the caller's upper end of n is not
        // kept, so the loop over n gets no bound
        ContextRejectCase{"RecursiveCalleeGrowsTheParameter",
                          "static int h(int n, CROSSCHECK_RANGE(0, 3) int k) { if (k <= 0) return 0; int s = 0;"
                          "  for (int i = 0; i < n; i++) s++; return s + h(n + 1, k - 1); }\n"
                          "CROSSCHECK_REALTIME int f() { return h(5, 3); }"},
        // the parameter changes at the call of itself: no context for it
        ContextRejectCase{"RecursiveCalleeChangesTheParameter",
                          "static int walk(CROSSCHECK_RANGE(0, 5) int n, int k) { if (n <= 0) return 0; int s = 0;"
                          "  for (int i = 0; i < k; i++) s++; return s + walk(n - 1, k + 1); }\n"
                          "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 5) int n) { return walk(n, 8); }"},
        // the parameter is written in the body: no context for it
        ContextRejectCase{"RecursiveCalleeWritesTheParameter",
                          "static int walk(CROSSCHECK_RANGE(0, 5) int n, int k) { if (n <= 0) return 0; k = k * 2; int s = 0;"
                          "  for (int i = 0; i < k; i++) s++; return s + walk(n - 1, k); }\n"
                          "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 5) int n) { return walk(n, 8); }"},
        ContextRejectCase{"CalleeThroughUnknownGlobal",
                          "int g;\n"
                          "static int cnt(int n) { int s = 0; for (int i = 0; i < n; i++) s++; return s; }\n"
                          "CROSSCHECK_REALTIME int f() { return cnt(g); }"},
        ContextRejectCase{"OnlyOneSideKnown",
                          "static int cnt(int n) { int s = 0; for (int i = 0; i < n; i++) s++; return s; }\n"
                          "CROSSCHECK_REALTIME int f(int n) { if (n < 0) return 0; return cnt(n); }"}),
    [](const ::testing::TestParamInfo<ContextRejectCase>& info) { return std::string(info.param.name); });

// --- logarithmic potentials (Lean log_ranking_bound) ----------------------------------

TEST(Loops, LogarithmicHalving) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 1000) int n) {
      int k = 0;
      while (n > 0) { n >>= 1; k++; }
      return k;
    }
    CROSSCHECK_REALTIME int g(CROSSCHECK_RANGE(1, 1000) int n) {
      int k = 0;
      while (n > 1) { n = n / 4; k++; }
      return k;
    })");
  ASSERT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops[0].bound, 10u);  // floor(log2 1000) + 1
  EXPECT_EQ(fn(r, "f").loops[0].potential, "log2(n)");
  ASSERT_TRUE(fn(r, "g").ok);
  EXPECT_EQ(fn(r, "g").loops[0].bound, 5u);   // floor(log4 1000) + 1
}

TEST(Loops, LogarithmicUnsignedAndGrowing) {
  Report r = check(R"(
    #include <stdint.h>
    CROSSCHECK_REALTIME uint32_t q(CROSSCHECK_RANGE(0, 4096) uint32_t len) {
      uint32_t s = 0;
      for (uint32_t k = len; k > 1U; k >>= 2U) s++;
      return s;
    }
    CROSSCHECK_REALTIME int g(CROSSCHECK_RANGE(1, 1000) int n) {
      int s = 0;
      for (int len = 1; len < n; len <<= 1) s++;
      return s;
    }
    CROSSCHECK_REALTIME int h(CROSSCHECK_RANGE(1, 4096) int n) {
      int k = 0, max = 2;
      while (n > max) { max = max << 1; k++; }
      return k;
    })");
  ASSERT_TRUE(fn(r, "q").ok);
  EXPECT_EQ(fn(r, "q").loops[0].bound, 7u);   // floor(log4 4096) + 1
  ASSERT_TRUE(fn(r, "g").ok);
  EXPECT_EQ(fn(r, "g").loops[0].bound, 10u);  // len <= 999 under the test: floor(log2 999) + 1 (1, 2, ..., 512)
  ASSERT_TRUE(fn(r, "h").ok);
  EXPECT_LE(fn(r, "h").loops[0].bound, 12u);
}

// Lexicographic arguments with a bounded inner counter are affine potentials once the
// bounds of the inner counter are invariants (Paper I, prop:lex-log (1)).
TEST(Loops, LexicographicWithBoundedInnerCounter) {
  Report r = check(R"(
    CROSSCHECK_COST(1) int nd(void);
    CROSSCHECK_REALTIME int reset(CROSSCHECK_RANGE(0, 100) int n, CROSSCHECK_RANGE(0, 50) int m) {
      int i = 0, j = 0, c = 0;
      while (i < n) { if (j < m) j++; else { j = 0; i++; } c++; }
      return c;
    }
    CROSSCHECK_REALTIME int refill(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 50) int y) {
      int c = 0;
      while (x > 0 && y > 0) { if (nd()) x--; else { y--; x = 100; } c++; }
      return c;
    }
    CROSSCHECK_REALTIME int twophase(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 50) int y) {
      int c = 0;
      while (x > 0) { if (y > 0) y--; else x--; c++; }
      return c;
    }
    CROSSCHECK_REALTIME int down_up(CROSSCHECK_RANGE(0, 100) int n) {
      int i = n, j = 0, c = 0;
      while (i > 0) { if (j > 0) j--; else { i--; j = i; } c++; }
      return c;
    })");
  ASSERT_TRUE(fn(r, "reset").ok);
  EXPECT_EQ(fn(r, "reset").loops[0].bound, 5100u);     // n (m + 1), reached
  ASSERT_TRUE(fn(r, "refill").ok);
  EXPECT_EQ(fn(r, "refill").loops[0].bound, 5000u);    // reached by x = 100, y = 50
  ASSERT_TRUE(fn(r, "twophase").ok);
  EXPECT_EQ(fn(r, "twophase").loops[0].bound, 150u);   // x + y
  ASSERT_TRUE(fn(r, "down_up").ok);
  EXPECT_GE(fn(r, "down_up").loops[0].bound, 5050u);   // 5050 iterations for n = 100
}

// Must not be reported as 0 executions: the body of the outer loop starts once and never
// ends (the inner loop does not terminate). Found by tests/fuzz_bounds.py.
// Option `budget`: with no budget left the search is cut short; whatever is still
// bounded must be bounded soundly, and the report says the budget ran out.
TEST(Budget, ExhaustedSearchStaysSound) {
  Options o;
  ASSERT_TRUE(o.parse("budget=1"));
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 20) int n) {
      int s = 0;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
          for (int k = 0; k < j; k++) s++;
      return s;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.budgetExhausted);
  if (f.bounded) {
    ASSERT_EQ(f.loops.size(), 3u);
    for (const LoopReport& l : f.loops)
      if (l.verified) { EXPECT_GE(l.bound, 19u); }
  }
  Options unlimited;
  ASSERT_TRUE(unlimited.parse("budget=0"));
  Report full = check(R"(
    CROSSCHECK_REALTIME int g(CROSSCHECK_RANGE(0, 20) int n) {
      int s = 0;
      for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) s++;
      return s;
    })", unlimited);
  EXPECT_FALSE(fn(full, "g").budgetExhausted);
  EXPECT_TRUE(fn(full, "g").bounded);
}

// Option `cert-budget`: once the generator's work budget is spent, it stops with no
// certificate and says why; with a large budget the same function gets one. The work is
// counted, so the point where it stops does not depend on the machine.
TEST(Budget, CertificateBudgetSpent) {
  const char* src = R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 20) int n) {
      int s = 0;
      for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) s++;
      return s;
    })";
  Options tiny;
  ASSERT_TRUE(tiny.parse("certificates=unused.json"));
  tiny.certificatesPath.clear();
  ASSERT_TRUE(tiny.parse("cert-budget=1"));
  const Report rt = check(src, tiny);
  const FunctionReport& t = fn(rt, "f");
  EXPECT_TRUE(t.bounded);
  EXPECT_NE(t.certificate, "emitted");
  EXPECT_TRUE(t.certBudgetSpent);
  EXPECT_NE(t.certificate.find("budget spent"), std::string::npos) << t.certificate;
  Options big;
  ASSERT_TRUE(big.parse("certificates=unused.json"));
  big.certificatesPath.clear();
  const Report rb = check(src, big);
  const FunctionReport& b = fn(rb, "f");
  EXPECT_EQ(b.certificate, "emitted");
  EXPECT_FALSE(b.certBudgetSpent);
  EXPECT_GT(b.certWork, 0u);
}

// A static local is initialised once, before the first call: at each call its value is
// whatever the previous calls left, so a loop bounded by a static counter that grows from
// call to call has no bound (the analysis once re-ran the initialiser at every call).
// Pointers are followed as addresses: moving by elements, compared inside one array (an
// assumption of the report). A pointer walking an array is bounded; two pointers that meet too.
TEST(Loops, PointerWalksArray) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(const int *a, int n) {
      CROSSCHECK_REQUIRE(n >= 0 && n <= 100);
      int s = 0;
      for (const int *p = a; p < a + n; p++) s += *p;
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
  bool stated = false;
  for (const std::string& a : f.assumptions) stated = stated || a.find("same array") != std::string::npos;
  EXPECT_TRUE(stated);
}

TEST(Loops, PointersMeet) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, int n) {
      CROSSCHECK_REQUIRE(n >= 1 && n <= 100);
      char *pi = a, *pj = a + n;
      int k = 0;
      while (pi < pj) { pi++; pj--; k++; }
      return k;
    })");
  EXPECT_TRUE(fn(r, "f").bounded);
}

// A variable set on two paths (`n = n - j - 1`, `n = j`) with no direction in the syntax: the
// invariant "never above its value at the loop's entry" is proposed and proved, so a callee's
// precondition n <= 1000 holds at each call (quicksort's size).
TEST(Loops, NeverGrowsOnTwoPaths) {
  Report r = check(R"(
    static int use(int n) { CROSSCHECK_REQUIRE(n <= 1000); return n; }
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 1000) int n, int k) {
      int s = 0;
      while (n > 1) {
        int j = k;
        if (j < 0) j = 0;
        if (j > n - 1) j = n - 1;
        n = n - j - 1;
        if (j >= n) { s += use(j); } else { s += use(n); n = j; }
      }
      return s;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.errors.empty()) << f.errors.front();
  EXPECT_TRUE(f.bounded);
}

// A factor pinned to one number by the facts multiplies like a constant.
TEST(Loops, ProductWithAPinnedFactor) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n, int k) {
      CROSSCHECK_REQUIRE(k == 3);
      int s = 0;
      for (int i = 0; i < n * k; i++) s++;
      return s;
    })");
  ASSERT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops[0].bound, 30u);
}

// Pointers that never reach their end must not get a bound.
TEST(Unsound, PointerNeverMoves) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, int n) {
      CROSSCHECK_REQUIRE(n >= 1 && n <= 100);
      char *p = a;
      int k = 0;
      while (p < a + n) k++;
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

TEST(Unsound, PointerMovesAway) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, int n) {
      CROSSCHECK_REQUIRE(n >= 1 && n <= 100);
      char *p = a + n;
      int k = 0;
      while (p > a) { p++; k++; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Steps of two elements, stopping only on equality: with n odd the end is skipped.
TEST(Unsound, PointerStepSkipsEnd) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(int *a, int n) {
      CROSSCHECK_REQUIRE(n >= 1 && n <= 100);
      int k = 0;
      for (int *p = a; p != a + n; p += 2) k++;
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Pointers moved in steps of a size known at run time (`es`, as in a sort routine for elements
// of any size): followed as counts of steps.
TEST(Loops, PointerStepsOfARuntimeSize) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, unsigned long n, unsigned long es) {
      CROSSCHECK_REQUIRE(n <= 100 && es >= 1 && es <= 64);
      char *p = a, *end = a + n * es;
      int k = 0;
      while (p < end) { p += es; k++; }
      return k;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_EQ(f.loops[0].bound, 100u);
}

// `(p - a) / es` is the number of steps between them (here at most n - 1).
TEST(Loops, StepsBetweenPointersOfARuntimeSize) {
  Report r = check(R"(
    CROSSCHECK_COST(5) int g(const char *p);
    CROSSCHECK_REALTIME int f(char *a, unsigned long n, unsigned long es) {
      CROSSCHECK_REQUIRE(n >= 2 && n <= 100 && es >= 1 && es <= 64);
      char *p = a + n * es;
      do p -= es; while (p > a && g(p) > 0);
      unsigned long j = (p - a) / es;
      int k = 0;
      for (unsigned long i = 0; i < j; i++) k++;
      return k;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_EQ(f.loops.size(), 2u);
  EXPECT_EQ(f.loops.back().bound, 99u);  // the `for` loop (the loops are sorted by line)
}

// TACLeBench's quicksort: the pivot from a call (only passed on, then overwritten), pointers
// in steps of `es`, the function calling itself in its loop on one part and going on with the
// other: the activations counted through the visits of the loop's head.
TEST(Recursion, QuicksortWithPointersInStepsOfARuntimeSize) {
  Report r = check(R"(
    CROSSCHECK_COST(5) int cmp(const char *p, const char *q);
    CROSSCHECK_COST(20) char *pivot(char *a, unsigned long n, unsigned long es);
    void swapi(char *a, char *b, unsigned long es) {
      for (unsigned long i = 0; i < es; i++) { char t = a[i]; a[i] = b[i]; b[i] = t; }
    }
    void sortv(char *a, unsigned long n, unsigned long es) {
      unsigned long j;
      char *pi, *pj, *pn;
      while (n > 1) {
        if (n > 10) pi = pivot(a, n, es);
        else pi = a + (n >> 1) * es;
        swapi(a, pi, es);
        pi = a;
        pn = a + n * es;
        pj = pn;
        while (1) {
          do pi += es; while ((pi < pn) && (cmp(pi, a) < 0));
          do pj -= es; while ((pj > a) && (cmp(pj, a) > 0));
          if (pj < pi) break;
          swapi(pi, pj, es);
        }
        swapi(a, pj, es);
        j = (pj - a) / es;
        n = n - j - 1;
        if (j >= n) {
          sortv(a, j, es);
          a += (j + 1) * es;
        } else {
          sortv(a + (j + 1) * es, n, es);
          n = j;
        }
      }
    }
    char v[100 * 12];
    CROSSCHECK_REALTIME void f(void) { sortv(v, 100, 12); })");
  EXPECT_TRUE(fn(r, "f").bounded);
}

// The activations of a function calling itself in a loop, counted through the visits of the
// loop's head: each visit pays for the activations it calls and for the next visit.
TEST(Recursion, CallsInALoopOnParts) {
  Report r = check(R"(
    static int g(unsigned n) {
      int s = 0;
      while (n > 1) { unsigned j = n / 2; s += g(j); n = n - j - 1; }
      return s + 1;
    }
    CROSSCHECK_REALTIME int f(void) { return g(50); })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
}

// A function calling itself in a loop with the same argument: never returns.
TEST(Unsound, RecursionInALoopDoesNotShrink) {
  Report r = check(R"(
    static int g(unsigned n) {
      int s = 0;
      while (n > 1) { s += g(n); n = n - 1; }
      return s + 1;
    }
    CROSSCHECK_REALTIME int f(void) { return g(50); })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// es may be 0: the pointer never moves.
TEST(Unsound, PointerStepsOfASizeThatMayBeZero) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, unsigned long n, unsigned long es) {
      CROSSCHECK_REQUIRE(n >= 1 && n <= 100 && es <= 64);
      char *p = a, *end = a + n * es;
      int k = 0;
      while (p < end) { p += es; k++; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// A pointer from a call, compared afterwards: not a count of steps from `a`.
TEST(Unsound, PointerFromACallInStepsOfARuntimeSize) {
  Report r = check(R"(
    CROSSCHECK_COST(5) char *g(char *a);
    CROSSCHECK_REALTIME int f(char *a, unsigned long n, unsigned long es) {
      CROSSCHECK_REQUIRE(n <= 100 && es >= 1 && es <= 64);
      char *p = a, *end = a + n * es;
      int k = 0;
      p = g(a);
      while (p < end) { p += es; k++; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// n * es may wrap around: `a + n * es` is then not n steps from `a`.
TEST(Unsound, PointerStepsWhoseProductMayWrap) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, unsigned long n, unsigned long es) {
      CROSSCHECK_REQUIRE(es >= 1 && es <= 64);
      char *p = a, *end = a + n * es;
      int k = 0;
      while (p < end && k < 1000) { p += es; k++; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

// p below a: the unsigned division of a negative difference is a huge number.
TEST(Unsound, StepsBetweenPointersNegative) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(char *a, unsigned long n, unsigned long es) {
      CROSSCHECK_REQUIRE(n <= 100 && es >= 1 && es <= 64);
      char *p = a;
      p -= es;
      unsigned long j = (p - a) / es;
      int k = 0;
      for (unsigned long i = 0; i < j; i++) k++;
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

TEST(Unsound, StaticLocalCounterGrowsAcrossCalls) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(void) {
      static int n = 0;
      n++;
      int s = 0;
      for (int i = 0; i < n; i++) s++;
      return s;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_FALSE(f.bounded);
  EXPECT_NE(f.certificate, "emitted");
}

// A loop with four cases (two conditions: `x <= y` and the sign of `y`) must not be bounded
// when it does not end: where `x < y` both grow, so `x - y` never changes.
TEST(Unsound, FourCasesWithoutDescent) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
      int s = 0;
      while (x != y) {
        if (x > y) { x--; if (y > 0) y--; else if (y < 0) y++; }
        else { x++; y++; }
        s++;
      }
      return s;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Four cases: `x` walks to `y` while `y` walks to 0. One condition is not enough (neither the
// sign of `x - y` nor that of `y` alone gives a potential); the two together do (Lean `whileP`).
TEST(LoopCases, FourCases) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
      int s = 0;
      while (x != y) {
        if (x > y) { x--; if (y > 0) y--; else if (y < 0) y++; }
        else { x++; }
        s++;
      }
      return s;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
  EXPECT_EQ(f.certificate, "emitted");
}

// A test `a || b` of disequalities: certified as a loop with cases whose test has two
// alternatives (Lean `whileP`).
TEST(LoopCases, OrOfDisequalities) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
      int s = 0;
      while (x != 0 || y != 0) {
        if (x > 0) x--;
        else if (x < 0) x++;
        else if (y > 0) y--;
        else y++;
        s++;
      }
      return s;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
  EXPECT_EQ(f.certificate, "emitted");
}

// The same loop where `y` moves away from 0 when it is negative: it never ends.
TEST(Unsound, OrOfDisequalitiesWithoutDescent) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
      int s = 0;
      while (x != 0 || y != 0) {
        if (x > 0) x--;
        else if (x < 0) x++;
        else if (y > 0) y--;
        else y--;
        s++;
      }
      return s;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Cases whose bounds on entry have no common form: the loop is certified once per case of its
// entry, with a bound for all inputs (option `symbolic`).
TEST(LoopCases, EntryCasesSplit) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_COST(1) extern int choose(void);
    CROSSCHECK_REALTIME int f(int x, int b) {
      while (b != 0) {
        b = choose();
        x = x - 1;
        if (x >= 0) b = 1;
        else b = 0;
      }
      return x;
    })", o);
  EXPECT_EQ(fn(r, "f").certificate, "emitted");
}

// The same loop where `b` stays 1 once `x` is negative: it never ends.
TEST(Unsound, EntryCasesSplitWithoutDescent) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_COST(1) extern int choose(void);
    CROSSCHECK_REALTIME int f(int x, int b) {
      while (b != 0) {
        b = choose();
        x = x - 1;
        if (x >= 0) b = 1;
        else b = 1;
      }
      return x;
    })", o);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// A body that ends in a conditional whose branches leave different facts: each branch is an
// end of the case (Lean `checkEnd`); joined, the decrease is not provable.
TEST(LoopCases, EndsPerPath) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_COST(1) extern int choose(void);
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(-100, 100) int y) {
      int z = 0;
      while (y > 0 && x > 0) {
        if (x > y) z = y;
        else z = x;
        if (choose() != 0) { y = y + x; x = z - 1; }
        else { x = y + x; y = z - 1; }
      }
      return z;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
  EXPECT_EQ(f.certificate, "emitted");
}

// Size bounds: a loop with at most 100 iterations adds at most 2 to `y` per iteration,
// so `y <= 300` after it, which bounds the second loop.
TEST(SizeBounds, AfterALoop) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
      while (x > 0) { x--; y += 2; }
      while (y > 0) y--;
      return y;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_EQ(f.loops.size(), 2u);
  EXPECT_EQ(f.loops[1].bound, 300u);
}

// A do-while: the first body and at most 99 more iterations, 3 added by each.
TEST(SizeBounds, AfterADoWhile) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
      do { y += 3; x--; } while (x > 0);
      while (y > 0) y--;
      return y;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_EQ(f.loops.size(), 2u);
  EXPECT_EQ(f.loops[1].bound, 400u);
}

// Inside a loop: at the head reached after n <= 100 complete iterations, y <= y0 + n, so
// the inner loop starts with y <= 200 (C4B's t13).
TEST(SizeBounds, AtTheHeadOfAnOuterLoop) {
  Report r = check(R"(
    CROSSCHECK_COST(1) int nd(void);
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
      while (x > 0) {
        x--;
        if (nd() > 0) y++;
        else while (y > 0) y--;
      }
      return y;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_EQ(f.loops.size(), 2u);
  EXPECT_EQ(f.loops[1].bound, 200u);
}

// Must be rejected: `y` doubles at every iteration, so no constant bounds its change.
TEST(Unsound, SizeBoundOfADoublingVariable) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(1, 100) int y) {
      while (x > 0) { x--; y = y + y; }
      while (y > 0) y--;
      return y;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: the change of `y` is a value with no range.
TEST(Unsound, SizeBoundOfAnUnknownIncrement) {
  Report r = check(R"(
    CROSSCHECK_COST(1) int nd(void);
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
      while (x > 0) {
        x--;
        int d = nd();
        if (d > 0) y += d;
        else while (y > 0) y--;
      }
      return y;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: the outer loop has no bound, so no number of iterations bounds `y`.
TEST(Unsound, SizeBoundWithoutAnOuterBound) {
  Report r = check(R"(
    CROSSCHECK_COST(1) int nd(void);
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int y) {
      while (nd() > 0) {
        y++;
        if (nd() > 0) while (y > 0) y--;
      }
      return y;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// `p != q` in a loop guard: over the integers, `p < q` or `p > q`; the body starts on
// both paths, and `p + q` decreases on each.
TEST(Disequality, GuardSplitIntoTwoPaths) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int p, CROSSCHECK_RANGE(0, 100) int q) {
      while (q > 0 && p > 0 && p != q) {
        if (q < p) q = q - 1;
        else if (p < q) p = p - 1;
      }
      return p;
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_FALSE(f.loops.empty());
  EXPECT_GE(f.loops[0].bound, 99u);
}

// The same guard where one side does not move: when p > q nothing changes, so the loop
// does not terminate; it must not get a bound.
TEST(Unsound, DisequalityGuardOneSideStuck) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int p, CROSSCHECK_RANGE(0, 100) int q) {
      while (p != q) {
        if (p < q) p = p + 1;
      }
      return p;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// A disjunctive loop test: the body starts once per alternative, and every case must
// decrease the potential. Here the second case never ends (`y` grows while `x < 0`), so
// the loop must stay unbounded, and the second alternative must not be dropped.
TEST(Unsound, DisjunctiveGuardOneCaseDiverges) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
      while (x >= 0 || y >= 0) {
        if (x >= 0) x = x - 1;
        else y = y + 1;
      }
      return x + y;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// The cases of a disjunctive test are cases of the test only: facts of the first
// alternative must not reach the second. With `x >= 5` taken as known in the second case,
// `y` would look bounded by `x`; it is not (`y` grows without bound when `x < 5`).
TEST(Unsound, DisjunctiveGuardCasesStayApart) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int x, CROSSCHECK_RANGE(0, 10) int y) {
      while (x >= 5 || y <= x + 100) {
        if (x >= 5) x = x - 1;
        else y = y - 1;
      }
      return y;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// A loop split on a case of its entry: each case must be bounded. For `x < 0` the body
// moves away from 0 (`x - 1` in both arms), so the loop does not terminate.
TEST(Unsound, EntryCaseOneDiverges) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int x) {
      while (x != 0) {
        if (x > 0) x = x - 1;
        else x = x - 1;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// A case that the loop does not keep: `fwd` changes sign in every iteration, so `i` goes
// up and down forever when 0 < i < n - 1; the split on `fwd > 0` must not help.
TEST(Unsound, EntryCaseNotKept) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-10, 10) int i, CROSSCHECK_RANGE(-10, 10) int n,
                              CROSSCHECK_RANGE(-10, 10) int fwd) {
      while (0 < i && i < n) {
        if (fwd > 0) { ++i; fwd = -1; }
        else { --i; fwd = 1; }
      }
      return i;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// Loops bounded once per case of their entry (a direction fixed on entry): bounded, and
// certified.
TEST(EntryCases, DirectionCertified) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-100, 100) int i, CROSSCHECK_RANGE(-100, 100) int n,
                              CROSSCHECK_RANGE(-100, 100) int fwd) {
      while (0 < i && i < n) {
        if (fwd > 0) ++i;
        else --i;
      }
      return i;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
  EXPECT_EQ(f.certificate, "emitted");
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_EQ(f.loops[0].bound, 200u);  // n - i or i on entry, at most 200 in the ranges
}

// A potential per case, the case changing inside the loop (Lean `whileCase`): Fig. 8b of
// Cook, See and Zuleger. `M - x` where `x <= M`, `M + 1` where `x > M` (one reset to 0).
TEST(PiecewisePotential, ResetLoopBounded) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(1, 100) int M) {
      while (x != M) {
        if (x > M) x = 0;
        else x = x + 1;
      }
      return x;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  EXPECT_EQ(f.certificate, "emitted");  // a `whileCase` loop, once per case of the entry
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_GE(f.loops[0].bound, 200u);  // x = -100, M = 100: 200 iterations
  EXPECT_LE(f.loops[0].bound, 201u);
}

// The flag of svcomp_flag (TPDB): `x - y` decreases until `x >= y`, after which the loop
// ends at the next test; a potential per case of `x >= y`.
TEST(PiecewisePotential, FlagLoopBounded) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(-100, 100) int y) {
      int flag = 1, c = 0;
      while (flag != 0) {
        if (x >= y) flag = 0;
        x = x + 1;
        c = c + 1;
      }
      return c;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  EXPECT_EQ(f.certificate, "emitted");  // the case `x < y` dead in the copy that starts with `x >= y`
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_GE(f.loops[0].bound, 201u);  // x = -100, y = 100: 201 iterations
}

// Must not be bounded: the reset leaves `x > M`, and from there the loop never ends.
TEST(Unsound, PiecewiseResetThatStays) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(1, 100) int M) {
      while (x != M) {
        if (x > M) x = M + 1;
        else x = x + 1;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Disjunctive loop tests (Lean `whileOr`): bounded, and certified.
TEST(Disjunction, LoopTestCertified) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1, 50) int x, CROSSCHECK_RANGE(-1, 50) int y) {
      while (x >= 0 || y >= 0) {
        if (x >= 0) x--;
        else y--;
      }
      return x + y;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded);
  EXPECT_EQ(f.certificate, "emitted");
}

// A conditional expression whose arm may be 0: the selected value has no positive lower
// bound, so the loop is not shown to decrease.
TEST(Unsound, ConditionalArmMayBeZero) {
  Report r = check(R"(
    CROSSCHECK_REALTIME void f(CROSSCHECK_RANGE(0, 1000) int len, CROSSCHECK_RANGE(0, 1) int z) {
      while (len > 0) { int d = len < 64 ? len : z; len -= d; }
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// `min(len, 64)` written as a conditional expression: at most each arm and at least 1.
TEST(Conditional, MinOfTwoArmsDecreases) {
  Report r = check(R"(
    CROSSCHECK_REALTIME void f(CROSSCHECK_RANGE(0, 1000) int len) {
      while (len > 0) { int d = len < 64 ? len : 64; len -= d; }
    })");
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.bounded);
  ASSERT_FALSE(f.loops.empty());
  EXPECT_EQ(f.loops[0].bound, 1000u);
}

TEST(Unsound, OuterLoopWhoseBodyNeverCompletes) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 9) int n) {
      int l = 2, acc = 0;
      for (int p = 2; p <= n; p = p * 2) {
        while (l >= p) { l += 1; }
        acc += 1;
      }
      return acc;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_FALSE(f.bounded);
  ASSERT_FALSE(f.loops.empty());
  if (f.loops[0].verified) { EXPECT_GE(f.loops[0].bound, 1u); }
}

// Must be rejected: the inner counter is refilled with an unknown value.
TEST(Unsound, LexInnerCounterRefilledWithUnknown) {
  Report r = check(R"(
    CROSSCHECK_COST(1) int nd(void);
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int n) {
      int i = 0, j = 0, c = 0;
      while (i < n) { if (j > 0) j--; else { j = nd(); i++; } c++; }
      return c;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: the outer counter does not advance when the inner one is reset.
TEST(Unsound, LexOuterCounterNotAdvanced) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 100) int n, CROSSCHECK_RANGE(0, 50) int m) {
      int i = 0, j = 0, c = 0;
      while (i < n) { if (j < m) j++; else { j = 0; } c++; }
      return c;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: the refill is larger than any bound of the inner counter at entry,
// and grows with the outer counter's start, which has no range.
TEST(Unsound, LexRefillFromUnboundedParameter) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int n, int big) {
      int i = n, j = 0, c = 0;
      while (i > 0) { if (j > 0) j--; else { i--; j = big; } c++; }
      return c;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: the counter starts at 0, which doubling never moves.
TEST(Unsound, GrowFromZero) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 1000) int n) {
      int s = 0;
      for (int len = 0; len < n; len <<= 1) s++;
      return s;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: an unsigned counter halved then increased: 5 -> 2 + 3 = 5 forever.
TEST(Unsound, UnsignedHalvedThenIncreased) {
  Report r = check(R"(
    #include <stdint.h>
    CROSSCHECK_REALTIME uint32_t f(CROSSCHECK_RANGE(0, 4096) uint32_t n) {
      uint32_t s = 0;
      while (n > 1U) { n >>= 1; n = n + 3U; s++; }
      return s;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: on one path the variable is not divided, so only the linear bound holds.
TEST(Unsound, LogOnlyOnSomePaths) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 1000) int n, int c) {
      int k = 0;
      while (n > 0) { if (c > k) n >>= 1; else n = n - 1; k++; }
      return k;
    })");
  ASSERT_TRUE(fn(r, "f").bounded);
  EXPECT_GE(fn(r, "f").loops[0].bound, 1000u);
}

// Must be rejected: a path multiplies the variable again (the loop may not terminate).
TEST(Unsound, LogUndoneByAnotherPath) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(2, 1000) int n, int c) {
      int k = 0;
      while (n > 1) { n >>= 1; if (c > 0) n = n * 3; k++; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// Must be rejected: n / 2 rounds towards zero, so a negative n is not a potential >= 1.
TEST(Unsound, LogNeedsAPositivePotential) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int n) {
      int k = 0;
      while (n != 0) { n = n / 2; k++; }
      return k;
    })");
  if (fn(r, "f").bounded) {
    EXPECT_GE(fn(r, "f").loops[0].bound, 10u);
  }
}

// The certificate of a halving loop, and of one that doubles: linear bounds (the logarithmic ones are
// those of graph certificates), and the facts of `n >>= 1` stated over a copy of the old value (they
// used to mention the new n twice).
TEST(Certificates, LogarithmicLoop) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 1000) int n) {
      int k = 0;
      while (n > 0) { n >>= 1; k++; }
      return k;
    }
    CROSSCHECK_REALTIME int g(CROSSCHECK_RANGE(1, 1000) int n) {
      int s = 0;
      for (int len = 1; len < n; len <<= 1) s++;
      return s;
    })", o);
  for (const char* name : {"f", "g"}) {
    const FunctionReport& f = fn(r, name);
    ASSERT_TRUE(f.ok) << name;
    EXPECT_LE(f.loops[0].bound, 11u) << name;
    EXPECT_EQ(f.certificate, "emitted") << name;
    ASSERT_TRUE(f.certificateBound.has_value()) << name;
    EXPECT_GE(*f.certificateBound, 1000u) << name;
  }
  ASSERT_FALSE(r.certificates.empty());
  bool old = false;
  for (const std::string& c : r.certificates) old = old || c.find("?old") != std::string::npos;
  EXPECT_TRUE(old);
}

// A lexicographic loop is certified with the ordinary while node: the analysis hands its
// invariant j <= m to the generator, which proves it again.
TEST(Certificates, LexicographicLoop) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int n, CROSSCHECK_RANGE(0, 50) int m) {
      int i = 0, j = 0, c = 0;
      while (i < n) { if (j < m) j++; else { j = 0; i++; } c++; }
      return c;
    })", o);
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.ok);
  EXPECT_EQ(f.loops[0].bound, 5100u);
  EXPECT_EQ(f.certificate, "emitted");
  ASSERT_FALSE(r.certificates.empty());
  EXPECT_NE(r.certificates.back().find("\"while\""), std::string::npos);
}

// A triangular nest: the inner loop's entry bound is the outer potential (gamma_j), so
// the outer body costs a + c * gamma_j and the outer loop gets the amortised bound of the
// checker (Lean `triOk`, `triloop_sound`): about half the analyser's product bound. A
// square nest keeps the product bound, and so does `j < i` (the inner bound grows while
// the outer potential decreases: only graph certificates and those with potentials cover it).
TEST(Certificates, AmortisedTriangularNest) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    int a[64];
    CROSSCHECK_REALTIME void down(void) {
      for (int i = 0; i < 40; i++) for (int j = i; j < 40; j++) a[j] += 1;
    }
    CROSSCHECK_REALTIME void square(void) {
      for (int i = 0; i < 40; i++) for (int j = 0; j < 40; j++) a[j] += 1;
    }
    CROSSCHECK_REALTIME void up(void) {
      for (int i = 0; i < 40; i++) for (int j = 0; j < i; j++) a[j] += 1;
    })", o);
  const FunctionReport& d = fn(r, "down");
  ASSERT_TRUE(d.ok);
  EXPECT_EQ(d.certificate, "emitted");
  ASSERT_TRUE(d.certificateBound.has_value());
  EXPECT_LT(*d.certificateBound * 10, d.wcet * 6);  // below 60% of the product bound
  const FunctionReport& sq = fn(r, "square");
  ASSERT_TRUE(sq.ok);
  EXPECT_EQ(sq.certificate, "emitted");
  ASSERT_TRUE(sq.certificateBound.has_value());
  EXPECT_EQ(*sq.certificateBound, sq.wcet);
  const FunctionReport& u = fn(r, "up");
  ASSERT_TRUE(u.ok);
  EXPECT_EQ(u.certificate, "emitted");
  ASSERT_TRUE(u.certificateBound.has_value());
  EXPECT_EQ(*u.certificateBound, u.wcet);
}

// Products of parameters: a nest whose two entry bounds are parameters gets a certified
// bound quadratic in them (Lean `loopBoundOk`, third form), and a call composes it.
TEST(Symbolic, ProductOfParameters) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int rect(int n, int m) {
      int s = 0;
      for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) s++;
      return s;
    }
    CROSSCHECK_REALTIME int twice(int k) { return rect(k, k); })", o);
  for (const char* name : {"rect", "twice"}) {
    const FunctionReport& f = fn(r, name);
    EXPECT_EQ(f.certificate, "emitted") << name;
    EXPECT_NE(f.certificateSummary.find(")*max(0,"), std::string::npos) << name << ": " << f.certificateSummary;
  }
}

// Option `symbolic`: without input ranges, a loop with a ranking potential is not an
// error; the function has no numeric bound (it is not accepted as real-time), and the
// certificate carries a bound in the parameters.
TEST(Symbolic, BoundInTheParametersWithoutRanges) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int count(int n) { int s = 0; for (int i = 0; i < n; ++i) s++; return s; }
    CROSSCHECK_REALTIME int caller(int n) { return count(n) + count(n + 3); }
    CROSSCHECK_REALTIME int nested(int n, int m) {
      int s = 0;
      for (int i = 0; i < n; ++i) for (int j = 0; j < m; ++j) s++;
      return s;
    })", o);
  for (const char* name : {"count", "caller"}) {
    const FunctionReport& f = fn(r, name);
    EXPECT_FALSE(f.ok) << name;        // no numeric bound: not accepted
    EXPECT_FALSE(f.bounded) << name;
    EXPECT_TRUE(f.symbolic) << name;
    EXPECT_EQ(f.certificate, "emitted") << name;
    EXPECT_NE(f.certificateSummary.find("max(0,n)"), std::string::npos) << name;
    EXPECT_TRUE(f.errors.empty()) << name;
  }
  // Symbolic: no numeric bound for the product of two parameters.
  EXPECT_TRUE(fn(r, "nested").symbolic);
  // A product of two parameters: certified since quadratic terms (Lean `loopBoundOk`,
  // third form).
  EXPECT_EQ(fn(r, "nested").certificate, "emitted");
  EXPECT_NE(fn(r, "nested").certificateSummary.find(")*max(0,"), std::string::npos);
}

// Loops left by `break` whose potential the certificate must show positive at the head:
// `n + m - y` is not negative (a candidate invariant: the analysis proves `pot >= 1` only
// where the body takes a step), and `l < h` holds while no flag is set (the entry's fact
// weakened by the flag, `l - h + 1 - 2 f <= 0`, in the second attempt); `h - l` falls by 2
// per iteration and is used with decrease 1 for the product bound (TPDB
// `speedSingleSingle2`, `t62`).
TEST(Symbolic, LoopsLeftByBreakWithPotentialsShownPositive) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_COST(1) int nondet();
    CROSSCHECK_REALTIME int single(int n, int m) {
      int x, y;
      if (n < 0 || m < 0) return 0;
      x = 0; y = 0;
      while (nondet() > 0) {
        if (x < n) { x++; y++; }
        else if (y < m) { x++; y++; }
        else break;
      }
      return 0;
    }
    CROSSCHECK_REALTIME void meet(int l, int h) {
      if (l >= h) return;
      for (;;) {
        do { l++; } while (l < h && nondet() > 0);
        do { h--; } while (l < h && nondet() > 0);
        if (l >= h) break;
      }
    })", o);
  EXPECT_EQ(fn(r, "single").certificate, "emitted");
  EXPECT_NE(fn(r, "single").certificateSummary.find("max(0,n)"), std::string::npos);
  EXPECT_NE(fn(r, "single").certificateSummary.find("max(0,m)"), std::string::npos);
  EXPECT_EQ(fn(r, "meet").certificate, "emitted");
  EXPECT_NE(fn(r, "meet").certificateSummary.find("max(0,h-l)"), std::string::npos);
}

// Bounds that decrease in a parameter or depend on a difference of two: the certificate
// has logical variables for -a and n - m as well.
TEST(Symbolic, BoundsInNegatedParametersAndDifferences) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int upto30(int a) { int s = 0; while (a < 30) { a++; s++; } return s; }
    CROSSCHECK_REALTIME int gap(int n, int m) { int s = 0; while (m < n) { m++; s++; } return s; }
    CROSSCHECK_REALTIME int callgap(int n) { return gap(n, 5) + upto30(n); })", o);
  EXPECT_EQ(fn(r, "upto30").certificate, "emitted");
  EXPECT_NE(fn(r, "upto30").certificateSummary.find("max(0,-a)"), std::string::npos);
  EXPECT_EQ(fn(r, "gap").certificate, "emitted");
  EXPECT_NE(fn(r, "gap").certificateSummary.find("max(0,n-m)"), std::string::npos);
  EXPECT_EQ(fn(r, "callgap").certificate, "emitted");
}

// Options `symbolic` and `pot-certificates`: a loop without a ranking potential is not an error
// if a certificate with potentials was written for the whole function, which then has no
// numeric bound (it is not accepted as real-time; the bound is the checker's).
const char* const kSwaps = R"(
    CROSSCHECK_REALTIME int swaps(int x, int y) {
      int t = 0; while (x > 0) { x = x - 1; t = x; x = y; y = t; }
      return 0;
    }
)";

Options potentialOptions() {
  Options o;
  EXPECT_TRUE(o.parse("certificates=unused.json"));
  EXPECT_TRUE(o.parse("pot-certificates=unused-pot.json"));
  EXPECT_TRUE(o.parse("minic"));
  EXPECT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  return o;
}

TEST(Symbolic, CertificateWithPotentialsAnswersALoopError) {
  Report r = check(kSwaps, potentialOptions());
  const FunctionReport& f = fn(r, "swaps");
  EXPECT_FALSE(f.ok);
  EXPECT_FALSE(f.bounded);
  EXPECT_TRUE(f.symbolic);
  EXPECT_TRUE(f.errors.empty());
  EXPECT_TRUE(f.potFound) << f.potCertificate;
  EXPECT_EQ(r.potCertificates.size(), 1u);
}

// Must stay errors: without both options; with a deadline (it needs a number); with another
// kind of error; a function that may run forever, alone or called; two functions of one name.
TEST(Unsound, OnlyACertificateWithPotentialsAnswersALoopError) {
  Options no;
  ASSERT_TRUE(no.parse("symbolic"));
  EXPECT_FALSE(fn(check(kSwaps, no), "swaps").errors.empty());
  Options pots = potentialOptions();
  pots.symbolic = false;
  EXPECT_FALSE(fn(check(kSwaps, pots), "swaps").errors.empty());

  Report r = check(R"(
    CROSSCHECK_REALTIME CROSSCHECK_DEADLINE(100) int deadline(int x, int y) {
      int t = 0; while (x > 0) { x = x - 1; t = x; x = y; y = t; }
      return 0;
    }
    CROSSCHECK_REALTIME int allocates(int x, int y) {
      int* p = new int;
      int t = 0; while (x > 0) { x = x - 1; t = x; x = y; y = t; }
      delete p;
      return 0;
    }
    CROSSCHECK_REALTIME int forever(int n) { int s = 0; while (n != 0) s++; return s; }
    CROSSCHECK_REALTIME int calls_forever(int n) { return forever(n); }
    CROSSCHECK_REALTIME int twice(int x, int y) {
      int t = 0; while (x > 0) { x = x - 1; t = x; x = y; y = t; }
      return 0;
    }
    CROSSCHECK_REALTIME int twice(long n) { int s = 0; while (n != 0) s++; return s; })", potentialOptions());
  for (const FunctionReport& f : r.functions) {
    EXPECT_FALSE(f.ok) << f.name;
    EXPECT_FALSE(f.symbolic) << f.name;
    EXPECT_FALSE(f.errors.empty()) << f.name;
  }
}

// A deadline needs a number: bounded in the parameters only, the function is an error,
// unless the potential and the precondition give a number within the deadline (Lean
// `checkPot_num_le`, a warning: the checker decides).
const char* const kNested = R"(
    #define NESTED(name, d) CROSSCHECK_REALTIME CROSSCHECK_DEADLINE(d) int name(int i, int j) { \
      i = 0; j = 3; while (i < 10) { while (j < 12) { j = j - 1; j = j + 2; } i = i + 1; } return 0; }
    NESTED(nested, 120)
    NESTED(late, 119)
    CROSSCHECK_REALTIME CROSSCHECK_DEADLINE(1000) int count(int n) { int s = 0; for (int i = 0; i < n; ++i) s++; return s; }
)";

TEST(Symbolic, PotentialNumberMeetsADeadline) {
  Report r = check(kNested, potentialOptions());
  const FunctionReport& f = fn(r, "nested");
  EXPECT_FALSE(f.ok);
  EXPECT_TRUE(f.errors.empty()) << f.errors.front();
  ASSERT_TRUE(f.potBound.has_value()) << f.potCertificate;
  EXPECT_EQ(*f.potBound, 120u);
}

// GCD3 (TPDB) with ranges: a certificate with potentials (its ordinary certificate used a loop form,
// retired since, that the search for potentials did not read, so the function was lowered again).
TEST(Symbolic, PotentialModeWhenTheCertificateIsNotReadable) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int gcd3(int x CROSSCHECK_RANGE(-1000, 1000), int y CROSSCHECK_RANGE(-1000, 1000),
                                 int tmp CROSSCHECK_RANGE(-1000, 1000), int xtmp CROSSCHECK_RANGE(-1000, 1000)) {
      while (y > 0 && x > 0) {
        tmp = y; xtmp = x;
        if (y == 0) { y = y; } else { if (y < 0) { xtmp = -xtmp; } }
        if (xtmp > 0) { while (xtmp >= y) { xtmp = xtmp - y; } y = xtmp; }
        else { while (xtmp < 0) { xtmp = xtmp - y; } y = xtmp; }
        x = tmp;
      }
      return 0;
    })", potentialOptions());
  const FunctionReport& f = fn(r, "gcd3");
  EXPECT_TRUE(f.errors.empty());
  EXPECT_TRUE(f.potBound.has_value()) << f.potCertificate;
}

TEST(Unsound, DeadlineWithoutANumber) {
  Options o;
  ASSERT_TRUE(o.parse("symbolic"));
  for (const Options& opts : {o, potentialOptions()}) {
    Report r = check(kNested, opts);
    EXPECT_FALSE(fn(r, "late").errors.empty());   // 120 > 119, or no number at all
    EXPECT_FALSE(fn(r, "count").errors.empty());  // n has no range: no number
  }
  EXPECT_FALSE(fn(check(kNested, o), "nested").errors.empty());  // no potentials: no number
}

// Without the option nothing changes: the loop is an error.
TEST(Symbolic, OffByDefault) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int count(int n) { int s = 0; for (int i = 0; i < n; ++i) s++; return s; })");
  EXPECT_FALSE(fn(r, "count").ok);
  EXPECT_FALSE(fn(r, "count").symbolic);
  EXPECT_FALSE(fn(r, "count").errors.empty());
}

// Must be rejected also in symbolic mode: loops without a ranking potential.
TEST(Unsound, SymbolicModeStillNeedsAPotential) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("symbolic"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int forever(int n) { int s = 0; while (n != 0) s++; return s; }
    CROSSCHECK_REALTIME int stalls(int n, int c) {
      int s = 0, i = 0;
      while (i < n) { if (c > 0) i++; s++; }
      return s;
    }
    CROSSCHECK_REALTIME int grows(int n) { int s = 0; for (int i = 0; i < n; ++i) { n++; s++; } return s; })", o);
  for (const char* name : {"forever", "stalls", "grows"}) {
    EXPECT_FALSE(fn(r, name).symbolic) << name;
    EXPECT_FALSE(fn(r, name).bounded) << name;
    EXPECT_NE(fn(r, name).certificate, "emitted") << name;
    EXPECT_FALSE(fn(r, name).errors.empty()) << name;
  }
}

// --- certificates (docs/certificate-format.md) ------------------------------------

TEST(Certificates, EmittedWithTheSameBound) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();  // keep them in the report, do not write a file
  Report r = check(R"(
    static int cnt(int n) { int s = 0; for (int i = 0; i < n; i++) s += 2; return s; }
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) {
      if (n < 3) return cnt(n);
      int s = 0;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++) s = s + 1;
      return s + cnt(4);
    })", o);
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.ok);
  EXPECT_EQ(f.certificate, "emitted");
  ASSERT_TRUE(f.certificateBound.has_value());
  EXPECT_EQ(*f.certificateBound, f.wcet);
  ASSERT_FALSE(r.certificates.empty());
  EXPECT_NE(r.certificates.back().find("\"while\""), std::string::npos);
}

TEST(Certificates, OutsideTheFragmentSaysWhy) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) {
      int i = 0;
      do { i++; if (i > 5) continue; i++; } while (i < n);
      return i;
    })", o);
  // (a `do` loop left by `break` is in the fragment since 2026-11-29; `continue` is not)
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_NE(fn(r, "f").certificate.find("do loop with a jump"), std::string::npos);
}

// A do loop without jumps: the body, then the loop (Lean `JStmt.desugar`).
TEST(Certificates, DoLoopWithoutJumps) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 10) int n) {
      int i = 0;
      do { i++; } while (i < n);
      return i;
    })", o);
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").certificate, "emitted");
}

// Early exits, switch and && tests are in the fragment; that the Lean checker accepts
// these certificates is tested by certificates_accepted_by_lean_checker
// (tests/certificates/jumps.cpp).
TEST(Certificates, EarlyExitsSwitchAndConjunctiveTests) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int brk(CROSSCHECK_RANGE(0, 50) int n, const int* c) {
      int x = 0;
      while (x < n) { if (c[x]) break; x++; }
      return x;
    }
    CROSSCHECK_REALTIME int find(CROSSCHECK_RANGE(0, 30) int n, const int* a, int key) {
      for (int i = 0; i < n; i++)
        if (a[i] == key) return i;
      return -1;
    }
    CROSSCHECK_REALTIME int both(CROSSCHECK_RANGE(0, 30) int n, const int* a) {
      int i = 0;
      while (i < n && a[i] != 0) i++;
      return i;
    }
    CROSSCHECK_REALTIME int sw(int op, CROSSCHECK_RANGE(0, 10) int n) {
      int s = 0;
      switch (op) {
        case 0: s = 1; break;
        case 1: for (int i = 0; i < n; i++) { if (i == op) continue; s += 2; } break;
        default: return 7;
      }
      return s;
    })", o);
  for (const char* name : {"brk", "find", "both", "sw"}) {
    const FunctionReport& f = fn(r, name);
    ASSERT_TRUE(f.ok) << name;
    EXPECT_EQ(f.certificate, "emitted") << name;
    ASSERT_TRUE(f.certificateBound.has_value()) << name;
    EXPECT_GT(*f.certificateBound, 0u) << name;
  }
  bool whileAnd = false;
  for (const std::string& c : r.certificates) whileAnd |= c.find("\"whileAnd\"") != std::string::npos;
  EXPECT_TRUE(whileAnd);
}

// Unsigned stores are lowered as `if (0 <= a <= 2^w - 1) x := a else havoc x`; the
// checker proves the wrapping branch dead (tests/certificates/unsigned.cpp).
TEST(Certificates, UnsignedStoresCarryTheirWrapCheck) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME unsigned f(const unsigned* a, CROSSCHECK_RANGE(0, 40) unsigned n) {
      unsigned s = 0;
      for (unsigned i = 0; i < n; i++) s += a[i];
      return s;
    }
    CROSSCHECK_REALTIME int g(CROSSCHECK_RANGE(0, 10) unsigned n) {
      int c = 0;
      unsigned m = n - 1;   // wraps when n == 0
      for (unsigned i = 0; i < m; i++) c++;
      return c;
    })", o);
  const FunctionReport& f = fn(r, "f");
  ASSERT_TRUE(f.ok);
  EXPECT_EQ(f.certificate, "emitted");
  ASSERT_TRUE(f.certificateBound.has_value());
  EXPECT_EQ(*f.certificateBound, f.wcet);
  ASSERT_FALSE(r.certificates.empty());
  EXPECT_NE(r.certificates.front().find("\"dead\""), std::string::npos);
  EXPECT_FALSE(fn(r, "g").ok);  // up to 2^32 - 1 iterations
}

// Modular certificates: a function certified once with a summary in its parameters,
// its callers using it through call nodes (docs/certificate-format.md, version 2).
TEST(Certificates, SummariesAndCallNodes) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int sum(const int* a, CROSSCHECK_RANGE(0, 64) int n) {
      int s = 0;
      for (int i = 0; i < n; ++i) s += a[i];
      return s;
    }
    CROSSCHECK_REALTIME int twice(const int* a) { return sum(a, 10) + sum(a, 20); })", o);
  EXPECT_EQ(fn(r, "sum").certificateSummary, "5 + 7*max(0,n)");
  ASSERT_TRUE(fn(r, "twice").certificateBound.has_value());
  EXPECT_EQ(*fn(r, "twice").certificateBound, fn(r, "twice").wcet);  // = its in-context bound
  ASSERT_EQ(r.certificates.size(), 1u);  // one program certificate for the translation unit
  EXPECT_NE(r.certificates[0].find("\"node\":\"call\""), std::string::npos);
}

// A summary holds for every input: a callee whose summary is a constant (here a cubic nest,
// above the quadratic bounds of summaries: the constant for n = 64) is inlined when the
// analyser's bound in the call's context is lower (TACLeBench `ludcmp_main`).
TEST(Certificates, ConstantSummaryInlinedInContext) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int cube(CROSSCHECK_RANGE(0, 64) int n) {
      int s = 0;
      for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
          for (int k = 0; k < n; ++k) s++;
      return s;
    }
    CROSSCHECK_REALTIME int small() { return cube(4); })", o);
  const FunctionReport& c = fn(r, "cube");
  const FunctionReport& f = fn(r, "small");
  EXPECT_EQ(c.certificate, "emitted");
  ASSERT_TRUE(f.certificateBound.has_value()) << f.certificate;
  ASSERT_TRUE(c.certificateBound.has_value());
  EXPECT_LE(*f.certificateBound, f.wcet);  // not the summary's constant
  EXPECT_LT(*f.certificateBound * 100, *c.certificateBound);
}

// An equality with a side the fragment does not model is one choice: a chain of `else if
// (a[k])` (TACLeBench statemate) does not copy the rest of the chain at each test, which
// made a certificate of 200 MB.
TEST(Certificates, UnknownEqualityIsOneChoice) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(const int* a) {
      int s = 0;
      if (a[0]) s = 0;
      else if (a[1]) s = 1;
      else if (a[2]) s = 2;
      else if (a[3]) s = 3;
      else if (a[4]) s = 4;
      else if (a[5]) s = 5;
      else if (a[6]) s = 6;
      else if (a[7]) s = 7;
      else if (a[8]) s = 8;
      else if (a[9]) s = 9;
      else if (a[10]) s = 10;
      else if (a[11]) s = 11;
      else if (a[12]) s = 12;
      else if (a[13]) s = 13;
      else if (a[14]) s = 14;
      else if (a[15]) s = 15;
      return s;
    })", o);
  EXPECT_EQ(fn(r, "f").certificate, "emitted");
  ASSERT_EQ(r.certificates.size(), 1u);
  EXPECT_LT(r.certificates[0].size(), 200000u);
}

// A chain of equalities (TACLeBench statemate): each `==` is one node `iteEq` whose else
// branch, the rest of the chain, is written once; the certificate grows linearly (with the
// two nested tests of the jumping code it doubled at each level).
TEST(Certificates, EqualityElseWrittenOnce) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  std::string src = "CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int x) {\n  int s = 0;\n";
  for (int k = 0; k < 24; ++k)
    src += std::string(k ? "  else " : "  ") + "if (x == " + std::to_string(k) + ") s = " + std::to_string(k) + ";\n";
  src += "  return s;\n}\n";
  Report r = check(src, o);
  EXPECT_EQ(fn(r, "f").certificate, "emitted");
  ASSERT_EQ(r.certificates.size(), 1u);
  EXPECT_NE(r.certificates[0].find("\"iteEq\""), std::string::npos);
  EXPECT_LT(r.certificates[0].size(), 400000u);
}

// The else branch of `n == 0` with `n >= 0` is given `n >= 1` (the sign of `iteEq`, proved
// from the precondition), not only the precondition.
TEST(Certificates, EqualityElseKeepsTheSign) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 100) int n) {
      int s = 0;
      if (n == 0) s = 1;
      else s = n - 1;
      return s;
    })", o);
  EXPECT_EQ(fn(r, "f").certificate, "emitted");
  ASSERT_EQ(r.certificates.size(), 1u);
  EXPECT_NE(r.certificates[0].find("\"sgn\":true"), std::string::npos);
}

// Option cert-max-nodes: a certificate larger than the limit is not emitted.
TEST(Certificates, TooLargeIsNotEmitted) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  ASSERT_TRUE(o.parse("cert-max-nodes=5"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) {
      int s = 0;
      for (int i = 0; i < n; ++i) s += i;
      if (s > 3) s = 3;
      return s;
    })", o);
  EXPECT_NE(fn(r, "f").certificate.find("certificate too large"), std::string::npos) << fn(r, "f").certificate;
}

// --- library contracts (docs/contracts.md) ----------------------------------------

namespace {
std::string contractFile(const std::string& text) {
  std::string path = ::testing::TempDir() + "crosscheck_contracts_test.json";
  std::FILE* f = std::fopen(path.c_str(), "w");
  std::fputs(text.c_str(), f);
  std::fclose(f);
  return path;
}
const char* kCopy = R"({"format": "crosscheck-contracts", "version": 1, "implementation": "test",
  "contracts": [{"function": "copy_bytes", "cost": {"c": 8, "per_arg": {"2": 2}}}]})";
}  // namespace

TEST(Contracts, LibraryContractFile) {
  Options o;
  ASSERT_TRUE(o.parse("contracts=" + contractFile(kCopy)));
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    extern "C" void copy_bytes(unsigned char* d, const unsigned char* s, unsigned n);
    CROSSCHECK_REALTIME void frame(unsigned char* d, const unsigned char* s,
                                   CROSSCHECK_RANGE(0, 64) unsigned len) {
      copy_bytes(d, s, len);
      copy_bytes(d, s, 4);
    })", o);
  const FunctionReport& f = fn(r, "frame");
  ASSERT_TRUE(f.ok);
  // (call 1 + 8 + 2*64) + (call 1 + 8 + 2*4)
  EXPECT_EQ(f.wcet, 137u + 17u);
  EXPECT_TRUE(anyAssumptionContains(f, "contract file"));
  EXPECT_EQ(f.certificate, "emitted");
  EXPECT_EQ(f.certificateSummary, "26 + 2*max(0,len)");
  EXPECT_NE(r.certificates[0].find("\"contract\":true"), std::string::npos);
}

TEST(Unsound, ContractArgumentWithoutBoundIsRejected) {
  Options o;
  ASSERT_TRUE(o.parse("contracts=" + contractFile(kCopy)));
  Report r = check(R"(
    extern "C" void copy_bytes(unsigned char* d, const unsigned char* s, unsigned n);
    CROSSCHECK_REALTIME void f(unsigned char* d, const unsigned char* s, unsigned len) {
      copy_bytes(d, s, len);
    })", o);
  EXPECT_FALSE(fn(r, "f").ok);
  EXPECT_TRUE(anyErrorContains(fn(r, "f"), "has no upper bound, which its contract needs"));
}

// --- legacy C idioms: globals, struct fields, tables, `--j` tests, intrinsics ------

TEST(Globals, TrackedWithAnAssumption) {
  Report r = check(R"(
    int nbits;
    CROSSCHECK_REALTIME int f() {
      nbits = 16; int c = 0;
      for (int i = 0; i < nbits; i++) c++;
      return c;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 16u);
  EXPECT_TRUE(anyAssumptionContains(f, "not modified by interrupts"));
}

TEST(Unsound, GlobalResetByACalleeInTheLoop) {
  Report r = check(R"(
    int k;
    static void touch() { k = 0; }
    CROSSCHECK_REALTIME int f() {
      k = 0;
      while (k < 10) { k++; touch(); }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Unsound, GlobalWhoseAddressIsTaken) {
  Report r = check(R"(
    int k;
    int* pk = &k;
    CROSSCHECK_REALTIME int f() {
      k = 0;
      while (k < 10) { k++; *pk = 0; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Unsound, VolatileGlobalLimit) {
  Report r = check(R"(
    volatile int lim;
    CROSSCHECK_REALTIME int f() { int c = 0; for (int i = 0; i < lim && i >= 0; i++) c++; return c; })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Fields, ReadThroughAPointerParameter) {
  Options o;
  ASSERT_TRUE(o.parse("input-range=1,64"));
  Report r = check(R"(
    struct Inst { unsigned short numTaps; const short* coeffs; };
    CROSSCHECK_REALTIME int dot(const Inst* S, const short* x) {
      int acc = 0;
      for (unsigned k = 0; k < S->numTaps; k++) acc += S->coeffs[k] * x[k];
      return acc;
    })", o);
  const FunctionReport& f = fn(r, "dot");
  EXPECT_TRUE(f.ok);
  EXPECT_EQ(f.loops.at(0).bound, 64u);
  EXPECT_TRUE(anyAssumptionContains(f, "S->numTaps are not modified"));
  EXPECT_TRUE(anyAssumptionContains(f, "input-range"));
}

TEST(Unsound, FieldWrittenInTheFunctionIsNotASymbol) {
  Report r = check(R"(
    struct C { int n; };
    CROSSCHECK_REALTIME int f(C* c) {
      int k = 0;
      c->n = 5;
      while (k < c->n) { k++; c->n = c->n + 1; }
      return k;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Tables, ConstTableGivesTheRangeOfItsEntries) {
  Report r = check(R"(
    static const unsigned char kLen[4] = {3, 8, 12, 5};
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 3) int kind) {
      int n = kLen[kind], s = 0;
      for (int i = 0; i < n; i++) s++;
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  EXPECT_EQ(fn(r, "f").loops.at(0).bound, 12u);
}

TEST(Loops, PreDecrementTest) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(1, 64) unsigned n) {
      unsigned j = n; int c = 0;
      do { c++; } while (--j);
      return c;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
}

TEST(Unsound, PreDecrementTestFromZero) {
  // j = 0: --j wraps to 2^32 - 1, and the loop runs about 2^32 times.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 64) unsigned n) {
      unsigned j = n; int c = 0;
      while (--j) c++;
      return c;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Cost, TargetIntrinsicsAndInlineAssembly) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(int a) {
      int r = ({ int t = a; __asm__ volatile ("nop" ::: "memory"); t; });
      __builtin_ia32_pause();
      return r;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.ok);
  EXPECT_TRUE(anyAssumptionContains(f, "inline assembly"));
  EXPECT_TRUE(anyAssumptionContains(f, "target intrinsics"));
}

// --- facts kept when a loop is left through `break` -------------------------------

TEST(Loops, BreakKeepsTheInvariantsForTheNextLoop) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 50) int n, const int* c) {
      int x = 0;
      while (x < n) { if (c[x]) break; x++; }
      int s = 0;
      while (x < n) { x++; s++; }   // needs x >= 0 on both exits of the first loop
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  ASSERT_EQ(fn(r, "f").loops.size(), 2u);
  EXPECT_EQ(fn(r, "f").loops[1].bound, 50u);
}

TEST(Loops, AssignmentFormOfAnIncrementGivesTheSameInvariant) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 50) int n, const int* c) {
      int x = 0;
      while (x < n) { if (c[x]) break; x = x + 1; }
      int s = 0;
      while (x < n) { x = 1 + x; s++; }
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  ASSERT_EQ(fn(r, "f").loops.size(), 2u);
  EXPECT_EQ(fn(r, "f").loops[1].bound, 50u);
}

TEST(Loops, BreakDoesNotGiveTheNegatedGuard) {
  // After the first loop x may be anywhere in [0, n]: n - x is at most 9, not 0.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 9) int n, CROSSCHECK_RANGE(0, 9) int m,
                              const int* c) {
      int x = 0;
      while (x < n) { if (c[x]) break; x++; }
      int s = 0;
      for (int j = 0; j < n - x + m; j++) s++;
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  ASSERT_EQ(fn(r, "f").loops.size(), 2u);
  EXPECT_EQ(fn(r, "f").loops[1].bound, 18u);
}

TEST(Loops, DoWhileLeftByBreakInItsFirstBody) {
  // The break may leave before `i` is ever tested against n.
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 9) int n, const int* c) {
      int i = 20;
      do { if (c[0]) break; i--; } while (i > n);
      int s = 0;
      for (int j = 0; j < i; j++) s++;   // i is 20 after a break in the first body
      return s;
    })");
  EXPECT_TRUE(fn(r, "f").ok);
  ASSERT_EQ(fn(r, "f").loops.size(), 2u);
  EXPECT_EQ(fn(r, "f").loops[1].bound, 20u);
}

// --- recursion ------------------------------------------------------------------

TEST(Recursion, LinearRecursionDepth) {
  // Per activation: test 2 + max(return 1, (n-1: 1, call 1, *: 1, return 1)) = 6.
  Report r = check(R"(
    CROSSCHECK_REALTIME unsigned long fact(CROSSCHECK_RANGE(0, 20) int n) {
      if (n <= 1) return 1;
      return n * fact(n - 1);
    })");
  const FunctionReport& f = fn(r, "fact");
  EXPECT_TRUE(f.ok);
  ASSERT_TRUE(f.recursion.has_value());
  EXPECT_EQ(f.recursion->activations, 20u);
  EXPECT_EQ(f.recursion->branching, 1u);
  EXPECT_EQ(f.wcet, 120u);
}

TEST(Recursion, PaperLinearExample) {
  // foo(a) = a > 4 ? foo(a - 2) + 3 + 6 : a + 6, called with a <= 10: depth 3.
  Report r = check(R"(
    CROSSCHECK_REALTIME int foo(CROSSCHECK_RANGE(-100, 10) int a) {
      if (a > 4) a = foo(a - 2) + 3;
      return a + 6;
    })");
  const FunctionReport& f = fn(r, "foo");
  EXPECT_TRUE(f.ok);
  ASSERT_TRUE(f.recursion.has_value());
  EXPECT_EQ(f.recursion->activations, 4u);  // a = 10, 8, 6, 4
}

TEST(Recursion, BinaryRecursionUsesTheTreeBound) {
  // The paper's binary countdown: 2^(x+1) - 1 calls.
  Report r = check(R"(
    CROSSCHECK_REALTIME int foo(CROSSCHECK_RANGE(0, 5) int x) {
      if (x > 0) return foo(x - 1) + foo(x - 1);
      return 1;
    })");
  const FunctionReport& f = fn(r, "foo");
  EXPECT_TRUE(f.ok);
  ASSERT_TRUE(f.recursion.has_value());
  EXPECT_EQ(f.recursion->branching, 2u);
  EXPECT_EQ(f.recursion->activations, 63u);
}

TEST(Recursion, DivideAndConquerIsLinearBySizePotential) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int range_sum(const int* a, CROSSCHECK_RANGE(0, 1024) int lo,
                                      CROSSCHECK_RANGE(0, 1024) int hi) {
      CROSSCHECK_REQUIRE(lo < hi);
      if (hi - lo <= 1) return a[lo];
      int mid = lo + (hi - lo) / 2;
      return range_sum(a, lo, mid) + range_sum(a, mid, hi);
    })");
  const FunctionReport& f = fn(r, "range_sum");
  EXPECT_TRUE(f.ok);
  ASSERT_TRUE(f.recursion.has_value());
  EXPECT_EQ(f.recursion->activations, 2047u);  // 2 * 1024 - 1
}

TEST(Recursion, UnboundedRecursionIsRejected) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(int n) {
      if (n == 0) return 0;
      return f(n - 1) + 1;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
  EXPECT_TRUE(anyErrorContains(fn(r, "f"), "cannot bound the recursion"));
}

TEST(Recursion, NonDecreasingRecursionIsRejected) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) {
      if (n == 0) return 0;
      return f(n) + 1;
    })");
  EXPECT_FALSE(fn(r, "f").ok);
}

TEST(Recursion, MutualRecursionIsRejected) {
  Report r = check(R"(
    int odd(int n);
    int even(int n) { return n == 0 ? 1 : odd(n - 1); }
    int odd(int n) { return n == 0 ? 0 : even(n - 1); }
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(0, 10) int n) { return even(n); }
    )");
  EXPECT_FALSE(fn(r, "f").ok);
}

// --- contracts ------------------------------------------------------------------

TEST(Contracts, RangeIsProvedAtCallSites) {
  Report r = check(R"(
    static int sum(const int* a, CROSSCHECK_RANGE(0, 16) int n) {
      int s = 0;
      for (int i = 0; i < n; ++i) s += a[i];
      return s;
    }
    CROSSCHECK_REALTIME int ok(const int* a) { return sum(a, 16); }
    CROSSCHECK_REALTIME int bad(const int* a) { return sum(a, 17); }
    CROSSCHECK_REALTIME int unknown(const int* a, int n) { return sum(a, n); }
    )");
  EXPECT_TRUE(fn(r, "ok").ok);
  EXPECT_FALSE(fn(r, "bad").ok);
  EXPECT_TRUE(anyErrorContains(fn(r, "bad"), "cannot prove the precondition"));
  EXPECT_FALSE(fn(r, "unknown").ok);
}

TEST(Contracts, RequireIsProvedAtCallSites) {
  Report r = check(R"(
    static int span(int lo, int hi) {
      CROSSCHECK_REQUIRE(lo <= hi);
      return hi - lo;
    }
    CROSSCHECK_REALTIME int ok(int x) { return span(x, x + 3); }
    CROSSCHECK_REALTIME int bad(int x) { return span(x + 1, x); }
    )");
  EXPECT_TRUE(fn(r, "ok").ok);
  EXPECT_FALSE(fn(r, "bad").ok);
}

// --- real-time profile -------------------------------------------------------------

struct ProfileCase {
  const char* name;
  const char* code;
  const char* message;
};

class Profile : public ::testing::TestWithParam<ProfileCase> {};

TEST_P(Profile, ViolationIsReported) {
  Report r = check(GetParam().code);
  const FunctionReport& f = fn(r, "f");
  EXPECT_FALSE(f.ok);
  EXPECT_TRUE(anyErrorContains(f, GetParam().message))
      << "errors: " << (f.errors.empty() ? "<none>" : f.errors.front());
}

INSTANTIATE_TEST_SUITE_P(
    RealTime, Profile,
    ::testing::Values(
        ProfileCase{"New", "CROSSCHECK_REALTIME int f() { int* p = new int(1); return *p; }",
                    "dynamic allocation"},
        ProfileCase{"Delete", "CROSSCHECK_REALTIME void f(int* p) { delete p; }",
                    "dynamic deallocation"},
        ProfileCase{"Malloc",
                    "extern \"C\" void* malloc(unsigned long);\n"
                    "CROSSCHECK_REALTIME void* f() { return malloc(16); }",
                    "dynamic allocation"},
        ProfileCase{"Throw", "CROSSCHECK_REALTIME void f(int x) { if (x) throw 1; }", "'throw'"},
        ProfileCase{"Try", "CROSSCHECK_REALTIME int f() { try { return 1; } catch (...) { return 0; } }",
                    "'try'"},
        ProfileCase{"Virtual",
                    "struct B { virtual int g() const; };\n"
                    "CROSSCHECK_REALTIME int f(const B& b) { return b.g(); }",
                    "virtual call"},
        ProfileCase{"FunctionPointer", "CROSSCHECK_REALTIME int f(int (*g)(int)) { return g(1); }",
                    "indirect call"},
        ProfileCase{"Goto", "CROSSCHECK_REALTIME int f(int x) { if (x) goto end; x = 1; end: return x; }",
                    "'goto'"},
        ProfileCase{"UnknownCallee", "int g(int);\nCROSSCHECK_REALTIME int f() { return g(1); }",
                    "no definition is available"},
        ProfileCase{"TransitiveAllocation",
                    "static int* make() { return new int(0); }\n"
                    "CROSSCHECK_REALTIME int f() { return *make(); }",
                    "is not real-time safe"},
        ProfileCase{"NonTrivialDestructor",
                    "struct Guard { ~Guard(); };\nCROSSCHECK_REALTIME void f() { Guard g; }",
                    "non-trivial destructor"}),
    [](const ::testing::TestParamInfo<ProfileCase>& info) { return std::string(info.param.name); });

TEST(Profile, DevirtualizedCallIsAllowed) {
  Report r = check(R"(
    struct B { virtual int g() const { return 1; } };
    struct D final : B { int g() const override { return 2; } };
    CROSSCHECK_REALTIME int f(const D& d) { return d.g(); }
    )");
  EXPECT_TRUE(fn(r, "f").ok);
}

TEST(Profile, PlacementNewIsAllowed) {
  Report r = check(R"(
    inline void* operator new(unsigned long, void* p) noexcept { return p; }
    struct P { int x; };
    CROSSCHECK_REALTIME int f(void* storage) { P* p = new (storage) P{3}; return p->x; }
    )");
  EXPECT_TRUE(fn(r, "f").ok);
}

TEST(Profile, UnannotatedFunctionsAreNotAnalysed) {
  Report r = check("int f() { int* p = new int(1); return *p; }");
  EXPECT_EQ(r.find("f"), nullptr);
  EXPECT_TRUE(r.allOk());
}

// --- deadlines and reporting -----------------------------------------------------

TEST(Deadline, MetAndMissed) {
  Report r = check(R"(
    CROSSCHECK_DEADLINE(10) int fast(int x) { return x + 1; }
    CROSSCHECK_DEADLINE(10) int slow(const int* a) {
      int s = 0;
      for (int i = 0; i < 100; ++i) s += a[i];
      return s;
    })");
  EXPECT_TRUE(fn(r, "fast").ok);
  EXPECT_EQ(*fn(r, "fast").deadline, 10u);
  EXPECT_FALSE(fn(r, "slow").ok);
  EXPECT_TRUE(fn(r, "slow").bounded);
  EXPECT_TRUE(anyErrorContains(fn(r, "slow"), "exceeds its deadline"));
}

// Response time under interrupt handlers (Lean Interrupts.response_time_bound).
TEST(Interrupts, ResponseTime) {
  Report r = check(R"(
    int ticks;
    CROSSCHECK_INTERRUPT(10) void isr() { ticks = ticks + 1; }
    CROSSCHECK_DEADLINE(100) int task(const int* a) {
      int s = 0;
      for (int i = 0; i < 4; ++i) s += a[i];
      return s;
    })");
  ASSERT_TRUE(fn(r, "isr").interruptHandler);
  ASSERT_TRUE(fn(r, "task").responseTime.has_value());
  std::uint64_t C = fn(r, "task").wcet, c = fn(r, "isr").wcet, R = *fn(r, "task").responseTime;
  // R is a fixed point of the iteration and at least the bound plus one activation
  EXPECT_EQ(R, C + c * ((R + 9) / 10));
  EXPECT_GE(R, C + c);
  EXPECT_TRUE(fn(r, "task").ok);
}

// Must be rejected: the cost bound meets the deadline, the response time does not.
TEST(Unsound, DeadlineMissedUnderInterrupts) {
  Report r = check(R"(
    int ticks;
    CROSSCHECK_INTERRUPT(5) void isr() { ticks = ticks + 1; ticks = ticks + 1; }
    CROSSCHECK_DEADLINE(40) int task(const int* a) {
      int s = 0;
      for (int i = 0; i < 4; ++i) s += a[i];
      return s;
    })");
  ASSERT_TRUE(fn(r, "task").bounded);
  EXPECT_LE(fn(r, "task").wcet, 40u);
  EXPECT_FALSE(fn(r, "task").ok);
  EXPECT_TRUE(anyErrorContains(fn(r, "task"), "under interrupts exceeds its deadline"));
}

// Must be rejected: a handler without a positive minimum inter-arrival time.
TEST(Unsound, InterruptWithoutPeriod) {
  Report r = check(R"(
    CROSSCHECK_INTERRUPT(0) void isr() {}
    CROSSCHECK_REALTIME int task(int x) { return x; })");
  EXPECT_FALSE(fn(r, "isr").ok);
  EXPECT_FALSE(fn(r, "task").responseTime.has_value());
}

TEST(Report, JsonContainsTheBound) {
  Report r = check("CROSSCHECK_REALTIME int f(int x) { return x + 1; }");
  std::string json = r.toJson();
  EXPECT_NE(json.find("\"name\": \"f\""), std::string::npos);
  EXPECT_NE(json.find("\"wcet\": 2"), std::string::npos);
  EXPECT_NE(json.find("\"ok\": true"), std::string::npos);
}

TEST(Options, Parsing) {
  Options o;
  EXPECT_TRUE(o.parse("report=out.json"));
  EXPECT_EQ(o.reportPath, "out.json");
  EXPECT_TRUE(o.parse("max-paths=4"));
  EXPECT_EQ(o.maxPaths, 4u);
  EXPECT_TRUE(o.parse("all"));
  EXPECT_FALSE(o.parse("weight-nonsense=3"));
  EXPECT_FALSE(o.parse("weight-arith=abc"));
  EXPECT_FALSE(o.parse("bogus"));
}

}  // namespace

// A potential per case whose case the entry decides (GopanReps, TPDB): `x` starts at 0, so
// the split on `x <= 50` is no use at the entry, but the case changes inside the loop.
TEST(PiecewisePotential, EntryDecidedCase) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f() {
      int x = 0, y = 0;
      while (y >= 0) {
        if (x <= 50) y = y + 1;
        else y = y - 1;
        x = x + 1;
      }
      return x;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  EXPECT_EQ(f.certificate, "emitted");
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_GE(f.loops[0].bound, 103u);  // 51 up, 52 down: 103 iterations
}

// Must not be bounded: past x = 50 the loop keeps raising y.
TEST(Unsound, EntryDecidedCaseNeverFalls) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f() {
      int x = 0, y = 0;
      while (y >= 0) {
        if (x <= 50) y = y + 1;
        else y = y + 0;
        x = x + 1;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// Affine equalities preserved by the body (Karr) and the bounds of a negated variable
// (MenloPark, TPDB): 2y - z = 199 and -1 <= z <= 1, so y >= 99 and x falls by at least 99.
TEST(Invariants, AffineEqualityAndNegation) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x) {
      int y = 100, z = 1;
      while (x >= 0) {
        x = x - y;
        y = y - z;
        z = -z;
      }
      return x;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  EXPECT_EQ(f.certificate, "emitted");
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_GE(f.loops[0].bound, 11u);  // x = 1000: 11 iterations
}

// Must not be bounded: without the negation y keeps falling (1, 0, -1, ...), and from
// x >= 1 the loop never ends (x rises again once y < 0); 2y - z is not preserved.
TEST(Unsound, AffineEqualityBroken) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x) {
      int y = 1, z = 1;
      while (x >= 0) {
        x = x - y;
        y = y - z;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// Integer rounding (Chvatal-Gomory): `2y >= 1` gives `y >= 1`, so `x` falls by `2y - 1 >= 1`
// (HeizmannHoenickeLeikePodelski-ATVA2013-Fig8, TPDB); certified, the checker's Farkas test
// accepting a constant up to `mu - 1`.
TEST(Invariants, IntegerRounding) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
      if (2 * y >= 1) {
        while (x >= 0) x = x - 2 * y + 1;
      }
      return x;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  EXPECT_EQ(f.certificate, "emitted");
}

// Must not be bounded: `2y >= 0` allows `y = 0`, where `x` grows by 1 forever.
TEST(Unsound, IntegerRoundingTooFar) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
      if (2 * y >= 0) {
        while (x >= 0) x = x - 2 * y + 1;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// A fact of the entry that the loop keeps (Bangalore_v4, TPDB): `y > x`, with the test
// `x >= 0`, gives `y >= 1`, the decrease of `x`.
TEST(Invariants, EntryFactKept) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
      if (y > x) {
        while (x >= 0) x = x - y;
      }
      return x;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  EXPECT_EQ(f.certificate, "emitted");
}

// Must not be bounded: `y >= x` allows `y = x = 0`, where the loop never ends.
TEST(Unsound, EntryFactTooWeak) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
      if (y >= x) {
        while (x >= 0) x = x - y;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}

// A loop that no incoming path enters (IntPath, TPDB): each branch makes `x != y`, which the
// merged state would forget; the states where the test is false skip the loop.
TEST(LoopEntry, NoPathEnters) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int i) {
      int x = 0, y = 0;
      if (i > 10) x = 1;
      else y = 1;
      while (x == y) { }
      return 0;
    })");
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
}

// Must not be bounded: the path with i <= 10 enters the loop, which never ends.
TEST(Unsound, OnePathEntersForever) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int i) {
      int x = 0, y = 0;
      if (i > 10) x = 1;
      while (x == y) { }
      return 0;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
}

// A disjunctive test whose potential is the larger side (Gothenburg, TPDB): the case split
// `x <= y` from the two sides of `x >= 0 || y >= 0`.
TEST(PiecewisePotential, DisjunctionLargerSide) {
  Options o;
  ASSERT_TRUE(o.parse("certificates=unused.json"));
  o.certificatesPath.clear();
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
      while (x >= 0 || y >= 0) {
        x = x - 1;
        y = y - 1;
      }
      return x;
    })", o);
  const FunctionReport& f = fn(r, "f");
  EXPECT_TRUE(f.bounded) << (f.errors.empty() ? "" : f.errors[0]);
  // (the TPDB program, inside `if (a == b)`, is certified, once per case of its entry; this
  // one is not yet: the generator does not show the potential of a copy positive)
  ASSERT_EQ(f.loops.size(), 1u);
  EXPECT_GE(f.loops[0].bound, 1001u);  // x = 1000: 1001 iterations
}

// Must not be bounded: `y` grows, so `y >= 0` holds forever once it does.
// `p != b` where `b` may differ at every test (memory, a register, a call, a variable whose address
// is taken or that a conditional names as an object): `p <= b` at one test says nothing of the next.
// `p` may step over `b` and wrap around: no bound (found by fuzz_bounds.py, 2026-12-30).
TEST(Unsound, DisequalityWithAValueReadAgain) {
  Report r = check(R"(
    typedef unsigned char uc;
    uc get();
    extern volatile uc reg;
    CROSSCHECK_REALTIME int chosen(CROSSCHECK_RANGE(0, 3) uc p) {
      uc l = p;
      for (p = 0; p != l; p += 1) l -= 1;
      return l > 1 ? l : l;
    }
    CROSSCHECK_REALTIME int memory(uc *q) {
      int a = 0;
      for (uc p = 0; p != *q; p += 1) { a++; *q -= 1; }
      return a;
    }
    CROSSCHECK_REALTIME int buffer(const uc *q) {
      uc p = 0;
      int i = 0;
      while (p != q[i]) { p += 1; i++; }
      return i;
    }
    CROSSCHECK_REALTIME int device() {
      int a = 0;
      for (uc p = 0; p != reg; p += 1) a++;
      return a;
    }
    CROSSCHECK_REALTIME int called() {
      int a = 0;
      for (unsigned short p = 0; p != get(); p += 1) a++;
      return a;
    }
    CROSSCHECK_REALTIME int escaped() {
      uc l = 3;
      uc *q = &l;
      int a = 0;
      for (uc p = 0; p != l; p += 1) { a++; *q -= 1; }
      return a;
    }
    CROSSCHECK_REALTIME int fixed(CROSSCHECK_RANGE(0, 100) uc n) {
      int a = 0;
      for (uc p = 0; p != n; p += 1) a++;
      return a;
    })");
  for (const char* f : {"chosen", "memory", "buffer", "device", "called", "escaped"})
    EXPECT_FALSE(fn(r, f).bounded) << f;
  EXPECT_TRUE(fn(r, "fixed").bounded);
}
// A loop inside a `do` loop is analysed for the first body and for the later ones: its reported
// bound is for both (it was the later ones' alone, 0 or 2 here: found by fuzz_bounds.py --jumps).
TEST(Unsound, InnerLoopOfTheFirstDoBody) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int emptied(CROSSCHECK_RANGE(0, 20) int p) {
      int a = 0, i = 0;
      do {
        while (p > 0) { a++; p--; }
        i++;
      } while (i < 5);
      return a;
    }
    CROSSCHECK_REALTIME int shorter() {
      int a = 0, i = 0;
      do {
        for (int j = 0; j < (i == 0 ? 10 : 2); j++) a++;
        i++;
      } while (i < 5);
      return a;
    }
    CROSSCHECK_REALTIME int refused(CROSSCHECK_RANGE(0, 20) int p, CROSSCHECK_RANGE(0, 20) int q) {
      int a = 0;
      do {
        while (p > 1) { a++; p = p / 2; }
        q = q / 3;
      } while (q <= p);
      return a;
    })");
  auto inner = [&](const char* f) {
    const auto& ls = fn(r, f).loops;
    return ls.size() == 2 ? ls[1] : LoopReport{};
  };
  EXPECT_TRUE(!inner("emptied").verified || inner("emptied").bound >= 20);
  EXPECT_TRUE(!inner("shorter").verified || inner("shorter").bound >= 10);
  EXPECT_TRUE(!inner("refused").verified || inner("refused").bound >= 4);
}
TEST(Unsound, DisjunctionOneSideGrows) {
  Report r = check(R"(
    CROSSCHECK_REALTIME int f(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
      while (x >= 0 || y >= 0) {
        x = x - 1;
        y = y + 1;
      }
      return x;
    })");
  EXPECT_FALSE(fn(r, "f").bounded);
  EXPECT_NE(fn(r, "f").certificate, "emitted");
}
