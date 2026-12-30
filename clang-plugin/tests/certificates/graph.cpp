// Certificates on the control-flow graph (option graph-certificates; Lean
// `MiniC.graphValidated_sound`), checked in check_certificates.sh. `sum` is also the example
// `GraphExamples.sum_checks` of the Lean formalization (the same file gives it the same variable
// numbers: keep the functions and their order).
#include <crosscheck/attributes.hpp>
// Gulwani, Jain, Koskinen, PLDI 2009, Example 5 (TPDB speed_pldi09_fig4_5): the direction
// does not change in the loop; no single linear potential bounds it (the graph search finds a
// product with the flag, or copies of the loop by its direction).
void dirloop(int n, int i, int up) {
  while (i > 0 && i < n) {
    if (up > 0) i = i + 1;
    else i = i - 1;
  }
}

// a loop whose counter goes up or down by a flag set before it
void flagged(int n, int up) {
  int i = up > 0 ? 0 : n;
  while (0 <= i && i <= n) {
    if (up > 0) i++;
    else i--;
  }
}

int sum(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += i;
  return s;
}

// growth in one loop paid by the next, from any sign of y (TPDB t07): the potential before the
// test of a loop is compared under the test, not at the loop's head
void seqLoops(int x, int y) {
  while (x > 0) {
    x = x - 1;
    y = y + 2;
  }
  while (y > 0) y = y - 1;
}

// subtractive gcd: which of x and y shrinks changes with their order; copies of the loop's
// nodes by the sign of x - y
void gcd(int x, int y) {
  if (x <= 0 || y <= 0) return;
  while (x != y) {
    if (x < y) y = y - x;
    else x = x - y;
  }
}

// a nest whose inner loop halves its counter: the least potential has halves (15 n^2 / 2), so the
// certificate has a divisor (2)
CROSSCHECK_COST(1) int coin();
void siftAll(int n) {
  int t;
  if (n > 2) {
    for (int k = 1; k <= n - 1; k++) {
      int j = k;
      while (j > 0 && coin() > coin()) {
        t = coin();
        j = (j + 1) / 2 - 1;
      }
    }
  }
}

// the minimum of x and y falls and the other is set to any value (TPDB TelAviv-Amir-Minimum):
// copies of the loop by the sign of x - y; after the unknown value the sign of x is open, so
// max(0, x) <= max(0, y) under x < y needs its two cases, not the term of x on the larger side
void minimum(int x, int y) {
  while (x > 0 && y > 0) {
    if (x < y) {
      y = x - 1;
      x = coin();
    } else {
      x = y - 1;
      y = coin();
    }
  }
}

// a limit doubled while below n, an inner loop up to it each time: the costs add up to about 2n,
// a linear bound from the term 2n - lim (the gap n - lim falls by too little in the last round)
void doublingNest(int n) {
  int lim = 1;
  while (lim < n) {
    for (int i = 0; i < lim; i++) {
    }
    lim *= 2;
  }
}

// a halving loop inside a loop (the bit reversal of TACLeBench fft; the 50 rounds of `i` counted by
// the quotient `(101 - i) / 2`, as the invariant has `i <= 99`, not that i is even): the comparisons are proved
// from the assertions alone, not from the facts of the logarithms that only the search reads
void halvingInLoop() {
  int j = 0;
  for (int i = 0; i < 100; i += 2) {
    int m = 1024;
    while (m >= 2) m >>= 1;
    j += m;
  }
}

// steps that do not divide the range: 3 rounds of 3, counted by quotients
int unevenSteps() {
  int s = 0;
  for (int i = 0; i < 10; i += 4)
    for (int j = 0; j < 8; j += 3) s += j;
  return s;
}

// a value that at least halves by the loop's test: a logarithm of it, for every input (TPDB
// ChenFlurMukhopadhyay Ex1.05)
void halvesByTest(int x, int last) {
  while (x > 0 && 2 * x <= last) {
    last = x;
    x = coin();
  }
}

// the bit reversal of TACLeBench fft alone: where the function starts, m has no value, and the
// comparison there has terms over m whose signs nothing decides; their coefficients are 0 without
// a case per sign, so the search with `64 - i` (the gap of `i < 63` plus what `i += 2` takes from
// it, less one) and the logarithm of m stays within its cases (1926, the older engine's too)
void bitReverse() {
  int j = 0, m, n = 64;
  for (int i = 0; i < n - 1; i += 2) {
    m = 32;
    while (m >= 2 && j >= m) { j -= m; m >>= 1; }
    j += m;
  }
}

// two loop nests one after the other (TACLeBench fft: a bit reversal, then rounds over a doubled
// limit): each nest is searched apart, the later first, the earlier with the potential where the
// later starts given (the search by parts)
void twoNests(int* ip) {
  int j = 0, m, n = 64, max = 2;
  for (int i = 0; i < n - 1; i += 2) {
    m = 32;
    while (m >= 2 && j >= m) { j -= m; m >>= 1; }
    j += m;
  }
  while (n > max) {
    int level = max << 1;
    for (m = 1; m < max; m += 2)
      for (int i = m; i <= n; i += level) ip[i] += 1;
    max = level;
  }
}

// binary search (TACLeBench binarysearch): the comparison needs mid >= low, a sum of facts rounded
// once (2 mid - 2 low + 1 >= 0), proved first as a fact of its own (PolyCert)
int keys[15];
int bsearch(int x) {
  int low = 0, up = 14, found = -1;
  while (low <= up) {
    int mid = (low + up) >> 1;
    if (keys[mid] == x) {
      up = low - 1;
      found = mid;
    } else if (keys[mid] > x)
      up = mid - 1;
    else
      low = mid + 1;
  }
  return found;
}

// an unsigned parameter only shifted: its range is not a precondition (the callers need not prove
// it), so a call with a global of unknown value has a summary (TACLeBench isqrt_main)
unsigned long shiftedSeed;
int shiftOnly(unsigned long x) {
  int c = 0;
  for (int i = 0; i < 32; i++) {
    x <<= 2;
    c++;
  }
  return c;
}
int callShift() { return shiftOnly(shiftedSeed); }


// a triangular nest after a branch that sets its counters, which are parameters (TPDB Fig9a of
// Brockschmidt, Cook and Fuhs): the product search with the parameter never written (`n`) as
// multiplier, its comparisons with products of signs and the equality `j = i` of the inner exit
int stepNest(int k, int i, int j, int n) {
  if (k >= 1) {
    i = 0;
    while (i < n) {
      j = 0;
      while (j <= i) j = j + k;
      i = i + 1;
    }
  }
  return 0;
}

// A loop stepped by a variable that only grows (BrockschmidtCookFuhs-CAV2013-Introduction): `x - y`
// after the step has a sign that is not known, and is paid by the larger `x` (`y >= 1`); with only
// terms of the same linear part, `x - y` is kept at the head too and the bound doubles.
CROSSCHECK_REALTIME void growingStep(int x) {
  int y = 1;
  while (x > 0) {
    x = x - y;
    y = y + 1;
  }
}

// A loop whose direction is fixed on entry (TPDB exclusive_phases): the copies by the sign of
// `fwd`, which the loop does not change, give a linear bound; a bound with the product
// `fwd (n - i)` is not lower where every variable has the same value, only where they differ.
CROSSCHECK_REALTIME void onePhase(int i, int n, int fwd) {
  while (0 < i && i < n) {
    if (fwd > 0) ++i;
    else --i;
  }
}

// A nest whose inner loop runs up to a parameter (TPDB speedNestedMultipleDep): `n m`, not a
// product of three factors.
CROSSCHECK_REALTIME void rectNest(int n, int m) {
  int x = 0;
  while (x < n) {
    int y = 0;
    x++;
    while (y < m) y++;
  }
}

// A callee called in one calling context (TACLeBench ludcmp_main): a graph certificate of it in
// that context, `ctxCallee@1` (n = 5), is the caller's contract, not its bound for every n <= 1000.
CROSSCHECK_REALTIME int ctxCallee(CROSSCHECK_RANGE(0, 1000) int n) {
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) s += j;
  return s;
}
CROSSCHECK_REALTIME int ctxCaller() { return ctxCallee(5); }

// Callees whose graph certificate has a lower bound than their summary (TACLeBench fft_main): the
// caller's contract is the graph's bound. A geometric sum (a number: no parameter, no context) and
// an inner loop that continues its counter (`n`, not `n^2`: a bound in the parameter).
CROSSCHECK_REALTIME int geoSum() {
  int s = 0;
  for (int len = 1; len < 1000; len <<= 1)
    for (int j = 0; j < len; j++) s++;
  return s;
}
CROSSCHECK_REALTIME int geoSumCaller() { return geoSum(); }
CROSSCHECK_REALTIME int catchUp(int n) {
  int k = 0;
  for (int i = 0; i < n; i++)
    while (k < i) k++;
  return k;
}
CROSSCHECK_REALTIME int catchUpCaller(int m) { return catchUp(m); }

// A direction chosen by a disequality on entry (TPDB Loopus2011_ex3): copies by both atoms of
// `b != 0` at once decide the branch; a linear bound, no product with `b`.
CROSSCHECK_REALTIME void twoWays(int x, int b) {
  while (0 < x && x < 255) {
    if (b) x = x + 1;
    else x = x - 1;
  }
}

// Two counters that meet (TPDB genady): `i - j` falls by 2 per iteration, so in the last one it goes
// from 1 to -1 and `max(0, i - j)` falls by 1 only; the term `i - j + 1` falls by 2 (refinement for
// precision, `fallTerms`).
CROSSCHECK_REALTIME void meet() {
  int i = 1000, j = 1;
  while (i - j >= 1) {
    j = j + 1;
    i = i - 1;
  }
}

// Two phases under a disjunctive test (TPDB Parallel): the two ways into the body join, and the
// join keeps neither `x >= 0` nor `y >= 0`; the copies by the sign of `x >= 0` keep them apart
// (refinement for precision), so `x` costs once, not twice.
CROSSCHECK_REALTIME void twoPhases(int x, int y) {
  while (x >= 0 || y >= 0) {
    if (x >= 0) x = x - 1;
    else y = y - 1;
  }
}

// An exponential potential (TPDB non_linear18): the search's answer has a denominator, kept as the
// certificate's divisor (bound `... / 4`) rather than multiplied into a bound four times higher.
void mixGrow(CROSSCHECK_RANGE(0, 4) int x1, CROSSCHECK_RANGE(0, 4) int x2, CROSSCHECK_RANGE(0, 5) int x3) {
  while (x3 > 0) {
    int y1 = x1;
    int y2 = x2;
    x1 = y1 + 2 * y2;
    x2 = 3 * y1 + 4 * y2;
    x3 = x3 - 1;
  }
  while (x1 > 0) x1 = x1 - 1;
}

// Two counting loops (TPDB Sequence): the linear program's answer has thirds (`j` rises by 3);
// whole coefficients cost more, so the same attempt is made again with the fractions over their
// common denominator as the divisor, kept when lower (430, not 440).
void twoCounts() {
  int i = 0;
  int j = 5;
  while (i < 100) i = i + 1;
  while (j < 21) j = j + 3;
}

// Loop tests with an update, run before the test of its old or new value (`movableUpdates`).
void whileDec(CROSSCHECK_RANGE(0, 40) int n) {
  while (n--) {
  }
}
int preDec() {
  int s = 0;
  for (int k = 16; --k; ++s) {
    if (s == 3) continue;
  }
  return s;
}
void copyDown(const short *p, short *q, CROSSCHECK_RANGE(1, 160) int k) {
  while (k--) *q++ = *p++;
}
