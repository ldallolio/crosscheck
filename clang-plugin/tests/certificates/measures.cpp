// Potentials over the measures that the analysis finds for the loops, which need not occur in a test, and
// with the number under the input ranges as the search's objective (`withMeasures`).
#include <crosscheck/attributes.hpp>

// `2 x - y + 299` falls by 199 per round (`2 y - z` stays 199): `x` over about 100, not over 1.
int speeds(CROSSCHECK_RANGE(-1000, 1000) int x) {
  int y = 100, z = 1;
  while (x >= 0) {
    x = x - y;
    y = y - z;
    z = -z;
  }
  return 0;
}

// Paid by `x` alone (at most 1000), not by `x - y` (at most 2000) and `x`.
void parts(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y) {
  if (y < 0) return;
  while (x > y) {
    x -= y + 1;
    int z = 100 + 2 * y;
    while (z > 0) z--;
  }
}

// The end depends on a relation that only the analysis has (`y > x`, so `y >= 1` in the loop): the test for
// loops that may run for ever must not keep the certificate with potentials from being searched.
void falls(int x, int y) {
  if (y > x) {
    while (x >= 0) x = x - y;
  }
}

// Blocks of at most 8: the value of `n` is at least 1 in both branches, a fact that neither has (`n = x` where
// `x >= 1`, and `n = 8`); without it nothing is known about `x` at the head of its loop.
void blocks(int h, int w) {
  for (int y = h; y > 0; y--) {
    for (int x = w; x > 0;) {
      int n = x < 8 ? x : 8;
      x -= n;
      for (int i = n; --i >= 0;)
        ;
    }
  }
}

// The innermost loop moves the outer loop's counter (`i = k`), so its rounds are shared by all the
// rounds around it: `c + c n + c N + c m n`, not a product of the three. The bound needs `n - i - 1`
// times `m` together with `N - i`, the value of `N - k` where the innermost loop is entered.
void movesOuter(int n, int m, int N) {
  if (n >= 0 && m >= 0 && N >= 0) {
    int i = 0;
    while (i < n) {
      int j = 0;
      while (j < m) {
        j++;
        int k = i;
        while (k < N) k++;
        i = k;
      }
      i++;
    }
  }
}

// The second loop counts down what the first has added up: `x` has no fact at its head, and its bound
// needs `n * y`, though no test mentions `y` (after TPDB `amir8`).
void addsUp(int m, int n, int x, int y) {
  while (n-- > 0) {
    int a = x;
    for (int i = 0; i < m; i++) { int t = a; a = t; }
    int r = a;
    a = y;
    for (int i = 0; i < m; i++) { int t = a; a = t; }
    x = r + a;
  }
  while (x > 0) x--;
}

// Each round halves the step of an inner loop that goes down from the middle loop's counter: the
// limits reach the loops' counters through assignments and a division (after TPDB `realshellsort`).
void gaps(int size) {
  CROSSCHECK_REQUIRE(size >= 0);
  for (int step = size / 2; step > 0; step = step / 2)
    for (int i = 0; i < size; i++) {
      int j = i;
      while (j >= step) j = j - step;
    }
}
