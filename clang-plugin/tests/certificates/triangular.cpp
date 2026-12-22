// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Triangular loop nests: an inner loop whose entry bound is the potential of the
// enclosing loop (`j` from `i` to `n`) makes the enclosing body cost `a + c * gamma_j`,
// and the enclosing loop is certified with the amortised bound (Lean `triOk`,
// `triloop_sound`) instead of the number of iterations times the largest body cost.
// Checked by the Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
int a[128];
CROSSCHECK_REALTIME void suffix(void) {
  for (int i = 0; i < 100; i++)
    for (int j = i; j < 100; j++) a[j] += a[i];
}
CROSSCHECK_REALTIME void bubble(void) {
  for (int i = 0; i < 99; i++)
    for (int j = 0; j < 99 - i; j++)
      if (a[j] > a[j + 1]) { int t = a[j]; a[j] = a[j + 1]; a[j + 1] = t; }
}
CROSSCHECK_REALTIME void step2(CROSSCHECK_RANGE(0, 60) int n) {
  for (int i = 0; i < n; i += 2)
    for (int j = i; j < n; j++) a[j] -= 1;
}
CROSSCHECK_REALTIME void three(void) {
  for (int i = 0; i < 20; i++)
    for (int j = i; j < 20; j++)
      for (int k = j; k < 20; k++) a[k] += 1;
}
// A nest of three loops whose innermost loop runs under a test of the outer counter: only the
// loops' exit tests count as loop counters in the products of summed counts, not `i != 0`
// (with it, 2,913,190).
CROSSCHECK_REALTIME int guarded(CROSSCHECK_RANGE(0, 99) int n) {
  int w = 0;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j <= n; j++) {
      w = j;
      if (i != 0)
        for (int k = 0; k < i; k++) w -= k;
      w++;
    }
  return w;
}
// Two nests in one loop (the shape of LU decomposition): more loop terms than the search takes,
// so the loops' guards are tried first in one more attempt (without it, 14,643,887 against
// 2,075,243).
CROSSCHECK_REALTIME int twoInner(CROSSCHECK_RANGE(0, 99) int n) {
  int w = 0;
  for (int i = 0; i < n; i++) {
    for (int j = i + 1; j <= n; j++) {
      w = j;
      if (i != 0)
        for (int k = 0; k < i; k++) w -= k;
      w++;
    }
    for (int j = i + 1; j <= n; j++) {
      for (int k = 0; k <= i; k++) w -= k;
      w++;
    }
  }
  return w;
}
// The same, then a triangle (the shape of TACLeBench `ludcmp_test`): the cubic potential's
// coefficients, snapped to fractions of the divisor 22,308, miss one comparison by 1 / 22,308;
// a constant added to its larger side (`repairConstants`) proves it (11,734,002 before, 2,135,343).
CROSSCHECK_REALTIME int twoPhase(CROSSCHECK_RANGE(0, 99) int n) {
  int w = 0;
  for (int i = 0; i < n; i++) {
    for (int j = i + 1; j <= n; j++) {
      w = j;
      if (i != 0)
        for (int k = 0; k < i; k++) w -= k;
      w++;
    }
    for (int j = i + 1; j <= n; j++) {
      for (int k = 0; k <= i; k++) w -= k;
      w++;
    }
  }
  for (int i = 1; i <= n; i++)
    for (int j = 0; j < i; j++) w += j;
  return w;
}
// An inner loop from 0 to the outer counter: its entry bound grows while the outer
// potential falls; certified with the node `whileUp` (Lean `upOk`, `uploop_sound`), in
// whose body the logical variable is what the outer potential has lost (`k - pot`).
CROSSCHECK_REALTIME void prefix(void) {
  for (int i = 0; i < 100; i++)
    for (int j = 0; j < i; j++) a[i] += a[j];
}
CROSSCHECK_REALTIME void insertion(void) {
  for (int i = 1; i < 100; i++) {
    int j = i;
    while (j > 0 && a[j - 1] > a[j]) { int t = a[j]; a[j] = a[j - 1]; a[j - 1] = t; j--; }
  }
}
CROSSCHECK_REALTIME void upto(void) {
  for (int i = 0; i < 30; i++)
    for (int j = 0; j <= i; j++) a[j] += 1;
}
