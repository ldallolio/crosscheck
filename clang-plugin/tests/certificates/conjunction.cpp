// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Conjunctions and equalities in the test of an `if`: nested tests (mini-C `lowerCond`), so
// that the branch knows every conjunct (`m > 0` for the loop below). And a nest whose inner
// loop runs the outer potential down: the outer loop's ghost keeps `gamma >= 1`, a fact on
// values the body does not write (a projection of the entry). Checked by the Lean checker
// in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_REALTIME int steps(CROSSCHECK_RANGE(-1000, 1000) int m, CROSSCHECK_RANGE(-1000, 1000) int n) {
  int i = 0;
  if (m > 0 && n > m) {
    i = n;
    while (i > 0) {
      if (i < m) i = i - 1;
      else i = i - m;
    }
  }
  return i;
}

// `a == b` gives `a - b <= 0` and `b - a <= 0`: the update is `x = x - 1`.
CROSSCHECK_REALTIME int drift(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int a,
                              CROSSCHECK_RANGE(-1000, 1000) int b) {
  if (a == b) {
    while (x >= 0) x = x + a - b - 1;
  }
  return x;
}

// The inner loop ends the outer one: after it, y <= z < the outer potential's start.
CROSSCHECK_REALTIME int nest(CROSSCHECK_RANGE(-1000, 1000) int x, CROSSCHECK_RANGE(-1000, 1000) int y,
                             CROSSCHECK_RANGE(-1000, 1000) int z) {
  while (x == y && x > z) {
    while (y > z) {
      x = x - 1;
      y = y - 1;
    }
  }
  return x;
}
