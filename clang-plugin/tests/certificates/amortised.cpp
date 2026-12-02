// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// An amortised nest: the inner loop consumes what the outer body adds to `b`, so the
// inner loop runs at most a + b times in all, not a times (a + b). The ordinary certificate
// multiplies; the certificate with potentials (`pot-certificates`) leaves the inner loop's
// potential to the next outer iteration (Lean `PotChecker.nestCert_checks`).
#include <crosscheck/attributes.hpp>

CROSSCHECK_REALTIME int nest(CROSSCHECK_RANGE(0, 100) int a, CROSSCHECK_RANGE(0, 100) int b) {
  while (a > 0) {
    a = a - 1;
    b = b + 1;
    while (b > 0) b = b - 1;
  }
  return a + b;
}

// The same with an equality test (`iteEq` in both kinds of certificates).
CROSSCHECK_REALTIME int nest_eq(CROSSCHECK_RANGE(0, 100) int a, CROSSCHECK_RANGE(0, 100) int b,
                                CROSSCHECK_RANGE(0, 100) int c) {
  while (a > 0) {
    a = a - 1;
    if (a == c) b = b + 2;
    else b = b + 1;
    while (b > 0) b = b - 1;
  }
  return a + b;
}

// A call of a function with an assumed cost, in a test: the inner loop consumes what earlier
// iterations added to `r` (Loopus 2015, example 1, with a range).
CROSSCHECK_COST(1) int amortised_input();
CROSSCHECK_REALTIME int nest_call(CROSSCHECK_RANGE(0, 100) int n) {
  int x = n;
  int r = 0;
  while (x > 0) {
    x = x - 1;
    r = r + 1;
    if (amortised_input() > 0) {
      int p = r;
      while (p > 0) p = p - 1;
      r = 0;
    }
  }
  return r;
}
