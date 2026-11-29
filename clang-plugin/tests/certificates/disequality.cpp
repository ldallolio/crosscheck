// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// A loop test with a disequality (Lean node `whileNe`, `check_sound`; example `neCert_exec`):
// the invariant keeps `x - y >= 0`, so `x != y` is `x - y >= 1` in the body, and `x == y`
// after the loop. A test with an equality is split into two inequalities. Checked by the
// Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_REALTIME int close_gap(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
  if (x < y) return 0;
  while (x != y) x--;
  int c = 0;
  while (x == y && c < 10) c++;
  return c;
}

// A disequality on a counter that goes up to a parameter.
CROSSCHECK_REALTIME int count_to(CROSSCHECK_RANGE(0, 50) int n) {
  int i = 0;
  while (i != n) i++;
  return i;
}

// The sign of x - y is fixed by the entry only: the loop is lowered once per sign
// (`if (x - y >= 0) loop else loop`), each copy a `whileNe` loop.
CROSSCHECK_REALTIME int meet(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
  while (x != y) {
    if (x > y) y++;
    else x++;
  }
  return x;
}

// The sign of x - y changes from one iteration to the next (subtractive gcd): the body once
// given x - y >= 1 and once given x - y <= -1 (Lean node `whileNeD`, example `gcdCert_sound`);
// the potential x + y - 2 is positive only because x != y.
CROSSCHECK_REALTIME int gcd(CROSSCHECK_RANGE(1, 100) int x, CROSSCHECK_RANGE(1, 100) int y) {
  while (x != y) {
    if (x < y) y = y - x;
    else x = x - y;
  }
  return x;
}
