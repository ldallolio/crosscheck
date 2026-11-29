// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Loops bounded once per case of their entry: no affine potential holds for every entry,
// but the loop keeps a case (the sign of `x`, the direction `fwd`), and each case has an
// affine potential of its own. The analyser analyses the loop once per case; the
// certificate is `if (case) L1 else L2` with a test of weight 0 (Lean `valid_ite` through
// `check_sound`), the two copies of the loop with different potentials, and mini-C's normal
// form drops that test when the copies are the same program (`MiniC.ite_same`).
// Checked by the Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>

// The sign of x never changes: potential x if x >= 1 on entry, -x otherwise.
CROSSCHECK_REALTIME int toZero(CROSSCHECK_RANGE(-100, 100) int x) {
  while (x != 0) {
    if (x > 0) x = x - 1;
    else x = x + 1;
  }
  return x;
}

// A direction fixed on entry: potential n - i forwards, i backwards.
CROSSCHECK_REALTIME int phases(CROSSCHECK_RANGE(-100, 100) int i, CROSSCHECK_RANGE(-100, 100) int n,
                               CROSSCHECK_RANGE(-100, 100) int fwd) {
  while (0 < i && i < n) {
    if (fwd > 0) ++i;
    else --i;
  }
  return i;
}

// Three cases (dir < 1, dir = 1, dir > 1): two nested splits.
CROSSCHECK_REALTIME int direction(CROSSCHECK_RANGE(1, 99) int m, CROSSCHECK_RANGE(1, 100) int n,
                                  CROSSCHECK_RANGE(-5, 5) int dir) {
  int i = m;
  while (0 < i && i < n) {
    if (dir == 1) i++;
    else i--;
  }
  return i;
}
