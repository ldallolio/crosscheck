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

// A potential per case, the case changing inside the loop (Lean `whileCase`): Fig. 8b of
// Cook, See and Zuleger, `M - x` where `x <= M` and `M + 1` where `x > M` (one reset).
CROSSCHECK_REALTIME int reset(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(1, 100) int M) {
  while (x != M) {
    if (x > M) x = 0;
    else x = x + 1;
  }
  return x;
}

// The flag of TPDB svcomp_flag: `flag` where `x >= y`, `y - x + 1` before; the case
// `x < y` is dead in the copy that starts with `x >= y`.
CROSSCHECK_REALTIME int flagged(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(-100, 100) int y) {
  int flag = 1, c = 0;
  while (flag != 0) {
    if (x >= y) flag = 0;
    x = x + 1;
    c = c + 1;
  }
  return c;
}

// Four cases (two conditions: `x <= y` and the sign of `y`): `x` walks to `y` while `y` walks
// to 0 (Lean `whileP` with four cases).
CROSSCHECK_REALTIME int zig(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
  int s = 0;
  while (x != y) {
    if (x > y) {
      x--;
      if (y > 0) y--;
      else if (y < 0) y++;
    } else {
      x++;
    }
    s++;
  }
  return s;
}

// A test `a || b` whose parts are disequalities (Lean `whileP`, a test of two alternatives):
// x and y walk to 0, the potential |x| + |y| fixed by the case of the entry.
CROSSCHECK_REALTIME int walk(CROSSCHECK_RANGE(-10, 10) int x, CROSSCHECK_RANGE(-10, 10) int y) {
  int s = 0;
  while (x != 0 || y != 0) {
    if (x > 0) x--;
    else if (x < 0) x++;
    else if (y > 0) y--;
    else y++;
    s++;
  }
  return s;
}

// The body ends in a conditional whose branches leave different facts: each branch is an end
// of its own (Lean `checkEnd`), where the decrease is proved on that path only.
CROSSCHECK_COST(1) extern int choose(void);
CROSSCHECK_REALTIME int minStep(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(-100, 100) int y) {
  int z = 0;
  while (y > 0 && x > 0) {
    if (x > y) z = y;
    else z = x;
    if (choose() != 0) { y = y + x; x = z - 1; }
    else { x = y + x; y = z - 1; }
  }
  return z;
}

// Cases whose bounds on entry have nothing in common (x + 1, -b, -x): the loop is certified
// once per case of its entry (`if_0 (form <= 0) L else L`), each copy with its own entry bound
// (with the option `symbolic`; here, with ranges, one constant bound serves; Lean `whileP`).
CROSSCHECK_REALTIME int lobnya(CROSSCHECK_RANGE(-100, 100) int x, CROSSCHECK_RANGE(-100, 100) int b) {
  while (b != 0) {
    b = choose();
    x = x - 1;
    if (x >= 0) b = 1;
    else b = 0;
  }
  return x;
}
