// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Calls in a loop test: the certificate runs them before the first test and at the end of
// every iteration that does not leave the loop (here by `break`), as C evaluates the test;
// a call behind `&&` is counted in every iteration. Checked by the Lean checker in the
// ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_COST(1) int poll_device(void);
CROSSCHECK_REALTIME int wait_ready(CROSSCHECK_RANGE(0, 100) int n) {
  int i = 0;
  while (i < n && poll_device() == 0) {
    i++;
    if (i == 50) break;
  }
  return i;
}

// A decrement in the test: `while (n-- > 0) b` as `while (n > 0) { n--; b } n--`, and
// `--k >= 0` as an update before every test.
CROSSCHECK_REALTIME int count_down(CROSSCHECK_RANGE(0, 100) int n) {
  int c = 0;
  while (n-- > 0) c++;
  for (int k = n + 10; --k >= 0;) c++;
  return c;
}

// A call whose cost depends on its argument: `count_twice` calls `count_up(m)` twice. Its
// certificate with potentials pays each call by the callee's bound at the argument,
// `5 + 6·max(0, m)` (Lean `PCmd.call`, `QPot.addCall`): potential `16 + 12·max(0, m)`.
CROSSCHECK_REALTIME int count_up(CROSSCHECK_RANGE(0, 100) int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s++;
  return s;
}
CROSSCHECK_REALTIME int count_twice(CROSSCHECK_RANGE(0, 100) int m) {
  int a = count_up(m);
  int b = count_up(m);
  return a + b;
}
