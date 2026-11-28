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
