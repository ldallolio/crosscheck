// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Loop tests that certificates with potentials split between the loop and its body
// (`minic::Inputs::splitTests`), compared with their source.
#include <crosscheck/attributes.hpp>

CROSSCHECK_COST(1) int loop_input();

// a call in a loop test, behind a comparison: C calls it only when y > 0
CROSSCHECK_REALTIME int call_second(CROSSCHECK_RANGE(0, 100) int y) {
  while (y > 0 && loop_input() > 0) y = y - 1;
  return y;
}

// a call first: it runs at every test
CROSSCHECK_REALTIME int call_first(CROSSCHECK_RANGE(0, 100) int y) {
  while (loop_input() > 0 && y > 0) y = y - 1;
  return y;
}

// a disjunction
CROSSCHECK_REALTIME int either_one(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
  while (x > 0 || y > 0) {
    if (x > 0) x = x - 1;
    else y = y - 1;
  }
  return x + y;
}

// an update in the test: the old value is compared, and the last test updates too
CROSSCHECK_REALTIME int after(CROSSCHECK_RANGE(0, 100) int n) {
  int s = 0;
  while (n-- > 0) s = s + 1;
  return n;
}

// the new value is compared
CROSSCHECK_REALTIME int before(CROSSCHECK_RANGE(0, 100) int n) {
  while (--n >= 0) {
    if (loop_input() > 0) break;
  }
  return n;
}

// an update upwards, and a `continue` in the body
CROSSCHECK_REALTIME int up(CROSSCHECK_RANGE(0, 100) int n) {
  int i = 0, s = 0;
  while (i++ < n) {
    if (loop_input() > 0) continue;
    s = s + 1;
  }
  return s;
}
