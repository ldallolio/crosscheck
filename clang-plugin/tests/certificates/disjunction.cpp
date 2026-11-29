// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// A loop test that is a disjunction (Lean node `whileOr`, `check_sound`; example
// `orCert_sound`): the analyser starts the body once per alternative of the test, and the
// certificate checks it once given `x >= 0` and once given `y >= 0`; the potential
// x + y + 2 is at least 1 under each alternative, with the invariant x >= -1, y >= -1.
// Checked by the Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_REALTIME int drain(CROSSCHECK_RANGE(-1, 50) int x, CROSSCHECK_RANGE(-1, 50) int y) {
  while (x >= 0 || y >= 0) {
    if (x >= 0) x--;
    else y--;
  }
  return x + y;
}

// Each alternative a conjunction: the loop runs while one of two counters is in its range.
CROSSCHECK_REALTIME int either(CROSSCHECK_RANGE(0, 20) int i, CROSSCHECK_RANGE(0, 20) int j) {
  while ((i > 0 && i < 30) || (j > 0 && j < 30)) {
    if (i > 0) i--;
    else j--;
  }
  return i + j;
}
