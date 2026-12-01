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
