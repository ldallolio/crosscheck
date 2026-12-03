// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Costs that grow with a product of inputs: certificates with potentials whose parts are
// multiplied by an input (Lean `QPot`, `qLe`), compared with their source.
#include <crosscheck/attributes.hpp>

CROSSCHECK_REALTIME int rectangle(int n, int m) {
  CROSSCHECK_REQUIRE(n >= 0 && n <= 1000 && m >= 0 && m <= 1000);
  int i = 0;
  while (i < n) {
    int j = 0;
    while (j < m) j = j + 1;
    i = i + 1;
  }
  return i;
}

CROSSCHECK_COST(1) int squares_input();

// amortised, with a loop over an input inside: `b` is refilled only from `a`
CROSSCHECK_REALTIME int refilled(CROSSCHECK_RANGE(0, 100) int n) {
  int a = n, b = 0;
  while (a > 0) {
    a = a - 1;
    b = b + 1;
    while (b > 0) {
      b = b - 1;
      for (int i = n - 1; i > 0; i--) {
        if (a > 0) {
          if (squares_input() > 0) {
            a = a - 1;
            b = b + 1;
          }
        }
      }
    }
  }
  return a;
}
