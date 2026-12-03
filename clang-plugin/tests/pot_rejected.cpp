// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Functions that may run forever: no certificate with potentials may be written for them
// (check_certificates.sh, options `symbolic` and `pot-certificates`).

#include <crosscheck/attributes.hpp>

int skips_zero(int x) {  // an odd x jumps over 0
  if (x > 0) {
    while (x != 0) x = x - 2;
  }
  return 0;
}

int grows(int x) {
  while (x > 0) x = x + 1;
  return 0;
}

int refills(int a, int b) {  // the inner loop gives back what the outer one uses
  while (a > 0) {
    a = a - 1;
    while (b > 0) {
      b = b - 1;
      a = a + 1;
    }
    b = 1;
  }
  return 0;
}

int both_ways(int x) {
  while (x != 0) {
    if (x > 0) x = -x;
    else x = 1 - x;
  }
  return 0;
}

CROSSCHECK_COST(1) int unknown();
int asks(int x) {  // may ask for ever
  while (unknown() > 0) x = x + 1;
  return x;
}

int either(int x, int y) {  // x never changes
  while (x > 0 || y > 0) y = y - 1;
  return 0;
}

int past_zero(int n) {  // the body gives back what the test takes
  while (n-- > 0) n = n + 1;
  return n;
}
