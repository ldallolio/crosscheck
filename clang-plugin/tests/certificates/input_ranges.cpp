// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Inputs with ranges: a potential over the inputs, found without their ranges, with the number that the
// ranges give it (a search under the constant limits paid `advance` a product of them, 3,022,003); and
// the largest value of a sum of terms that are never large together (`toward`: `|x|` once, not twice).
// Checked by the Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_COST(1) int more();
// the inner loop moves the outer counter on: linear in `size`, whatever `limit` (after `xdr3dfcoord` of
// CPU2006, Sinn, Zuleger and Veith 2017)
CROSSCHECK_REALTIME void advance(CROSSCHECK_RANGE(-1000, 1000) int size, CROSSCHECK_RANGE(-1000, 1000) int limit) {
  int i = 0;
  while (i < size) {
    int again = 0;
    if (i + 1 < size)
      if (more()) again = 1;
    i++;
    int run = 0;
    while (again && run < limit) {
      run++;
      i++;
      again = 0;
      if (i < size && more()) again = 1;
    }
    for (int k = 0; k < run; k += 3) {
    }
  }
}
// up or down to 0: the two terms `max(0, x)` and `max(0, -x)` are never large together
CROSSCHECK_REALTIME void toward(CROSSCHECK_RANGE(-1000, 1000) int x) {
  while (x != 0) {
    if (x > 0) x--;
    else x++;
  }
}
// two nested loops over four ranges: without the ranges a bound with a product, whose number is proved
// without a search among the products of the ranges (which took hours for TPDB `jama_ex6`, one loop
// deeper); the lower of it and the bound found with the ranges is kept
CROSSCHECK_REALTIME void grid(CROSSCHECK_RANGE(-1000, 1000) int a, CROSSCHECK_RANGE(-1000, 1000) int b,
                              CROSSCHECK_RANGE(-1000, 1000) int c, CROSSCHECK_RANGE(-1000, 1000) int d) {
  for (int i = a; i <= b; i++)
    for (int j = c; j <= d; j++) {
    }
}
