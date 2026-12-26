// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Loops that step by a variable amount: the iterations left are a quotient by a variable,
// floor((n - i + s) / s) (Lean `Cell.den`), which the graph certificates' potentials multiply by
// the rounds of the loops around it. Without quotients the inner loop is paid at the smallest step
// in every round (`round1`: 11,020,803; `butterflies`: 40,409,615).
// Checked by the Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
// one round of a butterfly: `max` starts, each with about 2048 / max steps: 2048 + max in all
CROSSCHECK_REALTIME void round1(int* ip, CROSSCHECK_RANGE(1, 1024) int max) {
  for (int m = 0; m < max; m++)
    for (int i = m; i < 2048; i += max) ip[i] += 1;
}
// the sieve's marking loops: the step grows with the outer counter
CROSSCHECK_REALTIME void marks(char* c) {
  for (int p = 2; p < 100; p++)
    for (int q = p; q < 1000; q += p) c[q] = 1;
}
// the butterflies of an FFT: the step doubles every round, and each round costs about n / 4 steps
CROSSCHECK_REALTIME void butterflies(int* ip) {
  int n = 2048, max = 2;
  while (n > max) {
    int level = max << 1;
    for (int m = 1; m < max; m += 2)
      for (int i = m; i <= n; i += level) ip[i] += 1;
    max = level;
  }
}
// a nest of three loops, twice in one loop, then a nest of two (the shape of an LU decomposition and
// a substitution): the parts one by one, with the products of summed loop counts in large programs
int lu[100][100];
CROSSCHECK_REALTIME void decompose(CROSSCHECK_RANGE(1, 99) int n) {
  for (int i = 0; i < n; i++) {
    for (int j = i + 1; j <= n; j++)
      for (int k = 0; k < i; k++) lu[j][i] -= lu[j][k];
    for (int j = i + 1; j <= n; j++)
      for (int k = 0; k <= i; k++) lu[i][j] -= lu[k][j];
  }
  for (int i = 1; i <= n; i++)
    for (int j = 0; j < i; j++) lu[i][0] -= lu[j][0];
}
