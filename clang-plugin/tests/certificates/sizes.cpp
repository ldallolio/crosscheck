// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Size facts (Paper I `prop:size-facts`, Lean `valid_whileSize`): a loop of at most N
// iterations in which a variable grows by at most h per iteration leaves it at most h*N
// above its value on entry, and at most h*(N-1) above at the start of every iteration.
// `after`: the second loop is bounded by the value of `y` that the first leaves (at most
// 300). `nested`: the inner loop is bounded by `x`, which the outer loop increases by 2
// per iteration (at most 100). Program certificates had a loop node for this (`whileSz`,
// retired on 2026-12-25); graph certificates bound both with one potential over the
// graph. Checked by the Lean checker in the ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_REALTIME int after(CROSSCHECK_RANGE(0, 100) int x, CROSSCHECK_RANGE(0, 100) int y) {
  while (x > 0) { x--; y += 2; }
  while (y > 0) y--;
  return y;
}
CROSSCHECK_REALTIME int nested(CROSSCHECK_RANGE(0, 50) int n) {
  int x = 0, c = 0;
  for (int i = 0; i < n; i++) {
    x += 2;
    int y = 0;
    while (y < x) { y++; c++; }
  }
  return c;
}
// A count raised at most once per iteration, declared with its starting value among other
// declarations (`int nrestp = 0, k, l;`: a sequence of commands on one edge of the graph),
// then bounding a later nest: the graph certificate needs `nrestp <= k` while the first loop
// runs (TPDB CPU2006 analyse_other, simplified).
CROSSCHECK_COST(1) int coin();
CROSSCHECK_REALTIME void countThenNest(CROSSCHECK_RANGE(-1000, 1000) int nr) {
  int nrestp = 0, k, l, i, j;
  for (k = 0; k < nr; k++) {
    if (coin()) {
      for (l = 0; l < nrestp; l++)
        if (coin()) break;
      if (l == nrestp) ++nrestp;
    }
  }
  for (i = 0; i < nrestp; i++)
    for (j = 0; j < nr; j++) {}
}
// A count of what a first loop finds, then nests over the count and over a count made from it:
// the graph certificate needs the size terms `naid + (nr - j)` and `natp + (naid - k)` (what the
// counts may still reach) and products of two terms (TPDB CPU2006 analyse_other, simplified).
CROSSCHECK_REALTIME void countThenNests(CROSSCHECK_RANGE(-1000, 1000) int nr) {
  int j, k, l, naid = 0, natp, naaid;
  for (j = 0; j < nr; j++)
    if (coin()) naid++;
  natp = 0;
  for (k = 0; k < naid; k++) {
    for (l = 0; l < natp; l++)
      if (coin()) break;
    if (l == natp) ++natp;
  }
  for (l = 0; l < natp; l++) {
    naaid = 0;
    for (k = 0; k < naid; k++)
      if (coin()) naaid++;
  }
}
