// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// A trusted assumption (CROSSCHECK_ASSUME, listed in the report's assumptions) becomes the
// certificate node `assume`: the state is kept and the executions in which the assumption
// fails are blocked (Lean `check`, case `assume`; example `assumeCert_exec`). The bound
// holds for the executions that satisfy the assumption. In the exported source it is the
// statement `assume` (Lean `MStmt.assume`), and the checker prints it as ASSUMED. Checked by the Lean checker in the
// ctest certificates_accepted_by_lean_checker.
#include <crosscheck/attributes.hpp>
CROSSCHECK_COST(1) int read_input(void);
CROSSCHECK_REALTIME int count_input(void) {
  int n = read_input();
  CROSSCHECK_ASSUME(0 <= n && n <= 100);
  int c = 0;
  while (n > 0) { n--; c++; }
  return c;
}
// The number of rounds comes from an assumption in the loop before (TPDB `size11`).
int refill(int e) {
  CROSSCHECK_REQUIRE(e >= 0 && e <= 50);
  int a = 0;
  while (e > 0) {
    e--;
    int u = read_input();
    CROSSCHECK_ASSUME(u <= 7);
    a = u;
  }
  while (a > 0) a--;
  return a;
}
