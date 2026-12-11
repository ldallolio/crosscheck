// Certificates on the control-flow graph (option graph-certificates; Lean
// `MiniC.graphValidated_sound`), checked in check_certificates.sh. `sum` is also the example
// `GraphExamples.sum_checks` of the Lean formalization (the same file gives it the same variable
// numbers: keep the functions and their order).
// Gulwani, Jain, Koskinen, PLDI 2009, Example 5 (TPDB speed_pldi09_fig4_5): the direction
// does not change in the loop; no single linear potential bounds it.
void dirloop(int n, int i, int up) {
  while (i > 0 && i < n) {
    if (up > 0) i = i + 1;
    else i = i - 1;
  }
}

// a loop whose counter goes up or down by a flag set before it
void flagged(int n, int up) {
  int i = up > 0 ? 0 : n;
  while (0 <= i && i <= n) {
    if (up > 0) i++;
    else i--;
  }
}

int sum(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += i;
  return s;
}
