// Potentials with the maximum of two loop terms, `max(0, n - x, m - y)` (Lean `facVal`,
// `Poly.exMax_checks`): loops that go on for either of two reasons, and two loops in a row on one counter.
// No sum of terms `max(0, e)` equals such a maximum: without it the bound adds the two inputs up.

// `8 max(0, n, m)` and a constant (Gulwani, Mehra and Chilimbi, POPL 2009, "simple single 2").
void either(int n, int m) {
  int x = 0, y = 0;
  for (;;) {
    if (x < n) {
      x++;
      y++;
    } else if (y < m) {
      x++;
      y++;
    } else
      break;
  }
}

// The second loop goes on where the first stopped.
void goesOn(int x, int n, int m) {
  while (x < n) x++;
  while (x < m) x++;
}
