// Potentials with a logarithm times a loop term (Lean `PotChecker.nlog_checks`): `n log n` instead of `n^2`.

// Each of the logarithmically many rounds costs `n`.
void levels(int n) {
  for (int i = n; i > 0; i = i / 2)
    for (int j = 0; j < n; j++)
      ;
}

// Each of `n` rounds costs a logarithm.
void searches(int n) {
  for (int i = 0; i < n; i++)
    for (int j = n; j > 0; j = j / 2)
      ;
}

// The passes of a bottom-up merge sort: `len` doubled up to `n`.
void passes(int n) {
  for (int len = 1; len < n; len = 2 * len)
    for (int i = 0; i < n; i++)
      ;
}
