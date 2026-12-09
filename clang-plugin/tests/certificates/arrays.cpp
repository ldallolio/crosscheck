// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
// Loops whose length is read from an array (Lean `checkPotA_sound`, theorem
// `MiniC.potValidatedA_sound`): a sparse matrix in compressed rows, whose row `i` holds the
// entries `rowStart[i]` to `rowStart[i + 1] - 1`. Checked in check_certificates.sh with the
// options `symbolic` and `minic`.
#include <crosscheck/attributes.hpp>

// y = A x for a sparse matrix of `n` rows and `nnz` entries; the row starts only go up
CROSSCHECK_REALTIME void spmv(int n, int nnz, const int* rowStart, const int* col,
                              const int* val, const int* x, int* y) {
  CROSSCHECK_REQUIRE(n >= 0 && nnz >= 0);
  CROSSCHECK_FORALL(j, 0 <= j && j < n, rowStart[j] <= rowStart[j + 1]);
  CROSSCHECK_FORALL(j, 0 <= j && j <= n, 0 <= rowStart[j] && rowStart[j] <= nnz);
  for (int i = 0; i < n; i++) {
    int lo = rowStart[i];
    int hi = rowStart[i + 1];
    int s = 0;
    for (int k = lo; k < hi; k++) s += val[k] * x[col[k]];
    y[i] = s;
  }
}

// the sum of each row's entries, stored at its row (the example of the Lean file PotArray)
CROSSCHECK_REALTIME void rows(int n, int nnz, const int* rowStart, int* out) {
  CROSSCHECK_REQUIRE(n >= 0 && nnz >= 0);
  CROSSCHECK_FORALL(j, 0 <= j && j < n, rowStart[j] <= rowStart[j + 1]);
  CROSSCHECK_FORALL(j, 0 <= j && j <= n, 0 <= rowStart[j] && rowStart[j] <= nnz);
  for (int i = 0; i < n; i++) {
    int lo = rowStart[i];
    int hi = rowStart[i + 1];
    int s = 0;
    for (int k = lo; k < hi; k++) s += out[k];
    out[i] = s;
  }
}

// the inner loop right after the reads (the facts of the arrays are known only from there on)
CROSSCHECK_REALTIME void clearRows(int n, int nnz, const int* rowStart, int* out) {
  CROSSCHECK_REQUIRE(n >= 0 && nnz >= 0);
  CROSSCHECK_FORALL(j, 0 <= j && j < n, rowStart[j] <= rowStart[j + 1]);
  CROSSCHECK_FORALL(j, 0 <= j && j <= n, 0 <= rowStart[j] && rowStart[j] <= nnz);
  for (int i = 0; i < n; i++) {
    int lo = rowStart[i];
    int hi = rowStart[i + 1];
    for (int k = lo; k < hi; k++) out[k] = 0;
  }
}
