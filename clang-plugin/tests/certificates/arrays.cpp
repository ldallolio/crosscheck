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
  CROSSCHECK_REQUIRE(n >= 0);
  for (int i = 0; i < n; i++) {
    int lo = rowStart[i];
    int hi = rowStart[i + 1];
    int s = 0;
    for (int k = lo; k < hi; k++) s += val[k] * x[col[k]];
    y[i] = s;
  }
}
