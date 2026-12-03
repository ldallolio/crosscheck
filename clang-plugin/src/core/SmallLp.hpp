// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#pragma once

#include <cstdint>
#include <optional>
#include <vector>

namespace crosscheck {

/// Answer of `maximize`. `GaveUp`: a number became too large or there were too many steps;
/// the caller asks Z3 instead.
struct SmallLp {
  enum Kind { Optimal, Reached, Unbounded, NoSolution, GaveUp } kind = GaveUp;
  /// A solution `x[j] / den` and its value `value / den` (Optimal, Reached).
  std::vector<std::int64_t> x;
  std::int64_t den = 1, value = 0;
  /// Asked for by `dual`. Optimal: `y / den`, one per equation, with `A' y >= c` and `b y` the
  /// value (the proof that no value is larger). NoSolution: `A' y >= 0` and `b y < 0`.
  std::vector<std::int64_t> y;
  /// Entries of the table computed: the work done.
  std::uint64_t cells = 0;
};

/// Maximizes `c x` over the rationals `x >= 0` with `A x = b` (a row of `A` per equation), by
/// the simplex method on a table of integers with a common denominator (Bareiss' elimination:
/// every division is exact). Stops as soon as the value is at least `target`, if given
/// (`Reached`; also when the value has no upper limit, with a solution far enough on the ray).
SmallLp maximize(const std::vector<std::vector<std::int64_t>>& A, const std::vector<std::int64_t>& b,
                 const std::vector<std::int64_t>& c, std::optional<std::int64_t> target, bool dual = false);

}  // namespace crosscheck
