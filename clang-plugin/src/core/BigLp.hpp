// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
//
// Large linear programs in floating point, solved by HiGHS. Untrusted: used only to propose
// potentials, which are rounded to rationals and proved again, exactly, by the certificates that
// the checker reads.
#pragma once

#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <utility>
#include <string>
#include <vector>

namespace crosscheck::cert {

/// A linear expression `sum c[v] * v + k` over the variables of a `BigLp`.
struct LinX {
  std::map<int, double> c;
  double k = 0;
  LinX() = default;
  explicit LinX(double k0) : k(k0) {}
  static LinX var(int v) {
    LinX e;
    e.c[v] = 1;
    return e;
  }
  LinX& add(const LinX& o, double m = 1) {
    for (const auto& [v, x] : o.c) c[v] += m * x;
    k += m * o.k;
    return *this;
  }
};

/// A linear program: variables with bounds and costs, rows `lo <= sum a x <= hi`, cost minimized.
class BigLp {
 public:
  static constexpr double kInf = std::numeric_limits<double>::infinity();
  static constexpr long kMipNodes = 2000;
  int var(double lo = 0, double hi = kInf, double cost = 0);
  void setCost(int v, double cost) { cost_[static_cast<std::size_t>(v)] = cost; }
  /// `v` held at `value`.
  void fix(int v, double value) { lo_[static_cast<std::size_t>(v)] = hi_[static_cast<std::size_t>(v)] = value; }
  /// The variable `v` takes whole values (a mixed-integer program, solved by branch and bound).
  void integer(int v) {
    integer_.resize(lo_.size(), 0);
    integer_[static_cast<std::size_t>(v)] = 1;
  }
  /// `lo <= e <= hi` (the constant of `e` moved to the bounds).
  void row(const LinX& e, double lo, double hi);
  void eq(const LinX& e) { row(e, 0, 0); }   ///< `e = 0`
  void geq(const LinX& e) { row(e, 0, kInf); }  ///< `e >= 0`
  /// Row `i` made free (diagnosis: the program without some of its rows).
  void freeRow(std::size_t i) { rowLo_[i] = -kInf, rowHi_[i] = kInf; }
  std::size_t vars() const { return lo_.size(); }
  std::size_t rows() const { return rowLo_.size(); }
  std::size_t nonzeros() const { return value_.size(); }
  enum class Result { Optimal, Infeasible, Unknown };
  /// A key of the matrix (sizes, positions and values of the nonzeros), not of the bounds or costs:
  /// programs that differ only in their numbers on the right have the same key.
  std::uint64_t matrixKey() const;
  /// A key of the whole program (matrix, bounds of the rows and variables, costs, integrality).
  std::uint64_t programKey() const;
  /// The same program, bit for bit (what `solve` reads besides its limits).
  bool sameProgram(const BigLp& o) const;
  /// Infeasible by the multipliers `y` of the rows (a Farkas certificate, checked here in floating
  /// point with a margin): `y A x` is at least `L` by the rows and at most `M` over the variables'
  /// bounds, and `L > M`. Tried with `y` and `-y`.
  bool refutedBy(const std::vector<double>& y) const;
  /// Solves without presolve and, when infeasible, gives HiGHS's dual ray in `y` (true). With
  /// `why` (diagnosis only): the ray even when `refutedBy` refuses it, and in `*why` what happened.
  bool farkasRay(long iterations, double seconds, std::vector<double>& y, std::string* why = nullptr) const;
  /// Solves by the simplex method, on one thread, within `iterations` (the limit that decides, so
  /// that the answer does not depend on the machine) and `seconds` (a backstop only; `*stopped`
  /// set when it stopped the solver); the values of the variables in `x` when Optimal, the
  /// iterations used in `used`. With integer variables, by branch and bound within `kMipNodes`
  /// nodes (also a limit that decides); stopped there, the best whole solution found, if any.
  /// Without `retry`, a numerical failure is not solved again (`Unknown`).
  Result solve(long iterations, double seconds, std::vector<double>* x, long* used = nullptr,
               bool* stopped = nullptr, bool retry = true) const;
  /// For large sparse programs: the interior point method without crossover, then the simplex on the
  /// variables it leaves above a tolerance (the others fixed to 0), which gives a vertex close to the
  /// optimum; only when the interior point method reports an optimum. Limits as in
  /// `solve`, an interior point iteration counted as `kInteriorCost` of the simplex. `Infeasible` only
  /// from the interior point method on the whole program; `Unknown` when the smaller one fails.
  static constexpr long kInteriorCost = 100;
  Result solveInterior(long iterations, double seconds, std::vector<double>* x, long* used, bool* stopped) const;

  /// The simplex without presolve on the program with its rows and columns scaled by powers of two to
  /// entries near 1 in the geometric mean (a program whose entries span 1 to 10^7 made HiGHS stop
  /// with an error, with its own scaling and by every method). For bounds 0 and infinity on the
  /// variables; limits and answer as in `solve`.
  Result solveScaled(long iterations, double seconds, std::vector<double>* x, long* used, bool* stopped) const;

 private:
  std::vector<double> lo_, hi_, cost_;
  std::vector<char> integer_;
  std::vector<double> rowLo_, rowHi_;
  std::vector<int> start_{0}, index_;
  std::vector<double> value_;
};

}  // namespace crosscheck::cert
