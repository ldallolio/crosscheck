// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "SmallLp.hpp"

#include <algorithm>
#include <numeric>

namespace crosscheck {

namespace {

using I128 = __int128;
/// The largest absolute value kept in the table.
constexpr std::int64_t kMax = std::int64_t{1} << 61;
constexpr std::size_t kSteps = 400;
/// After so many steps the rule that cannot run in circles (Bland's) chooses the column.
constexpr std::size_t kBlandAfter = 60;

struct Table {
  std::size_t m, n, w;               // equations, variables; columns before the last one
  std::vector<std::int64_t> t;       // (m + 2) rows of w + 1: the equations, sum of the artificials, objective
  std::vector<std::size_t> basis;    // n + i: the artificial variable of row i
  std::int64_t den = 1;
  std::uint64_t cells = 0;
  bool big = false;

  std::int64_t& at(std::size_t i, std::size_t j) { return t[i * (w + 1) + j]; }

  /// The element at (r, q) is positive.
  void pivot(std::size_t r, std::size_t q) {
    const std::int64_t p = at(r, q);
    for (std::size_t i = 0; i < m + 2; ++i) {
      if (i == r) continue;
      const std::int64_t k = at(i, q);
      if (k == 0 && p == den) continue;
      for (std::size_t j = 0; j <= w; ++j) {
        const I128 v = (static_cast<I128>(at(i, j)) * p - static_cast<I128>(k) * at(r, j)) / den;
        if (v > kMax || v < -kMax) {
          big = true;
          return;
        }
        at(i, j) = static_cast<std::int64_t>(v);
      }
    }
    cells += (m + 2) * (w + 1);
    den = p;
    basis[r] = q;
  }

  /// The column to enter for the objective of row `obj`; n: none.
  std::size_t column(std::size_t obj, bool bland) {
    std::size_t q = n;
    for (std::size_t j = 0; j < n; ++j)
      if (at(obj, j) > 0 && (q == n || at(obj, j) > at(obj, q))) {
        q = j;
        if (bland) break;
      }
    return q;
  }

  /// The row that leaves for column q; m: none.
  std::size_t row(std::size_t q) {
    std::size_t r = m;
    for (std::size_t i = 0; i < m; ++i) {
      if (at(i, q) <= 0) continue;
      if (r == m) {
        r = i;
        continue;
      }
      const I128 a = static_cast<I128>(at(i, w)) * at(r, q), b = static_cast<I128>(at(r, w)) * at(i, q);
      if (a > b) continue;
      // Equal: an artificial variable first, then the smaller index.
      const bool ai = basis[i] >= n, ar = basis[r] >= n;
      if (a < b || (ai != ar ? ai : basis[i] < basis[r])) r = i;
    }
    return r;
  }
};

}  // namespace

SmallLp maximize(const std::vector<std::vector<std::int64_t>>& A, const std::vector<std::int64_t>& b,
                 const std::vector<std::int64_t>& c, std::optional<std::int64_t> target, bool dual) {
  SmallLp out;
  const std::size_t n = c.size();
  std::vector<std::size_t> rows;
  for (std::size_t i = 0; i < A.size(); ++i) {
    if (std::any_of(A[i].begin(), A[i].end(), [](std::int64_t v) { return v != 0; })) rows.push_back(i);
    else if (b[i] != 0) {
      out.kind = SmallLp::NoSolution;
      return out;
    }
  }
  Table T;
  T.m = rows.size();
  T.n = n;
  T.w = dual ? n + T.m : n;  // with the artificial variables' columns, where `y` is read
  T.t.assign((T.m + 2) * (T.w + 1), 0);
  std::vector<std::int64_t> sign;
  auto ok = [](std::int64_t v) { return v <= kMax && v >= -kMax; };
  I128 total = 0;
  for (std::size_t i = 0; i < T.m; ++i) {
    const std::vector<std::int64_t>& a = A[rows[i]];
    if (!ok(b[rows[i]])) return out;
    const std::int64_t s = b[rows[i]] < 0 ? -1 : 1;
    for (std::size_t j = 0; j < n; ++j) {
      if (!ok(a[j])) return out;
      T.at(i, j) = s * a[j];
    }
    T.at(i, T.w) = s * b[rows[i]];
    if (dual) T.at(i, n + i) = 1;
    sign.push_back(s);
    T.basis.push_back(n + i);
  }
  for (std::size_t j = 0; j <= T.w; ++j) {
    if (j >= n && j < T.w) continue;
    total = 0;
    for (std::size_t i = 0; i < T.m; ++i) total += T.at(i, j);
    if (total > kMax || total < -kMax) return out;
    T.at(T.m, j) = static_cast<std::int64_t>(total);
  }
  for (std::size_t j = 0; j < n; ++j) {
    if (!ok(c[j])) return out;
    T.at(T.m + 1, j) = c[j];
  }

  auto duals = [&](std::size_t obj, bool first) {
    if (!dual) return;
    out.den = T.den;
    out.y.assign(A.size(), 0);
    for (std::size_t i = 0; i < T.m; ++i)
      out.y[rows[i]] = -sign[i] * ((first ? T.den : 0) + T.at(obj, n + i));
  };
  std::size_t steps = 0;
  // First a solution: the artificial variables become zero.
  while (T.at(T.m, T.w) > 0) {
    if (++steps > kSteps) return out;
    const std::size_t q = T.column(T.m, steps > kBlandAfter);
    if (q == n) {
      out.kind = SmallLp::NoSolution;
      out.cells = T.cells;
      duals(T.m, true);
      return out;
    }
    const std::size_t r = T.row(q);
    if (r == T.m) return out;  // (does not happen: the sum is at least 0)
    T.pivot(r, q);
    if (T.big) return out;
  }
  // An artificial variable still in the basis has value 0: out of it, or its row says nothing.
  for (std::size_t i = 0; i < T.m; ++i) {
    if (T.basis[i] < n) continue;
    std::size_t q = 0;
    while (q < n && T.at(i, q) == 0) ++q;
    if (q == n) continue;
    if (T.at(i, q) < 0)
      for (std::size_t j = 0; j <= T.w; ++j) T.at(i, j) = -T.at(i, j);
    T.pivot(i, q);
    if (T.big) return out;
  }

  // The value is `-T.at(m + 1, w) / den`.
  const std::size_t obj = T.m + 1;
  auto answer = [&](SmallLp::Kind k, std::size_t ray, std::int64_t far) {
    out.kind = k;
    out.cells = T.cells;
    out.den = T.den;
    out.x.assign(n, 0);
    for (std::size_t i = 0; i < T.m; ++i) {
      if (T.basis[i] >= n) continue;
      I128 v = T.at(i, T.w);
      if (ray < n) v -= static_cast<I128>(far) * T.at(i, ray);
      if (v > kMax || v < 0) {
        out.kind = SmallLp::GaveUp;
        return;
      }
      out.x[T.basis[i]] = static_cast<std::int64_t>(v);
    }
    I128 value = -static_cast<I128>(T.at(obj, T.w));
    if (ray < n) {
      const I128 v = static_cast<I128>(far) * T.den;
      if (v > kMax) {
        out.kind = SmallLp::GaveUp;
        return;
      }
      out.x[ray] = static_cast<std::int64_t>(v);
      value += static_cast<I128>(far) * T.at(obj, ray);
    }
    if (value > kMax || value < -kMax) out.kind = SmallLp::GaveUp;
    else out.value = static_cast<std::int64_t>(value);
  };
  for (;;) {
    if (target && -static_cast<I128>(T.at(obj, T.w)) >= static_cast<I128>(*target) * T.den) {
      answer(SmallLp::Reached, n, 0);
      return out;
    }
    const std::size_t q = T.column(obj, steps > kBlandAfter);
    if (q == n) {
      answer(SmallLp::Optimal, n, 0);
      duals(obj, false);
      return out;
    }
    if (++steps > kSteps) return out;
    const std::size_t r = T.row(q);
    if (r == T.m) {
      if (!target) {
        out.kind = SmallLp::Unbounded;
        out.cells = T.cells;
        return out;
      }
      const I128 missing = static_cast<I128>(*target) * T.den + T.at(obj, T.w);
      const I128 far = (missing + T.at(obj, q) - 1) / T.at(obj, q);
      if (far > kMax) return out;
      answer(SmallLp::Reached, q, static_cast<std::int64_t>(far));
      return out;
    }
    T.pivot(r, q);
    if (T.big) return out;
  }
}

}  // namespace crosscheck
