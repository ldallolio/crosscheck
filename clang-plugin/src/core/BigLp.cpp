// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#include "BigLp.hpp"

#ifdef CROSSCHECK_HAVE_HIGHS
#include "Highs.h"
#endif

namespace crosscheck::cert {

bool BigLp::available() {
#ifdef CROSSCHECK_HAVE_HIGHS
  return true;
#else
  return false;
#endif
}

int BigLp::var(double lo, double hi, double cost) {
  lo_.push_back(lo);
  hi_.push_back(hi);
  cost_.push_back(cost);
  return static_cast<int>(lo_.size()) - 1;
}

void BigLp::row(const LinX& e, double lo, double hi) {
  for (const auto& [v, x] : e.c)
    if (x != 0) {
      index_.push_back(v);
      value_.push_back(x);
    }
  start_.push_back(static_cast<int>(index_.size()));
  rowLo_.push_back(lo - e.k);
  rowHi_.push_back(hi - e.k);
}

BigLp::Result BigLp::solve(long iterations, double seconds, std::vector<double>* x, long* used,
                           bool* stopped) const {
#ifdef CROSSCHECK_HAVE_HIGHS
  HighsLp lp;
  lp.num_col_ = static_cast<HighsInt>(lo_.size());
  lp.num_row_ = static_cast<HighsInt>(rowLo_.size());
  lp.col_cost_ = cost_;
  lp.col_lower_ = lo_;
  lp.col_upper_ = hi_;
  lp.row_lower_ = rowLo_;
  lp.row_upper_ = rowHi_;
  lp.a_matrix_.format_ = MatrixFormat::kRowwise;
  lp.a_matrix_.num_col_ = lp.num_col_;
  lp.a_matrix_.num_row_ = lp.num_row_;
  lp.a_matrix_.start_.assign(start_.begin(), start_.end());
  lp.a_matrix_.index_.assign(index_.begin(), index_.end());
  lp.a_matrix_.value_ = value_;
  Highs h;
  h.setOptionValue("output_flag", false);
  h.setOptionValue("threads", 1);
  h.setOptionValue("solver", "simplex");
  h.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(iterations));
  h.setOptionValue("time_limit", seconds);
  if (h.passModel(lp) != HighsStatus::kOk) return Result::Unknown;
  if (h.run() == HighsStatus::kError) return Result::Unknown;
  const HighsModelStatus st = h.getModelStatus();
  if (used) *used = static_cast<long>(h.getInfo().simplex_iteration_count);
  if (stopped) *stopped = st == HighsModelStatus::kTimeLimit;
  if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
  if (st != HighsModelStatus::kOptimal) return Result::Unknown;
  if (x) *x = h.getSolution().col_value;
  return Result::Optimal;
#else
  (void)iterations;
  (void)seconds;
  (void)x;
  (void)used;
  (void)stopped;
  return Result::Unknown;
#endif
}

}  // namespace crosscheck::cert
