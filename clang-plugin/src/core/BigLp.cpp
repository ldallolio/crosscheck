// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#include <cstdio>
#include <string>
#include <cstdlib>
#include "BigLp.hpp"

#include "Highs.h"

namespace crosscheck::cert {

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
                           bool* stopped, bool retry) const {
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
  bool mip = false;
  for (char c : integer_) mip = mip || c;
  if (mip) {
    lp.integrality_.assign(lo_.size(), HighsVarType::kContinuous);
    for (std::size_t i = 0; i < integer_.size(); ++i)
      if (integer_[i]) lp.integrality_[i] = HighsVarType::kInteger;
  }
  Highs h;
  h.setOptionValue("output_flag", false);
  h.setOptionValue("threads", 1);
  if (mip) {
    h.setOptionValue("mip_max_nodes", static_cast<HighsInt>(kMipNodes));
    h.setOptionValue("mip_rel_gap", 0.0);
  } else {
    h.setOptionValue("solver", "simplex");
  }
  h.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(iterations));
  h.setOptionValue("time_limit", seconds);
  if (h.passModel(lp) != HighsStatus::kOk) return Result::Unknown;
  if (h.run() == HighsStatus::kError) return Result::Unknown;
  HighsModelStatus st = h.getModelStatus();
  // a numerical failure of the simplex (status unknown well below the limits): again without
  // presolve, then by the interior point method (with crossover, so a vertex)
  long spent = static_cast<long>(h.getInfo().simplex_iteration_count);
  if (!mip && retry && st == HighsModelStatus::kUnknown)
    for (const char* how : {"nopresolve", "ipm"}) {
      Highs g;
      g.setOptionValue("output_flag", false);
      g.setOptionValue("threads", 1);
      if (std::string(how) == "nopresolve") {
        g.setOptionValue("solver", "simplex");
        g.setOptionValue("presolve", "off");
      } else {
        g.setOptionValue("solver", "ipm");
        g.setOptionValue("run_crossover", "on");
        g.setOptionValue("ipm_iteration_limit", static_cast<HighsInt>(std::max<long>(1, iterations / 100)));
      }
      g.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(std::max<long>(1, iterations - spent)));
      g.setOptionValue("time_limit", seconds);
      if (g.passModel(lp) != HighsStatus::kOk || g.run() == HighsStatus::kError) continue;
      spent += static_cast<long>(g.getInfo().simplex_iteration_count) + 100L * g.getInfo().ipm_iteration_count;
      st = g.getModelStatus();
      if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1')
        std::fprintf(stderr, "[lp] retried (%s): %s\n", how, g.modelStatusToString(st).c_str());
      if (st == HighsModelStatus::kOptimal || st == HighsModelStatus::kInfeasible) {
        if (used) *used = spent;
        if (stopped) *stopped = false;
        if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
        if (x) *x = g.getSolution().col_value;
        return Result::Optimal;
      }
      if (st != HighsModelStatus::kUnknown) break;
    }
  if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1')
    std::fprintf(stderr, "[lp] %zu columns, %zu rows: %s, %ld iterations\n", lo_.size(), static_cast<std::size_t>(lp.num_row_),
                 h.modelStatusToString(st).c_str(), static_cast<long>(h.getInfo().simplex_iteration_count));
  if (used) *used = mip ? static_cast<long>(h.getInfo().mip_node_count) : spent;
  if (stopped) *stopped = st == HighsModelStatus::kTimeLimit;
  if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
  // branch and bound stopped by its node limit: the best whole solution found, if any (the callers
  // prove what they use again)
  const bool best = mip && st != HighsModelStatus::kOptimal && st != HighsModelStatus::kTimeLimit &&
                    h.getInfo().primal_solution_status == kSolutionStatusFeasible;
  if (st != HighsModelStatus::kOptimal && !best) return Result::Unknown;
  if (x) *x = h.getSolution().col_value;
  return Result::Optimal;
}

}  // namespace crosscheck::cert
