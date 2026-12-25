// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#include <algorithm>
#include <cmath>
#include <iterator>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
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

std::uint64_t BigLp::matrixKey() const {
  std::uint64_t h = 1469598103934665603ULL;  // FNV-1a
  auto mix = [&h](std::uint64_t v) {
    for (int i = 0; i < 8; ++i) {
      h ^= (v >> (8 * i)) & 0xff;
      h *= 1099511628211ULL;
    }
  };
  mix(lo_.size());
  mix(rowLo_.size());
  for (int s : start_) mix(static_cast<std::uint64_t>(s));
  for (int i : index_) mix(static_cast<std::uint64_t>(i));
  for (double v : value_) {
    std::uint64_t b;
    std::memcpy(&b, &v, sizeof b);
    mix(b);
  }
  return h;
}

namespace {
template <class T>
bool sameBits(const std::vector<T>& a, const std::vector<T>& b) {
  return a.size() == b.size() && (a.empty() || std::memcmp(a.data(), b.data(), a.size() * sizeof(T)) == 0);
}
}  // namespace

std::uint64_t BigLp::programKey() const {
  std::uint64_t h = matrixKey();
  auto mix = [&h](const void* p, std::size_t n) {
    const unsigned char* c = static_cast<const unsigned char*>(p);
    for (std::size_t i = 0; i < n; ++i) {
      h ^= c[i];
      h *= 1099511628211ULL;
    }
  };
  for (const std::vector<double>* v : {&lo_, &hi_, &cost_, &rowLo_, &rowHi_}) {
    const std::uint64_t n = v->size();
    mix(&n, sizeof n);
    if (!v->empty()) mix(v->data(), v->size() * sizeof(double));
  }
  const std::uint64_t n = integer_.size();
  mix(&n, sizeof n);
  if (!integer_.empty()) mix(integer_.data(), integer_.size());
  return h;
}

bool BigLp::sameProgram(const BigLp& o) const {
  return sameBits(lo_, o.lo_) && sameBits(hi_, o.hi_) && sameBits(cost_, o.cost_) && sameBits(integer_, o.integer_) &&
         sameBits(rowLo_, o.rowLo_) && sameBits(rowHi_, o.rowHi_) && sameBits(start_, o.start_) &&
         sameBits(index_, o.index_) && sameBits(value_, o.value_);
}

bool BigLp::refutedBy(const std::vector<double>& y0) const {
  if (y0.size() != rowLo_.size()) return false;
  for (double sign : {1.0, -1.0}) {
    // d = A^T y; L = sum of y_i times the row's lower (y_i > 0) or upper (y_i < 0) bound
    std::vector<double> d(lo_.size(), 0.0);
    double L = 0, scale = 0;
    bool ok = true;
    for (std::size_t i = 0; i < rowLo_.size() && ok; ++i) {
      const double y = sign * y0[i];
      if (y == 0) continue;
      for (int k = start_[i]; k < start_[i + 1]; ++k) d[static_cast<std::size_t>(index_[static_cast<std::size_t>(k)])] += y * value_[static_cast<std::size_t>(k)];
      const double b = y > 0 ? rowLo_[i] : rowHi_[i];
      if (!std::isfinite(b)) ok = false;
      else L += y * b, scale += std::abs(y * b);
    }
    if (!ok) continue;
    // M = the largest value of d x over the variables' bounds
    double M = 0;
    for (std::size_t j = 0; j < d.size() && ok; ++j) {
      if (std::abs(d[j]) < 1e-12) continue;
      const double b = d[j] > 0 ? hi_[j] : lo_[j];
      if (!std::isfinite(b)) ok = false;
      else M += d[j] * b, scale += std::abs(d[j] * b);
    }
    if (ok && L - M > 1e-6 * (1 + scale)) return true;
  }
  return false;
}

bool BigLp::farkasRay(long iterations, double seconds, std::vector<double>& y, std::string* why) const {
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
  h.setOptionValue("presolve", "off");
  h.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(iterations));
  h.setOptionValue("time_limit", seconds);
  if (h.passModel(lp) != HighsStatus::kOk || h.run() == HighsStatus::kError) {
    if (why) *why = "HiGHS error";
    return false;
  }
  if (h.getModelStatus() != HighsModelStatus::kInfeasible) {
    if (why)
      *why = "without presolve: " + h.modelStatusToString(h.getModelStatus()) + " after " +
             std::to_string(h.getInfo().simplex_iteration_count) + " iterations";
    return false;
  }
  bool has = false;
  y.assign(rowLo_.size(), 0.0);
  if (h.getDualRay(has, y.data()) != HighsStatus::kOk || !has) {
    if (why) *why = "no dual ray";
    return false;
  }
  const bool ok = refutedBy(y);
  if (why) {
    *why = ok ? "checked" : "a ray that the check in floating point refuses";
    return true;
  }
  return ok;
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
  // debugging (`CROSSCHECK_LP_MPS=DIR`): programs of at least 50,000 columns written to DIR as MPS
  // files (`lpN.mps`), to be solved apart with other settings
  if (const char* d = std::getenv("CROSSCHECK_LP_MPS"); d && *d && lo_.size() >= 50000) {
    static int n = 0;
    const std::string f = std::string(d) + "/lp" + std::to_string(n++) + ".mps";
    h.writeModel(f);
    std::fprintf(stderr, "[lp] written %s\n", f.c_str());
  }
  // a run that HiGHS stops with an error (seen: the dual simplex's ratio test failing on
  // excessive dual values after presolve, on a program by flows of 260,000 columns, after 237 s;
  // the same simplex with another scaling, `simplex_scale_strategy` 4, calls it infeasible in
  // 2 s, the interior point method in 21 s) is a numerical failure like `kUnknown`
  const bool failed = h.run() == HighsStatus::kError;
  if (failed && (mip || !retry)) return Result::Unknown;
  HighsModelStatus st = failed ? HighsModelStatus::kUnknown : h.getModelStatus();
  // a numerical failure of the simplex (status unknown well below the limits): again without
  // presolve, then by the interior point method (with crossover, so a vertex), then with the
  // other scaling; after an error, the other scaling first, then the interior point method
  long spent = std::max<long>(0, static_cast<long>(h.getInfo().simplex_iteration_count));
  const char* const plain[] = {"nopresolve", "ipm", "rescaled"};
  const char* const afterError[] = {"rescaled", "ipm", "nopresolve"};
  // stopped by the clock with less than a tenth of its iterations made: the same stall (seen: 4,500
  // iterations in 300 s on a program by flows of 230,000 columns; with the other scaling it is
  // infeasible in 26 s, by the interior point method in 26 s); once, by the interior point method
  const char* const afterStall[] = {"ipm"};
  const bool stall = !mip && retry && st == HighsModelStatus::kTimeLimit && spent < iterations / 10;
  if (!mip && retry && (st == HighsModelStatus::kUnknown || stall))
    for (const char* how : stall ? std::vector<const char*>(std::begin(afterStall), std::end(afterStall))
                         : failed ? std::vector<const char*>(std::begin(afterError), std::end(afterError))
                                  : std::vector<const char*>(std::begin(plain), std::end(plain))) {
      Highs g;
      g.setOptionValue("output_flag", false);
      g.setOptionValue("threads", 1);
      if (std::string(how) == "nopresolve") {
        g.setOptionValue("solver", "simplex");
        g.setOptionValue("presolve", "off");
      } else if (std::string(how) == "rescaled") {
        g.setOptionValue("solver", "simplex");
        g.setOptionValue("simplex_scale_strategy", 4);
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
  if (stopped) *stopped = st == HighsModelStatus::kTimeLimit || stall;
  if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
  // branch and bound stopped by its node limit: the best whole solution found, if any (the callers
  // prove what they use again)
  const bool best = mip && st != HighsModelStatus::kOptimal && st != HighsModelStatus::kTimeLimit &&
                    h.getInfo().primal_solution_status == kSolutionStatusFeasible;
  if (st != HighsModelStatus::kOptimal && !best) return Result::Unknown;
  if (x) *x = h.getSolution().col_value;
  return Result::Optimal;
}

BigLp::Result BigLp::solveInterior(long iterations, double seconds, std::vector<double>* x, long* used,
                                   bool* stopped) const {
  if (used) *used = 0;
  if (stopped) *stopped = false;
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
  const char* d = std::getenv("CROSSCHECK_LP_STATUS");
  const bool debug = d && *d == '1';
  long spent = 0;
  Highs h;
  h.setOptionValue("output_flag", false);
  h.setOptionValue("threads", 1);
  h.setOptionValue("solver", "ipm");
  h.setOptionValue("run_crossover", "off");
  h.setOptionValue("ipm_iteration_limit", static_cast<HighsInt>(std::max<long>(1, iterations / kInteriorCost)));
  h.setOptionValue("time_limit", seconds);
  if (h.passModel(lp) != HighsStatus::kOk || h.run() == HighsStatus::kError) return Result::Unknown;
  const HighsModelStatus st = h.getModelStatus();
  spent += kInteriorCost * std::max<long>(0, h.getInfo().ipm_iteration_count);
  if (used) *used = spent;
  if (stopped) *stopped = st == HighsModelStatus::kTimeLimit;
  if (debug)
    std::fprintf(stderr, "[lp] interior point, %zu columns: %s, %ld iterations, primal infeasibility %g\n", lo_.size(),
                 h.modelStatusToString(st).c_str(), spent / kInteriorCost, h.getInfo().max_primal_infeasibility);
  if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
  const std::vector<double> y = h.getSolution().col_value;
  if (st == HighsModelStatus::kTimeLimit || y.size() != lo_.size()) return Result::Unknown;
  // (a point far from the rows has no use: the smaller program was infeasible in that case)
  if (!(h.getInfo().max_primal_infeasibility <= 1e-3)) return Result::Unknown;
  for (const double tol : {1e-3, 1e-7}) {
    std::size_t kept = 0;
    for (std::size_t i = 0; i < y.size(); ++i) {
      const bool zero = lo_[i] == 0 && y[i] < tol;
      lp.col_upper_[i] = zero ? 0 : hi_[i];
      kept += zero ? 0 : 1;
    }
    Highs g;
    g.setOptionValue("output_flag", false);
    g.setOptionValue("threads", 1);
    g.setOptionValue("solver", "simplex");
    g.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(std::max<long>(1, iterations - spent)));
    g.setOptionValue("time_limit", seconds);
    if (g.passModel(lp) != HighsStatus::kOk || g.run() == HighsStatus::kError) continue;
    spent += std::max<long>(0, static_cast<long>(g.getInfo().simplex_iteration_count));
    HighsModelStatus sg = g.getModelStatus();
    // a variable fixed to 0 with a negative reduced cost would lower the cost: freed, and solved
    // again from the last basis, until there is none (then the vertex is optimal for the whole
    // program, whatever the interior point method left)
    int rounds = 0;
    while (sg == HighsModelStatus::kOptimal && spent < iterations) {
      const std::vector<double> dual = g.getSolution().col_dual;
      std::vector<HighsInt> which;
      std::vector<double> lower, upper;
      for (std::size_t i = 0; i < dual.size(); ++i)
        if (lp.col_upper_[i] == 0 && hi_[i] > 0 && lo_[i] == 0 && dual[i] < -1e-6) {
          lp.col_upper_[i] = hi_[i];
          which.push_back(static_cast<HighsInt>(i)), lower.push_back(0), upper.push_back(hi_[i]);
        }
      if (which.empty()) break;
      kept += which.size(), ++rounds;
      g.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(std::max<long>(1, iterations - spent)));
      if (g.changeColsBounds(static_cast<HighsInt>(which.size()), which.data(), lower.data(), upper.data()) == HighsStatus::kError ||
          g.run() == HighsStatus::kError) {
        sg = HighsModelStatus::kUnknown;
        break;
      }
      spent += std::max<long>(0, static_cast<long>(g.getInfo().simplex_iteration_count));
      sg = g.getModelStatus();
    }
    if (used) *used = spent;
    if (stopped) *stopped = *stopped || sg == HighsModelStatus::kTimeLimit;
    if (debug)
      std::fprintf(stderr, "[lp] simplex on %zu of %zu columns: %s, cost %.8g, %d rounds, primal infeasibility %g\n", kept, lo_.size(),
                   g.modelStatusToString(sg).c_str(), g.getInfo().objective_function_value, rounds, g.getInfo().max_primal_infeasibility);
    if (sg != HighsModelStatus::kOptimal) continue;
    if (stopped) *stopped = false;
    if (x) *x = g.getSolution().col_value;
    return Result::Optimal;
  }
  return Result::Unknown;
}

}  // namespace crosscheck::cert
