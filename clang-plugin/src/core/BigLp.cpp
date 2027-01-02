// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#include <unistd.h>

#include <algorithm>
#include <cmath>
#include <iterator>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <optional>
#include <set>
#include <utility>
#include <cstring>
#include <string>
#include <vector>
#include <cstdlib>
#include <ctime>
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

namespace {
BigLp::Basis basisOf(const Highs& h) {
  BigLp::Basis b;
  if (!h.getBasis().valid) return b;
  auto put = [](const std::vector<HighsBasisStatus>& from, std::vector<char>& to) {
    for (HighsBasisStatus s : from)
      to.push_back(s == HighsBasisStatus::kBasic ? 'b' : s == HighsBasisStatus::kUpper ? 'u' : s == HighsBasisStatus::kZero ? 'z' : 'l');
  };
  put(h.getBasis().col_status, b.col);
  put(h.getBasis().row_status, b.row);
  return b;
}

using U64 = std::uint64_t;
using U128 = unsigned __int128;
U64 mulMod(U64 a, U64 b, U64 p) { return static_cast<U64>(static_cast<U128>(a) * b % p); }
U64 invMod(U64 a, U64 p) {
  U64 r = 1;
  for (U64 e = p - 2; e > 0; e >>= 1, a = mulMod(a, a, p))
    if (e & 1) r = mulMod(r, a, p);
  return r;
}
U64 toMod(std::int64_t v, U64 p) {
  const U64 m = static_cast<U64>(v < 0 ? -v : v) % p;
  return v < 0 && m != 0 ? p - m : m;
}

/// The sparse square system `rows x = rhs` modulo `p`, by elimination: the pivot in a shortest row,
/// at its column with the fewest entries. `work` counts down the updates of entries.
std::optional<std::vector<U64>> solveMod(const std::vector<std::map<int, std::int64_t>>& rows, const std::vector<std::int64_t>& rhs,
                                         U64 p, double& work) {
  const std::size_t n = rows.size();
  std::vector<std::map<int, U64>> a(n);
  std::vector<U64> b(n);
  std::vector<std::set<int>> inCol(n);
  std::set<std::pair<std::size_t, int>> byLength;
  for (std::size_t i = 0; i < n; ++i) {
    for (const auto& [j, v] : rows[i])
      if (const U64 m = toMod(v, p); m != 0) a[i][j] = m, inCol[static_cast<std::size_t>(j)].insert(static_cast<int>(i));
    b[i] = toMod(rhs[i], p);
    byLength.insert({a[i].size(), static_cast<int>(i)});
  }
  std::vector<std::pair<int, int>> pivots;
  while (!byLength.empty()) {
    const int r = byLength.begin()->second;
    byLength.erase(byLength.begin());
    const std::map<int, U64>& pr = a[static_cast<std::size_t>(r)];
    if (pr.empty()) return std::nullopt;  // singular
    int c = pr.begin()->first;
    for (const auto& [j, v] : pr)
      if (inCol[static_cast<std::size_t>(j)].size() < inCol[static_cast<std::size_t>(c)].size()) c = j;
    for (const auto& [j, v] : pr) inCol[static_cast<std::size_t>(j)].erase(r);
    const U64 inv = invMod(pr.at(c), p);
    const std::set<int> others = inCol[static_cast<std::size_t>(c)];
    for (int i : others) {
      std::map<int, U64>& q = a[static_cast<std::size_t>(i)];
      byLength.erase({q.size(), i});
      const U64 f = p - mulMod(q.at(c), inv, p);  // (not 0: the entry is not)
      work -= static_cast<double>(pr.size());
      if (work < 0) return std::nullopt;
      for (const auto& [j, v] : pr) {
        U64& t = q[j];
        t = static_cast<U64>((static_cast<U128>(mulMod(f, v, p)) + t) % p);
        if (t == 0) q.erase(j), inCol[static_cast<std::size_t>(j)].erase(i);
        else inCol[static_cast<std::size_t>(j)].insert(i);
      }
      U64& t = b[static_cast<std::size_t>(i)];
      t = static_cast<U64>((static_cast<U128>(mulMod(f, b[static_cast<std::size_t>(r)], p)) + t) % p);
      byLength.insert({q.size(), i});
    }
    pivots.push_back({r, c});
  }
  std::vector<U64> x(n, 0);
  for (auto it = pivots.rbegin(); it != pivots.rend(); ++it) {
    const std::map<int, U64>& pr = a[static_cast<std::size_t>(it->first)];
    U64 s = b[static_cast<std::size_t>(it->first)];
    for (const auto& [j, v] : pr)
      if (j != it->second) s = static_cast<U64>((static_cast<U128>(s) + p - mulMod(v, x[static_cast<std::size_t>(j)], p)) % p);
    x[static_cast<std::size_t>(it->second)] = mulMod(s, invMod(pr.at(it->second), p), p);
  }
  return x;
}
}  // namespace

std::optional<std::vector<std::pair<std::int64_t, std::int64_t>>> BigLp::exactBasic(const Basis& basis, double work,
                                                                                    double* used) const {
  if (used) *used = 0;
  if (basis.col.size() != lo_.size() || basis.row.size() != rowLo_.size()) return std::nullopt;
  bool whole = true;
  auto integer = [&](double v) -> std::int64_t {
    if (!(std::fabs(v) < 9e15) || v != std::floor(v)) return whole = false, 0;
    return static_cast<std::int64_t>(v);
  };
  auto boundOf = [&](char s, double lo, double hi) -> std::int64_t {
    if (s == 'z') return 0;
    if (s == 'u') std::swap(lo, hi);
    return integer(std::isfinite(lo) ? lo : hi);
  };
  std::vector<int> at(lo_.size(), -1);
  int n = 0;
  std::vector<std::pair<std::int64_t, std::int64_t>> x(lo_.size(), {0, 1});
  for (std::size_t j = 0; j < lo_.size(); ++j)
    if (basis.col[j] == 'b') at[j] = n++;
    else x[j].first = boundOf(basis.col[j], lo_[j], hi_[j]);
  std::vector<std::map<int, std::int64_t>> rows;
  std::vector<std::int64_t> rhs;
  for (std::size_t i = 0; i < rowLo_.size(); ++i) {
    if (basis.row[i] == 'b') continue;
    std::map<int, std::int64_t> r;
    __int128 b = boundOf(basis.row[i], rowLo_[i], rowHi_[i]);
    for (int k = start_[i]; k < start_[i + 1]; ++k) {
      const std::size_t j = static_cast<std::size_t>(index_[static_cast<std::size_t>(k)]);
      const std::int64_t v = integer(value_[static_cast<std::size_t>(k)]);
      if (at[j] >= 0) r[at[j]] += v;
      else b -= static_cast<__int128>(v) * x[j].first;
    }
    if (b > INT64_MAX || b < -INT64_MAX) return std::nullopt;
    rows.push_back(std::move(r));
    rhs.push_back(static_cast<std::int64_t>(b));
  }
  if (!whole || rows.size() != static_cast<std::size_t>(n)) return std::nullopt;
  constexpr U64 p1 = (U64(1) << 61) - 1, p2 = (U64(1) << 62) - 57, p3 = (U64(1) << 60) - 93;
  const double before = work;
  std::vector<U64> y[3];
  const U64 ps[3] = {p1, p2, p3};
  for (int i = 0; i < 3; ++i) {
    std::optional<std::vector<U64>> s = solveMod(rows, rhs, ps[i], work);
    if (used) *used = before - work;
    if (!s) return std::nullopt;
    y[i] = std::move(*s);
  }
  constexpr U128 M = static_cast<U128>(p1) * p2;
  const U64 inv1 = invMod(p1 % p2, p2);
  for (std::size_t j = 0; j < lo_.size(); ++j) {
    if (at[j] < 0) continue;
    const std::size_t i = static_cast<std::size_t>(at[j]);
    // the residue modulo p1 p2, then the fraction (Wang's rational reconstruction)
    const U64 a = y[0][i], d = static_cast<U64>((static_cast<U128>(y[1][i]) + p2 - a % p2) % p2);
    const U128 u = a + static_cast<U128>(p1) * mulMod(d, inv1, p2);
    constexpr U128 most = static_cast<U128>(1) << 81;  // (2 * most * 2^40 < M)
    U128 r0 = M, r1 = u;
    __int128 t0 = 0, t1 = 1;
    while (r1 > most) {
      const U128 q = r0 / r1;
      const U128 r2 = r0 - q * r1;
      const __int128 t2 = t0 - static_cast<__int128>(q) * t1;
      r0 = r1, r1 = r2, t0 = t1, t1 = t2;
      if (t1 > (static_cast<__int128>(1) << 40) || t1 < -(static_cast<__int128>(1) << 40)) return std::nullopt;
    }
    if (r1 > static_cast<U128>(INT64_MAX)) return std::nullopt;
    const std::int64_t den = static_cast<std::int64_t>(t1 < 0 ? -t1 : t1);
    const std::int64_t num = t1 < 0 ? -static_cast<std::int64_t>(r1) : static_cast<std::int64_t>(r1);
    const std::int64_t g = std::gcd(num, den);
    x[j] = {num / g, den / g};
    if (mulMod(y[2][i], static_cast<U64>(den), p3) != toMod(num, p3)) return std::nullopt;
  }
  return x;
}

BigLp::Result BigLp::solve(long iterations, double seconds, std::vector<double>* x, long* used,
                           bool* stopped, bool retry, Basis* basis, double patience) const {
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
  // `patience`: a simplex that has no answer after so many seconds may be stalled (TACLeBench `fft`: 4,812
  // iterations in 200 s, infeasible in 0.3 s by the interior point method). That method is then asked, for
  // the answer "no solution" only; otherwise the simplex starts again as without `patience`, so that an
  // answer found does not depend on the clock.
  if (!mip && patience > 0 && patience < seconds) {
    long first = 0;
    bool late1 = false;
    const Result r = solve(iterations, patience, x, &first, &late1, false, basis);
    if (r != Result::Unknown) {
      if (used) *used = first;
      if (stopped) *stopped = false;
      return r;
    }
    if (late1) {
      Highs g;
      g.setOptionValue("output_flag", false);
      g.setOptionValue("threads", 1);
      g.setOptionValue("solver", "ipm");
      g.setOptionValue("run_crossover", "off");
      g.setOptionValue("time_limit", patience);
      const bool none = g.passModel(lp) != HighsStatus::kError && g.run() != HighsStatus::kError &&
                        g.getModelStatus() == HighsModelStatus::kInfeasible;
      if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1')
        std::fprintf(stderr, "[lp] stalled after %ld iterations, interior point: %s\n", first, g.modelStatusToString(g.getModelStatus()).c_str());
      if (none) {
        if (used) *used = first;
        if (stopped) *stopped = false;
        return Result::Infeasible;
      }
    }
  }
  Highs h;
  h.setOptionValue("output_flag", false);
  h.setOptionValue("threads", 1);
  if (mip) {
    h.setOptionValue("mip_max_nodes", static_cast<HighsInt>(kMipNodes));
    h.setOptionValue("mip_rel_gap", 0.0);
    // debugging (`CROSSCHECK_MIP_OPTIONS=NAME=VALUE;...`): other options of HiGHS's branch and bound
    if (const char* d = std::getenv("CROSSCHECK_MIP_OPTIONS"); d && *d) {
      std::string all = d;
      for (std::size_t i = 0; i < all.size();) {
        const std::size_t e = std::min(all.find(';', i), all.size()), q = all.find('=', i);
        if (q < e) h.setOptionValue(all.substr(i, q - i), all.substr(q + 1, e - q - 1));
        i = e + 1;
      }
    }
  } else {
    h.setOptionValue("solver", "simplex");
  }
  h.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(iterations));
  h.setOptionValue("time_limit", seconds);
  const double nz = static_cast<double>(value_.size());
  bool late = false;  // branch and bound ended by the processor time
  h.setCallback([nz, mip, &late](int type, const std::string&, const HighsCallbackOutput* out, HighsCallbackInput* in, void*) {
    const double w = nz * static_cast<double>(type == kCallbackMipInterrupt ? out->mip_total_lp_iterations : out->simplex_iteration_count);
    if (progress && w > *progress) *progress = w;
    if (!mip || !in) return;
    if (!late && mipCpu > 0) late = static_cast<double>(std::clock()) / CLOCKS_PER_SEC > mipCpu;
    if (late || w > kMipWork) in->user_interrupt = true;
  });
  h.startCallback(mip ? kCallbackMipInterrupt : kCallbackSimplexInterrupt);
  if (h.passModel(lp) != HighsStatus::kOk) return Result::Unknown;
  // debugging (`CROSSCHECK_LP_MPS=DIR`): programs of at least 50,000 columns written to DIR as MPS
  // files (`lpPID_N.mps`, `_whole` with integer variables), to be solved apart with other settings
  if (const char* d = std::getenv("CROSSCHECK_LP_MPS"); d && *d && lo_.size() >= (std::getenv("CROSSCHECK_LP_MPS_MIN") ? std::strtoul(std::getenv("CROSSCHECK_LP_MPS_MIN"), nullptr, 10) : 50000)) {
    static int n = 0;
    const std::string f = std::string(d) + "/lp" + std::to_string(getpid()) + "_" + std::to_string(n++) + (mip ? "_whole" : "") + ".mps";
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
  // debugging (`CROSSCHECK_LP_STOPPED=DIR`): the programs stopped by the clock, as MPS files
  if (const char* d = std::getenv("CROSSCHECK_LP_STOPPED"); d && *d && st == HighsModelStatus::kTimeLimit) {
    static int stops = 0;
    h.writeModel(std::string(d) + "/stopped" + std::to_string(getpid()) + "_" + std::to_string(stops++) + ".mps");
  }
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
      g.setOptionValue("time_limit", patience > 0 ? std::min(patience, seconds) : seconds);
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
        if (basis) *basis = basisOf(g);
        return Result::Optimal;
      }
      if (st != HighsModelStatus::kUnknown && !(patience > 0 && st == HighsModelStatus::kTimeLimit)) break;
    }
  if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1')
    std::fprintf(stderr, "[lp] %zu columns, %zu rows: %s, %ld iterations\n", lo_.size(), static_cast<std::size_t>(lp.num_row_),
                 h.modelStatusToString(st).c_str(), static_cast<long>(h.getInfo().simplex_iteration_count));
  if (used) *used = mip ? static_cast<long>(h.getInfo().mip_node_count) : spent;
  if (stopped) *stopped = st == HighsModelStatus::kTimeLimit || stall || late;
  if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
  // branch and bound stopped by its node limit: the best whole solution found, if any (the callers
  // prove what they use again)
  const bool best = mip && !late && st != HighsModelStatus::kOptimal && st != HighsModelStatus::kTimeLimit &&
                    h.getInfo().primal_solution_status == kSolutionStatusFeasible;
  if (st != HighsModelStatus::kOptimal && !best) return Result::Unknown;
  if (x) *x = h.getSolution().col_value;
  if (basis && !mip) *basis = basisOf(h);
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
  // Without an optimum of the interior point method no answer: the smaller program then has no
  // solution, or a costlier one (`deep1`: 52,018,017 instead of 13,536,518). With one, the smaller
  // program's optimum is close to it (pricing the fixed variables instead, to be exact, brings back
  // tens of thousands of them, and the simplex reaches its limit).
  if (st != HighsModelStatus::kOptimal || !(h.getInfo().max_primal_infeasibility <= 1e-3)) return Result::Unknown;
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
    const HighsModelStatus sg = g.getModelStatus();
    if (used) *used = spent;
    if (stopped) *stopped = *stopped || sg == HighsModelStatus::kTimeLimit;
    if (debug)
      std::fprintf(stderr, "[lp] simplex on %zu of %zu columns: %s, cost %.8g (interior point %.8g), primal infeasibility %g\n", kept, lo_.size(),
                   g.modelStatusToString(sg).c_str(), g.getInfo().objective_function_value, h.getInfo().objective_function_value, g.getInfo().max_primal_infeasibility);
    if (sg != HighsModelStatus::kOptimal) continue;
    if (stopped) *stopped = false;
    if (x) *x = g.getSolution().col_value;
    return Result::Optimal;
  }
  return Result::Unknown;
}

BigLp::Result BigLp::solveScaled(long iterations, double seconds, std::vector<double>* x, long* used, bool* stopped) const {
  if (used) *used = 0;
  if (stopped) *stopped = false;
  const std::size_t n = lo_.size(), m = rowLo_.size();
  std::vector<double> r(m, 0), c(n, 0);  // the logarithms of the factors
  std::vector<std::size_t> rn(m, 0), cn(n, 0);
  std::vector<double> l(value_.size());
  for (std::size_t i = 0; i < m; ++i)
    for (int k = start_[i]; k < start_[i + 1]; ++k) {
      const std::size_t q = static_cast<std::size_t>(k);
      l[q] = value_[q] == 0 ? 0 : std::log2(std::abs(value_[q]));
      ++rn[i], ++cn[static_cast<std::size_t>(index_[q])];
    }
  for (int round = 0; round < 20; ++round) {
    for (std::size_t i = 0; i < m; ++i) {
      double s = 0;
      for (int k = start_[i]; k < start_[i + 1]; ++k) s += l[static_cast<std::size_t>(k)] + c[static_cast<std::size_t>(index_[static_cast<std::size_t>(k)])];
      r[i] = rn[i] ? -s / static_cast<double>(rn[i]) : 0;
    }
    std::vector<double> s(n, 0);
    for (std::size_t i = 0; i < m; ++i)
      for (int k = start_[i]; k < start_[i + 1]; ++k) s[static_cast<std::size_t>(index_[static_cast<std::size_t>(k)])] += l[static_cast<std::size_t>(k)] + r[i];
    for (std::size_t j = 0; j < n; ++j) c[j] = cn[j] ? -s[j] / static_cast<double>(cn[j]) : 0;
  }
  for (double& v : r) v = std::exp2(std::round(v));
  for (double& v : c) v = std::exp2(std::round(v));
  HighsLp lp;
  lp.num_col_ = static_cast<HighsInt>(n);
  lp.num_row_ = static_cast<HighsInt>(m);
  lp.col_cost_ = cost_;
  lp.col_lower_ = lo_;
  lp.col_upper_ = hi_;
  lp.row_lower_ = rowLo_;
  lp.row_upper_ = rowHi_;
  for (std::size_t j = 0; j < n; ++j) lp.col_cost_[j] *= c[j], lp.col_lower_[j] /= c[j], lp.col_upper_[j] /= c[j];
  for (std::size_t i = 0; i < m; ++i) lp.row_lower_[i] *= r[i], lp.row_upper_[i] *= r[i];
  lp.a_matrix_.format_ = MatrixFormat::kRowwise;
  lp.a_matrix_.num_col_ = lp.num_col_;
  lp.a_matrix_.num_row_ = lp.num_row_;
  lp.a_matrix_.start_.assign(start_.begin(), start_.end());
  lp.a_matrix_.index_.assign(index_.begin(), index_.end());
  lp.a_matrix_.value_ = value_;
  for (std::size_t i = 0; i < m; ++i)
    for (int k = start_[i]; k < start_[i + 1]; ++k)
      lp.a_matrix_.value_[static_cast<std::size_t>(k)] *= r[i] * c[static_cast<std::size_t>(index_[static_cast<std::size_t>(k)])];
  // A large program first with presolve, for its answer "no solution" only: without presolve the dual simplex
  // can stall on one (TPDB `analyse_other` with ranges, 37,068 columns: at 22,700 iterations until the clock,
  // 1,200 s; here infeasible after 5,354, 1.8 s). Any other outcome changes nothing below. Such answers came
  // within a fifth as many iterations as rows; longer runs cost more than they save (TACLeBench `minver`).
  long first = 0;  // (not charged: a limit by work then decides as without this run)
  if (n >= kScaledLarge && !std::getenv("CROSSCHECK_NO_PRESOLVED_FIRST")) {
    Highs q;
    q.setOptionValue("output_flag", false);
    q.setOptionValue("threads", 1);
    q.setOptionValue("solver", "simplex");
    q.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(std::clamp<long>(static_cast<long>(m / 4), 1, std::max<long>(1, iterations / 10))));
    q.setOptionValue("time_limit", seconds);
    if (q.passModel(lp) != HighsStatus::kError && q.run() != HighsStatus::kError) {
      first = std::max<long>(0, static_cast<long>(q.getInfo().simplex_iteration_count));
      const bool none = q.getModelStatus() == HighsModelStatus::kInfeasible;
      if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1')
        std::fprintf(stderr, "[lp] scaled, %zu columns, with presolve: %s, %ld iterations\n", n, q.modelStatusToString(q.getModelStatus()).c_str(), first);
      if (none) {
        if (used) *used = first;
        return Result::Infeasible;
      }
    }
  }
  Highs h;
  h.setOptionValue("output_flag", std::getenv("CROSSCHECK_LP_VERBOSE") != nullptr);  // (debugging: HiGHS's log)
  h.setOptionValue("threads", 1);
  h.setOptionValue("solver", "simplex");
  h.setOptionValue("presolve", "off");
  // (a small program: the products of one proof, whose choice must be exact)
  if (n < 5000) h.setOptionValue("primal_feasibility_tolerance", 1e-10), h.setOptionValue("dual_feasibility_tolerance", 1e-10);
  h.setOptionValue("simplex_iteration_limit", static_cast<HighsInt>(iterations));
  h.setOptionValue("time_limit", seconds);
  if (h.passModel(lp) == HighsStatus::kError || h.run() == HighsStatus::kError) return Result::Unknown;
  const HighsModelStatus st = h.getModelStatus();
  if (const char* d = std::getenv("CROSSCHECK_LP_STOPPED"); d && *d && st == HighsModelStatus::kTimeLimit) {
    static int stops = 0;
    h.writeModel(std::string(d) + "/scaled" + std::to_string(getpid()) + "_" + std::to_string(stops++) + ".mps");
  }
  if (used) *used = std::max<long>(0, static_cast<long>(h.getInfo().simplex_iteration_count));
  if (stopped) *stopped = st == HighsModelStatus::kTimeLimit;
  if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1')
    std::fprintf(stderr, "[lp] scaled, %zu columns, %zu rows: %s, %ld iterations, cost %.8g\n", n, m, h.modelStatusToString(st).c_str(),
                 static_cast<long>(h.getInfo().simplex_iteration_count), h.getInfo().objective_function_value);
  if (st == HighsModelStatus::kInfeasible) return Result::Infeasible;
  if (st != HighsModelStatus::kOptimal) return Result::Unknown;
  if (x) {
    *x = h.getSolution().col_value;
    for (std::size_t j = 0; j < n; ++j) (*x)[j] *= c[j];
    if (const char* d = std::getenv("CROSSCHECK_LP_STATUS"); d && *d == '1') {
      double worst = 0;
      for (std::size_t i = 0; i < m; ++i) {
        double s = 0;
        for (int k = start_[i]; k < start_[i + 1]; ++k)
          s += value_[static_cast<std::size_t>(k)] * (*x)[static_cast<std::size_t>(index_[static_cast<std::size_t>(k)])];
        worst = std::max({worst, rowLo_[i] - s, s - rowHi_[i]});
      }
      std::fprintf(stderr, "[lp] scaled: rows missed by at most %g\n", worst);
    }
  }
  return Result::Optimal;
}

}  // namespace crosscheck::cert
