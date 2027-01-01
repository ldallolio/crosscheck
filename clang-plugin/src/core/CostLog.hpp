// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// Where the time of a search goes: processor time by stage, printed with the attempts in
// `CROSSCHECK_CLOCK_LOG=FILE`. A measurement only, nothing reads it: no answer depends on it.
#ifndef CROSSCHECK_CORE_COSTLOG_HPP
#define CROSSCHECK_CORE_COSTLOG_HPP

#include <sys/resource.h>

#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_set>

namespace crosscheck::cert {

struct CostLog {
  struct Of {
    double seconds = 0, again = 0;  ///< all, and those spent on a question asked before
    long times = 0, timesAgain = 0, found = 0;
  };
  std::map<std::string, Of> by;
  std::unordered_set<std::size_t> seen;  ///< hashes of the questions
  const char* stage = "rest";
  bool repeat = false;
  double since = 0;
  const char* file = std::getenv("CROSSCHECK_CLOCK_LOG");

  static CostLog& get() {
    static thread_local CostLog l;
    return l;
  }
  bool on() const { return file && *file; }
  /// Of this process and of its children that ended (the bounded linear searches).
  static double now() {
    double t = 0;
    for (const int who : {RUSAGE_SELF, RUSAGE_CHILDREN}) {
      rusage u{};
      getrusage(who, &u);
      t += static_cast<double>(u.ru_utime.tv_sec) + static_cast<double>(u.ru_utime.tv_usec) * 1e-6;
    }
    return t;
  }
  void charge() {
    const double t = now();
    Of& o = by[stage];
    o.seconds += t - since;
    if (repeat) o.again += t - since;
    since = t;
  }
  /// The stages since the last call, one line, and a new count.
  void print() {
    if (!on()) return;
    charge();
    if (std::FILE* o = std::fopen(file, "a")) {
      std::fprintf(o, "  cost:");
      for (const auto& [n, c] : by)
        std::fprintf(o, " %s %.3f s (%ld, found %ld; again %.3f s, %ld);", n.c_str(), c.seconds, c.times, c.found, c.again,
                     c.timesAgain);
      std::fprintf(o, "\n");
      std::fclose(o);
    }
    by.clear();
  }
};

/// The time from here to the end of the block counted as `stage` (not that of the scopes inside).
/// `key`: what identifies the question asked, if it may come again.
class CostScope {
 public:
  explicit CostScope(const char* stage) : CostScope(stage, [] { return std::string(); }) {}
  template <class Key>
  CostScope(const char* stage, const Key& key) : l_(CostLog::get()) {
    if (!l_.on()) return;
    l_.charge();
    stage_ = l_.stage, repeat_ = l_.repeat;
    const std::string k = key();
    const bool again = !k.empty() && !l_.seen.insert(std::hash<std::string>{}(stage + k)).second;
    l_.stage = stage, l_.repeat = again;
    ++l_.by[stage].times, l_.by[stage].timesAgain += again;
    at_ = l_.by[stage].seconds;
  }
  ~CostScope() {
    if (!stage_) return;
    l_.charge();
    l_.stage = stage_, l_.repeat = repeat_;
  }
  /// The rest of the block counted as `stage` instead, and the block as one of them.
  void retag(const char* stage) {
    if (!stage_) return;
    l_.charge();
    --l_.by[l_.stage].times, ++l_.by[stage].times;
    l_.stage = stage;
  }
  /// The whole block counted as `stage`, with the time it has used.
  void rename(const char* stage) {
    if (!stage_) return;
    l_.charge();
    const double used = l_.by[l_.stage].seconds - at_;
    l_.by[l_.stage].seconds -= used, l_.by[stage].seconds += used;
    --l_.by[l_.stage].times, ++l_.by[stage].times;
    l_.stage = stage;
  }
  /// The question had the answer looked for.
  void found(bool yes) {
    if (stage_ && yes) ++l_.by[l_.stage].found;
  }
  CostScope(const CostScope&) = delete;
  CostScope& operator=(const CostScope&) = delete;

 private:
  CostLog& l_;
  const char* stage_ = nullptr;
  bool repeat_ = false;
  double at_ = 0;  ///< the stage's seconds when the block began
};

}  // namespace crosscheck::cert

#endif
