// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "TightRun.hpp"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>

namespace crosscheck::cert {
namespace {

using Num = long double;  // whole numbers up to 2^64 are exact; larger ones end the search
using State = std::vector<Num>;
constexpr Num kHuge = 1e18L;
constexpr long kSteps = 200000;          ///< edges run, over all the inputs tried
constexpr std::size_t kStack = 50000;    ///< alternatives kept
constexpr std::size_t kValues = 10;      ///< values tried for an unknown
constexpr std::uint64_t kInside = 32;    ///< inside the ranges a gap of 1/32 of the bound counts as reached
constexpr std::size_t kCorners = 16;     ///< inputs tried for a number
constexpr std::size_t kChoice = 0, kCost = 1;  // the graph's reserved variables

Num linear(const Vec& v, const State& s) {
  Num r = 0;
  for (std::size_t i = 0; i < v.size(); ++i)
    if (v[i] != 0) r += static_cast<Num>(v[i]) * (i < s.size() ? s[i] : 0);
  return r;
}
Num value(const PExp& e, const State& s) { return linear(e.sv, s) + static_cast<Num>(e.c); }
Num value(const Lin& e, const State& s, const State& g) { return linear(e.sv, s) + linear(e.lv, g) + static_cast<Num>(e.c); }

struct Search {
  const GraphCertC& c;
  const std::vector<RunEdge>& edges;
  const std::vector<std::optional<CallSummary>>& contracts;
  std::size_t vars = 2;
  std::vector<std::vector<std::pair<std::size_t, const GTreeC*>>> out;  // per copy: edge, tree
  std::map<std::size_t, std::vector<PExp>> about;  // the tests and invariants that mention a variable
  State g;                                         // the inputs: the logical variables ...
  std::vector<std::size_t> own;                    // ... then the program variables that no logical one stands for
  std::size_t logical = 0;
  std::map<std::size_t, std::size_t> standsFor;    // the logical variable equal to a program variable
  Num d = 1, target = 0, slack = 0;
  long steps = 0;
  bool unknown = false;  // a construct that is not followed
  bool limit = false;    // a limit reached
  const bool trace = std::getenv("CROSSCHECK_RUN_DEBUG") != nullptr;
  Num best = -1, asked = 0;  // the dearest run seen, and the bound at its inputs

  struct At {
    std::size_t copy;
    State s;
    Num cost, up;  // `up`: the most this run can still cost in all, times d
  };

  void mention(const PExp& e) {
    vars = std::max(vars, e.sv.size());
    for (std::size_t x = 0; x < e.sv.size(); ++x)
      if (e.sv[x] == 1 || e.sv[x] == -1)
        if (auto& v = about[x]; v.size() < 64) v.push_back(e);
  }
  void scan(const Node& n) {
    vars = std::max(vars, n.x + 1);
    vars = std::max(vars, n.a.sv.size());
    for (const PExp& e : n.gs) mention(e);
    for (const PExp& e : n.inst) vars = std::max(vars, e.sv.size());
    if (n.c1) scan(*n.c1);
    if (n.c2) scan(*n.c2);
  }
  void scan(const GTreeC& t) {
    if (t.kind == GTreeC::Split) mention(t.g), scan(*t.t), scan(*t.f);
  }

  Search(const GraphCertC& c0, const std::vector<RunEdge>& e0, const std::vector<std::optional<CallSummary>>& k0)
      : c(c0), edges(e0), contracts(k0), out(c0.nodes.size()), d(static_cast<Num>(c0.scale)) {
    for (const GCopyC& cp : c.copies)
      if (cp.node < out.size() && cp.edge < edges.size()) out[cp.node].push_back({cp.edge, cp.tree.get()});
    for (const RunEdge& e : edges) scan(*e.cmd);
    for (const GCopyC& cp : c.copies) scan(*cp.tree);
    for (const GNodeC& n : c.nodes) {
      for (const Lin& e : n.inv)
        if (std::all_of(e.lv.begin(), e.lv.end(), [](std::int64_t v) { return v == 0; })) mention(PExp{e.sv, e.c});
        else vars = std::max(vars, e.sv.size());
      for (const Lin& e : n.pot.es) vars = std::max(vars, e.sv.size());
      for (const auto& t : n.pot.po)
        for (const Lin& e : t.second) vars = std::max(vars, e.sv.size());
    }
  }

  std::optional<Num> potential(const Pot& p, const State& s) { return potAt(p, 1, s, g); }

  /// The values worth trying for an unknown `x`: where a test that mentions it changes.
  std::vector<Num> values(std::size_t x, const State& s) {
    if (x == kCost) return {0};
    if (x == kChoice) return {0, 1};
    std::vector<Num> v;
    auto put = [&](Num a) {
      if (v.size() < kValues && std::fabs(a) < kHuge && std::find(v.begin(), v.end(), a) == v.end()) v.push_back(a);
    };
    if (const auto it = about.find(x); it != about.end())
      for (const PExp& e : it->second) {
        const Num rest = value(e, s) - static_cast<Num>(e.sv[x]) * s[x], at = e.sv[x] > 0 ? -rest : rest;
        put(at), put(at + (e.sv[x] > 0 ? 1 : -1));
      }
    put(0), put(1);
    return v;
  }

  /// The states after `n`, with their costs; `now` is replaced.
  void run(const Node& n, std::vector<std::pair<State, Num>>& now) {
    std::vector<std::pair<State, Num>> next;
    auto holds = [](const std::vector<PExp>& gs, const State& s) {
      return std::all_of(gs.begin(), gs.end(), [&](const PExp& e) { return value(e, s) <= 0; });
    };
    switch (n.kind) {
      case Node::Skip: return;
      case Node::Weaken: return run(*n.c1, now);
      case Node::Seq: run(*n.c1, now); if (!now.empty()) run(*n.c2, now); return;
      case Node::Assign:
        for (auto& [s, k] : now) {
          const Num v = value(n.a, s);
          if (std::fabs(v) >= kHuge) { unknown = true; return; }
          s[n.x] = v, k += static_cast<Num>(n.w);
        }
        return;
      case Node::Assume:
        for (auto& [s, k] : now)
          if (holds(n.gs, s)) next.push_back({std::move(s), k + static_cast<Num>(n.w)});
        break;
      case Node::Havoc: case Node::HavocC:
        for (auto& [s, k] : now)
          for (Num v : values(n.x, s)) {
            if (next.size() >= 64) break;
            State t = s;
            t[n.x] = v;
            if (holds(n.gs, t)) next.push_back({std::move(t), k + static_cast<Num>(n.w)});
          }
        break;
      case Node::Call: {
        const CallSummary* f = n.f < contracts.size() && contracts[n.f] ? &*contracts[n.f] : nullptr;
        if (!f || !f->defs.empty() || !f->lgb.empty()) { unknown = true; return; }
        for (auto& [s, k] : now) {
          auto arg = [&, &s = s](std::size_t j) { return j < n.inst.size() ? std::max<Num>(0, value(n.inst[j], s)) : 0; };
          Num b = static_cast<Num>(n.w) + static_cast<Num>(f->bound.c);
          for (std::size_t j = 0; j < f->bound.co.size(); ++j)
            if (f->bound.co[j]) b += static_cast<Num>(f->bound.co[j]) * arg(j);
          for (const QT& t : f->bound.q) b += static_cast<Num>(t.a) * arg(t.i) * arg(t.j);
          k += b;
        }
        return;  // (what the callee may write keeps its value: one of those allowed)
      }
      default: unknown = true; return;
    }
    now = std::move(next);
  }

  const GTreeC* leaf(const GTreeC* t, const State& s) {
    while (t->kind == GTreeC::Split) t = value(t->g, s) <= 0 ? t->t.get() : t->f.get();
    return t->kind == GTreeC::Leaf ? t : nullptr;
  }

  /// How far below `target` the dearest run found from `s` ends (0: it reaches it); none if no run within
  /// a tenth of it was found. Each round allows a larger gap, so few runs are followed when the gap is small.
  std::optional<Num> gap(const State& s) {
    for (const Num share : {0.0L, 0.002L, 0.01L, 0.03L, 0.1L}) {
      slack = share == 0 ? 0 : std::max<Num>(std::ceil(target * share), share * 1000);
      best = -1;
      if (from(s)) return std::max<Num>(0, target - best);
      if (unknown || limit) return std::nullopt;
    }
    return std::nullopt;
  }

  /// Whether a run from the entry state `s` costs at least `target` less `slack`.
  bool from(const State& s) {
    const GTreeC* l0 = leaf(c.entry.get(), s);
    if (!l0) return false;
    std::vector<At> stack{{l0->v, s, 0, 0}};
    while (!stack.empty() && !unknown) {
      At a = std::move(stack.back());
      stack.pop_back();
      if (out[a.copy].empty()) {
        if (a.cost > best) best = a.cost, asked = target;
        if (a.cost >= target - slack) return true;
        continue;
      }
      std::vector<At> next;
      for (const auto& [e, tree] : out[a.copy]) {
        if (++steps > kSteps) return limit = true, false;
        std::vector<std::pair<State, Num>> now{{a.s, a.cost}};
        run(*edges[e].cmd, now);
        if (unknown) return false;
        for (auto& [t0, k] : now) {
          State& t = t0;
          const GTreeC* l = leaf(tree, t);
          if (!l) continue;
          const std::optional<Num> p = potential(c.nodes[l->v].pot, t);
          if (!p) return unknown = true, false;
          const Num up = k * d + *p;
          if (up < (target - slack) * d) {  // it cannot come near the bound any more
            if (trace && slack == 0) {
              std::string t;
              for (std::size_t x = 2; x < t0.size(); ++x) t += " " + std::to_string(static_cast<long long>(t0[x]));
              std::fprintf(stderr, "[run] copy %zu -> %zu (node %zu): cost %.0Lf, left %.0Lf, need %.0Lf;%s\n", a.copy, l->v,
                           c.nodes[l->v].src, k, *p / d, target - k, t.c_str());
            }
            continue;
          }
          next.push_back(At{l->v, std::move(t), k, up});
        }
      }
      std::stable_sort(next.begin(), next.end(), [](const At& x, const At& y) { return x.up < y.up; });
      if (stack.size() + next.size() > kStack) return limit = true, false;
      for (At& n : next) stack.push_back(std::move(n));
    }
    return false;
  }

  /// The logical variable equal to the program variable that `e` mentions, if `e` says one side of that.
  static std::optional<std::pair<std::size_t, std::size_t>> equals(const Lin& e) {
    std::size_t x = 0, j = 0, nx = 0, nj = 0;
    for (std::size_t i = 0; i < e.sv.size(); ++i)
      if (e.sv[i] != 0) x = i, ++nx;
    for (std::size_t i = 0; i < e.lv.size(); ++i)
      if (e.lv[i] != 0) j = i, ++nj;
    if (nx == 1 && nj == 1 && e.c == 0 && e.sv[x] == -e.lv[j] && std::llabs(e.sv[x]) == 1) return std::make_pair(x, j);
    return std::nullopt;
  }
  void inputs(const Pot* other = nullptr) {
    std::set<std::size_t> stands, seen;
    auto see = [&](const Lin& e) {
      logical = std::max(logical, e.lv.size()), vars = std::max(vars, e.sv.size());
      for (std::size_t x = 2; x < e.sv.size(); ++x)
        if (e.sv[x] != 0) seen.insert(x);
    };
    for (const Lin& e : c.pre) {
      see(e);
      if (const auto q = equals(e)) stands.insert(q->first), standsFor[q->first] = q->second;
    }
    for (const Pot* b : {&c.bound, other}) {
      if (!b) continue;
      for (const Lin& e : b->es) see(e);
      for (const auto& t : b->po)
        for (const Lin& e : t.second) see(e);
      for (const LgTermC& t : b->lg) see(t.e), see(t.d);
    }
    for (std::size_t x : seen)
      if (!stands.count(x)) own.push_back(x);
  }

  /// The ends that the precondition gives each input.
  std::vector<std::vector<Num>> ends() const {
    std::vector<std::vector<Num>> r(logical + own.size());
    for (const Lin& e : c.pre) {
      std::size_t j = 0, n = 0;
      std::int64_t k = 0;
      for (std::size_t i = 0; i < e.lv.size(); ++i)
        if (e.lv[i] != 0) j = i, k = e.lv[i], ++n;
      for (std::size_t i = 0; i < e.sv.size(); ++i)
        if (e.sv[i] != 0) {
          const auto at = std::find(own.begin(), own.end(), i);
          if (const auto st = standsFor.find(i); st != standsFor.end()) j = st->second, k = e.sv[i], ++n;
          else if (at == own.end()) n = 2;
          else j = logical + static_cast<std::size_t>(at - own.begin()), k = e.sv[i], ++n;
        }
      if (n != 1 || std::llabs(k) != 1) continue;
      r[j].push_back(k > 0 ? -static_cast<Num>(e.c) : static_cast<Num>(e.c));
    }
    return r;
  }

  /// Inputs inside their ranges (from 0 where one end is missing): all at a quarter, half and three quarters,
  /// then in turn low and high. Only those the precondition allows.
  std::vector<State> within() {
    std::vector<std::vector<Num>> es = ends();
    std::vector<State> r;
    for (int shape = 0; shape < (es.size() > 1 ? 5 : 3); ++shape) {
      State p;
      for (std::size_t j = 0; j < es.size(); ++j) {
        Num lo = 0, hi = 0;
        if (!es[j].empty()) {
          lo = *std::min_element(es[j].begin(), es[j].end()), hi = *std::max_element(es[j].begin(), es[j].end());
          if (es[j].size() == 1) lo = std::min<Num>(lo, 0), hi = std::max<Num>(hi, 0);
        }
        const int quarter = shape < 3 ? shape + 1 : (j % 2 == 0) == (shape == 3) ? 1 : 3;
        p.push_back(lo + std::floor((hi - lo) * quarter / 4));
      }
      if (entry(p) && std::find(r.begin(), r.end(), p) == r.end()) r.push_back(std::move(p));
    }
    return r;
  }

  /// The entry state of the inputs `p`: the others 0.
  std::optional<State> entry(const State& p) {
    g.assign(p.begin(), p.begin() + static_cast<std::ptrdiff_t>(logical));
    State s(vars, 0);
    for (std::size_t i = 0; i < own.size(); ++i) s[own[i]] = p[logical + i];
    for (const Lin& e : c.pre)
      if (const auto q = equals(e)) s[q->first] = g[q->second];
    for (const Lin& e : c.pre)
      if (value(e, s, g) > 0) return std::nullopt;
    return s;
  }
};

}  // namespace

std::optional<RunGap> runGap(const GraphCertC& c, const std::vector<RunEdge>& edges,
                             const std::vector<std::optional<CallSummary>>& contracts,
                             const std::optional<std::uint64_t>& numeric, std::string* note) {
  if (c.nodes.empty() || !c.entry) return std::nullopt;
  Search q(c, edges, contracts);
  struct Note {
    Search& q;
    std::string* out;
    ~Note() {
      if (!out) return;
      *out = q.unknown ? "a construct not followed" : q.limit ? "limit reached" : "all runs tried";
      if (q.target > 0) *out += ", bound " + std::to_string(static_cast<long long>(q.target));
      *out += ", steps " + std::to_string(q.steps);
    }
  } atEnd{q, note};
  q.inputs();
  const std::size_t inputs = q.logical + q.own.size();
  if (numeric) {
    // the inputs at the ends of their ranges, those with the largest bound first
    std::vector<std::vector<Num>> ends = q.ends();
    std::vector<State> points{{}};
    for (auto& v : ends) {
      if (v.empty()) v = {0};
      std::sort(v.begin(), v.end()), v.erase(std::unique(v.begin(), v.end()), v.end());
      std::vector<State> more;
      for (const State& p : points)
        for (Num x : v)
          if (more.size() < 4096) more.push_back(p), more.back().push_back(x);
      points = std::move(more);
    }
    std::vector<std::pair<Num, State>> best;
    for (const State& p : points) {
      const std::optional<State> s = q.entry(p);
      const std::optional<Num> b = s ? q.potential(c.bound, *s) : std::nullopt;
      if (b && std::floor(*b / q.d) >= static_cast<Num>(*numeric)) best.push_back({*b, p});
    }
    std::stable_sort(best.begin(), best.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
    if (q.trace) {
      std::fprintf(stderr, "[run] number %llu, divisor %.0Lf, %zu logical and %zu own inputs, %zu points, %zu at the number\n",
                   static_cast<unsigned long long>(*numeric), q.d, q.logical, q.own.size(), points.size(), best.size());
      for (const Lin& e : c.pre) std::fprintf(stderr, "[run]   pre %s <= 0\n", linString(e, {}).c_str());
      for (const State& p : points) {
        const std::optional<State> s = q.entry(p);
        const std::optional<Num> b = s ? q.potential(c.bound, *s) : std::nullopt;
        std::fprintf(stderr, "[run]   point %.0Lf: %s, bound %.0Lf\n", p.empty() ? -1 : p[0], s ? "allowed" : "not allowed", b ? *b : -1);
      }
    }
    if (best.size() > kCorners) best.resize(kCorners);
    q.target = static_cast<Num>(*numeric);
    std::optional<Num> least;
    for (const auto& [b, p] : best) {
      const std::optional<Num> g = q.gap(*q.entry(p));
      if (g && (!least || *g < *least)) least = *g;
      if (least && *least == 0) break;
      if (q.unknown || q.limit) break;
    }
    if (!least) return std::nullopt;
    RunGap worst{static_cast<std::uint64_t>(*least), *numeric};
    if (worst.gap != 0) return worst;
    // the number is reached: the bound as a formula too, inside the ranges?
    for (const State& p : q.within()) {
      const State s = *q.entry(p);
      const std::optional<Num> b = q.potential(c.bound, s);
      if (!b || *b > kHuge) return std::nullopt;
      q.target = std::floor(*b / q.d);
      const std::optional<Num> g = q.gap(s);
      if (!g) return std::nullopt;
      if (*g * static_cast<Num>(kInside) <= q.target) continue;  // (a formula cannot follow every rounding step)
      if (*g * static_cast<Num>(worst.of) > static_cast<Num>(worst.gap) * q.target)
        worst = RunGap{static_cast<std::uint64_t>(*g), static_cast<std::uint64_t>(q.target)};
    }
    return worst;
  }
  // no number: samples of the inputs, equal, rising and falling
  int reached = 0;
  RunGap worst;
  for (const Num v : {10.0L, 60.0L})
    for (int shape = 0; shape < (inputs > 1 ? 3 : 1); ++shape) {
      State p(inputs, v);
      for (std::size_t j = 0; j < inputs; ++j) p[j] = v * (shape == 0 ? 1 : shape == 1 ? 1 + static_cast<Num>(j % 3) : 3 - static_cast<Num>(j % 3));
      const std::optional<State> s = q.entry(p);
      if (!s) continue;
      const std::optional<Num> b = q.potential(c.bound, *s);
      if (!b || *b > kHuge) return std::nullopt;
      q.target = std::floor(*b / q.d);
      const std::optional<Num> g = q.gap(*s);
      if (!g) return std::nullopt;
      if (++reached == 1 || *g * static_cast<Num>(worst.of) > static_cast<Num>(worst.gap) * q.target)
        worst = RunGap{static_cast<std::uint64_t>(*g), static_cast<std::uint64_t>(q.target)};
    }
  if (reached < 2) return std::nullopt;
  return worst;
}

bool lowerWithin(const GraphCertC& a, const GraphCertC& b) {
  const std::vector<RunEdge> noEdges;
  const std::vector<std::optional<CallSummary>> noCalls;
  Search q(a, noEdges, noCalls);
  q.inputs(&b.bound);
  bool lower = false;
  for (const State& p : q.within()) {
    const State s = *q.entry(p);
    const std::optional<Num> x = q.potential(a.bound, s), y = q.potential(b.bound, s);
    if (!x || !y) return false;
    const Num u = std::floor(*x / static_cast<Num>(a.scale)), v = std::floor(*y / static_cast<Num>(b.scale));
    if (v > u) return false;
    lower = lower || v < u;
  }
  return lower;
}

}  // namespace crosscheck::cert
