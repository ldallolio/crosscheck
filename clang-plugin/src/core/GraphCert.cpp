// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#include "GraphCert.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include <functional>
#include <map>
#include <set>
#include <memory>
#include <numeric>

#include "CostLog.hpp"
#include "PolyCert.hpp"
#include "PotSynth.hpp"
#include "TightRun.hpp"

namespace crosscheck::cert {
namespace {

// --- A small JSON reader (the exporter's mini-C) ------------------------------------------

struct J {
  enum T { Null, Bool, Num, Str, Arr, Obj } t = Null;
  bool b = false;
  std::int64_t n = 0;
  std::string s;
  std::vector<J> a;
  std::vector<std::pair<std::string, J>> o;
  const J* get(const std::string& k) const {
    for (const auto& [key, v] : o)
      if (key == k) return &v;
    return nullptr;
  }
};

struct JReader {
  const std::string& s;
  std::size_t i = 0;
  bool ok = true;
  void ws() {
    while (i < s.size() && (s[i] == ' ' || s[i] == '\n' || s[i] == '\t' || s[i] == '\r')) ++i;
  }
  J value(int depth = 0) {
    J v;
    ws();
    if (i >= s.size() || depth > 4000) {
      ok = false;
      return v;
    }
    const char c = s[i];
    if (c == '{') {
      v.t = J::Obj;
      ++i;
      ws();
      if (i < s.size() && s[i] == '}') return ++i, v;
      for (;;) {
        ws();
        J k = value(depth + 1);
        if (!ok || k.t != J::Str) return ok = false, v;
        ws();
        if (i >= s.size() || s[i] != ':') return ok = false, v;
        ++i;
        J x = value(depth + 1);
        if (!ok) return v;
        v.o.emplace_back(k.s, std::move(x));
        ws();
        if (i < s.size() && s[i] == ',') { ++i; continue; }
        if (i < s.size() && s[i] == '}') return ++i, v;
        return ok = false, v;
      }
    }
    if (c == '[') {
      v.t = J::Arr;
      ++i;
      ws();
      if (i < s.size() && s[i] == ']') return ++i, v;
      for (;;) {
        J x = value(depth + 1);
        if (!ok) return v;
        v.a.push_back(std::move(x));
        ws();
        if (i < s.size() && s[i] == ',') { ++i; continue; }
        if (i < s.size() && s[i] == ']') return ++i, v;
        return ok = false, v;
      }
    }
    if (c == '"') {
      v.t = J::Str;
      ++i;
      while (i < s.size() && s[i] != '"') {
        if (s[i] == '\\') ++i;
        if (i < s.size()) v.s += s[i++];
      }
      if (i >= s.size()) return ok = false, v;
      ++i;
      return v;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
      v.t = J::Num;
      bool neg = c == '-';
      if (neg) ++i;
      __int128 x = 0;
      if (i >= s.size() || s[i] < '0' || s[i] > '9') return ok = false, v;
      while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
        x = x * 10 + (s[i++] - '0');
        if (x > (static_cast<__int128>(1) << 62)) return ok = false, v;
      }
      v.n = static_cast<std::int64_t>(neg ? -x : x);
      return v;
    }
    if (s.compare(i, 4, "true") == 0) return i += 4, v.t = J::Bool, v.b = true, v;
    if (s.compare(i, 5, "false") == 0) return i += 5, v.t = J::Bool, v;
    if (s.compare(i, 4, "null") == 0) return i += 4, v;
    ok = false;
    return v;
  }
};

// --- Mini-C (Lean `MExp`, `MCond`, `MStmt`, `JStmt`) --------------------------------------

struct MExp;
using MExpP = std::shared_ptr<const MExp>;
struct MExp {
  enum K { Var, Lit, Add, Sub, Mul, Neg, Other } k = Other;
  std::size_t x = 0;
  std::int64_t lit = 0;
  MExpP a, b;
};
bool sameE(const MExp* p, const MExp* q) {
  if (!p || !q) return p == q;
  return p->k == q->k && p->x == q->x && p->lit == q->lit && sameE(p->a.get(), q->a.get()) &&
         sameE(p->b.get(), q->b.get());
}

struct MCond;
using MCondP = std::shared_ptr<const MCond>;
struct MCond {
  enum K { Cmp, Not, And, Or, Other } k = Other;
  int op = 0;  // 0 <, 1 <=, 2 >, 3 >=
  MExpP a, b;
  MCondP c1, c2;
};

struct MStmt;
using MStmtP = std::shared_ptr<const MStmt>;
struct MArg {
  std::size_t x = 0;
  std::optional<std::int64_t> hi, lo;  // (Lean `StoreTy`)
  MExpP e;
};
struct MStmt {
  enum K { Skip, Assign, DivStore, AssignU, Call, Cost, Seq, Ite, While, For, Frame, Read, Assume } k = Skip;
  std::uint64_t w = 0;
  std::size_t x = 0, f = 0, arr = 0;
  MExpP e;
  int op = 0;  // DivStore: 0 div, 1 rem, 2 and, 3 sdiv, 4 srem
  std::int64_t c = 0, hi = 0;
  std::optional<std::int64_t> lo;  // AssignU: the least value of a type narrower than `int`
  std::optional<std::size_t> old;
  std::vector<MArg> args;
  std::vector<std::size_t> xs;  // Frame: the variables put back
  MCondP cond;
  std::vector<MCondP> cs;
  MStmtP a, b, inc;
};

struct JStmt;
using JStmtP = std::shared_ptr<const JStmt>;
struct JStmt {
  enum K { Basic, Seq, Ite, Loop, Brk, Cont, Ret, Switch, Fall, Do } k = Basic;
  std::uint64_t w = 0;
  MStmtP s, inc;
  MCondP c;
  std::vector<MCondP> cs;
  JStmtP a, b;
  std::vector<JStmtP> gs;
};

struct Parse {
  bool ok = true;
  std::uint64_t nat(const J& j, const char* k) {
    const J* v = j.get(k);
    if (!v || v->t != J::Num || v->n < 0) return ok = false, 0;
    return static_cast<std::uint64_t>(v->n);
  }
  std::int64_t integer(const J& j, const char* k) {
    const J* v = j.get(k);
    if (!v || v->t != J::Num) return ok = false, 0;
    return v->n;
  }
  std::string str(const J& j, const char* k) {
    const J* v = j.get(k);
    if (!v || v->t != J::Str) return ok = false, std::string();
    return v->s;
  }
  const J& sub(const J& j, const char* k) {
    static const J none;
    const J* v = j.get(k);
    if (!v) return ok = false, none;
    return *v;
  }
  MExpP exp(const J& j) {
    auto m = std::make_shared<MExp>();
    const std::string e = str(j, "e");
    if (e == "var") m->k = MExp::Var, m->x = nat(j, "x");
    else if (e == "lit") m->k = MExp::Lit, m->lit = integer(j, "k");
    else if (e == "add" || e == "sub" || e == "mul") {
      m->k = e == "add" ? MExp::Add : e == "sub" ? MExp::Sub : MExp::Mul;
      m->a = exp(sub(j, "a"));
      m->b = exp(sub(j, "b"));
    } else if (e == "neg") m->k = MExp::Neg, m->a = exp(sub(j, "a"));
    else if (e == "other") m->k = MExp::Other;
    else ok = false;
    return m;
  }
  MCondP cond(const J& j) {
    auto m = std::make_shared<MCond>();
    const std::string c = str(j, "c");
    if (c == "cmp") {
      m->k = MCond::Cmp;
      const std::string op = str(j, "op");
      m->op = op == "<" ? 0 : op == "<=" ? 1 : op == ">" ? 2 : op == ">=" ? 3 : (ok = false, 0);
      m->a = exp(sub(j, "a"));
      m->b = exp(sub(j, "b"));
    } else if (c == "not") m->k = MCond::Not, m->c1 = cond(sub(j, "a"));
    else if (c == "and" || c == "or") {
      m->k = c == "and" ? MCond::And : MCond::Or;
      m->c1 = cond(sub(j, "a"));
      m->c2 = cond(sub(j, "b"));
    } else if (c == "other") m->k = MCond::Other;
    else ok = false;
    return m;
  }
  std::vector<MCondP> conds(const J& j, const char* k) {
    std::vector<MCondP> out;
    const J& v = sub(j, k);
    if (v.t != J::Arr) return ok = false, out;
    for (const J& x : v.a) out.push_back(cond(x));
    return out;
  }
  MStmtP stmt(const J& j) {
    auto m = std::make_shared<MStmt>();
    const std::string s = str(j, "s");
    if (s == "skip") m->k = MStmt::Skip;
    else if (s == "assign") m->k = MStmt::Assign, m->w = nat(j, "w"), m->x = nat(j, "x"), m->e = exp(sub(j, "e"));
    else if (s == "cost") m->k = MStmt::Cost, m->w = nat(j, "w");
    else if (s == "call") {
      m->k = MStmt::Call;
      m->f = nat(j, "f");
      const J& as = sub(j, "args");
      if (as.t != J::Arr) ok = false;
      for (const J& x : as.a) {
        MArg g;
        g.x = nat(x, "x");
        if (const J* h = x.get("hi")) {
          if (h->t != J::Num) ok = false;
          g.hi = h->n;
        }
        if (const J* l = x.get("lo")) {
          if (l->t != J::Num || !g.hi) ok = false;
          g.lo = l->n;
        }
        g.e = exp(sub(x, "e"));
        m->args.push_back(g);
      }
    } else if (s == "frame") {
      m->k = MStmt::Frame, m->a = stmt(sub(j, "body"));
      const J& xs = sub(j, "xs");
      if (xs.t != J::Arr) ok = false;
      for (const J& x : xs.a) {
        if (x.t != J::Num || x.n < 0) ok = false;
        else m->xs.push_back(static_cast<std::size_t>(x.n));
      }
    }
    else if (s == "read") m->k = MStmt::Read, m->w = nat(j, "w"), m->x = nat(j, "x"), m->arr = nat(j, "a"), m->e = exp(sub(j, "e"));
    else if (s == "assume") m->k = MStmt::Assume, m->cs = conds(j, "cs");
    else if (s == "assignU")
      m->k = MStmt::AssignU, m->w = nat(j, "w"), m->x = nat(j, "x"), m->hi = integer(j, "hi"), m->e = exp(sub(j, "e")),
      m->lo = j.get("lo") ? std::optional<std::int64_t>(integer(j, "lo")) : std::nullopt;
    else if (s == "div") {
      m->k = MStmt::DivStore;
      const std::string op = str(j, "op");
      m->op = op == "div" ? 0 : op == "rem" ? 1 : op == "and" ? 2 : op == "sdiv" ? 3 : op == "srem" ? 4 : (ok = false, 0);
      if (const J* o = j.get("old")) {
        if (o->t != J::Num || o->n < 0) ok = false;
        m->old = static_cast<std::size_t>(o->n);
      }
      m->w = nat(j, "w"), m->x = nat(j, "x"), m->e = exp(sub(j, "y")), m->c = integer(j, "c");
    } else if (s == "seq") {
      // Lean: `ss.foldr (fun a b => match b with | .skip => a | _ => .seq a b) .skip`
      const J& ss = sub(j, "ss");
      if (ss.t != J::Arr) return ok = false, m;
      MStmtP acc = std::make_shared<MStmt>();
      for (std::size_t i = ss.a.size(); i-- > 0;) {
        MStmtP x = stmt(ss.a[i]);
        if (acc->k == MStmt::Skip) acc = x;
        else {
          auto q = std::make_shared<MStmt>();
          q->k = MStmt::Seq, q->a = x, q->b = acc;
          acc = q;
        }
      }
      return acc;
    } else if (s == "if")
      m->k = MStmt::Ite, m->w = nat(j, "w"), m->cond = cond(sub(j, "c")), m->a = stmt(sub(j, "a")), m->b = stmt(sub(j, "b"));
    else if (s == "while") m->k = MStmt::While, m->w = nat(j, "w"), m->cs = conds(j, "cs"), m->a = stmt(sub(j, "body"));
    else if (s == "for")
      m->k = MStmt::For, m->a = stmt(sub(j, "init")), m->w = nat(j, "w"), m->cs = conds(j, "cs"),
      m->inc = stmt(sub(j, "inc")), m->b = stmt(sub(j, "body"));
    else ok = false;
    return m;
  }
  JStmtP jstmt(const J& j) {
    auto m = std::make_shared<JStmt>();
    const std::string s = str(j, "j");
    if (s == "basic") m->k = JStmt::Basic, m->s = stmt(sub(j, "s"));
    else if (s == "seq") {
      // Lean: right-nested, `[]` is `basic skip`
      const J& js = sub(j, "js");
      if (js.t != J::Arr) return ok = false, m;
      if (js.a.empty()) {
        m->k = JStmt::Basic;
        m->s = std::make_shared<MStmt>();
        return m;
      }
      JStmtP acc = jstmt(js.a.back());
      for (std::size_t i = js.a.size() - 1; i-- > 0;) {
        auto q = std::make_shared<JStmt>();
        q->k = JStmt::Seq, q->a = jstmt(js.a[i]), q->b = acc;
        acc = q;
      }
      return acc;
    } else if (s == "if")
      m->k = JStmt::Ite, m->w = nat(j, "w"), m->c = cond(sub(j, "c")), m->a = jstmt(sub(j, "a")), m->b = jstmt(sub(j, "b"));
    else if (s == "loop") {
      m->k = JStmt::Loop, m->w = nat(j, "w"), m->cs = conds(j, "cs"), m->a = jstmt(sub(j, "body"));
      if (const J* i = j.get("inc")) m->inc = stmt(*i);
    } else if (s == "break") m->k = JStmt::Brk, m->w = nat(j, "w");
    else if (s == "continue") m->k = JStmt::Cont, m->w = nat(j, "w");
    else if (s == "return") m->k = JStmt::Ret, m->s = stmt(sub(j, "s"));
    else if (s == "switch") {
      m->k = JStmt::Switch, m->w = nat(j, "w");
      const J& gs = sub(j, "groups");
      if (gs.t != J::Arr) return ok = false, m;
      for (const J& g : gs.a) m->gs.push_back(jstmt(g));
    } else if (s == "do") m->k = JStmt::Do, m->w = nat(j, "w"), m->cs = conds(j, "cs"), m->a = jstmt(sub(j, "body"));
    else ok = false;
    return m;
  }
};

// --- The lowering of mini-C (Lean `lower`, `lowerCond`) and the graph (Lean `buildG`) ------

constexpr std::size_t kChoiceVar = 0, kCostVar = 1;

NodeP mk(Node n) { return std::make_shared<const Node>(std::move(n)); }
NodeP nSkip() { return mk(Node{}); }
NodeP nAssign(std::uint64_t w, std::size_t x, const PExp& a) {
  Node n; n.kind = Node::Assign; n.w = w; n.x = x; n.a = a; return mk(n);
}
NodeP nHavoc(std::uint64_t w, std::size_t x) { Node n; n.kind = Node::Havoc; n.w = w; n.x = x; return mk(n); }
NodeP nHavocC(std::uint64_t w, std::size_t x, std::vector<PExp> cs) {
  Node n; n.kind = Node::HavocC; n.w = w; n.x = x; n.gs = std::move(cs); return mk(n);
}
NodeP nAssume(std::uint64_t w, std::vector<PExp> cs) { Node n; n.kind = Node::Assume; n.w = w; n.gs = std::move(cs); return mk(n); }
NodeP nSeq(NodeP a, NodeP b) { Node n; n.kind = Node::Seq; n.c1 = std::move(a); n.c2 = std::move(b); return mk(n); }
NodeP nIte(std::uint64_t w, const PExp& g, NodeP a, NodeP b) {
  Node n; n.kind = Node::Ite; n.w = w; n.a = g; n.c1 = std::move(a); n.c2 = std::move(b); return mk(n);
}
NodeP nIteEq(std::uint64_t w, const PExp& g, NodeP a, NodeP b) {
  Node n; n.kind = Node::IteEq; n.w = w; n.a = g; n.c1 = std::move(a); n.c2 = std::move(b); return mk(n);
}

PExp padd(const PExp& p, const PExp& q) { return PExp{vadd(p.sv, q.sv), p.c + q.c}; }
PExp pscale(std::int64_t k, const PExp& p) { return PExp{vsmul(k, p.sv), k * p.c}; }
bool isZero(const Vec& v) { return std::all_of(v.begin(), v.end(), [](std::int64_t x) { return x == 0; }); }
PExp unitE(std::size_t x) { return PExp{unitVec(x), 0}; }

std::optional<PExp> affine(const MExp* e) {
  if (!e) return std::nullopt;
  switch (e->k) {
    case MExp::Var: return unitE(e->x);
    case MExp::Lit: return PExp{{}, e->lit};
    case MExp::Add: case MExp::Sub: case MExp::Mul: {
      auto p = affine(e->a.get()), q = affine(e->b.get());
      if (!p || !q) return std::nullopt;
      if (e->k == MExp::Add) return padd(*p, *q);
      if (e->k == MExp::Sub) return padd(*p, pscale(-1, *q));
      if (isZero(p->sv)) return pscale(p->c, *q);
      if (isZero(q->sv)) return pscale(q->c, *p);
      return std::nullopt;
    }
    case MExp::Neg: {
      auto p = affine(e->a.get());
      if (!p) return std::nullopt;
      return pscale(-1, *p);
    }
    case MExp::Other: return std::nullopt;
  }
  return std::nullopt;
}

std::optional<PExp> testOf(const MCond* c) {
  if (!c) return std::nullopt;
  if (c->k == MCond::Cmp) {
    auto p = affine(c->a.get()), q = affine(c->b.get());
    if (!p || !q) return std::nullopt;
    switch (c->op) {
      case 0: return padd(padd(*p, pscale(-1, *q)), PExp{{}, 1});
      case 1: return padd(*p, pscale(-1, *q));
      case 2: return padd(padd(*q, pscale(-1, *p)), PExp{{}, 1});
      default: return padd(*q, pscale(-1, *p));
    }
  }
  if (c->k == MCond::Not) {
    auto g = testOf(c->c1.get());
    if (!g) return std::nullopt;
    return padd(pscale(-1, *g), PExp{{}, 1});
  }
  return std::nullopt;
}

NodeP condLeaf(std::uint64_t w, const MCond* c, NodeP la, NodeP lb) {
  if (auto g = testOf(c)) return nIte(w, *g, la, lb);
  return nSeq(nHavoc(0, kChoiceVar), nIte(w, unitE(kChoiceVar), la, lb));
}

std::optional<PExp> eqTest(const MCond* a, const MCond* b) {
  if (a->k == MCond::Cmp && b->k == MCond::Cmp && a->op == 1 && b->op == 3 && sameE(a->a.get(), b->a.get()) &&
      sameE(a->b.get(), b->b.get()))
    return testOf(a);
  return std::nullopt;
}

NodeP lowerCond(std::uint64_t w, const MCond* c, NodeP la, NodeP lb) {
  switch (c->k) {
    case MCond::And:
      if (auto g = eqTest(c->c1.get(), c->c2.get())) return nIteEq(w, *g, la, lb);
      return lowerCond(w, c->c1.get(), lowerCond(0, c->c2.get(), la, lb), lb);
    case MCond::Or: return lowerCond(w, c->c1.get(), la, lowerCond(0, c->c2.get(), la, lb));
    case MCond::Not: {
      MCond nc;
      nc.k = MCond::Not;
      nc.c1 = c->c1;
      if (auto g = testOf(&nc)) return nIte(w, *g, la, lb);
      return lowerCond(w, c->c1.get(), lb, la);
    }
    default: return condLeaf(w, c, la, lb);
  }
}

PExp linComb(const PExp& a, std::int64_t k, const PExp& b, std::int64_t cst) {
  return PExp{vadd(vsmul(k, a.sv), vsmul(-1, b.sv)), k * a.c - b.c + cst};
}

NodeP storeOf(std::uint64_t w, std::size_t x, std::vector<PExp> cs) {
  return cs.empty() ? nHavoc(w, x) : nHavocC(w, x, std::move(cs));
}

/// The divisions of the function lowered last, `x = y / c` with `c >= 2` (`y` a variable): `x`, `y`
thread_local std::vector<std::tuple<std::size_t, std::size_t, std::int64_t>> gDivs;

NodeP divOf(std::uint64_t w, std::size_t x, int op, const PExp& y, std::int64_t c) {
  const PExp xv = unitE(x);
  std::vector<PExp> f1, f2;
  if (op == 0 || op == 3) f1 = {linComb(xv, c, y, 0), linComb(y, 1, PExp{vsmul(c, xv.sv), 0}, -(c - 1))};
  else if (op == 1 || op == 4) f1 = {PExp{vsmul(-1, xv.sv), 0}, PExp{xv.sv, -(c - 1)}, linComb(xv, 1, y, 0)};
  else {
    f1 = {PExp{vsmul(-1, xv.sv), 0}, PExp{xv.sv, -c}, linComb(xv, 1, y, 0)};
    f2 = {PExp{vsmul(-1, xv.sv), 0}, PExp{xv.sv, -c}};
  }
  // (computed in a signed type: a negative operand too, rounded towards zero)
  if (op == 3) f2 = {PExp{xv.sv, 0}, linComb(y, 1, PExp{vsmul(c, xv.sv), 0}, 0), linComb(xv, c, y, -(c - 1))};
  if (op == 4) f2 = {PExp{xv.sv, 0}, PExp{vsmul(-1, xv.sv), -(c - 1)}, linComb(y, 1, xv, 0)};
  return nIte(0, PExp{vsmul(-1, y.sv), -y.c}, storeOf(w, x, f1), storeOf(w, x, f2));
}

/// Lean `storeTy`.
NodeP storeU(std::uint64_t w, std::size_t x, std::optional<std::int64_t> hi, std::optional<std::int64_t> lo, const MExp* e) {
  auto a = affine(e);
  auto constIn = [&](std::int64_t l, std::int64_t h) {  // Lean `constIn`
    return std::all_of(a->sv.begin(), a->sv.end(), [](std::int64_t v) { return v == 0; }) && l <= a->c && a->c <= h;
  };
  if (lo) {  // a type of limits `lo`, `hi`: outside them, some value of the type
    auto some = [&] { return nHavocC(w, x, {PExp{unitVec(x), -*hi}, PExp{vsmul(-1, unitVec(x)), *lo}}); };
    if (!a) return some();
    if (constIn(*lo, *hi)) return nAssign(w, x, *a);
    return nIte(0, PExp{a->sv, a->c - *hi}, nIte(0, PExp{vsmul(-1, a->sv), *lo - a->c}, nAssign(w, x, *a), some()), some());
  }
  if (!a) return nHavoc(w, x);
  if (!hi || constIn(0, *hi)) return nAssign(w, x, *a);
  return nIte(0, PExp{a->sv, a->c - *hi}, nIte(0, pscale(-1, *a), nAssign(w, x, *a), nHavoc(w, x)), nHavoc(w, x));
}

/// Lean `lower`; null outside the fragment or for what graph certificates do not take (loops,
/// frames inside a basic statement).
NodeP lower(const MStmt* s, std::string& why) {
  if (!s) return nullptr;
  switch (s->k) {
    case MStmt::Skip: return nSkip();
    case MStmt::Assign: {
      auto a = affine(s->e.get());
      return a ? nAssign(s->w, s->x, *a) : nHavoc(s->w, s->x);
    }
    case MStmt::Read: {
      auto a = affine(s->e.get());
      if (!a) return nHavoc(s->w, s->x);
      Node n; n.kind = Node::Read; n.w = s->w; n.x = s->x; n.arr = s->arr; n.a = *a;
      return mk(n);
    }
    case MStmt::AssignU: return storeU(s->w, s->x, s->hi, s->lo, s->e.get());
    case MStmt::Call: {
      Node c; c.kind = Node::Call; c.w = 0; c.f = s->f;
      for (const MArg& g : s->args) c.inst.push_back(unitE(g.x));
      NodeP acc = mk(c);
      for (std::size_t i = s->args.size(); i-- > 0;)
        acc = nSeq(storeU(0, s->args[i].x, s->args[i].hi, s->args[i].lo, s->args[i].e.get()), acc);
      return acc;
    }
    case MStmt::DivStore: {
      if ((s->op == 2 && s->c < 0) || (s->op != 2 && s->c < 1)) return why = "a division outside the fragment", nullptr;
      auto a = affine(s->e.get());
      if (!a) return nHavoc(s->w, s->x);
      if (!s->old) {
        if (coeff(a->sv, s->x) != 0) return why = "a division outside the fragment", nullptr;
        return divOf(s->w, s->x, s->op, *a, s->c);
      }
      const std::size_t t = *s->old;
      if (t == s->x || t == kChoiceVar || t == kCostVar) return why = "a division outside the fragment", nullptr;
      if ((s->op == 0 || s->op == 3) && s->c >= 2) gDivs.push_back({s->x, t, s->c});
      return nSeq(nAssign(0, t, *a), divOf(s->w, s->x, s->op, unitE(t), s->c));
    }
    case MStmt::Cost: return nHavoc(s->w, kCostVar);
    case MStmt::Assume: {
      std::vector<PExp> gs;
      for (const MCondP& c : s->cs) {
        auto g = testOf(c.get());
        if (!g) return why = "an assumption outside the fragment", nullptr;
        gs.push_back(*g);
      }
      return nAssume(0, std::move(gs));
    }
    case MStmt::Seq: {
      NodeP a = lower(s->a.get(), why), b = lower(s->b.get(), why);
      return a && b ? nSeq(a, b) : nullptr;
    }
    case MStmt::Ite: {
      NodeP a = lower(s->a.get(), why), b = lower(s->b.get(), why);
      return a && b ? lowerCond(s->w, s->cond.get(), a, b) : nullptr;
    }
    case MStmt::While: case MStmt::For: return why = "a loop inside a basic statement", nullptr;
    case MStmt::Frame: {
      // a call that may run the caller again, the caller's own variables put back (Lean
      // `ACmd.frame`, `PCmd.frame`)
      NodeP body = lower(s->a.get(), why);
      if (!body) return nullptr;
      Node fr;
      fr.kind = Node::Frame;
      fr.keep = s->xs;
      std::sort(fr.keep.begin(), fr.keep.end());
      fr.c1 = body;
      return mk(fr);
    }
  }
  return nullptr;
}

/// An edge of the graph: a loop-free program from `src` to `dst`.
struct GEdgeC {
  std::size_t src, dst;
  NodeP cmd;
};
struct GBuild {
  std::size_t next = 4;
  std::vector<GEdgeC> es;  // in the order they are made; the checker numbers them from the last
  std::string why;
  void edge(std::size_t u, NodeP c, std::size_t v) { es.push_back({u, v, std::move(c)}); }
};

PExp negG(const PExp& g) { return PExp{vsmul(-1, g.sv), 1 - g.c}; }
NodeP assumeT(std::uint64_t w, const PExp& g) { return nAssume(w, {g}); }
NodeP assumeF(std::uint64_t w, const PExp& g) { return nAssume(w, {negG(g)}); }
NodeP chooseT(std::uint64_t w) { return nSeq(nHavoc(0, kChoiceVar), nAssume(w, {unitE(kChoiceVar)})); }
NodeP chooseF(std::uint64_t w) { return nSeq(nHavoc(0, kChoiceVar), nAssume(w, {negG(unitE(kChoiceVar))})); }
NodeP costA(std::uint64_t w) { return nHavoc(w, kCostVar); }

void condG(GBuild& b, std::uint64_t w, const MCond* c, std::size_t s, std::size_t t, std::size_t f) {
  switch (c->k) {
    case MCond::And: {
      const std::size_t m = b.next++;
      condG(b, w, c->c1.get(), s, m, f);
      condG(b, 0, c->c2.get(), m, t, f);
      return;
    }
    case MCond::Or: {
      const std::size_t m = b.next++;
      condG(b, w, c->c1.get(), s, t, m);
      condG(b, 0, c->c2.get(), m, t, f);
      return;
    }
    case MCond::Not: {
      MCond nc;
      nc.k = MCond::Not;
      nc.c1 = c->c1;
      if (auto g = testOf(&nc)) {
        b.edge(s, assumeT(w, *g), t);
        b.edge(s, assumeF(w, *g), f);
      } else {
        condG(b, w, c->c1.get(), s, f, t);
      }
      return;
    }
    default:
      if (auto g = testOf(c)) {
        b.edge(s, assumeT(w, *g), t);
        b.edge(s, assumeF(w, *g), f);
      } else {
        b.edge(s, chooseT(w), t);
        b.edge(s, chooseF(w), f);
      }
  }
}

void testG(GBuild& b, std::uint64_t w, const std::vector<PExp>& gs, std::size_t i, std::size_t s, std::size_t t,
           std::size_t f) {
  if (i == gs.size()) {
    b.edge(s, nAssume(w, {}), t);
    return;
  }
  const std::size_t m = b.next++;
  b.edge(s, assumeT(w, gs[i]), m);
  b.edge(s, assumeF(w, gs[i]), f);
  testG(b, 0, gs, i + 1, m, t, f);
}

bool buildG(GBuild& b, const JStmt* j, std::size_t en, std::size_t ex, std::size_t bk, std::size_t ct, std::size_t rt);

bool buildCases(GBuild& b, const std::vector<JStmtP>& gs, std::size_t i, std::size_t m, std::size_t en, std::size_t ex,
                std::size_t bk, std::size_t ct, std::size_t rt) {
  if (i == gs.size()) {
    b.edge(en, nSkip(), ex);
    b.edge(m, nSkip(), en);
    return true;
  }
  const std::size_t k = b.next++;
  b.edge(m, nSkip(), en);
  if (!buildG(b, gs[i].get(), en, k, bk, ct, rt)) return false;
  return buildCases(b, gs, i + 1, m, k, ex, bk, ct, rt);
}

bool buildG(GBuild& b, const JStmt* j, std::size_t en, std::size_t ex, std::size_t bk, std::size_t ct, std::size_t rt) {
  switch (j->k) {
    case JStmt::Basic: case JStmt::Ret: {
      NodeP c = lower(j->s.get(), b.why);
      if (!c) return false;
      b.edge(en, c, j->k == JStmt::Basic ? ex : rt);
      return true;
    }
    case JStmt::Seq: {
      const std::size_t m = b.next++;
      return buildG(b, j->a.get(), en, m, bk, ct, rt) && buildG(b, j->b.get(), m, ex, bk, ct, rt);
    }
    case JStmt::Ite: {
      const std::size_t na = b.next, nb = b.next + 1;
      b.next += 2;
      condG(b, j->w, j->c.get(), en, na, nb);
      return buildG(b, j->a.get(), na, ex, bk, ct, rt) && buildG(b, j->b.get(), nb, ex, bk, ct, rt);
    }
    case JStmt::Loop: case JStmt::Do: {
      std::vector<PExp> gs;
      for (const MCondP& c : j->cs) {
        auto g = testOf(c.get());
        if (!g) return b.why = "a loop test that is not a conjunction of comparisons", false;
        gs.push_back(*g);
      }
      if (j->k == JStmt::Do) {
        const std::size_t nt = b.next++;
        testG(b, j->w, gs, 0, nt, en, ex);
        return buildG(b, j->a.get(), en, nt, ex, nt, rt);
      }
      const std::size_t nb = b.next, ni = b.next + 1;
      MStmt skip;
      NodeP ci = lower(j->inc ? j->inc.get() : &skip, b.why);
      if (!ci) return false;
      b.next += 2;
      b.edge(ni, ci, en);
      testG(b, j->w, gs, 0, en, nb, ex);
      return buildG(b, j->a.get(), nb, ni, ex, ni, rt);
    }
    case JStmt::Brk: b.edge(en, costA(j->w), bk); return true;
    case JStmt::Cont: b.edge(en, costA(j->w), ct); return true;
    case JStmt::Switch: {
      const std::size_t m = b.next, k = b.next + 1;
      b.next += 2;
      b.edge(en, costA(j->w), m);
      return buildCases(b, j->gs, 0, m, k, ex, ex, ct, rt);
    }
    case JStmt::Fall: return b.why = "internal: fall", false;
  }
  return false;
}

// --- Assertions along an edge ---------------------------------------------------------------

std::size_t topVar(const Assn& p) {
  std::size_t n = 0;
  for (const Lin& e : p) n = std::max(n, e.sv.size());
  return n;
}

bool trivialLin(const Lin& e) { return isZero(e.sv) && isZero(e.lv) && e.c <= 0; }

Assn dedupe(const Assn& p) {
  Assn out;
  for (const Lin& e : p) {
    if (trivialLin(e)) continue;
    Lin t = e;
    while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
    while (!t.lv.empty() && t.lv.back() == 0) t.lv.pop_back();
    bool seen = false;
    for (const Lin& q : out) seen = seen || (q.sv == t.sv && q.lv == t.lv && q.c == t.c);
    if (!seen) out.push_back(t);
  }
  return out;
}

/// The program variables mentioned by a node (for fresh variables).
void varsOf(const Node& n, std::size_t& top) {
  top = std::max({top, n.a.sv.size(), n.x + 1});
  for (const PExp& g : n.gs) top = std::max(top, g.sv.size());
  for (const PExp& g : n.inst) top = std::max(top, g.sv.size());
  if (n.c1) varsOf(*n.c1, top);
  if (n.c2) varsOf(*n.c2, top);
}

std::optional<std::int64_t> supLin(const Assn& p, const Lin& e);  // below

struct Annot {
  NodeP node;
  Assn post;
};

/// The node with assertions that the checker's rules ask for, from `P`; `post` what holds
/// after it. Null for a node that graph certificates do not take.
struct Annotator {
  const std::vector<std::optional<CallSummary>>& contracts;
  std::size_t fresh;
  std::string why;
  const ArraysC* arrays = nullptr;  ///< the arrays the function reads (Lean `ACtx`), if any
  bool quots = false;  ///< the facts of the quotients added along the edges (the search's edges, not the invariants')

  /// The facts of the quotients under `P` (Lean `quotFact`), those over variables that `P` says
  /// something of: signs, constant limits, `a q <= numerator`, and one quotient against another
  /// of the same denominator or numerator. None if there is no fact.
  std::optional<Annot> quotFacts(const Assn& P) {
    std::set<std::size_t> seen;
    for (const Lin& e : P)
      for (std::size_t i = 0; i < e.sv.size(); ++i)
        if (e.sv[i] != 0) seen.insert(i);
    std::vector<const CellC*> cs;
    for (const CellC& c : arrays->cells) {
      if (c.arr != kQuotArr) continue;
      bool ok = true;
      for (const PExp* e : {&c.idx, &c.den})
        for (std::size_t i = 0; i < e->sv.size(); ++i) ok = ok && (e->sv[i] == 0 || seen.count(i));
      if (ok) cs.push_back(&c);
    }
    std::vector<QuotRuleC> rules;
    auto add = [&](QuotRuleC r) {
      std::optional<QuotRuleC> p = proveQuot(*arrays, P, std::move(r));
      if (p) rules.push_back(std::move(*p));
      return p.has_value();
    };
    for (const CellC* c : cs) {
      add({QuotRuleC::NonNeg, c->code, 0, 0, 0, {}});
      const std::optional<std::int64_t> hi = supLin(P, Lin{c->idx.sv, {}, c->idx.c}), lo = supLin(P, Lin{vsmul(-1, c->den.sv), {}, -c->den.c});
      const std::int64_t d = lo ? std::max<std::int64_t>(1, -*lo) : 1;  // the denominator is at least `d`
      if (!add({QuotRuleC::Ub, c->code, 0, 0, 0, {}}) && hi) add({QuotRuleC::Ub, c->code, 0, 0, std::max<std::int64_t>(0, *hi) / d, {}});
      if (lo && -*lo >= 1) add({QuotRuleC::Mul, c->code, 0, d, 0, {}});
    }
    auto same = [](const PExp& a, const PExp& b) {
      for (std::size_t i = 0; i < std::max(a.sv.size(), b.sv.size()); ++i)
        if (coeff(a.sv, i) != coeff(b.sv, i)) return false;
      return a.c == b.c;
    };
    for (const CellC* c : cs)
      for (const CellC* e : cs) {
        if (c == e) continue;
        const bool sd = same(c->den, e->den), sn = same(c->idx, e->idx);
        if (!sd && !sn) continue;
        if (sd) add({QuotRuleC::Le, c->code, e->code, 1, 1, {}}) || add({QuotRuleC::Le, c->code, e->code, 1, 0, {}});
        else add({QuotRuleC::Le, c->code, e->code, 2, 0, {}}) || add({QuotRuleC::Le, c->code, e->code, 1, 0, {}});
      }
    if (rules.empty()) return std::nullopt;
    Node n;
    n.kind = Node::QuotFact;
    Assn post = P;
    for (const QuotRuleC& r : rules) post.push_back(quotFactLin(*arrays, r));
    n.rules = std::move(rules);
    n.post = post;
    return Annot{mk(n), post};
  }
  static Annot seqOf(const Annot& a, const Annot& b) {
    Node s;
    s.kind = Node::Seq;
    s.mid = a.post;
    s.c1 = a.node;
    s.c2 = b.node;
    return Annot{mk(s), b.post};
  }
  /// `run` with the quotients' facts before the command, and after an assignment
  std::optional<Annot> runQuots(const NodeP& c, const Assn& P0) {
    Assn P;  // the facts of the quotients are found again at each point
    for (const Lin& e : P0) {
      bool cell = false;
      for (const CellC& k : arrays->cells) cell = cell || (k.arr == kQuotArr && coeff(e.sv, k.code) != 0);
      if (!cell) P.push_back(e);
    }
    const bool writes = c->kind == Node::Assign || c->kind == Node::Havoc || c->kind == Node::HavocC || c->kind == Node::Read;
    std::optional<Annot> before = quotFacts(P0.size() == P.size() ? P : P0);
    if (P0.size() != P.size()) before.reset();  // (known already: after an assignment)
    const Assn& at = before ? before->post : P0;
    std::optional<Annot> a = run1(c, writes ? P : at);
    if (!a) return std::nullopt;
    if (before) a = seqOf(*before, *a);
    if (writes)
      if (std::optional<Annot> after = quotFacts(a->post)) a = seqOf(*a, *after);
    return a;
  }

  /// `P` without the cells whose index mentions `x` (they hold other elements once `x` changes)
  Assn forgetCells(const Assn& P, std::size_t x) const {
    if (!arrays) return P;
    Assn q = P;
    for (const CellC& k : depCells(*arrays, x)) q = eliminatePlain(q, k.code);
    return q;
  }
  /// The cell of `arr[idx]`, if the function has one (Lean `ACtx.cells.find?`)
  std::optional<std::size_t> cellOf(std::size_t arr, const PExp& idx) const {
    if (!arrays) return std::nullopt;
    for (const CellC& k : arrays->cells) {
      if (k.arr != arr) continue;
      bool same = k.idx.c == idx.c;
      for (std::size_t i = 0; same && i < std::max(k.idx.sv.size(), idx.sv.size()); ++i)
        same = coeff(k.idx.sv, i) == coeff(idx.sv, i);
      if (same) return k.code;
    }
    return std::nullopt;
  }
  /// What holds after `x := a` from `P` (with the old `x` renamed and eliminated), and the node
  /// with the assertion the checker's rule asks for before it (`Q[a/x]`, cells moved)
  Annot assignAnnot(const NodeP& c, const Assn& P0, std::size_t x, const PExp& a0) {
    const Assn P = forgetCells(P0, x);
    if (a0.c == 0 && coeff(a0.sv, x) == 1 &&
        std::all_of(a0.sv.begin(), a0.sv.end(), [](std::int64_t v) { return v == 0 || v == 1; }) &&
        std::count(a0.sv.begin(), a0.sv.end(), 1) == 1) {
      // `x := x` (an argument passed unchanged): nothing changes; the elimination, whose cap on the
      // number of facts may drop some, would lose `lo >= lo0` before a call of the group
      Assn Q;
      for (const Lin& e : P) Q.push_back(subst(e, x, a0));
      Q = dedupe(normalize(Q));  // trimmed, as the checker compares assertions
      Assn Pq;
      for (const Lin& e : Q) Pq.push_back(subst(e, x, a0));
      return Annot{weaken(Pq, Q, c), Q};
    }
    const std::size_t z = fresh;
    const PExp zv = unitE(z);
    Assn R;
    for (const Lin& e : P) R.push_back(subst(e, x, zv));
    Lin ax = toLin(a0);
    ax = subst(ax, x, zv);
    const Lin xv{unitVec(x), {}, 0};
    R.push_back(Lin{vadd(xv.sv, vsmul(-1, ax.sv)), {}, -ax.c});
    R.push_back(Lin{vadd(ax.sv, vsmul(-1, xv.sv)), {}, ax.c});
    const Assn Q = dedupe(eliminatePlain(R, z));
    Assn Pq;
    for (const Lin& e : Q) Pq.push_back(subst(e, x, a0));
    return Annot{weaken(Pq, Q, c), Q};
  }
  /// After a read of `arr[idx]`, the properties of the arrays at each index that puts one of
  /// their elements there, when the guards are proved and every element has a cell (Lean
  /// `arrFact`; the generator of certificates with potentials, `certArrFacts`)
  std::optional<Annot> arrFacts(std::size_t arr, const PExp& idx, const Assn& P) {
    if (!arrays) return std::nullopt;
    std::optional<Annot> acc;
    Assn cur = P;
    for (std::size_t pi = 0; pi < arrays->pres.size(); ++pi) {
      const ArrPreC& pr = arrays->pres[pi];
      for (const auto& [ea, eo] : pr.elems) {
        if (ea != arr) continue;
        PExp t = idx;
        t.c -= eo;
        bool elemGuard = false;
        for (const Lin& g : pr.guards)
          for (std::size_t i = 1; i < g.sv.size(); ++i) elemGuard = elemGuard || g.sv[i] != 0;
        if (elemGuard) continue;
        std::vector<Farkas> gc;
        bool ok = true;
        for (const Lin& g : pr.guards) {
          std::optional<Farkas> f = farkas(cur, slotsLin(g, {t}));
          if (!f) { ok = false; break; }
          gc.push_back(*f);
        }
        if (!ok) continue;
        std::vector<PExp> slots{t};
        std::vector<std::size_t> cells;
        for (const auto& [a2, o2] : pr.elems) {
          PExp i2 = t;
          i2.c += o2;
          std::optional<std::size_t> k = cellOf(a2, i2);
          if (!k) { ok = false; break; }
          cells.push_back(*k);
          slots.push_back(PExp{unitVec(*k), 0});
        }
        if (!ok) continue;
        const Lin fact = slotsLin(pr.fact, slots);
        if (std::find(cur.begin(), cur.end(), fact) != cur.end()) continue;
        Node n;
        n.kind = Node::ArrFact;
        n.arr = pi;
        n.a = t;
        n.cells = cells;
        n.preCerts = gc;
        Assn post = cur;
        post.push_back(fact);
        n.post = post;
        Annot piece{mk(n), post};
        if (acc) {
          Node sq;
          sq.kind = Node::Seq;
          sq.mid = acc->post;
          sq.c1 = acc->node;
          sq.c2 = piece.node;
          acc = Annot{mk(sq), post};
        } else {
          acc = piece;
        }
        cur = post;
      }
    }
    return acc;
  }

  NodeP weaken(const Assn& pre, const Assn& post, NodeP c) {
    Node n;
    n.kind = Node::Weaken;
    n.pre = pre;
    n.post = post;
    n.c1 = std::move(c);
    return mk(n);
  }

  std::optional<Annot> run(const NodeP& c, const Assn& P) {
    if (quots && arrays && arrays->hasQuot() && c->kind != Node::Seq && c->kind != Node::Ite && c->kind != Node::Frame)
      return runQuots(c, P);
    return run1(c, P);
  }
  std::optional<Annot> run1(const NodeP& c, const Assn& P) {
    const Node& n = *c;
    switch (n.kind) {
      case Node::Skip: return Annot{c, P};
      case Node::Assume: {
        Assn Q = P;
        for (const PExp& g : n.gs) Q.push_back(toLin(g));
        return Annot{c, Q};
      }
      case Node::Assign:
        // what holds after `x := a`: the facts of `P` about the old `x` (renamed `z`), `x = a(z)`,
        // `z` eliminated; the checker's rule asks for `Q[a/x]` before, which `P` entails
        return assignAnnot(c, P, n.x, n.a);
      case Node::Read: {
        // with the cell of the element (an index without `x`): an assignment of the cell, then the
        // properties of the arrays there; else an unknown value
        if (std::optional<std::size_t> k = cellOf(n.arr, n.a); k && coeff(n.a.sv, n.x) == 0) {
          Annot r = assignAnnot(c, P, n.x, PExp{unitVec(*k), 0});
          if (std::optional<Annot> f = arrFacts(n.arr, n.a, r.post)) {
            Node sq;
            sq.kind = Node::Seq;
            sq.mid = r.post;
            sq.c1 = r.node;
            sq.c2 = f->node;
            return Annot{mk(sq), f->post};
          }
          return r;
        }
        const Assn Q = dedupe(eliminatePlain(forgetCells(P, n.x), n.x));
        return Annot{weaken(Q, Q, c), Q};
      }
      case Node::Havoc: {
        const Assn Q = dedupe(eliminatePlain(forgetCells(P, n.x), n.x));
        return Annot{weaken(Q, Q, c), Q};
      }
      case Node::HavocC: {
        const Assn P0 = dedupe(eliminatePlain(forgetCells(P, n.x), n.x));
        Assn Q = P0;
        for (const PExp& g : n.gs) Q.push_back(toLin(g));
        return Annot{weaken(P0, Q, c), Q};
      }
      case Node::Seq: {
        auto a = run(n.c1, P);
        if (!a) return std::nullopt;
        auto b = run(n.c2, a->post);
        if (!b) return std::nullopt;
        Node s;
        s.kind = Node::Seq;
        s.mid = a->post;
        s.c1 = a->node;
        s.c2 = b->node;
        return Annot{mk(s), b->post};
      }
      case Node::Ite: {
        Assn p1 = P, p2 = P;
        p1.insert(p1.begin(), toLin(n.a));
        p2.insert(p2.begin(), negLin(n.a));
        const bool f1 = feasible(p1), f2 = feasible(p2);
        auto branch = [&](const NodeP& b, const Assn& p, bool live) -> std::optional<Annot> {
          if (!live) {
            Node d;
            d.kind = Node::Dead;
            d.c1 = b;
            return Annot{mk(d), Assn{Lin{{}, {}, 1}}};
          }
          return run(b, p);
        };
        auto a = branch(n.c1, p1, f1), b = branch(n.c2, p2, f2);
        if (!a || !b) return std::nullopt;
        Assn Q;
        if (!f1) Q = b->post;
        else if (!f2) Q = a->post;
        else {
          for (const Assn* side : {&a->post, &b->post})
            for (const Lin& e : *side)
              if (farkas(a->post, e) && farkas(b->post, e)) Q.push_back(e);
          // a fact of one side that the other does not keep, at the largest value of its linear part
          // after the other, as the joins at the graph's nodes (`n >= 1` after `n = x` with `x >= 1`
          // or `n = 8`: neither side has it as a fact); of the variables that a branch writes
          static const bool noJoin = std::getenv("CROSSCHECK_NO_IF_CANDIDATES") != nullptr;
          std::size_t added = 0;
          constexpr std::size_t kFacts = 24;  // (as `kJoinFacts`)
          for (const auto& [side, other] : {std::pair(&a->post, &b->post), std::pair(&b->post, &a->post)})
            for (const Lin& e : *side) {
              if (noJoin || added >= kFacts) break;
              if (std::find(P.begin(), P.end(), e) != P.end() || farkas(*other, e)) continue;
              Lin w = e;
              w.c = 0;
              const std::optional<std::int64_t> m = supLin(*other, w);
              if (!m) continue;
              w.c = -std::max(-e.c, *m);
              if (std::find(Q.begin(), Q.end(), w) == Q.end() && farkas(a->post, w) && farkas(b->post, w)) Q.push_back(w), ++added;
            }
        }
        Q = dedupe(Q);
        Node s = n;
        s.c1 = f1 ? weaken(p1, a->post, a->node) : a->node;
        s.c2 = f2 ? weaken(p2, b->post, b->node) : b->node;
        return Annot{mk(s), Q};
      }
      case Node::Frame: {
        // after it: what the body leaves about the other variables, then what was known about the
        // variables put back alone (Lean `frameOf`, `keptOf`, in this order)
        auto a = run(n.c1, P);
        if (!a) return std::nullopt;
        auto touches = [&](const Lin& e) {
          for (std::size_t x : n.keep)
            if (coeff(e.sv, x) != 0) return true;
          return false;
        };
        auto onlyIn = [&](const Lin& e) {
          for (std::size_t x = 0; x < e.sv.size(); ++x)
            if (e.sv[x] != 0 && !std::binary_search(n.keep.begin(), n.keep.end(), x)) return false;
          return true;
        };
        Assn after;
        for (const Lin& e : a->post)
          if (!touches(e)) after.push_back(e);
        for (const Lin& e : P)
          if (onlyIn(e)) after.push_back(e);
        Node fr = n;
        fr.mid = a->post;
        fr.c1 = a->node;
        return Annot{mk(fr), after};
      }
      case Node::Call: {
        if (n.f >= contracts.size() || !contracts[n.f]) return why = "a call of a function without a summary", std::nullopt;
        Assn Q;
        Assn P1 = P;
        for (std::size_t x : contracts[n.f]->mods) P1 = forgetCells(P1, x);
        for (const Lin& e : P1) {
          bool keep = true;
          for (std::size_t x : contracts[n.f]->mods) keep = keep && coeff(e.sv, x) == 0;
          if (keep) Q.push_back(e);
        }
        return Annot{c, Q};
      }
      default:
        why = "a statement that graph certificates do not take yet";
        return std::nullopt;
    }
  }
};

// --- The certificate --------------------------------------------------------------------------

constexpr std::size_t kCandidates = 64;
constexpr std::size_t kNestShapes = 60;   ///< products of summed loop counts (`nestShapes`)
constexpr std::size_t kLoopTermsFit = 8;  ///< loop terms the linear search takes (`kTerms` in PotSynth.cpp)
constexpr std::size_t kPairCands = 6;     ///< pairs of variables of a loop set to constants before it
constexpr std::size_t kStepTerms = 6;     ///< terms of a loop's tests before one of its steps
constexpr std::size_t kEntryTerms = 4;    ///< terms of a loop's tests at its entry
constexpr std::size_t kGeoTerms = 2;      ///< terms of a loop's tests under a geometric step
constexpr std::size_t kSizeTriples = 80;  ///< size products of three factors (retry with size terms)
constexpr std::size_t kSizeFactors = 12;  ///< factors of the size products (retry with size terms)
constexpr std::size_t kElimTerms = 8;     ///< sums of tests and differences of assignments of loops
constexpr int kJoinRounds = 2;            ///< rounds of joins (candidates from the facts after each edge)
constexpr std::size_t kJoinFacts = 24;    ///< join candidates added to a copy per round
constexpr std::size_t kSplits = 6;  ///< predicates tried for the copies of a loop, one at a time
constexpr std::size_t kRefinePreds = 4;   ///< predicates of the refinement for precision, in all
constexpr std::size_t kRefineNodes = 64;  ///< nodes copied by the refinement for precision, in all

/// A bound as text (debugging): `x3` a program variable, `g0` a logical one
std::string boundText(const Pot& p, std::uint64_t scale) {
  auto lin = [](const Lin& e) {
    std::string s;
    auto add = [&](std::int64_t c, const std::string& v) {
      if (c == 0) return;
      s += (s.empty() ? c < 0 ? "-" : "" : c < 0 ? " - " : " + ");
      const std::string a = std::to_string(c < 0 ? -static_cast<__int128>(c) > INT64_MAX ? INT64_MAX : -c : c);
      s += v.empty() ? a : a == "1" ? v : a + " " + v;
    };
    for (std::size_t i = 0; i < e.sv.size(); ++i) add(e.sv[i], "x" + std::to_string(i));
    for (std::size_t i = 0; i < e.lv.size(); ++i) add(e.lv[i], "g" + std::to_string(i));
    add(e.c, "");
    return "(" + (s.empty() ? "0" : s) + ")";
  };
  std::string s = std::to_string(p.k);
  for (const Lin& e : p.es) s += " + " + lin(e);
  for (const auto& [q, ls] : p.po) {
    s += " + " + std::to_string(q);
    for (const Lin& e : ls) {
      if (e.fn != Lin::Max) s += (e.fn == Lin::Log ? "log" : "pow") + std::to_string(e.base);
      s += lin(e);
      for (const Lin& f : e.alts) s += "|" + lin(f);
    }
  }
  for (const LgTermC& t : p.lg) s += " + " + std::to_string(t.q) + " log" + std::to_string(t.base) + "(" + lin(t.e) + "/" + lin(t.d) + ")";
  return scale == 1 ? s : "[" + s + "] / " + std::to_string(scale);
}

/// The variables a command may write: none if it may write any (a call without a summary)
std::optional<std::set<std::size_t>> writesOf(const Node& n, const std::vector<std::optional<CallSummary>>& contracts) {
  std::set<std::size_t> w;
  std::function<bool(const Node&)> go = [&](const Node& c) -> bool {
    switch (c.kind) {
      case Node::Skip: case Node::Assume: case Node::ArrFact: case Node::QuotFact: return true;
      case Node::Assign: case Node::Havoc: case Node::HavocC: case Node::Read: w.insert(c.x); return true;
      case Node::Seq: case Node::Ite: return (!c.c1 || go(*c.c1)) && (!c.c2 || go(*c.c2));
      case Node::Call:
        if (c.f >= contracts.size() || !contracts[c.f]) return false;
        w.insert(contracts[c.f]->mods.begin(), contracts[c.f]->mods.end());
        return true;
      case Node::Frame: {  // what the body writes, but the variables put back (Lean `PCmd.writes`)
        std::set<std::size_t> inner;
        std::swap(inner, w);
        if (!c.c1 || !go(*c.c1)) return false;
        for (std::size_t x : c.keep) w.erase(x);
        w.insert(inner.begin(), inner.end());
        return true;
      }
      default: return false;
    }
  };
  if (!go(n)) return std::nullopt;
  return w;
}

/// The least integer `k` with `p |- e <= k` (`e` over program and logical variables); none if
/// `e` has no largest value under `p`.
std::optional<std::int64_t> supLin(const Assn& p, const Lin& e) {
  std::size_t n = e.sv.size();
  for (const Lin& c : p) n = std::max(n, c.sv.size());
  auto flat = [&](const Lin& l) {
    Vec v = l.sv;
    v.resize(n, 0);
    v.insert(v.end(), l.lv.begin(), l.lv.end());
    return v;
  };
  Assn q;
  for (const Lin& c : p) q.push_back(Lin{flat(c), {}, c.c});
  return upperBound(q, PExp{flat(e), e.c});
}

}  // namespace

constexpr std::size_t kMaxNodes = 40;   ///< the largest graph searched for maxima of loop terms
constexpr std::size_t kMaxForms = 4;    ///< the loop terms whose maxima, two by two, are tried
constexpr std::size_t kLogFactors = 4;  ///< the logarithms, and the loop terms, whose products are tried
constexpr std::size_t kGapFactors = 8;
constexpr std::size_t kQuotNodes = 40;  ///< the largest graph given logarithms of quotients


namespace {
// the steps inside sequences: off in the first search (`gSeqSteps`), and whether they give a pair
// of variables that the relational candidates did not have (`gSeqPairs`), for the retry
thread_local bool gSeqSteps = false, gSeqPairs = false;
// the size terms (`y + c G`, below): in the last retry only (`gSizeTerms`), when there are any (`gHasSize`)
thread_local bool gSizeTerms = false, gHasSize = false;
// the last attempt with size terms: the relational candidates take no room from the others; set when
// the cap left candidates out
thread_local bool gMoreCands = false, gCandsCut = false;
// quotients (`stride`, below): in the retry for loops that step by a variable amount only (`gStride`),
// when there is one (`gHasStride`)
thread_local bool gStride = false, gHasStride = false;
// The loops taken alone (`loopAlone` in `graphCertificateOnce`): those for which a potential was found,
// by their nodes, and whether an attempt on the whole graph of this function has failed, or found one.
thread_local std::set<std::set<std::size_t>> gLoopsOk;
thread_local bool gFailedOnce = false, gFoundOnce = false;
thread_local bool gLate = false;  ///< the attempt with `LateTermsScope`
// (the only such loops step by a constant)
thread_local bool gConstStride = false;
constexpr std::size_t kStrideCells = 14;  ///< the quotients of a function
// the retry of nests of three loops or more with the large product programs (`WideScope`): in it
// (`gDeep`), and when there is such a nest (`gHasDeep`)
thread_local bool gDeep = false, gHasDeep = false;
thread_local bool gFourDeep = false;     ///< whether the function has a nest of four loops or more
thread_local bool gMoreNest = false;     ///< the retry `gDeep` with products of four factors and more counts
// whether the graph searched last has a loop
thread_local bool gHasLoop = false;
/// Of all the linear programs of such a retry: iterations times nonzeros (`WideScope`; TPDB
/// nested_loop needs 1.36e11, the others at most 2.9e10).
constexpr double kWideWork = 1.5e11;
/// the same for a deep nest already bounded loop by loop
constexpr double kWideWorkLoopwise = 1e10;
/// Of the function being certified: whether a cycle that may repeat for ever was found (`mayRepeatForever`)
/// at its first attempt: 0 not looked for yet, 1 yes, 2 none.
thread_local int gForever = 0;
/// The attempt that found the last certificate reached its bound (`reachesBound`): the others are not made.
thread_local bool gBest = false;
/// Of the certificates found with the lowest number, the one whose formula is lowest inside the input ranges. Kept
/// apart: the refinements go on from the certificate they would have, so that a tie does not change their path.
thread_local std::optional<GraphCertResult> gTied;
/// A gap this small ends the search too: units, and the part of the bound (`1 / kGapShare`).
constexpr std::uint64_t kGapUnits = 0, kGapShare = std::uint64_t(1) << 62;
thread_local bool gProbe = false;  ///< only that question: `mayRunForever`
/// of the retry of deep nests without the inputs' ranges: `textbook_ex3` needs 3.1e9; at `kWideWork` others
/// ran for minutes for little (`nested_loop` 360 s for 3%, `nestedLoop` 529 s for nothing)
constexpr double kFreeDeepWork = 1e10;
/// of the retry of nests of four loops with more products (`gMoreNest`; `textbook_ex3` needs 1.7e10)
constexpr double kMoreNestWork = 4e10;
constexpr std::uint64_t kPartUnits = 201600;  ///< the divisor of the parts in these retries
}  // namespace

namespace {
thread_local std::vector<Lin> gMeasures;  ///< `LoopMeasuresScope`
}
LoopMeasuresScope::LoopMeasuresScope(std::vector<Lin> measures) { gMeasures = std::move(measures); }
LoopMeasuresScope::~LoopMeasuresScope() { gMeasures.clear(); }

std::optional<GraphCertResult> graphCertificateOnce(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                    const std::vector<std::optional<CallSummary>>& contracts,
                                                    std::string* why, const ArraysC* arrays, const RecCtxC* rec);

static std::optional<GraphCertResult> graphCertificateSearch(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                             const std::vector<std::optional<CallSummary>>& contracts,
                                                             std::string* why, const ArraysC* arrays, const RecCtxC* rec,
                                                             bool firstOnly = false);

namespace {
/// Whether `e <= 0` only gives one variable a constant limit of 2 or more (an input's range; the signs
/// and the equality of a parameter with its logical variable are kept).
bool isRangeFact(const Lin& e) {
  std::size_t n = 0;
  for (const auto* v : {&e.sv, &e.lv})
    for (const std::int64_t q : *v) n += q != 0;
  return n == 1 && (e.c > 1 || e.c < -1);
}

/// The certificate `q`, found from a precondition whose facts all follow from `pre`, as a certificate
/// from `pre`: every leaf of the entry's tree is a weakening (Lean `leafOk`), whose premises are proved
/// from `pre` instead, and the number is that of `q`'s bound under `pre`. None if some part has no proof
/// (or `q` has arrays, whose facts these proofs would need).
std::optional<GraphCertResult> underPrecondition(GraphCertResult q, const Assn& pre) {
  if (q.arrays) return std::nullopt;
  const auto nb = numericBound(pre, q.cert.bound);
  if (!nb) return std::nullopt;
  // a divisor `d`: the number `N` with `bound <= d N`, the slack added to the bound
  const std::uint64_t d = q.cert.scale, N = nb->first / d + (nb->first % d != 0);
  if (N > (std::uint64_t(1) << 62) / d) return std::nullopt;
  const std::uint64_t more = d * N - nb->first;
  q.cert.bound.k += more;
  q.numeric = numericBound(pre, q.cert.bound);
  if (!q.numeric || q.numeric->first != d * N) return std::nullopt;
  q.numeric->first = N;
  std::function<std::shared_ptr<const GTreeC>(const std::shared_ptr<const GTreeC>&)> again =
      [&](const std::shared_ptr<const GTreeC>& t) -> std::shared_ptr<const GTreeC> {
    if (!t) return nullptr;
    auto u = std::make_shared<GTreeC>(*t);
    if (t->kind == GTreeC::Split) {
      u->t = again(t->t);
      u->f = again(t->f);
      return u->t && u->f ? u : nullptr;
    }
    if (!t->cert || t->cert->kind != PNode::Weaken) return nullptr;
    PNode n = *t->cert;
    std::optional<std::vector<Farkas>> ps = farkasAll(pre, n.pre);
    if (!ps) return nullptr;
    // the comparison's proof as it is, when it is one of polynomials (a search among the products of
    // the ranges too may take hours: TPDB `jama_ex6`), else a new one
    std::optional<QCert> c;
    if (n.cert.poly)
      if (auto t2 = withPremises(n.cert.poly, q.cert.pre, pre, more)) c = n.cert, c->poly = t2;
    if (!c) c = potLeCert(pre, 0, n.pot, q.cert.bound);
    if (!c) return nullptr;
    n.certsPre = std::move(*ps);
    n.cert = std::move(*c);
    u->cert = std::make_shared<const PNode>(std::move(n));
    return u;
  };
  q.cert.entry = again(q.cert.entry);
  if (!q.cert.entry) return std::nullopt;
  q.cert.pre = pre;
  return q;
}
}  // namespace

bool mayRunForever(const std::string& jsource, const Assn& pre, const Assn& hints,
                   const std::vector<std::optional<CallSummary>>& contracts) {
  struct Probe { Probe() { gProbe = true; } ~Probe() { gProbe = false; } } probe;
  std::string why;
  graphCertificate(jsource, pre, hints, contracts, &why);
  return gForever == 1;
}

std::optional<GraphCertResult> graphCertificate(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                const std::vector<std::optional<CallSummary>>& contracts,
                                                std::string* why, const ArraysC* arrays,
                                                const RecCtxC* rec) {
  gForever = 0;
  gLoopsOk.clear();
  gFailedOnce = gFoundOnce = false;
  loopwiseReset();
  if (gProbe) return graphCertificateOnce(jsource, pre, hints, contracts, why, arrays, rec);
  gHasStride = gConstStride = gHasDeep = gFourDeep = gHasLoop = false;
  const std::clock_t start = std::clock();
  // (debugging: only the retries below)
  const char* onlyS = std::getenv("CROSSCHECK_STRIDE_ONLY");
  const char* onlyD = std::getenv("CROSSCHECK_DEEP_ONLY");
  std::optional<GraphCertResult> r;
  if (onlyS || onlyD) gHasStride = onlyS != nullptr, gHasDeep = onlyD != nullptr;
  else r = graphCertificateSearch(jsource, pre, hints, contracts, why, arrays, rec);
  if (r && gBest) return r;  // its bound is reached by a run: nothing lower to look for
  auto lowerThan = [](const GraphCertResult& q, const std::optional<GraphCertResult>& r0) {
    if (!r0) return true;
    // (the same number: the lower formula inside the input ranges, test `decompose`)
    if (r0->numeric && q.numeric)
      return q.numeric->first < r0->numeric->first ||
             (q.numeric->first == r0->numeric->first && lowerWithin(r0->cert, q.cert));
    bool strict = false;
    for (const long double v : {10.0L, 100.0L, 1000.0L}) {
      const std::optional<long double> a = potAt(r0->cert.bound, v), b = potAt(q.cert.bound, v);
      if (!a || !b) return false;
      const long double x = *a / static_cast<long double>(r0->cert.scale), y = *b / static_cast<long double>(q.cert.scale);
      if (y > x) return false;
      strict = strict || y < x;
    }
    return strict;
  };
  // The inputs' ranges mislead the search (it minimizes one number, and the constant limits offer
  // cheaper-looking terms than the inputs): again without them, the number then proved under them.
  // Kept when lower; only the first attempt when there is a certificate already (the later ones, for
  // functions without any, are long).
  Assn weaker;
  for (const Lin& e : pre)
    if (!isRangeFact(e)) weaker.push_back(e);
  const bool rangeFree = !rec && (!arrays || arrays->empty()) && weaker.size() < pre.size() && !std::getenv("CROSSCHECK_NO_RANGE_FREE");
  if (rangeFree && !onlyS && !onlyD && gHasLoop) {
    {
      const std::clock_t t0 = std::clock();
      const bool stride = gHasStride, constant = gConstStride, deep = gHasDeep;
      std::string whyF;
      std::optional<GraphCertResult> q = graphCertificateSearch(jsource, weaker, hints, contracts, &whyF, arrays, rec, r.has_value());
      gHasStride = stride, gConstStride = constant, gHasDeep = deep;
      if (q) {
        q = underPrecondition(std::move(*q), pre);
        if (!q) whyF = "no number under the ranges";
      }
      const bool lower = q && lowerThan(*q, r);
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[graph] without the ranges: %s (%llu against %llu); %.0f s CPU (the search before: %.0f s)\n",
                     !q ? whyF.c_str() : lower ? "kept" : "not lower", q ? (unsigned long long)q->numeric->first : 0ull,
                     r && r->numeric ? (unsigned long long)r->numeric->first : 0ull,
                     static_cast<double>(std::clock() - t0) / CLOCKS_PER_SEC, static_cast<double>(t0 - start) / CLOCKS_PER_SEC);
      if (lower) r = std::move(q);
    }
  }
  // nothing found: once more with terms that the searches above do not offer (`LateTermsScope`), the first
  // attempt only
  if (!r && !rec && gHasLoop && !onlyS && !onlyD && !std::getenv("CROSSCHECK_NO_LATE_TERMS")) {
    const std::clock_t t0 = std::clock();
    const bool stride = gHasStride, constant = gConstStride, deep = gHasDeep, four = gFourDeep;
    std::string whyL;
    {
      const LateTermsScope terms;
      RefitCacheScope refitCache;
      gLate = true;
      r = graphCertificateOnce(jsource, pre, hints, contracts, &whyL, arrays, rec);
      gLate = false;
    }
    gHasStride = stride, gConstStride = constant, gHasDeep = deep, gFourDeep = four;
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] with terms over every assigned variable: %s; %.0f s CPU (the search before: %.0f s)\n",
                   r ? "found" : whyL.c_str(), static_cast<double>(std::clock() - t0) / CLOCKS_PER_SEC,
                   static_cast<double>(t0 - start) / CLOCKS_PER_SEC);
  }
  auto retryUnder = [&](bool& mode, const char* name, const Assn& from, double limit) {
    std::string whyS;
    std::optional<GraphCertResult> q;
    double spent = 0;
    const std::clock_t t0 = std::clock();
    {
      RefitCacheScope refitCache;
      LargeNestScope large;
      const char* ww = std::getenv("CROSSCHECK_WIDE_WORK");
      const double work = ww ? std::atof(ww) : limit;
      WideScope wide(work);
      mode = true;
      q = graphCertificateOnce(jsource, from, hints, contracts, &whyS, arrays, nullptr);
      mode = false;
      spent = work - gWideWork;
    }
    if (q && &from != &pre) {
      q = underPrecondition(std::move(*q), pre);
      if (!q) whyS = "no number under the ranges";
    }
    const bool lower = q && lowerThan(*q, r);
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] %s: %s; work %.3g, %.0f s CPU (the search before: %.0f s)\n", name,
                   !q ? whyS.c_str() : lower ? "kept" : "not lower", spent,
                   static_cast<double>(std::clock() - t0) / CLOCKS_PER_SEC, static_cast<double>(t0 - start) / CLOCKS_PER_SEC);
    if (lower) r = std::move(q);
  };
  // a loop that steps by a variable amount (`for (i = m; i <= n; i += level)`): again with the
  // quotients `floor(e / d)` that count its iterations (Lean `Cell.den`), kept when lower
  if (gHasStride && !rec && !std::getenv("CROSSCHECK_NO_STRIDE")) retryUnder(gStride, "with quotients", pre, kWideWork);
  // a nest of three loops or more: again part by part with the products of summed loop counts
  // (`nestShapes`) in large programs, kept when lower
  if (gHasDeep && (!gHasStride || gConstStride) && !rec && !std::getenv("CROSSCHECK_NO_DEEP_NEST")) {
    retryUnder(gDeep, "deep nest", pre, r && loopwiseFound() ? kWideWorkLoopwise : kWideWork);
    // without the inputs' ranges too, for the same reason as above (TPDB `textbook_ex3`, `2 m^4` where
    // the ranges gave `4 m^4`); not the quotients, which `underPrecondition` refuses
    if (rangeFree) retryUnder(gDeep, "deep nest, without the ranges", weaker, kFreeDeepWork);
    // a nest of four loops or more: again with products of four factors and the inner counts carried out
    // to the loops around (`textbook_ex3`: `2 m^4` to `2/3 m^4`); not in the retries above, whose programs
    // they make too large (`ludcmp_test` 4,192,683 to 4,817,458, `nested_loop` lost)
    // (only to lower a bound found: TPDB NO_04, whose innermost loop never ends, spent 657 s here)
    if (gFourDeep && r) {
      gMoreNest = true;
      retryUnder(gDeep, "deep nest, more products", rangeFree ? weaker : pre, kMoreNestWork);
      gMoreNest = false;
    }
  }
  return r;
}

static std::optional<GraphCertResult> graphCertificateSearch(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                             const std::vector<std::optional<CallSummary>>& contracts,
                                                             std::string* why, const ArraysC* arrays,
                                                             const RecCtxC* rec, bool firstOnly) {
  // first with the candidates of the edges of one command; when that finds no certificate and the
  // steps inside sequences give new relational candidates, the whole search again with them; then,
  // when there are size terms, again with them
  RefitCacheScope refitCache;  // the refinements often build and solve the same program again
  gSeqSteps = false;
  gSeqPairs = false;
  gHasSize = false;
  // debugging (`CROSSCHECK_SIZE_ONLY=1`, `=2` with the steps inside sequences): only the last
  // attempt, with the size terms
  if (const char* d = std::getenv("CROSSCHECK_SIZE_ONLY"); d && *d) {
    gSeqSteps = *d == '2';
    gSizeTerms = true;
    std::optional<GraphCertResult> r;
    {
      gMoreCands = std::getenv("CROSSCHECK_MORE_CANDS") != nullptr;
      LargeNestScope large(gMoreCands);
      r = graphCertificateOnce(jsource, pre, hints, contracts, why, arrays, rec);
    }
    gSizeTerms = gSeqSteps = gMoreCands = false;
    if (const char* e = std::getenv("CROSSCHECK_GRAPH_DEBUG"); e && *e == '1')
      std::fprintf(stderr, "[graph] only with the size terms: %s\n", r ? "found" : why ? why->c_str() : "");
    return r;
  }
  std::optional<GraphCertResult> r = graphCertificateOnce(jsource, pre, hints, contracts, why, arrays, rec);
  if (r || firstOnly) return r;
  const bool seqPairs = gSeqPairs;
  if (seqPairs) {
    gSeqSteps = true;
    std::string why2;
    r = graphCertificateOnce(jsource, pre, hints, contracts, &why2, arrays, rec);
    gSeqSteps = false;
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] again with the steps inside sequences: %s\n", r ? "found" : why2.c_str());
    if (r) return r;
  }
  if (!gHasSize) return r;
  gSeqSteps = seqPairs;
  gSizeTerms = true;
  gCandsCut = false;
  std::string why3;
  {
    LargeNestScope large;  // the size products in large programs
    r = graphCertificateOnce(jsource, pre, hints, contracts, &why3, arrays, rec);
  }
  gSizeTerms = gSeqSteps = false;
  if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
    std::fprintf(stderr, "[graph] again with the size terms: %s\n", r ? "found" : why3.c_str());
  // last, when the cap left candidate invariants out: with all of them, and larger programs by flows
  if (r || !gCandsCut) return r;
  gSeqSteps = seqPairs;
  gSizeTerms = gMoreCands = true;
  {
    LargeNestScope large(true);
    r = graphCertificateOnce(jsource, pre, hints, contracts, &why3, arrays, rec);
  }
  gSizeTerms = gSeqSteps = gMoreCands = false;
  if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
    std::fprintf(stderr, "[graph] again with more candidate invariants: %s\n", r ? "found" : why3.c_str());
  return r;
}

static std::optional<GraphCertResult> graphCertificateBody(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                    const std::vector<std::optional<CallSummary>>& contracts,
                                                    std::string* why, const ArraysC* arrays,
                                                    const RecCtxC* rec);

std::optional<GraphCertResult> graphCertificateOnce(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                    const std::vector<std::optional<CallSummary>>& contracts,
                                                    std::string* why, const ArraysC* arrays,
                                                    const RecCtxC* rec) {
  gTied.reset();
  std::optional<GraphCertResult> r = graphCertificateBody(jsource, pre, hints, contracts, why, arrays, rec);
  if (r && r->numeric && gTied && gTied->numeric->first == r->numeric->first && lowerWithin(r->cert, gTied->cert))
    r = std::move(gTied);
  gTied.reset();
  return r;
}

static std::optional<GraphCertResult> graphCertificateBody(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                    const std::vector<std::optional<CallSummary>>& contracts,
                                                    std::string* why, const ArraysC* arrays,
                                                    const RecCtxC* rec) {
  gBest = false;
  if (arrays && arrays->empty()) arrays = nullptr;
  const std::uint64_t stops0 = searchClockStops();  // (the refinement's costlier attempts need none)
  // while it runs, substitutions and eliminations follow the cells (`cert::ArraysScope`), and the
  // potentials' search reads the arrays (`synthesizeSegments`)
  std::shared_ptr<ArraysC> own;  // the arrays with the quotients (`gStride`)
  std::optional<ArraysScope> arraysScope;
  arraysScope.emplace(arrays);
  auto fail = [&](const std::string& w) -> std::optional<GraphCertResult> {
    if (why) *why = w;
    return std::nullopt;
  };
  JReader rd{jsource};
  const J src = rd.value();
  if (!rd.ok || src.t != J::Obj || !src.get("body")) return fail("internal: the source is not readable");
  Parse ps;
  JStmtP body = ps.jstmt(*src.get("body"));
  if (!ps.ok) return fail("internal: the source is not mini-C");
  GBuild gb;
  gDivs.clear();
  if (!buildG(gb, body.get(), 0, 1, 3, 3, 2)) return fail(gb.why.empty() ? "the source is outside the fragment" : gb.why);
  // logarithmic terms: twice what is divided by a constant, before and after (`n = n / 10`: `t = n`,
  // then `10 n <= t`; twice, so that the last division, of 1 to 0, frees a unit: `log2(2 t) >= 1`),
  // a few (the checker compares logarithmic terms by position: one per variable)
  std::vector<LogQuot> logTerms;  // numerators and denominators
  // the same in the base of the divisor or factor, when it is no power of two (`n = n / 10`: base 10,
  // where base 2 counts each division as one by 8), for a search of their own
  std::vector<LogQuot> baseLogs;
  auto addBaseLog = [&](const Lin& e, const Lin& d, std::int64_t base) {
    if (base < 3 || base > (std::int64_t(1) << 20) || (base & (base - 1)) == 0) return;
    const LogQuot l{e, d, base};
    if (baseLogs.size() < 4 && std::find(baseLogs.begin(), baseLogs.end(), l) == baseLogs.end()) baseLogs.push_back(l);
  };
  for (const auto& [x, t, c] : gDivs)
    for (std::size_t v : {x, t}) {
      const LogQuot l{Lin{vsmul(2, unitVec(v)), {}, 0}, Lin{{}, {}, 1}};
      if (logTerms.size() < 4 && std::find(logTerms.begin(), logTerms.end(), l) == logTerms.end()) logTerms.push_back(l);
      addBaseLog(Lin{vsmul(c, unitVec(v)), {}, 0}, Lin{{}, {}, 1}, c);
    }
  const std::size_t E = gb.es.size(), N = gb.next;
  // the checker's number of the edge made `i`-th
  auto edgeNo = [&](std::size_t i) { return E - 1 - i; };

  std::vector<std::vector<std::size_t>> out(N);
  for (std::size_t i = 0; i < E; ++i) out[gb.es[i].src].push_back(i);
  // the nodes reached from the entry
  std::vector<bool> reached(N, false);
  {
    std::vector<std::size_t> stack{0};
    reached[0] = true;
    while (!stack.empty()) {
      const std::size_t u = stack.back();
      stack.pop_back();
      for (std::size_t i : out[u])
        if (!reached[gb.es[i].dst]) reached[gb.es[i].dst] = true, stack.push_back(gb.es[i].dst);
    }
  }
  // The nodes from which a run can go on for ever whatever the data: a test of an unknown value goes the
  // way that stays (`chooseT`, `chooseF`), every other test stays both ways. `i < p->n` around loops
  // that end by themselves, where `p->n` is any value at each test (TACLeBench cjpeg_transupp, h264_dec).
  // The greatest such set; only if every cycle in it costs something.
  std::vector<bool> endless(N, true);
  {
    auto isChoice = [](const GEdgeC& e) {
      const Node& c = *e.cmd;
      return c.kind == Node::Seq && c.c1->kind == Node::Havoc && c.c1->x == kChoiceVar && c.c2->kind == Node::Assume;
    };
    std::function<bool(const Node&, bool)> blocks = [&](const Node& c, bool top) {  // an assumption that is no test
      if (c.kind == Node::Assume) return !top && !c.gs.empty();
      return (c.c1 && blocks(*c.c1, false)) || (c.c2 && blocks(*c.c2, false));
    };
    std::function<std::uint64_t(const Node&)> costs = [&](const Node& c) -> std::uint64_t {
      return c.w + (c.c1 ? costs(*c.c1) : 0) + (c.c2 ? costs(*c.c2) : 0);
    };
    for (std::size_t u = 0; u < N; ++u) endless[u] = u != 1 && u != 2 && u != 3 && reached[u] && !out[u].empty();
    for (bool more = true; more;) {
      more = false;
      for (std::size_t u = 0; u < N; ++u) {
        if (!endless[u]) continue;
        bool all = true, one = false;
        for (std::size_t i : out[u]) {
          const bool in = endless[gb.es[i].dst] && (isChoice(gb.es[i]) || !blocks(*gb.es[i].cmd, true));
          all = all && in;
          one = one || (in && isChoice(gb.es[i]));
        }
        if (!all && !one) endless[u] = false, more = true;
      }
    }
    // a cycle of cost 0 inside: nothing is claimed
    std::vector<int> mark(N, 0);
    std::function<bool(std::size_t)> free = [&](std::size_t u) {
      mark[u] = 1;
      for (std::size_t i : out[u]) {
        const std::size_t v = gb.es[i].dst;
        if (!endless[v] || costs(*gb.es[i].cmd) > 0) continue;
        if (mark[v] == 1 || (mark[v] == 0 && free(v))) return true;
      }
      mark[u] = 2;
      return false;
    };
    for (std::size_t u = 0; u < N; ++u)
      if (endless[u] && mark[u] == 0 && free(u)) {
        endless.assign(N, false);
        break;
      }
  }
  // the edges into each node from nodes reached
  std::vector<std::size_t> indeg(N, 0);
  for (const GEdgeC& e : gb.es)
    if (reached[e.src]) ++indeg[e.dst];
  // the strongly connected components of the graph (Tarjan), for the loops
  std::vector<std::size_t> scc(N, 0), sccSize;
  {
    std::vector<long> idx(N, -1), low(N, 0);
    std::vector<bool> on(N, false);
    std::vector<std::size_t> st;
    long counter = 0;
    std::function<void(std::size_t)> visit = [&](std::size_t u) {
      idx[u] = low[u] = counter++;
      st.push_back(u);
      on[u] = true;
      for (std::size_t i : out[u]) {
        const std::size_t v = gb.es[i].dst;
        if (idx[v] < 0) visit(v), low[u] = std::min(low[u], low[v]);
        else if (on[v]) low[u] = std::min(low[u], idx[v]);
      }
      if (low[u] == idx[u]) {
        std::size_t n = 0;
        for (;;) {
          const std::size_t v = st.back();
          st.pop_back();
          on[v] = false;
          scc[v] = sccSize.size();
          ++n;
          if (v == u) break;
        }
        sccSize.push_back(n);
      }
    };
    for (std::size_t u = 0; u < N; ++u)
      if (idx[u] < 0) visit(u);
  }
  // the loops around each edge (0: none), by nesting: the components of the graph, then those of
  // each component without its head (the node entered from outside), and so on (Bourdoncle)
  std::vector<int> edgeDepth(gb.es.size(), 0);
  for (const std::size_t n : sccSize) gHasLoop = gHasLoop || n > 1;
  std::vector<int> edgeLoop(gb.es.size(), -1);  // the innermost loop of each edge (index in `loopNodes`)
  std::vector<std::vector<bool>> loopNodes;     // the nodes of each loop, its head included
  {
    std::function<void(const std::vector<bool>&, int)> nest = [&](const std::vector<bool>& in, int level) {
      std::vector<long> idx(N, -1), low(N, 0);
      std::vector<bool> on(N, false);
      std::vector<std::size_t> st;
      std::vector<std::vector<std::size_t>> comps;
      long counter = 0;
      std::function<void(std::size_t)> visit = [&](std::size_t u) {
        idx[u] = low[u] = counter++;
        st.push_back(u);
        on[u] = true;
        for (std::size_t i : out[u]) {
          const std::size_t v = gb.es[i].dst;
          if (!in[v]) continue;
          if (idx[v] < 0) visit(v), low[u] = std::min(low[u], low[v]);
          else if (on[v]) low[u] = std::min(low[u], idx[v]);
        }
        if (low[u] == idx[u]) {
          comps.emplace_back();
          for (;;) {
            const std::size_t v = st.back();
            st.pop_back();
            on[v] = false;
            comps.back().push_back(v);
            if (v == u) break;
          }
        }
      };
      for (std::size_t u = 0; u < N; ++u)
        if (in[u] && idx[u] < 0) visit(u);
      for (const std::vector<std::size_t>& c : comps) {
        std::vector<bool> inC(N, false);
        for (std::size_t v : c) inC[v] = true;
        bool cycle = c.size() > 1;
        for (std::size_t i = 0; i < gb.es.size(); ++i)
          if (inC[gb.es[i].src] && inC[gb.es[i].dst] && reached[gb.es[i].src]) {
            cycle = true;
            edgeDepth[i] = level + 1;
            edgeLoop[i] = static_cast<int>(loopNodes.size());
          }
        loopNodes.push_back(inC);
        if (!cycle || c.size() < 2) continue;
        std::size_t head = c.front();
        bool found = false;
        for (std::size_t i = 0; i < gb.es.size() && !found; ++i)
          if (!inC[gb.es[i].src] && inC[gb.es[i].dst] && reached[gb.es[i].src]) head = gb.es[i].dst, found = true;
        inC[head] = false;
        nest(inC, level + 1);
      }
    };
    std::vector<bool> all(N);
    for (std::size_t u = 0; u < N; ++u) all[u] = reached[u];
    nest(all, 0);
  }

  // fresh variables above every variable of the program
  std::size_t top = std::max<std::size_t>(topVar(pre), topVar(hints));
  for (const GEdgeC& e : gb.es) varsOf(*e.cmd, top);
  if (arrays)
    for (const CellC& k : arrays->cells) top = std::max(top, k.code + 1);
  // Loops that step by a variable amount (`gStride`): a test `g <= 0` of a loop whose assignment
  // `x = a` raises `g` by `d`, not a constant, leaves `floor((d - g) / d)` iterations (`i <= n`,
  // `i += level`: `floor((n - i + level) / level)`); a quotient cell for it, and for what it was before
  // each assignment that reaches it (`i = m`, `m = 1`, `level = 2 max`: what each round of the
  // loops around it costs), as long as its variables have a value that is used there. When no loop
  // steps so, the loops that step by a constant of 2 or more (`i < 100`, `i += 2`: 50 iterations,
  // where `101 - i` counts 50.5), when they start at a constant from which the division is not exact.
  std::vector<std::size_t> strideCells;  // the quotients, but those just after a step of a loop
  std::vector<int> strideLoops;          // the loops that step so (index in `loopNodes`)
  {
    std::function<void(const NodeP&, std::vector<const Node*>&)> parts = [&](const NodeP& n, std::vector<const Node*>& o) {
      if (!n) return;
      if (n->kind == Node::Seq) parts(n->c1, o), parts(n->c2, o);
      else o.push_back(n.get());
    };
    auto trim = [](PExp e) {
      while (!e.sv.empty() && e.sv.back() == 0) e.sv.pop_back();
      return e;
    };
    auto substE = [&](const PExp& e, std::size_t x, const PExp& a) {
      const std::int64_t k = coeff(e.sv, x);
      return trim(PExp{vadd(e.sv, vsmul(k, vadd(a.sv, vsmul(-1, unitVec(x))))), e.c + k * a.c});
    };
    struct Q { PExp e, d; int depth; bool stepped; std::size_t code; };
    std::vector<Q> qs, qc;
    std::vector<int> constLoops;
    for (std::size_t i = 0; i < E; ++i) {
      if (edgeLoop[i] < 0 || !reached[gb.es[i].src]) continue;
      std::vector<const Node*> ps;
      parts(gb.es[i].cmd, ps);
      for (const Node* a : ps) {
        if (a->kind != Node::Assign) continue;
        for (std::size_t t = 0; t < E; ++t) {
          if (edgeLoop[t] != edgeLoop[i] || gb.es[t].cmd->kind != Node::Assume || !reached[gb.es[t].src]) continue;
          for (const PExp& g : gb.es[t].cmd->gs) {
            if (coeff(g.sv, a->x) == 0) continue;
            const PExp ga = substE(g, a->x, a->a);
            const PExp d = trim(PExp{vadd(ga.sv, vsmul(-1, g.sv)), ga.c - g.c});  // the step of `g`
            if (d.sv.empty()) {
              if (d.c < 2 || coeff(a->a.sv, a->x) != 1) continue;
              const PExp e{vsmul(-1, g.sv), d.c - g.c};
              bool inexact = false;
              for (std::size_t w = 0; w < E && !inexact; ++w) {
                if (!reached[gb.es[w].src]) continue;
                std::vector<const Node*> starts;
                parts(gb.es[w].cmd, starts);
                for (const Node* b : starts) {
                  if (b->kind != Node::Assign || b->x != a->x || std::any_of(b->a.sv.begin(), b->a.sv.end(), [](std::int64_t v) { return v != 0; })) continue;
                  const PExp at = substE(e, a->x, b->a);
                  inexact = inexact || (at.sv.empty() && at.c > d.c && at.c % d.c != 0);
                }
              }
              if (!inexact) continue;
              const PExp t = trim(e);
              if (std::none_of(qc.begin(), qc.end(), [&](const Q& q) { return q.e.sv == t.sv && q.e.c == t.c && q.d.c == d.c; }))
                qc.push_back(Q{t, d, 0, false, 0});
              if (std::find(constLoops.begin(), constLoops.end(), edgeLoop[i]) == constLoops.end()) constLoops.push_back(edgeLoop[i]);
              continue;
            }
            if (coeff(d.sv, a->x) != 0) continue;
            // (the step the same in every iteration: not `j -= m; m >>= 1`)
            bool fixed = true;
            for (std::size_t w = 0; w < E && fixed; ++w) {
              const std::vector<bool>& in = loopNodes[static_cast<std::size_t>(edgeLoop[i])];
              if (!in[gb.es[w].src] || !in[gb.es[w].dst] || !reached[gb.es[w].src]) continue;
              const std::optional<std::set<std::size_t>> ws = writesOf(*gb.es[w].cmd, contracts);
              for (std::size_t v = 0; v < d.sv.size() && fixed; ++v) fixed = d.sv[v] == 0 || (ws && !ws->count(v));
            }
            if (!fixed) continue;
            const PExp e = trim(PExp{vadd(d.sv, vsmul(-1, g.sv)), d.c - g.c});
            if (std::none_of(qs.begin(), qs.end(), [&](const Q& q) { return q.e.sv == e.sv && q.e.c == e.c && q.d.sv == d.sv && q.d.c == d.c; }))
              qs.push_back(Q{e, d, 0, false, 0});
            if (std::find(strideLoops.begin(), strideLoops.end(), edgeLoop[i]) == strideLoops.end()) strideLoops.push_back(edgeLoop[i]);
          }
        }
      }
    }
    if (qs.empty() && !qc.empty()) qs = std::move(qc), strideLoops = std::move(constLoops), gConstStride = true;
    if (!qs.empty()) gHasStride = true;
    if (gStride && !qs.empty()) {
      // the variables used later, at each node (their value matters there)
      std::vector<std::set<std::size_t>> live(N);
      auto back = [&](const Node& n, std::set<std::size_t>& L) {
        if (n.kind == Node::Assign || n.kind == Node::Havoc || n.kind == Node::HavocC || n.kind == Node::Read) L.erase(n.x);
        auto use = [&](const PExp& e) {
          for (std::size_t k = 0; k < e.sv.size(); ++k)
            if (e.sv[k] != 0) L.insert(k);
        };
        if (n.kind != Node::Havoc && n.kind != Node::HavocC) use(n.a);
        for (const PExp& e : n.gs) use(e);
        for (const PExp& e : n.inst) use(e);
      };
      for (bool more = true; more;) {
        more = false;
        for (std::size_t i = 0; i < E; ++i) {
          std::set<std::size_t> L = live[gb.es[i].dst];
          std::vector<const Node*> ps;
          parts(gb.es[i].cmd, ps);
          for (auto it = ps.rbegin(); it != ps.rend(); ++it) back(**it, L);
          for (std::size_t x : L) more = live[gb.es[i].src].insert(x).second || more;
        }
      }
      for (std::size_t k = 0; k < qs.size() && qs.size() < kStrideCells; ++k) {
        if (qs[k].depth >= 3 || qs[k].stepped) continue;
        for (std::size_t i = 0; i < E && qs.size() < kStrideCells; ++i) {
          if (!reached[gb.es[i].src]) continue;
          std::set<std::size_t> L = live[gb.es[i].dst];
          std::vector<const Node*> ps;
          parts(gb.es[i].cmd, ps);
          for (auto it = ps.rbegin(); it != ps.rend(); ++it) {
            const Node& a = **it;
            const Q q = qs[k];
            bool all = a.kind == Node::Assign && (coeff(q.e.sv, a.x) != 0 || coeff(q.d.sv, a.x) != 0);
            for (const PExp* e : {&q.e, &q.d})
              for (std::size_t v = 0; v < e->sv.size() && all; ++v) all = e->sv[v] == 0 || L.count(v);
            if (all) {
              const PExp e = substE(q.e, a.x, a.a), d = substE(q.d, a.x, a.a);
              const bool step = coeff(a.a.sv, a.x) != 0;
              auto it2 = std::find_if(qs.begin(), qs.end(), [&](const Q& p) { return p.e.sv == e.sv && p.e.c == e.c && p.d.sv == d.sv && p.d.c == d.c; });
              if (it2 != qs.end()) it2->stepped = it2->stepped && step;
              else qs.push_back(Q{e, d, q.depth + 1, step, 0});
            }
            back(a, L);
          }
        }
      }
      own = std::make_shared<ArraysC>(arrays ? *arrays : ArraysC{});
      for (Q& q : qs) {
        q.code = top++;
        own->cells.push_back(CellC{q.code, kQuotArr, q.e, q.d});
        if (!q.stepped) strideCells.push_back(q.code);
        if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && (*d == '1' || *d == '2'))
          std::fprintf(stderr, "[graph] quotient x%zu = %s / %s%s\n", q.code, linString(toLin(q.e), {}).c_str(),
                       linString(toLin(q.d), {}).c_str(), q.stepped ? " (after a step)" : "");
      }
      arrays = own.get();
      arraysScope.reset();
      arraysScope.emplace(arrays);
    }
  }
  // an edge that leaves a loop around its source (loops with a cycle: those that some edge is in)
  auto leavesLoop = [&](const GEdgeC& e) {
    std::set<int> loops(edgeLoop.begin(), edgeLoop.end());
    for (int L : loops)
      if (L >= 0 && loopNodes[static_cast<std::size_t>(L)][e.src] && !loopNodes[static_cast<std::size_t>(L)][e.dst]) return true;
    return false;
  };
  if (gStride && !own) return fail("no loop that steps by a variable amount");
  Annotator an{contracts, top + 1, {}, arrays};

  // the candidate rules read the graph step by step: an edge whose command is a sequence (the
  // declarations and assignments before a loop) gives one step per assignment or test, with the
  // edge's ends (`int c = 0, k;` sets `c` to a constant as a separate `c = 0` would). The first
  // search has the candidates of the edges of one command (`plainSteps`), the retry of
  // `graphCertificate` all steps (`gSeqSteps`).
  // `ifAssigns`: the assignments in the branches of a conditional that is one step (`x = c ? a : b`).
  std::vector<GEdgeC> plainSteps, allSteps, ifAssigns;
  {
    std::function<void(const GEdgeC&, const NodeP&, bool)> inIf = [&](const GEdgeC& e, const NodeP& n, bool in) {
      if (!n) return;
      if (n->kind == Node::Seq || n->kind == Node::Ite || n->kind == Node::IteEq)
        inIf(e, n->c1, in || n->kind != Node::Seq), inIf(e, n->c2, in || n->kind != Node::Seq);
      else if (in && n->kind == Node::Assign)
        ifAssigns.push_back(GEdgeC{e.src, e.dst, n});
    };
    for (const GEdgeC& e : gb.es) inIf(e, e.cmd, false);
    std::function<void(const GEdgeC&, const NodeP&)> flat = [&](const GEdgeC& e, const NodeP& n) {
      if (!n) return;
      if (n->kind == Node::Seq) flat(e, n->c1), flat(e, n->c2);
      else allSteps.push_back(GEdgeC{e.src, e.dst, n});
    };
    for (const GEdgeC& e : gb.es) {
      if (e.cmd && e.cmd->kind != Node::Seq) plainSteps.push_back(e);
      flat(e, e.cmd);
    }
  }
  Assn cands, pairC;
  auto candidates = [&](const std::vector<GEdgeC>& steps, Assn& cands, Assn& pairC) {
    // candidate invariants: the precondition, the hints, the tests and the tests weakened by one
    cands = pre;
    for (const Lin& h : hints) cands.push_back(h);
    for (const GEdgeC& e : steps)
      if (e.cmd->kind == Node::Assume)
        for (const PExp& g : e.cmd->gs) {
          cands.push_back(toLin(g));
          cands.push_back(Lin{g.sv, {}, g.c - 1});
        }
    // and a variable set to a constant `k`: never below or above `k`, or `k` give or take one (a
    // variable that only grows, or moves between two values, after `x = k`)
    for (const GEdgeC& e : steps)
      if (e.cmd->kind == Node::Assign &&
          std::all_of(e.cmd->a.sv.begin(), e.cmd->a.sv.end(), [](std::int64_t v) { return v == 0; })) {
        const std::int64_t k = e.cmd->a.c;
        Vec x(e.cmd->x + 1, 0);
        x[e.cmd->x] = 1;
        for (const std::int64_t d : {0, 1}) {
          cands.push_back(Lin{vsmul(-1, x), {}, k - d});  // k - d <= x
          cands.push_back(Lin{x, {}, -k - d});            // x <= k + d
        }
      }
    // a flag set to a constant `k` after a test `g <= 0` (on the edges just before, without
    // assignments): `g + (y - k) <= 0`, the test where the flag has that value, weakened by
    // `k - y` elsewhere (`i + is_small <= size` after `if (i + 1 < size) is_small = 1; i++`)
    {
      std::vector<std::vector<std::size_t>> inE(N);
      for (std::size_t i = 0; i < gb.es.size(); ++i) inE[gb.es[i].dst].push_back(i);
      for (const GEdgeC& e : steps) {
        if (e.cmd->kind != Node::Assign ||
            !std::all_of(e.cmd->a.sv.begin(), e.cmd->a.sv.end(), [](std::int64_t v) { return v == 0; }))
          continue;
        const std::size_t y = e.cmd->x;
        std::size_t u = e.src;
        for (int step = 0; step < 4 && inE[u].size() == 1; ++step) {
          const GEdgeC& p = gb.es[inE[u].front()];
          if (p.cmd->kind != Node::Assume) break;
          for (const PExp& g : p.cmd->gs) {
            if (coeff(g.sv, y) != 0) continue;
            Vec v = g.sv;
            if (v.size() <= y) v.resize(y + 1, 0);
            v[y] += 1;
            cands.push_back(Lin{v, {}, g.c - e.cmd->a.c});
            cands.push_back(Lin{v, {}, g.c - e.cmd->a.c - 1});  // weakened by one, as the tests
          }
          u = p.src;
        }
      }
      // a test `g <= 0` just before an assignment `x = x + e` (`e` free of `x`), after it:
      // `g[x := x - e] <= 0` (`b <= a` after `a = a + b` below `a >= 0`)
      for (const GEdgeC& e : steps) {
        if (e.cmd->kind != Node::Assign || coeff(e.cmd->a.sv, e.cmd->x) != 1) continue;
        const std::size_t x = e.cmd->x;
        Vec ev = e.cmd->a.sv;  // e = a - x
        ev[x] = 0;
        if (std::all_of(ev.begin(), ev.end(), [](std::int64_t v) { return v == 0; })) continue;  // a constant step
        std::size_t u = e.src;
        for (int step = 0; step < 4 && inE[u].size() == 1; ++step) {
          const GEdgeC& p = gb.es[inE[u].front()];
          if (p.cmd->kind != Node::Assume) break;
          for (const PExp& g : p.cmd->gs) {
            const std::int64_t cx = coeff(g.sv, x);
            if (cx == 0) continue;
            Vec v(std::max(g.sv.size(), ev.size()), 0);
            for (std::size_t k = 0; k < v.size(); ++k) v[k] = coeff(g.sv, k) - cx * coeff(ev, k);
            cands.push_back(Lin{v, {}, g.c - cx * e.cmd->a.c});
          }
          u = p.src;
        }
      }
      // the precondition's facts carried through such an assignment (`n <= n0` gives `n + j + 1 <= n0`
      // after `n = n - j - 1`: the rank of a recursive call in the loop falls)
      for (const GEdgeC& e : steps) {
        if (e.cmd->kind != Node::Assign || coeff(e.cmd->a.sv, e.cmd->x) != 1) continue;
        const std::size_t x = e.cmd->x;
        Vec ev = e.cmd->a.sv;
        ev[x] = 0;
        if (std::all_of(ev.begin(), ev.end(), [](std::int64_t v) { return v == 0; })) continue;
        for (const Lin& f : pre) {
          const std::int64_t cx = coeff(f.sv, x);
          if (cx == 0) continue;
          Vec v(std::max(f.sv.size(), ev.size()), 0);
          for (std::size_t k = 0; k < v.size(); ++k) v[k] = coeff(f.sv, k) - cx * coeff(ev, k);
          cands.push_back(Lin{v, f.lv, f.c - cx * e.cmd->a.c});
        }
      }
    }
    // the equality of each assignment `x = a` (kept where neither side changed since: `l = 2 i`
    // until the join after `max = l` or `max = i`, where `max >= i` is found)
    std::vector<Lin> assignEqs;
    for (const GEdgeC& e : steps)
      if (e.cmd->kind == Node::Assign && coeff(e.cmd->a.sv, e.cmd->x) == 0 &&
          std::any_of(e.cmd->a.sv.begin(), e.cmd->a.sv.end(), [](std::int64_t v) { return v != 0; })) {
        Vec x(e.cmd->x + 1, 0);
        x[e.cmd->x] = 1;
        const Lin d{vadd(x, vsmul(-1, e.cmd->a.sv)), {}, -e.cmd->a.c};  // x - a
        cands.push_back(d);
        cands.push_back(Lin{vsmul(-1, d.sv), {}, -d.c});
        assignEqs.push_back(d);
      }
    // such an equality carried through a later assignment `x = x + e` of one of its variables, as
    // the precondition's facts are (`n = 0` after `j = n - 1; n = n - j - 1`: the loop's last round)
    for (const GEdgeC& e : steps) {
      if (e.cmd->kind != Node::Assign || coeff(e.cmd->a.sv, e.cmd->x) != 1) continue;
      const std::size_t x = e.cmd->x;
      Vec ev = e.cmd->a.sv;
      ev[x] = 0;
      if (std::all_of(ev.begin(), ev.end(), [](std::int64_t v) { return v == 0; })) continue;
      for (const Lin& f : assignEqs) {
        const std::int64_t cx = coeff(f.sv, x);
        if (cx == 0) continue;
        Vec v(std::max(f.sv.size(), ev.size()), 0);
        for (std::size_t k = 0; k < v.size(); ++k) v[k] = coeff(f.sv, k) - cx * coeff(ev, k);
        cands.push_back(Lin{v, {}, f.c - cx * e.cmd->a.c});
        cands.push_back(Lin{vsmul(-1, v), {}, -(f.c - cx * e.cmd->a.c)});
      }
    }
    // two variables that a loop writes and that are set to constants `k`, `l` before it: their sum
    // and difference at `k + l` and `k - l`, give or take one (`y - z >= 99` after `y = 100`,
    // `z = 1`, when the loop exchanges what each one loses: `y -= z; z = -z`)
    pairC.clear();  // kept first under the cap
    {
      std::map<std::size_t, std::set<std::size_t>> loopWrites;  // loop -> variables written in it
      for (const GEdgeC& e : steps)
        if (e.cmd->kind == Node::Assign && sccSize[scc[e.src]] > 1 && scc[e.src] == scc[e.dst])
          loopWrites[scc[e.src]].insert(e.cmd->x);
      std::map<std::size_t, std::set<std::int64_t>> consts;  // variable -> constants set outside the loops writing it
      for (const GEdgeC& e : steps)
        if (e.cmd->kind == Node::Assign &&
            std::all_of(e.cmd->a.sv.begin(), e.cmd->a.sv.end(), [](std::int64_t v) { return v == 0; }))
          consts[e.cmd->x].insert(e.cmd->a.c);
      std::size_t added = 0;
      for (const auto& [c, xs] : loopWrites)
        for (std::size_t x : xs)
          for (std::size_t y : xs) {
            if (y <= x || !consts.count(x) || !consts.count(y) || consts[x].size() != 1 || consts[y].size() != 1) continue;
            if (x == kChoiceVar || y == kChoiceVar || x == kCostVar || y == kCostVar || added >= kPairCands) continue;
            const std::int64_t k = *consts[x].begin(), l = *consts[y].begin();
            Vec v(std::max(x, y) + 1, 0);
            for (const std::int64_t sy : {1, -1}) {  // x + sy y at k + sy l
              v[x] = 1;
              v[y] = sy;
              const std::int64_t m = k + sy * l;
              for (const std::int64_t d : {0, 1}) {
                pairC.push_back(Lin{vsmul(-1, v), {}, m - d});  // m - d <= x + sy y
                pairC.push_back(Lin{v, {}, -m - d});            // x + sy y <= m + d
              }
            }
            ++added;
            if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2')
              std::fprintf(stderr, "[inv] pair x%zu = %lld, x%zu = %lld before loop %zu\n", x, (long long)k, y, (long long)l, c);
          }
      // carried forward through the loops' assignments `x = s x + e`, `s` = 1 or -1 (the fact at each
      // point of the body: `y - z >= 99` gives `y >= 99` after `y -= z`), a few rounds
      if (added > 0)
        for (int round = 0; round < 3; ++round) {
          const std::size_t end = pairC.size();
          for (const GEdgeC& e : steps) {
            if (e.cmd->kind != Node::Assign || sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
            const std::size_t x = e.cmd->x;
            const std::int64_t sx = coeff(e.cmd->a.sv, x);
            if (sx != 1 && sx != -1) continue;
            Vec rest = e.cmd->a.sv;  // e
            if (rest.size() > x) rest[x] = 0;
            for (std::size_t i = 0; i < end; ++i) {
              const Lin f = pairC[i];
              const std::int64_t cx = coeff(f.sv, x);
              if (cx == 0) continue;
              // x_old = s x - s e: f becomes cx s x + (f without x) - cx s e
              Vec v = f.sv;
              v[x] = 0;
              v = vadd(v, vsmul(-cx * sx, rest));
              if (v.size() <= x) v.resize(x + 1, 0);
              v[x] += cx * sx;
              // octagonal facts only (+-x +-y), or the variants multiply
              std::size_t nz = 0;
              bool unit = true;
              for (std::int64_t q : v) nz += q != 0, unit = unit && std::abs(q) <= 1;
              if (unit && nz >= 1 && nz <= 2) pairC.push_back(Lin{v, f.lv, f.c - cx * sx * e.cmd->a.c});
            }
          }
          pairC = dedupe(pairC);
          if (pairC.size() == end || pairC.size() > kCandidates / 2) break;
        }
    }
    // carried through copies `y = x + c` (a few rounds): `x >= k` proposes `y >= k + c`
    for (int round = 0; round < 3; ++round) {
      const std::size_t before = cands.size();
      for (const GEdgeC& e : steps) {
        if (e.cmd->kind != Node::Assign) continue;
        const Vec& a = e.cmd->a.sv;
        std::size_t src = 0, n = 0;
        for (std::size_t i = 0; i < a.size(); ++i)
          if (a[i] != 0) src = i, ++n;
        if (n != 1 || a[src] != 1 || src == e.cmd->x) continue;
        for (std::size_t i = 0; i < before; ++i) {
          const Lin& c = cands[i];
          std::size_t m = 0;
          for (std::int64_t v : c.sv) m += v != 0;
          bool lvz = std::all_of(c.lv.begin(), c.lv.end(), [](std::int64_t v) { return v == 0; });
          if (m != 1 || !lvz || coeff(c.sv, src) == 0 || std::abs(coeff(c.sv, src)) != 1) continue;
          const std::int64_t s = coeff(c.sv, src);  // s x + c0 <= 0
          Vec y(e.cmd->x + 1, 0);
          y[e.cmd->x] = s;
          cands.push_back(Lin{y, {}, c.c - s * e.cmd->a.c});  // s (y - c) + c0 <= 0
        }
      }
      cands = dedupe(cands);
      if (cands.size() == before) break;
    }
    // a variable assigned in a branch, never above or never below that value: both branches may keep
    // one of them (`n <= x` after `n = x < 8 ? x : 8`); and as it is after a later `y = y + e`
    // (`0 <= x` after `x -= n`). Last: under the cap they take no room from the others.
    static const bool noIf = std::getenv("CROSSCHECK_NO_IF_CANDIDATES") != nullptr;
    for (const GEdgeC& e : ifAssigns) {
      if (noIf || coeff(e.cmd->a.sv, e.cmd->x) != 0) continue;
      Vec x(e.cmd->x + 1, 0);
      x[e.cmd->x] = 1;
      const Lin d{vadd(x, vsmul(-1, e.cmd->a.sv)), {}, -e.cmd->a.c};  // x - a
      cands.push_back(d);
      cands.push_back(Lin{vsmul(-1, d.sv), {}, -d.c});
      for (const GEdgeC& l : steps) {
        if (l.cmd->kind != Node::Assign || coeff(l.cmd->a.sv, l.cmd->x) != 1) continue;
        const std::int64_t c = coeff(d.sv, l.cmd->x);
        Vec ev = l.cmd->a.sv;
        ev[l.cmd->x] = 0;
        if (c == 0 || std::all_of(ev.begin(), ev.end(), [](std::int64_t v) { return v == 0; })) continue;
        const Lin f{vadd(d.sv, vsmul(-c, ev)), {}, d.c - c * l.cmd->a.c};
        cands.push_back(f);
        cands.push_back(Lin{vsmul(-1, f.sv), {}, -f.c});
      }
    }
    cands = dedupe(cands);
  };
  candidates(gSeqSteps ? allSteps : plainSteps, cands, pairC);
  if (!gSeqSteps && allSteps.size() != plainSteps.size()) {
    Assn c2, p2;
    candidates(allSteps, c2, p2);
    for (const Lin& e : p2)
      if (std::find(pairC.begin(), pairC.end(), e) == pairC.end()) gSeqPairs = true;
  }
  // never the variables of tests the fragment does not model, nor of costs
  cands.erase(std::remove_if(cands.begin(), cands.end(),
                             [](const Lin& e) { return coeff(e.sv, kChoiceVar) != 0 || coeff(e.sv, kCostVar) != 0; }),
              cands.end());
  // the cap on the candidates other than the precondition's facts (with option `symbolic` the
  // precondition alone defines a dozen logical variables, which would fill it)
  // two lists: without the pairs, and with them first (tried only when the first fails: they
  // take room under the cap that other functions' invariants need)
  Assn candsPairs;
  bool retryPairs = false, pairsUseless = false;
  std::map<std::size_t, Assn> firstInv;  // node -> invariant of the first attempt without copies
  std::map<std::size_t, Assn> lastInv;   // the same of the last one (with the pairs too)
  {
    auto capped = [&](const Assn& first) {
      Assn own;
      for (const Lin& e : first)
        if (std::find(pre.begin(), pre.end(), e) == pre.end() && own.size() < kCandidates / 2) own.push_back(e);
      const std::size_t nFirst = own.size();
      for (const Lin& e : cands)
        if (std::find(pre.begin(), pre.end(), e) == pre.end() && std::find(own.begin(), own.end(), e) == own.end())
          own.push_back(e);
      // (in the last retry, the relational candidates take no room from the others: in
      // analyse_other 32 of them left out the guard `l < natp` of its last nest)
      const std::size_t cap = kCandidates + (gMoreCands ? nFirst : 0);
      if (own.size() > cap) own.resize(cap), gCandsCut = true;
      Assn all = dedupe(pre);
      for (const Lin& e : own) all.push_back(e);
      return all;
    };
    if (!pairC.empty()) candsPairs = capped(pairC);
    // in the retry with size terms, the relational candidates in the full search too (first under
    // the cap): the polynomial search needs `naid <= j` as much as the terms `naid + (nr - j)`
    cands = capped(gSizeTerms ? pairC : Assn{});
  }
  if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2') {
    std::string t;
    for (const Lin& e : cands) t += linString(e, {}) + " <= 0; ";
    std::fprintf(stderr, "[inv] candidates: %s\n", t.c_str());
    for (const GEdgeC& e : gb.es)
      if (e.cmd->kind == Node::Assign)
        std::fprintf(stderr, "[inv] edge %zu -> %zu: x%zu := %s\n", e.src, e.dst, e.cmd->x, linString(Lin{e.cmd->a.sv, {}, e.cmd->a.c}, {}).c_str());
  }
  const Lin falseLin{{}, {}, 1};
  // candidate terms of the potentials: what is left of each test inside a loop (`1 - g`, at least 1
  // where `g <= 0` holds), and of the other tests
  std::vector<Lin> loopTerms, testTerms, constTerms, elimTerms;
  std::vector<Lin> fallTerms;     // loop terms tried by the refinement for precision only
  std::vector<int> fallDepths;
  bool withFall = false;          // (`attempt` adds them)
  std::vector<int> loopDepths;  // the loops around the loop of each of `loopTerms`
  std::vector<Lin> exitTerms;   // those of tests that leave an inner loop (for the search by parts)
  std::vector<Lin> guardTerms;  // those of loop guards: the test whose other branch leaves the loop
  std::vector<Lin> guardsFirst;  // `loopTerms` with the guards first, when they do not all fit
  std::vector<int> guardsFirstDepths;
  {
    std::vector<int> outDepth(N, 0), minDepth(N, 1 << 30);
    for (std::size_t i = 0; i < gb.es.size(); ++i) {
      outDepth[gb.es[i].src] = std::max(outDepth[gb.es[i].src], edgeDepth[i]);
      minDepth[gb.es[i].src] = std::min(minDepth[gb.es[i].src], edgeDepth[i]);
    }
    for (std::size_t i = 0; i < gb.es.size(); ++i) {
      const GEdgeC& e = gb.es[i];
      if (e.cmd->kind == Node::Assume && reached[e.src])
        for (const PExp& g : e.cmd->gs) {
          const Lin gap{vsmul(-1, g.sv), {}, 1 - g.c};
          if (sccSize[scc[e.src]] > 1 && scc[e.src] == scc[e.dst]) {
            loopTerms.push_back(gap), loopDepths.push_back(std::max(0, edgeDepth[i] - 1));
            if (edgeDepth[i] < outDepth[e.src]) exitTerms.push_back(gap);
            else if (minDepth[e.src] < edgeDepth[i]) guardTerms.push_back(gap);
          } else
            testTerms.push_back(gap);
        }
    }
    // more loop terms than the search takes (`kLoopTermsFit`, the linear search's 8): the same terms
    // with the loops' guards first (`k <= i` before `i != 0`), then the other tests inside loops,
    // those that leave an inner loop last, for one more refinement for precision (below), kept when
    // lower. With two nests in one loop the guards of the second were left out (`n - j + 1`,
    // `i - k + 1` behind `1 - i`, `i`, `j - n`). Not in the first search: the order of the terms also
    // picks among those with one linear part, and other bounds then changed both ways (gcov74).
    std::vector<Lin> parts;  // the loop terms' distinct linear parts
    for (const Lin& t : loopTerms)
      if (std::none_of(parts.begin(), parts.end(), [&](const Lin& q) { return q.sv == t.sv && q.lv == t.lv; }))
        parts.push_back(t);
    if (parts.size() > kLoopTermsFit) {
      std::vector<Lin> a[3];
      std::vector<int> d[3];
      for (std::size_t i = 0; i < loopTerms.size(); ++i) {
        const Lin& t = loopTerms[i];
        const bool guard = std::find(guardTerms.begin(), guardTerms.end(), t) != guardTerms.end();
        const bool stays = std::count(exitTerms.begin(), exitTerms.end(), t) < std::count(loopTerms.begin(), loopTerms.end(), t);
        const int c = guard ? 0 : stays ? 1 : 2;
        a[c].push_back(t), d[c].push_back(loopDepths[i]);
      }
      for (int c : {1, 2}) a[0].insert(a[0].end(), a[c].begin(), a[c].end()), d[0].insert(d[0].end(), d[c].begin(), d[c].end());
      if (a[0] != loopTerms) guardsFirst = std::move(a[0]), guardsFirstDepths = std::move(d[0]);
    }
  }
  // Products of summed loop counts (`NestShapesScope`): summing an inner loop's count over the
  // remaining values of an enclosing loop's counter gives a polynomial in that loop's term `t`
  // and the inner loops' counts at their entries, of degree the number of nested loops (`i < n`
  // around `j = i + 1 .. n` around `k = 0 .. i`: `t = n - i` and the counts `n - i`, `i + 1`, so
  // `t^3`, `t^2 (i + 1)`, ...). For each loop, its own terms (and each less one) to the powers
  // 0 .. D times the entry counts of a chain of loops nested in it, at most D factors in all, D the
  // depth of the nest it heads, at most 3; only in nests of at least three loops (Wegbreit 1975;
  // ABC, Blanc, Henzinger, Hottelier and Kovacs, LPAR 2010).
  std::vector<std::vector<Lin>> nestShapes;
  // For the search loop by loop (`LoopGuardsScope`): each loop's guards, less one too where the loop
  // holds another (what is left of it once a round is paid), and their values where the loop is
  // entered, carried out through the loops around it (`N - k`, then `N - i`, then `N`).
  std::vector<Lin> roundTerms;
  std::vector<int> roundDepths;  // the number of loops around the guard's own; -1: not a guard
  {
    const std::size_t NL = loopNodes.size();
    std::vector<bool> isLoop(NL, false);
    for (std::size_t i = 0; i < gb.es.size(); ++i)
      if (edgeLoop[i] >= 0) isLoop[static_cast<std::size_t>(edgeLoop[i])] = true;
    auto insideL = [&](std::size_t M, std::size_t L) {  // loop M strictly inside loop L
      if (M == L) return false;
      for (std::size_t u = 0; u < N; ++u)
        if (loopNodes[M][u] && !loopNodes[L][u]) return false;
      return true;
    };
    // a loop's own terms: its guards, the tests at a node with an edge that leaves the loop (not
    // the exit tests of its inner loops, nor other tests in its body: `if (i != 0)`)
    std::vector<std::vector<Lin>> own(NL);
    for (std::size_t i = 0; i < gb.es.size(); ++i) {
      const GEdgeC& e = gb.es[i];
      if (edgeLoop[i] < 0 || e.cmd->kind != Node::Assume || !reached[e.src]) continue;
      const std::size_t L0 = static_cast<std::size_t>(edgeLoop[i]);
      bool deeper = false;
      for (std::size_t M = 0; M < NL && !deeper; ++M) deeper = isLoop[M] && insideL(M, L0) && loopNodes[M][e.src];
      if (deeper) continue;
      bool leaves = false;
      for (std::size_t k = 0; k < gb.es.size() && !leaves; ++k)
        leaves = gb.es[k].src == e.src && !loopNodes[L0][gb.es[k].dst];
      if (!leaves) continue;
      for (const PExp& g : e.cmd->gs) {
        const Lin gap{vsmul(-1, g.sv), {}, 1 - g.c};
        auto& o = own[static_cast<std::size_t>(edgeLoop[i])];
        if (std::find(o.begin(), o.end(), gap) == o.end()) o.push_back(gap);
      }
    }
    // the assignments of an edge's command, in order
    std::function<void(const NodeP&, std::vector<const Node*>&)> assignsOf = [&](const NodeP& n, std::vector<const Node*>& out) {
      if (!n) return;
      if (n->kind == Node::Assign) out.push_back(n.get());
      else if (n->kind == Node::Seq) assignsOf(n->c1, out), assignsOf(n->c2, out);
    };
    std::vector<std::vector<std::size_t>> into(N);
    for (std::size_t i = 0; i < gb.es.size(); ++i) into[gb.es[i].dst].push_back(i);
    // a term before the assignments that lead into a loop (back along edges from outside it while a
    // node has one edge in, a few steps), one per edge into it
    auto before = [&](std::size_t L, const Lin& t0) {
      std::vector<Lin> r;
      for (std::size_t i = 0; i < gb.es.size(); ++i) {
        if (loopNodes[L][gb.es[i].src] || !loopNodes[L][gb.es[i].dst] || !reached[gb.es[i].src]) continue;
        Lin t = t0;
        std::size_t ei = i;
        for (int step = 0; step < 6; ++step) {
          std::vector<const Node*> as;
          assignsOf(gb.es[ei].cmd, as);
          for (auto it = as.rbegin(); it != as.rend(); ++it) t = subst(t, (*it)->x, (*it)->a);
          const std::size_t u = gb.es[ei].src;
          if (into[u].size() != 1) break;
          ei = into[u][0];
        }
        if (t.sv != t0.sv && std::find(r.begin(), r.end(), t) == r.end()) r.push_back(t);
      }
      return r;
    };
    // a loop's counts at its entry: its own terms there
    std::vector<std::vector<Lin>> entry(NL);
    for (std::size_t L = 0; L < NL; ++L) {
      if (!isLoop[L]) continue;
      for (const Lin& t0 : own[L])
        for (const Lin& t : before(L, t0))
          if (std::find(entry[L].begin(), entry[L].end(), t) == entry[L].end()) entry[L].push_back(t);
    }
    const auto& inside = insideL;
    auto addRound = [&](const Lin& t, int d) {
      if (std::find(roundTerms.begin(), roundTerms.end(), t) == roundTerms.end()) roundTerms.push_back(t), roundDepths.push_back(d);
    };
    std::vector<std::size_t> byDepth;  // outermost first
    std::vector<int> around(NL, 0);
    for (std::size_t L = 0; L < NL; ++L) {
      if (!isLoop[L]) continue;
      byDepth.push_back(L);
      for (std::size_t M = 0; M < NL; ++M) around[L] += isLoop[M] && insideL(L, M);
    }
    std::stable_sort(byDepth.begin(), byDepth.end(), [&](std::size_t x, std::size_t y) { return around[x] < around[y]; });
    for (std::size_t L : byDepth)
      for (const Lin& t : own[L]) {
        addRound(t, around[L]);
        if (std::any_of(byDepth.begin(), byDepth.end(), [&](std::size_t M) { return insideL(M, L); })) addRound(Lin{t.sv, t.lv, t.c - 1}, -1);
        std::vector<Lin> now{t};
        for (auto it = byDepth.rbegin(); it != byDepth.rend(); ++it)
          if (*it == L || insideL(L, *it)) {
            std::vector<Lin> next;
            for (const Lin& u : now) {
              const std::vector<Lin> e = before(*it, u);
              next.insert(next.end(), e.begin(), e.end());
              if (e.empty()) next.push_back(u);
            }
            for (const Lin& u : next) addRound(u, -1);
            now = std::move(next);
          }
      }
    std::function<int(std::size_t)> depthBelow = [&](std::size_t L) {
      int d = 1;
      for (std::size_t M = 0; M < NL; ++M)
        if (isLoop[M] && inside(M, L)) d = std::max(d, 1 + depthBelow(M));
      return d;
    };
    auto addShape = [&](std::vector<Lin> fs) {
      for (Lin& f : fs) {  // trailing zero coefficients dropped (as the searches write terms)
        while (!f.sv.empty() && f.sv.back() == 0) f.sv.pop_back();
        while (!f.lv.empty() && f.lv.back() == 0) f.lv.pop_back();
      }
      std::sort(fs.begin(), fs.end(), [](const Lin& a, const Lin& b) {
        return std::tie(a.sv, a.lv, a.c) < std::tie(b.sv, b.lv, b.c);
      });
      if (!fs.empty() && std::find(nestShapes.begin(), nestShapes.end(), fs) == nestShapes.end() &&
          nestShapes.size() < (gDeep && gMoreNest ? 4 * kNestShapes : kNestShapes))
        nestShapes.push_back(std::move(fs));
    };
    const bool nestOff = std::getenv("CROSSCHECK_NO_NEST") != nullptr;
    for (std::size_t L = 0; L < NL && !nestOff; ++L) {
      if (!isLoop[L] || own[L].empty()) continue;
      // nests of two loops: the products of two terms of the search cover them
      int whole = depthBelow(L);
      for (std::size_t M = 0; M < NL; ++M)
        if (isLoop[M] && inside(L, M)) whole = std::max(whole, depthBelow(M));
      if (whole < 3) continue;
      gHasDeep = true;
      gFourDeep = gFourDeep || whole >= 4;
      // at most three factors, four in the last retry of nests that deep (`gMoreNest`): deeper products make linear programs too
      // large to solve
      static const char* nd = std::getenv("CROSSCHECK_NEST_FACTORS");  // debugging
      const int D = std::min(depthBelow(L), !(gDeep && gMoreNest) ? 3 : nd ? std::atoi(nd) : 4);
      if (D < 2) {  // an innermost loop: its count alone (the searches keep only a few terms)
        for (const Lin& t : own[L]) addShape({t});
        continue;
      }
      // the entry counts along chains of loops nested in L, at most D - 1 of them
      std::vector<std::vector<Lin>> chains{{}};
      std::vector<std::size_t> path;  // the loops from L (left out) to the one walked
      std::function<void(std::size_t, std::vector<Lin>&)> walk = [&](std::size_t P, std::vector<Lin>& cur) {
        for (std::size_t M = 0; M < NL; ++M) {
          if (!isLoop[M] || !inside(M, P)) continue;
          bool direct = true;  // no loop between P and M
          for (std::size_t Q = 0; Q < NL && direct; ++Q) direct = !(isLoop[Q] && inside(M, Q) && inside(Q, P));
          if (!direct) continue;
          std::vector<Lin> counts = entry[M];
          if (gDeep && gMoreNest) {
            // the count before the loops between L and M too (`l <= k` with `k = i + 1` at the entry of
            // k's loop: `i + 1`), and again a count around it, by which it may grow (`k` up to `m`: by
            // `m - i`)
            std::vector<Lin> out = entry[M];
            for (auto q = path.rbegin(); q != path.rend(); ++q) {
              std::vector<Lin> next;
              for (const Lin& t : out)
                for (const Lin& u : before(*q, t)) next.push_back(u);
              for (const Lin& u : next)
                if (std::find(counts.begin(), counts.end(), u) == counts.end()) counts.push_back(u);
              if (!next.empty()) out = std::move(next);
            }
            for (const Lin& u : cur)
              if (std::find(counts.begin(), counts.end(), u) == counts.end()) counts.push_back(u);
          }
          path.push_back(M);
          for (const Lin& e : counts) {
            if (static_cast<int>(cur.size()) + 1 >= D) break;
            cur.push_back(e);
            chains.push_back(cur);
            walk(M, cur);
            cur.pop_back();
          }
          walk(M, cur);  // M's count left out
          path.pop_back();
        }
      };
      std::vector<Lin> cur;
      walk(L, cur);
      for (const Lin& t0 : own[L])
        for (const std::int64_t sh : {0, -1}) {
          const Lin t{t0.sv, t0.lv, t0.c + sh};
          for (const std::vector<Lin>& ch : chains)  // p = 0: a whole inner nest still to run
            for (int p = 0; p + static_cast<int>(ch.size()) <= D; ++p) {
              std::vector<Lin> fs(static_cast<std::size_t>(p), t);
              fs.insert(fs.end(), ch.begin(), ch.end());
              addShape(fs);
            }
        }
    }
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2')
      for (const auto& fs : nestShapes) {
        std::string t;
        for (const Lin& f : fs) t += "(" + linString(f, {}) + ")";
        std::fprintf(stderr, "[nest] shape %s\n", t.c_str());
      }
  }
  // and, last, what is left of each test leaving or inside a loop plus one (`2 - x` after the exit
  // test `x <= 0`: a variable doubled from 1 gains on a gap that does not shrink at 1)
  for (const GEdgeC& e : gb.es)
    if (e.cmd->kind == Node::Assume && reached[e.src] && sccSize[scc[e.src]] > 1)
      for (const PExp& g : e.cmd->gs) constTerms.push_back(Lin{vsmul(-1, g.sv), {}, 2 - g.c});
  // and what is left of each test inside a loop before a step `x = x + k` of the loop (`111 - n`
  // before `n -= 10`, from the test `n <= 100`), a few per loop
  {
    std::vector<Lin> steps;
    for (const GEdgeC& e : gb.es) {
      if (e.cmd->kind != Node::Assign || sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
      const Vec& a = e.cmd->a.sv;
      bool shift = coeff(a, e.cmd->x) == 1 && e.cmd->a.c != 0;
      for (std::size_t i = 0; i < a.size() && shift; ++i) shift = i == e.cmd->x || a[i] == 0;
      if (!shift) continue;
      for (const GEdgeC& t : gb.es) {
        if (t.cmd->kind != Node::Assume || !reached[t.src] || scc[t.src] != scc[e.src]) continue;
        for (const PExp& g : t.cmd->gs) {
          const std::int64_t cx = coeff(g.sv, e.cmd->x);
          if (cx == 0) continue;
          // gap 1 - g, with x replaced by x + k: constant 1 - g.c - cx k
          const Lin u{vsmul(-1, g.sv), {}, 1 - g.c - cx * e.cmd->a.c};
          if (std::find(steps.begin(), steps.end(), u) == steps.end() && steps.size() < kStepTerms) steps.push_back(u);
        }
      }
    }
    // and, for the refinement for precision only (`fallTerms`), a test's gap plus what the loop's
    // steps take from it in one iteration, less one, when that is 2 or more (`i - j + 1` of the test `i - j >= 1` under `j++; i--`: the gap itself loses only 1
    // in `max(0, .)` from 1 to -1)
    std::map<std::tuple<std::size_t, Vec, std::int64_t>, std::int64_t> fall;  // (component, gap) -> its change
    for (const GEdgeC& t : gb.es) {
      if (t.cmd->kind != Node::Assume || !reached[t.src] || sccSize[scc[t.src]] < 2 || scc[t.src] != scc[t.dst]) continue;
      for (const PExp& g : t.cmd->gs) {
        const Lin gap{vsmul(-1, g.sv), {}, 1 - g.c};
        const auto key = std::make_tuple(scc[t.src], gap.sv, gap.c);
        if (fall.count(key)) continue;
        std::int64_t d = 0;
        bool ok = true;
        std::set<std::size_t> seenX;
        for (const GEdgeC& e : gb.es) {
          if (!reached[e.src] || scc[e.src] != scc[t.src] || scc[e.dst] != scc[t.src]) continue;
          if (e.cmd->kind != Node::Assign) continue;
          const std::int64_t cx = coeff(g.sv, e.cmd->x);
          if (cx == 0) continue;
          const Vec& a = e.cmd->a.sv;
          bool shift = coeff(a, e.cmd->x) == 1;
          for (std::size_t i = 0; i < a.size() && shift; ++i) shift = i == e.cmd->x || a[i] == 0;
          if (!shift || !seenX.insert(e.cmd->x).second) { ok = false; break; }  // (one step per variable)
          d -= cx * e.cmd->a.c;
        }
        fall[key] = ok ? d : 0;
        if (ok && d <= -2 && fallTerms.size() < kStepTerms) {
          const Lin u{gap.sv, {}, gap.c - d - 1};
          if (std::find(fallTerms.begin(), fallTerms.end(), u) == fallTerms.end())
            fallTerms.push_back(u), fallDepths.push_back(std::max(0, edgeDepth[static_cast<std::size_t>(&t - gb.es.data())] - 1));
        }
      }
    }
    constTerms.insert(constTerms.begin(), steps.begin(), steps.end());  // before the tests plus one
    // logarithms of quotients: a loop that multiplies `x` by `m >= 2` (`x = m x + c`, `c >= 0`) under a
    // test `x <= U` gets `log2 (2^b U / x)`, `2^b <= m` the largest (`len <<= 1` up to `n - 1`:
    // `log2 ((2n - 2) / len)`, one less per iteration while `len <= n - 1`; Lean `LgTerm`)
    // (`x = m y + c` with `y = x` elsewhere in the loop: `level = max << 1; ...; max = level`)
    // the factor `m >= 2` of an assignment `= m y + c`, `c >= 0`, else 0
    auto timesOf = [&](const GEdgeC& e, std::size_t y) -> std::int64_t {
      const std::int64_t m = coeff(e.cmd->a.sv, y);
      bool only = m >= 2 && e.cmd->a.c >= 0;
      for (std::size_t i = 0; i < e.cmd->a.sv.size() && only; ++i) only = i == y || e.cmd->a.sv[i] == 0;
      return only ? m : 0;
    };
    // (graphs of at most `kQuotNodes` nodes: in a larger one the cell adds proofs to every
    // obligation of attempts that cost tens of seconds; TACLeBench `cosf` 73 s -> 125 s)
    for (const GEdgeC& e : gb.es) {
      if (N > kQuotNodes && !gStride) break;
      if (e.cmd->kind != Node::Assign || !reached[e.src] || sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
      std::size_t x = e.cmd->x;
      std::int64_t m = timesOf(e, x);
      if (m == 0) {
        // `y = m x + c`, then `x = y` in the same loop
        for (const GEdgeC& f : gb.es) {
          if (m != 0 || f.cmd->kind != Node::Assign || !reached[f.src] || scc[f.src] != scc[e.src] || f.cmd->x == e.cmd->x) continue;
          if (f.cmd->a.c != 0 || coeff(f.cmd->a.sv, e.cmd->x) != 1) continue;
          bool copy = true;
          for (std::size_t i = 0; i < f.cmd->a.sv.size() && copy; ++i) copy = i == e.cmd->x || f.cmd->a.sv[i] == 0;
          if (copy && timesOf(e, f.cmd->x) >= 2) x = f.cmd->x, m = timesOf(e, x);
        }
      }
      if (m == 0) continue;
      std::int64_t pb = 1;
      while (pb * 2 <= m && pb < (std::int64_t(1) << 20)) pb *= 2;
      for (const GEdgeC& t : gb.es) {
        if (t.cmd->kind != Node::Assume || !reached[t.src] || scc[t.src] != scc[e.src]) continue;
        for (const PExp& g : t.cmd->gs) {
          if (coeff(g.sv, x) != 1) continue;
          // `g <= 0` is `x <= U`, `U = x - g`
          const Lin U{vadd(unitVec(x), vsmul(-1, g.sv)), {}, -g.c};
          const LogQuot l{Lin{vsmul(pb, U.sv), {}, pb * U.c}, Lin{unitVec(x), {}, 0}};
          addBaseLog(Lin{vsmul(m, U.sv), {}, m * U.c}, Lin{unitVec(x), {}, 0}, m);
          if (logTerms.size() < 6 && std::find(logTerms.begin(), logTerms.end(), l) == logTerms.end()) {
            logTerms.push_back(l);
            if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
              std::fprintf(stderr, "[graph] logarithm of a quotient: %s / %s\n", linString(l.first, {}).c_str(),
                           linString(l.second, {}).c_str());
          }
        }
      }
    }
    // a value that shrinks through a test: `y = x` in a loop that tests `m x + c <= y`, `m >= 2`,
    // `c >= 0` (`while (x > 0 && 2 x <= y) { y = x; x = ...; }`): `log2 y`, at least one less per
    // iteration (TPDB ChenFlurMukhopadhyay Ex1.04, Ex1.05)
    for (const GEdgeC& e : gb.es) {
      if (N > kQuotNodes && !gStride) break;
      if (e.cmd->kind != Node::Assign || !reached[e.src] || sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
      const std::size_t y = e.cmd->x;
      std::size_t x = y, others = 0;
      for (std::size_t i = 0; i < e.cmd->a.sv.size(); ++i)
        if (e.cmd->a.sv[i] == 1 && x == y && i != y) x = i;
        else if (e.cmd->a.sv[i] != 0) ++others;
      if (x == y || others || e.cmd->a.c != 0) continue;
      for (const GEdgeC& t : gb.es) {
        if (t.cmd->kind != Node::Assume || !reached[t.src] || scc[t.src] != scc[e.src] || scc[t.dst] != scc[e.src]) continue;
        for (const PExp& g : t.cmd->gs) {
          bool halves = coeff(g.sv, y) == -1 && coeff(g.sv, x) >= 2 && g.c >= 0;
          for (std::size_t i = 0; i < g.sv.size() && halves; ++i) halves = i == x || i == y || g.sv[i] == 0;
          const LogQuot l{Lin{unitVec(y), {}, 0}, Lin{{}, {}, 1}};
          if (halves) addBaseLog(Lin{unitVec(y), {}, 0}, Lin{{}, {}, 1}, coeff(g.sv, x));
          if (!halves || logTerms.size() >= 6 || std::find(logTerms.begin(), logTerms.end(), l) != logTerms.end()) continue;
          logTerms.push_back(l);
          if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
            std::fprintf(stderr, "[graph] logarithm of a value that shrinks through a test: %s\n", linString(l.first, {}).c_str());
        }
      }
    }
  }
  // and a loop's test under a geometric step `x = a x` (a >= 2; also `x = y` after
  // `y = a x` in the loop): the costs of a loop whose body costs about `x` add up to at most
  // `a / (a - 1)` times the limit, so the potential is `a n - x` (`2 n - max` for `max` doubled
  // while `max < n`), not the gap `n - x`, which falls by too little in the last iteration
  {
    std::vector<Lin> geo;
    std::vector<int> geoDepth;
    // the factor of the step of `x` in the loop of component `c`, if it is geometric
    auto factorOf = [&](std::size_t x, std::size_t c) -> std::int64_t {
      for (const GEdgeC& e : gb.es) {
        if (e.cmd->kind != Node::Assign || e.cmd->x != x || scc[e.src] != c || scc[e.dst] != c) continue;
        const Vec& v = e.cmd->a.sv;
        std::size_t nz = 0, y = 0;
        for (std::size_t i = 0; i < v.size(); ++i)
          if (v[i] != 0) ++nz, y = i;
        if (nz != 1 || e.cmd->a.c < 0) continue;
        if (y == x && v[y] >= 2) return v[y];
        if (y != x && v[y] == 1)  // `x = y`, with `y = a x` in the loop
          for (const GEdgeC& f : gb.es) {
            if (f.cmd->kind != Node::Assign || f.cmd->x != y || scc[f.src] != c || scc[f.dst] != c) continue;
            const Vec& w = f.cmd->a.sv;
            bool only = coeff(w, x) >= 2 && f.cmd->a.c >= 0;
            for (std::size_t i = 0; i < w.size() && only; ++i) only = i == x || w[i] == 0;
            if (only) return coeff(w, x);
          }
      }
      return 0;
    };
    for (std::size_t ti = 0; ti < gb.es.size(); ++ti) {
      const GEdgeC& t = gb.es[ti];
      if (t.cmd->kind != Node::Assume || !reached[t.src] || sccSize[scc[t.src]] < 2 || scc[t.src] != scc[t.dst]) continue;
      // only for a loop with a loop inside (whose body costs about `x`): with a body of constant
      // cost the gap is the better term, and `a n - x` gives higher bounds
      bool nest = false;
      for (std::size_t k = 0; k < gb.es.size() && !nest; ++k)
        nest = scc[gb.es[k].src] == scc[t.src] && edgeDepth[k] > edgeDepth[ti];
      if (!nest) continue;
      // (with quotients, only a test that stays in its loop, not an inner loop's exit)
      if (gStride && leavesLoop(t)) continue;
      for (const PExp& g : t.cmd->gs)
        for (std::size_t x = 0; x < g.sv.size(); ++x) {
          if (g.sv[x] != 1) continue;  // `x - n <= 0`: x below a limit
          const std::int64_t a = factorOf(x, scc[t.src]);
          if (a < 2 || a > 16) continue;
          // a (1 - g) + (a - 1) x
          Vec v = vsmul(-a, g.sv);
          v[x] += a - 1;
          const Lin u{v, {}, a * (1 - g.c)};
          if (std::find(geo.begin(), geo.end(), u) == geo.end() && geo.size() < kGeoTerms)
            geo.push_back(u), geoDepth.push_back(std::max(0, edgeDepth[ti] - 1));
        }
    }
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2')
      for (const Lin& t : geo) std::fprintf(stderr, "[inv] geometric term %s\n", linString(t, {}).c_str());
    // with the loop terms (rare: loops with a geometric step), so the first search has them, and
    // first: after the others the cap of terms leaves them out when the loops are many (`fft`'s
    // nest with its reduction loop: the logarithm then pays the nest's largest round on every round)
    loopTerms.insert(loopTerms.begin(), geo.begin(), geo.end());
    loopDepths.insert(loopDepths.begin(), geoDepth.begin(), geoDepth.end());
  }
  // and, first, what is left of each test of a loop at its entry, where a variable is set to a
  // constant on the edge into it (`run` from `k < run` after `k = 0`: what an enclosing loop
  // keeps to pay for the inner loop's later run)
  {
    std::vector<std::pair<int, Lin>> entry;  // (depth of the test, term): the innermost first
    for (std::size_t ei = 0; ei < gb.es.size(); ++ei) {
      const GEdgeC& e = gb.es[ei];
      if (e.cmd->kind != Node::Assign || sccSize[scc[e.dst]] < 2 ||
          !std::all_of(e.cmd->a.sv.begin(), e.cmd->a.sv.end(), [](std::int64_t v) { return v == 0; }))
        continue;
      const std::size_t x = e.cmd->x;
      // the tests of the loops it enters (from outside) that write the variable
      for (std::size_t ti = 0; ti < gb.es.size(); ++ti) {
        const GEdgeC& t = gb.es[ti];
        if (t.cmd->kind != Node::Assume || !reached[t.src] || edgeLoop[ti] < 0) continue;
        const std::vector<bool>& in = loopNodes[static_cast<std::size_t>(edgeLoop[ti])];
        if (in[e.src] || !in[e.dst] ||
            std::none_of(gb.es.begin(), gb.es.end(), [&](const GEdgeC& w) {
              return w.cmd->kind == Node::Assign && w.cmd->x == x && in[w.src] && in[w.dst];
            }))
          continue;
        for (const PExp& g : t.cmd->gs) {
          const std::int64_t cx = coeff(g.sv, x);
          if (cx == 0) continue;
          Vec v = vsmul(-1, g.sv);
          v[x] = 0;
          if (std::all_of(v.begin(), v.end(), [](std::int64_t c) { return c == 0; })) continue;
          const Lin u{v, {}, 1 - g.c - cx * e.cmd->a.c};
          if (std::none_of(entry.begin(), entry.end(), [&](const auto& p) { return p.second == u; }))
            entry.emplace_back(edgeDepth[ti], u);
        }
      }
    }
    std::stable_sort(entry.begin(), entry.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2')
      for (const auto& [dp, t] : entry) std::fprintf(stderr, "[inv] entry term %s (depth %d)\n", linString(t, {}).c_str(), dp);
    if (entry.size() > kEntryTerms) entry.resize(kEntryTerms);
    for (std::size_t k = 0; k < entry.size(); ++k) constTerms.insert(constTerms.begin() + k, entry[k].second);
  }
  // and the sums of two tests of a loop that cancel a variable (`y - 2 oldx` from `x < y` and
  // `x > 2 oldx`, the variable `x` given any value by the body), the difference `y - e` of each
  // assignment `y = e` of a loop with `e` free of `y`, and those sums with `y` replaced by `e`
  // (`z - 2 oldx` after `y = z`): the terms of potentials that follow the loop's assignments
  {
    std::vector<Lin> elim;
    auto put = [&](Lin t) {
      std::int64_t g = 0;
      for (std::int64_t v : t.sv) g = std::gcd(g, v < 0 ? -v : v);
      if (g == 0) return;
      bool small = true;
      for (std::int64_t& v : t.sv) v /= g, small = small && (v <= 8 && v >= -8);
      t.c = t.c >= 0 ? t.c / g : -((-t.c + g - 1) / g);  // the gap rounded down stays at least 0
      if (!small || std::find(elim.begin(), elim.end(), t) != elim.end()) return;
      if (std::find(loopTerms.begin(), loopTerms.end(), t) != loopTerms.end()) return;
      if (elim.size() < kElimTerms) elim.push_back(t);
    };
    std::vector<std::pair<PExp, std::size_t>> gs;  // the loop's tests, by component
    for (const GEdgeC& e : gb.es)
      if (e.cmd->kind == Node::Assume && reached[e.src] && sccSize[scc[e.src]] > 1 && scc[e.src] == scc[e.dst])
        for (const PExp& g : e.cmd->gs) gs.emplace_back(g, scc[e.src]);
    std::vector<std::pair<Lin, std::size_t>> sums;
    for (std::size_t i = 0; i < gs.size(); ++i)
      for (std::size_t j = i + 1; j < gs.size(); ++j) {
        if (gs[i].second != gs[j].second) continue;
        const Vec& a = gs[i].first.sv;
        const Vec& b2 = gs[j].first.sv;
        for (std::size_t x = 0; x < std::max(a.size(), b2.size()); ++x) {
          const std::int64_t ca = coeff(a, x), cb = coeff(b2, x);
          if (ca == 0 || cb == 0 || (ca > 0) == (cb > 0)) continue;
          const std::int64_t l = std::lcm(ca < 0 ? -ca : ca, cb < 0 ? -cb : cb);
          const std::int64_t ma = l / (ca < 0 ? -ca : ca), mb = l / (cb < 0 ? -cb : cb);
          // the sum of what is left of the two tests, `ma (1 - g_i) + mb (1 - g_j)`
          Vec v(std::max(a.size(), b2.size()), 0);
          for (std::size_t k = 0; k < v.size(); ++k) v[k] = -(ma * coeff(a, k) + mb * coeff(b2, k));
          sums.emplace_back(Lin{v, {}, ma + mb - (ma * gs[i].first.c + mb * gs[j].first.c)}, gs[i].second);
          put(sums.back().first);
          break;
        }
      }
    for (const GEdgeC& e : gb.es) {
      if (e.cmd->kind != Node::Assign || sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
      const std::size_t y = e.cmd->x;
      if (coeff(e.cmd->a.sv, y) != 0) continue;
      Vec d(std::max(e.cmd->a.sv.size(), y + 1), 0);
      for (std::size_t k = 0; k < e.cmd->a.sv.size(); ++k) d[k] = -e.cmd->a.sv[k];
      d[y] += 1;
      put(Lin{d, {}, -e.cmd->a.c});
      for (const auto& [t, c] : sums) {
        const std::int64_t cy = coeff(t.sv, y);
        if (cy == 0 || c != scc[e.src]) continue;
        Vec v(std::max(t.sv.size(), e.cmd->a.sv.size()), 0);
        for (std::size_t k = 0; k < v.size(); ++k) v[k] = (k == y ? 0 : coeff(t.sv, k)) + cy * coeff(e.cmd->a.sv, k);
        put(Lin{v, {}, t.c + cy * e.cmd->a.c});
      }
    }
    elimTerms = elim;
  }
  // size terms: a count `y` that a loop `L` raises by at most `c` per iteration (each write of `y`
  // in `L` a step `y = y + c'`, `0 < c' <= c`, on an edge of `L` itself, not of a loop inside it)
  // reaches at most `y + c G` by `L`'s exit, `G` the gap of `L`'s guard (`G` falls by at least one per
  // iteration when its counter moves by one): `naid + (nr - j)` while `for (j = 0; j < nr; j++)
  // if (...) naid++;` runs, ahead of a later nest over `naid`. Only in the last retry of
  // `graphCertificate` (`gSizeTerms`), after the loop terms, with chosen products (below). (Loop terms with the count so replaced,
  // `naid - k + (nr - j)`, took the places of the plain terms the products need: left out.)
  {
    std::vector<Lin> sizeTerms;
    std::vector<std::pair<std::size_t, Lin>> grows;  // y, c G
    std::vector<std::vector<Lin>> guardsOf(loopNodes.size());
    std::vector<std::vector<std::pair<std::size_t, std::int64_t>>> stepsOf(loopNodes.size());
    for (std::size_t L = 0; L < loopNodes.size(); ++L) {
      std::vector<Lin>& guards = guardsOf[L];
      for (std::size_t i = 0; i < gb.es.size(); ++i) {
        const GEdgeC& e = gb.es[i];
        if (edgeLoop[i] != static_cast<int>(L) || e.cmd->kind != Node::Assume || !reached[e.src]) continue;
        bool leaves = false;
        for (const GEdgeC& f : gb.es) leaves = leaves || (f.src == e.src && !loopNodes[L][f.dst]);
        if (!leaves) continue;
        for (const PExp& g : e.cmd->gs) guards.push_back(Lin{vsmul(-1, g.sv), {}, 1 - g.c});
      }
      if (guards.size() != 1) continue;
      std::map<std::size_t, std::int64_t> step;  // y -> c (0: not a count)
      std::function<void(const Node&, bool)> go = [&](const Node& c, bool own) {
        if (c.kind == Node::Seq) { if (c.c1) go(*c.c1, own); if (c.c2) go(*c.c2, own); return; }
        if (c.kind != Node::Assign && c.kind != Node::Havoc && c.kind != Node::HavocC) return;
        std::int64_t k = 0;
        if (c.kind == Node::Assign && own && coeff(c.a.sv, c.x) == 1) {
          bool only = true;
          for (std::size_t q = 0; q < c.a.sv.size(); ++q) only = only && (q == c.x || c.a.sv[q] == 0);
          if (only && c.a.c > 0) k = c.a.c;
        }
        auto [it, fresh] = step.emplace(c.x, k);
        if (!fresh) it->second = (it->second == 0 || k == 0) ? 0 : std::max(it->second, k);
      };
      for (std::size_t i = 0; i < gb.es.size(); ++i)
        if (loopNodes[L][gb.es[i].src] && loopNodes[L][gb.es[i].dst]) go(*gb.es[i].cmd, edgeLoop[i] == static_cast<int>(L));
      for (const auto& [y, c] : step) stepsOf[L].emplace_back(y, c);
    }
    // only a count that the guard of another loop reads (a later loop over what was counted)
    for (std::size_t L = 0; L < loopNodes.size(); ++L)
      for (const auto& [y, c] : stepsOf[L]) {
        if (guardsOf[L].size() != 1) break;
        const Lin& G = guardsOf[L][0];
        if (c <= 0 || y == kChoiceVar || y == kCostVar || coeff(G.sv, y) != 0) continue;
        // (by a loop apart from `L`, after it: neither a loop nested in the counting loop, which runs
        // while the count grows, nor one around it, which runs it again)
        auto within = [&](std::size_t A, std::size_t B) {  // the nodes of loop A among those of loop B
          for (std::size_t n = 0; n < loopNodes[A].size(); ++n)
            if (loopNodes[A][n] && !(n < loopNodes[B].size() && loopNodes[B][n])) return false;
          return true;
        };
        bool read = false;
        for (std::size_t M = 0; M < loopNodes.size(); ++M)
          for (const Lin& g : guardsOf[M]) read = read || (M != L && !within(M, L) && !within(L, M) && coeff(g.sv, y) != 0);
        if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1' && read)
          for (std::size_t M = 0; M < loopNodes.size(); ++M)
            for (const Lin& g : guardsOf[M])
              if (M != L && !within(M, L) && !within(L, M) && coeff(g.sv, y) != 0)
                std::fprintf(stderr, "[graph] count x%zu of loop %zu (guard %s) read by loop %zu (guard %s)\n", y, L,
                             linString(G, {}).c_str(), M, linString(g, {}).c_str());
        if (read) grows.emplace_back(y, Lin{vsmul(c, G.sv), {}, c * G.c});
      }
    auto addSize = [&](const Lin& t) {
      if (std::find(sizeTerms.begin(), sizeTerms.end(), t) == sizeTerms.end() &&
          std::find(loopTerms.begin(), loopTerms.end(), t) == loopTerms.end() && sizeTerms.size() < kElimTerms)
        sizeTerms.push_back(t);
    };
    for (const auto& [y, cg] : grows) {
      Vec v = cg.sv;
      if (v.size() <= y) v.resize(y + 1, 0);
      v[y] += 1;
      addSize(Lin{v, {}, cg.c});
    }
    if (!sizeTerms.empty()) gHasSize = true;
    if (gSizeTerms) {
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        for (const Lin& t : sizeTerms) std::fprintf(stderr, "[graph] size term %s\n", linString(t, {}).c_str());
      loopTerms.insert(loopTerms.end(), sizeTerms.begin(), sizeTerms.end());
      loopDepths.insert(loopDepths.end(), sizeTerms.size(), 0);
      // the products the counts need, offered as shapes of their own (`NestShapesScope`) rather
      // than through the products of every two terms (whose cap left these out): every product of
      // two among the size terms, the counting loops' guards, the guards of the loops that read a
      // count (and each plus one), and those guards
      // with the loop's own counter, when it is assigned one constant somewhere, at that constant (`naid - k` at
      // `k = 0`: `naid`, the count a later loop runs over per round of an enclosing one)
      std::map<std::size_t, std::set<std::int64_t>> constOf;
      std::function<void(const Node&)> cgo = [&](const Node& c) {
        if (c.kind == Node::Seq) { if (c.c1) cgo(*c.c1); if (c.c2) cgo(*c.c2); return; }
        if (c.kind == Node::Assign &&
            std::all_of(c.a.sv.begin(), c.a.sv.end(), [](std::int64_t v) { return v == 0; }))
          constOf[c.x].insert(c.a.c);
      };
      for (const GEdgeC& e : gb.es) cgo(*e.cmd);
      // loop M holds another loop
      auto holdsLoop = [&](std::size_t M) {
        for (std::size_t N = 0; N < loopNodes.size(); ++N) {
          if (N == M) continue;
          bool sub = true, some = false;
          for (std::size_t n = 0; n < loopNodes[N].size(); ++n)
            if (loopNodes[N][n]) some = true, sub = sub && n < loopNodes[M].size() && loopNodes[M][n];
          if (some && sub) return true;
        }
        return false;
      };
      // the guards of loop M with its counter at the constant it starts from (`naid` of `naid - k`)
      auto atStart = [&](std::size_t M, const Lin& g) {
        std::vector<Lin> r;
        for (const auto& [x, c] : stepsOf[M]) {
          const auto it = constOf.find(x);
          if (coeff(g.sv, x) == 0 || it == constOf.end() || it->second.size() != 1) continue;
          Lin h = g;
          h.c += h.sv[x] * *it->second.begin();
          h.sv[x] = 0;
          while (!h.sv.empty() && h.sv.back() == 0) h.sv.pop_back();
          if (!h.sv.empty()) r.push_back(std::move(h));
        }
        return r;
      };
      // (at most `kSizeFactors`; when there are more, the plus-one variants go last: the count
      // itself, `naid` of `naid - k` at `k = 0`, is what the later loops' potentials are made of)
      std::vector<std::pair<Lin, int>> all;  // (factor, rank: 0 first, 1 the plus-one variants)
      auto addQ = [&](Lin t, int rank) {
        while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
        if (t.sv.empty()) return;
        if (std::none_of(all.begin(), all.end(), [&](const auto& a) { return a.first == t; })) all.push_back({std::move(t), rank});
      };
      for (const Lin& t : sizeTerms) addQ(t, 0);
      for (const auto& [y, cg] : grows) addQ(cg, 0);  // the counting loops' own guards (times c)
      for (std::size_t M = 0; M < loopNodes.size(); ++M)
        for (const Lin& g : guardsOf[M]) {
          bool reads = false;
          for (const auto& [y, cg] : grows) reads = reads || coeff(g.sv, y) != 0;
          if (!reads) continue;
          addQ(g, 0);
          addQ(Lin{g.sv, g.lv, g.c + 1}, 1);  // and plus one (what is left before the counter's step)
          for (std::size_t x = 0; x < g.sv.size(); ++x)
            if (g.sv[x] != 0 && std::any_of(stepsOf[M].begin(), stepsOf[M].end(), [&](const auto& p) { return p.first == x; }))
              if (auto it = constOf.find(x); it != constOf.end() && it->second.size() == 1) {
                Lin h = g;
                h.c += h.sv[x] * *it->second.begin();
                h.sv[x] = 0;
                addQ(h, 0);
              }
        }
      std::vector<Lin> q;
      {
        std::vector<char> take(all.size(), all.size() <= kSizeFactors);
        std::size_t n = 0;
        for (int rank : {0, 1})
          for (std::size_t i = 0; i < all.size(); ++i)
            if (all[i].second == rank && n < kSizeFactors && !take[i]) take[i] = 1, ++n;
        for (std::size_t i = 0; i < all.size(); ++i)
          if (take[i]) q.push_back(all[i].first);  // (in the order found)
      }
      for (std::size_t i = 0; i < q.size(); ++i)
        for (std::size_t j = i; j < q.size(); ++j) {
          std::vector<Lin> fs{q[i], q[j]};
          for (Lin& f : fs) while (!f.sv.empty() && f.sv.back() == 0) f.sv.pop_back();
          std::sort(fs.begin(), fs.end(), [](const Lin& a, const Lin& b) {
            return std::tie(a.sv, a.lv, a.c) < std::tie(b.sv, b.lv, b.c);
          });
          if (std::find(nestShapes.begin(), nestShapes.end(), fs) == nestShapes.end()) nestShapes.push_back(std::move(fs));
        }
      // and, for a loop that reads a count and holds other loops (`for (i = 0; i < nrestp; i++)`
      // around a count and the nests over it), each of these products whose variables the loop
      // writes (or nobody does) times the loop's guard: the cost of the nests summed over its
      // rounds, three factors (`(nrestp - i) naid^2`); at most `kSizeTriples`
      std::size_t triples = 0;
      for (std::size_t M = 0; M < loopNodes.size(); ++M) {
        if (guardsOf[M].size() != 1) continue;
        const Lin& gM = guardsOf[M][0];
        bool reads = false;
        for (const auto& [y, cg] : grows) reads = reads || coeff(gM.sv, y) != 0;
        if (!reads || !holdsLoop(M)) continue;
        std::set<std::size_t> writes;  // written in M, and written anywhere
        for (const auto& [x, c] : stepsOf[M]) writes.insert(x);
        std::set<std::size_t> any;
        for (std::size_t L = 0; L < loopNodes.size(); ++L)
          for (const auto& [x, c] : stepsOf[L]) any.insert(x);
        for (const auto& [x, v] : constOf) any.insert(x);
        auto inside = [&](const Lin& t) {
          for (std::size_t x = 0; x < t.sv.size(); ++x)
            if (t.sv[x] != 0 && any.count(x) && !writes.count(x)) return false;
          return true;
        };
        for (std::size_t i = 0; i < q.size(); ++i)
          for (std::size_t j = i; j < q.size() && triples < kSizeTriples; ++j) {
            if (!inside(q[i]) || !inside(q[j])) continue;
            std::vector<Lin> fs{q[i], q[j], gM};
            for (Lin& f : fs) while (!f.sv.empty() && f.sv.back() == 0) f.sv.pop_back();
            std::sort(fs.begin(), fs.end(), [](const Lin& a, const Lin& b) {
              return std::tie(a.sv, a.lv, a.c) < std::tie(b.sv, b.lv, b.c);
            });
            if (std::find(nestShapes.begin(), nestShapes.end(), fs) == nestShapes.end())
              nestShapes.push_back(std::move(fs)), ++triples;
          }
      }
      // In the last retry, also what such a loop costs before it starts: its guard at its counter's
      // start (`nrestp` of `nrestp - i`) times one or two of the counting loops' guards at theirs
      // (`atoms_nr` of `atoms_nr - j`). Before the loop its counter may hold the value another loop
      // left in it, and with `nrestp - i` alone the reset is paid by that value's bound
      // (analyse_other: `g0 g1^2` beside `g1^3`).
      if (gMoreCands) {
        std::vector<Lin> counts, reads;
        auto put = [](std::vector<Lin>& v, const Lin& t) { if (std::find(v.begin(), v.end(), t) == v.end()) v.push_back(t); };
        for (std::size_t M = 0; M < loopNodes.size(); ++M)
          for (const Lin& g : guardsOf[M]) {
            const bool rd = std::any_of(grows.begin(), grows.end(), [&](const auto& yc) { return coeff(g.sv, yc.first) != 0; });
            const bool cnt = std::any_of(grows.begin(), grows.end(), [&](const auto& yc) { return yc.second.sv == g.sv && yc.second.c == g.c; });
            for (const Lin& h : atStart(M, g)) {
              if (rd && holdsLoop(M)) put(reads, h);
              if (cnt && !rd) put(counts, h);
            }
          }
        std::size_t added = 0;
        auto shape = [&](std::vector<Lin> fs) {
          std::sort(fs.begin(), fs.end(), [](const Lin& a, const Lin& b) { return std::tie(a.sv, a.lv, a.c) < std::tie(b.sv, b.lv, b.c); });
          if (added < kSizeTriples && std::find(nestShapes.begin(), nestShapes.end(), fs) == nestShapes.end())
            nestShapes.push_back(std::move(fs)), ++added;
        };
        for (const Lin& r : reads)
          for (std::size_t i = 0; i < counts.size(); ++i) {
            shape({r, counts[i]});
            for (std::size_t j = i; j < counts.size(); ++j) shape({r, counts[i], counts[j]});
          }
        if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "[graph] %zu products at the counters' start (%zu guards, %zu counts)\n", added, reads.size(), counts.size());
      }
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1') {
        for (const Lin& t : q) std::fprintf(stderr, "[graph] size product factor %s\n", linString(t, {}).c_str());
        std::fprintf(stderr, "[graph] size products of three factors: %zu\n", triples);
      }
    }
  }
  // a variable that only ever holds one constant (every write an assignment of it: `n = 2048`) is
  // that constant in the terms: `n - 1 - i` and `2047 - i` are one term, `n - 1` none (each
  // otherwise takes a place among the first search's terms and opens signs); here and in the
  // terms the searches make (`ConstVarsScope`)
  std::vector<std::pair<std::size_t, std::int64_t>> consts;
  {
    std::map<std::size_t, std::optional<std::int64_t>> val;  // none: another value written
    bool all = true;
    std::function<void(const Node&)> go = [&](const Node& c) {
      switch (c.kind) {
        case Node::Assign: {
          const bool k = std::all_of(c.a.sv.begin(), c.a.sv.end(), [](std::int64_t v) { return v == 0; });
          auto [it, fresh] = val.emplace(c.x, k ? std::optional<std::int64_t>(c.a.c) : std::nullopt);
          if (!fresh && it->second && (!k || *it->second != c.a.c)) it->second.reset();
          break;
        }
        case Node::Seq: case Node::Ite:
          if (c.c1) go(*c.c1);
          if (c.c2) go(*c.c2);
          break;
        default: {
          const std::optional<std::set<std::size_t>> w = writesOf(c, contracts);
          if (!w) all = false;
          else
            for (std::size_t x : *w) val[x].reset();
        }
      }
    };
    for (std::size_t i = 0; i < gb.es.size(); ++i)
      if (reached[gb.es[i].src]) go(*gb.es[i].cmd);
    for (const auto& [x, v] : val)
      if (v) consts.emplace_back(x, *v);
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2') {
      std::fprintf(stderr, "[inv] constants (all %d):", all ? 1 : 0);
      for (const auto& [x, v] : val) std::fprintf(stderr, " x%zu=%s", x, v ? std::to_string(*v).c_str() : "?");
      std::fprintf(stderr, "\n");
    }
    if (all && !consts.empty()) {
      auto fold = [&](Lin t) {
        for (const auto& [x, v] : consts)
          if (x < t.sv.size() && t.sv[x] != 0) t.c += t.sv[x] * v, t.sv[x] = 0;
        return t;
      };
      auto isConst = [](const Lin& t) {
        return std::all_of(t.sv.begin(), t.sv.end(), [](std::int64_t v) { return v == 0; }) &&
               std::all_of(t.lv.begin(), t.lv.end(), [](std::int64_t v) { return v == 0; });
      };
      auto foldAll = [&](std::vector<Lin>& ts, std::vector<int>* depths) {
        std::vector<Lin> out, seen;
        std::vector<int> dout;
        for (std::size_t i = 0; i < ts.size(); ++i) {
          const Lin t = fold(ts[i]);
          if (isConst(t) || std::find(seen.begin(), seen.end(), t) != seen.end()) continue;
          seen.push_back(t), out.push_back(t);
          if (depths) dout.push_back(i < depths->size() ? (*depths)[i] : 0);
        }
        ts = std::move(out);
        if (depths) *depths = std::move(dout);
      };
      foldAll(loopTerms, &loopDepths);
      foldAll(testTerms, nullptr);
      foldAll(constTerms, nullptr);
      foldAll(elimTerms, nullptr);
    }
    if (!all) consts.clear();
  }
  const ConstVarsScope constScope(consts);

  // One attempt with the predicates `preds[v]` of each node: a copy per sign of each (Lean: the
  // case trees split on them after every edge into the node).
  // the search by parts (in `attempt`), for functions with loops one after the other
  const bool kByParts = std::getenv("CROSSCHECK_NO_PARTS") == nullptr;
  auto attemptRaw = [&](const std::vector<std::vector<PExp>>& preds, std::string& awhy,
                        bool light, bool relaxed = false) -> std::optional<GraphCertResult> {
    const CostScope cost("attempt: rest");
    // copies: (node, signs), numbered in order
    std::vector<std::size_t> srcOf;
    std::vector<std::vector<PExp>> atomsOf;  // the atoms of the copy's signs, in the order of `preds`
    std::vector<std::size_t> firstCopy(N, 0);
    for (std::size_t v = 0; v < N; ++v) {
      firstCopy[v] = srcOf.size();
      if (!reached[v]) continue;
      const std::size_t P = preds[v].size();
      for (std::size_t sg = 0; sg < (std::size_t(1) << P); ++sg) {
        std::vector<PExp> at;
        for (std::size_t i = 0; i < P; ++i) at.push_back((sg >> (P - 1 - i)) & 1 ? negG(preds[v][i]) : preds[v][i]);
        srcOf.push_back(v);
        atomsOf.push_back(at);
      }
    }
    const std::size_t C = srcOf.size();
    // the copy of `v` with the signs `sg` (bit `P - 1 - i` set: predicate `i` fails)
    auto copyAt = [&](std::size_t v, std::size_t sg) { return firstCopy[v] + sg; };
    auto withAtoms = [](Assn p, const std::vector<PExp>& at) {
      for (const PExp& g : at) p.push_back(toLin(g));
      return p;
    };
    // the candidates of each copy: `cands` with its atoms, and the joins found below
    std::vector<Assn> full(C);
    for (std::size_t k = 0; k < C; ++k) full[k] = dedupe(withAtoms(cands, atomsOf[k]));
    std::vector<Assn> inv(C);
    std::vector<bool> live(C, false);
    std::vector<bool> dirty(C, false);
    // Houdini over the candidates `full`
    auto houdini = [&]() -> bool {
    for (std::size_t k = 0; k < C; ++k) inv[k] = full[k];
    std::fill(dirty.begin(), dirty.end(), false);
    std::fill(live.begin(), live.end(), false);
    // the entry: what the precondition with the atoms of each copy of node 0 keeps
    for (std::size_t sg = 0; sg < (std::size_t(1) << preds[0].size()); ++sg) {
      const std::size_t k = copyAt(0, sg);
      const Assn p = withAtoms(pre, atomsOf[k]);
      Assn kept;
      if (feasible(p))
        for (const Lin& e : inv[k])
          if (farkas(p, e)) kept.push_back(e);
      inv[k] = feasible(p) ? kept : Assn{falseLin};
      dirty[k] = true;
    }
    // Houdini: a candidate that some edge does not keep is dropped, until every edge keeps the
    // invariant of its target; copies never reached keep `1 <= 0`
    for (std::size_t k = 0; k < C; ++k)
      if (srcOf[k] == 0 && feasible(inv[k])) live[k] = true;
    for (std::size_t k = 0; k < C; ++k)
      if (srcOf[k] != 0) inv[k] = Assn{falseLin};
    std::size_t limit = C * (cands.size() + 4) + 16;
    for (std::size_t round = 0; round < limit; ++round) {
      std::size_t u = C;
      for (std::size_t k = 0; k < C; ++k)
        if (dirty[k]) { u = k; break; }
      if (u == C) break;
      dirty[u] = false;
      if (!live[u] || !feasible(inv[u])) continue;
      for (std::size_t i : out[srcOf[u]]) {
        auto a = an.run(gb.es[i].cmd, inv[u]);
        if (!a) return awhy = an.why, false;
        if (!feasible(a->post)) continue;
        const std::size_t v = gb.es[i].dst;
        for (std::size_t sg = 0; sg < (std::size_t(1) << preds[v].size()); ++sg) {
          const std::size_t k = copyAt(v, sg);
          const Assn post = withAtoms(a->post, atomsOf[k]);
          if (!feasible(post)) continue;
          // the first time: the full candidates; then those the post keeps
          const Assn& from = live[k] ? inv[k] : full[k];
          Assn kept;
          for (const Lin& e : from)
            if (farkas(post, e)) kept.push_back(e);
          if (!live[k] || kept.size() != inv[k].size()) {
            live[k] = true;
            inv[k] = kept;
            dirty[k] = true;
          }
        }
      }
    }
    for (bool d : dirty)
      if (d) return awhy = "the invariants did not settle", false;
    return true;
    };
    if (!houdini()) return std::nullopt;
    // Joins (template polyhedra): at a node with several edges in, each fact `a x + c <= 0` after
    // one edge, at the largest value of `a x` after every other edge, when all are finite, is a
    // candidate (the least such bound holding after all of them: `max >= i` after `max = 2 i` and
    // `max = i`, with `i >= 1`); Houdini again with them, a few rounds
    for (int round = 0; round < kJoinRounds; ++round) {
      std::vector<std::vector<Assn>> posts(C);
      for (std::size_t u = 0; u < C; ++u) {
        if (!live[u] || !feasible(inv[u])) continue;
        for (std::size_t i : out[srcOf[u]]) {
          const std::size_t v = gb.es[i].dst;
          if (indeg[v] < 2) continue;
          auto a = an.run(gb.es[i].cmd, inv[u]);
          if (!a) return awhy = an.why, std::nullopt;
          for (std::size_t sg = 0; sg < (std::size_t(1) << preds[v].size()); ++sg) {
            const std::size_t k = copyAt(v, sg);
            Assn post = withAtoms(a->post, atomsOf[k]);
            if (feasible(post)) posts[k].push_back(dedupe(post));
          }
        }
      }
      bool added = false;
      for (std::size_t k = 0; k < C; ++k) {
        if (posts[k].size() < 2) continue;
        Assn extra;
        for (std::size_t p = 0; p < posts[k].size() && extra.size() < kJoinFacts; ++p)
          for (const Lin& f : posts[k][p]) {
            if (extra.size() >= kJoinFacts) break;
            Lin lin = f;
            lin.c = 0;
            std::int64_t c = -f.c;  // a x <= c after edge p
            bool bounded = true;
            for (std::size_t q = 0; q < posts[k].size() && bounded; ++q) {
              if (q == p) continue;
              const std::optional<std::int64_t> m = supLin(posts[k][q], lin);
              if (!m) bounded = false;
              else c = std::max(c, *m);
            }
            if (!bounded) continue;
            Lin cand = lin;
            cand.c = -c;
            bool known = false;
            for (const Lin& e : full[k]) known = known || e == cand;
            for (const Lin& e : extra) known = known || e == cand;
            if (!known && !farkas(inv[k], cand)) extra.push_back(cand);
          }
        if (!extra.empty()) {
          for (const Lin& e : extra) full[k].push_back(e);
          added = true;
        }
      }
      if (!added) break;
      if (!houdini()) return std::nullopt;
    }
    // the invariants of the first attempt without copies, per node; the second attempt (with the
    // pairs) only if one of them is kept inside a loop where the first attempt did not imply it
    bool plain = true;
    for (const auto& p : preds) plain = plain && p.empty();
    if (plain) {
      lastInv.clear();
      for (std::size_t k = 0; k < C; ++k)
        if (live[k]) lastInv[srcOf[k]] = inv[k];
    }
    if (!retryPairs && plain)
      for (std::size_t k = 0; k < C; ++k)
        if (live[k]) firstInv[srcOf[k]] = inv[k];
    if (retryPairs) {
      bool kept = false;
      for (std::size_t k = 0; k < C && !kept; ++k)
        if (live[k] && sccSize[scc[srcOf[k]]] > 1)  // inside a loop, a fact over two variables
          for (const Lin& e : inv[k])
            if (std::count_if(e.sv.begin(), e.sv.end(), [](std::int64_t q) { return q != 0; }) == 2 &&
                std::find(pairC.begin(), pairC.end(), e) != pairC.end() &&
                !(firstInv.count(srcOf[k]) && farkas(firstInv[srcOf[k]], e))) {
              kept = true;
              break;
            }
      if (!kept) {
        pairsUseless = true;
        return awhy = "no relational candidate is invariant", std::nullopt;
      }
    }
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2')
      for (std::size_t k = 0; k < C; ++k)
        if (live[k]) {
          std::string t;
          for (const Lin& e : inv[k]) t += linString(e, {}) + " <= 0; ";
          std::fprintf(stderr, "[inv] copy %zu (node %zu, %zu edges in): %s\n", k, srcOf[k], indeg[srcOf[k]], t.c_str());
        }

    // only the copies some run reaches, numbered again
    std::vector<std::size_t> idx(C, 0);
    std::size_t L = 0;
    for (std::size_t k = 0; k < C; ++k)
      if (live[k]) idx[k] = L++;
    // the segments: the entry, one per leaf of each copy's trees, the exits
    std::vector<SegC> segs;
    auto slotOf = [&](std::size_t k) { return static_cast<int>(idx[k] + 2); };
    struct LeafInfo {
      bool dead;
      std::size_t target;
      std::size_t seg;
    };
    // the leaves of the tree of an edge from (P, slot) with the program `node` (annotated, its
    // postcondition `post`) into the node `v`
    auto leavesOf = [&](const NodeP& node, const Assn& post, const Assn& P, int slot, std::size_t v) {
      std::vector<LeafInfo> ls;
      for (std::size_t sg = 0; sg < (std::size_t(1) << preds[v].size()); ++sg) {
        const std::size_t k = copyAt(v, sg);
        const Assn q = withAtoms(post, atomsOf[k]);
        const bool dead = !feasible(q) || !live[k];
        Node sq;
        sq.kind = Node::Seq;
        sq.mid = post;
        sq.c1 = node;
        sq.c2 = nAssume(0, atomsOf[k]);
        ls.push_back(LeafInfo{dead, idx[k], segs.size()});
        segs.push_back(SegC{an.weaken(P, q, mk(sq)), P, slot, dead ? Assn{falseLin} : inv[k], dead ? 1 : slotOf(k)});
      }
      return ls;
    };
    struct QuotsOn { Annotator& a; explicit QuotsOn(Annotator& b, bool on) : a(b) { a.quots = on; } ~QuotsOn() { a.quots = false; } } quotsOn(an, own != nullptr);
    // (with quotients, their facts at the entry too: the potential there has none, its number needs it)
    std::optional<Annot> entryAt;
    if (own) entryAt = an.run(nSkip(), pre);
    std::vector<LeafInfo> entryLeaves = entryAt ? leavesOf(entryAt->node, entryAt->post, pre, 0, 0) : leavesOf(nSkip(), pre, pre, 0, 0);
    struct CopyEdge {
      std::size_t copy, edge;
      std::vector<LeafInfo> ls;
    };
    std::vector<CopyEdge> ces;
    for (std::size_t u = 0; u < C; ++u)
      for (std::size_t i : out[srcOf[u]]) {
        if (!live[u]) continue;
        auto a = an.run(gb.es[i].cmd, inv[u]);
        if (!a) return awhy = an.why, std::nullopt;
        ces.push_back(CopyEdge{u, i, leavesOf(a->node, a->post, inv[u], slotOf(u), gb.es[i].dst)});
      }
    std::vector<std::pair<std::size_t, std::size_t>> exits;  // copy, segment
    for (std::size_t u = 0; u < C; ++u)
      if (live[u] && (srcOf[u] == 1 || srcOf[u] == 2)) {
        exits.push_back({u, segs.size()});
        segs.push_back(SegC{an.weaken(inv[u], inv[u], nSkip()), inv[u], slotOf(u), Assn{}, 1});
      }

    const auto t0 = std::chrono::steady_clock::now();
    std::vector<Lin> lts = loopTerms;
    std::vector<int> lds = loopDepths;
    if (withFall) {
      lts.insert(lts.end(), fallTerms.begin(), fallTerms.end());
      lds.insert(lds.end(), fallDepths.begin(), fallDepths.end());
    }
    // (not with copies by signs, where the other searches found lower bounds: TPDB `counterex1b`)
    const bool split = std::any_of(preds.begin(), preds.end(), [](const auto& q) { return !q.empty(); });
    static const bool on = std::getenv("CROSSCHECK_NO_LOOPWISE") == nullptr;
    const bool loopwise = on && !split;
    const LoopGuardsScope guardsScope(loopwise ? &roundTerms : nullptr, loopwise ? &roundDepths : nullptr);
    auto whole = [&] {
      return synthesizeSegments(segs, static_cast<int>(L + 2), pre, &awhy, contracts, lts, testTerms, light, constTerms, elimTerms, lds, relaxed, rec);
    };
    std::optional<SegResult> r;
    // No search where a cycle can repeat for ever: no potential of any shape exists. Tried on the
    // first attempt of a function; when it finds one, the other attempts look for theirs (their
    // copies have other invariants).
    if (gForever != 2 && !own && !arrays && !rec && !std::getenv("CROSSCHECK_NO_CYCLE_TEST")) {
      const auto tc = std::chrono::steady_clock::now();
      bool forever = false;
      for (std::size_t k = 0; k < C && !forever; ++k) forever = live[k] && endless[srcOf[k]];
      if (!forever) forever = mayRepeatForever(segs, static_cast<int>(L + 2), contracts);
      if (gForever == 0) gForever = forever ? 1 : 2;
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[graph] cycle that may repeat for ever: %s (%.2f s)\n", forever ? "yes" : "none found",
                     std::chrono::duration<double>(std::chrono::steady_clock::now() - tc).count());
      if (gProbe) return std::nullopt;
      if (forever) {
        awhy = "a loop may run for ever for all that the invariants found say (its end depends on values that are not followed)";
        return std::nullopt;
      }
    }
    if (gProbe) return std::nullopt;
    // After a first attempt that failed: each loop alone first, with the same terms and limits (its copies
    // and the edges between them, entered in the invariant of a copy where runs enter it). Potentials for
    // the whole graph restrict to potentials for a loop, so where this search finds none for the loop, the
    // same search on the whole graph, larger, is not made. A loop with a potential is not tried again.
    // Only until a certificate is found: the searches are not complete (a loop alone may fail where the
    // whole does not, TPDB `Pure2Phase` with ranges), and the attempts after it only lower its bound.
    // `CROSSCHECK_ALONE_CHECK=1` makes the searches skipped too and prints those that find a certificate.
    std::string alone;
    static const bool tryAlone = std::getenv("CROSSCHECK_NO_ALONE") == nullptr;
    if (tryAlone && gFailedOnce && !gFoundOnce && !own && !arrays && !rec && !gDeep && !gStride) {
      std::vector<std::vector<int>> loops;  // slots, an entry first
      std::function<void(const std::vector<bool>&)> find = [&](const std::vector<bool>& in) {
        const std::size_t M = L + 2;
        std::vector<std::vector<bool>> to(M, std::vector<bool>(M, false));
        for (std::size_t a = 2; a < M; ++a) {
          if (!in[a]) continue;
          std::vector<std::size_t> st{a};
          while (!st.empty()) {
            const std::size_t x = st.back();
            st.pop_back();
            for (const SegC& g : segs)
              if (static_cast<std::size_t>(g.A) == x && g.B >= 2 && in[static_cast<std::size_t>(g.B)] && !to[a][static_cast<std::size_t>(g.B)])
                to[a][static_cast<std::size_t>(g.B)] = true, st.push_back(static_cast<std::size_t>(g.B));
          }
        }
        std::vector<bool> seen(M, false);
        for (std::size_t a = 2; a < M; ++a) {
          if (!in[a] || seen[a] || !to[a][a]) continue;
          std::vector<bool> comp(M, false);
          for (std::size_t x = 2; x < M; ++x)
            if (to[a][x] && to[x][a]) comp[x] = seen[x] = true;
          std::vector<int> ss, heads;
          for (const SegC& g : segs)
            if (g.B >= 2 && comp[static_cast<std::size_t>(g.B)] && (g.A < 2 || !comp[static_cast<std::size_t>(g.A)]) &&
                std::find(heads.begin(), heads.end(), g.B) == heads.end())
              heads.push_back(g.B);
          if (heads.empty()) continue;
          ss.push_back(heads[0]);
          for (std::size_t x = 2; x < M; ++x)
            if (comp[x] && static_cast<int>(x) != heads[0]) ss.push_back(static_cast<int>(x));
          for (const int h : heads) comp[static_cast<std::size_t>(h)] = false;
          find(comp);  // the loops inside it, first
          loops.push_back(std::move(ss));
        }
      };
      if (L <= 600) find(std::vector<bool>(L + 2, true));
      std::vector<std::size_t> copyOf(L + 2, C);
      for (std::size_t k = 0; k < C; ++k)
        if (live[k]) copyOf[static_cast<std::size_t>(slotOf(k))] = k;
      for (const std::vector<int>& ss : loops) {
        // (more than half of the graph: its search costs about as much as the one it may avoid)
        if (2 * ss.size() > L) continue;
        std::set<std::size_t> key;
        for (const int x : ss) key.insert(srcOf[copyOf[static_cast<std::size_t>(x)]]);
        if (gLoopsOk.count(key)) continue;
        std::vector<int> map(L + 2, -1);
        for (std::size_t i = 0; i < ss.size(); ++i) map[static_cast<std::size_t>(ss[i])] = static_cast<int>(i) + 2;
        const Assn& P = inv[copyOf[static_cast<std::size_t>(ss[0])]];
        std::vector<SegC> ps{SegC{an.weaken(P, P, nSkip()), P, 0, P, 2}};
        std::set<std::size_t> tv;
        for (const SegC& g : segs)
          if (g.A >= 2 && g.B >= 2 && map[static_cast<std::size_t>(g.A)] >= 0 && map[static_cast<std::size_t>(g.B)] >= 0) {
            SegC q = g;
            q.A = map[static_cast<std::size_t>(g.A)], q.B = map[static_cast<std::size_t>(g.B)];
            ps.push_back(std::move(q));
          }
        for (const GEdgeC& e : gb.es)
          if (key.count(e.src) && key.count(e.dst) && e.cmd->kind == Node::Assume)
            for (const PExp& g : e.cmd->gs)
              for (std::size_t x = 0; x < g.sv.size(); ++x)
                if (g.sv[x] != 0) tv.insert(x);
        // the same terms, those over the loop's own tests first (the searches take the first ones)
        auto first = [&](const std::vector<Lin>& ts, std::vector<int>* ds) {
          std::vector<Lin> o;
          std::vector<int> od;
          for (const bool want : {true, false})
            for (std::size_t i = 0; i < ts.size(); ++i) {
              bool in = true;
              for (std::size_t x = 0; x < ts[i].sv.size(); ++x) in = in && (ts[i].sv[x] == 0 || tv.count(x));
              if (in != want) continue;
              o.push_back(ts[i]);
              if (ds && i < ds->size()) od.push_back((*ds)[i]);
            }
          if (ds) *ds = std::move(od);
          return o;
        };
        std::vector<int> ds = lds;
        const std::vector<Lin> lt = first(lts, &ds);
        std::string w;
        const std::size_t stops = searchClockStops();
        const auto ta = std::chrono::steady_clock::now();
        const bool ok = synthesizeSegments(ps, static_cast<int>(ss.size() + 2), P, &w, contracts, lt, first(testTerms, nullptr), light,
                                           first(constTerms, nullptr), first(elimTerms, nullptr), ds, relaxed, rec).has_value();
        const bool clock = searchClockStops() != stops;
        if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "[graph] a loop alone (%zu of %zu copies): %s (%.2f s)\n", ss.size(), L, ok ? "found" : clock ? "stopped" : w.c_str(),
                       std::chrono::duration<double>(std::chrono::steady_clock::now() - ta).count());
        if (ok) gLoopsOk.insert(key);
        else if (!clock) {
          alone = "no potentials for a loop taken alone: " + w;
          break;
        }
      }
    }
    static const bool checkAlone = std::getenv("CROSSCHECK_ALONE_CHECK") != nullptr;
    if (!alone.empty() && !checkAlone) {
      if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); f && *f)
        if (std::FILE* o = std::fopen(f, "a")) std::fprintf(o, "graph attempt skipped: a loop alone\n"), std::fclose(o);
      awhy = alone;
      return std::nullopt;
    }
    if (!gDeep) r = whole();  // (a deep nest: part by part first)
    // The search by parts, when that fails: a copy that every run passes and after which no run
    // comes back before it (between two loops one after the other, or the head of a loop that the
    // loop before it ends in) cuts the slots in two; cuts with a loop between them cut them into a
    // chain of parts. The last part is searched first, alone, its cut copy as its entry; then each
    // part before it, with the potential of the cut copy that ends it given (`FixedSlotsScope`).
    // Each search is the size of its part, and sees only the terms of its part's tests.
    if (!r && !light && !relaxed && !rec && kByParts && !gSizeTerms) {  // (not in the size retry: its cost)
      std::vector<std::vector<int>> next(L + 2);
      for (const SegC& sg : segs)
        if (sg.B >= 2) next[static_cast<std::size_t>(sg.A)].push_back(sg.B);
      auto reach = [&](int from, int stop) {
        std::vector<bool> seen(L + 2, false);
        std::vector<int> st{from};
        seen[static_cast<std::size_t>(from)] = true;
        while (!st.empty()) {
          const int x = st.back();
          st.pop_back();
          if (x == stop) continue;
          for (int y : next[static_cast<std::size_t>(x)])
            if (!seen[static_cast<std::size_t>(y)]) seen[static_cast<std::size_t>(y)] = true, st.push_back(y);
        }
        return seen;
      };
      auto within = [](const std::vector<Lin>& ts, const std::set<std::size_t>& tv, const std::vector<int>* dIn,
                       std::vector<int>* dOut) {
        std::vector<Lin> o;
        for (std::size_t i = 0; i < ts.size(); ++i) {
          bool in = true;
          for (std::size_t x = 0; x < ts[i].sv.size(); ++x) in = in && (ts[i].sv[x] == 0 || tv.count(x));
          if (!in) continue;
          o.push_back(ts[i]);
          if (dIn && dOut && i < dIn->size()) dOut->push_back((*dIn)[i]);
        }
        return o;
      };
      // the cut copy's potential in the part before it must be the one given (the linear search
      // keeps it; the other searches do not know it)
      auto same = [](const Pot& a, const Pot& b) {
        if (a.k != b.k || !a.hi.empty() || !a.ex.empty() || !a.mo.empty() || !a.po.empty()) return false;
        std::vector<Lin> x = a.es, y = b.es;
        auto key = [](const Lin& e) { return std::make_tuple(e.sv, e.lv, e.c); };
        std::sort(x.begin(), x.end(), [&](const Lin& p, const Lin& q) { return key(p) < key(q); });
        std::sort(y.begin(), y.end(), [&](const Lin& p, const Lin& q) { return key(p) < key(q); });
        std::vector<std::tuple<std::uint64_t, Vec, std::int64_t, Vec, std::int64_t, std::int64_t>> u, v;
        auto trim = [](Vec w) {
          while (!w.empty() && w.back() == 0) w.pop_back();
          return w;
        };
        for (const LgTermC& t : a.lg) u.emplace_back(t.q, trim(t.e.sv), t.e.c, trim(t.d.sv), t.d.c, t.base);
        for (const LgTermC& t : b.lg) v.emplace_back(t.q, trim(t.e.sv), t.e.c, trim(t.d.sv), t.d.c, t.base);
        std::sort(u.begin(), u.end());
        std::sort(v.begin(), v.end());
        return x == y && u == v;
      };
      auto inLoop = [&](std::size_t k) { return sccSize[scc[srcOf[k]]] > 1; };
      std::vector<std::size_t> copyOfSlot(L + 2, C);
      for (std::size_t k = 0; k < C; ++k)
        if (live[k]) copyOfSlot[static_cast<std::size_t>(slotOf(k))] = k;
      // the cuts: copies after which no run comes back before them (a loop's head when the loop
      // before it ends in it), ordered from the entry
      struct Cut {
        int u;
        std::vector<bool> after;  // the slots reachable from it
        std::size_t n;
      };
      std::vector<Cut> cuts;
      auto shared = [&](std::size_t sl) { return copyOfSlot[sl] < C && srcOf[copyOfSlot[sl]] == 2; };
      for (std::size_t k = 0; k < C; ++k) {
        if (!live[k] || srcOf[k] == 1 || srcOf[k] == 2) continue;
        const int u = slotOf(k);
        std::vector<bool> s1 = reach(0, u), s2 = reach(u, -1);
        if (!s1[static_cast<std::size_t>(u)]) continue;
        bool ok = true;
        std::size_t n = 0;
        for (std::size_t sl = 2; sl < L + 2 && ok; ++sl) {
          // (copies of the `return` node may be on both sides: shared, their potential found by
          // the later part and given to the earlier one)
          ok = !(s1[sl] && s2[sl] && static_cast<int>(sl) != u) || shared(sl);
          n += s2[sl];
        }
        if (ok) cuts.push_back(Cut{u, std::move(s2), n});
      }
      std::sort(cuts.begin(), cuts.end(), [](const Cut& a, const Cut& b) { return a.n > b.n; });
      // kept: each part between two kept cuts, and the last one, with a loop
      auto loopIn = [&](const std::vector<bool>& from, const std::vector<bool>* stop) {
        for (std::size_t sl = 2; sl < L + 2; ++sl)
          if (from[sl] && (!stop || !(*stop)[sl]) && copyOfSlot[sl] < C && inLoop(copyOfSlot[sl])) return true;
        return false;
      };
      std::vector<const Cut*> kept;
      std::vector<bool> all(L + 2, true);
      const std::vector<bool>* prev = &all;
      for (const Cut& c : cuts) {
        // the slots from the previous cut up to this one (the previous part) must hold a loop
        std::vector<bool> part(L + 2, false);
        for (std::size_t sl = 0; sl < L + 2; ++sl) part[sl] = (*prev)[sl] && !c.after[sl];
        if (!loopIn(part, nullptr) || !loopIn(c.after, nullptr)) continue;
        kept.push_back(&c);
        prev = &c.after;
      }
      // the last part must hold a loop of its own beyond the next cut: checked by construction
      if (!kept.empty()) {
        // the parts, from the last: part p from cut p (slot 0 for p = 0) up to cut p + 1
        const std::size_t P = kept.size() + 1;
        std::vector<Pot> pots(L + 2);
        std::vector<bool> assigned(L + 2, false);  // the slots a later part has found
        std::vector<PNodeP> progs(segs.size(), nullptr);
        std::set<std::size_t> calls;
        bool clock = false, okAll = true;
        std::optional<SegResult> first;
        std::string trace;
        // the divisor of the parts found so far: an earlier part that needs a finer one (a multiple)
        // takes it, and the later parts' potentials are multiplied to it, their certificates made
        // again from them (every slot given)
        std::uint64_t units = gStride || gDeep ? kPartUnits : 1;  // (rounded to it, `refitQ`)
        struct Done {
          std::vector<SegC> ps;
          int n;
          Assn entryP;
          std::vector<int> map;
          std::vector<std::size_t> of;
          std::vector<bool> in;
          int to;
          std::vector<Lin> lt, tt, ct, et;
          std::vector<int> dq;
          bool byConst;
          int from;
          std::map<std::size_t, std::int64_t> values;
        };
        std::vector<Done> done;
        auto showPot = [](const Pot& x) {
          std::string t = std::to_string(x.k);
          for (const Lin& e : x.es) t += " + max(0, " + linString(e, {}) + ")";
          for (const LgTermC& g : x.lg) t += " + " + std::to_string(g.q) + " log" + std::to_string(g.base) + "(" + linString(g.e, {}) + (isOne(g.d) ? "" : " / " + linString(g.d, {})) + ")";
          if (!x.po.empty() || !x.ex.empty() || !x.mo.empty() || !x.hi.empty()) t += " + ...";
          return t;
        };
        for (std::size_t q = P; q-- > 0 && okAll;) {
          const int from = q == 0 ? 0 : kept[q - 1]->u;
          const int to = q + 1 < P ? kept[q]->u : -1;
          const std::vector<bool> in = reach(from, to);
          // a cut entered by segments from one copy of the part before: those segments, from a
          // slot of their own, are the part's entry (its potential is then minimized where runs
          // enter it, not over the cut copy's invariant); they stay in the part before, whose
          // search makes their certificates
          std::vector<std::size_t> enter;
          if (q > 0)
            for (std::size_t i = 0; i < segs.size(); ++i)
              if (segs[i].B == from && !in[static_cast<std::size_t>(segs[i].A)]) enter.push_back(i);
          bool viaEdge = !enter.empty();
          for (std::size_t i : enter) viaEdge = viaEdge && segs[i].A == segs[enter[0]].A && segs[i].P == segs[enter[0]].P;
          std::vector<int> map(L + 2, -1);
          map[1] = 1;
          int n = 2;
          if (!viaEdge) map[static_cast<std::size_t>(from)] = 0;
          for (std::size_t sl = 2; sl < L + 2; ++sl)
            if (in[sl] && map[sl] < 0) map[sl] = n++;
          std::vector<SegC> ps;
          std::vector<std::size_t> of;
          std::set<std::size_t> tv;
          for (std::size_t i = 0; i < segs.size(); ++i) {
            const SegC& sg = segs[i];
            if (!in[static_cast<std::size_t>(sg.A)] || sg.A == to) continue;
            SegC c = sg;
            c.A = map[static_cast<std::size_t>(sg.A)], c.B = map[static_cast<std::size_t>(sg.B)];
            ps.push_back(std::move(c)), of.push_back(i);
          }
          if (viaEdge)
            for (std::size_t i : enter) {
              SegC c = segs[i];
              c.A = 0, c.B = map[static_cast<std::size_t>(from)];
              ps.push_back(std::move(c));  // not in `of`: its certificate is the part before's
            }
          const Assn& entryP = q == 0 ? pre : viaEdge ? segs[enter[0]].P : inv[copyOfSlot[static_cast<std::size_t>(from)]];
          for (const CopyEdge& ce : ces) {
            const int sl = slotOf(ce.copy);
            if (!in[static_cast<std::size_t>(sl)] || sl == to) continue;
            const Node& c = *gb.es[ce.edge].cmd;
            if (c.kind != Node::Assume) continue;
            for (const PExp& g : c.gs)
              for (std::size_t x = 0; x < g.sv.size(); ++x)
                if (g.sv[x] != 0) tv.insert(x);
          }
          for (int S : strideLoops)  // (the quotients, in a part with a loop that they count)
            for (std::size_t sl = 2; sl < L + 2; ++sl)
              if (in[sl] && static_cast<int>(sl) != to && copyOfSlot[sl] < C && loopNodes[static_cast<std::size_t>(S)][srcOf[copyOfSlot[sl]]])
                tv.insert(strideCells.begin(), strideCells.end());
          // what is left of the part's tests and of the others', with the constants folded as the
          // terms are: not a term of another part's test unless it is one of this part's too
          // (`2049 - i` of `i <= n` here, not `2047 - i` of the loop before, `i < n - 1`, which
          // would take its place: the terms are kept one per linear part); terms made from the
          // tests (`4096 - max`, `2n - max` of a doubled limit) stay
          std::vector<Lin> gin, gout;
          for (std::size_t e = 0; e < gb.es.size(); ++e) {
            const GEdgeC& ed = gb.es[e];
            if (ed.cmd->kind != Node::Assume || !reached[ed.src]) continue;
            bool inside = false;
            for (const CopyEdge& ce : ces)
              inside = inside || (ce.edge == e && in[static_cast<std::size_t>(slotOf(ce.copy))] && slotOf(ce.copy) != to);
            for (const PExp& g : ed.cmd->gs) {
              Lin t{vsmul(-1, g.sv), {}, 1 - g.c};
              for (const auto& [x, v] : consts)
                if (x < t.sv.size() && t.sv[x] != 0) t.c += t.sv[x] * v, t.sv[x] = 0;
              (inside ? gin : gout).push_back(t);
            }
          }
          auto lpEq = [](const Lin& x, const Lin& y) {
            const std::size_t n1 = std::max(x.sv.size(), y.sv.size()), n2 = std::max(x.lv.size(), y.lv.size());
            for (std::size_t i = 0; i < n1; ++i)
              if ((i < x.sv.size() ? x.sv[i] : 0) != (i < y.sv.size() ? y.sv[i] : 0)) return false;
            for (std::size_t i = 0; i < n2; ++i)
              if ((i < x.lv.size() ? x.lv[i] : 0) != (i < y.lv.size() ? y.lv[i] : 0)) return false;
            return true;
          };
          auto fits = [&](const std::vector<Lin>& ts, const std::vector<int>* dIn, std::vector<int>* dOut) {
            std::vector<Lin> o;
            std::vector<int> od;
            const std::vector<Lin> w = within(ts, tv, nullptr, nullptr);
            for (std::size_t i = 0; i < ts.size(); ++i) {
              if (std::find(w.begin(), w.end(), ts[i]) == w.end()) continue;
              // another part's test (give or take one), and none of this part's
              bool mine = false, other = false;
              for (const Lin& g : gin) mine = mine || (lpEq(g, ts[i]) && std::llabs(g.c - ts[i].c) <= 1);
              for (const Lin& g : gout) other = other || (lpEq(g, ts[i]) && std::llabs(g.c - ts[i].c) <= 1);
              if (other && !mine) continue;
              o.push_back(ts[i]);
              if (dIn && i < dIn->size()) od.push_back((*dIn)[i]);
            }
            if (dOut) *dOut = std::move(od);
            return o;
          };
          std::vector<int> dq;
          std::vector<Lin> lt = fits(loopTerms, &loopDepths, &dq);
          const std::vector<Lin> lt0 = lt;
          const std::vector<int> dq0 = dq;
          // when the search with these fails, again with them ordered: the loops' guards first (`k <=
          // i` before `i != 0`), then the other tests inside loops, those that leave an inner loop
          // last (what is left after a loop is rarely a potential, and the terms are capped)
          if (dq.size() == lt.size()) {
            std::vector<Lin> a[3];
            std::vector<int> d[3];
            for (std::size_t i = 0; i < lt.size(); ++i) {
              const bool guard = std::find(guardTerms.begin(), guardTerms.end(), lt[i]) != guardTerms.end();
              const bool stays = std::count(exitTerms.begin(), exitTerms.end(), lt[i]) <
                                 std::count(loopTerms.begin(), loopTerms.end(), lt[i]);
              const int c = guard ? 0 : stays ? 1 : 2;
              a[c].push_back(lt[i]), d[c].push_back(dq[i]);
            }
            for (int c : {1, 2}) a[0].insert(a[0].end(), a[c].begin(), a[c].end()), d[0].insert(d[0].end(), d[c].begin(), d[c].end());
            lt = std::move(a[0]), dq = std::move(d[0]);
          }
          std::map<int, Pot> fixed;
          if (to >= 0 && map[static_cast<std::size_t>(to)] < 0) {
            // no run from the start of the part comes to the cut that ends it: not a chain of parts
            trace += " part " + std::to_string(q) + ": its end is not reached";
            okAll = false;
            break;
          }
          if (to >= 0) fixed[map[static_cast<std::size_t>(to)]] = pots[static_cast<std::size_t>(to)];
          for (std::size_t sl = 2; sl < L + 2; ++sl)  // copies of `return` that a later part found
            if (in[sl] && static_cast<int>(sl) != to && map[sl] >= 0 && assigned[sl]) fixed[map[sl]] = pots[sl];
          // the terms of the potentials given, first: the slots before them carry them (`1992 n` at
          // the cut: `n` among the terms, though no test of the part is `n`)
          {
            std::vector<Lin> given;
            for (const auto& [fsl, fp] : fixed)
              for (const Lin& e : fp.es) {
                std::int64_t g = 0;
                for (std::int64_t v : e.sv) g = std::gcd(g, std::llabs(v));
                for (std::int64_t v : e.lv) g = std::gcd(g, std::llabs(v));
                if (g == 0 || e.c % g != 0) continue;
                Lin t = e;
                for (std::int64_t& v : t.sv) v /= g;
                for (std::int64_t& v : t.lv) v /= g;
                t.c /= g;
                while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
                while (!t.lv.empty() && t.lv.back() == 0) t.lv.pop_back();
                if (std::find(given.begin(), given.end(), t) == given.end() &&
                    std::find(lt.begin(), lt.end(), t) == lt.end())
                  given.push_back(t);
              }
            if (!given.empty() && dq.size() == lt.size()) {
              lt.insert(lt.begin(), given.begin(), given.end());
              dq.insert(dq.begin(), given.size(), 0);
            }
          }
          // the variables of one value where runs enter the part (`x <= v` and `-x <= -v`)
          std::map<std::size_t, std::int64_t> values;
          {
            std::map<std::size_t, std::int64_t> hi, lo;
            for (const Lin& e : entryP) {
              if (!std::all_of(e.lv.begin(), e.lv.end(), [](std::int64_t v) { return v == 0; })) continue;
              std::size_t nz = 0, x = 0;
              for (std::size_t i = 0; i < e.sv.size(); ++i)
                if (e.sv[i] != 0) ++nz, x = i;
              if (nz != 1 || std::llabs(e.sv[x]) != 1) continue;
              if (e.sv[x] == 1) hi[x] = -e.c;
              else lo[x] = e.c;
            }
            for (const auto& [x, v] : hi)
              if (const auto it = lo.find(x); it != lo.end() && it->second == v) values[x] = v;
            for (const auto& [x, v] : consts) values[x] = v;
          }
          // the variables some fact constrains where runs enter (the others are assigned only inside
          // the part)
          std::set<std::size_t> seenAt;
          for (const Lin& e : entryP)
            for (std::size_t i = 0; i < e.sv.size(); ++i)
              if (e.sv[i] != 0) seenAt.insert(i);
          for (const auto& [x, v] : values) seenAt.insert(x);
          if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '2') {
            std::string t;
            for (std::size_t x : seenAt) t += " x" + std::to_string(x);
            std::fprintf(stderr, "[graph] by parts, part %zu: constrained where runs enter:%s\n", q, t.c_str());
          }
          std::string why;
          std::optional<SegResult> rq;
          bool rqByConst = false;
          // (a part with a part before it: its potential at its start must be linear, to be given)
          auto linAt = [&](const SegResult& x) {
            if (q == 0) return true;
            const Pot& c = x.pots[static_cast<std::size_t>(map[static_cast<std::size_t>(from)])];
            return c.hi.empty() && c.ex.empty() && c.mo.empty() && c.po.empty();
          };
          const std::vector<Lin> lt1 = std::move(lt);
          const std::vector<int> dq1 = std::move(dq);
          for (int order = 0; order < 2 && !(rq && linAt(*rq)); ++order) {
          if (order == 1 && lt1 == lt0) break;
          rq.reset();
          lt = order == 0 ? lt0 : lt1, dq = order == 0 ? dq0 : dq1;
          // the part's search as the refinement for precision does it too (loop terms kept by
          // constant): the smaller number where runs enter the part
          // (and, with loop terms by constant, with the logarithms' terms and the falls of the gaps,
          // as the refinement for precision tries them: a halving loop inside `i += 2`)
          std::vector<int> dqf;
          const std::vector<Lin> ltf = fits(fallTerms, &fallDepths, &dqf);
          // the logarithms without a variable of another part's tests that none of this part's
          // mentions: another part's (`log2(2m / max)` of a later loop that reuses `m`) gives the
          // search facts between cells that the checker's comparisons of logarithms, by position,
          // do not reproduce, and its potential is then refused (`twoNests`: the first nest 4,485
          // instead of 1,926)
          std::set<std::size_t> otherVars;
          for (std::size_t e = 0; e < gb.es.size(); ++e) {
            const GEdgeC& ed = gb.es[e];
            if (ed.cmd->kind != Node::Assume || !reached[ed.src]) continue;
            for (const PExp& g : ed.cmd->gs)
              for (std::size_t x = 0; x < g.sv.size(); ++x)
                if (g.sv[x] != 0 && !tv.count(x)) otherVars.insert(x);
          }
          std::vector<LogQuot> partLogs;
          for (const auto& l : logTerms) {
            bool in = true;
            for (const Lin* e : {&l.first, &l.second})
              for (std::size_t x = 0; x < e->sv.size(); ++x) in = in && (e->sv[x] == 0 || !otherVars.count(x));
            if (in) partLogs.push_back(l);
          }
          const bool withLogs = !partLogs.empty() || !ltf.empty();
          // (with quotients, the variant with the logarithms first, the others only without it)
          for (int vi = 0; vi < (withLogs ? 3 : 2); ++vi) {
            const int variant = (gStride || gDeep) && withLogs ? (vi + 2) % 3 : vi;
            if ((gStride || gDeep) && rq) break;
            const bool byConst = variant > 0;
            const FixedSlotsScope fs(fixed, values, q + 1 < P || gStride || gDeep ? units : 1, &seenAt);
            std::optional<LoopConstsScope> lc;
            if (byConst) lc.emplace();
            std::optional<LogTermsScope> logs;
            std::vector<Lin> ltv = lt;
            std::vector<int> dqv = dq;
            if (variant == 2) {
              if (!partLogs.empty()) logs.emplace(partLogs);
              if (dqf.size() == ltf.size() && dqv.size() == ltv.size())
                for (std::size_t i = 0; i < ltf.size(); ++i)
                  if (std::find(ltv.begin(), ltv.end(), ltf[i]) == ltv.end()) ltv.push_back(ltf[i]), dqv.push_back(dqf[i]);
            }
            std::string w2;
            std::optional<SegResult> rc = synthesizeSegments(ps, n, entryP, byConst ? &w2 : &why, contracts, ltv,
                                                             fits(testTerms, nullptr, nullptr), false,
                                                             fits(constTerms, nullptr, nullptr),
                                                             fits(elimTerms, nullptr, nullptr), dqv);
            const char* how = variant == 2 ? " with logarithms and falls" : byConst ? " with loop terms by constant" : "";
            if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1' && (!rc || !rq))
              std::fprintf(stderr, "[graph] by parts, part %zu%s: %s\n", q, how,
                           rc ? (rc->numeric ? std::to_string(rc->numeric->first).c_str() : "found") : (byConst ? w2 : why).c_str());
            if (!rc) continue;
            if (!rq) { rq = std::move(rc), rqByConst = byConst; continue; }
            // the number where runs enter the part, for the comparison only: also when the divisor
            // could not go into the entry's constant (the entry a loop's head: no `numeric`)
            auto partNum = [&](const SegResult& x) -> std::optional<long double> {
              if (x.numeric) return static_cast<long double>(x.numeric->first);
              if (const auto nb = numericBound(entryP, x.potential))
                return static_cast<long double>(nb->first) / static_cast<long double>(std::max<std::uint64_t>(1, x.scale));
              if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
                std::fprintf(stderr, "[graph] by parts, no number for %s / %llu\n", potString(x.potential, {}).c_str(),
                             static_cast<unsigned long long>(x.scale));
              return std::nullopt;
            };
            const std::optional<long double> a = partNum(*rq), z = partNum(*rc);
            const bool lower = linAt(*rc) != linAt(*rq) ? linAt(*rc) : z && (!a || *z < *a);
            if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
              std::fprintf(stderr, "[graph] by parts, part %zu%s: %s against %s%s\n", q, how,
                           z ? std::to_string(static_cast<double>(*z)).c_str() : "?",
                           a ? std::to_string(static_cast<double>(*a)).c_str() : "?", lower ? ", kept" : "");
            if (lower) rq = std::move(rc), rqByConst = byConst;
          }
          }
          const Pot* cutPot = rq ? &rq->pots[static_cast<std::size_t>(q == 0 ? 0 : map[static_cast<std::size_t>(from)])] : nullptr;
          // a finer divisor than the later parts' (a multiple of it): the potential given at the cut,
          // multiplied to it
          std::uint64_t f = 1;
          if (rq && q + 1 < P) {
            if (rq->scale % units != 0) rq.reset();
            else f = rq->scale / units;
          }
          if (f > 1)
            for (auto& [fs, fp] : fixed)
              if (!scalePotBy(fp, f)) rq.reset();  // (numbers beyond 64 bits)
          const bool plain = rq &&
                             (q == 0 || (cutPot->hi.empty() && cutPot->ex.empty() && cutPot->mo.empty() &&
                                         cutPot->po.empty()));
          bool kept1 = plain;
          for (const auto& [fsl, fp] : fixed)
            kept1 = kept1 && static_cast<std::size_t>(fsl) < rq->pots.size() && same(rq->pots[static_cast<std::size_t>(fsl)], fp);
          trace += " part " + std::to_string(q) + " (" + std::to_string(ps.size()) + " segments): " +
                   (kept1 ? "found" : rq ? (plain ? "another potential at the cut" : "not linear") : why) +
                   (kept1 && q > 0 ? " [" + showPot(*cutPot) + "]" : std::string());
          if (!kept1 && plain && rq && to >= 0)
            if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1') {
              auto show = [](const Pot& x) {
                std::string t = std::to_string(x.k);
                for (const Lin& e : x.es) t += " + max(0, " + linString(e, {}) + ")";
                for (const LgTermC& g : x.lg) t += " + " + std::to_string(g.q) + " log" + std::to_string(g.base) + "(" + linString(g.e, {}) + (isOne(g.d) ? "" : " / " + linString(g.d, {})) + ")";
                if (!x.po.empty() || !x.ex.empty() || !x.mo.empty() || !x.hi.empty()) t += " + ...";
                return t;
              };
              for (const auto& [fsl, fp] : fixed)
                std::fprintf(stderr, "[graph] by parts: given %s, found %s\n", show(fp).c_str(),
                             show(rq->pots[static_cast<std::size_t>(fsl)]).c_str());
            }
          if (!kept1) { okAll = false; break; }
          if (f > 1) {
            // the later parts again, every slot given, with the finer divisor
            std::set<std::size_t> times;  // the slots multiplied (a cut is in two parts)
            for (Done& dn : done) {
              // the part's two cut copies given (where it starts, which the part before it was given,
              // and where it ends); its other potentials found again (fixing them all would make a
              // comparison of each slot that the search defines from the next one)
              std::map<int, Pot> all, want;
              for (std::size_t sl = 0; sl < L + 2; ++sl)
                if (dn.in[sl] && dn.map[sl] >= 0 && dn.map[sl] != 1 && times.insert(sl).second && !scalePotBy(pots[sl], f)) okAll = false;
              if (!okAll) break;
              // (the search is deterministic: given only the cut that ends it, it finds again the
              // potentials it found, now in the finer units; the one where it starts is checked)
              if (dn.from >= 2) want[dn.map[static_cast<std::size_t>(dn.from)]] = pots[static_cast<std::size_t>(dn.from)];
              if (dn.to >= 0) all[dn.map[static_cast<std::size_t>(dn.to)]] = pots[static_cast<std::size_t>(dn.to)];
              std::string w3;
              std::optional<SegResult> again;
              {
                const FixedSlotsScope fs(all, dn.values, rq->scale);
                std::optional<LoopConstsScope> lc;
                if (dn.byConst) lc.emplace();
                again = synthesizeSegments(dn.ps, dn.n, dn.entryP, &w3, contracts, dn.lt, dn.tt, false, dn.ct, dn.et, dn.dq);
              }
              bool same2 = again && again->scale == rq->scale;
              for (const auto& [sl2, pt] : all) same2 = same2 && same(again->pots[static_cast<std::size_t>(sl2)], pt);
              for (const auto& [sl2, pt] : want) same2 = same2 && same(again->pots[static_cast<std::size_t>(sl2)], pt);
              for (std::size_t sl = 2; sl < L + 2 && same2; ++sl)  // (and the copies of `return` given before)
                if (dn.in[sl] && dn.map[sl] >= 0 && shared(sl) && static_cast<int>(sl) != dn.to)
                  same2 = same(again->pots[static_cast<std::size_t>(dn.map[sl])], pots[sl]);
              if (same2)  // the part's own potentials, found again
                for (std::size_t sl = 0; sl < L + 2; ++sl)
                  if (dn.in[sl] && dn.map[sl] >= 0 && dn.map[sl] != 1 && static_cast<int>(sl) != dn.to)
                    pots[sl] = again->pots[static_cast<std::size_t>(dn.map[sl])];
              if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
                std::fprintf(stderr, "[graph] by parts: a later part again with divisor %llu: %s\n",
                             static_cast<unsigned long long>(rq->scale), same2 ? "made" : again ? "other potentials" : w3.c_str());
              if (!same2) { okAll = false; break; }
              for (std::size_t i = 0; i < dn.of.size(); ++i) progs[dn.of[i]] = again->progs[i];
            }
            if (!okAll) break;
          }
          units = rq->scale;
          for (std::size_t sl = 0; sl < L + 2; ++sl)
            if (in[sl] && static_cast<int>(sl) != to && map[sl] >= 0 && !assigned[sl])
              pots[sl] = rq->pots[static_cast<std::size_t>(map[sl])], assigned[sl] = true;
          for (std::size_t i = 0; i < of.size(); ++i) progs[of[i]] = rq->progs[i];
          calls.insert(rq->calls.begin(), rq->calls.end());
          clock = clock || rq->clockStopped;
          done.push_back(Done{ps, n, entryP, map, of, in, to, lt, fits(testTerms, nullptr, nullptr),
                              fits(constTerms, nullptr, nullptr), fits(elimTerms, nullptr, nullptr), dq, rqByConst, from, values});
          if (q == 0) first = std::move(rq);
        }
        if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "[graph] by parts, %zu cuts:%s\n", kept.size(), trace.c_str());
        if (okAll && first) {
          SegResult m = std::move(*first);
          m.pots = std::move(pots);
          m.progs = std::move(progs);
          m.calls = std::move(calls);
          m.clockStopped = clock;
          m.scale = units;
          r = std::move(m);
        }
      }
    }
    if (gDeep && !r) r = whole();
    // The loops' own guards as the only terms: the tests on data that a loop's body makes (`x <= width - 16`)
    // bring terms of unknown sign, which double the cases of every comparison; a nest of counting loops
    // needs none of them (TACLeBench mpeg2, eight such tests inside four loops). After the search by parts,
    // whose bounds are lower where it finds one (`twoNests`).
    if (!r && !gDeep && !light && !relaxed && !guardTerms.empty() && guardTerms.size() < loopTerms.size() &&
        !std::getenv("CROSSCHECK_NO_GUARDS_ONLY")) {
      std::string w;
      const LinearOnlyScope linear;
      r = synthesizeSegments(segs, static_cast<int>(L + 2), pre, &w, contracts, guardTerms, {}, light, {}, guardTerms, {}, relaxed, rec);
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[graph] with the loops' guards alone: %s\n", r ? "found" : w.c_str());
    }
    (r ? gFoundOnce : gFailedOnce) = true;
    if (r && !alone.empty()) {
      std::fprintf(stderr, "ALONE CHECK FAILED\n");
      if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); f && *f)
        if (std::FILE* o = std::fopen(f, "a")) std::fprintf(o, "ALONE CHECK FAILED\n"), std::fclose(o);
    }
    if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); f && *f)  // each attempt, for the limits of the search
      if (std::FILE* o = std::fopen(f, "a")) {
        std::size_t np = 0;
        for (const auto& p : preds) np += p.size();
        std::fprintf(o, "graph attempt: %zu nodes, %zu predicates, %zu copies%s%s, %.2f s: %s\n", N, np, L, light ? ", light" : "",
                     relaxed ? ", relaxed" : "", std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(),
                     r ? "found" : "none");
        std::fclose(o);
        CostLog::get().print();
      }
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1') {
      std::size_t np = 0;
      for (const auto& p : preds) np += p.size();
      std::fprintf(stderr, "[graph] nodes %zu, edges %zu, predicates %zu: %zu copies, %zu segments, %.2f s: %s\n", N, E, np,
                   L, segs.size(),
                   std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(),
                   r ? "found" : awhy.c_str());
    }
    if (!r) return std::nullopt;

    GraphCertResult res;
    GraphCertC& g = res.cert;
    g.pre = pre;
    g.bound = r->potential;
    g.scale = r->scale;
    for (std::size_t u = 0; u < C; ++u)
      if (live[u]) g.nodes.push_back(GNodeC{srcOf[u], inv[u], r->pots[slotOf(u)]});
    // the tree over the predicates of `v`, from the leaves in the order of the signs
    std::function<std::shared_ptr<const GTreeC>(const std::vector<LeafInfo>&, std::size_t, std::size_t, std::size_t)>
        tree = [&](const std::vector<LeafInfo>& ls, std::size_t v, std::size_t i, std::size_t sg) -> std::shared_ptr<const GTreeC> {
      auto t = std::make_shared<GTreeC>();
      if (i == preds[v].size()) {
        const LeafInfo& l = ls[sg];
        t->kind = l.dead ? GTreeC::Dead : GTreeC::Leaf;
        t->v = l.target;
        t->cert = r->progs[l.seg];
        return t;
      }
      t->kind = GTreeC::Split;
      t->g = preds[v][i];
      t->t = tree(ls, v, i + 1, sg << 1);
      t->f = tree(ls, v, i + 1, (sg << 1) | 1);
      return t;
    };
    g.entry = tree(entryLeaves, 0, 0, 0);
    for (const CopyEdge& ce : ces)
      g.copies.push_back(GCopyC{idx[ce.copy], edgeNo(ce.edge), tree(ce.ls, gb.es[ce.edge].dst, 0, 0)});
    for (const auto& [u, sgi] : exits) g.exits.push_back({idx[u], r->progs[sgi]});
    res.numeric = r->numeric;
    res.arrays = own;
    res.calls = r->calls;
    res.copies = L;
    res.edges = E;
    return res;
  };

  // A refinement for precision, once a certificate is found: copies by the sign of tests whose
  // variables nothing writes from the test on, (a) a test inside a loop that the loop does not
  // change (loop unswitching: a direction fixed on entry, `if (fwd > 0) ++i; else --i;`), and
  // (b) a test outside loops that decides a later one on every path between them (`ix < 2^27`
  // before `ix < 0x3e99999a`, the paths joined in between), and with (c) below; searched light, kept only if its
  // bound is lower (the number, else with every variable at 100 and 1000)
  // whether `r`'s bound is lower than `r0`'s: the number, else with every variable at 100 and 1000
  // (a bound a few units higher on small inputs and lower in its growth is lower)
  const PotWeights weights = potWeights(pre);
  auto betterThan = [&](const GraphCertResult& r0, const GraphCertResult& r) -> bool {
    if (r0.numeric && r.numeric) return r.numeric->first < r0.numeric->first;
    return lowerAtPoints(r0.cert.bound, r0.cert.scale, r.cert.bound, r.cert.scale, weights);
  };
  // an attempt; when its linear searches took whole coefficients that cost more than their
  // fractions, again with the fractions over their common denominator (the certificate's divisor),
  // kept when lower (`i - j >= 1` under `j++; i--`: 7/2 per unit of the gap, not 4)
  auto attempt = [&](const std::vector<std::vector<PExp>>& preds, std::string& awhy,
                     bool light, bool relaxed = false) -> std::optional<GraphCertResult> {
    if (gProbe && gForever != 0) return std::nullopt;  // answered
    if (gBest) return std::nullopt;                    // no lower bound exists for this graph
    wholeLost(true);
    std::optional<GraphCertResult> r = attemptRaw(preds, awhy, light, relaxed);
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); r && d && *d == '1')
      std::fprintf(stderr, "[graph]   bound %s\n", boundText(r->cert.bound, r->cert.scale).c_str());
    if (r && wholeLost(true)) {
      std::string wf;
      std::optional<GraphCertResult> rf;
      {
        FractionsScope fr;
        rf = attemptRaw(preds, wf, light, relaxed);
      }
      if (std::getenv("CROSSCHECK_GRAPH_DEBUG"))
        std::fprintf(stderr, "[graph] the same attempt with fractions: %s\n",
                            !rf ? "none" : betterThan(*r, *rf) ? "kept" : "not lower");
      if (rf && betterThan(*r, *rf)) r = std::move(rf);
    }
    wholeLost(true);  // (the flag is per attempt)
    if (r && r->numeric && !r->arrays && !arrays && !rec && !std::getenv("CROSSCHECK_NO_TIES") &&
        (!gTied || r->numeric->first < gTied->numeric->first ||
         (r->numeric->first == gTied->numeric->first && lowerWithin(gTied->cert, r->cert))))
      gTied = *r;
    if (r && !r->arrays && !arrays && !rec && !std::getenv("CROSSCHECK_NO_TIGHT_RUN")) {
      std::vector<RunEdge> es(E);
      for (std::size_t i = 0; i < E; ++i) es[edgeNo(i)] = RunEdge{gb.es[i].src, gb.es[i].dst, gb.es[i].cmd};
      const auto tb = std::chrono::steady_clock::now();
      std::string note;
      const std::optional<RunGap> gap = runGap(r->cert, es, contracts, r->numeric ? std::optional<std::uint64_t>(r->numeric->first) : std::nullopt, &note);
      gBest = gap && gap->gap <= kGapUnits + gap->of / kGapShare;
      if (gap) note = "gap " + std::to_string(gap->gap) + " of " + std::to_string(gap->of) + ", " + note;
      const double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - tb).count();
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[graph] a run that reaches the bound: %s (%s; %.2f s)\n", gBest ? "found" : "none found", note.c_str(), sec);
      if (const char* f = std::getenv("CROSSCHECK_CLOCK_LOG"); f && *f)
        if (std::FILE* o = std::fopen(f, "a")) std::fprintf(o, "tight run: %s, %s, %.2f s\n", gBest ? "yes" : "no", note.c_str(), sec), std::fclose(o);
    }
    return r;
  };
  auto refine = [&](GraphCertResult r0) -> GraphCertResult {
    std::vector<std::optional<std::set<std::size_t>>> wr(E);
    for (std::size_t i = 0; i < E; ++i) wr[i] = writesOf(*gb.es[i].cmd, contracts);
    auto varsOf = [](const PExp& g) {
      std::set<std::size_t> v;
      for (std::size_t k = 0; k < g.sv.size(); ++k)
        if (g.sv[k] != 0) v.insert(k);
      return v;
    };
    // whether no edge among `nodes` (both ends in it) writes a variable of `vs`
    auto keeps = [&](const std::vector<bool>& nodes, const std::set<std::size_t>& vs) {
      for (std::size_t i = 0; i < E; ++i) {
        if (!nodes[gb.es[i].src] || !nodes[gb.es[i].dst] || !reached[gb.es[i].src]) continue;
        if (!wr[i]) return false;
        for (std::size_t x : vs)
          if (wr[i]->count(x)) return false;
      }
      return true;
    };
    auto sameTest = [](const PExp& a, const PExp& b) {
      const PExp nb = negG(b);
      return (a.sv == b.sv && a.c == b.c) || (a.sv == nb.sv && a.c == nb.c);
    };
    std::vector<std::vector<PExp>> preds(N);
    std::size_t npreds = 0, nnodes = 0;
    auto add = [&](const std::vector<bool>& nodes, const PExp& g) {
      std::size_t n = 0;
      for (std::size_t v = 0; v < N; ++v) {
        if (!nodes[v] || !reached[v]) continue;
        bool seen = false;
        for (const PExp& q : preds[v]) seen = seen || sameTest(q, g);
        if (!seen && preds[v].size() < 2) ++n;
      }
      if (n == 0 || npreds >= kRefinePreds || nnodes + n > kRefineNodes) return;
      for (std::size_t v = 0; v < N; ++v) {
        if (!nodes[v] || !reached[v]) continue;
        bool seen = false;
        for (const PExp& q : preds[v]) seen = seen || sameTest(q, g);
        if (!seen && preds[v].size() < 2) preds[v].push_back(g);
      }
      ++npreds;
      nnodes += n;
    };
    std::vector<const GEdgeC*> tests;
    for (const GEdgeC& e : gb.es)
      if (e.cmd->kind == Node::Assume && e.cmd->gs.size() == 1 && reached[e.src] && !e.cmd->gs[0].sv.empty()) tests.push_back(&e);
    // (a) tests a loop does not change
    for (const GEdgeC* e : tests) {
      if (sccSize[scc[e->src]] < 2 || scc[e->src] != scc[e->dst]) continue;
      std::vector<bool> nodes(N, false);
      for (std::size_t v = 0; v < N; ++v) nodes[v] = scc[v] == scc[e->src];
      if (keeps(nodes, varsOf(e->cmd->gs[0]))) add(nodes, e->cmd->gs[0]);
    }
    // (b) a test outside loops that decides a later one: the nodes after it that reach the later one
    auto reach = [&](std::size_t from, bool forward) {
      std::vector<bool> r(N, false);
      std::vector<std::size_t> st{from};
      r[from] = true;
      while (!st.empty()) {
        const std::size_t u = st.back();
        st.pop_back();
        for (std::size_t i = 0; i < E; ++i) {
          const std::size_t a = forward ? gb.es[i].src : gb.es[i].dst, b = forward ? gb.es[i].dst : gb.es[i].src;
          if (a == u && !r[b]) r[b] = true, st.push_back(b);
        }
      }
      return r;
    };
    for (const GEdgeC* e1 : tests) {
      if (sccSize[scc[e1->src]] > 1) continue;
      const PExp& g1 = e1->cmd->gs[0];
      const std::vector<bool> after = reach(e1->src, true);
      for (const GEdgeC* e2 : tests) {
        if (e2 == e1 || !after[e2->src] || e2->src == e1->src || sccSize[scc[e2->src]] > 1) continue;
        const PExp& g2 = e2->cmd->gs[0];
        if (sameTest(g1, g2)) continue;
        const Assn a1{toLin(g1)}, b1{toLin(negG(g1))};
        const Lin l2 = toLin(g2), n2 = toLin(negG(g2));
        if (!(farkas(a1, l2) || farkas(a1, n2) || farkas(b1, l2) || farkas(b1, n2))) continue;
        const std::vector<bool> before = reach(e2->src, false);
        std::vector<bool> nodes(N, false);
        bool joined = false;
        for (std::size_t v = 0; v < N; ++v) {
          nodes[v] = after[v] && before[v] && v != e1->src;
          joined = joined || (nodes[v] && indeg[v] > 1);
        }
        if (!joined) continue;  // no join between them: each path keeps the earlier test
        std::set<std::size_t> vs = varsOf(g1);
        for (std::size_t x : varsOf(g2)) vs.insert(x);
        if (keeps(nodes, vs)) add(nodes, g1);
      }
    }
    // (c) the terms of the tests of two loops with the same linear part and different constants kept
    // apart (`20 - f` and `8 - f`: else the second loop is paid from `20 - f`)
    // and each loop term less one, with the credit of a matched term of smaller constant (a loop
    // pays its iterations from its term at the test, so the constant at its head is not the cost of
    // one iteration)
    const bool loopConsts = !loopTerms.empty();
    // (d) the logarithms of what is divided (`logTerms`)
    const bool dbg = std::getenv("CROSSCHECK_GRAPH_DEBUG") != nullptr;
    if (dbg)
      std::fprintf(stderr, "[graph] refinement for precision: %zu predicates on %zu nodes%s\n", npreds, nnodes,
                   loopConsts ? ", loop terms by constant" : "");
    if (npreds == 0 && !loopConsts && logTerms.empty() && fallTerms.empty()) return r0;
    std::string w;
    std::optional<GraphCertResult> r;
    const std::vector<LogQuot>* fromLogs = nullptr;  // (the logarithms' terms that gave the lower bound)
    bool logsFound = false;  // (the logarithms' terms gave a certificate, lower or not)
    {
      std::optional<LoopConstsScope> scope;
      if (loopConsts) scope.emplace();
      r = attempt(preds, w, true);
      if (!logTerms.empty()) {
        LogTermsScope logs(logTerms);
        std::string wl;
        std::optional<GraphCertResult> rl = attempt(preds, wl, true);
        if (dbg) std::fprintf(stderr, "[graph] refinement for precision with logarithms: %s\n", rl ? "found" : wl.c_str());
        logsFound = rl.has_value();
        if (rl && (!r || betterThan(*r, *rl))) r = std::move(rl), fromLogs = &logTerms;
      }
      if (!baseLogs.empty()) {
        LogTermsScope logs(baseLogs);
        std::string wl;
        std::optional<GraphCertResult> rl = attempt(preds, wl, true);
        const bool better = rl && (!r || betterThan(*r, *rl));
        if (dbg) std::fprintf(stderr, "[graph] refinement for precision with logarithms of other bases: %s\n",
                              !rl ? wl.c_str() : better ? "kept" : "not lower");
        if (better) r = std::move(rl), fromLogs = &baseLogs;
      }
    }
    if (!r && loopConsts && npreds > 0) r = attempt(preds, w, true);
    if (dbg && !r) std::fprintf(stderr, "[graph] refinement for precision: none (%s)\n", w.c_str());
    if (dbg && r && r0.numeric && r->numeric)
      std::fprintf(stderr, "[graph] refinement for precision: %llu against %llu\n", (unsigned long long)r->numeric->first,
                   (unsigned long long)r0.numeric->first);
    bool lower = r && betterThan(r0, *r);
    if (dbg && r) std::fprintf(stderr, "[graph] refinement for precision: %s\n", lower ? "kept" : "not lower");
    // again with the gaps plus what one iteration takes from them (`fallTerms`: `i - j + 1` when
    // `i - j` falls by 2), with the logarithms' terms when they gave the lower bound (a halving
    // loop inside `i += 2`: `101 - i`, as `i <= 99` is all the invariant knows), kept when lower
    if (!fallTerms.empty()) {
      std::optional<GraphCertResult> rf;
      {
        std::optional<LoopConstsScope> scope;
        if (loopConsts) scope.emplace();
        std::optional<LogTermsScope> logs;
        if (lower && fromLogs) logs.emplace(*fromLogs);
        withFall = true;
        std::string wf;
        rf = attempt(preds, wf, true);
        withFall = false;
      }
      // (and with the logarithms' terms when they gave a certificate that was not lower: which of
      // the first searches is lower depends on the solvers' choices, Z3 4.8 or 5.1)
      if (logsFound && !(lower && fromLogs)) {
        std::optional<GraphCertResult> rfl;
        {
          std::optional<LoopConstsScope> scope;
          if (loopConsts) scope.emplace();
          LogTermsScope logs(logTerms);
          withFall = true;
          std::string wf;
          rfl = attempt(preds, wf, true);
          withFall = false;
        }
        if (dbg) std::fprintf(stderr, "[graph] refinement for precision with the falls of the gaps and the logarithms: %s\n",
                              rfl ? "found" : "none");
        if (rfl && (!rf || betterThan(*rf, *rfl))) rf = std::move(rfl);
      }
      const GraphCertResult& best = lower ? *r : r0;
      const bool better = rf && betterThan(best, *rf);
      if (dbg) std::fprintf(stderr, "[graph] refinement for precision with the falls of the gaps: %s\n",
                            !rf ? "none" : better ? "kept" : "not lower");
      if (better && !lower) return std::move(*rf);
      if (better) r = std::move(rf);
    }
    // with the loops' guards first among the loop terms (`guardsFirst`), kept when lower
    if (!guardsFirst.empty()) {
      std::swap(loopTerms, guardsFirst), std::swap(loopDepths, guardsFirstDepths);
      std::optional<GraphCertResult> rg;
      {
        LoopConstsScope scope;
        std::string wg;
        rg = attempt(preds, wg, true);
      }
      std::swap(loopTerms, guardsFirst), std::swap(loopDepths, guardsFirstDepths);
      const GraphCertResult& best = lower ? *r : r0;
      const bool better = rg && betterThan(best, *rg);
      if (dbg) std::fprintf(stderr, "[graph] refinement for precision with the guards first: %s\n",
                            !rg ? "none" : better ? "kept" : "not lower");
      if (better) r = std::move(rg), lower = true;
    }
    // when that gives nothing lower: again with terms paid by larger terms (`DominanceScope`; tried
    // with the usual search first, whose optimum it may move)
    if (!lower && loopConsts) {
      std::optional<GraphCertResult> rd;
      {
        LoopConstsScope scope;
        DominanceScope dom;
        std::string wd;
        rd = attempt(preds, wd, true);
      }
      if (rd && betterThan(r0, *rd)) {
        if (dbg) std::fprintf(stderr, "[graph] refinement for precision with larger terms: kept\n");
        return std::move(*rd);
      }
    }
    // when that gives nothing lower: copies of a loop's nodes by the sign of one of its tests, as
    // when every search fails (a loop test `x >= 0 || y >= 0`: its two ways into the body join, and
    // the join keeps neither fact; `Parallel`), the lowest kept when lower
    // (skipped where a search of this function already ran into its clock: the copies only make
    // the programs larger; and stopped at the first attempt that does)
    if (!lower && searchClockStops() == stops0) {
      std::vector<std::pair<std::size_t, PExp>> sp;
      for (const GEdgeC& e : gb.es) {
        if (e.cmd->kind != Node::Assume || e.cmd->gs.size() != 1 || !reached[e.src]) continue;
        if (sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
        const PExp& g = e.cmd->gs[0];
        bool seen = false;
        for (const auto& [c, q] : sp) seen = seen || (c == scc[e.src] && sameTest(q, g));
        if (!seen && sp.size() < kSplits) sp.push_back({scc[e.src], g});
      }
      std::optional<GraphCertResult> best;
      for (const auto& [c, g] : sp) {
        if (searchClockStops() != stops0) break;
        std::vector<std::vector<PExp>> pp(N);
        for (std::size_t v = 0; v < N; ++v)
          if (scc[v] == c) pp[v] = {g};
        std::string ws;
        std::optional<GraphCertResult> rs;
        {
          LinearOnlyScope lin;  // (the other searches ran already on the copies' failures; here they cost too much)
          rs = attempt(pp, ws, true);
        }
        if (rs && betterThan(best ? *best : r0, *rs)) best = std::move(rs);
      }
      if (dbg) std::fprintf(stderr, "[graph] refinement for precision by the signs of loop tests: %s\n", best ? "kept" : "not lower");
      if (best) return std::move(*best);
    }
    if (!lower) return r0;
    return std::move(*r);
  };

  // First the graph as it is; then, for a loop, copies of its nodes by the sign of one of its
  // tests (control-flow refinement: the copy a run is in is chosen by the test after each edge)
  std::vector<std::vector<PExp>> none(N);
  std::string w0;
  const Assn cands0 = cands;
  // A bound with products: the relaxed linear search of the last attempt too, kept when lower (it
  // runs only after every other search fails, and a product found earlier hid a linear bound:
  // `xdr3dfcoord`)
  auto hasProducts = [](const GraphCertResult& r0) {
    return std::any_of(r0.cert.bound.po.begin(), r0.cert.bound.po.end(), [](const auto& t) {
      return std::count_if(t.second.begin(), t.second.end(), [](const Lin& f) {
               return std::any_of(f.sv.begin(), f.sv.end(), [](std::int64_t v) { return v != 0; }) ||
                      std::any_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v != 0; });
             }) >= 2;
    });
  };
  auto withLinear = [&](GraphCertResult r0) -> GraphCertResult {
    if (!hasProducts(r0) || constTerms.empty()) return r0;
    const Assn keep = cands;
    const bool keepPairs = retryPairs;
    cands = cands0;
    retryPairs = false;
    std::string w;
    std::optional<GraphCertResult> rl = attempt(none, w, false, true);
    cands = keep;
    retryPairs = keepPairs;
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] linear search after a bound with products: %s\n",
                   !rl ? w.c_str() : betterThan(r0, *rl) ? "kept" : "not lower");
    if (rl && betterThan(r0, *rl)) return std::move(*rl);
    return r0;
  };
  // the products of summed loop counts (`nestShapes`) in every search with products: the cost of
  // a nest whose inner counts depend on the outer counters, a triangle or more
  // in the components of these loops, no term of a test that leaves its loop (fewer signs, fewer
  // cases): the quotients, the guards and the limits of geometric steps are what a nest needs
  auto dropLeaving = [&](const std::vector<int>& loops) {
      auto gapOf = [&](const PExp& g) {
        Lin t{vsmul(-1, g.sv), {}, 1 - g.c};
        for (const auto& [x, v] : consts)
          if (x < t.sv.size() && t.sv[x] != 0) t.c += t.sv[x] * v, t.sv[x] = 0;
        while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
        return t;
      };
      std::set<std::size_t> comps;
      for (int S : loops)
        for (std::size_t u = 0; u < N; ++u)
          if (loopNodes[static_cast<std::size_t>(S)][u]) comps.insert(scc[u]);
      std::vector<Lin> leave, stay;
      for (std::size_t i = 0; i < E; ++i) {
        if (gb.es[i].cmd->kind != Node::Assume || !reached[gb.es[i].src] || edgeLoop[i] < 0) continue;
        const bool stays = !leavesLoop(gb.es[i]) || !comps.count(scc[gb.es[i].src]);
        for (const PExp& g : gb.es[i].cmd->gs) (stays ? stay : leave).push_back(gapOf(g));
      }
      auto drop = [&](Lin t) {
        while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
        return std::find(leave.begin(), leave.end(), t) != leave.end() && std::find(stay.begin(), stay.end(), t) == stay.end();
      };
      std::vector<Lin> lt;
      std::vector<int> ld;
      for (std::size_t i = 0; i < loopTerms.size(); ++i)
        if (!drop(loopTerms[i])) lt.push_back(loopTerms[i]), ld.push_back(i < loopDepths.size() ? loopDepths[i] : 0);
      loopTerms = std::move(lt), loopDepths = std::move(ld);
      testTerms.erase(std::remove_if(testTerms.begin(), testTerms.end(), drop), testTerms.end());
  };
  if (gDeep) {
    if (nestShapes.empty()) return fail("no nest of three loops");
    std::vector<int> all;
    for (int l : edgeLoop)
      if (l >= 0 && std::find(all.begin(), all.end(), l) == all.end()) all.push_back(l);
    dropLeaving(all);
    NestShapesScope shapes(nestShapes);
    LoopConstsScope lc;
    withFall = true;
    std::string w;
    std::optional<GraphCertResult> r = attempt(none, w, false);
    withFall = false;
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] deep nest, %zu products: %s\n", nestShapes.size(),
                   !r ? w.c_str() : r->numeric ? std::to_string(r->numeric->first).c_str() : "found");
    if (r) return r;
    return fail(w);
  }
  if (gStride) {
    // the products: each quotient times the guard of a loop around the one that it counts (and the
    // guard with what one iteration takes from it): the rounds left times the cost of one
    std::vector<std::vector<Lin>> shapes;
    std::vector<Lin> guards;
    auto sameLinear = [](const Lin& a, const Lin& b) {
      for (std::size_t i = 0; i < std::max(a.sv.size(), b.sv.size()); ++i)
        if (coeff(a.sv, i) != coeff(b.sv, i)) return false;
      return true;
    };
    auto put = [](std::vector<Lin>& v, Lin t) {
      while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
      if (!t.sv.empty() && std::find(v.begin(), v.end(), t) == v.end()) v.push_back(t);
    };
    for (std::size_t i = 0; i < E; ++i) {
      if (gb.es[i].cmd->kind != Node::Assume || !reached[gb.es[i].src] || edgeLoop[i] < 0) continue;
      const std::size_t O = static_cast<std::size_t>(edgeLoop[i]);
      bool around = false;
      for (int S : strideLoops) {
        bool in = static_cast<std::size_t>(S) != O;
        for (std::size_t u = 0; u < N && in; ++u) in = !loopNodes[static_cast<std::size_t>(S)][u] || loopNodes[O][u];
        around = around || in;
      }
      if (!around || !loopNodes[O][gb.es[i].dst] || gb.es[i].dst == gb.es[i].src) continue;
      bool leaves = false;  // (a guard: another edge from the test leaves the loop)
      for (std::size_t k = 0; k < E && !leaves; ++k) leaves = gb.es[k].src == gb.es[i].src && !loopNodes[O][gb.es[k].dst];
      if (!leaves) continue;
      for (const PExp& g : gb.es[i].cmd->gs) {
        Lin t{vsmul(-1, g.sv), {}, 1 - g.c};
        for (const auto& [x, v] : consts)
          if (x < t.sv.size() && t.sv[x] != 0) t.c += t.sv[x] * v, t.sv[x] = 0;
        put(guards, t);
        put(guards, Lin{t.sv, t.lv, t.c - 1});  // the rounds left after this one, inside it
        for (const Lin& w : fallTerms)
          if (sameLinear(w, t)) put(guards, w);
      }
    }
    for (std::size_t c : strideCells)
      for (const Lin& g : guards) {
        std::vector<Lin> fs{Lin{unitVec(c), {}, 0}, g};
        std::sort(fs.begin(), fs.end(), [](const Lin& a, const Lin& b) { return std::tie(a.sv, a.lv, a.c) < std::tie(b.sv, b.lv, b.c); });
        shapes.push_back(std::move(fs));
      }
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      for (const Lin& g : guards) std::fprintf(stderr, "[graph] quotients times %s\n", linString(g, {}).c_str());
    dropLeaving(strideLoops);
    std::vector<Lin> ql;
    for (std::size_t c : strideCells) ql.push_back(Lin{unitVec(c), {}, 0});
    // (constant steps: also the rounds left after this one, so that a round's cost can be paid in parts)
    if (gConstStride)
      for (std::size_t c : strideCells) ql.push_back(Lin{unitVec(c), {}, -1});
    loopTerms.insert(loopTerms.begin(), ql.begin(), ql.end());
    loopDepths.insert(loopDepths.begin(), ql.size(), 0);
    NestShapesScope strideShapes(shapes);
    // the logarithms of a doubled value under a limit that its loop does not change (`max` up to `n`,
    // not `m` up to `max`): each one's cells add facts to every comparison. With constant steps: all.
    std::vector<LogQuot> strideLogs;
    for (const auto& l : logTerms) {
      std::set<std::size_t> loops;
      for (std::size_t x = 0; x < l.second.sv.size(); ++x)
        if (l.second.sv[x] != 0)
          for (const GEdgeC& e : gb.es)
            if (e.cmd->kind == Node::Assign && e.cmd->x == x && sccSize[scc[e.src]] > 1 && scc[e.src] == scc[e.dst]) loops.insert(scc[e.src]);
      bool fixed = !loops.empty();
      for (const GEdgeC& e : gb.es) {
        if (!reached[e.src] || scc[e.src] != scc[e.dst] || !loops.count(scc[e.src])) continue;
        const std::optional<std::set<std::size_t>> w = writesOf(*e.cmd, contracts);
        for (std::size_t x = 0; x < l.first.sv.size() && fixed; ++x) fixed = l.first.sv[x] == 0 || (w && !w->count(x));
      }
      if (fixed || gConstStride) strideLogs.push_back(l);
    }
    logTerms = strideLogs;  // (the search by parts reads them)
    std::optional<GraphCertResult> best;
    for (const bool logs : {true, false}) {
      if (logs && strideLogs.empty()) continue;
      std::optional<LogTermsScope> ls;
      if (logs) ls.emplace(strideLogs);
      std::optional<LoopConstsScope> lc;
      lc.emplace();
      withFall = true;
      std::string w;
      std::optional<GraphCertResult> r = attempt(none, w, false);
      withFall = false;
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[graph] with quotients%s: %s\n", logs ? " and logarithms" : "",
                     !r ? w.c_str() : r->numeric ? std::to_string(r->numeric->first).c_str() : "found");
      if (r && (!best || betterThan(*best, *r))) best = std::move(r);
      if (!r) w0 = w;
      if (best) break;  // (without the logarithms: only when they give nothing)
    }
    if (best) return best;
    return fail(w0);
  }
  NestShapesScope nestScope(nestShapes);
  // the products of two loop terms in larger programs (`LargePairsScope`), where a search refused one
  // for its size: kept when lower than `r0`, if any
  pairsWanted(true);
  termsCut(true);
  auto withLargePairs = [&](std::optional<GraphCertResult> r0) -> std::optional<GraphCertResult> {
    const bool wanted = pairsWanted(true), cut = termsCut(true);
    // (then with more terms, where some were left out: `n - i - 1`, without which a triangle's rounds
    // cost `n (n + 2)`, not `n (n + 1)`; not instead, as the programs may then be too large; only to lower
    // a bound found)
    for (const bool more : {false, true})
    for (const bool byConst : {false, true}) {
      if (!(more ? cut && r0 : wanted) || searchClockStops() != stops0) continue;
      LargePairsScope large(more);
      std::optional<LoopConstsScope> scope;
      if (byConst) scope.emplace();
      std::string w;
      std::optional<GraphCertResult> r = attempt(none, w, true);
      const bool lower = r && (!r0 || betterThan(*r0, *r));
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        std::fprintf(stderr, "[graph] products in larger programs%s%s: %s\n", more ? ", more terms" : "", byConst ? ", loop terms by constant" : "",
                     !r ? w.c_str() : lower ? "kept" : "not lower");
      if (lower) r0 = std::move(r);
    }
    return r0;
  };
  // Loops whose tests' gaps fall by a variable amount that the invariants found keep above a constant
  // (`x -= d` with `d >= 73`): the gap plus the least that one iteration takes from it, less one
  // (`x + 73` for `x >= 0`), as `fallTerms` does for constant steps; a search of its own, kept when lower
  auto withVariableFalls = [&](GraphCertResult r0) -> GraphCertResult {
    std::vector<Lin> terms;
    std::vector<int> depths;
    for (const GEdgeC& t : gb.es) {
      if (t.cmd->kind != Node::Assume || !reached[t.src] || sccSize[scc[t.src]] < 2 || scc[t.src] != scc[t.dst]) continue;
      for (const PExp& g : t.cmd->gs) {
        std::int64_t d = 0;
        bool ok = true, variable = false;
        std::set<std::size_t> seenX;
        for (const GEdgeC& e : gb.es) {
          if (!reached[e.src] || scc[e.src] != scc[t.src] || scc[e.dst] != scc[t.src] || e.cmd->kind != Node::Assign) continue;
          const std::int64_t cx = coeff(g.sv, e.cmd->x);
          if (cx == 0) continue;
          const auto inv = lastInv.find(e.src);
          if (coeff(e.cmd->a.sv, e.cmd->x) != 1 || !seenX.insert(e.cmd->x).second || inv == lastInv.end()) { ok = false; break; }
          // what the assignment adds to the gap `1 - g`, at most
          const Lin by{vsmul(-cx, vadd(e.cmd->a.sv, vsmul(-1, unitVec(e.cmd->x)))), {}, -cx * e.cmd->a.c};
          const bool constant = std::all_of(by.sv.begin(), by.sv.end(), [](std::int64_t v) { return v == 0; });
          const std::optional<std::int64_t> most = constant ? std::optional<std::int64_t>(by.c) : supLin(inv->second, by);
          if (!most || *most < -(std::int64_t(1) << 31) || *most > (std::int64_t(1) << 31)) { ok = false; break; }
          variable = variable || !constant;
          d += *most;
        }
        if (!ok || !variable || d > -2 || terms.size() >= kStepTerms) continue;
        const Lin u{vsmul(-1, g.sv), {}, -g.c - d};
        if (std::find(terms.begin(), terms.end(), u) != terms.end()) continue;
        terms.push_back(u), depths.push_back(std::max(0, edgeDepth[static_cast<std::size_t>(&t - gb.es.data())] - 1));
      }
    }
    if (terms.empty() || searchClockStops() != stops0) return r0;
    const std::vector<Lin> usual = fallTerms;
    const std::vector<int> usualDepths = fallDepths;
    fallTerms.insert(fallTerms.begin(), terms.begin(), terms.end());
    fallDepths.insert(fallDepths.begin(), depths.begin(), depths.end());
    withFall = true;
    // (also with terms paid by any larger term: `x - d + 73` by `x + 73`, with 73 of credit)
    for (const bool larger : {false, true}) {
      std::string w;
      std::optional<GraphCertResult> r;
      {
        LoopConstsScope scope;
        std::optional<DominanceScope> dom;
        if (larger) dom.emplace();
        r = attempt(none, w, true);
      }
      const bool lower = r && betterThan(r0, *r);
      if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
        for (const Lin& u : terms)
          std::fprintf(stderr, "[graph] the least fall of a gap%s: %s: %s\n", larger ? ", larger terms" : "",
                       linString(u, {}).c_str(), !r ? w.c_str() : lower ? "kept" : "not lower");
      if (lower) r0 = std::move(*r);
    }
    withFall = false;
    fallTerms = usual, fallDepths = usualDepths;
    return r0;
  };
  // A bound that adds up two loop terms or more: again with the maximum of two of them, `max(0, n - x, m - y)`
  // for a loop that goes on while `x < n` or `y < m`, which no sum of terms equals; kept when lower
  auto withMaxima = [&](std::optional<GraphCertResult> r0) -> std::optional<GraphCertResult> {
    static const bool off = std::getenv("CROSSCHECK_NO_MAXIMA") != nullptr;
    if (off || !r0 || N > kMaxNodes || rec || searchClockStops() != stops0) return r0;
    if (!r0->cert.bound.ex.empty() || !r0->cert.bound.lg.empty()) return r0;
    auto open = [](const Lin& f) {
      return std::any_of(f.sv.begin(), f.sv.end(), [](std::int64_t v) { return v != 0; }) ||
             std::any_of(f.lv.begin(), f.lv.end(), [](std::int64_t v) { return v != 0; });
    };
    std::size_t sum = 0;
    for (const Lin& e : r0->cert.bound.es) sum += open(e);
    for (const auto& t : r0->cert.bound.po) sum += std::any_of(t.second.begin(), t.second.end(), open);
    if (sum < 2) return r0;
    std::vector<Lin> forms;
    for (const Lin& t0 : loopTerms) {
      Lin t = t0;
      while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
      if (open(t) && forms.size() < kMaxForms &&
          std::none_of(forms.begin(), forms.end(), [&](const Lin& q) { return q.sv == t.sv && q.lv == t.lv; }))
        forms.push_back(t);
    }
    for (std::size_t i = 0; i < forms.size(); ++i)
      for (std::size_t j = i + 1; j < forms.size(); ++j) {
        if (searchClockStops() != stops0) return r0;
        Lin f = forms[i];
        f.alts = {forms[j]};
        const std::vector<std::vector<Lin>> shapes{{f}};
        MaxTermsScope scope(shapes);
        std::string w;
        std::optional<GraphCertResult> r = attempt(none, w, true);
        const bool lower = r && betterThan(*r0, *r);
        if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
          std::fprintf(stderr, "[graph] the maximum of %s and %s: %s\n", linString(forms[i], {}).c_str(), linString(forms[j], {}).c_str(),
                       !r ? w.c_str() : lower ? "kept" : "not lower");
        if (lower) r0 = std::move(r);
      }
    return r0;
  };
  // Last, the loops' terms and the measures that the analysis found for the loops, with every coefficient
  // chosen by one linear program whose objective is the number under the input ranges, when there is one
  // (the usual linear search prefers small coefficients: `402 (x - y) + 8 x` to `410 x`); kept when lower
  auto withMeasures = [&](std::optional<GraphCertResult> r0) -> std::optional<GraphCertResult> {
    static const bool off = std::getenv("CROSSCHECK_NO_MEASURES") != nullptr;
    if (off || N > kMaxNodes || rec || loopTerms.empty() || searchClockStops() != stops0) return r0;
    if (gMeasures.empty() && !(r0 && r0->numeric)) return r0;
    std::vector<std::vector<Lin>> shapes;
    for (const Lin& t : gMeasures) shapes.push_back({t});
    MaxTermsScope scope(shapes, kGapFactors);
    std::string w;
    std::optional<GraphCertResult> r = attempt(none, w, true);
    const bool lower = r && (!r0 || betterThan(*r0, *r));
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] %zu measures of the loops: %s\n", shapes.size(), !r ? w.c_str() : lower ? "kept" : "not lower");
    return lower ? std::move(r) : std::move(r0);
  };
  // A bound with products where a loop divides or multiplies a value by a constant: again with a
  // logarithm times a loop term (`n log n`: each of the logarithmically many rounds costs `n`, or each of
  // `n` rounds a logarithm), kept when lower
  auto withLogProducts = [&](std::optional<GraphCertResult> r0) -> std::optional<GraphCertResult> {
    static const bool off = std::getenv("CROSSCHECK_NO_LOG_PRODUCTS") != nullptr;
    if (off || !r0 || logTerms.empty() || N > kMaxNodes || rec || !hasProducts(*r0) || searchClockStops() != stops0) return r0;
    auto trim = [](Lin t) {
      while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
      return t;
    };
    auto put = [](std::vector<Lin>& v, Lin t, std::size_t most) {
      if (!t.sv.empty() && v.size() < most && std::find(v.begin(), v.end(), t) == v.end()) v.push_back(std::move(t));
    };
    // the logarithms and the loop terms, also with the values the program assigns (at the entry of an inner
    // loop: `log2 n` after `j = n`, `n` after `j = 0`)
    std::vector<Lin> logs, gaps;
    auto logOf = [&](const Lin& e, const Lin& d, std::int64_t base) {
      Lin f = trim(e);
      f.fn = Lin::Log, f.base = base, f.alts = {trim(d)};
      return f;
    };
    for (const LogQuot& l : logTerms) put(logs, logOf(l.first, l.second, l.base), kLogFactors);
    for (const Lin& t : loopTerms) put(gaps, trim(t), kGapFactors);
    {
      const std::vector<Lin> logs0 = logs, gaps0 = gaps;
      for (const GEdgeC& e : gb.es) {
        if (e.cmd->kind != Node::Assign || !reached[e.src] || coeff(e.cmd->a.sv, e.cmd->x) != 0) continue;
        for (const Lin& l : logs0)
          if (coeff(l.sv, e.cmd->x) != 0 || coeff(l.alts[0].sv, e.cmd->x) != 0)
            put(logs, logOf(subst(Lin{l.sv, l.lv, l.c}, e.cmd->x, e.cmd->a), subst(l.alts[0], e.cmd->x, e.cmd->a), l.base), kLogFactors);
        for (const Lin& t : gaps0)
          if (coeff(t.sv, e.cmd->x) != 0) put(gaps, trim(subst(t, e.cmd->x, e.cmd->a)), kGapFactors);
      }
    }
    std::vector<std::vector<Lin>> shapes;
    for (const Lin& l : logs) {
      shapes.push_back({l});
      for (const Lin& t : gaps) shapes.push_back({l, t});
    }
    MaxTermsScope scope(shapes, kGapFactors);
    std::string w;
    std::optional<GraphCertResult> r = attempt(none, w, true);
    const bool lower = r && betterThan(*r0, *r);
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      std::fprintf(stderr, "[graph] %zu logarithms times %zu loop terms: %s\n", logs.size(), gaps.size(), !r ? w.c_str() : lower ? "kept" : "not lower");
    return lower ? std::move(r) : std::move(r0);
  };
  for (int withPairs = 0; withPairs < (candsPairs.empty() ? 1 : 2); ++withPairs) {
  if (withPairs) cands = candsPairs, retryPairs = true;
  // (the second attempt light throughout: it is for loops whose invariant the first one missed)
  if (auto r = attempt(none, w0, withPairs != 0)) return withMeasures(withLogProducts(withMaxima(withLargePairs(withLinear(withVariableFalls(refine(std::move(*r))))))));
  // the retry with size terms: the first attempt only (on functions that fail, the later ones cost)
  if (gSizeTerms || gLate) return fail(w0);
  if (pairsUseless) break;
  std::vector<std::pair<std::size_t, PExp>> splits;  // component, predicate
  for (const GEdgeC& e : gb.es) {
    if (e.cmd->kind != Node::Assume || e.cmd->gs.size() != 1 || !reached[e.src]) continue;
    if (sccSize[scc[e.src]] < 2 || scc[e.src] != scc[e.dst]) continue;
    const PExp& g = e.cmd->gs[0];
    const PExp ng = negG(g);
    bool seen = false;
    for (const auto& [c, q] : splits)
      seen = seen || (c == scc[e.src] && ((q.sv == g.sv && q.c == g.c) || (q.sv == ng.sv && q.c == ng.c)));
    if (!seen && splits.size() < kSplits) splits.push_back({scc[e.src], g});
  }
  // every test with the usual searches first; then every test again with the open signs split as
  // cases (`SignSplit`): a solution of the second kind for one test would hide a better one of the
  // first kind for a later test
  for (const SignSplit mode : {SignSplit::Off, SignSplit::Only})
    for (const auto& [c, g] : splits) {
      std::vector<std::vector<PExp>> preds(N);
      for (std::size_t v = 0; v < N; ++v)
        if (scc[v] == c) preds[v] = {g};
      std::string w;
      SignSplitScope signs(mode);
      // the copies are for loops whose direction or phase is fixed on entry: a potential per copy
      // without products of multipliers, parameters times a potential, or exponential terms (whose
      // searches may run up to the clock)
      if (auto r = attempt(preds, w, true)) {
        // a bound with products: copies by both atoms of an equality test at once (`if (b)`, whose
        // two atoms `b <= 0`, `-b <= 0` each leave the branch open), kept when lower
        if (hasProducts(*r))
          for (std::size_t i = 0; i < splits.size(); ++i)
            for (std::size_t j = i + 1; j < splits.size(); ++j) {
              const auto& [c1, g1] = splits[i];
              const auto& [c2, g2] = splits[j];
              if (c1 != c2 || g1.sv.size() != g2.sv.size()) continue;
              bool opposite = std::any_of(g1.sv.begin(), g1.sv.end(), [](std::int64_t v) { return v != 0; });
              for (std::size_t k = 0; k < g1.sv.size() && opposite; ++k) opposite = g1.sv[k] == -g2.sv[k];
              if (!opposite) continue;
              std::vector<std::vector<PExp>> pp(N);
              for (std::size_t v = 0; v < N; ++v)
                if (scc[v] == c1) pp[v] = {g1, g2};
              std::string w2;
              std::optional<GraphCertResult> r2 = attempt(pp, w2, true);
              if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
                std::fprintf(stderr, "[graph] copies by both atoms of an equality: %s\n",
                             !r2 ? w2.c_str() : betterThan(*r, *r2) ? "kept" : ("not lower: " + potString(r2->cert.bound, {}, {}) + " / " + std::to_string(r2->cert.scale) + " against " + potString(r->cert.bound, {}, {})).c_str());
              if (r2 && betterThan(*r, *r2)) r = std::move(r2);
            }
        // the copies' entry potentials are added up in the bound (`15 x` under `x < y`, `15 y`
        // under `x >= y`); again with terms paid by larger terms (`DominanceScope`: `15 y` pays
        // `15 x` where `x < y`), kept when lower (TPDB TelAviv-Amir-Minimum)
        {
          std::optional<GraphCertResult> rd;
          {
            DominanceScope dom;
            std::string wd;
            rd = attempt(preds, wd, true);
          }
          if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
            std::fprintf(stderr, "[graph] copies by signs with larger terms: %s\n",
                         !rd ? "none" : betterThan(*r, *rd) ? "kept" : "not lower");
          if (rd && betterThan(*r, *rd)) r = std::move(rd);
        }
        return r;
      }
    }
  }
  // then with the logarithms of what is divided, and of the quotients of loops that multiply
  if (!logTerms.empty()) {
    cands = cands0;
    retryPairs = false;
    LogTermsScope logs(logTerms);
    std::string w;
    if (auto r = attempt(none, w, false)) return r;
  }
  // last, the graph as it is with the relaxed linear search (`synthesizeSegments`)
  if (!constTerms.empty()) {
    cands = cands0;
    retryPairs = false;
    std::string w;
    if (auto r = attempt(none, w, false, true)) return r;
  }
  cands = cands0;
  retryPairs = false;
  if (auto r = withLargePairs(std::nullopt)) return r;
  if (auto r = withMeasures(std::nullopt)) return r;
  return fail(w0);
}

}  // namespace crosscheck::cert
