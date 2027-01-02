// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// The CrossCheck analyser: a symbolic walk over the Clang AST of annotated
// functions that
//   * enforces the real-time profile,
//   * computes a worst-case cost envelope with the tropical (max,+) rules
//     (sequence = sum, branch = max, loop = bound * body),
//   * bounds loops and recursion with affine ranking potentials synthesised by
//     Z3 through Farkas' Lemma.
//
// Extensional layer: program variables are mapped to affine expressions over
// immutable symbols (`State::val`), and path conditions are linear facts over
// those symbols (`State::facts`). A fact, once established on a path, stays
// true on that path because symbols never change.
#include "Analyzer.hpp"
#include "MiniC.hpp"

#include <algorithm>
#include <deque>
#include <cctype>
#include <functional>
#include <map>
#include <numeric>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/GlobalDecl.h"
#include "clang/AST/Mangle.h"
#include "clang/AST/ParentMap.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Stmt.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/Diagnostic.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"

#include "../core/Cert.hpp"
#include "../core/BigLp.hpp"
#include "../core/PolyCert.hpp"
#include "../core/PotSynth.hpp"
#include "../core/GraphCert.hpp"
#include "../core/Cost.hpp"
#include "../core/LinExpr.hpp"
#include "../core/Solver.hpp"

using namespace clang;

namespace crosscheck {

namespace {

// ---------------------------------------------------------------------------
// Cost: abstract units plus the number of self-calls, for the worst path that
// falls through to the next statement and for the worst path that leaves the
// function with `return`. Keeping the two apart makes guard clauses precise:
//   if (c) return a;  rest      costs   cond + max(a, rest),   not  cond + a + rest.
// ---------------------------------------------------------------------------

struct Cost {
  Sat units;             ///< worst fall-through path
  Sat rec;
  bool live = true;      ///< can control fall through?
  Sat retUnits;          ///< worst returning path (if `returns`)
  Sat retRec;
  bool returns = false;
};

/// Forgets the distinction: an upper bound for every path, falling through.
Cost flat(Cost a) {
  Cost r;
  r.units = a.live ? a.units : Sat::of(0);
  r.rec = a.live ? a.rec : Sat::of(0);
  if (a.returns) {
    r.units = max(r.units, a.retUnits);
    r.rec = max(r.rec, a.retRec);
  }
  return r;
}

Cost seq(Cost a, Cost b) {
  if (!a.live) return a;  // `b` is unreachable
  Cost r;
  r.units = a.units + b.units;
  r.rec = a.rec + b.rec;
  r.live = b.live;
  r.returns = a.returns || b.returns;
  if (a.returns) {
    r.retUnits = a.retUnits;
    r.retRec = a.retRec;
  }
  if (b.returns) {
    r.retUnits = max(r.retUnits, a.units + b.retUnits);
    r.retRec = max(r.retRec, a.rec + b.retRec);
  }
  return r;
}

Cost alt(Cost a, Cost b) {
  Cost r;
  r.live = a.live || b.live;
  if (a.live) { r.units = a.units; r.rec = a.rec; }
  if (b.live) { r.units = max(r.units, b.units); r.rec = max(r.rec, b.rec); }
  r.returns = a.returns || b.returns;
  if (a.returns) { r.retUnits = a.retUnits; r.retRec = a.retRec; }
  if (b.returns) { r.retUnits = max(r.retUnits, b.retUnits); r.retRec = max(r.retRec, b.retRec); }
  return r;
}

Cost times(Sat k, Cost a) {
  a = flat(a);
  Cost r;
  r.units = k * a.units;
  r.rec = k * a.rec;
  return r;
}

Cost unit(std::uint64_t w) {
  Cost r;
  r.units = Sat::of(w);
  return r;
}

Cost returning(Cost a) {
  a = flat(a);
  Cost r;
  r.live = false;
  r.returns = true;
  r.retUnits = a.units;
  r.retRec = a.rec;
  return r;
}

// ---------------------------------------------------------------------------
// Symbolic states.
// ---------------------------------------------------------------------------

enum class Flow { Normal, Break, Continue, Return };

struct State {
  std::map<const VarDecl*, LinExpr> val;
  std::vector<Constraint> facts;
  /// Argument values of the self-calls performed so far on this path.
  std::vector<std::vector<LinExpr>> selfCalls;
  Flow flow = Flow::Normal;
};

struct CondResult {
  std::vector<Constraint> ifTrue;   ///< implied by the condition being true
  std::vector<Constraint> ifFalse;  ///< implied by the condition being false
  std::vector<std::pair<LinExpr, LinExpr>> neqTrue;   ///< a != b when true
  std::vector<std::pair<LinExpr, LinExpr>> neqFalse;  ///< a != b when false
};

Constraint contradiction() { return Constraint{LinExpr::constant(1)}; }

// ---------------------------------------------------------------------------
// Helpers on declarations.
// ---------------------------------------------------------------------------

const AnnotateAttr* findAnnotation(const Decl* d, llvm::StringRef name) {
  if (!d) return nullptr;
  for (const Decl* r : d->redecls())
    for (const auto* a : r->specific_attrs<AnnotateAttr>())
      if (a->getAnnotation() == name) return a;
  return nullptr;
}

std::optional<std::int64_t> toInt64(const llvm::APSInt& v) {
  if (v.isSigned()) {
    if (v.getSignificantBits() > 64) return std::nullopt;
    return v.getSExtValue();
  }
  if (v.getActiveBits() > 63) return std::nullopt;
  return static_cast<std::int64_t>(v.getZExtValue());
}

std::optional<std::int64_t> annotationArg(const AnnotateAttr* a, unsigned i, ASTContext& ctx) {
  if (!a || i >= a->args_size()) return std::nullopt;
  const Expr* e = *(a->args_begin() + i);
  Expr::EvalResult r;
  if (!e || e->isValueDependent() || !e->EvaluateAsInt(r, ctx)) return std::nullopt;
  return toInt64(r.Val.getInt());
}

bool isIntType(QualType t) {
  return !t.isNull() && t->isIntegralOrEnumerationType();
}

/// A pointer to an object of known size (not `void *`, not a function pointer, not to a
/// variably modified type). Such a pointer is followed as its address, an integer: C defines
/// comparisons, differences and arithmetic of pointers only inside one array (or one past its
/// end), where they are those of the positions times the element's size, and never wrap
/// (undefined behaviour otherwise, assumed absent as for signed overflow).
bool isPtrType(QualType t) {
  if (t.isNull() || !t->isPointerType()) return false;
  const QualType e = t->getPointeeType();
  return e->isObjectType() && !e->isIncompleteType() && !e->isVoidType() && !e->isVariablyModifiedType();
}

/// An integer, or a pointer followed as its address.
bool isNumType(QualType t) { return isIntType(t) || isPtrType(t); }

// ---------------------------------------------------------------------------
// Pointers that move in steps of a size known only at run time (`StrideFamily`).
//
// In `char *p = a; ... p += es; ... j = (p - a) / es;` (a sort routine for elements of `es`
// bytes) every address is `a0 + k * es` for an integer `k`, `a0` the value of the parameter `a`
// at the entry. When `es >= 1` holds at the entry and `es` is never written, the analysis
// follows these pointers as their counts `k` instead of their addresses: the moves `p += X * es`
// add `X` (when `X * es` provably does not wrap around), comparisons of two of them compare the
// counts, and `(p - q) / es` is the difference of the counts. The members are found from the
// syntax alone: pointers whose every write moves another member by a multiple of `es`, used
// only in comparisons with members, in `(p - q) / es`, as call arguments (not followed) and as
// the base of a dereference; and each group of members linked by these uses has at most one
// parameter, the origin of its counts.
// ---------------------------------------------------------------------------

struct StrideFamily {
  const VarDecl* stride = nullptr;
  std::set<const VarDecl*> members;
};

/// Parentheses and the implicit conversions that keep the value (an integer conversion only
/// when the target type holds every value of the source type).
const Expr* stripKeep(const Expr* e, ASTContext& ctx) {
  for (;;) {
    e = e->IgnoreParens();
    const auto* ic = dyn_cast<ImplicitCastExpr>(e);
    if (!ic) return e;
    const CastKind k = ic->getCastKind();
    if (k == CK_LValueToRValue || k == CK_NoOp) { e = ic->getSubExpr(); continue; }
    if (k == CK_IntegralCast && isIntType(ic->getType()) && isIntType(ic->getSubExpr()->getType())) {
      const QualType from = ic->getSubExpr()->getType(), to = ic->getType();
      const unsigned wf = ctx.getIntWidth(from), wt = ctx.getIntWidth(to);
      const bool fs = from->isSignedIntegerOrEnumerationType(), ts = to->isSignedIntegerOrEnumerationType();
      if ((fs == ts && wt >= wf) || (!fs && ts && wt > wf)) { e = ic->getSubExpr(); continue; }
    }
    return e;
  }
}

/// `es` or `X * es` / `es * X` (X without side effects): the variable `es` and `X` (null for
/// `es` alone).
std::optional<std::pair<const VarDecl*, const Expr*>> strideOf(const Expr* m, ASTContext& ctx) {
  const Expr* e = stripKeep(m, ctx);
  auto var = [&](const Expr* x) -> const VarDecl* {
    const auto* d = dyn_cast<DeclRefExpr>(stripKeep(x, ctx));
    const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
    return v && isIntType(v->getType()) && isa<ParmVarDecl>(v) ? v : nullptr;
  };
  if (const VarDecl* v = var(e)) return std::make_pair(v, static_cast<const Expr*>(nullptr));
  const auto* bo = dyn_cast<BinaryOperator>(e);
  if (!bo || bo->getOpcode() != BO_Mul) return std::nullopt;
  if (const VarDecl* v = var(bo->getRHS()); v && !bo->getLHS()->HasSideEffects(ctx))
    return std::make_pair(v, bo->getLHS());
  if (const VarDecl* v = var(bo->getLHS()); v && !bo->getRHS()->HasSideEffects(ctx))
    return std::make_pair(v, bo->getRHS());
  return std::nullopt;
}

/// `(p - q) / es` with pointers `p`, `q`: the subtraction.
const BinaryOperator* strideDiv(const BinaryOperator* bo, ASTContext& ctx) {
  if (bo->getOpcode() != BO_Div || !isIntType(bo->getType())) return nullptr;
  // (the difference may be converted to the division's type: the analysis checks its sign)
  const auto* sub = dyn_cast<BinaryOperator>(bo->getLHS()->IgnoreParenImpCasts());
  if (!sub || sub->getOpcode() != BO_Sub || !isPtrType(sub->getLHS()->getType()) ||
      !isPtrType(sub->getRHS()->getType()))
    return nullptr;
  auto s = strideOf(bo->getRHS(), ctx);
  return s && !s->second ? sub : nullptr;
}

std::optional<StrideFamily> strideFamily(const FunctionDecl* def, ASTContext& ctx) {
  if (!def->getBody()) return std::nullopt;
  struct Scan {
    ASTContext& ctx;
    const FunctionDecl* def;
    std::set<const VarDecl*> bad, ptrs;
    std::map<const VarDecl*, const VarDecl*> parent;  // union-find over pointer variables
    std::set<const VarDecl*> strides, written, moved;
    /// Writes of another value (`pi = pivot(a, n, es)`), checked afterwards: allowed when the
    /// value is only passed on until the next write in the same block (`killedBeforeUse`).
    std::vector<std::pair<const VarDecl*, const BinaryOperator*>> foreign;
    const VarDecl* find(const VarDecl* v) {
      while (parent.count(v) && parent[v] != v) v = parent[v];
      return v;
    }
    void link(const VarDecl* a, const VarDecl* b) {
      parent.emplace(a, a);
      parent.emplace(b, b);
      parent[find(a)] = find(b);
    }
    const VarDecl* ptrVar(const Expr* e) {
      const auto* d = dyn_cast<DeclRefExpr>(stripKeep(e, ctx));
      const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
      if (!v || !isPtrType(v->getType()) || v->getType().isVolatileQualified()) return nullptr;
      if (!(isa<ParmVarDecl>(v) || (v->hasLocalStorage() && !v->isStaticLocal()))) return nullptr;
      return v;
    }
    /// A member expression: pointer variables moved by multiples of a stride. `refs` gets
    /// the variables; false if something else is involved.
    bool fam(const Expr* e, std::vector<const VarDecl*>& refs) {
      e = stripKeep(e, ctx);
      if (const VarDecl* v = ptrVar(e)) {
        ptrs.insert(v);
        refs.push_back(v);
        return true;
      }
      if (const auto* bo = dyn_cast<BinaryOperator>(e);
          bo && (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) && isPtrType(bo->getType())) {
        const bool lp = isPtrType(bo->getLHS()->getType());
        const Expr* p = lp ? bo->getLHS() : bo->getRHS();
        const Expr* m = lp ? bo->getRHS() : bo->getLHS();
        if (bo->getOpcode() == BO_Sub && !lp) { scan(e); return false; }
        if (auto st = strideOf(m, ctx)) {
          strides.insert(st->first);
          if (st->second) scan(st->second);
          return fam(p, refs);
        }
      }
      scan(e);
      return false;
    }
    void taint(const std::vector<const VarDecl*>& refs) {
      for (const VarDecl* v : refs) bad.insert(v);
    }
    void linkAll(const std::vector<const VarDecl*>& refs) {
      for (std::size_t i = 1; i < refs.size(); ++i) link(refs[0], refs[i]);
      if (refs.size() == 1) parent.emplace(refs[0], refs[0]);
    }
    void write(const VarDecl* p, const Expr* rhs, const BinaryOperator* assign = nullptr) {
      std::vector<const VarDecl*> refs;
      const bool ok = fam(rhs, refs);
      if (!ok && assign && std::find(refs.begin(), refs.end(), p) == refs.end()) {
        taint(refs);
        foreign.emplace_back(p, assign);
        return;
      }
      refs.push_back(p);
      if (ok) linkAll(refs); else taint(refs);
    }
    /// An expression whose value, if a pointer, is not followed (call argument, dereference).
    void opaque(const Expr* e) {
      std::vector<const VarDecl*> refs;
      if (isPtrType(e->getType())) fam(e, refs); else scan(e);
    }
    void intWrite(const Expr* lhs) {
      if (const auto* d = dyn_cast<DeclRefExpr>(lhs->IgnoreParenImpCasts()))
        if (const auto* v = dyn_cast<VarDecl>(d->getDecl())) written.insert(v);
    }
    void scan(const Stmt* st) {
      if (!st) return;
      if (const auto* ds = dyn_cast<DeclStmt>(st)) {
        for (const Decl* d : ds->decls())
          if (const auto* vd = dyn_cast<VarDecl>(d); vd && vd->getInit()) {
            if (isPtrType(vd->getType()) && vd->hasLocalStorage()) {
              ptrs.insert(vd);
              write(vd, vd->getInit());
            } else {
              scan(vd->getInit());
            }
          }
        return;
      }
      if (const auto* e = dyn_cast<Expr>(st)) {
        const Expr* x = e->IgnoreParens();
        if (const VarDecl* v = ptrVar(x)) {  // any other use of a pointer variable
          ptrs.insert(v);
          bad.insert(v);
          return;
        }
        if (const auto* bo = dyn_cast<BinaryOperator>(x)) {
          const BinaryOperatorKind op = bo->getOpcode();
          if (op == BO_Assign) {
            if (const VarDecl* p = ptrVar(bo->getLHS());
                p && isa<DeclRefExpr>(bo->getLHS()->IgnoreParens())) {
              ptrs.insert(p);
              write(p, bo->getRHS(), bo);
              return;
            }
            intWrite(bo->getLHS());
          }
          if (op == BO_AddAssign || op == BO_SubAssign) {
            if (const VarDecl* p = ptrVar(bo->getLHS()); p && isa<DeclRefExpr>(bo->getLHS()->IgnoreParens())) {
              ptrs.insert(p);
              if (auto s = strideOf(bo->getRHS(), ctx)) {
                strides.insert(s->first);
                moved.insert(p);
                parent.emplace(p, p);
                if (s->second) scan(s->second);
              } else {
                bad.insert(p);
                scan(bo->getRHS());
              }
              return;
            }
          }
          if (bo->isCompoundAssignmentOp() || op == BO_Assign) intWrite(bo->getLHS());
          if (bo->isComparisonOp() && isPtrType(bo->getLHS()->getType()) && isPtrType(bo->getRHS()->getType())) {
            std::vector<const VarDecl*> refs;
            const bool a = fam(bo->getLHS(), refs);
            const bool b = fam(bo->getRHS(), refs);
            if (a && b) linkAll(refs); else taint(refs);
            return;
          }
          if (const BinaryOperator* sub = strideDiv(bo, ctx)) {
            std::vector<const VarDecl*> refs;
            const bool a = fam(sub->getLHS(), refs);
            const bool b = fam(sub->getRHS(), refs);
            if (a && b) linkAll(refs); else taint(refs);
            strides.insert(strideOf(bo->getRHS(), ctx)->first);
            return;
          }
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(x)) {
          if (uo->isIncrementDecrementOp() || uo->getOpcode() == UO_AddrOf) {
            if (const VarDecl* p = ptrVar(uo->getSubExpr())) { ptrs.insert(p); bad.insert(p); return; }
            intWrite(uo->getSubExpr());
          }
          if (uo->getOpcode() == UO_Deref) { opaque(uo->getSubExpr()); return; }
        }
        if (const auto* as = dyn_cast<ArraySubscriptExpr>(x)) {
          opaque(as->getBase());
          scan(as->getIdx());
          return;
        }
        if (const auto* me = dyn_cast<MemberExpr>(x); me && me->isArrow()) {
          opaque(me->getBase());
          return;
        }
        if (const auto* ce = dyn_cast<CallExpr>(x)) {
          scan(ce->getCallee());
          for (const Expr* a : ce->arguments()) opaque(a);
          return;
        }
      }
      for (const Stmt* c : st->children()) scan(c);
    }
  } sc{ctx, def, {}, {}, {}, {}, {}, {}};
  sc.scan(def->getBody());
  if (sc.strides.size() != 1) return std::nullopt;
  // A write of another value: in a statement of a block (possibly in the branches of `if`s,
  // not in a loop), the variable passed on only (call arguments, dereferences) in that
  // statement and the next ones, up to a statement `v = ...` of the same block.
  if (!sc.foreign.empty()) {
    ParentMap pm(def->getBody());
    std::function<bool(const Stmt*, const VarDecl*)> refs = [&](const Stmt* st, const VarDecl* v) {
      if (!st) return false;
      if (const auto* d = dyn_cast<DeclRefExpr>(st); d && d->getDecl() == v) return true;
      for (const Stmt* c : st->children())
        if (refs(c, v)) return true;
      return false;
    };
    std::function<bool(const Expr*, const VarDecl*)> passed = [&](const Expr* e, const VarDecl* v) {
      e = stripKeep(e, ctx);
      if (const auto* d = dyn_cast<DeclRefExpr>(e)) return d->getDecl() == v;
      if (const auto* bo = dyn_cast<BinaryOperator>(e);
          bo && (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub) && isPtrType(bo->getType())) {
        const bool lp = isPtrType(bo->getLHS()->getType());
        return passed(lp ? bo->getLHS() : bo->getRHS(), v) && !refs(lp ? bo->getRHS() : bo->getLHS(), v);
      }
      return false;
    };
    // every use of `v` in `st` passes it on (or writes it, when `writes`)
    std::function<bool(const Stmt*, const VarDecl*, bool)> onlyPassed = [&](const Stmt* st, const VarDecl* v, bool writes) -> bool {
      if (!st) return true;
      if (const auto* d = dyn_cast<DeclRefExpr>(st)) return d->getDecl() != v;
      if (const auto* bo = dyn_cast<BinaryOperator>(st); bo && bo->getOpcode() == BO_Assign) {
        if (const auto* d = dyn_cast<DeclRefExpr>(bo->getLHS()->IgnoreParens()); d && d->getDecl() == v)
          return writes && !refs(bo->getRHS(), v) && onlyPassed(bo->getRHS(), v, writes);
      }
      if (const auto* ce = dyn_cast<CallExpr>(st)) {
        if (!onlyPassed(ce->getCallee(), v, writes)) return false;
        for (const Expr* a : ce->arguments())
          if (!passed(a, v) && !onlyPassed(a, v, writes)) return false;
        return true;
      }
      if (const auto* uo = dyn_cast<UnaryOperator>(st); uo && uo->getOpcode() == UO_Deref && passed(uo->getSubExpr(), v))
        return true;
      if (const auto* as = dyn_cast<ArraySubscriptExpr>(st); as && passed(as->getBase(), v))
        return onlyPassed(as->getIdx(), v, writes);
      for (const Stmt* c : st->children())
        if (!onlyPassed(c, v, writes)) return false;
      return true;
    };
    auto killedBeforeUse = [&](const VarDecl* v, const BinaryOperator* assign) {
      const Stmt* cur = assign;
      const Stmt* parent = pm.getParent(cur);
      while (parent && !isa<CompoundStmt>(parent)) {
        if (const auto* is = dyn_cast<IfStmt>(parent)) {
          if (cur != is->getThen() && cur != is->getElse()) return false;
        } else if (!isa<ParenExpr, ExprWithCleanups, ImplicitCastExpr>(parent)) {
          return false;
        }
        cur = parent;
        parent = pm.getParent(cur);
      }
      const auto* cs = dyn_cast_or_null<CompoundStmt>(parent);
      if (!cs) return false;
      bool after = false;
      for (const Stmt* st : cs->body()) {
        if (st == cur) {
          if (!onlyPassed(st, v, true)) return false;
          after = true;
          continue;
        }
        if (!after) continue;
        const Expr* x = dyn_cast<Expr>(st);
        if (x) x = x->IgnoreImplicit()->IgnoreParens();
        if (const auto* bo = dyn_cast_or_null<BinaryOperator>(x); bo && bo->getOpcode() == BO_Assign)
          if (const auto* d = dyn_cast<DeclRefExpr>(bo->getLHS()->IgnoreParens()); d && d->getDecl() == v)
            return !refs(bo->getRHS(), v);
        if (!onlyPassed(st, v, false)) return false;
      }
      return false;
    };
    for (const auto& [v, assign] : sc.foreign)
      if (!killedBeforeUse(v, assign)) sc.bad.insert(v);
  }
  const VarDecl* stride = *sc.strides.begin();
  if (sc.written.count(stride)) return std::nullopt;
  // a group with a member not of the family, or two parameters, or no move: not followed
  std::map<const VarDecl*, std::vector<const VarDecl*>> groups;
  for (const VarDecl* v : sc.ptrs) groups[sc.find(v)].push_back(v);
  StrideFamily f;
  f.stride = stride;
  for (const auto& [root, vs] : groups) {
    std::size_t params = 0;
    bool ok = true, moves = false;
    for (const VarDecl* v : vs) {
      if (sc.bad.count(v)) ok = false;
      if (isa<ParmVarDecl>(v)) ++params;
      if (sc.moved.count(v)) moves = true;
    }
    if (ok && params <= 1 && moves && vs.size() > 1) f.members.insert(vs.begin(), vs.end());
  }
  if (f.members.empty()) return std::nullopt;
  return f;
}

/// Inclusive range of an integer type, as far as it fits in int64.
std::pair<std::optional<std::int64_t>, std::optional<std::int64_t>> typeRange(QualType t,
                                                                              ASTContext& ctx) {
  if (t->isPointerType()) return {std::nullopt, std::nullopt};  // addresses: no limits used
  if (t->isBooleanType()) return {0, 1};
  unsigned width = ctx.getIntWidth(t);
  bool isUnsigned = t->isUnsignedIntegerOrEnumerationType();
  if (isUnsigned) {
    if (width >= 64) return {0, std::nullopt};
    return {0, (std::int64_t{1} << width) - 1};
  }
  if (width >= 64) return {INT64_MIN, INT64_MAX};
  return {-(std::int64_t{1} << (width - 1)), (std::int64_t{1} << (width - 1)) - 1};
}

/// Range assumed for a *symbol* of an integer type. Deliberately weaker than
/// `typeRange` for 32-bit and wider types: the limits of `int` or `size_t`
/// are never used as loop or recursion bounds (a bound of 2^31 iterations
/// "because the counter cannot overflow" is not a real-time guarantee).
std::pair<std::optional<std::int64_t>, std::optional<std::int64_t>> symbolRange(QualType t,
                                                                                ASTContext& ctx) {
  if (t->isPointerType()) return {std::nullopt, std::nullopt};
  if (t->isBooleanType() || ctx.getIntWidth(t) < 32) return typeRange(t, ctx);
  if (t->isUnsignedIntegerOrEnumerationType()) return {0, std::nullopt};
  return {std::nullopt, std::nullopt};
}

/// Marker calls `(void)sizeof(crosscheck::detail::NAME(arg))`.
const CallExpr* asMarker(const Stmt* s, llvm::StringRef name) {
  const auto* e = dyn_cast_or_null<Expr>(s);
  if (!e) return nullptr;
  e = e->IgnoreParenCasts();
  const auto* so = dyn_cast<UnaryExprOrTypeTraitExpr>(e);
  if (!so || so->getKind() != UETT_SizeOf || so->isArgumentType()) return nullptr;
  const auto* call = dyn_cast<CallExpr>(so->getArgumentExpr()->IgnoreParenCasts());
  if (!call) return nullptr;
  const FunctionDecl* fd = call->getDirectCallee();
  // C++: `crosscheck::detail::NAME`; C: `crosscheck_detail_NAME` (attributes.hpp).
  if (!fd || (fd->getQualifiedNameAsString() != ("crosscheck::detail::" + name.str()) &&
              fd->getQualifiedNameAsString() != ("crosscheck_detail_" + name.str())))
    return nullptr;
  return call->getNumArgs() == 1 ? call : nullptr;
}

// ---------------------------------------------------------------------------
// Pre-pass: which local variables can be tracked symbolically?
// A variable is tracked when it is a local integer whose every use is a plain
// read, an assignment target or an increment/decrement operand (its address is
// never taken, it is never bound to a reference or captured).
// ---------------------------------------------------------------------------

class TrackScan : public RecursiveASTVisitor<TrackScan> {
 public:
  std::map<const VarDecl*, int> total, benign;
  std::set<const VarDecl*> escaped;

  static const VarDecl* varOf(const Expr* e) {
    const auto* dre = dyn_cast<DeclRefExpr>(e->IgnoreParens());
    return dre ? dyn_cast<VarDecl>(dre->getDecl()) : nullptr;
  }
  bool VisitDeclRefExpr(DeclRefExpr* e) {
    if (const auto* v = dyn_cast<VarDecl>(e->getDecl())) ++total[v];
    return true;
  }
  bool VisitImplicitCastExpr(ImplicitCastExpr* e) {
    if (e->getCastKind() == CK_LValueToRValue)
      if (const VarDecl* v = varOf(e->getSubExpr())) ++benign[v];
    return true;
  }
  bool VisitBinaryOperator(BinaryOperator* e) {
    if (e->isAssignmentOp())
      if (const VarDecl* v = varOf(e->getLHS())) ++benign[v];
    return true;
  }
  bool VisitUnaryOperator(UnaryOperator* e) {
    if (e->isIncrementDecrementOp())
      if (const VarDecl* v = varOf(e->getSubExpr())) ++benign[v];
    return true;
  }
  bool TraverseLambdaExpr(LambdaExpr* e) {
    for (const LambdaCapture& c : e->captures())
      if (c.capturesVariable())
        if (const auto* v = dyn_cast<VarDecl>(c.getCapturedVar())) escaped.insert(v);
    return true;  // the body is not executed here
  }
};

/// How a loop (or switch) modifies tracked variables.
struct ModInfo {
  bool nonNegative = true;  ///< every modification adds a constant >= 0
  bool nonPositive = true;  ///< every modification adds a constant <= 0
  bool declaredInside = false;
};

class ModScan : public RecursiveASTVisitor<ModScan> {
 public:
  ModScan(ASTContext& ctx) : ctx_(ctx) {}
  /// The global variables a call may modify (set by the analyser): a call in the loop
  /// modifies them, so they are loop-modified variables too.
  std::function<std::set<const VarDecl*>(const CallExpr*)> callWrites;
  bool VisitCallExpr(CallExpr* c) {
    if (callWrites)
      for (const VarDecl* g : callWrites(c)) {
        ModInfo& m = mods[g];
        m.nonNegative = m.nonPositive = false;
        refs.insert(g);
      }
    return true;
  }
  std::map<const VarDecl*, ModInfo> mods;
  std::set<const VarDecl*> refs;
  bool hasCaseLabel = false;

  bool VisitDeclRefExpr(DeclRefExpr* e) {
    if (const auto* v = dyn_cast<VarDecl>(e->getDecl())) refs.insert(v);
    return true;
  }
  bool VisitVarDecl(VarDecl* v) {
    ModInfo& m = mods[v];
    m.declaredInside = true;
    m.nonNegative = m.nonPositive = false;
    return true;
  }
  bool VisitBinaryOperator(BinaryOperator* e) {
    if (!e->isAssignmentOp()) return true;
    const VarDecl* v = TrackScan::varOf(e->getLHS());
    if (!v) return true;
    std::optional<std::int64_t> delta;
    if (e->getOpcode() == BO_AddAssign || e->getOpcode() == BO_SubAssign) {
      Expr::EvalResult r;
      if (!e->getRHS()->isValueDependent() && isIntType(e->getRHS()->getType()) &&
          e->getRHS()->EvaluateAsInt(r, ctx_)) {
        delta = toInt64(r.Val.getInt());
        if (delta && e->getOpcode() == BO_SubAssign)
          delta = *delta == INT64_MIN ? std::nullopt : std::optional<std::int64_t>(-*delta);
      }
    } else if (e->getOpcode() == BO_Assign) {
      // `v = v + c`, `v = c + v`, `v = v - c` with a constant c.
      if (const auto* rhs = dyn_cast<BinaryOperator>(e->getRHS()->IgnoreParenImpCasts());
          rhs && (rhs->getOpcode() == BO_Add || rhs->getOpcode() == BO_Sub)) {
        const Expr* l = rhs->getLHS()->IgnoreParenImpCasts();
        const Expr* r = rhs->getRHS()->IgnoreParenImpCasts();
        const Expr* other = nullptr;
        if (TrackScan::varOf(l) == v) other = r;
        else if (rhs->getOpcode() == BO_Add && TrackScan::varOf(r) == v) other = l;
        Expr::EvalResult c;
        if (other && !other->isValueDependent() && isIntType(other->getType()) &&
            !other->HasSideEffects(ctx_) && other->EvaluateAsInt(c, ctx_)) {
          delta = toInt64(c.Val.getInt());
          if (delta && rhs->getOpcode() == BO_Sub)
            delta = *delta == INT64_MIN ? std::nullopt : std::optional<std::int64_t>(-*delta);
        }
      }
    }
    note(v, delta);
    return true;
  }
  bool VisitUnaryOperator(UnaryOperator* e) {
    if (!e->isIncrementDecrementOp()) return true;
    if (const VarDecl* v = TrackScan::varOf(e->getSubExpr())) note(v, e->isIncrementOp() ? 1 : -1);
    return true;
  }
  bool VisitSwitchCase(SwitchCase*) {
    hasCaseLabel = true;
    return true;
  }
  bool TraverseLambdaExpr(LambdaExpr*) { return true; }

 private:
  void note(const VarDecl* v, std::optional<std::int64_t> delta) {
    ModInfo& m = mods[v];
    if (!delta || *delta < 0) m.nonNegative = false;
    if (!delta || *delta > 0) m.nonPositive = false;
  }
  ASTContext& ctx_;
};

// ---------------------------------------------------------------------------
// The analyser.
// ---------------------------------------------------------------------------

/// A calling context: for each parameter, the interval in which its argument
/// is known to lie at the call sites the analysis is used for. Empty: no
/// context (the analysis holds for every call that meets the preconditions).
using Context = std::vector<Interval>;
using SummaryKey = std::pair<const FunctionDecl*, Context>;

/// Declared preconditions of a function, over its own parameter symbols.
struct Contract {
  std::vector<std::optional<SymId>> paramSyms;
  std::vector<Constraint> requires_;
};

struct CallRecord {
  const FunctionDecl* callee = nullptr;  ///< canonical declaration
  Context hull;                          ///< join of the argument intervals seen
  bool any = false;
};

struct LoopPotential;

struct Summary {
  bool ok = true;
  /// Option `symbolic`: no error, but some loop has a potential without a numeric bound
  /// (the cost is then infinite as a number).
  bool symbolic = false;
  /// For certificates: the loops' potentials, the tracked variables, and the
  /// analysis used for each call (filled when the analysis ends).
  std::shared_ptr<const std::map<const Stmt*, struct LoopPotential>> potentials;
  std::set<const VarDecl*> tracked;
  std::map<const CallExpr*, SummaryKey> callKeys;
  /// Analyses of callees this analysis relies on.
  std::set<SummaryKey> callees;
  Sat wcet;
  std::vector<std::string> assumptions;
  /// Symbols standing for the integer parameters (by parameter index).
  std::vector<std::optional<SymId>> paramSyms;
  /// Preconditions over `paramSyms` (CROSSCHECK_RANGE, CROSSCHECK_REQUIRE).
  std::vector<Constraint> requires_;
  /// Facts assumed of the inputs (option input-range): true at entry, listed as an
  /// assumption, not checked at call sites.
  std::vector<Constraint> assumedInputs;
  /// Integer fields read through pointer parameters, and the symbols of their values at
  /// entry (assumed unchanged while the function runs).
  std::map<std::pair<const ParmVarDecl*, const FieldDecl*>, SymId> fieldSyms;
  /// Why the function is rejected (first violation found), if it is.
  std::string reason;
  /// Every error is a loop without an iteration bound, here or in a function called: a
  /// certificate with potentials, which covers the whole function, answers all of them.
  bool loopErrorsOnly = true;
  FunctionReport report;
};

struct RecSite {
  std::vector<Constraint> premises;
  std::vector<LinExpr> args;  ///< one entry per recursion slot
};

/// The potential the analysis proved for a loop, kept for certificate emission.
struct LoopPotential {
  std::vector<const VarDecl*> slots;
  RankingResult rank;
  /// `rank` is an affine stand-in for a logarithmic potential, which the search for potentials may
  /// find on the function lowered for it (`Node::again`).
  bool logarithmic = false;
  /// Invariants the analysis proved at the loop head, as forms over the slots
  /// (`sum_i w_i * slot_i + c <= 0`): candidates for the certificate generator, which
  /// keeps those that its own assertions prove (they are hints, not trusted).
  std::vector<std::pair<std::vector<std::int64_t>, std::int64_t>> invs;
  /// A potential per case of `sum_i pwW_i * slot_i + pwC <= 0`, the case changing inside the
  /// loop (Lean `whileCase`): `pwT` where the form is at most 0, `pwF` where it is at least 1;
  /// every iteration lowers the potential of its case by 1 into that of the next case.
  bool pw = false;
  std::vector<std::int64_t> pwW;
  std::int64_t pwC = 0;
  RankingResult pwT, pwF;
  /// The general form (Lean `whileP`): the cases are the sign combinations of the forms
  /// `pwForms` (`pwPieces[c]`: bit `i` of `c` set where form `i` is at least 1). With one form
  /// these are `pwW`/`pwC` and `pwT`/`pwF`.
  std::vector<std::pair<std::vector<std::int64_t>, std::int64_t>> pwForms;
  std::vector<RankingResult> pwPieces;
  /// A loop bounded once per case of its entry: `caseT` where `sum_i caseW_i * slot_i +
  /// caseC <= 0` holds on entry, `caseF` where it does not (each may split again). The
  /// generator lowers the loop once per case, `if (form <= 0) L1 else L2` with a test of
  /// weight 0 (Lean `valid_ite`; mini-C `nf` drops the test when `L1`, `L2` are the same
  /// program, `MiniC.ite_same`).
  std::vector<std::int64_t> caseW;
  std::int64_t caseC = 0;
  std::shared_ptr<const LoopPotential> caseT, caseF;
};

struct FnCtx {
  const FunctionDecl* fn = nullptr;
  std::uint64_t queriesAtStart = 0;  ///< `solverCalls()` when the analysis started
  std::uint64_t timeoutsAtStart = 0; ///< `solverTimeouts()` when the analysis started
  std::uint64_t lowerings = 0;       ///< loop bodies lowered for the certificate
  std::map<const Stmt*, LoopPotential> potentials;
  std::map<const CallExpr*, SummaryKey> callKeys;
  std::set<const VarDecl*> tracked;
  Summary summary;
  std::vector<SymId> slotSyms;        ///< recursion slots: integer parameters
  std::vector<unsigned> slotParams;   ///< their parameter indices
  std::vector<RecSite> recSites;
  bool recImprecise = false;          ///< self-call lists are not path-exact
  unsigned speculative = 0;
  unsigned caseDepth = 0;      ///< loops being analysed once per case of their entry
  bool symbolicLoops = false;  ///< a loop (or a callee) bounded by a potential only
  std::size_t errorCount = 0;  ///< errors reported so far (not in trial runs)
  unsigned loopDepth = 0;
  std::map<const Stmt*, LoopReport> loops;
  std::set<std::pair<unsigned, std::string>> emitted;
  /// Argument intervals of the calls evaluated so far (non-speculatively).
  std::map<const CallExpr*, CallRecord> calls;
  /// Innermost enclosing switch: the havoc state valid at every case label.
  /// An empty entry marks a loop boundary (case labels across it are rejected).
  std::vector<std::optional<State>> switchStack;
  /// Pointers followed as counts of steps of a size known at run time (`StrideFamily`):
  /// found from the syntax, used when the size is at least 1 at the entry and bounded.
  std::optional<StrideFamily> family;
  bool familyOn = false;
  std::int64_t strideMax = 0;   ///< the size's largest value at the entry
  bool familyBroken = false;    ///< a move whose product may wrap around (an error)
  /// A function that calls itself only in the body of one loop at the top of its body
  /// (quicksort: one part sorted by a call, the loop going on with the other): the loop, and
  /// once it is analysed, a size potential problem over the visits of its head (`recLoopPaths`).
  const Stmt* recLoop = nullptr;
  std::optional<std::vector<SizeProblem::Path>> recLoopPaths;
  bool recLoopBad = false;  ///< a run of the loop without exact paths: no size potential from it
  unsigned selfCallMerges = 0;  ///< merges of paths with different self-calls
};

class Analyzer {
 public:
  Analyzer(ASTContext& ctx, const Options& opts) : ctx_(ctx), opts_(opts), w_(opts.weights) {
    DiagnosticsEngine& d = ctx_.getDiagnostics();
    errorId_ = d.getCustomDiagID(DiagnosticsEngine::Error, "crosscheck: %0");
    remarkId_ = d.getCustomDiagID(DiagnosticsEngine::Remark, "crosscheck: %0");
    warningId_ = d.getCustomDiagID(DiagnosticsEngine::Warning, "crosscheck: %0");
    // Once per process, on the error stream but not as a diagnostic, so that -Werror does not
    // turn it into an error.
    static const bool versionNoted = [] {
      if (const std::optional<std::string> w = solverVersionWarning()) llvm::errs() << "crosscheck: warning: " << *w << "\n";
      return true;
    }();
    (void)versionNoted;
    if (!opts.contractsPath.empty()) loadContracts(opts.contractsPath);
  }

  Report run();

 private:
  // -- library contracts (docs/contracts.md) ------------------------------------
  /// A trusted cost bound `c + sum perArg[i] * max(0, arg_i)` of a function.
  struct LibContract {
    std::uint64_t c = 0;
    std::map<unsigned, std::uint64_t> perArg;
    std::string text;  ///< the bound as written in the report
  };
  std::map<std::string, LibContract> libContracts_;
  std::string libContractsFor_;  ///< the "implementation" field of the contract file
  void loadContracts(const std::string& path) {
    DiagnosticsEngine& d = ctx_.getDiagnostics();
    auto fail = [&](const std::string& why) { d.Report(errorId_) << ("contract file '" + path + "': " + why); };
    auto buf = llvm::MemoryBuffer::getFile(path);
    if (!buf) return fail("cannot be read");
    llvm::Expected<llvm::json::Value> v = llvm::json::parse((*buf)->getBuffer());
    if (!v) { fail(llvm::toString(v.takeError())); return; }
    const llvm::json::Object* o = v->getAsObject();
    if (!o || o->getString("format") != std::optional<llvm::StringRef>("crosscheck-contracts"))
      return fail("not a contract file (format must be \"crosscheck-contracts\")");
    if (auto impl = o->getString("implementation")) libContractsFor_ = impl->str();
    const llvm::json::Array* cs = o->getArray("contracts");
    if (!cs) return fail("no \"contracts\" array");
    for (const llvm::json::Value& e : *cs) {
      const llvm::json::Object* c = e.getAsObject();
      std::optional<llvm::StringRef> name = c ? c->getString("function") : std::nullopt;
      const llvm::json::Object* cost = c ? c->getObject("cost") : nullptr;
      std::optional<std::int64_t> k = cost ? cost->getInteger("c") : std::nullopt;
      if (!name || !k || *k < 0) return fail("each contract needs \"function\" and \"cost\": {\"c\": n, ...}");
      LibContract lc;
      lc.c = static_cast<std::uint64_t>(*k);
      lc.text = std::to_string(lc.c);
      if (const llvm::json::Object* per = cost->getObject("per_arg"))
        for (const auto& [key, val] : *per) {
          unsigned i = 0;
          std::optional<std::int64_t> a = val.getAsInteger();
          if (llvm::StringRef(key).getAsInteger(10, i) || !a || *a < 0)
            return fail("\"per_arg\" maps argument positions (from 0) to non-negative integers");
          lc.perArg[i] = static_cast<std::uint64_t>(*a);
          lc.text += " + " + std::to_string(*a) + "*max(0, argument " + std::to_string(i + 1) + ")";
        }
      libContracts_[name->str()] = std::move(lc);
    }
  }
  const LibContract* libContract(const FunctionDecl* fd) const {
    if (libContracts_.empty()) return nullptr;
    auto it = libContracts_.find(fd->getQualifiedNameAsString());
    return it == libContracts_.end() ? nullptr : &it->second;
  }

  // -- diagnostics ----------------------------------------------------------
  FnCtx& cur() { return *stack_.back(); }

  /// Reports a violation. `root` is the underlying reason when `msg` only
  /// relays a violation found in a callee. Violations located in system
  /// headers are not printed there: they surface at the call site in user code.
  /// `loopError`: an error that a certificate with potentials answers (see `Summary`).
  void error(SourceLocation loc, const std::string& msg, const std::string& root = "", bool loopError = false) {
    FnCtx& c = cur();
    if (c.speculative) return;
    ++c.errorCount;
    c.summary.ok = false;
    if (!loopError) c.summary.loopErrorsOnly = c.summary.report.loopErrorsOnly = false;
    if (c.summary.reason.empty()) c.summary.reason = root.empty() ? msg : root;
    if (quiet_ > 0) return;  // a silent analysis (`monotoneContext`): nothing is reported
    if (!c.emitted.insert({loc.getRawEncoding(), msg}).second) return;
    const SourceManager& sm = ctx_.getSourceManager();
    if (loc.isValid() && sm.isInSystemHeader(sm.getExpansionLoc(loc))) return;
    c.summary.report.errors.push_back(describe(loc) + msg);
    c.summary.report.errorSites.push_back(siteOf("rejected", loc, msg));
    // The same function may be analysed in several calling contexts.
    if (!printed_.insert({loc.getRawEncoding(), msg}).second) return;
    // Held back until the certificates with potentials are known (`settleLoopErrors`).
    if (loopError && potentialsAnswer()) {
      held_.push_back({c.fn->getCanonicalDecl(), loc, msg});
      return;
    }
    ctx_.getDiagnostics().Report(loc, errorId_) << msg;
  }

  bool potentialsAnswer() const { return opts_.symbolic && !opts_.potCertificatesPath.empty(); }
  void settleLoopErrors(Report& report, const std::vector<const FunctionDecl*>& defs);

  void assume(const std::string& msg) {
    FnCtx& c = cur();
    if (c.speculative) return;
    auto& a = c.summary.assumptions;
    if (std::find(a.begin(), a.end(), msg) == a.end()) a.push_back(msg);
  }

  std::string describe(SourceLocation loc) {
    const SourceManager& sm = ctx_.getSourceManager();
    PresumedLoc p = sm.getPresumedLoc(sm.getExpansionLoc(loc));
    if (p.isInvalid()) return "";
    return "line " + std::to_string(p.getLine()) + ": ";
  }

  Site siteOf(const std::string& rule, SourceLocation loc, const std::string& msg) {
    Site s;
    s.rule = rule;
    s.message = msg;
    const SourceManager& sm = ctx_.getSourceManager();
    PresumedLoc p = sm.getPresumedLoc(sm.getExpansionLoc(loc));
    if (p.isValid()) {
      s.file = p.getFilename();
      s.line = p.getLine();
      s.column = p.getColumn();
    }
    return s;
  }

  /// Records what one analysis of `loop` found. A loop may be analysed several times, each time for
  /// some of its entries only (the first body of a `do` loop around it and the later ones, each case
  /// of a loop split on its entry): the report is for all of them, so the largest bound, and only the
  /// annotations they share.
  static void recordLoop(std::map<const Stmt*, LoopReport>& loops, const Stmt* loop, LoopReport lr) {
    auto [it, fresh] = loops.emplace(loop, lr);
    if (fresh) return;
    LoopReport& old = it->second;
    if (lr.bound > old.bound || (lr.bound == old.bound && !lr.verified)) old.potential = lr.potential;
    old.bound = std::max(old.bound, lr.bound);
    old.verified = old.verified && lr.verified;
    std::erase_if(old.invariants, [&](const std::string& i) {
      return std::find(lr.invariants.begin(), lr.invariants.end(), i) == lr.invariants.end();
    });
    if (old.variant != lr.variant) old.variant.clear();
  }

  void locate(LoopReport& lr, SourceLocation loc, SourceLocation end) {
    const SourceManager& sm = ctx_.getSourceManager();
    PresumedLoc p = sm.getPresumedLoc(sm.getExpansionLoc(loc));
    if (p.isInvalid()) return;
    lr.file = p.getFilename();
    lr.line = p.getLine();
    lr.column = p.getColumn();
    PresumedLoc e = sm.getPresumedLoc(sm.getExpansionLoc(end));
    if (e.isValid() && std::string(e.getFilename()) == lr.file && e.getLine() >= lr.line)
      lr.endLine = e.getLine();
  }

  unsigned lineOf(SourceLocation loc) {
    const SourceManager& sm = ctx_.getSourceManager();
    PresumedLoc p = sm.getPresumedLoc(sm.getExpansionLoc(loc));
    return p.isInvalid() ? 0 : p.getLine();
  }

  // -- global variables ------------------------------------------------------
  /// Globals and static locals whose address is taken somewhere in the translation unit
  /// (never tracked).
  std::set<const VarDecl*> globalEscaped_;
  bool globalsScanned_ = false;
  void scanGlobals() {
    if (globalsScanned_) return;
    globalsScanned_ = true;
    struct G : RecursiveASTVisitor<G> {
      std::set<const VarDecl*>* out;
      bool shouldVisitTemplateInstantiations() const { return true; }
      static const VarDecl* global(const Expr* e) {
        const auto* d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts());
        const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
        return v && v->hasGlobalStorage() ? v->getCanonicalDecl() : nullptr;
      }
      bool VisitUnaryOperator(UnaryOperator* u) {
        if (u->getOpcode() == UO_AddrOf)
          if (const VarDecl* v = global(u->getSubExpr())) out->insert(v);
        return true;
      }
      bool VisitVarDecl(VarDecl* v) {  // a reference bound to a global
        if (v->getType()->isReferenceType() && v->getInit())
          if (const VarDecl* g = global(v->getInit())) out->insert(g);
        return true;
      }
      bool VisitCallExpr(CallExpr* c) {  // a global passed to a reference parameter
        if (const FunctionDecl* fd = c->getDirectCallee())
          for (unsigned i = 0; i < c->getNumArgs() && i < fd->getNumParams(); ++i)
            if (fd->getParamDecl(i)->getType()->isReferenceType())
              if (const VarDecl* g = global(c->getArg(i))) out->insert(g);
        return true;
      }
    } g;
    g.out = &globalEscaped_;
    g.TraverseDecl(ctx_.getTranslationUnitDecl());
  }
  bool trackableGlobal(const VarDecl* v) {
    if (!v || !v->hasGlobalStorage() || v->hasLocalStorage()) return false;
    QualType t = v->getType();
    if (!isIntType(t) || t.isVolatileQualified() || v->getTLSKind() != VarDecl::TLS_None) return false;
    // A const object cannot be modified (and its initializer is evaluated as a constant).
    if (t.isConstQualified()) return false;
    scanGlobals();
    return !globalEscaped_.count(v->getCanonicalDecl());
  }
  /// The globals that a call of `fd` may modify: written in the bodies it may run
  /// (transitively). Functions without an analysed body are assumed to modify none.
  std::map<const FunctionDecl*, std::set<const VarDecl*>> globalWrites_;
  const std::set<const VarDecl*>& globalWrites(const FunctionDecl* fd) {
    const FunctionDecl* key = fd->getCanonicalDecl();
    if (auto it = globalWrites_.find(key); it != globalWrites_.end()) return it->second;
    std::set<const VarDecl*> out;
    std::set<const FunctionDecl*> seen;
    std::vector<const FunctionDecl*> work{key};
    while (!work.empty()) {
      const FunctionDecl* f = work.back();
      work.pop_back();
      if (!seen.insert(f).second) continue;
      const FunctionDecl* def = nullptr;
      if (!f->hasBody(def) || !def->getBody()) continue;
      struct W : RecursiveASTVisitor<W> {
        std::set<const VarDecl*>* out;
        std::vector<const FunctionDecl*>* work;
        void lhs(const Expr* e) {
          const auto* d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts());
          if (const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr)
            if (v->hasGlobalStorage()) out->insert(v->getCanonicalDecl());
        }
        bool VisitBinaryOperator(BinaryOperator* b) {
          if (b->isAssignmentOp()) lhs(b->getLHS());
          return true;
        }
        bool VisitUnaryOperator(UnaryOperator* u) {
          if (u->isIncrementDecrementOp()) lhs(u->getSubExpr());
          return true;
        }
        bool VisitCallExpr(CallExpr* c) {
          if (const FunctionDecl* g = c->getDirectCallee()) work->push_back(g->getCanonicalDecl());
          return true;
        }
        bool VisitCXXConstructExpr(CXXConstructExpr* c) {
          work->push_back(c->getConstructor()->getCanonicalDecl());
          return true;
        }
      } w;
      w.out = &out;
      w.work = &work;
      w.TraverseStmt(def->getBody());
    }
    return globalWrites_.emplace(key, std::move(out)).first->second;
  }
  /// The tracked variables (globals) that a call may modify.
  std::set<const VarDecl*> trackedWrittenBy(const CallExpr* c) {
    std::set<const VarDecl*> out;
    const FunctionDecl* fd = c->getDirectCallee();
    if (!fd || stack_.empty()) return out;
    const std::set<const VarDecl*>& w = globalWrites(fd);
    for (const VarDecl* v : cur().tracked)
      if (!v->hasLocalStorage() && w.count(v->getCanonicalDecl())) out.insert(v);
    return out;
  }
  /// `tab[i]` for a const integer array with a constant initializer: the least and
  /// greatest entry (missing trailing entries are 0). Whatever the index: reading out
  /// of bounds is undefined behaviour, assumed absent like signed overflow.
  std::map<const VarDecl*, std::optional<std::pair<std::int64_t, std::int64_t>>> tableRange_;
  std::optional<std::pair<std::int64_t, std::int64_t>> tableRange(const Expr* e) {
    const auto* as = dyn_cast<ArraySubscriptExpr>(e->IgnoreParenImpCasts());
    if (!as || !isIntType(as->getType())) return std::nullopt;
    const auto* d = dyn_cast<DeclRefExpr>(as->getBase()->IgnoreParenImpCasts());
    const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
    if (!v) return std::nullopt;
    if (auto it = tableRange_.find(v); it != tableRange_.end()) return it->second;
    std::optional<std::pair<std::int64_t, std::int64_t>> out;
    const auto* at = ctx_.getAsConstantArrayType(v->getType());
    const VarDecl* def = v->getDefinition() ? v->getDefinition() : v;
    const auto* il = def->getInit() ? dyn_cast<InitListExpr>(def->getInit()->IgnoreImplicit()) : nullptr;
    if (at && at->getElementType().isConstQualified() && !at->getElementType().isVolatileQualified() &&
        il && il->getNumInits() > 0) {
      std::int64_t lo = 0, hi = 0;
      bool ok = true, first = true;
      for (const Expr* x : il->inits()) {
        Expr::EvalResult r;
        if (!x->EvaluateAsInt(r, ctx_) || r.Val.getInt().getSignificantBits() > 63) { ok = false; break; }
        std::int64_t val = r.Val.getInt().getExtValue();
        lo = first ? val : std::min(lo, val);
        hi = first ? val : std::max(hi, val);
        first = false;
      }
      if (ok && il->getNumInits() < at->getSize().getZExtValue()) { lo = std::min<std::int64_t>(lo, 0); hi = std::max<std::int64_t>(hi, 0); }
      if (ok) out = std::make_pair(lo, hi);
    }
    tableRange_[v] = out;
    return out;
  }
  /// After a call: the tracked globals the callee may modify are unknown.
  void callClobbers(const FunctionDecl* fd, State& s) {
    for (const VarDecl* g : globalWrites(fd))
      for (auto it = s.val.begin(); it != s.val.end();)
        if (it->first->getCanonicalDecl() == g) it = s.val.erase(it);
        else ++it;
  }

  // -- GNU extensions used by intrinsic headers (CMSIS Core) -------------------
  /// The statements of `({ ... })` if they are straight-line: declarations,
  /// expressions and inline assembly (no control flow).
  static std::optional<std::vector<const Stmt*>> straightLine(const StmtExpr* se) {
    std::vector<const Stmt*> out;
    for (const Stmt* st : se->getSubStmt()->body()) {
      if (isa<NullStmt>(st)) continue;
      if (!isa<DeclStmt>(st) && !isa<Expr>(st) && !isa<GCCAsmStmt>(st)) return std::nullopt;
      if (const auto* a = dyn_cast<GCCAsmStmt>(st); a && a->isAsmGoto()) return std::nullopt;
      out.push_back(st);
    }
    return out;
  }
  /// Inline assembly: one arithmetic unit per instruction of its template (trusted).
  Cost asmCost(const GCCAsmStmt* a) {
    if (a->isAsmGoto()) {
      error(a->getBeginLoc(), "'asm goto' is not supported in a real-time function");
      return Cost{};
    }
    std::string t = a->getAsmString()->getString().str();
    std::uint64_t n = 0;
    bool any = false;
    for (char c : t + "\n") {
      if (c == '\n' || c == ';') { n += any; any = false; }
      else if (!std::isspace(static_cast<unsigned char>(c))) any = true;
    }
    std::string first = t.substr(0, t.find_first_of("\n;"));
    assume("inline assembly ('" + first + "') costs one arithmetic unit per instruction");
    Cost c{};
    for (const Expr* in : a->inputs()) c = seq(c, exprCost(in));
    return seq(c, unit(w_.arith * std::max<std::uint64_t>(1, n)));
  }

  // -- symbols and values ---------------------------------------------------
  bool tracked(const VarDecl* v) { return v && cur().tracked.count(v); }

  void addInputRange(FnCtx& fc, SymId id, QualType t) {
    bool u = t->isUnsignedIntegerOrEnumerationType();
    std::int64_t lo = u ? opts_.inputLo : -opts_.inputHi;
    fc.summary.assumedInputs.push_back(ge(LinExpr::symbol(id), LinExpr::constant(lo)));
    fc.summary.assumedInputs.push_back(le(LinExpr::symbol(id), LinExpr::constant(opts_.inputHi)));
  }

  /// `p->f` (or `(*p).f`) for a pointer parameter `p` and an integer field `f`.
  static std::optional<std::pair<const ParmVarDecl*, const FieldDecl*>> fieldOf(const Expr* e) {
    const auto* me = dyn_cast<MemberExpr>(e->IgnoreParenImpCasts());
    if (!me) return std::nullopt;
    const auto* fd = dyn_cast<FieldDecl>(me->getMemberDecl());
    if (!fd || fd->isBitField() || !isIntType(fd->getType()) || fd->getType().isVolatileQualified())
      return std::nullopt;
    const Expr* base = me->getBase()->IgnoreParenImpCasts();
    if (!me->isArrow()) {
      const auto* uo = dyn_cast<UnaryOperator>(base);
      if (!uo || uo->getOpcode() != UO_Deref) return std::nullopt;
      base = uo->getSubExpr()->IgnoreParenImpCasts();
    }
    const auto* dr = dyn_cast<DeclRefExpr>(base);
    const auto* p = dr ? dyn_cast<ParmVarDecl>(dr->getDecl()) : nullptr;
    if (!p || !p->getType()->isPointerType()) return std::nullopt;
    if (p->getType()->getPointeeType().isVolatileQualified()) return std::nullopt;
    return std::make_pair(p, fd);
  }

  LinExpr freshInt(QualType t, const std::string& name) {
    auto [lo, hi] = symbolRange(t, ctx_);
    return LinExpr::symbol(syms_.fresh(name, lo, hi));
  }

  /// A value about which nothing is known beyond its type.
  LinExpr unknown(QualType t, const char* name = "tmp") {
    if (!isNumType(t)) return LinExpr::poison();
    return freshInt(t, name);
  }

  /// Adds to `s` what a disequality `a != b` gives once the order of `a` and
  /// `b` is known: with `a <= b` it is `a < b`, with `a >= b` it is `a > b`.
  void addDisequalities(State& s, const std::vector<std::pair<LinExpr, LinExpr>>& neq) {
    for (const auto& [a, b] : neq) {
      if (a.poisoned() || b.poisoned()) continue;
      if (entails(syms_, s.facts, le(a, b)))
        s.facts.push_back(lt(a, b));
      else if (entails(syms_, s.facts, ge(a, b)))
        s.facts.push_back(gt(a, b));
    }
  }

  /// Extends `s` with everything known when the condition is true / false.
  void assumeCond(State& s, const CondResult& r, bool value) {
    const auto& facts = value ? r.ifTrue : r.ifFalse;
    s.facts.insert(s.facts.end(), facts.begin(), facts.end());
    addDisequalities(s, value ? r.neqTrue : r.neqFalse);
  }

  LinExpr lookup(const VarDecl* v, State& s) {
    auto it = s.val.find(v);
    if (it != s.val.end() && !it->second.poisoned()) return it->second;
    LinExpr e = freshInt(v->getType(), v->getNameAsString());
    s.val[v] = e;
    return e;
  }

  /// `v` if it provably lies in the range of `t`, an unknown of type `t`
  /// otherwise (this is where wrap-around and truncation are accounted for).
  LinExpr fit(const LinExpr& v, QualType t, State& s) {
    if (isPtrType(t)) return v.poisoned() ? unknown(t) : v;  // an address: no wrap-around
    if (!isIntType(t)) return LinExpr::poison();
    if (v.poisoned()) return unknown(t);
    auto [lo, hi] = typeRange(t, ctx_);
    if (v.isConstant()) {
      std::int64_t c = v.constantTerm();
      return ((!lo || c >= *lo) && (!hi || c <= *hi)) ? v : unknown(t);
    }
    if (lo && *lo != INT64_MIN && !entails(syms_, s.facts, ge(v, LinExpr::constant(*lo))))
      return unknown(t);
    if (hi && *hi != INT64_MAX && !entails(syms_, s.facts, le(v, LinExpr::constant(*hi))))
      return unknown(t);
    return v;
  }

  /// Result of arithmetic in type `t`: unsigned arithmetic wraps, so the value
  /// must be proved in range; signed overflow is undefined behaviour and is
  /// assumed not to happen.
  LinExpr arithResult(const LinExpr& v, QualType t, State& s) {
    if (isPtrType(t)) return v.poisoned() ? unknown(t) : v;  // pointer overflow is undefined
    if (!isIntType(t)) return LinExpr::poison();
    if (v.poisoned()) return unknown(t);
    if (t->isUnsignedIntegerOrEnumerationType() || t->isBooleanType()) return fit(v, t, s);
    return v;
  }

  /// `x / c`, `x >> k`, `x % c`, `x & m` in an unsigned type, the left operand a value of
  /// that type: the result lies between 0 and the operand (or the mask), so it cannot wrap,
  /// and the facts `arith` states about it describe the C value exactly.
  static bool shrinking(BinaryOperatorKind op) {
    return op == BO_Div || op == BO_Shr || op == BO_Rem || op == BO_And;
  }

  /// The size in bytes of what a followed pointer of type `t` points to.
  std::int64_t elemSize(QualType t) {
    return ctx_.getTypeSizeInChars(t->getPointeeType()).getQuantity();
  }

  /// What `++` adds to the value of `e` in a certificate: the element's size for a pointer, else 1.
  std::int64_t certStep(const Expr* e) {
    return isPtrType(e->getType()) ? elemSize(e->getType()) : 1;
  }

  /// `p + k` (or `p - k`) for a pointer `p` of type `t` and an integer `k`: the address moves
  /// by `k` elements.
  LinExpr ptrMove(const LinExpr& p, const LinExpr& k, QualType t, bool sub) {
    if (p.poisoned() || k.poisoned()) return unknown(t);
    const LinExpr d = k.scaled(elemSize(t));
    return sub ? p - d : p + d;
  }

  /// Pointers compared or subtracted are followed as addresses, which is right only when both
  /// point into one array (or one past its end), as C requires: stated as an assumption.
  void assumeSameArray() {
    if (!stack_.empty())
      assume("the pointers that '" + cur().fn->getQualifiedNameAsString() +
             "' compares or subtracts point into the same array (or one past its end), as C requires");
  }

  /// A pointer of the family of the function being analysed (followed as a count).
  bool member(const VarDecl* v) {
    return !stack_.empty() && cur().familyOn && v && cur().family->members.count(v);
  }
  /// Does `e` read a pointer of the family?
  bool refsMember(const Stmt* e) {
    if (!e) return false;
    if (const auto* d = dyn_cast<DeclRefExpr>(e))
      if (member(dyn_cast<VarDecl>(d->getDecl()))) return true;
    for (const Stmt* c : e->children())
      if (refsMember(c)) return true;
    return false;
  }
  /// `X` for a move by `X * es` (1 for `es`), `es` the family's size: proved not to wrap around
  /// when the product is unsigned (else an error, and nothing).
  std::optional<LinExpr> familyStep(const Expr* m, State& s, SourceLocation loc) {
    auto st = strideOf(m, ctx_);
    if (!st || st->first != cur().family->stride) return std::nullopt;
    if (!st->second) return LinExpr::constant(1);
    LinExpr x = eval(st->second, s);
    const QualType mt = stripKeep(m, ctx_)->getType();
    bool ok = !x.poisoned();
    if (ok && mt->isUnsignedIntegerOrEnumerationType()) {
      const std::optional<std::int64_t> hi = typeRange(mt, ctx_).second;
      const std::int64_t limit = (hi ? *hi : INT64_MAX) / cur().strideMax;
      ok = entails(syms_, s.facts, ge(x, LinExpr::constant(0))) &&
           entails(syms_, s.facts, le(x, LinExpr::constant(limit)));
    }
    if (!ok && std::getenv("CROSSCHECK_STRIDE_DEBUG")) {
      std::optional<Interval> b = x.poisoned() ? std::nullopt : boundsOf(syms_, s.facts, x);
      std::fprintf(stderr, "stride step %s: [%s, %s]\n", x.poisoned() ? "poison" : x.str(syms_).c_str(),
                   b && b->lo ? std::to_string(*b->lo).c_str() : "-", b && b->hi ? std::to_string(*b->hi).c_str() : "-");
    }
    if (!ok) {
      cur().familyBroken = true;
      error(loc, "cannot prove that this multiple of '" + cur().family->stride->getNameAsString() +
                     "' does not wrap around (the pointers moved by it are followed in steps of '" +
                     cur().family->stride->getNameAsString() + "')");
      return std::nullopt;
    }
    return x;
  }

  /// Does every value of `from` fit in `to`?
  bool widens(QualType from, QualType to) {
    if (!isIntType(from) || !isIntType(to)) return false;
    auto [flo, fhi] = typeRange(from, ctx_);
    auto [tlo, thi] = typeRange(to, ctx_);
    bool loOk = !tlo || (flo && *flo >= *tlo);
    bool hiOk = !thi || (fhi && *fhi <= *thi);
    return loOk && hiOk;
  }

  std::optional<std::int64_t> constantValue(const Expr* e) {
    if (!e || e->isValueDependent() || !isIntType(e->getType()) || e->isGLValue()) return std::nullopt;
    if (e->HasSideEffects(ctx_)) return std::nullopt;
    Expr::EvalResult r;
    if (!e->EvaluateAsInt(r, ctx_)) return std::nullopt;
    return toInt64(r.Val.getInt());
  }

  // -- expression evaluation (extensional layer) ----------------------------
  LinExpr eval(const Expr* e, State& s);
  void evalChildren(const Expr* e, State& s);
  LinExpr evalCall(const CallExpr* call, State& s);
  LinExpr evalBinary(const BinaryOperator* bo, State& s);
  LinExpr arith(BinaryOperatorKind op, const LinExpr& a, const LinExpr& b, QualType t, State& s);
  CondResult evalCond(const Expr* e, State& s);
  /// The cases of a test without side effects when it has the value `value`: a list of
  /// conjunctions of facts, one of which holds (a disjunctive normal form; `a || b` true is
  /// `a` or `!a && b`, `a != b` is `a < b` or `a > b`). Empty when more than `cap` cases.
  std::vector<std::vector<Constraint>> condAlts(const Expr* e, const State& s, bool value,
                                                std::size_t cap);
  /// Whether `e` has a `||` true or a `&&` false at its top (under negations): a test
  /// whose truth is a disjunction.
  static bool disjunctive(const Expr* e, bool value);
  void assignVar(const VarDecl* v, const LinExpr& value, State& s);
  void checkContract(const FunctionDecl* callee, const std::vector<LinExpr>& args,
                     const std::vector<const Expr*>& argExprs, SourceLocation loc, State& s);

  // -- cost (intensional layer) ---------------------------------------------
  Cost exprCost(const Expr* e);
  Cost childrenCost(const Expr* e);
  Cost calleeCost(const CallExpr* call);
  Cost functionCost(const FunctionDecl* fd, SourceLocation loc, const CallExpr* call = nullptr);

  // -- statements -----------------------------------------------------------
  Cost exec(const Stmt* s, std::vector<State>& states);
  Cost execDecl(const DeclStmt* ds, std::vector<State>& states);
  Cost execIf(const IfStmt* is, std::vector<State>& states);
  Cost execSwitch(const SwitchStmt* ss, std::vector<State>& states);
  Cost execRangeFor(const CXXForRangeStmt* fs, std::vector<State>& states);
  Cost execLoop(const Stmt* loop, const Expr* cond, const Stmt* body, const Expr* inc, bool isDo,
                std::optional<std::uint64_t> annotated, std::vector<State>& states);

  State mergeStates(const std::vector<State>& in);
  void limitStates(std::vector<State>& states);
  State havoc(const State& s, const std::map<const VarDecl*, ModInfo>& mods,
              std::map<const VarDecl*, SymId>* fresh = nullptr);
  std::optional<std::uint64_t> loopBoundMarker(const Stmt* body);
  std::string potentialString(const RankingResult& r, const std::vector<std::string>& names);

  // -- functions ------------------------------------------------------------
  const Summary& analyzeFunction(const FunctionDecl* def, const Context& context = {});
  /// Is the search budget of the function being analysed (option `budget`) left? Marks
  /// the report when it is not. Certificate lowerings count 100 units each.
  bool runGuardSplit_ = true;  ///< split a loop guard's disequality into two paths
  bool lastLoopOk_ = false;    ///< the loop `execLoop` just analysed has a bound or a potential
  bool searchBudgetLeft() {
    if (opts_.budget == 0 || stack_.empty()) return true;
    FnCtx& f = cur();
    if (solverCalls() - f.queriesAtStart + 100 * f.lowerings < opts_.budget) return true;
    f.summary.report.budgetExhausted = true;
    return false;
  }
  State enterFunction(const FunctionDecl* def, FnCtx& fc);
  const Contract& contractOf(const FunctionDecl* def);
  bool callsItself(const FunctionDecl* def);
  /// The parameters of a function that calls itself whose value is the same in every
  /// activation: never written nor taken by address in its body, and passed unchanged as
  /// the same argument by each of its calls of itself.
  std::vector<bool> passedThrough(const FunctionDecl* def);
  void recordCall(const CallExpr* call, const FunctionDecl* fd, const std::vector<LinExpr>& args,
                  const std::vector<const Expr*>& argExprs, State& s);
  Context contextFor(const CallExpr* call, const FunctionDecl* def);
  void fillInContext(Report& report, const std::vector<const FunctionDecl*>& roots);
  std::vector<std::string> responseTimes(Report& report, const std::vector<const FunctionDecl*>& defs);

  // -- certificates (docs/certificate-format.md) ------------------------------
 public:
  struct CertCtx;
  struct CertPiece;

 private:
  /// A function of the program certificate: its index and the variables (and logical
  /// variables, in order) of its parameters.
  struct CertFunInfo {
    std::size_t index = 0;
    std::vector<std::size_t> ghostVars;
    std::vector<const ParmVarDecl*> ghostParams;
    /// Option `symbolic`: further logical variables, after those of the parameters, each
    /// equal at entry to an affine expression of the parameters (`-x`, `x - y`), so that a
    /// bound can decrease in a parameter or depend on a difference; with their names.
    std::vector<cert::PExp> extraGhosts;
    std::vector<std::string> extraNames;
    /// The variables of the function's own certificate (its parameters and locals, and
    /// those of the callees it inlines), its flag variables by name and its scratch
    /// variables: reused when the function is inlined, so that the inlined code is its
    /// certified body, which the checker accepts for a call of the source (mini-C `vmatch`).
    std::map<const VarDecl*, std::size_t> vars;
    std::map<std::string, std::size_t> flags;
    std::map<const Expr*, std::size_t> olds;
  };
  /// A callee whose summary's bound mentions only its parameters' logical variables, not the
  /// extra ones (`-x`, `x - y` of option `symbolic`): for certificates with potentials it is
  /// called with its parameters only, its precondition kept to the facts over them (the extra
  /// variables are defined from the parameters, so the shorter summary follows from the full).
  bool slimSummary(const CertFunInfo& ci) const;
  std::optional<std::pair<CertPiece, std::size_t>> certDivArg(CertCtx& cc, const Expr* arg, QualType pt,
                                                             const cert::Assn& pre);
  std::optional<CertPiece> certCallNode(CertCtx& cc, const CertFunInfo& ci,
                                        const std::vector<const Expr*>& args, const cert::Assn& pre);
  std::optional<CertFunInfo> contractFun(CertCtx& cc, const FunctionDecl* fd);
  bool certificate(const FunctionDecl* def, std::string& reason, cert::SB& bound,
                   std::optional<std::uint64_t>& numeric, std::string& summary, bool potMode = false);
  std::optional<CertPiece> certStmt(CertCtx& cc, const Stmt* s, const cert::Assn& pre);
  std::optional<CertPiece> certList(CertCtx& cc, const std::vector<const Stmt*>& list,
                                    std::size_t from, const cert::Assn& pre);
  /// `w`: the weight, `costOf(e)` if absent (0 for an update that its expression pays).
  std::optional<CertPiece> certExpr(CertCtx& cc, const Expr* e, const cert::Assn& pre,
                                    std::optional<std::uint64_t> w = std::nullopt);
  /// The updates inside `e` that run before it (`minic::movableUpdates`), lowered as statements of
  /// weight 0 and marked as moved in `m`; `any`: whether there are some.
  std::optional<CertPiece> certUpdates(CertCtx& cc, const Expr* e, bool value, minic::MovedScope& m, bool& any,
                                       const cert::Assn& pre);
  std::optional<CertPiece> certExprAfterCalls(CertCtx& cc, const Expr* e, const cert::Assn& pre, std::optional<std::uint64_t> w = std::nullopt);
  std::optional<CertPiece> certIf(CertCtx& cc, const IfStmt* is, const std::vector<const Stmt*>& thenList,
                                  const std::vector<const Stmt*>& elseList, const cert::Assn& pre);
  std::optional<CertPiece> certCall(CertCtx& cc, const CallExpr* call, const cert::Assn& pre);
  std::optional<CertPiece> certSwitch(CertCtx& cc, const SwitchStmt* ss, const cert::Assn& pre);
  void armSums(const CertPiece& b1, const CertPiece& b2, cert::Assn& cands) const;
  using BranchF = std::function<std::optional<CertPiece>(const cert::Assn&)>;
  std::optional<CertPiece> certCond(CertCtx& cc, const Expr* e, std::uint64_t w, const BranchF& thenF,
                                    const BranchF& elseF, const cert::Assn& pre);
  std::optional<CertPiece> certLeaf(CertCtx& cc, const std::optional<cert::PExp>& g, std::uint64_t w,
                                    const BranchF& thenF, const BranchF& elseF, const cert::Assn& pre);
  std::optional<CertPiece> certIfThen(CertCtx& cc, const cert::PExp& g, std::uint64_t w,
                                      const std::function<std::optional<CertPiece>(const cert::Assn&)>& thenF,
                                      const std::function<std::optional<CertPiece>(const cert::Assn&)>& elseF,
                                      const cert::Assn& pre, bool eq = false);
  bool certTestList(CertCtx& cc, const Expr* e, std::vector<cert::PExp>& out, bool& nondet,
                    std::optional<cert::PExp>* ne = nullptr);
  std::optional<CertPiece> certStoreDivisionOf(CertCtx& cc, std::uint64_t w, std::size_t x, const cert::PExp& y,
                                               BinaryOperatorKind op, std::int64_t cv, const cert::Assn& pre, bool isSigned);
  /// With `minic`: the lowering of code that is not reached (to go inside a dead node),
  /// or null; a failure there is not a failure of the certificate.
  cert::NodeP deadCode(CertCtx& cc, const std::function<std::optional<CertPiece>()>& lower);
  std::optional<CertPiece> certCallsIn(CertCtx& cc, const Expr* e, const cert::Assn& pre);
  std::optional<CertPiece> certLoop(CertCtx& cc, const Stmt* loop, const Expr* cond,
                                    const Stmt* body, const Expr* inc, const cert::Assn& pre);
  /// `first; while (cond) body`, for a loop whose first iteration `first` runs before its test
  /// (`CertCtx::Peeled`): the loop lowered as the continuation of the first copy, so that a
  /// `return` there guards it as the elimination of jumps does (`MiniC.elim`, case `doLoop`).
  std::optional<CertPiece> certPeeled(CertCtx& cc, const Stmt* loop, const Expr* cond, const Stmt* body,
                                      std::vector<const Stmt*> first, const cert::Assn& pre);
  std::optional<CertPiece> certLoopCore(CertCtx& cc, const Stmt* loop, const Expr* cond,
                                    const Stmt* body, const Expr* inc, const cert::Assn& pre);
  std::optional<CertPiece> certAssign(CertCtx& cc, std::uint64_t w, std::size_t x,
                                      const std::optional<cert::PExp>& a, const cert::Assn& pre);
  std::optional<cert::PExp> certAffine(CertCtx& cc, const Expr* e);
  std::optional<cert::PExp> certModular(CertCtx& cc, const Expr* e, unsigned width);
  std::optional<cert::PExp> certValueFor(CertCtx& cc, std::size_t x, const Expr* e);
  std::optional<CertPiece> certStoreCond(CertCtx& cc, std::uint64_t w, std::size_t x, const Expr* e,
                                         const cert::Assn& pre);
  std::optional<CertPiece> certStore(CertCtx& cc, std::uint64_t w, std::size_t x,
                                     const std::optional<cert::PExp>& a, const cert::Assn& pre);
  /// `x = y OP c` for OP in >>, /, %, & and a constant c: an unknown value with the facts
  /// that hold of it (`havocC`), guarded by `y >= 0` where they need it. No value: the
  /// expression is not of that form.
  /// `x = tab[i]` for a constant table: an unknown value in [min, max] of its entries.
  std::optional<CertPiece> certRead(CertCtx& cc, std::uint64_t w, std::size_t x, const ParmVarDecl* arr,
                                    const Expr* idx, const cert::Assn& pre);
  std::optional<CertPiece> certArrFacts(CertCtx& cc, std::size_t arr, const cert::PExp& idx,
                                        const cert::Assn& pre);
  void readForall(CertCtx& cc, const FunctionDecl* def, const std::vector<const ParmVarDecl*>& params,
                  const CallExpr* marker);
  std::optional<CertPiece> certStoreTable(CertCtx& cc, std::uint64_t w, std::size_t x, QualType xt,
                                          const Expr* rhs, const cert::Assn& pre);
  std::optional<CertPiece> certStoreDivision(CertCtx& cc, std::uint64_t w, std::size_t x,
                                             QualType xt, const Expr* lhs, BinaryOperatorKind op,
                                             const Expr* rhs, QualType rt, const cert::Assn& pre);
  std::optional<cert::PExp> certTest(CertCtx& cc, const Expr* e);
  std::uint64_t costOf(const Expr* e);
  std::vector<std::string> certificates_;
  // The program certificate of the translation unit: variables, functions, and the
  // functions (checked or contracts) that calls can refer to.
  std::vector<std::string> certNames_{"?choice", "?cost"};
  std::map<std::size_t, unsigned> certUWidth_;
  std::map<std::size_t, std::pair<std::int64_t, std::int64_t>> certNarrow_;
  std::map<const VarDecl*, std::size_t> certGlobalVar_;
  std::vector<cert::FunJson> certFuns_;
  /// Programs lowered in the potential mode (`CertCtx::potMode`), for functions without an
  /// ordinary certificate: only for `pot-certificates`, never in the ordinary file.
  std::vector<cert::FunJson> potFuns_;
  /// The functions of `potFuns_` outside recursive groups that callers lowered in the potential
  /// mode call through a summary instead of copying their code (`memcpy(q, &a, n)` of a fixed
  /// size): a placeholder number (`kPotPlaceholder + n`) in the callers' programs and sources,
  /// renumbered once the callee's certificate with potentials gives a summary (`sbAbove`).
  struct PotCallee {
    std::size_t placeholder = 0;
    std::string name;
    CertFunInfo info;               ///< its parameters' variables
    cert::Assn pre;                 ///< its precondition, over its parameters' logical variables
    std::vector<std::size_t> mods;  ///< what it may write
  };
  std::map<const FunctionDecl*, PotCallee> potCallee_;
  /// The functions of `potFuns_` (position, definition) whose program copies a callee's code:
  /// lowered again at the end of the run when one of their callees became a `potCallee_` after
  /// them (`relowerPotCallers`).
  std::vector<std::pair<std::size_t, const FunctionDecl*>> potInlined_;
  void relowerPotCallers();
  static constexpr std::size_t kPotPlaceholder = std::size_t{1} << 41;
  /// The recursive functions among `potFuns_` (Lean `recGroupOk`): name, position in
  /// `potFuns_`, the placeholder number of their summary in their program and source, and
  /// their number of parameters (the logical variables of their summary).
  struct PotRec {
    std::string name;
    std::size_t at = 0, placeholder = 0, params = 0;
    std::vector<std::size_t> vars;  ///< the parameters' variables
    std::size_t group = 0;          ///< its group (functions with the same number)
  };
  /// The certificate of a recursive function: its program renumbered, the summary's bound,
  /// what the checker reads in its field `recursive`, and the source renumbered.
  struct RecFound {
    cert::PotResult r;
    cert::SB bound;
    /// The bound's logarithmic terms (Lean `FunCert.lgb`).
    std::vector<std::pair<std::uint64_t, std::size_t>> lgb;
    /// The precondition, with the facts of the logical variables defined from the parameters.
    cert::Assn pre;
    cert::RecJson rec;
    std::optional<std::string> source;
    /// The functions called by the group (the same list in every certificate of the group),
    /// and the group's summaries by number.
    std::set<std::size_t> calls;
    std::map<std::size_t, std::pair<std::string, cert::CallSummary>> summaries;
    /// Its recursion context (the group's ranks, its own rank, terms, its bound as the cap), for the search of
    /// its graph certificate.
    cert::RecCtxC ctx;
  };
  std::optional<std::vector<cert::Lin>> groupRanks(const std::vector<const PotRec*>& grp,
                                             const std::vector<std::vector<const cert::Node*>>& sites,
                                             const std::map<std::size_t, std::size_t>& member);
  std::map<std::string, RecFound> recGroupSearch(const std::vector<const PotRec*>& grp,
                                                 const std::vector<std::optional<cert::CallSummary>>& contracts,
                                                 std::string& why);
  std::vector<PotRec> potRec_;
  static constexpr std::size_t kRecPlaceholder = std::size_t{1} << 40;
  /// Recursive groups (Lean `recGroupOk`): the functions that may call each other, by the
  /// syntax (`recGroupOf`, definitions in source order; empty for a function that is not
  /// recursive). Certified at the end of the run, once all their functions are analysed
  /// (`certifyGroup`).
  std::vector<const FunctionDecl*> recGroupOf(const FunctionDecl* def);
  /// Silent analyses (`monotoneContext`): errors not printed, results not cached.
  int quiet_ = 0;
  std::deque<Summary> quietStore_;
  /// For the function being checked by `monotoneContext`: per parameter, whether every call
  /// of itself passes a value at most (first) / at least (second) the parameter's value at
  /// its entry.
  const FunctionDecl* monoTarget_ = nullptr;
  std::vector<std::pair<bool, bool>> monotone_;
  /// The calling context of a function that calls itself, keeping a parameter's upper end
  /// only if every call of itself passes a value at most the parameter's value at the entry
  /// (then no activation gets more than the first), and its lower end only if at least;
  /// checked on a silent analysis in that context.
  Context monotoneContext(const FunctionDecl* def, const Context& context);
  std::map<const FunctionDecl*, std::vector<const FunctionDecl*>> recGroups_;
  std::vector<std::vector<const FunctionDecl*>> pendingGroups_;
  void certifyGroup(const std::vector<const FunctionDecl*>& group);
  /// A function of a group being lowered: the placeholder number of its summary, its
  /// parameters with their variables (the logical variables of its summary, in order).
  struct RecMember {
    std::size_t placeholder = 0;
    std::vector<std::pair<const ParmVarDecl*, std::size_t>> params;
  };
  /// The group being lowered by `certifyGroup`: its functions, the variables a call may write,
  /// the variables of each function in the round before, and the program of the last one.
  struct GroupLowering {
    std::map<const FunctionDecl*, RecMember> members;
    std::vector<std::size_t> mods;
    struct Saved {
      std::map<const VarDecl*, std::size_t> vars;
      std::map<std::string, std::size_t> flags;
      std::map<const Expr*, std::size_t> olds;
    };
    std::map<const FunctionDecl*, Saved> saved;
    std::optional<cert::FunJson> out;
  };
  GroupLowering* lowering_ = nullptr;
  std::size_t groupCount_ = 0;
  /// Why a function of a group got no certificate with potentials (by name).
  std::map<std::string, std::string> potFail_;
  std::map<const FunctionDecl*, std::vector<const FunctionDecl*>> calleesOf_;
  std::map<std::string, std::vector<cert::Lin>> potDefs_;  ///< recursive functions: logical variables defined from the parameters
  std::map<std::string, std::vector<std::string>> potGhosts_;  ///< the logical variables: parameters
  std::map<const FunctionDecl*, CertFunInfo> certFunOf_;
  std::map<const FunctionDecl*, CertFunInfo> certContractOf_;
  bool onStack(const FunctionDecl* fd) {
    for (const auto& c : stack_)
      if (c->fn->getCanonicalDecl() == fd->getCanonicalDecl()) return true;
    return false;
  }

  ASTContext& ctx_;
  const Options& opts_;
  CostModel w_;
  SymbolTable syms_;
  unsigned errorId_ = 0, remarkId_ = 0;
  unsigned warningId_ = 0;
  std::vector<std::unique_ptr<FnCtx>> stack_;
  std::map<SummaryKey, Summary> cache_;
  std::map<const FunctionDecl*, Contract> contracts_;
  std::map<const FunctionDecl*, bool> selfRecursive_;
  std::map<const FunctionDecl*, unsigned> specialisations_;
  std::set<std::pair<unsigned, std::string>> printed_;
  struct HeldError {
    const FunctionDecl* fn;  ///< the function it was found in (canonical)
    SourceLocation loc;
    std::string msg;
  };
  std::vector<HeldError> held_;
};

// ===========================================================================
// Expression evaluation.
// ===========================================================================

void Analyzer::assignVar(const VarDecl* v, const LinExpr& value, State& s) {
  if (value.poisoned())
    s.val.erase(v);
  else
    s.val[v] = value;
}

void Analyzer::evalChildren(const Expr* e, State& s) {
  for (const Stmt* c : e->children())
    if (const auto* ce = dyn_cast_or_null<Expr>(c)) eval(ce, s);
}

LinExpr Analyzer::arith(BinaryOperatorKind op, const LinExpr& a, const LinExpr& b, QualType t,
                        State& s) {
  if (a.poisoned() || b.poisoned()) return unknown(t);
  auto nonNegative = [&](const LinExpr& x) {
    if (x.isConstant()) return x.constantTerm() >= 0;
    return entails(syms_, s.facts, ge(x, LinExpr::constant(0)));
  };
  auto divide = [&](std::int64_t c) -> LinExpr {
    if (c <= 0) return unknown(t);
    if (a.isConstant()) return LinExpr::constant(a.constantTerm() / c);
    if (c == 1) return a;
    if (!nonNegative(a)) return unknown(t);
    // q = a / c with a >= 0:  c*q <= a <= c*q + c - 1.
    LinExpr q = unknown(t, "quot");
    s.facts.push_back(le(q.scaled(c), a));
    s.facts.push_back(le(a, q.scaled(c) + LinExpr::constant(c - 1)));
    s.facts.push_back(ge(q, LinExpr::constant(0)));
    return q;
  };
  switch (op) {
    case BO_Add: return a + b;
    case BO_Sub: return a - b;
    case BO_Mul: {
      if (a.isConstant()) return b.scaled(a.constantTerm());
      if (b.isConstant()) return a.scaled(b.constantTerm());
      // a factor that the facts pin to one number is that number (`n * es` where the calling
      // context gives `es = 24`)
      auto pinned = [&](const LinExpr& x) -> std::optional<std::int64_t> {
        const std::optional<Interval> r = boundsOf(syms_, s.facts, x);
        if (r && r->lo && r->hi && *r->lo == *r->hi) return *r->lo;
        return std::nullopt;
      };
      if (auto c = pinned(a)) return b.scaled(*c);
      if (auto c = pinned(b)) return a.scaled(*c);
      return unknown(t);
    }
    case BO_Div: {
      if (b.isConstant()) return divide(b.constantTerm());
      // a divisor that the facts pin to one number is that number (`(pj - a) / es`, `es = 24`)
      const std::optional<Interval> r = boundsOf(syms_, s.facts, b);
      if (r && r->lo && r->hi && *r->lo == *r->hi) return divide(*r->lo);
      return unknown(t);
    }
    case BO_Rem: {
      if (!b.isConstant() || b.constantTerm() <= 0) return unknown(t);
      std::int64_t c = b.constantTerm();
      if (a.isConstant()) return LinExpr::constant(a.constantTerm() % c);
      LinExpr r = unknown(t, "rem");
      if (nonNegative(a)) {
        s.facts.push_back(ge(r, LinExpr::constant(0)));
        s.facts.push_back(le(r, a));
      } else {
        s.facts.push_back(ge(r, LinExpr::constant(-(c - 1))));
      }
      s.facts.push_back(le(r, LinExpr::constant(c - 1)));
      return r;
    }
    case BO_Shl:
      if (b.isConstant() && b.constantTerm() >= 0 && b.constantTerm() < 62)
        return a.scaled(std::int64_t{1} << b.constantTerm());
      return unknown(t);
    case BO_Shr:
      if (b.isConstant() && b.constantTerm() >= 0 && b.constantTerm() < 62)
        return divide(std::int64_t{1} << b.constantTerm());
      return unknown(t);
    case BO_And: {
      // x & m with a constant m >= 0 lies in [0, m].
      const LinExpr* mask = a.isConstant() ? &a : b.isConstant() ? &b : nullptr;
      if (!mask || mask->constantTerm() < 0) return unknown(t);
      if (a.isConstant() && b.isConstant())
        return LinExpr::constant(a.constantTerm() & b.constantTerm());
      LinExpr r = unknown(t, "masked");
      s.facts.push_back(ge(r, LinExpr::constant(0)));
      s.facts.push_back(le(r, *mask));
      return r;
    }
    default:
      return unknown(t);
  }
}

LinExpr Analyzer::evalBinary(const BinaryOperator* bo, State& s) {
  QualType t = bo->getType();
  BinaryOperatorKind op = bo->getOpcode();

  if (op == BO_Comma) {
    eval(bo->getLHS(), s);
    return eval(bo->getRHS(), s);
  }
  if (op == BO_Assign) {
    LinExpr v = eval(bo->getRHS(), s);
    const VarDecl* var = TrackScan::varOf(bo->getLHS());
    if (tracked(var)) {
      assignVar(var, v, s);
      return v;
    }
    eval(bo->getLHS(), s);
    return unknown(t);
  }
  if (bo->isCompoundAssignmentOp()) {
    const VarDecl* var = TrackScan::varOf(bo->getLHS());
    LinExpr rhs = eval(bo->getRHS(), s);
    if (!tracked(var)) {
      eval(bo->getLHS(), s);
      return unknown(t);
    }
    // a pointer of the family: by steps of its size
    if (member(var)) {
      std::optional<LinExpr> x = familyStep(bo->getRHS(), s, bo->getExprLoc());
      LinExpr v = x ? (op == BO_SubAssign ? lookup(var, s) - *x : lookup(var, s) + *x) : unknown(var->getType());
      assignVar(var, v, s);
      return v;
    }
    // a pointer moved by `+=` / `-=`: by elements
    if (isPtrType(var->getType())) {
      LinExpr v = (op == BO_AddAssign || op == BO_SubAssign) && isIntType(bo->getRHS()->getType())
                      ? ptrMove(lookup(var, s), rhs, var->getType(), op == BO_SubAssign)
                      : unknown(var->getType());
      assignVar(var, v, s);
      return v;
    }
    const auto* cao = cast<CompoundAssignOperator>(bo);
    QualType compTy = cao->getComputationResultType();
    LinExpr curVal = lookup(var, s);
    if (!widens(var->getType(), cao->getComputationLHSType())) curVal = fit(curVal, cao->getComputationLHSType(), s);
    BinaryOperatorKind aop = BinaryOperator::getOpForCompoundAssignment(op);
    LinExpr v = arith(aop, curVal, rhs, compTy, s);
    bool exactShrink = shrinking(aop) && compTy->isUnsignedIntegerType() &&
                       ctx_.hasSameUnqualifiedType(compTy, var->getType()) && !v.poisoned();
    if (!exactShrink) {
      v = arithResult(v, compTy, s);
      if (!v.poisoned() && !(compTy->isSignedIntegerOrEnumerationType() &&
                             ctx_.hasSameUnqualifiedType(compTy, var->getType())))
        v = fit(v, var->getType(), s);
    }
    assignVar(var, v, s);
    return v;
  }
  if (bo->isComparisonOp() || bo->isLogicalOp()) {
    evalCond(bo, s);
    return unknown(t, "flag");
  }
  // the family's `(p - q) / es`: the difference of the counts
  if (op == BO_Div && cur().familyOn)
    if (const BinaryOperator* sub = strideDiv(bo, ctx_);
        sub && strideOf(bo->getRHS(), ctx_)->first == cur().family->stride && refsMember(sub)) {
      LinExpr d = eval(sub->getLHS(), s) - eval(sub->getRHS(), s);
      eval(bo->getRHS(), s);
      assumeSameArray();
      if (d.poisoned()) return unknown(t);
      // an unsigned division converts the difference first: exact when it is not negative
      if (t->isUnsignedIntegerOrEnumerationType() && !entails(syms_, s.facts, ge(d, LinExpr::constant(0))))
        return unknown(t);
      return fit(d, t, s);
    }
  LinExpr a = eval(bo->getLHS(), s);
  LinExpr b = eval(bo->getRHS(), s);
  // pointers: `p + k`, `k + p`, `p - k` move by elements, `p - q` counts the elements between
  {
    const QualType lt = bo->getLHS()->getType(), rt = bo->getRHS()->getType();
    // a pointer of the family moved by a multiple of its size: by that many steps
    if ((op == BO_Add || op == BO_Sub) && isPtrType(t) && refsMember(isPtrType(lt) ? bo->getLHS() : bo->getRHS())) {
      const bool lp = isPtrType(lt);
      std::optional<LinExpr> x = familyStep(lp ? bo->getRHS() : bo->getLHS(), s, bo->getExprLoc());
      const LinExpr& p = lp ? a : b;
      if (!x || p.poisoned()) return unknown(t);
      return op == BO_Sub ? p - *x : p + *x;
    }
    if (op == BO_Add && isPtrType(lt) && isIntType(rt)) return ptrMove(a, b, lt, false);
    if (op == BO_Add && isIntType(lt) && isPtrType(rt)) return ptrMove(b, a, rt, false);
    if (op == BO_Sub && isPtrType(lt) && isIntType(rt)) return ptrMove(a, b, lt, true);
    if (op == BO_Sub && isPtrType(lt) && isPtrType(rt) && isIntType(t)) {
      if (a.poisoned() || b.poisoned() || elemSize(lt) != elemSize(rt)) return unknown(t);
      assumeSameArray();
      const std::int64_t z = elemSize(lt);
      if (z == 1) return a - b;
      // both in one array: the difference of the addresses is exactly z times the result
      LinExpr q = unknown(t, "ptrdiff");
      if (q.poisoned()) return q;
      s.facts.push_back(le(q.scaled(z), a - b));
      s.facts.push_back(ge(q.scaled(z), a - b));
      return q;
    }
    if (isPtrType(lt) || isPtrType(rt) || isPtrType(t)) return unknown(t);
  }
  if (!isIntType(t)) return LinExpr::poison();
  if (shrinking(op) && t->isUnsignedIntegerType() &&
      ctx_.hasSameUnqualifiedType(bo->getLHS()->getType(), t)) {
    LinExpr v = arith(op, a, b, t, s);
    return v.poisoned() ? unknown(t) : v;
  }
  return arithResult(arith(op, a, b, t, s), t, s);
}

void Analyzer::checkContract(const FunctionDecl* callee, const std::vector<LinExpr>& args,
                             const std::vector<const Expr*>& argExprs, SourceLocation loc,
                             State& s) {
  const std::vector<std::optional<SymId>>* paramSyms = nullptr;
  const std::vector<Constraint>* requires_ = nullptr;
  bool self = !stack_.empty() && callee->getCanonicalDecl() == cur().fn->getCanonicalDecl();
  if (self) {
    paramSyms = &cur().summary.paramSyms;
    requires_ = &cur().summary.requires_;
  } else {
    if (cur().speculative) return;  // nothing is reported or recorded there
    const FunctionDecl* def = nullptr;
    if (!callee->hasBody(def) || !def->getBody() || def->isDependentContext()) return;
    const Contract& ct = contractOf(def);
    paramSyms = &ct.paramSyms;
    requires_ = &ct.requires_;
  }
  if (!requires_->empty()) {
    std::map<SymId, LinExpr> sigma;
    for (std::size_t i = 0; i < paramSyms->size() && i < args.size(); ++i) {
      if (!(*paramSyms)[i]) continue;
      LinExpr a = args[i];
      if (a.poisoned()) a = unknown(argExprs[i]->getType(), "arg");
      if (a.poisoned()) a = freshInt(ctx_.LongLongTy, "arg");
      sigma[*(*paramSyms)[i]] = a;
    }
    for (const Constraint& c : *requires_) {
      Constraint inst{c.e.substitute(sigma)};
      if (!entails(syms_, s.facts, inst)) {
        error(loc, "cannot prove the precondition of '" + callee->getNameAsString() +
                       "' at this call (CROSSCHECK_RANGE / CROSSCHECK_REQUIRE)");
        break;
      }
    }
  }
  if (self && !cur().speculative) {
    FnCtx& c = cur();
    RecSite site;
    site.premises = s.facts;
    for (unsigned p : c.slotParams) {
      LinExpr a = p < args.size() ? args[p] : LinExpr::poison();
      if (a.poisoned()) a = freshInt(callee->getParamDecl(p)->getType(), "arg");
      site.args.push_back(a);
    }
    c.recSites.push_back(site);
    if (c.loopDepth > 0) c.recImprecise = true;
  }
  if (self) {  // on the path, also in trial runs (a loop's paths, `recLoopPaths`)
    std::vector<LinExpr> args1;
    for (unsigned p : cur().slotParams) {
      LinExpr a = p < args.size() ? args[p] : LinExpr::poison();
      if (a.poisoned()) a = freshInt(callee->getParamDecl(p)->getType(), "arg");
      args1.push_back(a);
    }
    s.selfCalls.push_back(std::move(args1));
  }
}

LinExpr Analyzer::evalCall(const CallExpr* call, State& s) {
  eval(call->getCallee(), s);
  std::vector<LinExpr> args;
  std::vector<const Expr*> argExprs;
  for (const Expr* a : call->arguments()) {
    args.push_back(eval(a, s));
    // a pointer of the family is a count, not an address: not passed on
    if (isPtrType(a->getType()) && refsMember(a)) args.back() = LinExpr::poison();
    argExprs.push_back(a);
  }
  const FunctionDecl* fd = call->getDirectCallee();
  if (fd) {
    // For `a.operator+(b)` written as `a + b`, the object is argument 0.
    if (isa<CXXOperatorCallExpr>(call))
      if (const auto* md = dyn_cast<CXXMethodDecl>(fd); md && md->isInstance() && !args.empty()) {
        args.erase(args.begin());
        argExprs.erase(argExprs.begin());
      }
    checkContract(fd, args, argExprs, call->getExprLoc(), s);
    recordCall(call, fd, args, argExprs, s);
    callClobbers(fd, s);
  }
  return unknown(call->getType(), "result");
}

LinExpr Analyzer::eval(const Expr* e, State& s) {
  if (!e) return LinExpr::poison();
  e = e->IgnoreParens();
  QualType t = e->getType();

  if (auto c = constantValue(e)) return LinExpr::constant(*c);

  if (const auto* ce = dyn_cast<CastExpr>(e)) {
    const Expr* sub = ce->getSubExpr();
    switch (ce->getCastKind()) {
      case CK_LValueToRValue: {
        const VarDecl* v = TrackScan::varOf(sub);
        if (tracked(v)) return lookup(v, s);
        if (auto key = fieldOf(sub))
          if (auto it = cur().summary.fieldSyms.find(*key); it != cur().summary.fieldSyms.end())
            return LinExpr::symbol(it->second);
        // C++: `++x` / `--x` and `x = e` are lvalues; their value is the variable's new value.
        if (const auto* uo = dyn_cast<UnaryOperator>(sub->IgnoreParens());
            uo && (uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PreDec))
          if (const VarDecl* x = TrackScan::varOf(uo->getSubExpr()); tracked(x)) {
            eval(uo, s);
            return lookup(x, s);
          }
        if (auto tr = tableRange(sub)) {
          eval(sub, s);  // the index (its side effects and costs)
          LinExpr v = unknown(t, "entry");
          s.facts.push_back(ge(v, LinExpr::constant(tr->first)));
          s.facts.push_back(le(v, LinExpr::constant(tr->second)));
          return v;
        }
        eval(sub, s);
        return unknown(t);
      }
      case CK_NoOp:
        return eval(sub, s);
      case CK_IntegralCast: {
        LinExpr v = eval(sub, s);
        if (!isIntType(t)) return LinExpr::poison();
        if (v.poisoned()) return unknown(t);
        if (widens(sub->getType(), t)) return v;
        return fit(v, t, s);
      }
      default:
        eval(sub, s);
        return unknown(t);
    }
  }
  if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
    if (uo->isIncrementDecrementOp()) {
      const VarDecl* v = TrackScan::varOf(uo->getSubExpr());
      if (!tracked(v)) {
        eval(uo->getSubExpr(), s);
        return unknown(t);
      }
      LinExpr old = lookup(v, s);
      if (isPtrType(v->getType())) {  // a pointer moves by one element
        LinExpr nw = ptrMove(old, LinExpr::constant(1), v->getType(), !uo->isIncrementOp());
        assignVar(v, nw, s);
        return uo->isPrefix() ? nw : old;
      }
      LinExpr nw = old + LinExpr::constant(uo->isIncrementOp() ? 1 : -1);
      QualType vt = v->getType();
      // Types narrower than int are promoted, then converted back.
      bool narrow = ctx_.getIntWidth(vt) < ctx_.getIntWidth(ctx_.IntTy);
      nw = (narrow || vt->isUnsignedIntegerOrEnumerationType() || vt->isBooleanType())
               ? fit(nw, vt, s)
               : nw;
      assignVar(v, nw, s);
      return uo->isPrefix() ? nw : old;
    }
    if (uo->getOpcode() == UO_Minus) return arithResult(-eval(uo->getSubExpr(), s), t, s);
    if (uo->getOpcode() == UO_Plus || uo->getOpcode() == UO_Extension)
      return eval(uo->getSubExpr(), s);
    eval(uo->getSubExpr(), s);
    return unknown(t);
  }
  if (const auto* bo = dyn_cast<BinaryOperator>(e)) return evalBinary(bo, s);
  if (const auto* se = dyn_cast<StmtExpr>(e)) {
    LinExpr last = unknown(t);
    if (auto list = straightLine(se))
      for (const Stmt* st : *list) {
        last = unknown(t);
        if (const auto* a = dyn_cast<GCCAsmStmt>(st)) {
          for (const Expr* in : a->inputs()) eval(in, s);
        } else if (const auto* x = dyn_cast<Expr>(st)) {
          last = eval(x, s);
        } else if (const auto* ds = dyn_cast<DeclStmt>(st)) {
          for (const Decl* d : ds->decls())
            if (const auto* vd = dyn_cast<VarDecl>(d); vd && vd->getInit() && !vd->isStaticLocal()) {
              LinExpr v = eval(vd->getInit(), s);
              if (tracked(vd)) assignVar(vd, v, s);
            }
        }
      }
    return isIntType(t) ? last : LinExpr::poison();
  }
  if (const auto* co = dyn_cast<ConditionalOperator>(e)) {
    CondResult r = evalCond(co->getCond(), s);
    State s1 = s, s2 = s;
    assumeCond(s1, r, true);
    assumeCond(s2, r, false);
    LinExpr v1 = eval(co->getTrueExpr(), s1);
    LinExpr v2 = eval(co->getFalseExpr(), s2);
    std::size_t keep = s.facts.size();
    s = mergeStates({s1, s2});
    if (!isIntType(t)) return LinExpr::poison();
    if (!v1.poisoned() && v1 == v2) return v1;
    // Join of the two arms: when they differ by a constant, keep the hull.
    LinExpr m = unknown(t, "sel");
    LinExpr d = v2 - v1;
    if (!v1.poisoned() && !v2.poisoned() && d.isConstant() && s.facts.size() >= keep) {
      std::int64_t c = d.constantTerm();
      s.facts.push_back(ge(m, v1 + LinExpr::constant(std::min<std::int64_t>(c, 0))));
      s.facts.push_back(le(m, v1 + LinExpr::constant(std::max<std::int64_t>(c, 0))));
    } else if (!v1.poisoned() && !v2.poisoned() && s.facts.size() >= keep) {
      // Facts true in both arms: the selected value is at most (at least) an arm's value
      // when the other arm proves its own value at most (at least) that one, as for
      // `a < b ? a : b` (at most `a` and at most `b`); and the hull of the two intervals.
      // Each fact is about the fresh symbol and the immutable symbols of the arms.
      const LinExpr arm[2] = {v1, v2};
      const State* st[2] = {&s1, &s2};
      for (int i = 0; i < 2; ++i) {
        const int o = 1 - i;
        if (entails(syms_, st[o]->facts, le(arm[o], arm[i]))) s.facts.push_back(le(m, arm[i]));
        if (entails(syms_, st[o]->facts, ge(arm[o], arm[i]))) s.facts.push_back(ge(m, arm[i]));
      }
      std::optional<Interval> b1 = boundsOf(syms_, s1.facts, v1);
      std::optional<Interval> b2 = boundsOf(syms_, s2.facts, v2);
      if (!b1 && b2) b1 = b2;  // an unreachable arm contributes nothing
      if (!b2 && b1) b2 = b1;
      if (b1 && b2) {
        if (b1->lo && b2->lo) s.facts.push_back(ge(m, LinExpr::constant(std::min(*b1->lo, *b2->lo))));
        if (b1->hi && b2->hi) s.facts.push_back(le(m, LinExpr::constant(std::max(*b1->hi, *b2->hi))));
      }
    }
    return m;
  }
  if (const auto* call = dyn_cast<CallExpr>(e)) return evalCall(call, s);
  if (const auto* da = dyn_cast<CXXDefaultArgExpr>(e)) return eval(da->getExpr(), s);
  if (const auto* di = dyn_cast<CXXDefaultInitExpr>(e)) return eval(di->getExpr(), s);
  if (const auto* ec = dyn_cast<FullExpr>(e)) return eval(ec->getSubExpr(), s);
  if (const auto* mt = dyn_cast<MaterializeTemporaryExpr>(e)) return eval(mt->getSubExpr(), s);
  if (isa<UnaryExprOrTypeTraitExpr>(e) || isa<CXXNoexceptExpr>(e) || isa<TypeTraitExpr>(e))
    return unknown(t);
  if (const auto* le_ = dyn_cast<LambdaExpr>(e)) {
    for (const Expr* init : le_->capture_inits()) eval(init, s);
    return LinExpr::poison();
  }
  evalChildren(e, s);
  return unknown(t);
}

bool Analyzer::disjunctive(const Expr* e, bool value) {
  e = e->IgnoreParenImpCasts();
  if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && uo->getOpcode() == UO_LNot)
    return disjunctive(uo->getSubExpr(), !value);
  if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
    if (bo->getOpcode() == BO_LOr)
      return value || disjunctive(bo->getLHS(), false) || disjunctive(bo->getRHS(), false);
    if (bo->getOpcode() == BO_LAnd)
      return !value || disjunctive(bo->getLHS(), true) || disjunctive(bo->getRHS(), true);
  }
  return false;
}

std::vector<std::vector<Constraint>> Analyzer::condAlts(const Expr* e, const State& s, bool value,
                                                        std::size_t cap) {
  using Alts = std::vector<std::vector<Constraint>>;
  auto product = [&](const Alts& a, const Alts& b) {
    Alts out;
    for (const auto& x : a)
      for (const auto& y : b) {
        if (out.size() >= cap) return Alts{};
        std::vector<Constraint> z = x;
        z.insert(z.end(), y.begin(), y.end());
        out.push_back(std::move(z));
      }
    return out;
  };
  auto join = [&](Alts a, const Alts& b) {
    if (a.empty() || b.empty() || a.size() + b.size() > cap) return Alts{};
    a.insert(a.end(), b.begin(), b.end());
    return a;
  };
  const Expr* x = e->IgnoreParens();
  if (const auto* fe = dyn_cast<FullExpr>(x)) x = fe->getSubExpr()->IgnoreParens();
  if (const auto* ce = dyn_cast<ImplicitCastExpr>(x); ce && ce->getCastKind() == CK_NoOp)
    return condAlts(ce->getSubExpr(), s, value, cap);
  if (const auto* uo = dyn_cast<UnaryOperator>(x); uo && uo->getOpcode() == UO_LNot)
    return condAlts(uo->getSubExpr(), s, !value, cap);
  if (const auto* bo = dyn_cast<BinaryOperator>(x);
      bo && (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr)) {
    // `a && b` true and `a || b` false: both operands decide; otherwise the first that does.
    const bool both = (bo->getOpcode() == BO_LAnd) == value;
    Alts l = condAlts(bo->getLHS(), s, value, cap);
    if (both) {
      Alts r = condAlts(bo->getRHS(), s, value, cap);
      return l.empty() || r.empty() ? Alts{} : product(l, r);
    }
    Alts lNot = condAlts(bo->getLHS(), s, !value, cap);
    Alts r = condAlts(bo->getRHS(), s, value, cap);
    if (lNot.empty() || r.empty()) return Alts{};
    return join(l, product(lNot, r));
  }
  // A test of its own: its facts, and a disequality that the facts of `s` do not order
  // split into its two strict cases.
  State probe = s;
  CondResult r = evalCond(x, probe);
  std::vector<Constraint> facts = value ? r.ifTrue : r.ifFalse;
  for (const auto& [a, b] : value ? r.neqTrue : r.neqFalse) {
    if (a.poisoned() || b.poisoned()) continue;
    if (entails(syms_, s.facts, le(a, b))) facts.push_back(lt(a, b));
    else if (entails(syms_, s.facts, ge(a, b))) facts.push_back(gt(a, b));
    else {
      std::vector<Constraint> lo = facts, hi = facts;
      lo.push_back(lt(a, b));
      hi.push_back(gt(a, b));
      return Alts{lo, hi};
    }
  }
  return Alts{facts};
}

CondResult Analyzer::evalCond(const Expr* e, State& s) {
  CondResult r;
  if (!e) {  // `for (;;)`: always true
    r.ifFalse.push_back(contradiction());
    return r;
  }
  e = e->IgnoreParens();
  if (const auto* fe = dyn_cast<FullExpr>(e)) return evalCond(fe->getSubExpr(), s);

  if (!e->isValueDependent() && !e->HasSideEffects(ctx_)) {
    bool value = false;
    if (e->EvaluateAsBooleanCondition(value, ctx_)) {
      (value ? r.ifFalse : r.ifTrue).push_back(contradiction());
      return r;
    }
  }
  if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && uo->getOpcode() == UO_LNot) {
    CondResult inner = evalCond(uo->getSubExpr(), s);
    r.ifTrue = inner.ifFalse;
    r.ifFalse = inner.ifTrue;
    r.neqTrue = inner.neqFalse;
    r.neqFalse = inner.neqTrue;
    return r;
  }
  if (const auto* ce = dyn_cast<ImplicitCastExpr>(e)) {
    if (ce->getCastKind() == CK_IntegralToBoolean) {
      LinExpr v = eval(ce->getSubExpr(), s);
      if (!v.poisoned()) {
        LinExpr zero = LinExpr::constant(0);
        r.neqTrue.push_back({v, zero});
        r.ifFalse.push_back(le(v, zero));
        r.ifFalse.push_back(ge(v, zero));
      }
      return r;
    }
    if (ce->getCastKind() == CK_NoOp) return evalCond(ce->getSubExpr(), s);
  }
  if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
    BinaryOperatorKind op = bo->getOpcode();
    if (op == BO_LAnd || op == BO_LOr) {
      CondResult l = evalCond(bo->getLHS(), s);
      // The right operand is evaluated only when the left one does not decide.
      State s1 = s;
      const auto& gate = op == BO_LAnd ? l.ifTrue : l.ifFalse;
      s1.facts.insert(s1.facts.end(), gate.begin(), gate.end());
      CondResult rr = evalCond(bo->getRHS(), s1);
      if (s1.val != s.val || s1.selfCalls.size() != s.selfCalls.size()) {
        State skipped = s;
        s = mergeStates({skipped, s1});
      }
      if (op == BO_LAnd) {
        r.ifTrue = l.ifTrue;
        r.ifTrue.insert(r.ifTrue.end(), rr.ifTrue.begin(), rr.ifTrue.end());
        r.neqTrue = l.neqTrue;
        r.neqTrue.insert(r.neqTrue.end(), rr.neqTrue.begin(), rr.neqTrue.end());
      } else {
        r.ifFalse = l.ifFalse;
        r.ifFalse.insert(r.ifFalse.end(), rr.ifFalse.begin(), rr.ifFalse.end());
        r.neqFalse = l.neqFalse;
        r.neqFalse.insert(r.neqFalse.end(), rr.neqFalse.begin(), rr.neqFalse.end());
      }
      return r;
    }
    if (bo->isComparisonOp() && op != BO_Cmp &&
        ((isIntType(bo->getLHS()->getType()) && isIntType(bo->getRHS()->getType())) ||
         (isPtrType(bo->getLHS()->getType()) && isPtrType(bo->getRHS()->getType())))) {
      LinExpr a = eval(bo->getLHS(), s);
      LinExpr b = eval(bo->getRHS(), s);
      if (a.poisoned() || b.poisoned()) return r;
      if (isPtrType(bo->getLHS()->getType())) assumeSameArray();
      switch (op) {
        case BO_LT: r.ifTrue.push_back(lt(a, b)); r.ifFalse.push_back(ge(a, b)); break;
        case BO_LE: r.ifTrue.push_back(le(a, b)); r.ifFalse.push_back(gt(a, b)); break;
        case BO_GT: r.ifTrue.push_back(gt(a, b)); r.ifFalse.push_back(le(a, b)); break;
        case BO_GE: r.ifTrue.push_back(ge(a, b)); r.ifFalse.push_back(lt(a, b)); break;
        case BO_EQ:
          r.ifTrue.push_back(le(a, b));
          r.ifTrue.push_back(ge(a, b));
          r.neqFalse.push_back({a, b});
          break;
        case BO_NE:
          r.ifFalse.push_back(le(a, b));
          r.ifFalse.push_back(ge(a, b));
          r.neqTrue.push_back({a, b});
          break;
        default: break;
      }
      return r;
    }
    if (bo->isComparisonOp() || bo->isLogicalOp()) {
      // Not an integer comparison (floating point, pointers, ...): no facts.
      evalChildren(bo, s);
      return r;
    }
  }
  // An integer used as a condition without a conversion to bool (C: `while (--j)`,
  // `if (x)`): true iff it is not 0, as in the CK_IntegralToBoolean case above.
  if (isIntType(e->getType()) && !e->getType()->isBooleanType()) {
    LinExpr v = eval(e, s);
    if (!v.poisoned()) {
      LinExpr zero = LinExpr::constant(0);
      r.neqTrue.push_back({v, zero});
      r.ifFalse.push_back(le(v, zero));
      r.ifFalse.push_back(ge(v, zero));
    }
    return r;
  }
  eval(e, s);
  return r;
}

// ===========================================================================
// Cost of expressions and calls.
// ===========================================================================

Cost Analyzer::childrenCost(const Expr* e) {
  Cost c{};
  for (const Stmt* ch : e->children())
    if (const auto* ce = dyn_cast_or_null<Expr>(ch)) c = seq(c, exprCost(ce));
  return c;
}

Cost Analyzer::exprCost(const Expr* e) {
  if (!e) return Cost{};
  e = e->IgnoreParens();

  if (isa<ConstantExpr>(e) || isa<UnaryExprOrTypeTraitExpr>(e) || isa<CXXNoexceptExpr>(e) ||
      isa<TypeTraitExpr>(e))
    return Cost{};

  if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
    Cost c = childrenCost(e);
    if (bo->isLogicalOp()) return seq(c, unit(w_.branch));
    if (bo->getOpcode() == BO_Comma) return c;
    if (bo->getOpcode() == BO_Assign) return seq(c, unit(w_.assign));
    if (bo->isCompoundAssignmentOp()) return seq(c, unit(w_.arith + w_.assign));
    return seq(c, unit(w_.arith));
  }
  if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
    Cost c = childrenCost(e);
    switch (uo->getOpcode()) {
      case UO_Plus: case UO_AddrOf: case UO_Extension: return c;
      case UO_Deref: return seq(c, unit(w_.memory));
      case UO_PreInc: case UO_PreDec: case UO_PostInc: case UO_PostDec:
        return seq(c, unit(w_.arith + w_.assign));
      default: return seq(c, unit(w_.arith));
    }
  }
  if (const auto* co = dyn_cast<ConditionalOperator>(e))
    return seq(seq(exprCost(co->getCond()), unit(w_.branch)),
               alt(exprCost(co->getTrueExpr()), exprCost(co->getFalseExpr())));
  if (isa<BinaryConditionalOperator>(e)) return seq(childrenCost(e), unit(w_.branch));
  if (isa<ArraySubscriptExpr>(e)) return seq(childrenCost(e), unit(w_.memory));
  if (const auto* me = dyn_cast<MemberExpr>(e))
    return seq(childrenCost(e), unit(me->isArrow() ? w_.memory : 0));
  if (isa<CXXDynamicCastExpr>(e)) {
    error(e->getExprLoc(), "dynamic_cast is not allowed in a real-time function");
    return childrenCost(e);
  }
  if (const auto* ce = dyn_cast<CastExpr>(e)) {
    Cost c = childrenCost(e);
    CastKind k = ce->getCastKind();
    if (k == CK_IntegralToFloating || k == CK_FloatingToIntegral) return seq(c, unit(w_.convert));
    return c;
  }
  if (const auto* ne = dyn_cast<CXXNewExpr>(e)) {
    const FunctionDecl* op = ne->getOperatorNew();
    if (!(op && op->isReservedGlobalPlacementOperator()))
      error(e->getExprLoc(), "dynamic allocation ('new') is not allowed in a real-time function");
    return childrenCost(e);
  }
  if (isa<CXXDeleteExpr>(e)) {
    error(e->getExprLoc(), "dynamic deallocation ('delete') is not allowed in a real-time function");
    return childrenCost(e);
  }
  if (isa<CXXThrowExpr>(e)) {
    error(e->getExprLoc(), "'throw' is not allowed in a real-time function");
    return childrenCost(e);
  }
  if (isa<CXXBindTemporaryExpr>(e)) {
    error(e->getExprLoc(),
          "temporary with a non-trivial destructor (hidden cost) in a real-time function");
    return childrenCost(e);
  }
  if (const auto* se = dyn_cast<StmtExpr>(e)) {
    if (auto list = straightLine(se)) {
      Cost c{};
      for (const Stmt* st : *list) {
        if (const auto* a = dyn_cast<GCCAsmStmt>(st)) c = seq(c, asmCost(a));
        else if (const auto* x = dyn_cast<Expr>(st)) c = seq(c, exprCost(x));
        else if (const auto* ds = dyn_cast<DeclStmt>(st))
          for (const Decl* d : ds->decls())
            if (const auto* vd = dyn_cast<VarDecl>(d); vd && vd->getInit() && !vd->isStaticLocal())
              c = seq(c, seq(exprCost(vd->getInit()), unit(w_.assign)));
      }
      return c;
    }
  }
  if (isa<StmtExpr>(e) || isa<CoroutineSuspendExpr>(e)) {
    error(e->getExprLoc(), "unsupported expression in a real-time function");
    return Cost{};
  }
  if (const auto* ctor = dyn_cast<CXXConstructExpr>(e)) {
    Cost c = childrenCost(e);
    const CXXConstructorDecl* cd = ctor->getConstructor();
    if (cd && !cd->isTrivial()) c = seq(c, functionCost(cd, e->getExprLoc()));
    return c;
  }
  if (const auto* call = dyn_cast<CallExpr>(e)) return seq(childrenCost(e), calleeCost(call));
  if (const auto* da = dyn_cast<CXXDefaultArgExpr>(e)) return exprCost(da->getExpr());
  if (const auto* di = dyn_cast<CXXDefaultInitExpr>(e)) return exprCost(di->getExpr());
  if (const auto* le_ = dyn_cast<LambdaExpr>(e)) {
    Cost c{};
    for (const Expr* init : le_->capture_inits()) c = seq(c, exprCost(init));
    return c;
  }
  return childrenCost(e);
}

Cost Analyzer::calleeCost(const CallExpr* call) {
  const FunctionDecl* fd = call->getDirectCallee();
  if (!fd) {
    if (isa<CXXPseudoDestructorExpr>(call->getCallee()->IgnoreParens())) return Cost{};
    error(call->getExprLoc(),
          "indirect call (function pointer or pointer to member): the callee is unknown");
    return unit(w_.call);
  }
  if (const auto* mc = dyn_cast<CXXMemberCallExpr>(call)) {
    const auto* md = dyn_cast<CXXMethodDecl>(fd);
    const auto* me = dyn_cast<MemberExpr>(call->getCallee()->IgnoreParens());
    if (md && md->isVirtual() && !(me && me->hasQualifier())) {
      const CXXMethodDecl* devirt =
          md->getDevirtualizedMethod(mc->getImplicitObjectArgument(), /*IsAppleKext=*/false);
      if (!devirt) {
        error(call->getExprLoc(), "virtual call to '" + md->getQualifiedNameAsString() +
                                      "' is not allowed in a real-time function");
        return unit(w_.call);
      }
      fd = devirt;
    }
  }
  return functionCost(fd, call->getExprLoc(), call);
}

Cost Analyzer::functionCost(const FunctionDecl* fd, SourceLocation loc, const CallExpr* call) {
  static const std::set<std::string> banned = {"malloc", "calloc", "realloc", "free",
                                               "aligned_alloc", "posix_memalign", "strdup",
                                               "alloca", "operator_new", "operator_delete"};
  static const std::set<std::string> constantCost = {
      "sqrt", "sqrtf", "sqrtl", "fabs", "fabsf", "fabsl", "abs", "labs", "llabs",
      "sin", "sinf", "cos", "cosf", "tan", "tanf", "atan", "atanf", "atan2", "atan2f",
      "exp", "expf", "log", "logf", "pow", "powf", "floor", "floorf", "ceil", "ceilf",
      "round", "roundf", "trunc", "truncf", "fmin", "fminf", "fmax", "fmaxf", "fma", "fmaf",
      "hypot", "hypotf", "copysign", "copysignf", "isnan", "isinf", "isfinite",
      "expect", "expect_with_probability", "unreachable", "assume_aligned",
      "is_constant_evaluated", "addressof", "launder", "clz", "clzl", "clzll", "ctz", "ctzl",
      "ctzll", "popcount", "popcountl", "popcountll", "bswap16", "bswap32", "bswap64",
      "nan", "nanf", "inf", "inff", "huge_val", "huge_valf", "signbit", "trap",
      "forward", "move", "move_if_noexcept", "as_const", "forward_like", "constant_p",
      "add_overflow", "sub_overflow", "mul_overflow", "assume", "prefetch"};

  OverloadedOperatorKind ook = fd->getDeclName().getCXXOverloadedOperator();
  if ((ook == OO_New || ook == OO_Array_New || ook == OO_Delete || ook == OO_Array_Delete) &&
      !fd->isReservedGlobalPlacementOperator()) {
    error(loc, "dynamic allocation ('" + fd->getNameAsString() +
                   "') is not allowed in a real-time function");
    return unit(w_.call);
  }
  std::string name = fd->getIdentifier() ? fd->getName().str() : std::string();
  std::string base = name;
  if (base.rfind("__builtin_", 0) == 0) base = base.substr(10);
  bool cLike = fd->getBuiltinID() != 0 || fd->isExternC() ||
               fd->getDeclContext()->getRedeclContext()->isTranslationUnit() ||
               fd->isInStdNamespace();
  if (cLike && banned.count(base)) {
    error(loc, "dynamic allocation ('" + name + "') is not allowed in a real-time function");
    return unit(w_.call);
  }
  if (const LibContract* lc = libContract(fd)) {
    // Speculative evaluations (invariant search, certificates) charge only the call:
    // a certificate pays the contract's bound in its call node.
    if (cur().speculative) return unit(w_.call);
    std::uint64_t cost = lc->c;
    for (const auto& [i, a] : lc->perArg) {
      std::optional<std::int64_t> hi;
      if (call)
        if (auto it = cur().calls.find(call); it != cur().calls.end() && it->second.any &&
                                               i < it->second.hull.size())
          hi = it->second.hull[i].hi;
      if (!hi) {
        error(loc, "argument " + std::to_string(i + 1) + " of '" + fd->getQualifiedNameAsString() +
                       "' has no upper bound, which its contract needs");
        return unit(w_.call);
      }
      cost += a * static_cast<std::uint64_t>(std::max<std::int64_t>(0, *hi));
    }
    assume("cost of '" + fd->getQualifiedNameAsString() + "' is at most " + lc->text +
           " (contract file" + (libContractsFor_.empty() ? std::string() : ", " + libContractsFor_) + ")");
    return seq(unit(w_.call), unit(cost));
  }
  if (const AnnotateAttr* a = findAnnotation(fd, "crosscheck::cost")) {
    if (auto n = annotationArg(a, 0, ctx_); n && *n >= 0) {
      if (cur().speculative) return unit(w_.call);  // see above
      assume("cost of '" + fd->getQualifiedNameAsString() + "' is at most " + std::to_string(*n) +
             " (CROSSCHECK_COST)");
      return seq(unit(w_.call), unit(static_cast<std::uint64_t>(*n)));
    }
    error(loc, "CROSSCHECK_COST needs a non-negative constant");
    return unit(w_.call);
  }
  if (!stack_.empty() && fd->getCanonicalDecl() == cur().fn->getCanonicalDecl())
  {
    Cost self = unit(w_.call);
    self.rec = Sat::of(1);
    return self;
  }
  if (onStack(fd)) {
    error(loc, "mutual recursion through '" + fd->getQualifiedNameAsString() +
                   "' is not supported",
          "", true);  // answered by certificates with potentials of the group
    return unit(w_.call);
  }
  if (const auto* md = dyn_cast<CXXMethodDecl>(fd); md && md->isTrivial() && !md->hasBody())
    return unit(w_.assign);
  if (const auto* cd = dyn_cast<CXXConstructorDecl>(fd); cd && cd->isTrivial()) return Cost{};

  const FunctionDecl* def = nullptr;
  if (fd->hasBody(def) && def->getBody() && !def->isDependentContext()) {
    // Costs computed while candidate invariants are being tested are discarded.
    if (!stack_.empty() && cur().speculative) return unit(w_.call);
    Context context = call ? contextFor(call, def) : Context{};
    if (!stack_.empty()) cur().summary.callees.insert({def->getCanonicalDecl(), context});
    if (call && !stack_.empty()) cur().callKeys[call] = {def->getCanonicalDecl(), context};
    // Copy what is needed: analysing callees may rehash the cache.
    const Summary& sm = analyzeFunction(def, context);
    bool ok = sm.ok;
    if (sm.symbolic && !stack_.empty() && !cur().speculative) cur().symbolicLoops = true;
    Sat wcet = sm.wcet;
    std::string reason = sm.reason;
    const bool loopErrorsOnly = sm.loopErrorsOnly;
    std::vector<std::string> assumptions = sm.assumptions;
    for (const std::string& a : assumptions) assume(a);
    if (!ok)
      error(loc, "call to '" + fd->getQualifiedNameAsString() + "' is not real-time safe: " +
                     (reason.empty() ? std::string("no cost bound") : reason),
            reason, loopErrorsOnly);
    Cost callee;
    callee.units = wcet;
    return seq(unit(w_.call), callee);
  }
  // Target-specific builtins (Arm DSP and SIMD instructions behind the CMSIS intrinsics,
  // `__builtin_arm_qadd16`, ...): one instruction, or a short fixed sequence.
  if (unsigned id = fd->getBuiltinID(); id != 0 && ctx_.BuiltinInfo.isTSBuiltin(id)) {
    assume("target intrinsics such as '" + name + "' cost one arithmetic unit");
    return unit(w_.arith);
  }
  if (cLike && constantCost.count(base)) {
    if (fd->getBuiltinID() == 0 || base == name)
      assume("library function '" + name + "' is assumed to cost one call unit");
    return unit(w_.call);
  }
  if (fd->isNoReturn()) return unit(w_.call);  // the path ends here
  error(loc, "no definition is available for '" + fd->getQualifiedNameAsString() +
                 "'; declare its cost with CROSSCHECK_COST(n)");
  return unit(w_.call);
}

// ===========================================================================
// States.
// ===========================================================================

State Analyzer::mergeStates(const std::vector<State>& in) {
  if (in.size() == 1) return in.front();
  State out;
  out.flow = in.front().flow;
  // Facts: the common prefix (facts added on only some of the paths are dropped).
  std::size_t common = in.front().facts.size();
  for (const State& s : in) {
    std::size_t k = 0;
    while (k < common && k < s.facts.size() && s.facts[k] == in.front().facts[k]) ++k;
    common = k;
  }
  out.facts.assign(in.front().facts.begin(), in.front().facts.begin() + common);
  // Self-calls: exact only when all paths agree.
  out.selfCalls = in.front().selfCalls;
  for (const State& s : in)
    if (s.selfCalls != in.front().selfCalls) {
      if (!stack_.empty()) { cur().recImprecise = true; ++cur().selfCallMerges; }
      if (s.selfCalls.size() > out.selfCalls.size()) out.selfCalls = s.selfCalls;
    }
  // Values: keep what agrees; otherwise a fresh symbol, with the interval hull
  // when the values differ by constants.
  for (const auto& [var, first] : in.front().val) {
    bool everywhere = true, same = true, constDiff = !first.poisoned();
    std::int64_t lo = 0, hi = 0;
    for (const State& s : in) {
      auto it = s.val.find(var);
      if (it == s.val.end()) { everywhere = false; break; }
      if (it->second != first) same = false;
      LinExpr d = it->second - first;
      if (d.isConstant()) {
        lo = std::min(lo, d.constantTerm());
        hi = std::max(hi, d.constantTerm());
      } else {
        constDiff = false;
      }
    }
    if (!everywhere) continue;
    if (same) {
      out.val[var] = first;
      continue;
    }
    LinExpr m = freshInt(var->getType(), var->getNameAsString());
    if (constDiff) {
      out.facts.push_back(ge(m, first + LinExpr::constant(lo)));
      out.facts.push_back(le(m, first + LinExpr::constant(hi)));
    } else if (in.size() <= 4) {
      // Keep `m <= v` (resp. `m >= v`) for each incoming value `v` that bounds
      // the value of the variable on every merged path. This retains clamps
      // such as `if (len > 8) len = 8;`.
      for (const State& cand : in) {
        const LinExpr& v = cand.val.at(var);
        if (v.poisoned()) continue;
        bool upper = true, lower = true;
        for (const State& s : in) {
          const LinExpr& w = s.val.at(var);
          if (upper && !(w == v) && !entails(syms_, s.facts, le(w, v))) upper = false;
          if (lower && !(w == v) && !entails(syms_, s.facts, ge(w, v))) lower = false;
          if (!upper && !lower) break;
        }
        if (upper) out.facts.push_back(le(m, v));
        if (lower) out.facts.push_back(ge(m, v));
      }
      // Interval join: a constant bound that holds on every merged path.
      Interval hull;
      bool first_ = true, live = false;
      for (const State& st : in) {
        std::optional<Interval> b = boundsOf(syms_, st.facts, st.val.at(var));
        if (!b) continue;  // unreachable path
        live = true;
        if (first_) { hull = *b; first_ = false; continue; }
        hull.lo = (hull.lo && b->lo) ? std::optional<std::int64_t>(std::min(*hull.lo, *b->lo)) : std::nullopt;
        hull.hi = (hull.hi && b->hi) ? std::optional<std::int64_t>(std::max(*hull.hi, *b->hi)) : std::nullopt;
      }
      if (live && hull.lo) out.facts.push_back(ge(m, LinExpr::constant(*hull.lo)));
      if (live && hull.hi) out.facts.push_back(le(m, LinExpr::constant(*hull.hi)));
    }
    out.val[var] = m;
  }
  return out;
}

void Analyzer::limitStates(std::vector<State>& states) {
  for (Flow f : {Flow::Normal, Flow::Return, Flow::Break, Flow::Continue}) {
    std::vector<State> same, rest;
    for (State& s : states) (s.flow == f ? same : rest).push_back(std::move(s));
    if (same.size() > opts_.maxPaths) {
      State m = mergeStates(same);
      m.flow = f;
      same.clear();
      same.push_back(std::move(m));
    }
    states = std::move(rest);
    for (State& s : same) states.push_back(std::move(s));
  }
}

State Analyzer::havoc(const State& s, const std::map<const VarDecl*, ModInfo>& mods,
                      std::map<const VarDecl*, SymId>* fresh) {
  State out = s;
  for (const auto& [var, info] : mods) {
    if (!tracked(var)) continue;
    if (info.declaredInside) {
      out.val.erase(var);
      continue;
    }
    auto [lo, hi] = symbolRange(var->getType(), ctx_);
    SymId id = syms_.fresh(var->getNameAsString(), lo, hi);
    out.val[var] = LinExpr::symbol(id);
    if (fresh) (*fresh)[var] = id;
  }
  return out;
}

std::optional<std::uint64_t> Analyzer::loopBoundMarker(const Stmt* body) {
  auto read = [&](const Stmt* s) -> std::optional<std::uint64_t> {
    const CallExpr* m = asMarker(s, "loop_bound");
    if (!m) return std::nullopt;
    Expr::EvalResult r;
    if (m->getArg(0)->isValueDependent() || !m->getArg(0)->EvaluateAsInt(r, ctx_)) {
      error(m->getExprLoc(), "CROSSCHECK_LOOP_BOUND needs a constant");
      return std::nullopt;
    }
    if (auto v = toInt64(r.Val.getInt()); v && *v >= 0) return static_cast<std::uint64_t>(*v);
    return std::nullopt;
  };
  if (!body) return std::nullopt;
  if (const auto* cs = dyn_cast<CompoundStmt>(body)) {
    for (const Stmt* s : cs->body())
      if (auto v = read(s)) return v;
    return std::nullopt;
  }
  return read(body);
}

std::string Analyzer::potentialString(const RankingResult& r,
                                      const std::vector<std::string>& names) {
  std::string out;
  auto term = [&](Rational q, const std::string& name) {
    if (q.num == 0) return;
    bool neg = q.num < 0;
    Rational a{neg ? -q.num : q.num, q.den};
    out += out.empty() ? (neg ? "-" : "") : (neg ? " - " : " + ");
    if (name.empty())
      out += a.str();
    else if (a.num == 1 && a.den == 1)
      out += name;
    else
      out += a.str() + "*" + name;
  };
  for (std::size_t j = 0; j < names.size() && j < r.weights.size(); ++j) term(r.weights[j], names[j]);
  term(r.offset, "");
  return out.empty() ? "0" : out;
}

// ===========================================================================
// Statements.
// ===========================================================================

Cost Analyzer::execDecl(const DeclStmt* ds, std::vector<State>& states) {
  Cost c{};
  for (const Decl* d : ds->decls()) {
    const auto* vd = dyn_cast<VarDecl>(d);
    if (!vd) continue;
    if (vd->getType()->isVariablyModifiedType())
      error(vd->getLocation(), "variable-length array (unbounded stack use) in a real-time function");
    if (vd->hasLocalStorage() && vd->needsDestruction(ctx_) != QualType::DK_none)
      error(vd->getLocation(), "local variable '" + vd->getNameAsString() +
                                   "' has a non-trivial destructor (hidden cost)");
    // A static local is initialised once, before the first call (C), not at each call:
    // the declaration does nothing here, and the variable has an unknown value on entry,
    // like a global. (C++ initialises it at the first call, with a guard: not modelled.)
    if (vd->isStaticLocal()) {
      if (ctx_.getLangOpts().CPlusPlus && vd->getInit() && !vd->getInit()->isConstantInitializer(ctx_, false))
        error(vd->getLocation(), "static local variable '" + vd->getNameAsString() +
                                     "' with a dynamic initializer (run at the first call; not modelled)");
      continue;
    }
    const Expr* init = vd->getInit();
    for (State& s : states) {
      if (s.flow != Flow::Normal) continue;
      LinExpr v = init ? eval(init, s) : LinExpr::poison();
      if (tracked(vd)) assignVar(vd, v, s);
    }
    // Costed after evaluation: the cost of a call uses the argument intervals
    // recorded while evaluating it (as everywhere below).
    if (init) c = seq(c, seq(exprCost(init), unit(isIntType(vd->getType()) ? w_.assign : 0)));
  }
  return c;
}

Cost Analyzer::execIf(const IfStmt* is, std::vector<State>& states) {
  if (is->isConsteval()) {
    error(is->getIfLoc(), "'if consteval' is not supported");
    return Cost{};
  }
  Cost c = exec(is->getInit(), states);
  if (const DeclStmt* cv = is->getConditionVariableDeclStmt()) c = seq(c, execDecl(cv, states));
  if (auto taken = is->getNondiscardedCase(ctx_)) return seq(c, exec(*taken, states));

  std::vector<State> thenStates, elseStates, out;
  for (State& s : states) {
    if (s.flow != Flow::Normal) {
      out.push_back(std::move(s));
      continue;
    }
    CondResult r = evalCond(is->getCond(), s);
    State t = s, e = std::move(s);
    assumeCond(t, r, true);
    assumeCond(e, r, false);
    thenStates.push_back(std::move(t));
    elseStates.push_back(std::move(e));
  }
  c = seq(c, seq(exprCost(is->getCond()), unit(w_.branch)));
  Cost ct = exec(is->getThen(), thenStates);
  Cost ce = exec(is->getElse(), elseStates);
  for (State& s : thenStates) out.push_back(std::move(s));
  for (State& s : elseStates) out.push_back(std::move(s));
  states = std::move(out);
  limitStates(states);
  return seq(c, alt(ct, ce));
}

Cost Analyzer::execSwitch(const SwitchStmt* ss, std::vector<State>& states) {
  Cost c = exec(ss->getInit(), states);
  if (const DeclStmt* cv = ss->getConditionVariableDeclStmt()) c = seq(c, execDecl(cv, states));
  std::vector<State> normals, out;
  for (State& s : states) {
    if (s.flow == Flow::Normal) {
      eval(ss->getCond(), s);
      normals.push_back(std::move(s));
    } else {
      out.push_back(std::move(s));
    }
  }
  c = seq(c, seq(exprCost(ss->getCond()), unit(w_.branch)));
  ModScan scan(ctx_);
  scan.callWrites = [this](const CallExpr* c) { return trackedWrittenBy(c); };
  scan.TraverseStmt(const_cast<Stmt*>(ss->getBody()));
  // Every case label is reached with the entry state in which all variables
  // modified anywhere in the switch are unknown; the same state describes the
  // exit. The cost is the sum of all cases (sound with fall-through).
  State entry = normals.empty() ? State{} : mergeStates(normals);
  State any = havoc(entry, scan.mods);
  cur().switchStack.push_back(any);
  std::vector<State> inside;
  Cost body = flat(exec(ss->getBody(), inside));
  cur().switchStack.pop_back();
  if (!normals.empty()) out.push_back(any);
  for (State& s : inside)
    if (s.flow == Flow::Continue || s.flow == Flow::Return) out.push_back(std::move(s));
  states = std::move(out);
  limitStates(states);
  return seq(c, body);
}

Cost Analyzer::execRangeFor(const CXXForRangeStmt* fs, std::vector<State>& states) {
  Cost c = exec(fs->getInit(), states);
  c = seq(c, exec(fs->getRangeStmt(), states));
  c = seq(c, exec(fs->getBeginStmt(), states));
  c = seq(c, exec(fs->getEndStmt(), states));

  // Iteration count: the extent of a C array or of a std::array.
  std::optional<std::uint64_t> extent;
  QualType rt = fs->getRangeInit()->getType().getNonReferenceType();
  if (const ConstantArrayType* cat = ctx_.getAsConstantArrayType(rt)) {
    extent = cat->getSize().getLimitedValue();
  } else if (const auto* spec = dyn_cast_or_null<ClassTemplateSpecializationDecl>(rt->getAsCXXRecordDecl())) {
    if (spec->isInStdNamespace() && spec->getName() == "array" &&
        spec->getTemplateArgs().size() == 2 &&
        spec->getTemplateArgs()[1].getKind() == TemplateArgument::Integral)
      extent = spec->getTemplateArgs()[1].getAsIntegral().getLimitedValue();
  }
  std::optional<std::uint64_t> user = loopBoundMarker(fs->getBody());
  bool verified = extent.has_value();
  std::uint64_t k = 0;
  if (extent) {
    k = *extent;
  } else if (user) {
    k = *user;
    assume("range-for loop at line " + std::to_string(lineOf(fs->getForLoc())) + " runs at most " +
           std::to_string(k) + " times (CROSSCHECK_LOOP_BOUND)");
  } else {
    error(fs->getForLoc(), "cannot derive an iteration bound for this range-for loop; iterate over "
                           "a fixed-size array or add CROSSCHECK_LOOP_BOUND(n)");
  }

  std::vector<State> normals, out;
  for (State& s : states) (s.flow == Flow::Normal ? normals : out).push_back(std::move(s));
  State entry = normals.empty() ? State{} : mergeStates(normals);
  ModScan scan(ctx_);
  scan.callWrites = [this](const CallExpr* c) { return trackedWrittenBy(c); };
  scan.TraverseStmt(const_cast<Stmt*>(fs->getBody()));
  scan.TraverseStmt(const_cast<Stmt*>(static_cast<const Stmt*>(fs->getLoopVarStmt())));
  State head = havoc(entry, scan.mods);

  FnCtx& fc = cur();
  ++fc.loopDepth;
  fc.switchStack.push_back(std::nullopt);
  std::vector<State> st{head};
  eval(fs->getCond(), st.front());
  Cost test = seq(exprCost(fs->getCond()), unit(w_.branch));
  Cost body = exec(fs->getLoopVarStmt(), st);
  body = flat(seq(body, exec(fs->getBody(), st)));
  Cost inc = exprCost(fs->getInc());
  bool early = false;
  for (State& s : st) {
    if (s.flow == Flow::Break || s.flow == Flow::Return) early = true;
    if (s.flow == Flow::Return) out.push_back(std::move(s));
  }
  fc.switchStack.pop_back();
  --fc.loopDepth;

  if (!fc.speculative) {
    LoopReport lr;
    locate(lr, fs->getForLoc(), fs->getEndLoc());
    lr.bound = k;
    lr.verified = verified;
    lr.potential = verified ? "array extent" : "";
    recordLoop(fc.loops, fs, lr);
  }
  if (!normals.empty()) out.push_back(havoc(entry, scan.mods));
  states = std::move(out);
  limitStates(states);
  Cost total = seq(times(Sat::of(k), seq(seq(test, body), inc)), test);
  if (early) total = seq(total, body);
  return seq(c, total);
}

Cost Analyzer::execLoop(const Stmt* loop, const Expr* cond, const Stmt* body, const Expr* inc,
                        bool isDo, std::optional<std::uint64_t> annotated,
                        std::vector<State>& states) {
  FnCtx& fc = cur();
  SourceLocation loc = loop->getBeginLoc();

  std::vector<State> normals, out;
  for (State& s : states) (s.flow == Flow::Normal ? normals : out).push_back(std::move(s));
  // The incoming states in which the test is false skip the loop, after one test: merged
  // with the others they would lose what excludes the test (`x = 0; y = 1` on one path,
  // `x = 1; y = 0` on the other, then `while (x == y)`). The test is evaluated on a copy;
  // a skipping state keeps its facts.
  // Only where states would be merged (two or more, a few: each check is a solver query
  // charged to the function's work budget).
  if (!isDo && cond && !cond->HasSideEffects(ctx_) && normals.size() >= 2 && normals.size() <= 8) {
    std::vector<State> enter, skip;
    for (State& s : normals) {
      State probe = s;
      ++cur().speculative;
      CondResult r = evalCond(cond, probe);
      --cur().speculative;
      std::vector<Constraint> f = probe.facts;
      for (const Constraint& c : r.ifTrue) f.push_back(c);
      (isFeasible(syms_, f) ? enter : skip).push_back(std::move(s));
    }
    if (enter.empty()) {
      // The loop is not entered from any state: its cost is one evaluation of the test.
      LoopReport lr;
      locate(lr, loc, loop->getEndLoc());
      lr.bound = 0;
      lr.verified = true;
      lr.potential = "test false on entry";
      if (!cur().speculative) recordLoop(cur().loops, loop, std::move(lr));
      for (State& x : skip) out.push_back(std::move(x));
      states = std::move(out);
      return seq(exprCost(cond), unit(w_.branch));
    }
    normals = std::move(enter);
    for (State& x : skip) out.push_back(std::move(x));
  }
  const bool reachable = !normals.empty();
  State origin = reachable ? mergeStates(normals) : State{};

  ModScan scan(ctx_);
  scan.callWrites = [this](const CallExpr* c) { return trackedWrittenBy(c); };
  if (cond) scan.TraverseStmt(const_cast<Expr*>(cond));
  if (inc) scan.TraverseStmt(const_cast<Expr*>(inc));
  scan.TraverseStmt(const_cast<Stmt*>(body));

  ++fc.loopDepth;
  fc.switchStack.push_back(std::nullopt);

  // do-while: the body runs once before the first test.
  Cost pre{};
  bool earlyFirst = false;
  std::vector<State> firstBroken;
  State entry = origin;
  if (isDo) {
    std::vector<State> first{origin};
    pre = flat(exec(body, first));
    std::vector<State> cont;
    for (State& s : first) {
      if (s.flow == Flow::Break) {
        earlyFirst = true;
        firstBroken.push_back(std::move(s));
        continue;
      }
      if (s.flow == Flow::Return) { earlyFirst = true; out.push_back(std::move(s)); continue; }
      if (s.flow == Flow::Normal || s.flow == Flow::Continue) {
        s.flow = Flow::Normal;
        cont.push_back(std::move(s));
      }
    }
    entry = cont.empty() ? State{} : mergeStates(cont);
  }

  // Slots of the ranking template: tracked variables used by the loop and
  // declared outside it. Make sure each has a value on entry.
  std::vector<const VarDecl*> slots;
  for (const VarDecl* v : scan.refs) {
    if (!tracked(v)) continue;
    auto m = scan.mods.find(v);
    if (m != scan.mods.end() && m->second.declaredInside) continue;
    lookup(v, entry);
    slots.push_back(v);
  }
  std::sort(slots.begin(), slots.end(), [](const VarDecl* a, const VarDecl* b) {
    return a->getLocation() < b->getLocation();
  });

  // Loop-head state: modified variables become fresh symbols.
  std::map<const VarDecl*, SymId> headSym;
  State head = havoc(entry, scan.mods, &headSym);
  const std::size_t headMark = syms_.size();  // symbols created later belong to one iteration
  std::map<SymId, LinExpr> toEntry;
  for (const auto& [var, id] : headSym) {
    auto it = entry.val.find(var);
    if (it != entry.val.end()) toEntry[id] = it->second;
  }

  // Candidate invariants over the head symbols, to be proved inductive.
  struct Candidate {
    Constraint inv;
    std::optional<Constraint> strict;  ///< added to the guard when `inv` holds
  };
  std::vector<Candidate> candidates;
  std::set<const VarDecl*> inCond;
  if (cond) {
    ModScan cs(ctx_);
    cs.TraverseStmt(const_cast<Expr*>(cond));
    for (const auto& [v, m] : cs.mods) inCond.insert(v);
  }
  for (const auto& [var, id] : headSym) {
    const ModInfo& info = scan.mods.at(var);
    auto it = entry.val.find(var);
    if (it == entry.val.end()) continue;
    if (info.nonNegative) candidates.push_back({ge(LinExpr::symbol(id), it->second), std::nullopt});
    if (info.nonPositive) candidates.push_back({le(LinExpr::symbol(id), it->second), std::nullopt});
    // No direction known from the syntax (`n = n - j - 1` on one path, `n = j` on another):
    // both, kept only if proved inductive (a value that never grows, or never shrinks, in
    // the loop: quicksort's size)
    if (!info.nonNegative && !info.nonPositive && !it->second.poisoned()) {
      candidates.push_back({le(LinExpr::symbol(id), it->second), std::nullopt});
      candidates.push_back({ge(LinExpr::symbol(id), it->second), std::nullopt});
    }
    // The bounds of the entry value, as absolute bounds (`j >= 1` for `do ... while (--j)`),
    // for the variables that the loop test itself modifies only: elsewhere the relative
    // candidates suffice, and each of these costs an optimisation query in every round.
    if (!inCond.count(var)) continue;
    if (std::optional<Interval> b = boundsOf(syms_, entry.facts, it->second)) {
      if (b->lo) candidates.push_back({ge(LinExpr::symbol(id), LinExpr::constant(*b->lo)), std::nullopt});
      if (b->hi) candidates.push_back({le(LinExpr::symbol(id), LinExpr::constant(*b->hi)), std::nullopt});
    }
  }
  if (cond) {
    // `a != b` in the guard: try the invariants a <= b and a >= b, which turn the
    // disequality into a strict inequality. The guard is evaluated with the candidates
    // as facts, so that a side effect in it (`--j`) has an affine value; every candidate
    // is proved on entry and inductive below, so this only shapes the candidates.
    ++fc.speculative;
    State probe = head;
    for (const Candidate& c : candidates) probe.facts.push_back(c.inv);
    CondResult r = evalCond(cond, probe);
    --fc.speculative;
    // Only over values that are the same at every evaluation of the guard: a symbol created
    // while evaluating it (a read of memory, of a variable that is not followed, a call) stands
    // for this evaluation alone, and the next one may read another value, so that the guard
    // `a != b` says nothing of the invariant's `b`.
    auto fixed = [&](const LinExpr& x) {
      return !x.poisoned() && std::all_of(x.terms().begin(), x.terms().end(),
                                          [&](const auto& t) { return t.first < headMark; });
    };
    for (const auto& [a, b] : r.neqTrue) {
      if (!fixed(a) || !fixed(b)) continue;
      Constraint up{le(a, b).e.substitute(toEntry)}, down{ge(a, b).e.substitute(toEntry)};
      if (entails(syms_, entry.facts, up))
        candidates.push_back({le(a, b), lt(a, b)});
      else if (entails(syms_, entry.facts, down))
        candidates.push_back({ge(a, b), gt(a, b)});
    }
    // A comparison of the guard over variables of the loop, `p > a`, weakened by one: it holds
    // after a step of one past it (`do p -= es; while (p > a && ...)` leaves `p >= a`).
    std::set<SymId> heads;
    for (const auto& [var, id] : headSym) heads.insert(id);
    std::size_t added = 0;
    for (const Constraint& c : r.ifTrue) {
      if (c.e.poisoned() || c.e.terms().empty() || added >= 2) continue;
      bool own = true, moves = false;
      for (const auto& [id, co] : c.e.terms()) {
        if (id >= headMark) own = false;
        if (heads.count(id)) moves = true;
      }
      if (!own || !moves) continue;
      candidates.push_back({Constraint{c.e - LinExpr::constant(1)}, std::nullopt});
      ++added;
    }
  }
  // The comparisons in the tests of the loops nested in the body, between variables of this
  // loop: as they are and weakened by one (`p > a` of an inner `do p -= es; while (p > a)`
  // holds at the head of an enclosing `while (1)` whose iterations go on only above it).
  {
    std::vector<const Expr*> atoms;
    std::function<void(const Expr*)> split = [&](const Expr* e) {
      e = e->IgnoreParenImpCasts();
      if (const auto* b = dyn_cast<BinaryOperator>(e)) {
        if (b->getOpcode() == BO_LAnd || b->getOpcode() == BO_LOr) {
          split(b->getLHS());
          split(b->getRHS());
          return;
        }
        if (b->isRelationalOp() && !b->HasSideEffects(ctx_)) atoms.push_back(b);
      }
    };
    std::function<void(const Stmt*)> walk = [&](const Stmt* st) {
      if (!st) return;
      if (const auto* w = dyn_cast<WhileStmt>(st)) split(w->getCond());
      if (const auto* d = dyn_cast<DoStmt>(st)) split(d->getCond());
      if (const auto* f = dyn_cast<ForStmt>(st); f && f->getCond()) split(f->getCond());
      if (isa<LambdaExpr>(st)) return;
      for (const Stmt* c : st->children()) walk(c);
    };
    for (const Stmt* c : body->children()) walk(c);
    if (isa<WhileStmt, DoStmt, ForStmt>(body)) walk(body);
    std::set<SymId> heads;
    for (const auto& [var, id] : headSym) heads.insert(id);
    std::size_t added = 0;
    for (const Expr* a : atoms) {
      if (added >= 4) break;
      ++fc.speculative;
      State probe = head;
      CondResult r = evalCond(a, probe);
      --fc.speculative;
      for (const Constraint& c : r.ifTrue) {
        if (c.e.poisoned() || c.e.terms().empty()) continue;
        bool own = true, moves = false;
        for (const auto& [id, co] : c.e.terms()) {
          if (id >= headMark) own = false;
          if (heads.count(id)) moves = true;
        }
        if (!own || !moves) continue;
        candidates.push_back({c, std::nullopt});
        candidates.push_back({Constraint{c.e - LinExpr::constant(1)}, std::nullopt});
        ++added;
      }
    }
  }

  struct Iteration {
    std::vector<State> complete, returned, broken;
    std::vector<Constraint> startFacts;  ///< at the start of the body: head, invariants, guard
    bool early = false;
    Cost test{}, body{}, inc{};
  };
  auto runIteration = [&](const std::vector<Candidate>& invs) {
    Iteration it;
    State s = head;
    for (const Candidate& c : invs) s.facts.push_back(c.inv);
    std::vector<std::pair<LinExpr, LinExpr>> guardNeq;
    if (cond) {
      CondResult r = evalCond(cond, s);
      it.test = seq(exprCost(cond), unit(w_.branch));
      assumeCond(s, r, true);
      guardNeq = r.neqTrue;
      for (const Candidate& c : invs)
        if (c.strict) s.facts.push_back(*c.strict);
    }
    it.startFacts = s.facts;
    std::vector<State> st;
    // A disequality `a != b` in the guard that the facts do not resolve: over the
    // integers it is `a < b` or `a > b`, so the body starts on two paths, one for each
    // (the first such disequality only, to keep the number of paths small).
    std::optional<std::pair<LinExpr, LinExpr>> split;
    if (cond && runGuardSplit_)
      for (const auto& [a, b] : guardNeq)
        if (!a.poisoned() && !b.poisoned() && !entails(syms_, s.facts, le(a, b)) &&
            !entails(syms_, s.facts, ge(a, b))) {
          split = std::make_pair(a, b);
          break;
        }
    // A test whose truth is a disjunction (`a || b`, `!(a && b)`): the body starts on one
    // path per case, each with the facts of its case; cases that contradict the facts are
    // dropped.
    std::vector<std::vector<Constraint>> alts;
    if (cond && runGuardSplit_ && !cond->HasSideEffects(ctx_) && disjunctive(cond, true))
      alts = condAlts(cond, s, true, 8);
    if (alts.size() > 1) {
      for (auto& a : alts) {
        State x = s;
        x.facts.insert(x.facts.end(), a.begin(), a.end());
        if (!entails(syms_, x.facts, contradiction())) st.push_back(std::move(x));
      }
      if (st.empty()) st.push_back(std::move(s));
    } else if (split) {
      State lo = s, hi = s;
      lo.facts.push_back(lt(split->first, split->second));
      hi.facts.push_back(gt(split->first, split->second));
      st.push_back(std::move(lo));
      st.push_back(std::move(hi));
    } else {
      st.push_back(std::move(s));
    }
    it.body = flat(exec(body, st));
    for (State& x : st)
      if (x.flow == Flow::Continue) x.flow = Flow::Normal;
    if (inc) {
      for (State& x : st)
        if (x.flow == Flow::Normal) eval(inc, x);
      it.inc = exprCost(inc);
    }
    for (State& x : st) {
      if (x.flow == Flow::Normal) it.complete.push_back(std::move(x));
      else {
        it.early = true;
        if (x.flow == Flow::Return) it.returned.push_back(std::move(x));
        else if (x.flow == Flow::Break) it.broken.push_back(std::move(x));
      }
    }
    return it;
  };

  // Houdini-style refinement: drop candidates that are not inductive.
  auto refine = [&](unsigned maxRounds) {
  ++fc.speculative;
  bool settled = false;
  for (unsigned round = 0; round < maxRounds; ++round) {
    Iteration it = runIteration(candidates);
    std::vector<Candidate> kept;
    for (const Candidate& c : candidates) {
      bool ok = entails(syms_, entry.facts, Constraint{c.inv.e.substitute(toEntry)});
      for (const State& p : it.complete) {
        if (!ok) break;
        std::map<SymId, LinExpr> toPost;
        for (const auto& [var, id] : headSym) {
          auto v = p.val.find(var);
          toPost[id] = v == p.val.end() ? LinExpr::poison() : v->second;
        }
        ok = entails(syms_, p.facts, Constraint{c.inv.e.substitute(toPost)});
      }
      if (ok) kept.push_back(c);
    }
    bool stable = kept.size() == candidates.size();
    candidates = std::move(kept);
    if (stable) { settled = true; break; }
  }
  --fc.speculative;
  return settled;
  };
  // Without a budget left, at most two rounds: a set that is not stable by then is
  // dropped (the empty set is inductive). Each round runs the body, and with it the
  // refinement of every inner loop, so unlimited rounds cost (rounds)^(depth).
  if (searchBudgetLeft()) refine(~0u);
  else if (!refine(2)) candidates.clear();
  if (std::getenv("CROSSCHECK_INV_DEBUG") && !fc.speculative) {
    const SourceManager& sm = ctx_.getSourceManager();
    std::fprintf(stderr, "invariants of the loop at line %u:\n", sm.getSpellingLineNumber(loc));
    for (const Candidate& c : candidates) std::fprintf(stderr, "  %s\n", c.inv.str(syms_).c_str());
  }

  auto problemOf = [&](const Iteration& run) {
    RankingProblem problem;
    problem.slots = slots.size();
    for (const VarDecl* v : slots) problem.entry.push_back(entry.val.at(v));
    problem.entryFacts = entry.facts;
    for (const State& p : run.complete) {
      RankingProblem::Step step;
      for (const VarDecl* v : slots) {
        step.pre.push_back(head.val.at(v));
        auto pv = p.val.find(v);
        step.post.push_back(pv == p.val.end() ? LinExpr::poison() : pv->second);
      }
      step.premises = p.facts;
      problem.steps.push_back(std::move(step));
    }
    return problem;
  };
  // Per-iteration change of each variable modified by the loop: the interval of
  // v_post - v_head over the paths of `run` back to the head, widened to contain 0.
  struct Change { bool hasLo = true, hasHi = true; std::int64_t lo = 0, hi = 0; };
  auto changes = [&](const Iteration& run) {
    std::map<const VarDecl*, Change> out;
    if (run.complete.empty()) return out;
    for (const auto& [var, id] : headSym) {
      auto ev = entry.val.find(var);
      if (ev == entry.val.end() || ev->second.poisoned()) continue;
      const LinExpr pre = LinExpr::symbol(id);
      Change c;
      for (const State& p : run.complete) {
        auto pv = p.val.find(var);
        if (pv == p.val.end() || pv->second.poisoned()) { c.hasLo = c.hasHi = false; break; }
        std::optional<Interval> d = boundsOf(syms_, p.facts, pv->second - pre);
        if (!d || !d->hi) c.hasHi = false;
        else c.hi = std::max(c.hi, *d->hi);
        if (!d || !d->lo) c.hasLo = false;
        else c.lo = std::min(c.lo, *d->lo);
        if (!c.hasLo && !c.hasHi) break;
      }
      if (c.hasLo || c.hasHi) out[var] = c;
    }
    return out;
  };

  // Size bounds at the head, for the loops nested in this one (Brockschmidt et al., TOPLAS
  // 2016). A first, speculative run of the body gives an affine potential with a constant
  // bound k0: at most k0 iterations complete. Every complete iteration changes v by an
  // amount in [lo, hi] (0 included) on every path, so at a head reached after n complete
  // iterations, 0 <= n <= k0, v - v_entry lies in [n*lo, n*hi]. These facts, over a ghost
  // symbol n, are added to the head: they follow from a bound proved without them, so
  // whatever is derived from them (the bounds of inner loops, a smaller potential) is
  // sound. Only for a loop with a loop in its body, and not in trial runs.
  {
    std::function<bool(const Stmt*)> hasLoop = [&](const Stmt* st) {
      if (!st) return false;
      if (isa<WhileStmt>(st) || isa<DoStmt>(st) || isa<ForStmt>(st) || isa<CXXForRangeStmt>(st)) return true;
      for (const Stmt* ch : st->children())
        if (hasLoop(ch)) return true;
      return false;
    };
    if (!fc.speculative && searchBudgetLeft() && hasLoop(body)) {
      ++fc.speculative;
      Iteration first = runIteration(candidates);
      --fc.speculative;
      std::optional<RankingResult> r0 = synthesizeRanking(syms_, problemOf(first));
      if (r0 && r0->bound < (std::uint64_t{1} << 30)) {
        const auto k0 = static_cast<std::int64_t>(r0->bound);
        std::map<const VarDecl*, Change> ch = changes(first);
        if (!ch.empty()) {
          SymId n = syms_.fresh("?iterations", 0, k0);
          const LinExpr nl = LinExpr::symbol(n);
          for (const auto& [var, c] : ch) {
            const LinExpr h = LinExpr::symbol(headSym.at(var)), e = entry.val.at(var);
            if (c.hasHi && c.hi != 0) head.facts.push_back(le(h, e + nl.scaled(c.hi)));
            if (c.hasLo && c.lo != 0) head.facts.push_back(ge(h, e + nl.scaled(c.lo)));
            if (c.hasHi && c.hi == 0) head.facts.push_back(le(h, e));
            if (c.hasLo && c.lo == 0) head.facts.push_back(ge(h, e));
          }
        }
      }
    }
  }

  const std::size_t errorsBefore = fc.errorCount;
  const unsigned mergesBefore = fc.selfCallMerges;
  Iteration it = runIteration(candidates);
  // the paths of `it` list their self-calls exactly (no merge of different ones)
  bool itExact = fc.selfCallMerges == mergesBefore;
  // An error inside the body (an inner loop without a bound, for instance) means that an
  // iteration may start and never return to the head.
  const bool bodyMayDiverge = fc.errorCount != errorsBefore;

  // Ranking potential.
  std::optional<std::uint64_t> user = annotated ? annotated : loopBoundMarker(body);
  std::vector<std::string> names;
  for (const VarDecl* v : slots) names.push_back(v->getNameAsString());
  std::optional<RankingResult> rank, symRank;
  struct LogPot { std::size_t slot; std::uint64_t base, iters; std::int64_t cap = 0; };
  std::optional<LogPot> logp, growp;
  auto search = [&] {
  rank.reset();
  logp.reset();
  growp.reset();
  RankingProblem problem = problemOf(it);
  rank = synthesizeRanking(syms_, problem);
  symRank.reset();
  if (!rank && opts_.symbolic) symRank = synthesizeRanking(syms_, problem, true);

  // Logarithmic potential (Lean `log_ranking_bound`): a variable v with v >= 1 at the start of
  // every iteration and b*v' <= v on every path back to the head; then at most
  // floor(log_b K) + 1 iterations, K the largest value of v on entry. The largest base
  // from 64 down to 2 that every path satisfies.
  for (std::size_t i = 0; i < slots.size(); ++i) {
    const LinExpr& pre = head.val.at(slots[i]);
    if (pre.poisoned() || !entails(syms_, it.startFacts, ge(pre, LinExpr::constant(1)))) continue;
    std::optional<Interval> ent = boundsOf(syms_, entry.facts, entry.val.at(slots[i]));
    if (!ent || !ent->hi) continue;
    for (std::uint64_t b : {64, 32, 16, 10, 8, 4, 3, 2}) {
      bool ok = true;
      for (const State& p : it.complete) {
        auto pv = p.val.find(slots[i]);
        if (pv == p.val.end() || pv->second.poisoned() ||
            !entails(syms_, p.facts, le(pv->second.scaled(static_cast<std::int64_t>(b)), pre))) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      std::uint64_t n = cert::logIters(b, *ent->hi);
      if (!logp || n < logp->iters) logp = LogPot{i, b, n};
      break;
    }
  }

  // Growing potential (the same count, for `K / v`): v >= 1 on entry, b*v <= v' on every path back
  // to the head (given v >= 1 there, which then holds at every head by induction), and
  // v <= K under the test: at most floor(log_b K) + 1 iterations.
  for (std::size_t i = 0; i < slots.size(); ++i) {
    const LinExpr& pre = head.val.at(slots[i]);
    if (pre.poisoned() || entry.val.at(slots[i]).poisoned() ||
        !entails(syms_, entry.facts, ge(entry.val.at(slots[i]), LinExpr::constant(1))))
      continue;
    std::vector<Constraint> start = it.startFacts;
    start.push_back(ge(pre, LinExpr::constant(1)));
    std::optional<Interval> cap = boundsOf(syms_, start, pre);
    if (!cap || !cap->hi) continue;
    for (std::uint64_t b : {64, 32, 16, 10, 8, 4, 3, 2}) {
      bool ok = true;
      for (const State& p : it.complete) {
        auto pv = p.val.find(slots[i]);
        std::vector<Constraint> f = p.facts;
        f.push_back(ge(pre, LinExpr::constant(1)));
        if (pv == p.val.end() || pv->second.poisoned() ||
            !entails(syms_, f, ge(pv->second, pre.scaled(static_cast<std::int64_t>(b))))) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      std::uint64_t n = cert::logIters(b, *cap->hi);
      if (!growp || n < growp->iters) growp = LogPot{i, b, n, *cap->hi};
      break;
    }
  }
  };
  search();

  // No potential: try again with more candidate invariants, taken from the tests met on
  // the paths of one iteration (as they are, and relaxed by one: `j < m` gives `j <= m`,
  // `y > 0` gives `y >= 0`), from the constants assigned to a variable together with the
  // bounds of its entry value (`lo <= v <= hi`), and from pairs of variables that some
  // path leaves equal (`v <= w`, `v >= w`). Each is kept only if proved on entry and
  // inductive, like the others. With bounds on an inner counter, a lexicographic argument
  // becomes an affine potential (Paper I, `prop:lex-log`(1): V1 (K2 + 1) + V2 with K2 a
  // constant), which the search above then finds. The iteration is run again without
  // recording anything: what the first run recorded for inner loops was proved under
  // fewer invariants and stays valid.
  // Not inside the trial runs of an enclosing loop: an inner loop would be retried in
  // every one of them, and only its bound, which those runs discard, is at stake.
  if (!rank && !logp && !growp && !fc.speculative && searchBudgetLeft()) {
    std::vector<Candidate> rich;
    auto add = [&](const Constraint& c) {
      if (c.e.poisoned() || c.e.isConstant() || rich.size() >= 24) return;
      bool usesHead = false;
      for (const auto& [id, co] : c.e.terms()) {
        if (id >= headMark) return;
        for (const auto& [var, h] : headSym) usesHead = usesHead || h == id;
      }
      if (!usesHead) return;
      for (const Candidate& o : candidates) if (o.inv == c) return;
      for (const Candidate& o : rich) if (o.inv == c) return;
      rich.push_back({c, std::nullopt});
    };
    auto relaxed = [](const Constraint& c) { return Constraint{c.e - LinExpr::constant(1)}; };
    // Affine equalities that every path back to the head preserves, as in Karr's analysis:
    // the vectors w with sum_v w_v (v' - v) = 0 identically on every complete path (the null
    // space of the update minus the identity), each kept as sum_v w_v v <= and >= its entry
    // value (`x -= y; y -= z; z = -z` preserves 2y - z). First, so that the limit on the
    // number of candidates keeps them.
    {
      std::vector<std::pair<const VarDecl*, SymId>> vs;
      for (const auto& [var, id] : headSym) {
        auto ev = entry.val.find(var);
        if (ev == entry.val.end() || ev->second.poisoned()) continue;
        bool ok = !it.complete.empty();
        for (const State& p : it.complete) {
          auto pv = p.val.find(var);
          ok = ok && pv != p.val.end() && !pv->second.poisoned();
        }
        if (ok) vs.push_back({var, id});
      }
      if (vs.size() >= 2 && vs.size() <= 12) {
        std::vector<std::vector<std::int64_t>> rows;
        bool ok = true;
        for (const State& p : it.complete) {
          std::map<SymId, std::vector<std::int64_t>> bySym;
          std::vector<std::int64_t> cst(vs.size(), 0);
          for (std::size_t k = 0; k < vs.size(); ++k) {
            const LinExpr d = p.val.at(vs[k].first) - LinExpr::symbol(vs[k].second);
            if (d.poisoned()) ok = false;
            for (const auto& [sid, co] : d.terms()) {
              std::vector<std::int64_t>& r = bySym[sid];
              if (r.empty()) r.assign(vs.size(), 0);
              r[k] += co;
            }
            cst[k] = d.constantTerm();
          }
          for (auto& [sid, r] : bySym) rows.push_back(std::move(r));
          rows.push_back(std::move(cst));
        }
        if (ok)
          for (const std::vector<std::int64_t>& w : integerNullSpace(rows, vs.size())) {
            int nonZero = 0;
            for (std::int64_t x : w) nonZero += x != 0;
            if (nonZero < 2) continue;
            LinExpr lhs = LinExpr::constant(0), rhs = LinExpr::constant(0);
            for (std::size_t k = 0; k < vs.size(); ++k)
              if (w[k] != 0) {
                lhs = lhs + LinExpr::symbol(vs[k].second).scaled(w[k]);
                rhs = rhs + entry.val.at(vs[k].first).scaled(w[k]);
              }
            add(le(lhs, rhs));
            add(ge(lhs, rhs));
          }
      }
      // The facts known at the entry, on the variables at the head where an entry value is
      // a variable's (`if (y > x) while (x >= 0) x -= y;`: `y - x >= 1` stays true, and
      // with the test gives the decrease of `x`).
      {
        std::map<SymId, SymId> toHead;
        for (const auto& [var, id] : headSym) {
          auto ev = entry.val.find(var);
          if (ev == entry.val.end() || ev->second.poisoned() || ev->second.constantTerm() != 0 ||
              ev->second.terms().size() != 1 || ev->second.terms().begin()->second != 1)
            continue;
          toHead.emplace(ev->second.terms().begin()->first, id);
        }
        for (const Constraint& f : entry.facts) {
          if (f.e.poisoned() || f.e.terms().size() < 2) continue;
          LinExpr e = LinExpr::constant(f.e.constantTerm());
          bool mapped = false;
          for (const auto& [sid, co] : f.e.terms()) {
            auto m = toHead.find(sid);
            mapped = mapped || m != toHead.end();
            e = e + LinExpr::symbol(m != toHead.end() ? m->second : sid).scaled(co);
          }
          if (mapped) add(Constraint{e});
        }
      }
      // A variable that some path negates (`z = -z`): the symmetric bounds of its entry value.
      for (const auto& [var, id] : headSym) {
        bool negated = false;
        for (const State& p : it.complete) {
          auto pv = p.val.find(var);
          negated = negated || (pv != p.val.end() && pv->second == -LinExpr::symbol(id));
        }
        auto ev = entry.val.find(var);
        if (!negated || ev == entry.val.end() || ev->second.poisoned()) continue;
        std::optional<Interval> b = boundsOf(syms_, entry.facts, ev->second);
        if (!b || !b->lo || !b->hi) continue;
        const std::int64_t m = std::max(*b->hi < 0 ? -*b->hi : *b->hi, *b->lo < 0 ? -*b->lo : *b->lo);
        add(le(LinExpr::symbol(id), LinExpr::constant(m)));
        add(ge(LinExpr::symbol(id), LinExpr::constant(-m)));
      }
    }
    for (std::size_t i = head.facts.size(); i < it.startFacts.size(); ++i) {
      add(it.startFacts[i]);
      add(relaxed(it.startFacts[i]));
    }
    for (const State& p : it.complete)
      for (std::size_t i = it.startFacts.size(); i < p.facts.size(); ++i) {
        add(p.facts[i]);
        add(relaxed(p.facts[i]));
      }
    for (const auto& [var, id] : headSym) {
      auto ev = entry.val.find(var);
      if (ev == entry.val.end() || ev->second.poisoned()) continue;
      std::optional<Interval> b = boundsOf(syms_, entry.facts, ev->second);
      const bool hasLo = b && b->lo, hasHi = b && b->hi;
      std::int64_t lo = hasLo ? *b->lo : 0, hi = hasHi ? *b->hi : 0;
      for (const State& p : it.complete) {
        auto pv = p.val.find(var);
        if (pv == p.val.end() || !pv->second.isConstant()) continue;
        lo = std::min(lo, pv->second.constantTerm());
        hi = std::max(hi, pv->second.constantTerm());
      }
      if (hasLo) add(ge(LinExpr::symbol(id), LinExpr::constant(lo)));
      if (hasHi) add(le(LinExpr::symbol(id), LinExpr::constant(hi)));
      for (const auto& [var2, id2] : headSym) {
        if (var2 == var) continue;
        for (const State& p : it.complete) {
          auto pv = p.val.find(var), pw = p.val.find(var2);
          if (pv == p.val.end() || pw == p.val.end() || pv->second.poisoned() ||
              pw->second.poisoned() || pv->second.isConstant() || !(pv->second == pw->second))
            continue;
          add(le(LinExpr::symbol(id), LinExpr::symbol(id2)));
          add(ge(LinExpr::symbol(id), LinExpr::symbol(id2)));
          break;
        }
      }
    }
    if (!rich.empty()) {
      std::vector<Candidate> base = candidates;
      for (Candidate& c : rich) candidates.push_back(std::move(c));
      if (refine(~0u) && candidates.size() > base.size()) {
        ++fc.speculative;
        const unsigned againBefore = fc.selfCallMerges;
        Iteration again = runIteration(candidates);
        --fc.speculative;
        const bool againExact = fc.selfCallMerges == againBefore;
        const bool firstExact = itExact;
        itExact = againExact;
        Iteration first = std::move(it);
        std::optional<RankingResult> symFirst = symRank;
        it = std::move(again);
        search();
        if (!rank && !logp && !growp && !(symRank && !symFirst)) symRank = symFirst;
        if (rank || logp || growp || (symRank && !symFirst)) {
          // Costs of calls are not computed in a run that records nothing: keep those
          // of the first run, which do not depend on the invariants.
          it.test = first.test;
          it.body = first.body;
          it.inc = first.inc;
        } else {
          it = std::move(first);
          itExact = firstExact;
          candidates = std::move(base);
        }
      } else {
        candidates = std::move(base);
      }
    }
  }
  fc.switchStack.pop_back();
  --fc.loopDepth;

  // The loop in which the function calls itself (`recLoop`): one path per way through the
  // body from its head, for a size potential over the visits of the head. A visit at `h`
  // pays for the visits of the activations it calls and for the next visit: `U(h) >= 1 +
  // sum U(args) + U(h')` on the paths back to the head (the next visit as one more call),
  // `U(h) >= 1 + sum U(args)` on those that leave the body, and `U(h) >= 1` where the test
  // fails. With a bounded depth of recursion and a bounded loop, the visits form a finite tree,
  // and by induction on it a visit at `h` and those below it number at most `U(h)`.
  if (loop == fc.recLoop && !fc.speculative && reachable && !itExact) fc.recLoopBad = true;
  // (the loop may be analysed more than once, once per case of its entry: every run's paths)
  if (loop == fc.recLoop && !fc.speculative && reachable && itExact) {
    bool ok = true;
    std::vector<LinExpr> pre;
    for (std::size_t j = 0; j < fc.slotParams.size(); ++j) {
      const ParmVarDecl* p = cur().fn->getParamDecl(fc.slotParams[j]);
      const LinExpr at0 = LinExpr::symbol(fc.slotSyms[j]);
      auto ev = entry.val.find(p);
      // the parameters keep their values up to the loop
      if (ev != entry.val.end() && !ev->second.poisoned() && !(ev->second == at0)) ok = false;
      auto hv = head.val.find(p);
      pre.push_back(hv != head.val.end() && !hv->second.poisoned() ? hv->second
                    : scan.mods.count(p) ? freshInt(p->getType(), "head") : at0);
    }
    auto valuesAt = [&](const State& x) {
      std::vector<LinExpr> v;
      for (std::size_t j = 0; j < fc.slotParams.size(); ++j) {
        const ParmVarDecl* p = cur().fn->getParamDecl(fc.slotParams[j]);
        auto pv = x.val.find(p);
        v.push_back(pv != x.val.end() && !pv->second.poisoned() ? pv->second : freshInt(p->getType(), "post"));
      }
      return v;
    };
    const std::size_t before = head.selfCalls.size();
    auto ownCalls = [&](const State& x) {
      std::vector<std::vector<LinExpr>> c;
      if (x.selfCalls.size() < before) { ok = false; return c; }
      c.assign(x.selfCalls.begin() + static_cast<std::ptrdiff_t>(before), x.selfCalls.end());
      return c;
    };
    std::vector<SizeProblem::Path> paths;
    if (cond) {
      State at = head;
      for (const Candidate& c : candidates) at.facts.push_back(c.inv);
      ++fc.speculative;
      CondResult r = evalCond(cond, at);
      --fc.speculative;
      assumeCond(at, r, false);
      paths.push_back(SizeProblem::Path{pre, {}, at.facts});
    }
    for (const State& x : it.complete) {
      auto c = ownCalls(x);
      c.push_back(valuesAt(x));
      paths.push_back(SizeProblem::Path{pre, std::move(c), x.facts});
    }
    for (const auto* group : {&it.broken, &it.returned})
      for (const State& x : *group) paths.push_back(SizeProblem::Path{pre, ownCalls(x), x.facts});
    if (!ok) fc.recLoopBad = true;
    if (!fc.recLoopPaths) fc.recLoopPaths.emplace();
    for (SizeProblem::Path& x : paths) fc.recLoopPaths->push_back(std::move(x));
  }

  // Forms over the slots (`sum_i w_i * slot_i + c`) of expressions over the head symbols,
  // for the certificate generator.
  std::map<SymId, std::size_t> slotOf;
  for (std::size_t i = 0; i < slots.size(); ++i) {
    auto h = headSym.find(slots[i]);
    if (h != headSym.end()) { slotOf[h->second] = i; continue; }
    const LinExpr& e = head.val.at(slots[i]);
    if (!e.poisoned() && e.constantTerm() == 0 && e.terms().size() == 1 && e.terms().begin()->second == 1)
      slotOf.emplace(e.terms().begin()->first, i);
  }
  auto formOf = [&](const LinExpr& e) -> std::optional<std::pair<std::vector<std::int64_t>, std::int64_t>> {
    if (e.poisoned()) return std::nullopt;
    std::vector<std::int64_t> w(slots.size(), 0);
    for (const auto& [id, co] : e.terms()) {
      auto s = slotOf.find(id);
      if (s == slotOf.end()) return std::nullopt;
      w[s->second] += co;
    }
    return std::make_pair(std::move(w), e.constantTerm());
  };

  // A potential per case, found below when no case of the entry keeps a potential.
  std::optional<PiecewiseResult> pwp;
  std::optional<PiecewiseNResult> pwnp;  ///< more than one condition (`whileP` with more cases)
  std::vector<std::pair<std::vector<std::int64_t>, std::int64_t>> pwnForms;
  std::vector<std::int64_t> pwW;
  std::int64_t pwC = 0;
  std::string pwForm;

  // No potential: the loop once per case of its entry (`L` is `if (c) L else L`). A case is
  // a disequality of the test (`a <= b` or not) or a test of a conditional of the body,
  // evaluated at the head; where the loop keeps its case, each may have an affine potential
  // of its own (`while (x != 0) { if (x > 0) x--; else x++; }`: `x` if `x >= 1` on entry,
  // `-x` otherwise; `if (fwd > 0) i++; else i--;`: `n - i` or `i`). Each case is analysed
  // as a loop of its own, from the entry with the case as a fact, so whatever it derives is
  // proved there. At most two nested splits, for loops without inner loops.
  if (!rank && !logp && !growp && !symRank && !user && !isDo && reachable && fc.caseDepth < 2 &&
      searchBudgetLeft()) {
    std::function<bool(const Stmt*)> hasLoop = [&](const Stmt* st) {
      if (!st) return false;
      if (isa<WhileStmt>(st) || isa<DoStmt>(st) || isa<ForStmt>(st) || isa<CXXForRangeStmt>(st)) return true;
      if (isa<LambdaExpr>(st)) return false;
      for (const Stmt* ch : st->children())
        if (hasLoop(ch)) return true;
      return false;
    };
    std::vector<Constraint> cases;
    // Cases that the entry decides: no use for a split of the entry, but the case may change
    // inside the loop, so they are kept for a potential per case (`x = 0; while (y >= 0)
    // { if (x <= 50) y++; else y--; x++; }`).
    std::vector<Constraint> entryDecided;
    const std::size_t maxCases = fc.caseDepth == 0 ? 4 : 2;
    // Two conditions that split the states in exactly the same way (`x - y <= 0` and
    // `2x - 2y <= 0`, or its complement over the integers `y - x + 1 <= 0`) count as one
    // candidate, so that the limited slots go to different splits. Conditions on the same line
    // with other constants (`d <= 1` and `d >= 1`) split differently and are both kept.
    auto sameLine = [](const LinExpr& a, const LinExpr& b) {
      const auto& ta = a.terms();
      const auto& tb = b.terms();
      if (ta.size() != tb.size() || ta.empty()) return false;
      auto ib = tb.find(ta.begin()->first);
      if (ib == tb.end()) return false;
      const __int128 a0 = ta.begin()->second, b0 = ib->second;  // b = (b0 / a0) * a on the terms
      for (const auto& [id, co] : ta) {
        auto it = tb.find(id);
        if (it == tb.end() || static_cast<__int128>(co) * b0 != static_cast<__int128>(it->second) * a0) return false;
      }
      const __int128 ca = a.constantTerm(), cb = b.constantTerm();
      if ((a0 > 0) == (b0 > 0)) return cb * a0 == ca * b0;  // the same half: b = k a, k > 0
      return cb * a0 == (ca - 1) * b0;                      // the complement: b = k (1 - a), k > 0
    };
    auto addCase = [&](const Constraint& c) {
      if (c.e.poisoned() || c.e.isConstant() || cases.size() + entryDecided.size() >= maxCases) return;
      for (const auto& [id, co] : c.e.terms())
        if (id >= headMark) return;
      for (const Constraint& o : cases)
        if (o == c || sameLine(o.e, c.e)) return;
      for (const Constraint& o : entryDecided)
        if (o == c || sameLine(o.e, c.e)) return;
      const Constraint cT{c.e.substitute(toEntry)};
      if (cT.e.poisoned()) return;
      if (entails(syms_, origin.facts, cT) || entails(syms_, origin.facts, Constraint{LinExpr::constant(1) - cT.e})) {
        entryDecided.push_back(c);
        return;
      }
      cases.push_back(c);
    };
    if (!hasLoop(body)) {
      ++fc.speculative;
      State probe = head;
      for (const Candidate& c : candidates) probe.facts.push_back(c.inv);
      if (cond && !cond->HasSideEffects(ctx_)) {
        State q = probe;
        CondResult r = evalCond(cond, q);
        for (const auto& [a, b] : r.neqTrue) {
          addCase(le(a, b));
          addCase(le(b, a));
        }
        // A test that is a disjunction of two comparisons, `e1 <= 0 || e2 <= 0` (its
        // negation is the two facts `1 - e1 <= 0`, `1 - e2 <= 0`): which side holds first
        // is the case `e1 - e2 <= 0` (`while (x >= 0 || y >= 0) { x--; y--; }`: `y + 1` where
        // `x <= y`, `x + 1` otherwise, the larger of the two).
        if (r.ifTrue.empty() && r.ifFalse.size() == 2)
          addCase(Constraint{r.ifFalse[1].e - r.ifFalse[0].e});
      }
      std::function<void(const Stmt*)> walk = [&](const Stmt* st) {
        if (!st || isa<LambdaExpr>(st)) return;
        if (const auto* is = dyn_cast<IfStmt>(st); is && is->getCond() && !is->getCond()->HasSideEffects(ctx_)) {
          State q = probe;
          CondResult r = evalCond(is->getCond(), q);
          // (both orientations: at depth 1, `a <= b` known, `a >= b` separates `a = b`)
          for (const auto* neq : {&r.neqTrue, &r.neqFalse})
            for (const auto& [a, b] : *neq) {
              addCase(le(a, b));
              addCase(le(b, a));
            }
          for (const Constraint& c : r.ifTrue) addCase(c);
        }
        for (const Stmt* ch : st->children()) walk(ch);
      };
      walk(body);
      --fc.speculative;
    }
    const auto loopsBefore = fc.loops;  // (a case that fails leaves nothing in the report)
    for (const Constraint& c : cases) {
      auto form = formOf(c.e);
      if (!form || !searchBudgetLeft()) continue;
      const Constraint cT{c.e.substitute(toEntry)}, cF{LinExpr::constant(1) - cT.e};
      std::vector<State> sT{origin}, sF{origin};
      sT[0].facts.push_back(cT);
      sF[0].facts.push_back(cF);
      std::optional<LoopPotential> pT, pF;
      LoopReport rT, rF;
      auto runCase = [&](std::vector<State>& st, std::optional<LoopPotential>& p, LoopReport& r, Cost& cost) {
        fc.potentials.erase(loop);
        fc.loops.erase(loop);
        cost = execLoop(loop, cond, body, inc, false, annotated, st);
        if (auto f = fc.potentials.find(loop); f != fc.potentials.end()) p = f->second;
        if (auto f = fc.loops.find(loop); f != fc.loops.end()) r = f->second;
        return lastLoopOk_;
      };
      Cost costT{}, costF{};
      ++fc.caseDepth;
      const bool ok = runCase(sT, pT, rT, costT) && runCase(sF, pF, rF, costF);
      --fc.caseDepth;
      fc.potentials.erase(loop);
      fc.loops.erase(loop);
      if (auto f = loopsBefore.find(loop); f != loopsBefore.end()) fc.loops.insert(*f);
      if (!ok) {
        fc.loops = loopsBefore;
        continue;
      }
      if (!fc.speculative) {
        if (pT && pF) {
          LoopPotential lp;
          lp.slots = slots;
          lp.caseW = form->first;
          lp.caseC = form->second;
          lp.caseT = std::make_shared<const LoopPotential>(std::move(*pT));
          lp.caseF = std::make_shared<const LoopPotential>(std::move(*pF));
          fc.potentials[loop] = std::move(lp);
        }
        RankingResult cr;
        for (std::int64_t x : form->first) cr.weights.push_back(Rational{x, 1});
        cr.offset = Rational{form->second, 1};
        LoopReport lr = rT;
        lr.verified = rT.verified && rF.verified;
        lr.bound = std::max(rT.bound, rF.bound);
        lr.potential = "if " + potentialString(cr, names) + " <= 0: " + rT.potential + "; else " + rF.potential;
        lr.invariants.clear();
        lr.variant.clear();
        recordLoop(fc.loops, loop, std::move(lr));
      }
      for (std::vector<State>* g : {&sT, &sF})
        for (State& x : *g) out.push_back(std::move(x));
      states = std::move(out);
      limitStates(states);
      lastLoopOk_ = true;
      return alt(costT, costF);
    }
    // No case of the entry keeps a potential, since the case changes inside the loop: a
    // potential per case, each iteration lowering the potential of its case into that of the
    // case it leads to (Lean `whileCase`, `loopV_sound`; Leike and Heizmann's piecewise
    // ranking template, two pieces): `while (x != M) { if (x <= M) x++; else x = 0; }`,
    // `M - x` where `x <= M` and `M + 1` where `x > M`.
    std::vector<Constraint> pwCases = cases;
    pwCases.insert(pwCases.end(), entryDecided.begin(), entryDecided.end());
    if (fc.caseDepth == 0)
      for (const Constraint& c : pwCases) {
        auto form = formOf(c.e);
        if (!form || !searchBudgetLeft()) continue;
        const RankingProblem problem = problemOf(it);
        std::optional<PiecewiseResult> r = synthesizePiecewise(syms_, problem, form->first, form->second);
        if (!r && opts_.symbolic) r = synthesizePiecewise(syms_, problem, form->first, form->second, true);
        if (!r) continue;
        pwp = std::move(r);
        pwW = form->first;
        pwC = form->second;
        RankingResult cr;
        for (std::int64_t x : pwW) cr.weights.push_back(Rational{x, 1});
        cr.offset = Rational{pwC, 1};
        pwForm = potentialString(cr, names);
        break;
      }
    // Two conditions (four cases) where one was not enough: every pair of the same candidate
    // cases, within the search budget.
    if (!pwp && fc.caseDepth == 0) {
      std::vector<std::pair<std::vector<std::int64_t>, std::int64_t>> forms;
      for (const Constraint& c : pwCases)
        if (auto form = formOf(c.e)) forms.push_back(std::move(*form));
      for (std::size_t a = 0; a < forms.size() && !pwnp; ++a)
        for (std::size_t b = a + 1; b < forms.size() && !pwnp && searchBudgetLeft(); ++b) {
          const RankingProblem problem = problemOf(it);
          std::optional<PiecewiseNResult> r = synthesizePiecewiseN(syms_, problem, {forms[a], forms[b]});
          if (!r && opts_.symbolic) r = synthesizePiecewiseN(syms_, problem, {forms[a], forms[b]}, true);
          if (r) {
            pwnp = std::move(r);
            pwnForms = {forms[a], forms[b]};
          }
        }
    }
  }

  // The proved invariants as forms over the slots, for the certificate generator.
  std::vector<std::pair<std::vector<std::int64_t>, std::int64_t>> invForms;
  for (const Candidate& c : candidates)
    if (auto f = formOf(c.inv.e)) invForms.push_back(std::move(*f));

  bool useGrow = growp && (!logp || growp->iters < logp->iters) && (!rank || growp->iters < rank->bound) &&
                 (!user || growp->iters <= *user);
  if (useGrow) logp.reset();

  // For the certificate generator, a logarithmic potential as an affine one: a value of at least 1
  // that is divided falls by at least 1 (`v`), one that is multiplied up to `K` rises by as much
  // (`K + 1 - v`). The program certificate then has a linear bound; the logarithmic ones are found by
  // the searches for potentials (graph certificates, Lean `LgTerm`).
  auto affineOf = [&](std::size_t slot, std::int64_t weight, std::int64_t offset) {
    RankingResult r;
    r.weights.assign(slots.size(), Rational{0, 1});
    r.weights[slot] = Rational{weight, 1};
    r.offset = Rational{offset, 1};
    return r;
  };

  LoopReport lr;
  locate(lr, loc, loop->getEndLoc());
  std::uint64_t k = 0;
  bool symbolicLoop = false;
  bool useLog = logp && (!rank || logp->iters < rank->bound) && (!user || logp->iters <= *user);
  if (useGrow) {
    k = growp->iters;
    lr.verified = true;
    LoopPotential lp;
    lp.slots = slots;
    lp.rank = rank ? *rank : affineOf(growp->slot, -1, growp->cap + 1);
    lp.logarithmic = true;
    lp.invs = invForms;
    if (!fc.speculative) fc.potentials[loop] = lp;
    lr.potential = "log" + std::to_string(growp->base) + "(K/" + names[growp->slot] + ")";
  } else if (useLog) {
    k = logp->iters;
    lr.verified = true;
    LoopPotential lp;
    lp.slots = slots;
    lp.rank = rank ? *rank : affineOf(logp->slot, 1, 0);
    lp.logarithmic = true;
    lp.invs = invForms;
    if (!fc.speculative) fc.potentials[loop] = lp;
    lr.potential = "log" + std::to_string(logp->base) + "(" + names[logp->slot] + ")";
  } else if (rank && (!user || rank->bound <= *user)) {
    k = rank->bound;
    lr.verified = true;
    if (!fc.speculative) {
      LoopPotential lp;
      lp.slots = slots;
      lp.rank = *rank;
      lp.invs = invForms;
      fc.potentials[loop] = std::move(lp);
    }
    lr.potential = potentialString(*rank, names);
  } else if (symRank && !user) {
    // Option `symbolic`: a potential that decreases and is at least 1 before a step, with
    // no constant bound on entry. No number of iterations is claimed here: the certificate
    // generator derives a bound in the parameters from the potential, for the checker.
    symbolicLoop = true;
    if (!fc.speculative) {
      LoopPotential lp;
      lp.slots = slots;
      lp.rank = *symRank;
      lp.invs = invForms;
      fc.potentials[loop] = std::move(lp);
      fc.symbolicLoops = true;
    }
    lr.potential = potentialString(*symRank, names);
  } else if (pwp && !user) {
    // A potential per case: a number of iterations, or with the option `symbolic` a
    // potential without a constant bound, left to the certificate generator.
    if (pwp->symbolic) {
      symbolicLoop = true;
      if (!fc.speculative) fc.symbolicLoops = true;
    } else {
      k = pwp->bound;
      lr.verified = true;
    }
    if (!fc.speculative) {
      LoopPotential lp;
      lp.slots = slots;
      lp.invs = invForms;
      lp.pw = true;
      lp.pwW = pwW;
      lp.pwC = pwC;
      lp.pwT = pwp->t;
      lp.pwF = pwp->f;
      lp.pwForms = {{pwW, pwC}};
      lp.pwPieces = {pwp->t, pwp->f};
      fc.potentials[loop] = std::move(lp);
    }
    lr.potential = "if " + pwForm + " <= 0: " + potentialString(pwp->t, names) + "; else " +
                   potentialString(pwp->f, names);
  } else if (pwnp && !user) {
    // Several conditions: one potential per combination of their signs.
    if (pwnp->symbolic) {
      symbolicLoop = true;
      if (!fc.speculative) fc.symbolicLoops = true;
    } else {
      k = pwnp->bound;
      lr.verified = true;
    }
    if (!fc.speculative) {
      LoopPotential lp;
      lp.slots = slots;
      lp.invs = invForms;
      lp.pw = true;
      lp.pwForms = pwnForms;
      lp.pwPieces = pwnp->pieces;
      fc.potentials[loop] = std::move(lp);
    }
    lr.potential = std::to_string(pwnp->pieces.size()) + " cases: ";
    for (std::size_t c = 0; c < pwnp->pieces.size(); ++c)
      lr.potential += (c ? "; " : "") + potentialString(pwnp->pieces[c], names);
  } else if (user) {
    k = *user;
    assume("loop at line " + std::to_string(lr.line) + " runs at most " + std::to_string(k) +
           " times (user annotation)");
  } else {
    // A likely cause, from what is known where the loop starts (a hint for the user: it
    // plays no part in any bound).
    std::string cause;
    if (!fc.speculative) {
      std::set<const VarDecl*> condRefs;
      if (cond) {
        ModScan cs(ctx_);
        cs.TraverseStmt(const_cast<Expr*>(cond));
        condRefs.insert(cs.refs.begin(), cs.refs.end());
      }
      std::vector<std::string> noRange, noUpper, noLower, tested;
      for (std::size_t i = 0; i < slots.size(); ++i) {
        if (!condRefs.count(slots[i])) continue;
        tested.push_back("'" + names[i] + "'");
        const LinExpr& e = entry.val.at(slots[i]);
        std::optional<Interval> b = e.poisoned() ? std::nullopt : boundsOf(syms_, entry.facts, e);
        if (!b || (!b->lo && !b->hi)) noRange.push_back(tested.back());
        else if (!b->hi) noUpper.push_back(tested.back());
        else if (!b->lo) noLower.push_back(tested.back());
      }
      auto list = [](const std::vector<std::string>& v) {
        std::string s;
        for (std::size_t i = 0; i < v.size(); ++i) s += (i ? ", " : "") + v[i];
        return s;
      };
      if (!cond)
        cause = "the loop has no test, and no bounded counter controls the exits of its body";
      else if (tested.empty())
        cause = "its test does not depend on a tracked integer variable: it reads memory, a "
                "floating-point value, a pointer or the result of a call";
      else if (!noRange.empty() || !noUpper.empty() || !noLower.empty()) {
        cause = "where the loop starts, ";
        if (!noRange.empty()) cause += list(noRange) + " has no known range";
        if (!noUpper.empty()) cause += (noRange.empty() ? "" : ", ") + list(noUpper) + " has no upper bound";
        if (!noLower.empty())
          cause += (noRange.empty() && noUpper.empty() ? "" : ", ") + list(noLower) + " has no lower bound";
      } else
        cause = "the variables of its test (" + list(tested) + ") are bounded where the loop starts, but no "
                "affine or logarithmic combination of the loop's variables is proved to decrease on each of the " +
                std::to_string(it.complete.size()) + " path(s) through its body";
    }
    // (one case of a loop split on its entry: the enclosing analysis tries another case)
    if (fc.caseDepth == 0)
      error(loc, "cannot derive an iteration bound for this loop" + (cause.empty() ? "" : " (" + cause + ")") +
                 "; make the bound provable "
                 "(CROSSCHECK_RANGE / CROSSCHECK_REQUIRE / CROSSCHECK_ASSUME on its inputs) or "
                 "state it with CROSSCHECK_LOOP_BOUND(n)",
            "", true);
  }
  // The report counts executions of the body (the convention of flow facts and of the
  // observed counts): for a do-while, the first body plus the k iterations bounded
  // by the potential. The cost below uses k for the iterations after the first.
  // The potential is required to be >= 1 only on the paths that return to the head.
  // An iteration left by `break` or `return` may start where it is not (e.g.
  // `while (1) { ... if (i++ >= 1000) break; }`, 1001 executions with K = 1000): then
  // the body runs up to K + 1 times. The cost already counts that body (`early`);
  // the reported loop bound counts it too unless V >= 1 is proved at the start of
  // every iteration. The same holds for an iteration that never ends (an inner loop that
  // does not terminate: `bodyMayDiverge`, or no path back to the head at all).
  bool leavingExtra = false;
  if (lr.verified && rank && (it.early || bodyMayDiverge || it.complete.empty()) && !useLog && !useGrow) {
    std::int64_t den = std::max<std::int64_t>(1, rank->offset.den);
    for (const Rational& q : rank->weights) den = std::lcm(den, std::max<std::int64_t>(1, q.den));
    LinExpr v = LinExpr::constant(rank->offset.num * (den / std::max<std::int64_t>(1, rank->offset.den)));
    for (std::size_t i = 0; i < slots.size() && i < rank->weights.size(); ++i) {
      const Rational& q = rank->weights[i];
      if (q.num == 0) continue;
      v = v + head.val.at(slots[i]).scaled(q.num * (den / std::max<std::int64_t>(1, q.den)));
    }
    leavingExtra = v.poisoned() ||
                   !entails(syms_, it.startFacts, Constraint{LinExpr::constant(den) - v});
  }
  // (a potential per case: positivity at the start of an iteration that leaves early is not
  // checked here; one more execution of the body is counted)
  if (lr.verified && !rank && pwp && (it.early || bodyMayDiverge || it.complete.empty())) leavingExtra = true;
  lr.bound = (isDo && lr.verified ? k + 1 : k) + (leavingExtra ? 1 : 0);
  // For the ACSL export: the invariants as C expressions, and a variant. The variant must
  // be non-negative whenever an iteration starts, which is proved for the potentials
  // below except when an iteration that leaves early may start with V < 1.
  if (!fc.speculative && !isDo) {  // (a do-while has no state "before the test" on entry)
    auto intForm = [&](const std::vector<std::int64_t>& ws, std::int64_t c0) {
      RankingResult r;
      for (std::int64_t x : ws) r.weights.push_back(Rational{x, 1});
      r.offset = Rational{c0, 1};
      return potentialString(r, names);
    };
    for (const auto& [ws, c0] : invForms) lr.invariants.push_back(intForm(ws, c0) + " <= 0");
    if (useGrow) {
      lr.variant = std::to_string(growp->cap) + " - " + names[growp->slot];
    } else if (useLog) {
      lr.variant = names[logp->slot];
    } else if (lr.verified && rank && !leavingExtra && !isDo) {
      std::int64_t den = std::max<std::int64_t>(1, rank->offset.den);
      for (const Rational& q : rank->weights) den = std::lcm(den, std::max<std::int64_t>(1, q.den));
      std::vector<std::int64_t> ws;
      for (std::size_t i = 0; i < slots.size(); ++i)
        ws.push_back(i < rank->weights.size() ? rank->weights[i].num * (den / std::max<std::int64_t>(1, rank->weights[i].den)) : 0);
      lr.variant = intForm(ws, rank->offset.num * (den / std::max<std::int64_t>(1, rank->offset.den)));
    }
  }
  if (!fc.speculative) recordLoop(fc.loops, loop, lr);

  // Size bounds (Brockschmidt et al., TOPLAS 2016): with at most k complete iterations,
  // each of which changes v by an amount in [lo, hi] on every path back to the head,
  // v - v_entry lies in [k*min(0, lo), k*max(0, hi)] at every head, hence where the loop
  // is left by its test or by a path from a head. k is the number of complete iterations
  // bounded above (after the first body for a do-while, whose `entry` is the state after
  // it); a loop without a numeric bound gets nothing.
  std::vector<std::pair<const VarDecl*, std::pair<LinExpr, LinExpr>>> sizeBounds;  // v: [lo, hi] of v
  if ((lr.verified || user) && !symbolicLoop && !it.complete.empty()) {
    for (const auto& [var, c] : changes(it)) {
      const LinExpr& ev = entry.val.at(var);
      std::optional<std::int64_t> lo, hi;
      if (c.hasLo) lo = c.lo;
      if (c.hasHi) hi = c.hi;
      auto times = [&](std::int64_t c) -> std::optional<std::int64_t> {
        __int128 r = static_cast<__int128>(c) * static_cast<__int128>(k);
        if (r > (static_cast<__int128>(1) << 40) || r < -(static_cast<__int128>(1) << 40)) return std::nullopt;
        return static_cast<std::int64_t>(r);
      };
      std::optional<std::int64_t> dlo = lo ? times(*lo) : std::nullopt, dhi = hi ? times(*hi) : std::nullopt;
      if (!dlo && !dhi) continue;
      sizeBounds.push_back({var, {dlo ? ev + LinExpr::constant(*dlo) : LinExpr::poison(),
                                  dhi ? ev + LinExpr::constant(*dhi) : LinExpr::poison()}});
    }
  }
  auto addSize = [&](State& s, const std::function<LinExpr(const VarDecl*)>& now) {
    for (const auto& [var, b] : sizeBounds) {
      LinExpr v = now(var);
      if (v.poisoned()) continue;
      if (!b.first.poisoned()) s.facts.push_back(ge(v, b.first));
      if (!b.second.poisoned()) s.facts.push_back(le(v, b.second));
    }
  };
  // The paths from a head that leave the loop early start at a head: the bounds hold there.
  auto atHead = [&](const VarDecl* var) {
    auto h = headSym.find(var);
    return h == headSym.end() ? LinExpr::poison() : LinExpr::symbol(h->second);
  };
  for (State& r : it.returned) addSize(r, atHead);
  for (State& b : it.broken) addSize(b, atHead);

  // Exit states. The loop is left either through its guard, at a loop head
  // where the invariants hold and the guard is false, or through a `break`,
  // in a state reached by one of the paths of the generic iteration (whose
  // head satisfies the invariants) or of the first body of a do-while.
  bool early = it.early || earlyFirst;
  for (State& r : it.returned) out.push_back(std::move(r));
  if (reachable) {
    std::size_t before = out.size();
    if (cond) {
      std::map<const VarDecl*, SymId> exitSym;
      State exit = havoc(isDo ? origin : entry, scan.mods, &exitSym);
      if (isDo) {
        for (const VarDecl* v : slots)
          if (!exitSym.count(v) && !exit.val.count(v)) exit.val[v] = entry.val.at(v);
        exit.facts = entry.facts;  // the test is reached after a completed first body
      }
      std::map<SymId, LinExpr> toExit;
      for (const auto& [var, id] : headSym)
        if (exitSym.count(var)) toExit[id] = LinExpr::symbol(exitSym[var]);
      for (const Candidate& c : candidates) exit.facts.push_back(Constraint{c.inv.e.substitute(toExit)});
      addSize(exit, [&](const VarDecl* var) {
        auto e = exitSym.find(var);
        return e == exitSym.end() ? LinExpr::poison() : LinExpr::symbol(e->second);
      });
      CondResult r = evalCond(cond, exit);
      assumeCond(exit, r, false);
      out.push_back(std::move(exit));
    }
    for (std::vector<State>* group : {&it.broken, &firstBroken})
      for (State& b : *group) {
        b.flow = Flow::Normal;
        out.push_back(std::move(b));
      }
    // `for (;;)` without `break`: nothing leaves the loop normally. Keep one
    // unconstrained state so that the code after it is still analysed.
    if (out.size() == before) out.push_back(havoc(isDo ? origin : entry, scan.mods));
  }
  states = std::move(out);
  limitStates(states);

  // K complete iterations, the final failing test, and possibly one partial
  // iteration that leaves the loop early.
  Cost total = seq(times(symbolicLoop ? Sat::infinite() : Sat::of(k), seq(seq(it.test, it.body), it.inc)), it.test);
  if (early) total = seq(total, it.body);
  lastLoopOk_ = lr.verified || symbolicLoop || user.has_value();
  return seq(pre, total);
}

Cost Analyzer::exec(const Stmt* st, std::vector<State>& states) {
  if (!st) return Cost{};

  if (const auto* cs = dyn_cast<CompoundStmt>(st)) {
    Cost c{};
    for (const Stmt* child : cs->body()) {
      // A case label (or a label) can be reached although the code before it
      // returned: forget the "returned" distinction at that point.
      if (isa<SwitchCase>(child) || isa<LabelStmt>(child)) c = flat(c);
      c = seq(c, exec(child, states));
    }
    return c;
  }
  if (const auto* ds = dyn_cast<DeclStmt>(st)) return execDecl(ds, states);
  if (const auto* is = dyn_cast<IfStmt>(st)) return execIf(is, states);
  if (const auto* ws = dyn_cast<WhileStmt>(st)) {
    if (ws->getConditionVariable()) {
      error(ws->getWhileLoc(), "condition variables in 'while' are not supported");
      return Cost{};
    }
    return execLoop(ws, ws->getCond(), ws->getBody(), nullptr, false, std::nullopt, states);
  }
  if (const auto* dw = dyn_cast<DoStmt>(st))
    return execLoop(dw, dw->getCond(), dw->getBody(), nullptr, true, std::nullopt, states);
  if (const auto* fs = dyn_cast<ForStmt>(st)) {
    if (fs->getConditionVariable()) {
      error(fs->getForLoc(), "condition variables in 'for' are not supported");
      return Cost{};
    }
    Cost c = exec(fs->getInit(), states);
    std::optional<std::uint64_t> annotated;
    if (const auto* ds = dyn_cast_or_null<DeclStmt>(fs->getInit()))
      for (const Decl* d : ds->decls())
        if (const AnnotateAttr* a = findAnnotation(d, "crosscheck::bounded")) {
          if (auto n = annotationArg(a, 0, ctx_); n && *n >= 0)
            annotated = static_cast<std::uint64_t>(*n);
          else
            error(d->getLocation(), "CROSSCHECK_BOUNDED needs a non-negative constant");
        }
    return seq(c, execLoop(fs, fs->getCond(), fs->getBody(), fs->getInc(), false, annotated, states));
  }
  if (const auto* rf = dyn_cast<CXXForRangeStmt>(st)) return execRangeFor(rf, states);
  if (const auto* ss = dyn_cast<SwitchStmt>(st)) return execSwitch(ss, states);
  if (const auto* sc = dyn_cast<SwitchCase>(st)) {
    FnCtx& fc = cur();
    if (fc.switchStack.empty() || !fc.switchStack.back()) {
      error(sc->getKeywordLoc(), "case label inside a loop nested in its switch is not supported");
      return exec(sc->getSubStmt(), states);
    }
    std::vector<State> next;
    for (State& s : states)
      if (s.flow != Flow::Normal) next.push_back(std::move(s));
    next.push_back(*fc.switchStack.back());
    states = std::move(next);
    return exec(sc->getSubStmt(), states);
  }
  if (const auto* rs = dyn_cast<ReturnStmt>(st)) {
    for (State& s : states) {
      if (s.flow != Flow::Normal) continue;
      if (rs->getRetValue()) eval(rs->getRetValue(), s);
      s.flow = Flow::Return;
    }
    return returning(seq(exprCost(rs->getRetValue()), unit(w_.ret)));
  }
  if (isa<BreakStmt>(st) || isa<ContinueStmt>(st)) {
    for (State& s : states)
      if (s.flow == Flow::Normal) s.flow = isa<BreakStmt>(st) ? Flow::Break : Flow::Continue;
    return unit(w_.branch);
  }
  if (isa<NullStmt>(st)) return Cost{};
  if (const auto* as = dyn_cast<AttributedStmt>(st)) return exec(as->getSubStmt(), states);
  if (const auto* ls = dyn_cast<LabelStmt>(st)) return exec(ls->getSubStmt(), states);
  if (const auto* ts = dyn_cast<CXXTryStmt>(st)) {
    error(ts->getTryLoc(), "'try'/'catch' is not allowed in a real-time function");
    return exec(ts->getTryBlock(), states);
  }
  if (isa<GotoStmt>(st) || isa<IndirectGotoStmt>(st)) {
    error(st->getBeginLoc(), "'goto' is not supported (unstructured control flow)");
    return Cost{};
  }
  if (const auto* e = dyn_cast<Expr>(st)) {
    if (asMarker(e, "loop_bound")) return Cost{};
    if (asMarker(e, "forall")) return Cost{};  // a property of the arrays (certificates only)
    if (asMarker(e, "require")) {
      // Leading preconditions are consumed by analyzeFunction.
      FnCtx& fc = cur();
      const auto* body = dyn_cast_or_null<CompoundStmt>(fc.fn->getBody());
      bool leading = false;
      if (body)
        for (const Stmt* s : body->body()) {
          if (s == st) leading = true;
          if (!asMarker(s, "require") && !asMarker(s, "forall")) break;
        }
      if (!leading)
        error(e->getExprLoc(), "CROSSCHECK_REQUIRE must come first in the function body; use "
                               "CROSSCHECK_ASSUME for facts established later");
      return Cost{};
    }
    if (const CallExpr* m = asMarker(e, "assume")) {
      assume("assumed at line " + std::to_string(lineOf(e->getExprLoc())) + " (CROSSCHECK_ASSUME)");
      for (State& s : states) {
        if (s.flow != Flow::Normal) continue;
        ++cur().speculative;  // unevaluated operand: no contract checks, no call records
        CondResult r = evalCond(m->getArg(0), s);
        --cur().speculative;
        assumeCond(s, r, true);
      }
      return Cost{};
    }
    for (State& s : states)
      if (s.flow == Flow::Normal) eval(e, s);
    return exprCost(e);
  }
  if (const auto* a = dyn_cast<GCCAsmStmt>(st)) {
    for (State& s : states)
      if (s.flow == Flow::Normal)
        for (const Expr* in : a->inputs()) eval(in, s);
    return asmCost(a);
  }
  error(st->getBeginLoc(), std::string("unsupported statement (") + st->getStmtClassName() + ")");
  return Cost{};
}

// ===========================================================================
// Functions.
// ===========================================================================

/// Sets up the analysis of `def` in `fc`: tracked locals, parameter symbols
/// and declared preconditions. Returns the initial state.
State Analyzer::enterFunction(const FunctionDecl* def, FnCtx& fc) {
  // Which locals can be tracked?
  TrackScan ts;
  ts.TraverseStmt(def->getBody());
  auto trackable = [&](const VarDecl* v) {
    QualType t = v->getType();
    return isNumType(t) && !t.isVolatileQualified() &&
           (v->hasLocalStorage() || (isIntType(t) && trackableGlobal(v))) &&
           !ts.escaped.count(v) && ts.total[v] == ts.benign[v];
  };
  // A global referred to through two declarations would be two variables: not tracked.
  std::map<const VarDecl*, int> decls;
  for (const auto& [v, n] : ts.total)
    if (!v->hasLocalStorage()) ++decls[v->getCanonicalDecl()];
  std::string globals;
  for (const auto& [v, n] : ts.total)
    if (trackable(v) && (v->hasLocalStorage() || decls[v->getCanonicalDecl()] == 1)) {
      fc.tracked.insert(v);
      if (!v->hasLocalStorage()) globals += (globals.empty() ? "" : ", ") + v->getNameAsString();
    }
  if (!globals.empty())
    assume("the global or static variables " + globals + " are not modified by interrupts or other "
           "threads while '" + def->getQualifiedNameAsString() + "' runs, nor by functions without an "
           "analysed body or by inline assembly");

  // Parameters and their preconditions.
  State init;
  fc.summary.paramSyms.assign(def->getNumParams(), std::nullopt);
  for (unsigned i = 0; i < def->getNumParams(); ++i) {
    const ParmVarDecl* p = def->getParamDecl(i);
    if (!isNumType(p->getType()) || p->getType().isVolatileQualified()) continue;
    auto [lo, hi] = symbolRange(p->getType(), ctx_);
    SymId id = syms_.fresh(p->getNameAsString().empty() ? "param" : p->getNameAsString(), lo, hi);
    fc.summary.paramSyms[i] = id;
    fc.slotSyms.push_back(id);
    fc.slotParams.push_back(i);
    if (trackable(p) || ts.total[p] == 0) {
      fc.tracked.insert(p);
      init.val[p] = LinExpr::symbol(id);
    }
    const AnnotateAttr* range = nullptr;
    for (const FunctionDecl* r : def->redecls())
      if (i < r->getNumParams() && !range) range = findAnnotation(r->getParamDecl(i), "crosscheck::range");
    if (range) {
      auto rl = annotationArg(range, 0, ctx_), rh = annotationArg(range, 1, ctx_);
      if (!rl || !rh || *rl > *rh) {
        error(p->getLocation(), "CROSSCHECK_RANGE needs two constants lo <= hi");
      } else {
        fc.summary.requires_.push_back(ge(LinExpr::symbol(id), LinExpr::constant(*rl)));
        fc.summary.requires_.push_back(le(LinExpr::symbol(id), LinExpr::constant(*rh)));
      }
    }
  }
  // Integer fields read through pointer parameters: one symbol each (their value at entry),
  // if the function neither writes them nor changes the pointer. That nothing else writes
  // them (aliasing pointers, callees, interrupts) is an assumption.
  {
    struct FieldScan : RecursiveASTVisitor<FieldScan> {
      std::set<std::pair<const ParmVarDecl*, const FieldDecl*>> read, written;
      std::set<const ParmVarDecl*> moved;
      void lhs(const Expr* e) {
        if (auto k = Analyzer::fieldOf(e)) written.insert(*k);
        if (const auto* d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts()))
          if (const auto* p = dyn_cast<ParmVarDecl>(d->getDecl())) moved.insert(p);
      }
      bool VisitBinaryOperator(BinaryOperator* b) {
        if (b->isAssignmentOp()) lhs(b->getLHS());
        return true;
      }
      bool VisitUnaryOperator(UnaryOperator* u) {
        if (u->isIncrementDecrementOp() || u->getOpcode() == UO_AddrOf) lhs(u->getSubExpr());
        return true;
      }
      bool VisitMemberExpr(MemberExpr* m) {
        if (auto k = Analyzer::fieldOf(m)) read.insert(*k);
        return true;
      }
    } fs;
    fs.TraverseStmt(def->getBody());
    std::string names;
    for (const auto& k : fs.read) {
      if (fs.written.count(k) || fs.moved.count(k.first)) continue;
      auto [lo, hi] = symbolRange(k.second->getType(), ctx_);
      std::string name = k.first->getNameAsString() + "->" + k.second->getNameAsString();
      SymId id = syms_.fresh(name, lo, hi);
      fc.summary.fieldSyms[k] = id;
      names += (names.empty() ? "" : ", ") + name;
      if (opts_.inputRange) addInputRange(fc, id, k.second->getType());
    }
    if (!names.empty())
      assume("the fields " + names + " are not modified while '" + def->getQualifiedNameAsString() +
             "' runs (no write through an aliasing pointer, a callee, inline assembly or an interrupt)");
  }
  if (opts_.inputRange) {
    std::string names;
    for (unsigned i = 0; i < def->getNumParams(); ++i) {
      if (!fc.summary.paramSyms[i]) continue;
      bool declared = false;
      for (const FunctionDecl* r : def->redecls())
        if (i < r->getNumParams() && findAnnotation(r->getParamDecl(i), "crosscheck::range")) declared = true;
      if (declared) continue;
      addInputRange(fc, *fc.summary.paramSyms[i], def->getParamDecl(i)->getType());
      names += (names.empty() ? "" : ", ") + def->getParamDecl(i)->getNameAsString();
    }
    for (const auto& [k, id] : fc.summary.fieldSyms)
      names += (names.empty() ? "" : ", ") + k.first->getNameAsString() + "->" + k.second->getNameAsString();
    if (!names.empty())
      assume("inputs without a declared range are in [" + std::to_string(opts_.inputLo) + ", " +
             std::to_string(opts_.inputHi) + "] (signed: [-" + std::to_string(opts_.inputHi) + ", " +
             std::to_string(opts_.inputHi) + "]; option input-range): " + names);
  }
  if (const auto* body = dyn_cast<CompoundStmt>(def->getBody()))
    for (const Stmt* s : body->body()) {
      const CallExpr* m = asMarker(s, "require");
      if (!m) break;
      ++fc.speculative;
      CondResult r = evalCond(m->getArg(0), init);
      --fc.speculative;
      for (const Constraint& c : r.ifTrue) fc.summary.requires_.push_back(c);
    }
  init.facts = fc.summary.requires_;
  init.facts.insert(init.facts.end(), fc.summary.assumedInputs.begin(), fc.summary.assumedInputs.end());
  return init;
}

/// The declared preconditions of `def`, without analysing its body.
const Contract& Analyzer::contractOf(const FunctionDecl* def) {
  const FunctionDecl* key = def->getCanonicalDecl();
  if (auto it = contracts_.find(key); it != contracts_.end()) return it->second;
  stack_.push_back(std::make_unique<FnCtx>());
  FnCtx& fc = cur();
  fc.fn = def;
  fc.queriesAtStart = solverCalls();
  fc.timeoutsAtStart = solverTimeouts();
  fc.speculative = 1;  // nothing is reported from here
  enterFunction(def, fc);
  Contract ct{fc.summary.paramSyms, fc.summary.requires_};
  stack_.pop_back();
  return contracts_.emplace(key, std::move(ct)).first->second;
}

/// Does the body of `def` call `def`? (Such functions are specialised only on the parameters
/// that keep their value in every activation, `passedThrough`:
/// for the others, the facts of a calling context hold for the first activation only.)
bool Analyzer::callsItself(const FunctionDecl* def) {
  const FunctionDecl* key = def->getCanonicalDecl();
  if (auto it = selfRecursive_.find(key); it != selfRecursive_.end()) return it->second;
  struct Scan : RecursiveASTVisitor<Scan> {
    const FunctionDecl* self = nullptr;
    bool found = false;
    bool VisitDeclRefExpr(DeclRefExpr* e) {
      if (const auto* fd = dyn_cast<FunctionDecl>(e->getDecl()))
        if (fd->getCanonicalDecl() == self) found = true;
      return !found;
    }
  } scan;
  scan.self = key;
  scan.TraverseStmt(def->getBody());
  return selfRecursive_[key] = scan.found;
}

bool Analyzer::slimSummary(const CertFunInfo& ci) const {
  if (ci.extraGhosts.empty() || ci.index >= certFuns_.size()) return false;
  const cert::SB& b = certFuns_[ci.index].bound;
  const std::size_t n = ci.ghostVars.size();
  for (std::size_t j = n; j < b.co.size(); ++j)
    if (b.co[j] != 0) return false;
  for (const cert::QT& t : b.q)
    if (t.a != 0 && (t.i >= n || t.j >= n)) return false;
  return true;
}

std::vector<bool> Analyzer::passedThrough(const FunctionDecl* def) {
  const unsigned n = def->getNumParams();
  std::vector<bool> keep(n, true);
  struct Scan : RecursiveASTVisitor<Scan> {
    const FunctionDecl* self = nullptr;
    std::vector<bool>* keep = nullptr;
    int indexOf(const Expr* e) const {
      if (const auto* d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts()))
        if (const auto* p = dyn_cast<ParmVarDecl>(d->getDecl()))
          if (p->getDeclContext() == self) return static_cast<int>(p->getFunctionScopeIndex());
      return -1;
    }
    void written(const Expr* e) {
      if (int i = indexOf(e); i >= 0) (*keep)[static_cast<unsigned>(i)] = false;
    }
    bool VisitBinaryOperator(BinaryOperator* b) {
      if (b->isAssignmentOp()) written(b->getLHS());
      return true;
    }
    bool VisitUnaryOperator(UnaryOperator* u) {
      if (u->isIncrementDecrementOp() || u->getOpcode() == UO_AddrOf) written(u->getSubExpr());
      return true;
    }
    bool VisitCallExpr(CallExpr* c) {
      const FunctionDecl* fd = c->getDirectCallee();
      if (!fd || fd->getCanonicalDecl() != self->getCanonicalDecl()) return true;
      for (unsigned i = 0; i < keep->size(); ++i)
        if (i >= c->getNumArgs() || indexOf(c->getArg(i)) != static_cast<int>(i)) (*keep)[i] = false;
      return true;
    }
  } scan;
  scan.self = def;
  scan.keep = &keep;
  scan.TraverseStmt(def->getBody());
  // a reference parameter could be written through another name: never kept
  for (unsigned i = 0; i < n; ++i)
    if (def->getParamDecl(i)->getType()->isReferenceType()) keep[i] = false;
  return keep;
}

/// Joins into the record of `call` the interval of every integer argument in
/// state `s`. Only done outside speculative walks: the costs computed there
/// are discarded.
void Analyzer::recordCall(const CallExpr* call, const FunctionDecl* fd,
                          const std::vector<LinExpr>& args,
                          const std::vector<const Expr*>& argExprs, State& s) {
  FnCtx& fc = cur();
  if (fc.speculative) return;
  const FunctionDecl* def = nullptr;
  bool contract = libContract(fd) != nullptr;
  if (contract) {
    def = fd;  // a library function: its contract needs the arguments' bounds
  } else {
    if (!fd->hasBody(def) || !def->getBody() || def->isDependentContext()) return;
    if (def->getCanonicalDecl() == fc.fn->getCanonicalDecl()) return;
  }
  // A function that calls itself: every parameter's interval is recorded; `analyzeFunction`
  // keeps only those that hold in every activation (`monotoneContext`).

  Context here(def->getNumParams());
  for (unsigned i = 0; i < def->getNumParams() && i < args.size(); ++i) {
    QualType pt = def->getParamDecl(i)->getType();
    if (!isIntType(pt) || pt.isVolatileQualified() || args[i].poisoned()) continue;
    // The argument must already have the parameter's type, so that its value
    // is the parameter's value (no conversion in between). For a contract, a
    // conversion is allowed when the interval fits the parameter's type.
    bool same = ctx_.hasSameUnqualifiedType(argExprs[i]->getType(), pt);
    if (!same && !contract) continue;
    std::optional<Interval> b = boundsOf(syms_, s.facts, args[i]);
    if (!b) return;  // contradictory facts: this state stands for no execution
    if (!same) {
      auto [plo, phi] = typeRange(pt, ctx_);
      bool fits = b->lo && b->hi && (!plo || *b->lo >= *plo) && (!phi || *b->hi <= *phi) &&
                  isIntType(argExprs[i]->getType());
      if (!fits) continue;
    }
    here[i] = *b;
  }
  CallRecord& rec = fc.calls[call];
  if (!rec.any) {
    rec.callee = def->getCanonicalDecl();
    rec.hull = std::move(here);
    rec.any = true;
    return;
  }
  if (rec.callee != def->getCanonicalDecl() || rec.hull.size() != here.size()) {
    rec.hull.assign(rec.hull.size(), Interval{});
    return;
  }
  for (std::size_t i = 0; i < here.size(); ++i) {
    Interval& h = rec.hull[i];
    h.lo = (h.lo && here[i].lo) ? std::optional<std::int64_t>(std::min(*h.lo, *here[i].lo)) : std::nullopt;
    h.hi = (h.hi && here[i].hi) ? std::optional<std::int64_t>(std::max(*h.hi, *here[i].hi)) : std::nullopt;
  }
}

/// The context in which `def` is analysed for `call`: the recorded argument
/// intervals, or no context when nothing useful is known, when the call was
/// never evaluated, or when `def` already has many specialised analyses.
Context Analyzer::contextFor(const CallExpr* call, const FunctionDecl* def) {
  constexpr unsigned kMaxSpecialisations = 8;
  if (stack_.empty()) return {};
  const FunctionDecl* key = def->getCanonicalDecl();
  auto it = cur().calls.find(call);
  if (it == cur().calls.end() || !it->second.any || it->second.callee != key) return {};
  const Context& hull = it->second.hull;
  if (std::all_of(hull.begin(), hull.end(), [](const Interval& i) { return i.unconstrained(); }))
    return {};
  if (cache_.count({key, hull})) return hull;
  if (specialisations_[key] >= kMaxSpecialisations) return {};
  ++specialisations_[key];
  return hull;
}

const Summary& Analyzer::analyzeFunction(const FunctionDecl* def, const Context& context) {
  SummaryKey key{def->getCanonicalDecl(), context};
  if (auto it = cache_.find(key); it != cache_.end()) return it->second;
  // A function that calls itself, in a context: only the ends that hold in every activation.
  if (quiet_ == 0 && !context.empty() && callsItself(def)) {
    const Context kept = monotoneContext(def, context);
    if (!(kept == context)) {
      const bool none = std::all_of(kept.begin(), kept.end(), [](const Interval& i) { return i.unconstrained(); });
      // the analysis in the context that holds, also filed under the context asked for (the
      // callers find their calls' analyses by it)
      Summary copy = analyzeFunction(def, none ? Context{} : kept);
      return cache_.emplace(std::move(key), std::move(copy)).first->second;
    }
  }

  stack_.push_back(std::make_unique<FnCtx>());
  FnCtx& fc = cur();
  fc.fn = def;
  fc.queriesAtStart = solverCalls();
  fc.timeoutsAtStart = solverTimeouts();
  FunctionReport& rep = fc.summary.report;
  rep.name = def->getQualifiedNameAsString();
  {
    // Linker name, by which binary-level tools (aiT) designate the routine.
    std::unique_ptr<MangleContext> mc(ctx_.createMangleContext());
    GlobalDecl gd = isa<CXXConstructorDecl>(def)  ? GlobalDecl(cast<CXXConstructorDecl>(def), Ctor_Complete)
                    : isa<CXXDestructorDecl>(def) ? GlobalDecl(cast<CXXDestructorDecl>(def), Dtor_Complete)
                                                  : GlobalDecl(def);
    if (mc->shouldMangleDeclName(def)) {
      llvm::raw_string_ostream os(rep.symbol);
      mc->mangleName(gd, os);
    } else {
      rep.symbol = def->getName().str();
    }
  }
  {
    const SourceManager& sm = ctx_.getSourceManager();
    PresumedLoc p = sm.getPresumedLoc(sm.getExpansionLoc(def->getLocation()));
    if (p.isValid()) {
      rep.file = p.getFilename();
      rep.line = p.getLine();
    }
  }

  State init = enterFunction(def, fc);
  {
    // Preconditions over the parameters, as C expressions (ACSL export).
    std::map<SymId, std::string> pname;
    for (unsigned i = 0; i < def->getNumParams() && i < fc.summary.paramSyms.size(); ++i)
      if (fc.summary.paramSyms[i]) pname[*fc.summary.paramSyms[i]] = def->getParamDecl(i)->getNameAsString();
    for (const Constraint& c : fc.summary.requires_) {
      if (c.e.poisoned()) continue;
      RankingResult r;
      std::vector<std::string> ns;
      bool ok = true;
      for (const auto& [id, co] : c.e.terms()) {
        auto it = pname.find(id);
        if (it == pname.end() || it->second.empty()) { ok = false; break; }
        r.weights.push_back(Rational{co, 1});
        ns.push_back(it->second);
      }
      r.offset = Rational{c.e.constantTerm(), 1};
      if (ok) rep.requires_.push_back(potentialString(r, ns) + " <= 0");
    }
  }
  // Calling context: facts on the parameter symbols, proved at the call sites
  // this analysis is used for (for a function that calls itself, only on the parameters
  // that keep their value in every activation, `passedThrough`).
  // For a function that calls itself, these ends hold in every activation (`monotoneContext`
  // kept only those), so the bounds of its recursion may use them too.
  std::vector<Constraint> contextFacts;
  for (std::size_t i = 0; i < context.size() && i < fc.summary.paramSyms.size(); ++i) {
    if (!fc.summary.paramSyms[i]) continue;
    LinExpr p = LinExpr::symbol(*fc.summary.paramSyms[i]);
    if (context[i].lo) contextFacts.push_back(ge(p, LinExpr::constant(*context[i].lo)));
    if (context[i].hi) contextFacts.push_back(le(p, LinExpr::constant(*context[i].hi)));
  }
  init.facts.insert(init.facts.end(), contextFacts.begin(), contextFacts.end());

  // A function that calls itself only in the body of one `while`/`for` loop among the
  // statements of its body, not in a loop nested in it, with no `return` before it: the
  // activations are counted through the visits of the loop's head (`recLoopPaths`).
  if (const auto* cb = dyn_cast_or_null<CompoundStmt>(def->getBody())) {
    const FunctionDecl* key = def->getCanonicalDecl();
    std::function<unsigned(const Stmt*, bool, bool&)> calls = [&](const Stmt* st, bool inLoop, bool& nested) -> unsigned {
      if (!st || isa<LambdaExpr>(st)) return 0;
      unsigned n = 0;
      if (const auto* ce = dyn_cast<CallExpr>(st))
        if (const FunctionDecl* f = ce->getDirectCallee(); f && f->getCanonicalDecl() == key) {
          ++n;
          if (inLoop) nested = true;
        }
      const bool loopHere = isa<WhileStmt, DoStmt, ForStmt, CXXForRangeStmt>(st);
      for (const Stmt* c : st->children()) n += calls(c, inLoop || loopHere, nested);
      return n;
    };
    std::function<bool(const Stmt*)> hasReturn = [&](const Stmt* st) {
      if (!st || isa<LambdaExpr>(st)) return false;
      if (isa<ReturnStmt, GotoStmt, IndirectGotoStmt>(st)) return true;
      for (const Stmt* c : st->children())
        if (hasReturn(c)) return true;
      return false;
    };
    const Stmt* found = nullptr;
    bool ok = true, returnBefore = false;
    for (const Stmt* st : cb->body()) {
      bool nested = false;
      unsigned n = 0;
      if (const auto* w = dyn_cast<WhileStmt>(st)) {
        n = calls(w->getCond(), true, nested) + calls(w->getBody(), false, nested);
      } else if (const auto* f = dyn_cast<ForStmt>(st)) {
        n = calls(f->getInit(), true, nested) + calls(f->getCond(), true, nested) +
            calls(f->getInc(), true, nested) + calls(f->getBody(), false, nested);
      } else {
        n = calls(st, false, nested);
        if (n) ok = false;
      }
      if (n) {
        if (found || nested || returnBefore) ok = false;
        found = st;
      }
      if (!found && hasReturn(st)) returnBefore = true;
    }
    if (ok && found) fc.recLoop = found;
  }

  // Pointers moved in steps of a parameter `es`: followed as counts when `es` is at least 1
  // and bounded at the entry (it is never written).
  if ((fc.family = strideFamily(def, ctx_))) {
    const VarDecl* es = fc.family->stride;
    auto it = init.val.find(es);
    if (it != init.val.end() && !it->second.poisoned() &&
        entails(syms_, init.facts, ge(it->second, LinExpr::constant(1))))
      if (std::optional<Interval> b = boundsOf(syms_, init.facts, it->second); b && b->hi && *b->hi >= 1) {
        fc.familyOn = true;
        fc.strideMax = *b->hi;
      }
    if (std::getenv("CROSSCHECK_STRIDE_DEBUG")) {
      std::string m;
      for (const VarDecl* v : fc.family->members) m += " " + v->getNameAsString();
      std::fprintf(stderr, "stride %s: %s by %s,%s used\n", def->getNameAsString().c_str(), m.c_str(),
                   es->getNameAsString().c_str(), fc.familyOn ? "" : " not");
    }
  } else if (std::getenv("CROSSCHECK_STRIDE_DEBUG")) {
    std::fprintf(stderr, "stride %s: none\n", def->getNameAsString().c_str());
  }

  // Walk the body.
  Cost cost{};
  std::vector<State> states{init};
  if (const auto* ctor = dyn_cast<CXXConstructorDecl>(def))
    for (const CXXCtorInitializer* ci : ctor->inits()) {
      eval(ci->getInit(), states.front());
      cost = seq(cost, seq(exprCost(ci->getInit()), unit(w_.assign)));
    }
  if (const auto* dtor = dyn_cast<CXXDestructorDecl>(def); dtor && !dtor->getParent()->hasTrivialDestructor()) {
    for (const FieldDecl* f : dtor->getParent()->fields())
      if (f->getType().isDestructedType() != QualType::DK_none)
        error(def->getLocation(), "destructor of a class with non-trivially destructible members");
  }
  cost = flat(seq(cost, exec(def->getBody(), states)));

  // The function checked by `monotoneContext`: does each parameter only shrink (grow) along
  // the calls of itself? (the value passed, under the facts at the call, against the value at
  // the entry)
  if (monoTarget_ && def->getCanonicalDecl() == monoTarget_ && quiet_ > 0) {
    monotone_.assign(def->getNumParams(), {!fc.familyBroken, !fc.familyBroken});
    for (std::size_t j = 0; j < fc.slotParams.size() && j < fc.slotSyms.size(); ++j) {
      const LinExpr p = LinExpr::symbol(fc.slotSyms[j]);
      auto& [down, up] = monotone_[fc.slotParams[j]];
      for (const RecSite& site : fc.recSites) {
        if (j >= site.args.size() || site.args[j].poisoned()) { down = up = false; break; }
        down = down && entails(syms_, site.premises, le(site.args[j], p));
        up = up && entails(syms_, site.premises, ge(site.args[j], p));
      }
    }
    // parameters without a slot: nothing known
    std::vector<bool> slotted(def->getNumParams(), false);
    for (unsigned i : fc.slotParams) slotted[i] = true;
    for (unsigned i = 0; i < def->getNumParams(); ++i)
      if (!slotted[i]) monotone_[i] = {false, false};
  }

  // Recursion.
  Sat total = cost.units;
  if (!(cost.rec == Sat::of(0))) {
    std::vector<std::string> names;
    std::vector<LinExpr> entry;
    for (std::size_t j = 0; j < fc.slotSyms.size(); ++j) {
      entry.push_back(LinExpr::symbol(fc.slotSyms[j]));
      names.push_back(def->getParamDecl(fc.slotParams[j])->getNameAsString());
    }
    // (a) depth potential: nodes <= 1 + b + ... + b^D.
    RankingProblem depth;
    depth.slots = entry.size();
    depth.entry = entry;
    depth.entryFacts = fc.summary.requires_;
    depth.entryFacts.insert(depth.entryFacts.end(), contextFacts.begin(), contextFacts.end());
    for (const RecSite& site : fc.recSites)
      depth.steps.push_back(RankingProblem::Step{entry, site.args, site.premises});
    std::optional<RankingResult> d = synthesizeRanking(syms_, depth);
    // (b) size potential: U(x) >= 1 + sum U(children), path by path.
    std::optional<RankingResult> u;
    if (!fc.recImprecise) {
      SizeProblem size;
      size.slots = entry.size();
      size.entry = entry;
      size.entryFacts = fc.summary.requires_;
      size.entryFacts.insert(size.entryFacts.end(), contextFacts.begin(), contextFacts.end());
      for (const State& s : states)
        size.paths.push_back(SizeProblem::Path{entry, s.selfCalls, s.facts});
      u = synthesizeSizePotential(syms_, size);
    } else if (fc.recLoopPaths && !fc.recLoopBad && d) {
      // the visits of the loop's head: at least one per activation (a finite number: the
      // depth of recursion is bounded, `d`, and the loop too, or the function has an error)
      SizeProblem size;
      size.slots = entry.size();
      size.entry = entry;
      size.entryFacts = fc.summary.requires_;
      size.entryFacts.insert(size.entryFacts.end(), contextFacts.begin(), contextFacts.end());
      size.paths = *fc.recLoopPaths;
      u = synthesizeSizePotential(syms_, size);
    }
    if (std::getenv("CROSSCHECK_CTX_DEBUG"))
      std::fprintf(stderr, "recursion %s: loop %s, paths %zu%s, depth %s, size %s\n", rep.name.c_str(),
                   fc.recLoop ? "yes" : "no", fc.recLoopPaths ? fc.recLoopPaths->size() : 0,
                   fc.recLoopBad ? " (inexact)" : "", d ? std::to_string(d->bound).c_str() : "-",
                   u ? std::to_string(u->bound).c_str() : "-");
    Sat byDepth = d ? treeNodes(cost.rec, Sat::of(d->bound)) : Sat::infinite();
    Sat bySize = u ? Sat::of(u->bound) : Sat::infinite();
    Sat nodes = byDepth;
    bool useSize = !bySize.inf && (byDepth.inf || bySize.v < byDepth.v);
    if (useSize) nodes = bySize;
    if (nodes.inf) {
      error(def->getLocation(),
            "cannot bound the recursion of '" + rep.name +
                "'; give its integer parameters CROSSCHECK_RANGE / CROSSCHECK_REQUIRE "
                "preconditions under which an affine potential decreases at every call",
            "", true);  // answered by a certificate with potentials (a summary of its own)
    } else {
      RecursionReport rr;
      rr.activations = nodes.v;
      rr.branching = cost.rec.inf ? 0 : cost.rec.v;
      if (d) rr.depth = d->bound;
      rr.potential = useSize ? "size potential " + potentialString(*u, names)
                             : "depth potential " + potentialString(*d, names);
      rep.recursion = rr;
    }
    total = nodes * cost.units;
  }
  // Option `symbolic`: potentials for every loop, no numeric bound, no other error.
  const bool symbolicOnly = total.inf && fc.summary.ok && fc.symbolicLoops;
  if (total.inf && fc.summary.ok && !symbolicOnly)
    error(def->getLocation(), "the cost bound of '" + rep.name + "' is not finite");
  fc.summary.symbolic = symbolicOnly;
  rep.symbolic = symbolicOnly;

  if (!fc.summary.requires_.empty())
    assume("preconditions of '" + rep.name + "' hold at its external call sites");
  // Arrays (certificates with potentials): the properties of `CROSSCHECK_FORALL`, and that the
  // arrays read through parameters pointing to `const` integers keep their contents while it runs.
  if (const auto* cb = dyn_cast_or_null<CompoundStmt>(def->getBody()))
    for (const Stmt* st : cb->body()) {
      if (asMarker(st, "require")) continue;
      if (!asMarker(st, "forall")) break;
      assume("the property of the arrays of '" + rep.name + "' at line " +
             std::to_string(ctx_.getSourceManager().getExpansionLineNumber(st->getBeginLoc())) + " holds");
    }

  fc.summary.wcet = total;
  rep.bounded = !total.inf && fc.summary.ok;
  rep.wcet = total.inf ? 0 : total.v;
  for (const auto& [stmt, lr] : fc.loops) rep.loops.push_back(lr);
  std::sort(rep.loops.begin(), rep.loops.end(),
            [](const LoopReport& a, const LoopReport& b) { return a.line < b.line; });
  rep.assumptions = fc.summary.assumptions;
  rep.ok = fc.summary.ok && !symbolicOnly;
  if (opts_.certificates && context.empty()) {
    if ((!rep.ok || !rep.bounded) && !symbolicOnly) {
      rep.certificate = "no certificate: the function is not bounded";
    } else {
      std::string reason, summary;
      cert::SB cb;
      std::optional<std::uint64_t> numeric;
      cert::CertStats& cs = cert::certStats();
      const cert::CertStats atStart = cs;
      // The generator's budget for this function (work done meanwhile for other functions,
      // analysed for its calls, counts towards it too).
      const std::uint64_t outerLimit = cs.limit;
      const bool outerSpent = cs.spent;
      if (opts_.certBudget) {
        const std::uint64_t mine = atStart.work + opts_.certBudget;
        cs.limit = outerLimit ? std::min(outerLimit, mine) : mine;
      }
      cs.spent = false;
      const bool made = certificate(def, reason, cb, numeric, summary);
      rep.certWork = cs.work - atStart.work;
      rep.certQueries = cs.queries - atStart.queries;
      rep.certBudgetSpent = cs.spent;
      cs.limit = outerLimit;
      cs.spent = outerSpent || cs.spent;
      if (!made && rep.certBudgetSpent) reason = "certificate search budget spent (" + reason + ")";
      if (made) {
        rep.certificate = "emitted";
        rep.certificateBound = numeric;
        rep.certificateSummary = summary;
      } else {
        rep.certificate = "no certificate: " + reason;
      }
    }
    // Without an ordinary certificate, the program for a certificate with potentials.
    // Also when its source cannot be written for the ordinary program (a disequality loop),
    // when that program has loop forms that the search for potentials does not read, and when a loop's
    // potential is logarithmic (a linear one stands for it there).
    if (!opts_.potCertificatesPath.empty() &&
        (rep.certificate != "emitted" || !certFuns_.back().source ||
         (certFuns_.back().body && !cert::potReadable(*certFuns_.back().body)))) {
      std::string reason, summary;
      cert::SB cb;
      std::optional<std::uint64_t> numeric;
      cert::CertStats& cs = cert::certStats();
      const std::uint64_t outerLimit = cs.limit;
      const bool outerSpent = cs.spent;
      if (opts_.certBudget) {
        const std::uint64_t mine = cs.work + opts_.certBudget;
        cs.limit = outerLimit ? std::min(outerLimit, mine) : mine;
      }
      cs.spent = false;
      if (!certificate(def, reason, cb, numeric, summary, true))
        rep.potCertificate = "no certificate with potentials: " + (cs.spent ? "budget spent (" + reason + ")" : reason);
      cs.limit = outerLimit;
      cs.spent = outerSpent || cs.spent;
    }
  }

  rep.solverWork = solverCalls() - fc.queriesAtStart;
  rep.solverTimeouts = solverTimeouts() - fc.timeoutsAtStart;
  fc.summary.potentials =
      std::make_shared<const std::map<const Stmt*, LoopPotential>>(fc.potentials);
  fc.summary.tracked = fc.tracked;
  fc.summary.callKeys = fc.callKeys;
  Summary done = std::move(fc.summary);
  stack_.pop_back();
  if (quiet_ > 0) {  // a silent analysis: kept apart, never reused
    quietStore_.push_back(std::move(done));
    return quietStore_.back();
  }
  return cache_.emplace(std::move(key), std::move(done)).first->second;
}

Context Analyzer::monotoneContext(const FunctionDecl* def, const Context& context) {
  const std::vector<bool> fixed = passedThrough(def);
  bool check = false;
  for (std::size_t i = 0; i < context.size(); ++i)
    if (!context[i].unconstrained() && !(i < fixed.size() && fixed[i])) check = true;
  if (!check) return context;  // only parameters passed through unchanged
  const FunctionDecl* before = monoTarget_;
  monoTarget_ = def->getCanonicalDecl();
  monotone_.clear();
  // the silent analysis must leave no trace: the count of analyses in context per function
  // (`contextFor`, at most 8) is restored afterwards
  const auto specialisationsBefore = specialisations_;
  ++quiet_;
  analyzeFunction(def, context);
  --quiet_;
  specialisations_ = specialisationsBefore;
  monoTarget_ = before;
  if (quiet_ == 0) quietStore_.clear();
  Context kept = context;
  for (std::size_t i = 0; i < kept.size(); ++i) {
    if (i < fixed.size() && fixed[i]) continue;
    const bool down = i < monotone_.size() && monotone_[i].first;
    const bool up = i < monotone_.size() && monotone_[i].second;
    if (!down) kept[i].hi.reset();
    if (!up) kept[i].lo.reset();
  }
  if (std::getenv("CROSSCHECK_CTX_DEBUG")) {
    std::string a, b;
    auto show = [](const Interval& v) {
      return "[" + (v.lo ? std::to_string(*v.lo) : std::string("-")) + "," + (v.hi ? std::to_string(*v.hi) : std::string("-")) + "]";
    };
    for (const Interval& v : context) a += show(v);
    for (const Interval& v : kept) b += show(v);
    std::fprintf(stderr, "monotone %s: %s -> %s\n", def->getNameAsString().c_str(), a.c_str(), b.c_str());
  }
  return kept;
}

// ===========================================================================
// Certificates (docs/certificate-format.md).
//
// A function is lowered to the program of a certificate (the Lean type
// `Checker.ACmd`): tracked signed integer variables become the variables
// x_0, x_1, ...; assignments with an affine right-hand side are assignments,
// other assignments are unknown values; statements that do not write a
// tracked variable cost their weight and nothing else (an unknown value given
// to a variable that no assertion mentions). Assertions are computed forwards
// (strongest postconditions, Fourier-Motzkin elimination); every step is
// justified by Farkas multipliers. Loops use the potential the analysis found.
// Nothing here is trusted: the Lean checker validates the result.
// ===========================================================================

struct Analyzer::CertCtx {
  /// Lowering the last statement of the body of a case of a loop with cases: an `if` there
  /// keeps its branches apart (each an end of the case, Lean `checkEnd`) instead of joining
  /// their postconditions.
  bool endTail = false;
  /// A loop with cases whose entry cases have no common bound: the forms of its cases, so that
  /// `certLoop` lowers it once per case of its entry (`if_0 (form <= 0) L else L`, then the
  /// next form), each copy with the bound of the cases it can start in.
  std::vector<cert::PExp> caseEntryForms;
  std::size_t caseEntryDepth = 0;  ///< the forms already split on, around the loop being lowered
  std::map<const VarDecl*, std::size_t> var;
  std::vector<std::string> names;
  std::size_t choice = 0;  ///< the variable of nondeterministic tests
  std::size_t dummy = 1;   ///< a variable that no assertion mentions (costs only)
  std::size_t depth = 0;   ///< loop nesting: index of the logical variable
  /// Loops enclosing the code being lowered (the names of the flags of early exits).
  /// Equal to `depth - depthBase` except inside a loop with size facts, whose logical
  /// variables come after its own.
  std::size_t loopNest = 0;
  /// Second attempt at a function whose certificate failed: loops are certified with
  /// their size facts (constant entry bound) whenever they can be, also instead of an
  /// entry bound in the parameters, so that the code after them may use the facts.
  bool preferSize = false;
  /// Second attempt, a loop lowered again with more candidate invariants after its
  /// potential was not shown positive (1; `certLoopCore`).
  /// The loops inside it are lowered with the usual candidates only (`tiered`).
  int tierMode = 0;
  /// The test of a `do` loop whose body leaves it by `break` or `return` (no `continue`):
  /// the loop is lowered as `for (;;) { body; if (!test) break; }` (read once by
  /// `certLoopCore`).
  const Expr* doTest = nullptr;
  /// A loop whose first iteration was just lowered (a `do` loop, or a `for (;;)` left by an
  /// `if (c) break;` at its end, `minic::breakAtEndLoop`): the statement now stands for its
  /// `while` part (Lean `MiniC` `doLoop`: `body; while (cs) body`), of test `cond` and body
  /// `body`, at loop depth `nest` (the first copy is lowered one deeper, as the exporter
  /// numbers the flags of the loop's body).
  struct Peeled {
    const Stmt* loop = nullptr;
    const Expr* cond = nullptr;
    const Stmt* body = nullptr;
    std::size_t nest = 0;
  };
  std::optional<Peeled> peeled;
  /// The weight of the test of a loop, when it is not that of its `cond` (a `for (;;)` peeled
  /// as a `do` loop: the test of its last `if`).
  std::map<const Stmt*, std::uint64_t> testWeight;
  bool tiered = false;
  /// While a loop test `v-- > c` / `--v >= c` is lowered: that increment or decrement
  /// reads as `v` (its update is placed around the test by `certLoop`).
  const UnaryOperator* incAsVar = nullptr;
  /// Set by `certLoopCore` when the test has a disequality `a != 0` whose sign the loop's
  /// precondition does not give: `certLoop` then lowers `if (a >= 0) loop else loop`.
  std::optional<cert::PExp> neUnsigned;
  int neSplits = 0;  ///< loops being lowered once per sign (bounded nesting)
  int testSplits = 0;  ///< loops being lowered once per side of a part of their test
  /// The next loop lowered (`certLoopCore`) takes a disequality without a sign as a
  /// `whileNeD` loop (the body once per sign of the difference).
  bool neDMode = false;
  /// The next loop lowered (`certLoopCore`) takes a test `a || b` as a `whileOr` loop (the
  /// body once given `a`, once given `b`).
  bool orMode = false;
  /// The next loop lowered (`certLoopCore`) has a potential per case (`whileCase`) and starts
  /// in the case `c <= 0` (true) or `c >= 1` (false), set by `certLoop`.
  std::optional<bool> pwStart;
  std::size_t depthBase = 0;  ///< `depth` outside every loop (the number of parameters' variables)
  int inDead = 0;          ///< lowering code that is not reached (inside a dead node)
  /// The potential mode (`pot-certificates`, functions without an ordinary certificate):
  /// loops lowered with their invariant only, as `while`/`whileAnd`, without a potential
  /// or a bound (core/PotSynth finds the potentials); not a certificate for `check`.
  bool potMode = false;
  /// A function of a recursive group lowered in the potential mode (Lean `recGroupOk`): a call
  /// of a function of the group (canonical declaration in `recGroup`) is a call of its summary
  /// (a placeholder number, renumbered once the summaries of the file are known), which may
  /// write `recMods`. After the call every own variable of the function lowered gets any value,
  /// as in the mini-C source (C keeps them; mini-C has one variable per local for all
  /// activations).
  const std::map<const FunctionDecl*, RecMember>* recGroup = nullptr;
  const FunctionDecl* recSelfDef = nullptr;  ///< the function lowered (the context of its locals)
  std::vector<std::size_t> recMods;
  std::size_t gammas = 0;  ///< logical variables 0..gammas-1 are the parameters' values
  /// Inner loops may take an entry bound in the logical variables of enclosing loops
  /// (their potentials before the body), for amortised bounds (Lean `triOk`).
  bool ghostSym = true;
  /// Fields read through pointer parameters of the function being certified (variables
  /// that the program never assigns: their value at entry).
  std::map<std::pair<const ParmVarDecl*, const FieldDecl*>, std::size_t> fieldVar;
  /// The largest value of each of them that the precondition allows (if any): a symbolic
  /// bound is used only if it is no looser than a constant one there.
  std::vector<std::optional<std::uint64_t>> gammaHi;
  /// The value of `k + kl.gamma` at gammaHi, if every gamma it uses is bounded.
  std::optional<std::int64_t> atHi(std::int64_t k, const std::vector<std::uint64_t>& kl) const {
    std::int64_t v = k;
    for (std::size_t g = 0; g < kl.size(); ++g) {
      if (!kl[g]) continue;
      if (g >= gammaHi.size() || !gammaHi[g]) return std::nullopt;
      v += static_cast<std::int64_t>(kl[g] * *gammaHi[g]);
    }
    return v;
  }
  /// The function whose code is being lowered (the analysed one, or an inlined callee).
  const std::map<const Stmt*, LoopPotential>* potentials = nullptr;
  /// Calls whose callee's code was copied into the lowering (inlined).
  std::size_t inlinedCalls = 0;
  /// The potential of one case of a loop split on its entry (`LoopPotential::caseT`).
  std::map<const Stmt*, const LoopPotential*> potOverride;
  const LoopPotential* potFor(const Stmt* loop) const {
    if (auto o = potOverride.find(loop); o != potOverride.end()) return o->second;
    auto p = potentials->find(loop);
    return p == potentials->end() ? nullptr : &p->second;
  }
  const std::map<const CallExpr*, SummaryKey>* callKeys = nullptr;
  std::set<const FunctionDecl*> inlining;
  std::string prefix;      ///< for the names of inlined variables
  std::set<const VarDecl*> relevant;  ///< variables that can influence control
  unsigned line = 0;       ///< line of the statement being lowered (for messages)
  /// Enclosing loops and switches of the code being lowered (innermost last). A loop
  /// has flags for `break` and `continue` (index, or npos if it has none).
  struct Exit {
    bool loop = false;
    std::size_t brk = static_cast<std::size_t>(-1), cnt = static_cast<std::size_t>(-1);
  };
  std::vector<Exit> exits;
  /// Constraints the enclosing loops need at the end of their bodies: tried as extra
  /// candidates when two branches are joined.
  std::vector<cert::Assn> hints;
  std::size_t ret = static_cast<std::size_t>(-1);  ///< flag of `return` inside loops/switches
  static constexpr std::size_t none = static_cast<std::size_t>(-1);
  std::size_t freshVar(const std::string& name) {
    names.push_back(name);
    return names.size() - 1;
  }
  /// The arrays of the function (potential mode): its cells, created as reads need them, and the
  /// properties of `CROSSCHECK_FORALL` (Lean `ACtx`).
  cert::ArraysC arrays;
  /// The variable of the cell `arr[idx]`, created if needed.
  std::size_t cellFor(std::size_t arr, const cert::PExp& idx) {
    for (const cert::CellC& c : arrays.cells)
      if (c.arr == arr && c.idx.sv == idx.sv && c.idx.c == idx.c) return c.code;
    const std::string an = arr < arrays.names.size() ? arrays.names[arr] : "array" + std::to_string(arr);
    const std::size_t v = freshVar(prefix + an + "[" + cert::linString(cert::Lin{idx.sv, {}, idx.c}, names) + "]");
    arrays.cells.push_back(cert::CellC{v, arr, idx});
    return v;
  }
  /// Flag variables of early exits, by name (`?break<depth>`, `?continue<depth>`,
  /// `?return`, with the prefix of an inlined callee): one variable per name, also when a
  /// loop is lowered several times (a statement list copied into both branches of a
  /// conditional, a retry with another potential) and for loops of the same depth that
  /// follow each other (each loop clears its flags before it starts). The mini-C exporter
  /// finds them by these names.
  std::map<std::string, std::size_t> flagIdx;
  std::size_t flagVar(const std::string& name) {
    auto it = flagIdx.find(name);
    if (it != flagIdx.end()) return it->second;
    return flagIdx[name] = freshVar(name);
  }
  std::string fail;
  std::map<const Expr*, std::size_t> oldVar;  ///< scratch variable of `x = x / c`, by operand
  std::vector<std::size_t> oldOrder;          ///< these variables, in order of creation
  std::size_t temp() const { return names.size(); }  ///< scratch variable for eliminations
  /// Variables of unsigned type, with their width in bits.
  std::map<std::size_t, unsigned> uwidth;
  /// Those of a type narrower than `int` (signed ones too, with their width in `uwidth`: a store reduces
  /// the value modulo 2^width), with the limits of the type (Lean `StoreTy.within`).
  std::map<std::size_t, std::pair<std::int64_t, std::int64_t>> narrow;
  void noteType(std::size_t x, QualType t, const ASTContext& ctx) {
    if (auto r = minic::narrowRange(t, ctx)) narrow[x] = *r, uwidth[x] = ctx.getIntWidth(t);
    else if (t->isUnsignedIntegerType()) uwidth[x] = ctx.getIntWidth(t);
  }
  /// Globals and static locals: one variable of the program certificate each, shared
  /// by every function (so that a callee's writes are in its `mods`, and the frame rule
  /// drops the caller's facts about them).
  std::map<const VarDecl*, std::size_t> globalVar;
  void addVar(const VarDecl* v) {
    if (var.count(v) || !relevant.count(v)) return;
    if (!v->hasLocalStorage()) {
      const VarDecl* key = v->getCanonicalDecl();
      if (auto it = globalVar.find(key); it != globalVar.end()) {
        var[v] = it->second;
        return;
      }
      globalVar[key] = names.size();
      var[v] = names.size();
      QualType t = v->getType();
      noteType(names.size(), t, v->getASTContext());
      names.push_back(v->getQualifiedNameAsString());
      return;
    }
    var[v] = names.size();
    QualType t = v->getType();
    noteType(names.size(), t, v->getASTContext());
    names.push_back(prefix + v->getNameAsString());
  }
  bool failed(const std::string& why) {
    if (fail.empty()) fail = why + (line ? " (line " + std::to_string(line) + ")" : "");
    return false;
  }
};

namespace {
/// The proofs of a loop's entry assertion. Inside a dead node nothing is checked (the
/// checker reads its command only for `nf` and `writes`), and its precondition, though
/// contradictory, need not prove the assertion term by term: placeholders then.
std::optional<std::vector<cert::Farkas>> entryProofs(const Analyzer::CertCtx& cc, const cert::Assn& entry,
                                                     const cert::Assn& goals) {
  if (auto p = cert::farkasAll(entry, goals)) return p;
  if (cc.inDead) return std::vector<cert::Farkas>(goals.size());
  return std::nullopt;
}
}  // namespace

struct Analyzer::CertPiece {
  cert::NodeP node;
  cert::Assn post;
  cert::SB bound;
};

namespace {
Analyzer::CertPiece seqPiece(const Analyzer::CertPiece& a, const Analyzer::CertPiece& b) {
  cert::Node n;
  n.kind = cert::Node::Seq;
  n.c1 = a.node;
  n.mid = a.post;
  n.b1 = a.bound;
  n.b2 = b.bound;
  n.c2 = b.node;
  return Analyzer::CertPiece{std::make_shared<const cert::Node>(std::move(n)), b.post, a.bound + b.bound};
}
}  // namespace

namespace {

using cert::Assn;
using cert::Farkas;
using cert::Lin;
using cert::Node;
using cert::NodeP;
using cert::PExp;
using cert::Vec;

NodeP mk(Node n) { return std::make_shared<const Node>(std::move(n)); }

std::vector<Farkas> identityCerts(const Assn& a) {
  std::vector<Farkas> out;
  for (std::size_t i = 0; i < a.size(); ++i) {
    Farkas f;
    f.lam.assign(a.size(), 0);
    f.lam[i] = 1;
    out.push_back(f);
  }
  return out;
}

/// `weaken`: c is checked from P' to Q'; the surrounding triple is (outer, B, Q).
NodeP weaken(Assn pPrime, std::vector<Farkas> preCerts, cert::SB bound, Assn qPrime,
             std::vector<Farkas> postCerts, NodeP c) {
  Node n;
  n.kind = Node::Weaken;
  n.pre = std::move(pPrime);
  n.preCerts = std::move(preCerts);
  n.bound = bound;
  n.post = std::move(qPrime);
  n.postCerts = std::move(postCerts);
  n.c1 = std::move(c);
  return mk(std::move(n));
}

/// A node checked from `pre` whose precondition is contradictory. `inner` is the code
/// that is not reached (the checker does not look at it; the validation against the
/// mini-C source does), `skip` if not given.
std::optional<NodeP> deadNode(const Assn& pre, NodeP inner = nullptr) {
  std::optional<Farkas> f = cert::farkas(pre, Lin{{}, {}, 1});
  if (!f) return std::nullopt;
  Node n;
  n.kind = Node::Dead;
  n.deadCert = *f;
  n.c1 = inner ? std::move(inner) : mk(Node{});
  return mk(std::move(n));
}

bool signedInt(QualType t) {
  return !t.isNull() && t->isIntegerType() && t->isSignedIntegerType() && !t->isBooleanType();
}

/// Integer variables of the certificates: signed or unsigned, not bool or enum.
bool certInt(QualType t) {
  return !t.isNull() && t->isIntegerType() && !t->isBooleanType() && !t->isEnumeralType();
}

/// A variable of a certificate: an integer, or a pointer followed as its address (`isPtrType`).
bool certNum(QualType t) { return certInt(t) || isPtrType(t); }

/// Updates lowered before the expression being lowered (`minic::movableUpdates`): no longer writes
/// of it. One set per thread; `minic::MovedScope` adds and removes them.
thread_local minic::Updates movedNow;

struct Scan : RecursiveASTVisitor<Scan> {
  const std::map<const VarDecl*, std::size_t>* vars = nullptr;
  bool writes = false, calls = false, jumps = false, markers = false;
  const VarDecl* target(const Expr* e) {
    if (const auto* d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts()))
      if (const auto* v = dyn_cast<VarDecl>(d->getDecl()))
        if (vars->count(v)) return v;
    return nullptr;
  }
  bool VisitBinaryOperator(BinaryOperator* e) {
    if (e->isAssignmentOp() && target(e->getLHS())) writes = true;
    return true;
  }
  bool VisitUnaryOperator(UnaryOperator* e) {
    if (e->isIncrementDecrementOp() && !movedNow.count(e) && target(e->getSubExpr())) writes = true;
    return true;
  }
  bool TraverseBinaryOperator(BinaryOperator* b) {  // (a moved assignment has run, with its calls)
    return movedNow.count(b) ? true : RecursiveASTVisitor::TraverseBinaryOperator(b);
  }
  bool TraverseCompoundAssignOperator(CompoundAssignOperator* b) {
    return movedNow.count(b) ? true : RecursiveASTVisitor::TraverseCompoundAssignOperator(b);
  }
  bool VisitCallExpr(CallExpr*) { calls = true; return true; }
  bool VisitCXXConstructExpr(CXXConstructExpr* e) {
    if (e->getConstructor() && !e->getConstructor()->isTrivial()) calls = true;
    return true;
  }
  bool VisitBreakStmt(BreakStmt*) { jumps = true; return true; }
  bool VisitContinueStmt(ContinueStmt*) { jumps = true; return true; }
  bool VisitReturnStmt(ReturnStmt*) { jumps = true; return true; }
  bool VisitGotoStmt(GotoStmt*) { jumps = true; return true; }
  bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* e) {
    // Unevaluated: annotation markers live here.
    if (e->getKind() == UETT_SizeOf && e->isArgumentType() == false) markers = true;
    return true;
  }
};

Scan scanOf(const Stmt* s, const std::map<const VarDecl*, std::size_t>& vars) {
  Scan sc;
  sc.vars = &vars;
  if (s) sc.TraverseStmt(const_cast<Stmt*>(s));
  return sc;
}

/// The tracked variable that `v++`/`v--` updates, if any.
std::optional<std::size_t> incVar(const UnaryOperator* u, const std::map<const VarDecl*, std::size_t>& vars) {
  const auto* dr = u ? dyn_cast<DeclRefExpr>(u->getSubExpr()->IgnoreParenImpCasts()) : nullptr;
  const auto* v = dr ? dyn_cast<VarDecl>(dr->getDecl()) : nullptr;
  auto it = v ? vars.find(v) : vars.end();
  if (it == vars.end()) return std::nullopt;
  return it->second;
}

std::vector<const Stmt*> flatten(const Stmt* s) {
  std::vector<const Stmt*> out;
  if (!s) return out;
  if (const auto* cs = dyn_cast<CompoundStmt>(s)) out.assign(cs->body_begin(), cs->body_end());
  else out.push_back(s);
  return out;
}

/// Does a statement contain a loop?
struct LoopScan : RecursiveASTVisitor<LoopScan> {
  bool found = false;
  bool VisitForStmt(ForStmt*) { found = true; return false; }
  bool VisitWhileStmt(WhileStmt*) { found = true; return false; }
  bool VisitDoStmt(DoStmt*) { found = true; return false; }
  bool TraverseLambdaExpr(LambdaExpr*) { return true; }
};

struct ReturnScan : RecursiveASTVisitor<ReturnScan> {
  bool found = false;
  bool VisitReturnStmt(ReturnStmt*) { found = true; return false; }
  bool TraverseLambdaExpr(LambdaExpr*) { return true; }
};
bool hasReturn(const Stmt* s) {
  ReturnScan r;
  r.TraverseStmt(const_cast<Stmt*>(s));
  return r.found;
}

/// `break` / `continue` of the construct being lowered: not inside a nested loop (nor,
/// for `break`, inside a nested switch).
struct JumpScan {
  bool brk = false, cnt = false;
  void run(const Stmt* s, bool inLoop, bool inSwitch) {
    if (!s) return;
    if (isa<BreakStmt>(s)) { if (!inLoop && !inSwitch) brk = true; return; }
    if (isa<ContinueStmt>(s)) { if (!inLoop) cnt = true; return; }
    if (isa<LambdaExpr>(s)) return;
    bool loop = isa<ForStmt>(s) || isa<WhileStmt>(s) || isa<DoStmt>(s) || isa<CXXForRangeStmt>(s);
    bool sw = isa<SwitchStmt>(s);
    for (const Stmt* c : s->children()) run(c, inLoop || loop, inSwitch || sw);
  }
};
JumpScan jumpsOf(const Stmt* s) {
  JumpScan j;
  if (s) for (const Stmt* c : s->children()) j.run(c, false, false);
  if (s && (isa<BreakStmt>(s) || isa<ContinueStmt>(s))) j.run(s, false, false);
  return j;
}
/// Does `s` leave the list it is in (return, or break / continue of the current construct)?
bool endsList(const Stmt* s) {
  // Loops and switches handle their own jumps (flags); they never end the list.
  if (isa<ForStmt>(s) || isa<WhileStmt>(s) || isa<DoStmt>(s) || isa<SwitchStmt>(s) ||
      isa<CXXForRangeStmt>(s))
    return false;
  if (hasReturn(s)) return true;
  JumpScan j = jumpsOf(s);
  return j.brk || j.cnt;
}


bool addChecked(std::int64_t a, std::int64_t b, std::int64_t& r) { return !__builtin_add_overflow(a, b, &r); }
bool mulChecked(std::int64_t a, std::int64_t b, std::int64_t& r) { return !__builtin_mul_overflow(a, b, &r); }

std::optional<PExp> addP(const PExp& a, const PExp& b, std::int64_t kb) {
  PExp r;
  r.sv.assign(std::max(a.sv.size(), b.sv.size()), 0);
  for (std::size_t i = 0; i < r.sv.size(); ++i) {
    std::int64_t x = i < a.sv.size() ? a.sv[i] : 0, y = i < b.sv.size() ? b.sv[i] : 0, t;
    if (!mulChecked(kb, y, t) || !addChecked(x, t, r.sv[i])) return std::nullopt;
  }
  std::int64_t t;
  if (!mulChecked(kb, b.c, t) || !addChecked(a.c, t, r.c)) return std::nullopt;
  return r;
}

std::optional<PExp> scaleP(const PExp& a, std::int64_t k) {
  PExp r;
  for (std::int64_t c : a.sv) {
    std::int64_t t;
    if (!mulChecked(k, c, t)) return std::nullopt;
    r.sv.push_back(t);
  }
  if (!mulChecked(k, a.c, r.c)) return std::nullopt;
  return r;
}

void trimP(PExp& p) {
  while (!p.sv.empty() && p.sv.back() == 0) p.sv.pop_back();
}

/// Strongest postcondition of `x := a` (exact over the rationals).
Assn spAssign(const Assn& pre0, std::size_t x, const PExp& a, std::size_t temp) {
  // the cells whose index mentions `x` hold other elements after the assignment: forgotten
  Assn pre = pre0;
  if (const cert::ArraysC* ac = cert::currentArrays())
    for (const cert::CellC& c : cert::depCells(*ac, x)) pre = cert::eliminatePlain(pre, c.code);
  std::int64_t s = cert::coeff(a.sv, x);
  Assn out;
  if (s == 1 || s == -1) {
    // x_old = s * (x_new - r), where a = s*x_old + r.
    PExp r = a;
    if (x < r.sv.size()) r.sv[x] = 0;
    PExp old;  // s*x - s*r
    old.sv = cert::vadd(cert::vsmul(s, cert::unitVec(x)), cert::vsmul(-s, r.sv));
    old.c = -s * r.c;
    for (const Lin& e : pre) {
      std::int64_t k = cert::coeff(e.sv, x);
      if (k == 0) { out.push_back(e); continue; }
      Lin f = e;
      if (x < f.sv.size()) f.sv[x] = 0;
      f.sv = cert::vadd(f.sv, cert::vsmul(k, old.sv));
      f.c = e.c + k * old.c;
      out.push_back(f);
    }
    return cert::normalize(out);
  }
  // Rename x to `temp`, add x = a[temp/x], eliminate temp.
  auto rename = [&](Vec v) {
    std::int64_t k = cert::coeff(v, x);
    if (k != 0) {
      v[x] = 0;
      if (v.size() <= temp) v.resize(temp + 1, 0);
      v[temp] = k;
    }
    return v;
  };
  for (const Lin& e : pre) out.push_back(Lin{rename(e.sv), e.lv, e.c});
  Vec av = rename(a.sv);
  Vec xv = cert::unitVec(x);
  out.push_back(Lin{cert::vadd(xv, cert::vsmul(-1, av)), {}, -a.c});
  out.push_back(Lin{cert::vadd(av, cert::vsmul(-1, xv)), {}, a.c});
  return cert::eliminate(cert::normalize(out), temp);
}

}  // namespace

std::uint64_t Analyzer::costOf(const Expr* e) {
  ++cur().speculative;
  Cost c = flat(exprCost(e));
  --cur().speculative;
  return c.units.inf ? 0 : c.units.v;
}

std::optional<cert::PExp> Analyzer::certAffine(CertCtx& cc, const Expr* e) {
  if (!e) return std::nullopt;
  if (std::optional<std::int64_t> v = constantValue(e)) return PExp{{}, *v};
  e = e->IgnoreParens();
  if (cc.incAsVar && e == cc.incAsVar) return certAffine(cc, cc.incAsVar->getSubExpr());
  if (movedNow.count(e) && (isa<DeclRefExpr>(e) || movedNow.count(minic::updateTarget(e)->IgnoreParenImpCasts())))
    return std::nullopt;  // a variable whose update could not be moved: any value
  if (isa<BinaryOperator>(e) && movedNow.count(e)) return certAffine(cc, minic::updateTarget(e));  // `v = a`: `v`
  if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && movedNow.count(uo)) {
    // a moved update: `++v` is `v`; `v++` is `v - 1` where the step cannot wrap (as the exporter)
    std::optional<PExp> v = certAffine(cc, uo->getSubExpr());
    if (!v || uo->isPrefix()) return v;
    const QualType t = uo->getSubExpr()->getType();
    if (!isPtrType(t) && !(signedInt(t) && ctx_.getIntWidth(t) >= ctx_.getIntWidth(ctx_.IntTy))) return std::nullopt;
    v->c -= (uo->isIncrementOp() ? 1 : -1) * certStep(uo->getSubExpr());
    return v;
  }
  if (const auto* ce = dyn_cast<ImplicitCastExpr>(e)) {
    CastKind k = ce->getCastKind();
    if (k == CK_LValueToRValue || k == CK_NoOp ||
        (k == CK_IntegralCast && certInt(ce->getType()) && certInt(ce->getSubExpr()->getType()) &&
         widens(ce->getSubExpr()->getType(), ce->getType())))
      return certAffine(cc, ce->getSubExpr());
    return std::nullopt;
  }
  if (const auto* dr = dyn_cast<DeclRefExpr>(e)) {
    const auto* v = dyn_cast<VarDecl>(dr->getDecl());
    auto it = v ? cc.var.find(v) : cc.var.end();
    if (it == cc.var.end()) return std::nullopt;
    return PExp{cert::unitVec(it->second), 0};
  }
  if (auto key = fieldOf(e); key && certInt(key->second->getType()))  // (not of an enumeration: as the exporter)
    if (auto it = cc.fieldVar.find(*key); it != cc.fieldVar.end())
      return PExp{cert::unitVec(it->second), 0};
  // pointers, as addresses: `p + k`, `k + p`, `p - k` move by k elements; `p - q` counts the
  // elements between, exactly a difference of addresses for elements of one byte (else refused)
  if (const auto* bo = dyn_cast<BinaryOperator>(e);
      bo && (bo->getOpcode() == BO_Add || bo->getOpcode() == BO_Sub)) {
    const QualType lt = bo->getLHS()->getType(), rt = bo->getRHS()->getType();
    const bool sub = bo->getOpcode() == BO_Sub;
    if (isPtrType(lt) || isPtrType(rt)) {
      if (isPtrType(lt) && isPtrType(rt)) {
        if (!sub || elemSize(lt) != 1 || elemSize(rt) != 1) return std::nullopt;
        auto a = certAffine(cc, bo->getLHS()), b = certAffine(cc, bo->getRHS());
        if (a && b) return addP(*a, *b, -1);
        return std::nullopt;
      }
      const Expr* pe = isPtrType(lt) ? bo->getLHS() : bo->getRHS();
      const Expr* ke = isPtrType(lt) ? bo->getRHS() : bo->getLHS();
      if (sub && !isPtrType(lt)) return std::nullopt;
      auto a = certAffine(cc, pe), k = certAffine(cc, ke);
      if (!a || !k) return std::nullopt;
      std::optional<PExp> d = scaleP(*k, elemSize(pe->getType()));
      if (!d) return std::nullopt;
      return addP(*a, *d, sub ? -1 : 1);
    }
  }
  if (!signedInt(e->getType())) return std::nullopt;
  if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
    if (uo->getOpcode() == UO_Minus)
      if (auto a = certAffine(cc, uo->getSubExpr())) return scaleP(*a, -1);
    if (uo->getOpcode() == UO_Plus) return certAffine(cc, uo->getSubExpr());
    return std::nullopt;
  }
  if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
    BinaryOperatorKind op = bo->getOpcode();
    if (op == BO_Add || op == BO_Sub) {
      auto a = certAffine(cc, bo->getLHS()), b = certAffine(cc, bo->getRHS());
      if (a && b) return addP(*a, *b, op == BO_Add ? 1 : -1);
      return std::nullopt;
    }
    if (op == BO_Mul) {
      auto a = certAffine(cc, bo->getLHS()), b = certAffine(cc, bo->getRHS());
      if (!a || !b) return std::nullopt;
      trimP(*a), trimP(*b);
      if (a->sv.empty()) return scaleP(*b, a->c);
      if (b->sv.empty()) return scaleP(*a, b->c);
      return std::nullopt;
    }
    // x << k in a signed type is x * 2^k (overflow, and shifting a negative value, are
    // undefined behaviour, assumed absent as for signed arithmetic)
    if (op == BO_Shl) {
      std::optional<std::int64_t> k = constantValue(bo->getRHS());
      auto a = certAffine(cc, bo->getLHS());
      if (!a || !k || *k < 0 || *k >= 62) return std::nullopt;
      return scaleP(*a, std::int64_t{1} << *k);
    }
  }
  return std::nullopt;
}

/// An affine `m` whose value is congruent modulo 2^width to the C value of `e`
/// (the value `e` gets when it is stored into an unsigned variable of that width).
/// Addition, subtraction and multiplication preserve congruences; a conversion keeps
/// one if it preserves values or reduces modulo 2^W with W >= width (an unsigned
/// type at least that wide). Signed arithmetic is exact (overflow is undefined
/// behaviour, assumed absent); unsigned arithmetic narrower than `width` is refused.
std::optional<cert::PExp> Analyzer::certModular(CertCtx& cc, const Expr* e, unsigned width) {
  if (!e) return std::nullopt;
  if (std::optional<PExp> a = certAffine(cc, e)) return a;
  e = e->IgnoreParens();
  if (const auto* ce = dyn_cast<CastExpr>(e)) {
    CastKind k = ce->getCastKind();
    QualType to = ce->getType(), from = ce->getSubExpr()->getType();
    if (k == CK_LValueToRValue || k == CK_NoOp) return certModular(cc, ce->getSubExpr(), width);
    if (k == CK_IntegralCast && certInt(to) && certInt(from) &&
        (widens(from, to) || (to->isUnsignedIntegerType() && ctx_.getIntWidth(to) >= width)))
      return certModular(cc, ce->getSubExpr(), width);
    return std::nullopt;
  }
  QualType t = e->getType();
  if (!certInt(t)) return std::nullopt;
  if (t->isUnsignedIntegerType() && ctx_.getIntWidth(t) < width) return std::nullopt;
  if (const auto* uo = dyn_cast<UnaryOperator>(e)) {
    if (uo->getOpcode() == UO_Minus)
      if (auto a = certModular(cc, uo->getSubExpr(), width)) return scaleP(*a, -1);
    if (uo->getOpcode() == UO_Plus) return certModular(cc, uo->getSubExpr(), width);
    return std::nullopt;
  }
  if (const auto* bo = dyn_cast<BinaryOperator>(e)) {
    BinaryOperatorKind op = bo->getOpcode();
    if (op == BO_Add || op == BO_Sub) {
      auto a = certModular(cc, bo->getLHS(), width), b = certModular(cc, bo->getRHS(), width);
      if (a && b) return addP(*a, *b, op == BO_Add ? 1 : -1);
      return std::nullopt;
    }
    if (op == BO_Mul) {
      auto a = certModular(cc, bo->getLHS(), width), b = certModular(cc, bo->getRHS(), width);
      if (!a || !b) return std::nullopt;
      trimP(*a), trimP(*b);
      if (a->sv.empty()) return scaleP(*b, a->c);
      if (b->sv.empty()) return scaleP(*a, b->c);
    }
  }
  return std::nullopt;
}

/// The value of `e` stored into the certificate variable `x`: exact for a signed
/// variable, modulo 2^width for an unsigned one (certStore adds the range check).
std::optional<cert::PExp> Analyzer::certValueFor(CertCtx& cc, std::size_t x, const Expr* e) {
  auto uw = cc.uwidth.find(x);
  std::optional<PExp> a = uw == cc.uwidth.end() ? certAffine(cc, e) : certModular(cc, e, uw->second);
  if (a) trimP(*a);
  return a;
}

/// The C store `x = e`, where `a` is the value from certValueFor. For an unsigned
/// `x` the stored value is `a` reduced modulo 2^width, which is `a` itself only when
/// `0 <= a <= 2^width - 1`: the certificate's program tests this and havocs `x`
/// otherwise (tests of weight 0). The checker proves the wrapping branches dead when
/// they are: nothing about the absence of wrap-around is taken on trust. For 64-bit
/// variables the upper test is `a <= 2^62`, which also excludes wrap-around.
std::optional<Analyzer::CertPiece> Analyzer::certStore(CertCtx& cc, std::uint64_t w, std::size_t x,
                                                      const std::optional<cert::PExp>& a,
                                                      const cert::Assn& pre) {
  auto constIn = [&](std::int64_t l, std::int64_t h) {  // a constant of the type (Lean `constIn`): no test
    return std::all_of(a->sv.begin(), a->sv.end(), [](std::int64_t v) { return v == 0; }) && l <= a->c && a->c <= h;
  };
  if (const auto nr = cc.narrow.find(x); nr != cc.narrow.end()) {
    const auto [lo, hi] = nr->second;
    auto some = [&, lo = lo, hi = hi](const Assn& p) -> std::optional<CertPiece> {  // some value of the type
      Assn frame = cert::eliminate(p, x);
      std::optional<std::vector<Farkas>> pc = cert::farkasAll(p, frame);
      if (!pc) return cc.failed("internal: an assignment could not be justified"), std::nullopt;
      Node n;
      n.kind = Node::HavocC;
      n.w = w, n.x = x;
      n.gs = {PExp{cert::unitVec(x), -hi}, PExp{cert::vsmul(-1, cert::unitVec(x)), lo}};
      Assn post = frame;
      for (const PExp& g : n.gs) post.push_back(cert::toLin(g));
      return CertPiece{weaken(frame, *pc, w, post, identityCerts(post), mk(n)), post, w};
    };
    if (!a) return some(pre);
    if (constIn(lo, hi)) return certAssign(cc, w, x, a, pre);
    PExp up{a->sv, a->c - hi}, dn{cert::vsmul(-1, a->sv), lo - a->c};
    trimP(up), trimP(dn);
    auto storeF = [&](const Assn& p) { return certAssign(cc, w, x, a, p); };
    return certIfThen(cc, up, 0, [&](const Assn& p) { return certIfThen(cc, dn, 0, storeF, some, p); }, some, pre);
  }
  auto uw = cc.uwidth.find(x);
  if (uw == cc.uwidth.end() || !a) return certAssign(cc, w, x, a, pre);
  std::int64_t hi = uw->second >= 63 ? (std::int64_t(1) << 62) : ((std::int64_t(1) << uw->second) - 1);
  if (constIn(0, hi)) return certAssign(cc, w, x, a, pre);
  PExp up = *a;
  up.c -= hi;                                // a - hi <= 0
  std::optional<PExp> lo = scaleP(*a, -1);   // -a <= 0
  if (!lo) return certAssign(cc, w, x, std::nullopt, pre);
  trimP(up), trimP(*lo);
  auto havocF = [&](const Assn& p) { return certAssign(cc, w, x, std::nullopt, p); };
  auto storeF = [&](const Assn& p) { return certAssign(cc, w, x, a, p); };
  auto inner = [&](const Assn& p) { return certIfThen(cc, *lo, 0, storeF, havocF, p); };
  return certIfThen(cc, up, 0, inner, havocF, pre);
}

/// `x = c ? a : b` with `c` a test of the fragment and `a`, `b` affine, without writes or
/// calls: `if (c) x = a; else x = b;` (the whole expression's cost in each branch).
std::optional<Analyzer::CertPiece> Analyzer::certStoreCond(CertCtx& cc, std::uint64_t w, std::size_t x,
                                                          const Expr* e, const cert::Assn& pre) {
  if (!e || cc.uwidth.count(x)) return std::nullopt;
  // Only conversions that keep every value above the operator (as in `certAffine`).
  const Expr* y = e->IgnoreParens();
  while (const auto* ce = dyn_cast<ImplicitCastExpr>(y)) {
    CastKind k = ce->getCastKind();
    if (!(k == CK_LValueToRValue || k == CK_NoOp ||
          (k == CK_IntegralCast && certInt(ce->getType()) && certInt(ce->getSubExpr()->getType()) &&
           widens(ce->getSubExpr()->getType(), ce->getType()))))
      return std::nullopt;
    y = ce->getSubExpr()->IgnoreParens();
  }
  const auto* co = dyn_cast<ConditionalOperator>(y);
  if (!co) return std::nullopt;
  Scan sc = scanOf(co, cc.var);
  if (sc.writes || sc.calls) return std::nullopt;
  std::optional<PExp> g = certTest(cc, co->getCond());
  std::optional<PExp> a = certValueFor(cc, x, co->getTrueExpr());
  std::optional<PExp> b = certValueFor(cc, x, co->getFalseExpr());
  if (!g || !a || !b) return std::nullopt;
  trimP(*a);
  trimP(*b);
  // Candidates for the join: what `pre` says of a branch's value, said of `x` (a value
  // `u + c` of one variable), and `x <= k`, `x >= k` for a constant branch `k`.
  Assn cands;
  for (const PExp& v : {*a, *b}) {
    if (v.sv.empty()) {
      cands.push_back(Lin{cert::unitVec(x), {}, -v.c});
      cands.push_back(Lin{cert::vsmul(-1, cert::unitVec(x)), {}, v.c});
      continue;
    }
    std::size_t u = 0, n = 0;
    for (std::size_t i = 0; i < v.sv.size(); ++i)
      if (v.sv[i] != 0) u = i, ++n;
    if (n != 1 || v.sv[u] != 1 || u == x) continue;
    for (const Lin& e : pre) {
      std::int64_t k = cert::coeff(e.sv, u);
      if (k == 0 || cert::coeff(e.sv, x) != 0) continue;
      Lin f = e;
      f.sv[u] = 0;
      if (f.sv.size() <= x) f.sv.resize(x + 1, 0);
      f.sv[x] += k;
      f.c -= k * v.c;
      cands.push_back(f);
    }
  }
  cc.hints.push_back(cands);
  std::optional<CertPiece> r = certIfThen(
      cc, *g, 0, [&](const Assn& q) { return certStore(cc, w, x, a, q); },
      [&](const Assn& q) { return certStore(cc, w, x, b, q); }, pre);
  cc.hints.pop_back();
  return r;
}

std::optional<Analyzer::CertPiece> Analyzer::certRead(CertCtx& cc, std::uint64_t w, std::size_t x,
                                                     const ParmVarDecl* arr, const Expr* idxE,
                                                     const cert::Assn& pre) {
  std::optional<PExp> idx = certAffine(cc, idxE);
  // an index the fragment does not express: an unknown value (mini-C lowers it so)
  if (!idx) return certAssign(cc, w, x, std::nullopt, pre);
  trimP(*idx);
  Node n;
  n.kind = Node::Read;
  n.w = w;
  n.x = x;
  n.arr = arr->getFunctionScopeIndex();
  n.a = *idx;
  Assn q, pPrime;
  if (!cc.potMode) {
    // for the ordinary checker an unknown value (Lean `check`, case `read`)
    q = cert::eliminate(pre, x);
    pPrime = q;
  } else {
    // with the cell of the element: `x` equals it (Lean `checkPotR`, case `read`), unless the cell
    // moves with `x` itself
    const std::size_t k = cc.cellFor(n.arr, *idx);
    const PExp kv{cert::unitVec(k), 0};
    q = cert::coeff(idx->sv, x) != 0 ? cert::eliminate(pre, x) : spAssign(pre, x, kv, cc.temp());
    for (const Lin& e : q) pPrime.push_back(cert::subst(e, x, kv));
  }
  std::optional<std::vector<Farkas>> pc = cert::farkasAll(pre, pPrime);
  if (!pc) return cc.failed("internal: a read of an array could not be justified"), std::nullopt;
  CertPiece r{weaken(pPrime, *pc, w, q, identityCerts(q), mk(n)), q, w};
  if (!cc.potMode || cc.arrays.pres.empty()) return r;
  std::optional<CertPiece> facts = certArrFacts(cc, n.arr, *idx, q);
  return facts ? seqPiece(r, *facts) : r;
}

/// After a read of `arr[idx]`: each property of the arrays at each index that puts one of its
/// elements there, when its guards are proved (Lean `arrFact`).
std::optional<Analyzer::CertPiece> Analyzer::certArrFacts(CertCtx& cc, std::size_t arr, const cert::PExp& idx,
                                                         const cert::Assn& pre) {
  std::optional<CertPiece> acc;
  Assn cur = pre;
  for (std::size_t pi = 0; pi < cc.arrays.pres.size(); ++pi) {
    const cert::ArrPreC pr = cc.arrays.pres[pi];
    for (const auto& [ea, eo] : pr.elems) {
      if (ea != arr) continue;
      PExp t = idx;
      t.c -= eo;
      // the guards first, with the elements' slots empty: a guard over elements is not used
      std::vector<PExp> slots0{t};
      bool elemGuard = false;
      for (const Lin& g : pr.guards)
        for (std::size_t i = 1; i < g.sv.size(); ++i) elemGuard = elemGuard || g.sv[i] != 0;
      if (elemGuard) continue;
      std::vector<Farkas> gc;
      bool ok = true;
      for (const Lin& g : pr.guards) {
        std::optional<Farkas> f = cert::farkas(cur, cert::slotsLin(g, slots0));
        if (!f) { ok = false; break; }
        gc.push_back(*f);
      }
      if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1')
        llvm::errs() << "[arr] property " << pi << " at " << cert::linString(Lin{t.sv, {}, t.c}, cc.names)
                     << (ok ? ": used" : ": guards not proved") << "\n";
      if (!ok) continue;
      std::vector<PExp> slots{t};
      std::vector<std::size_t> cells;
      for (const auto& [a2, o2] : pr.elems) {
        PExp i2 = t;
        i2.c += o2;
        cells.push_back(cc.cellFor(a2, i2));
        slots.push_back(PExp{cert::unitVec(cells.back()), 0});
      }
      const Lin fact = cert::slotsLin(pr.fact, slots);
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
      CertPiece piece{mk(n), post, 0};
      acc = acc ? seqPiece(*acc, piece) : piece;
      cur = post;
    }
  }
  return acc;
}

/// `CROSSCHECK_FORALL(j, guard, fact)`: a property of the arrays (Lean `ArrPre`) over `j` (slot 0),
/// elements `p[j + c]` of parameters pointing to `const` integers (slots from 1), and integer
/// parameters (their logical variables). Anything else: the property is not used.
void Analyzer::readForall(CertCtx& cc, const FunctionDecl* def, const std::vector<const ParmVarDecl*>& params,
                          const CallExpr* marker) {
  const auto* se = dyn_cast<StmtExpr>(marker->getArg(0)->IgnoreParenImpCasts());
  if (!se || se->getSubStmt()->size() != 2) return;
  const auto* ds = dyn_cast<DeclStmt>(se->getSubStmt()->body_front());
  const auto* jv = ds && ds->isSingleDecl() ? dyn_cast<VarDecl>(ds->getSingleDecl()) : nullptr;
  const auto* body = dyn_cast<CallExpr>(dyn_cast<Expr>(se->getSubStmt()->body_back())->IgnoreParenImpCasts());
  if (!jv || !body || body->getNumArgs() != 2) return;
  cert::ArrPreC pr;
  // an affine term over the slots and the logical variables
  std::function<std::optional<Lin>(const Expr*)> term = [&](const Expr* e) -> std::optional<Lin> {
    e = e->IgnoreParenImpCasts();
    if (std::optional<std::int64_t> k = constantValue(e)) return Lin{{}, {}, *k};
    if (const auto* d = dyn_cast<DeclRefExpr>(e)) {
      if (d->getDecl() == jv) return Lin{cert::unitVec(0), {}, 0};
      for (std::size_t g = 0; g < params.size(); ++g)
        if (d->getDecl() == params[g]) return Lin{{}, cert::unitVec(g), 0};
      return std::nullopt;
    }
    if (const auto* as = dyn_cast<ArraySubscriptExpr>(e)) {
      const auto* bd = dyn_cast<DeclRefExpr>(as->getBase()->IgnoreParenImpCasts());
      const auto* p = bd ? dyn_cast<ParmVarDecl>(bd->getDecl()) : nullptr;
      if (!p || p->getDeclContext() != def || !p->getType()->isPointerType()) return std::nullopt;
      QualType el = p->getType()->getPointeeType();
      if (!el.isConstQualified() || !el->isSignedIntegerType()) return std::nullopt;
      std::optional<Lin> ix = term(as->getIdx());
      // the index must be `j + c`
      if (!ix || cert::coeff(ix->sv, 0) != 1 || ix->sv.size() > 1 || !ix->lv.empty()) return std::nullopt;
      const std::pair<std::size_t, std::int64_t> key{p->getFunctionScopeIndex(), ix->c};
      std::size_t slot = 0;
      for (std::size_t i = 0; i < pr.elems.size(); ++i)
        if (pr.elems[i] == key) slot = i + 1;
      if (!slot) {
        pr.elems.push_back(key);
        slot = pr.elems.size();
      }
      return Lin{cert::unitVec(slot), {}, 0};
    }
    if (const auto* u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_Minus) {
      std::optional<Lin> a = term(u->getSubExpr());
      if (!a) return std::nullopt;
      return Lin{cert::vsmul(-1, a->sv), cert::vsmul(-1, a->lv), -a->c};
    }
    if (const auto* b = dyn_cast<BinaryOperator>(e)) {
      if (b->getOpcode() == BO_Add || b->getOpcode() == BO_Sub) {
        std::optional<Lin> a = term(b->getLHS()), c = term(b->getRHS());
        if (!a || !c) return std::nullopt;
        const std::int64_t s = b->getOpcode() == BO_Add ? 1 : -1;
        return Lin{cert::vadd(a->sv, cert::vsmul(s, c->sv)), cert::vadd(a->lv, cert::vsmul(s, c->lv)), a->c + s * c->c};
      }
      if (b->getOpcode() == BO_Mul) {
        std::optional<std::int64_t> k = constantValue(b->getLHS());
        const Expr* o = b->getRHS();
        if (!k) { k = constantValue(b->getRHS()); o = b->getLHS(); }
        std::optional<Lin> a = k ? term(o) : std::nullopt;
        if (!a) return std::nullopt;
        return Lin{cert::vsmul(*k, a->sv), cert::vsmul(*k, a->lv), *k * a->c};
      }
    }
    return std::nullopt;
  };
  // comparisons as constraints `e <= 0`; `&&` is a conjunction
  std::function<bool(const Expr*, std::vector<Lin>&)> conds = [&](const Expr* e, std::vector<Lin>& out) {
    e = e->IgnoreParenImpCasts();
    const auto* b = dyn_cast<BinaryOperator>(e);
    if (!b) return false;
    if (b->getOpcode() == BO_LAnd) return conds(b->getLHS(), out) && conds(b->getRHS(), out);
    std::optional<Lin> l = term(b->getLHS()), r = term(b->getRHS());
    if (!l || !r) return false;
    const Lin d{cert::vadd(l->sv, cert::vsmul(-1, r->sv)), cert::vadd(l->lv, cert::vsmul(-1, r->lv)), l->c - r->c};
    const Lin nd{cert::vsmul(-1, d.sv), cert::vsmul(-1, d.lv), -d.c};
    switch (b->getOpcode()) {
      case BO_LT: out.push_back(Lin{d.sv, d.lv, d.c + 1}); return true;
      case BO_LE: out.push_back(d); return true;
      case BO_GT: out.push_back(Lin{nd.sv, nd.lv, nd.c + 1}); return true;
      case BO_GE: out.push_back(nd); return true;
      case BO_EQ: out.push_back(d); out.push_back(nd); return true;
      default: return false;
    }
  };
  std::vector<Lin> guards, facts;
  if (!conds(body->getArg(0), guards) || !conds(body->getArg(1), facts)) {
    if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1') {
      llvm::errs() << "[arr] a property not read; parameters with a logical variable:";
      for (const ParmVarDecl* q : params) llvm::errs() << " " << q->getNameAsString();
      llvm::errs() << "\n";
    }
    return;
  }
  auto trim = [](Lin e) {
    while (!e.sv.empty() && e.sv.back() == 0) e.sv.pop_back();
    while (!e.lv.empty() && e.lv.back() == 0) e.lv.pop_back();
    return e;
  };
  for (Lin& g : guards) g = trim(g);
  pr.guards = guards;
  for (const Lin& f : facts) {
    pr.fact = trim(f);
    cc.arrays.pres.push_back(pr);
  }
}

std::optional<Analyzer::CertPiece> Analyzer::certStoreTable(CertCtx& cc, std::uint64_t w,
                                                           std::size_t x, QualType xt,
                                                           const Expr* rhs, const cert::Assn& pre) {
  std::optional<std::pair<std::int64_t, std::int64_t>> tr = tableRange(rhs);
  if (!tr || !certInt(xt)) return std::nullopt;
  auto [tlo, thi] = typeRange(xt, ctx_);  // the entries must fit: no conversion of the value
  if ((tlo && tr->first < *tlo) || (thi && tr->second > *thi)) return std::nullopt;
  std::vector<PExp> cs{PExp{cert::vsmul(-1, cert::unitVec(x)), tr->first},
                       PExp{cert::unitVec(x), -tr->second}};
  Assn frame = cert::eliminate(pre, x);
  std::optional<std::vector<Farkas>> pc = cert::farkasAll(pre, frame);
  if (!pc) return cc.failed("internal: an assignment could not be justified"), std::nullopt;
  Node n;
  n.kind = Node::HavocC;
  n.w = w;
  n.x = x;
  n.gs = cs;
  Assn post = frame;
  for (const PExp& g : cs) post.push_back(cert::toLin(g));
  return CertPiece{weaken(frame, *pc, w, post, identityCerts(post), mk(n)), post, w};
}

std::optional<Analyzer::CertPiece> Analyzer::certStoreDivision(
    CertCtx& cc, std::uint64_t w, std::size_t x, QualType xt, const Expr* lhs, BinaryOperatorKind op,
    const Expr* rhs, QualType rt, const cert::Assn& pre) {
  if (op != BO_Shr && op != BO_Div && op != BO_Rem && op != BO_And) return std::nullopt;
  std::optional<std::int64_t> cv = constantValue(rhs);
  std::optional<PExp> y = lhs ? certAffine(cc, lhs) : std::nullopt;
  if (op == BO_And && !cv) {  // the mask may be on the left
    std::swap(lhs, rhs);
    cv = constantValue(rhs);
    y = certAffine(cc, lhs);
  }
  if (!cv || !y || *cv < 0) return std::nullopt;
  // The stored value is the result itself: the result type must fit the variable.
  if (!certInt(rt) || !certInt(xt) ||
      !(ctx_.hasSameUnqualifiedType(rt, xt) || widens(rt, xt) || minic::resultFits(op, lhs, *cv, xt, ctx_)))
    return std::nullopt;
  if (op == BO_Shr && *cv >= 62) return std::nullopt;
  if ((op == BO_Div || op == BO_Rem) && *cv <= 0) return std::nullopt;
  const bool isSigned = minic::signedDivision(op, rt, xt, ctx_);
  trimP(*y);
  // `x = x >> k`, `x /= c`: the facts relate the new x to the old value, which is first
  // copied into a fresh variable (the facts would otherwise mention the new x twice).
  if (cert::coeff(y->sv, x) != 0) {
    // One scratch variable per statement, also when a loop body is generated several
    // times (invariant search): the mini-C exporter numbers them in source order.
    auto known = cc.oldVar.find(lhs);
    std::size_t old;
    if (known != cc.oldVar.end()) {
      old = known->second;
    } else {
      old = cc.oldVar[lhs] = cc.freshVar(cc.prefix + "?old" + std::to_string(cc.names.size()));
      cc.oldOrder.push_back(old);
    }
    std::optional<CertPiece> cp = certAssign(cc, 0, old, *y, pre);
    if (!cp) return std::nullopt;
    PExp yo{cert::unitVec(old), 0};
    std::optional<CertPiece> rest = certStoreDivisionOf(cc, w, x, yo, op, *cv, cp->post, isSigned);
    if (!rest) return std::nullopt;
    return seqPiece(*cp, *rest);
  }
  return certStoreDivisionOf(cc, w, x, *y, op, *cv, pre, isSigned);
}

std::optional<Analyzer::CertPiece> Analyzer::certStoreDivisionOf(CertCtx& cc, std::uint64_t w, std::size_t x,
                                                                const cert::PExp& y0, BinaryOperatorKind op,
                                                                std::int64_t cv, const cert::Assn& pre, bool isSigned) {
  std::optional<PExp> y = y0;
  std::int64_t c = cv;
  if (op == BO_Shr) c = std::int64_t{1} << c;
  PExp xv{cert::unitVec(x), 0};
  auto lin = [](const PExp& a, std::int64_t k, const PExp& b, std::int64_t cst) {  // k*a - b + cst
    PExp r{cert::vadd(cert::vsmul(k, a.sv), cert::vsmul(-1, b.sv)), k * a.c - b.c + cst};
    trimP(r);
    return r;
  };
  std::vector<PExp> csPos, csAny;  // facts for y >= 0, and for the other y (Lean `divFacts`)
  if (op == BO_Div || op == BO_Shr) {
    csPos = {lin(xv, c, *y, 0), lin(*y, 1, PExp{cert::vsmul(c, xv.sv), 0}, -(c - 1))};
    if (isSigned) csAny = {xv, lin(*y, 1, PExp{cert::vsmul(c, xv.sv), 0}, 0), lin(xv, c, *y, -(c - 1))};
  } else if (op == BO_Rem) {
    csPos = {PExp{cert::vsmul(-1, xv.sv), 0}, PExp{xv.sv, -(c - 1)}, lin(xv, 1, *y, 0)};
    if (isSigned) csAny = {xv, PExp{cert::vsmul(-1, xv.sv), -(c - 1)}, lin(*y, 1, xv, 0)};
  } else {  // x & c, c >= 0: 0 <= x <= c always, and x <= y for y >= 0
    csAny = {PExp{cert::vsmul(-1, xv.sv), 0}, PExp{xv.sv, -c}};
    csPos = csAny;
    csPos.push_back(lin(xv, 1, *y, 0));
  }
  auto store = [&](const std::vector<PExp>& cs, const Assn& p) -> std::optional<CertPiece> {
    if (cs.empty()) return certAssign(cc, w, x, std::nullopt, p);
    Assn frame = cert::eliminate(p, x);
    std::optional<std::vector<Farkas>> pc = cert::farkasAll(p, frame);
    if (!pc) return cc.failed("internal: an assignment could not be justified"), std::nullopt;
    Node n;
    n.kind = Node::HavocC;
    n.w = w;
    n.x = x;
    n.gs = cs;
    Assn post = frame;
    for (const PExp& g : cs) post.push_back(cert::toLin(g));
    return CertPiece{weaken(frame, *pc, w, post, identityCerts(post), mk(n)), post, w};
  };
  // if (-y <= 0) x := ? with csPos else x := ? with csAny (tests of weight 0)
  PExp guard{cert::vsmul(-1, y->sv), -y->c};
  trimP(guard);
  return certIfThen(cc, guard, 0, [&](const Assn& p) { return store(csPos, p); },
                    [&](const Assn& p) { return store(csAny, p); }, pre);
}

std::optional<cert::PExp> Analyzer::certTest(CertCtx& cc, const Expr* e) {
  e = e->IgnoreParenImpCasts();
  if (const auto* uo = dyn_cast<UnaryOperator>(e); uo && uo->getOpcode() == UO_LNot) {
    if (auto g = certTest(cc, uo->getSubExpr())) {
      // not (g <= 0)  is  1 - g <= 0
      auto n = scaleP(*g, -1);
      if (n) n->c += 1;
      return n;
    }
    return std::nullopt;
  }
  const auto* bo = dyn_cast<BinaryOperator>(e);
  if (!bo || !bo->isRelationalOp()) return std::nullopt;
  auto a = certAffine(cc, bo->getLHS()), b = certAffine(cc, bo->getRHS());
  if (!a || !b) return std::nullopt;
  std::optional<PExp> d;
  switch (bo->getOpcode()) {
    case BO_LT: d = addP(*a, *b, -1); if (d) d->c += 1; break;   // a - b + 1 <= 0
    case BO_LE: d = addP(*a, *b, -1); break;                       // a - b <= 0
    case BO_GT: d = addP(*b, *a, -1); if (d) d->c += 1; break;   // b - a + 1 <= 0
    case BO_GE: d = addP(*b, *a, -1); break;                       // b - a <= 0
    default: break;
  }
  if (d) trimP(*d);
  return d;
}

std::optional<Analyzer::CertPiece> Analyzer::certAssign(CertCtx& cc, std::uint64_t w, std::size_t x,
                                                       const std::optional<cert::PExp>& a,
                                                       const cert::Assn& pre) {
  Node n;
  n.w = w;
  n.x = x;
  if (!cert::feasible(pre)) {
    Node inner = n;
    inner.kind = a ? Node::Assign : Node::Havoc;
    if (a) inner.a = *a;
    if (auto d = deadNode(pre, mk(inner))) return CertPiece{*d, pre, 0};
  }
  Assn q, pPrime;
  if (a) {
    n.kind = Node::Assign;
    n.a = *a;
    q = spAssign(pre, x, *a, cc.temp());
    for (const Lin& e : q) pPrime.push_back(cert::subst(e, x, *a));
  } else {
    n.kind = Node::Havoc;
    q = cert::eliminate(pre, x);
    pPrime = q;
  }
  std::optional<std::vector<Farkas>> pc = cert::farkasAll(pre, pPrime);
  if (!pc) return cc.failed("internal: an assignment could not be justified"), std::nullopt;
  return CertPiece{weaken(pPrime, *pc, w, q, identityCerts(q), mk(n)), q, w};
}

std::optional<Analyzer::CertPiece> Analyzer::certUpdates(CertCtx& cc, const Expr* e, bool value,
                                                        minic::MovedScope& m, bool& any, const cert::Assn& pre) {
  CertPiece acc{mk(Node{}), pre, 0};
  any = false;
  if (!e || !scanOf(e, cc.var).writes) return acc;
  auto us = minic::movableUpdates(e, value, [&](const VarDecl* v) { return cc.var.count(v) > 0; }, movedNow);
  if (!us) return acc;  // refused by the caller, which still sees the write
  std::set<std::size_t> lost;
  std::size_t stmts = 0;
  for (const minic::Update& u : *us) {
    std::optional<CertPiece> p;
    if (u.known) {
      p = certExpr(cc, u.e, acc.post, 0);
    } else {
      const auto* d = cast<DeclRefExpr>(minic::updateTarget(u.e)->IgnoreParenImpCasts());
      const std::size_t x = cc.var.at(cast<VarDecl>(d->getDecl()));
      m.add(u);
      any = true;
      if (!lost.insert(x).second) continue;
      p = certStore(cc, 0, x, std::nullopt, acc.post);
    }
    if (!p) return std::nullopt;
    acc = stmts++ ? seqPiece(acc, *p) : *p;  // (no empty statement before the first)
    any = true;
    m.add(u);
  }
  return acc;
}

std::optional<Analyzer::CertPiece> Analyzer::certExpr(CertCtx& cc, const Expr* e,
                                                     const cert::Assn& pre, std::optional<std::uint64_t> weight) {
  minic::MovedScope moved(movedNow);
  bool any = false;
  std::optional<CertPiece> u = certUpdates(cc, e, false, moved, any, pre);
  if (!u) return std::nullopt;
  if (any) {
    std::optional<CertPiece> rest = certExpr(cc, e, u->post, weight);
    if (!rest) return std::nullopt;
    return seqPiece(*u, *rest);
  }
  Scan sc = scanOf(e, cc.var);
  if (sc.calls) {
    // Inline the calls, then lower the expression with their results unknown.
    std::optional<CertPiece> c = certCallsIn(cc, e, pre);
    if (!c) return std::nullopt;
    std::optional<CertPiece> rest = certExprAfterCalls(cc, e, c->post, weight);
    if (!rest) return std::nullopt;
    return seqPiece(*c, *rest);
  }
  return certExprAfterCalls(cc, e, pre, weight);
}

std::optional<Analyzer::CertPiece> Analyzer::certExprAfterCalls(CertCtx& cc, const Expr* e,
                                                               const cert::Assn& pre,
                                                               std::optional<std::uint64_t> weight) {
  Scan sc = scanOf(e, cc.var);
  const Expr* x = e->IgnoreParenImpCasts();
  const std::uint64_t w = weight ? *weight : costOf(e);
  if (!sc.writes) {
    // Cost only: an unknown value for a variable that no assertion mentions.
    Node n;
    n.kind = Node::Havoc;
    n.w = w;
    n.x = cc.dummy;
    return CertPiece{mk(n), pre, w};
  }
  auto targetOf = [&](const Expr* t) -> std::optional<std::size_t> {
    if (const auto* d = dyn_cast<DeclRefExpr>(t->IgnoreParenImpCasts()))
      if (const auto* v = dyn_cast<VarDecl>(d->getDecl()))
        if (auto it = cc.var.find(v); it != cc.var.end()) return it->second;
    return std::nullopt;
  };
  if (const Expr* inner = minic::chainedStore(dyn_cast<BinaryOperator>(x)); inner && !movedNow.count(inner)) {
    // `a = b = e`: the inner store (its own weight), then `a = b` with the rest, as the exporter
    // writes it.
    std::optional<std::size_t> t = targetOf(cast<BinaryOperator>(x)->getLHS());
    if (!t) return cc.failed("assignment inside an expression"), std::nullopt;
    const std::uint64_t wi = std::min(w, costOf(inner));
    std::optional<CertPiece> p1 = certExprAfterCalls(cc, inner, pre);
    if (!p1) return std::nullopt;
    std::optional<PExp> v = certValueFor(cc, *t, minic::chainedTarget(inner));
    if (v) trimP(*v);
    std::optional<CertPiece> p2 = certStore(cc, w - wi, *t, v, p1->post);
    if (!p2) return std::nullopt;
    return seqPiece(*p1, *p2);
  }
  if (const auto* bo = dyn_cast<BinaryOperator>(x); bo && bo->isAssignmentOp()) {
    std::optional<std::size_t> t = targetOf(bo->getLHS());
    if (!t || scanOf(bo->getRHS(), cc.var).writes)
      return cc.failed("assignment inside an expression"), std::nullopt;
    bool isUnsigned = cc.uwidth.count(*t) > 0;
    // For a signed target, a compound assignment computed in an unsigned type may wrap.
    bool exact = isUnsigned || !isa<CompoundAssignOperator>(bo) ||
                 signedInt(cast<CompoundAssignOperator>(bo)->getComputationResultType()) ||
                 isPtrType(cast<CompoundAssignOperator>(bo)->getComputationResultType());  // never wraps
    std::optional<PExp> rhs = certValueFor(cc, *t, bo->getRHS());
    if (const VarDecl* tv = TrackScan::varOf(bo->getLHS())) {
      // x = y >> k, y / c, y % c, y & m; x >>= k, x /= c, ...
      if (bo->getOpcode() == BO_Assign && !rhs)
        if (auto el = minic::constElement(bo->getRHS(), tv->getType(), ctx_))
          return certRead(cc, w, *t, el->first, el->second, pre);
      if (bo->getOpcode() == BO_Assign && !rhs)
        if (auto p = certStoreTable(cc, w, *t, tv->getType(), bo->getRHS(), pre)) return p;
      if (bo->getOpcode() == BO_Assign && !rhs)
        if (auto p = certStoreCond(cc, w, *t, bo->getRHS(), pre)) return p;
      if (bo->getOpcode() == BO_Assign && !rhs)
        if (const auto* d = dyn_cast<BinaryOperator>(bo->getRHS()->IgnoreParenImpCasts()))
          if (auto p = certStoreDivision(cc, w, *t, tv->getType(), d->getLHS(), d->getOpcode(),
                                         d->getRHS(), d->getType(), pre))
            return p;
      // x = d + k (`j = (j + 1) / 2 - 1`): x = d, then x = x + k, as the mini-C exporter writes it
      if (bo->getOpcode() == BO_Assign && !rhs && !isUnsigned && tv->getType()->isSignedIntegerType() &&
          tv->getType().getCanonicalType() == bo->getRHS()->getType().getCanonicalType())
        if (std::optional<minic::DivPlus> dp = minic::divisionPlus(bo->getRHS(), ctx_)) {
          const BinaryOperator* d = dp->div;
          if (auto p = certStoreDivision(cc, w, *t, tv->getType(), d->getLHS(), d->getOpcode(), d->getRHS(),
                                         d->getType(), pre)) {
            std::optional<CertPiece> q = certAssign(cc, 0, *t, PExp{cert::unitVec(*t), dp->k}, p->post);
            if (q) return seqPiece(*p, *q);
          }
        }
      if (const auto* cao = dyn_cast<CompoundAssignOperator>(bo))
        if (auto p = certStoreDivision(cc, w, *t, tv->getType(), bo->getLHS(),
                                       BinaryOperator::getOpForCompoundAssignment(bo->getOpcode()),
                                       bo->getRHS(), cao->getComputationResultType(), pre))
          return p;
    }
    std::optional<PExp> a;
    PExp self{cert::unitVec(*t), 0};
    switch (bo->getOpcode()) {
      case BO_Assign: a = rhs; break;
      case BO_AddAssign:
      case BO_SubAssign:
        if (rhs && exact) {
          // a pointer moves by elements
          const QualType lt = bo->getLHS()->getType();
          std::optional<PExp> d = isPtrType(lt) ? scaleP(*rhs, elemSize(lt)) : rhs;
          if (d) a = addP(self, *d, bo->getOpcode() == BO_AddAssign ? 1 : -1);
        }
        break;
      case BO_MulAssign:
        if (rhs && exact) {
          trimP(*rhs);
          if (rhs->sv.empty()) a = scaleP(self, rhs->c);
        }
        break;
      case BO_ShlAssign:
        if (rhs && exact) {
          trimP(*rhs);
          if (rhs->sv.empty() && rhs->c >= 0 && rhs->c < 62) a = scaleP(self, std::int64_t{1} << rhs->c);
        }
        break;
      default: break;  // other compound assignments: unknown value
    }
    if (a) trimP(*a);
    return certStore(cc, w, *t, a, pre);
  }
  if (const auto* uo = dyn_cast<UnaryOperator>(x); uo && uo->isIncrementDecrementOp()) {
    std::optional<std::size_t> t = targetOf(uo->getSubExpr());
    if (!t) return cc.failed("assignment inside an expression"), std::nullopt;
    PExp a{cert::unitVec(*t), (uo->isIncrementOp() ? 1 : -1) * certStep(uo->getSubExpr())};
    return certStore(cc, w, *t, a, pre);
  }
  if (const auto* co = dyn_cast<BinaryOperator>(x); co && co->getOpcode() == BO_Comma) {
    // `a, b` in a for-increment: a then b. The cost of the comma itself is zero.
    auto p1 = certExpr(cc, co->getLHS(), pre);
    if (!p1) return std::nullopt;
    auto p2 = certExpr(cc, co->getRHS(), p1->post);
    if (!p2) return std::nullopt;
    Node n;
    n.kind = Node::Seq;
    n.c1 = p1->node;
    n.mid = p1->post;
    n.b1 = p1->bound;
    n.b2 = p2->bound;
    n.c2 = p2->node;
    return CertPiece{mk(n), p2->post, p1->bound + p2->bound};
  }
  return cc.failed("assignment inside an expression"), std::nullopt;
}

std::optional<Analyzer::CertPiece> Analyzer::certList(CertCtx& cc, const std::vector<const Stmt*>& list,
                                                     std::size_t from, const cert::Assn& pre) {
  minic::UnmovedScope unmoved(movedNow);
  if (from >= list.size()) return CertPiece{mk(Node{}), pre, 0};
  const Stmt* st = list[from];
  if (cc.prefix.empty()) cc.line = lineOf(st->getBeginLoc());
  auto setFlag = [&](std::size_t flag, std::uint64_t w, const Assn& p) -> std::optional<CertPiece> {
    if (flag == CertCtx::none) return cc.failed("internal: jump without a flag"), std::nullopt;
    return certAssign(cc, w, flag, PExp{{}, 1}, p);
  };
  // Jumps end the list: the rest is not reached.
  if (isa<BreakStmt>(st)) {
    if (cc.exits.empty()) return cc.failed("break outside a loop or switch"), std::nullopt;
    const CertCtx::Exit& x = cc.exits.back();
    if (!x.loop) {
      Node n;
      n.kind = Node::Havoc;
      n.w = w_.branch;
      n.x = cc.dummy;
      return CertPiece{mk(n), pre, n.w};
    }
    return setFlag(x.brk, w_.branch, pre);
  }
  if (isa<ContinueStmt>(st)) {
    for (auto it = cc.exits.rbegin(); it != cc.exits.rend(); ++it)
      if (it->loop) return setFlag(it->cnt, w_.branch, pre);
    return cc.failed("continue outside a loop"), std::nullopt;
  }
  if (const auto* rs = dyn_cast<ReturnStmt>(st)) {
    std::optional<CertPiece> c = certStmt(cc, rs, pre);  // its cost
    if (!c || cc.exits.empty()) return c;
    std::optional<CertPiece> f = setFlag(cc.ret, 0, c->post);
    if (!f) return std::nullopt;
    return seqPiece(*c, *f);
  }
  std::vector<const Stmt*> rest(list.begin() + static_cast<std::ptrdiff_t>(from) + 1, list.end());
  // A conditional or block that may leave the list: the rest of the list goes into its
  // branches, so that it follows only the paths that do not leave.
  if (endsList(st)) {
    if (const auto* cs = dyn_cast<CompoundStmt>(st)) {
      std::vector<const Stmt*> l(cs->body_begin(), cs->body_end());
      l.insert(l.end(), rest.begin(), rest.end());
      return certList(cc, l, 0, pre);
    }
    if (const auto* is = dyn_cast<IfStmt>(st)) {
      std::vector<const Stmt*> t = flatten(is->getThen()), e = flatten(is->getElse());
      t.insert(t.end(), rest.begin(), rest.end());
      e.insert(e.end(), rest.begin(), rest.end());
      return certIf(cc, is, t, e, pre);
    }
    if (const auto* ls = dyn_cast<LabelStmt>(st); minic::inertLabel(ls)) {
      std::vector<const Stmt*> l{ls->getSubStmt()};
      l.insert(l.end(), rest.begin(), rest.end());
      return certList(cc, l, 0, pre);
    }
    if (const auto* as = dyn_cast<AttributedStmt>(st)) {
      std::vector<const Stmt*> l{as->getSubStmt()};
      l.insert(l.end(), rest.begin(), rest.end());
      return certList(cc, l, 0, pre);
    }
    return cc.failed("jump in a statement that is not a conditional or a block"), std::nullopt;
  }
  // Loops and switches that contain a `return` (or a `continue` of an enclosing loop,
  // for a switch) set a flag; the rest of the list runs only if it is not set.
  bool escRet = hasReturn(st);
  if (escRet && cc.ret == CertCtx::none) cc.ret = cc.flagVar(cc.prefix + "?return");
  std::size_t escCnt = CertCtx::none;
  if (isa<SwitchStmt>(st) && jumpsOf(st).cnt)
    for (auto it = cc.exits.rbegin(); it != cc.exits.rend(); ++it)
      if (it->loop) { escCnt = it->cnt; break; }
  // A switch clears the return flag first (a loop clears it in its prologue, with its
  // other exit flags: Lean `MiniC.tr`).
  const bool clearRet = escRet && isa<SwitchStmt>(st);
  CertPiece head{mk(Node{}), pre, 0};
  if (clearRet) {
    std::optional<CertPiece> z = certAssign(cc, 0, cc.ret, PExp{{}, 0}, pre);
    if (!z) return std::nullopt;
    head = *z;
  }
  const bool tail = cc.endTail;
  cc.endTail = tail && rest.empty() && !escRet && (isa<IfStmt>(st) || isa<CompoundStmt>(st));
  std::optional<CertPiece> first = certStmt(cc, st, head.post);
  cc.endTail = tail;
  if (!first) return std::nullopt;
  if (clearRet) first = seqPiece(head, *first);
  if (rest.empty() && !escRet) return first;
  std::function<std::optional<CertPiece>(const Assn&)> restF = [&](const Assn& p) {
    return certList(cc, list, from + 1, p);
  };
  auto skipF = [&](const Assn& p) -> std::optional<CertPiece> { return CertPiece{mk(Node{}), p, 0}; };
  std::function<std::optional<CertPiece>(const Assn&)> guarded = restF;
  for (std::size_t flag : {escCnt, escRet ? cc.ret : CertCtx::none}) {
    if (flag == CertCtx::none) continue;
    auto inner = guarded;
    guarded = [&, flag, inner](const Assn& p) {
      return certIfThen(cc, PExp{cert::unitVec(flag), 0}, 0, inner, skipF, p);
    };
  }
  if (rest.empty() && escRet) return first;
  std::optional<CertPiece> r = guarded(first->post);
  if (!r) return std::nullopt;
  return seqPiece(*first, *r);
}

cert::NodeP Analyzer::deadCode(CertCtx& cc, const std::function<std::optional<CertPiece>()>& lower) {
  if (!opts_.minic) return nullptr;
  std::string fail = cc.fail;
  ++cc.inDead;
  std::optional<CertPiece> p = lower();
  --cc.inDead;
  cc.fail = fail;
  return p ? p->node : nullptr;
}

// In the second attempt (`preferSize`), the join of two arms also tries the sums of two
// facts of an arm on the variables the arms write: arms that swap two values (`x3 = x1,
// x4 = x2` and `x3 = x2, x4 = x1`) agree only on the sum (`x3 + x4 = x1 + x2`).
void Analyzer::armSums(const CertPiece& b1, const CertPiece& b2, cert::Assn& cands) const {
  std::vector<std::vector<std::size_t>> mods;
  for (const cert::FunJson& f : certFuns_) mods.push_back(f.mods);
  std::vector<std::size_t> ws = cert::writes(*b1.node, mods);
  for (std::size_t x : cert::writes(*b2.node, mods)) ws.push_back(x);
  // And the hull of the arms' intervals of each written variable (`x = m1` or `x = m2`).
  std::sort(ws.begin(), ws.end());
  ws.erase(std::unique(ws.begin(), ws.end()), ws.end());
  for (std::size_t x : ws) {
    const PExp px{cert::unitVec(x), 0}, nx{cert::vsmul(-1, cert::unitVec(x)), 0};
    std::optional<std::int64_t> h1 = cert::upperBound(b1.post, px), h2 = cert::upperBound(b2.post, px);
    if (h1 && h2) cands.push_back(Lin{px.sv, {}, -std::max(*h1, *h2)});
    std::optional<std::int64_t> l1 = cert::upperBound(b1.post, nx), l2 = cert::upperBound(b2.post, nx);
    if (l1 && l2) cands.push_back(Lin{nx.sv, {}, -std::max(*l1, *l2)});
  }
  for (const Assn* arm : {&b1.post, &b2.post}) {
    Assn on;
    for (const Lin& e : *arm)
      if (std::any_of(ws.begin(), ws.end(), [&](std::size_t x) { return cert::coeff(e.sv, x) != 0; }))
        on.push_back(e);
    if (on.size() > 12) continue;
    for (std::size_t a = 0; a < on.size(); ++a)
      for (std::size_t b = a + 1; b < on.size(); ++b)
        cands.push_back(Lin{cert::vadd(on[a].sv, on[b].sv), cert::vadd(on[a].lv, on[b].lv), on[a].c + on[b].c});
  }
}

std::optional<Analyzer::CertPiece> Analyzer::certIfThen(
    CertCtx& cc, const cert::PExp& g, std::uint64_t w,
    const std::function<std::optional<CertPiece>(const cert::Assn&)>& thenF,
    const std::function<std::optional<CertPiece>(const cert::Assn&)>& elseF, const cert::Assn& pre,
    bool eq) {
  Assn pre1 = pre, pre2 = pre;
  // An equality `g = 0` (Lean `iteEq`): the then branch is given `-g <= 0` and `g <= 0`, the
  // else branch the precondition and, if it gives a sign of `g`, `g >= 1` or `g <= -1`.
  std::optional<bool> sgn;
  Farkas sgnCert;
  if (eq) {
    pre1.insert(pre1.begin(), cert::toLin(g));
    pre1.insert(pre1.begin(), cert::nonnegLin(g));
    if (std::optional<Farkas> c = cert::farkas(pre, cert::nonnegLin(g))) {
      sgn = true;
      sgnCert = *c;
      pre2.insert(pre2.begin(), cert::neLin(g));
    } else if (std::optional<Farkas> c2 = cert::farkas(pre, cert::toLin(g))) {
      sgn = false;
      sgnCert = *c2;
      pre2.insert(pre2.begin(), cert::neNegLin(g));
    }
  } else {
    pre1.insert(pre1.begin(), cert::toLin(g));
    pre2.insert(pre2.begin(), cert::negLin(g));
  }
  auto branch = [&](const std::function<std::optional<CertPiece>(const Assn&)>& f,
                    const Assn& p) -> std::optional<CertPiece> {
    if (!cert::feasible(p))
      if (auto d = deadNode(p, deadCode(cc, [&] { return f(p); }))) return CertPiece{*d, {Lin{{}, {}, 1}}, 0};
    return f(p);
  };
  std::optional<CertPiece> b1 = branch(thenF, pre1);
  if (!b1) return std::nullopt;
  std::optional<CertPiece> b2 = branch(elseF, pre2);
  if (!b2) return std::nullopt;
  bool dead1 = b1->node->kind == Node::Dead, dead2 = b2->node->kind == Node::Dead;
  Assn join;
  if (dead1) join = b2->post;
  else if (dead2) join = b1->post;
  else {
    Assn cands = b1->post;
    cands.insert(cands.end(), b2->post.begin(), b2->post.end());
    for (const Assn& h : cc.hints) cands.insert(cands.end(), h.begin(), h.end());
    if (cc.preferSize) armSums(*b1, *b2, cands);
    for (const Lin& e : cert::normalize(cands))
      if (cert::farkas(b1->post, e) && cert::farkas(b2->post, e)) join.push_back(e);
  }
  auto wrap = [&](CertPiece& b, const Assn& p) -> std::optional<NodeP> {
    if (b.node->kind == Node::Dead) return b.node;
    std::optional<std::vector<Farkas>> qc = cert::farkasAll(b.post, join);
    if (!qc) return std::nullopt;
    return weaken(p, identityCerts(p), b.bound, b.post, *qc, b.node);
  };
  // At the end of the body of a case of a loop with cases (`endTail`), each branch is an end of
  // its own, with its own postcondition (Lean `checkEnd`): the writer proves the invariant and
  // the transitions there, on each path, instead of after the join.
  const bool ends = cc.endTail && !eq;
  auto asEnd = [&](CertPiece& b, const Assn& p) -> NodeP {
    if (b.node->kind == Node::Dead || cert::hasEnds(*b.node)) return b.node;
    Node e;
    e.kind = Node::Weaken;
    e.pre = p;
    e.preCerts = identityCerts(p);
    e.bound = b.bound;
    e.post = b.post;
    e.c1 = b.node;
    e.isEnd = true;
    return mk(e);
  };
  std::optional<NodeP> n1 = ends ? std::optional<NodeP>(asEnd(*b1, pre1)) : wrap(*b1, pre1);
  std::optional<NodeP> n2 = ends ? std::optional<NodeP>(asEnd(*b2, pre2)) : wrap(*b2, pre2);
  if (!n1 || !n2) return cc.failed("internal: join"), std::nullopt;
  Node n;
  n.kind = eq ? Node::IteEq : Node::Ite;
  n.w = w;
  n.a = g;
  n.hasNe = sgn.has_value();
  n.sT = sgn.value_or(true);
  n.sgnCert = sgnCert;
  n.b1 = b1->bound;
  n.b2 = b2->bound;
  n.c1 = *n1;
  n.c2 = *n2;
  return CertPiece{mk(n), join, cert::SB(w) + cert::smax(b1->bound, b2->bound)};
}

std::optional<Analyzer::CertPiece> Analyzer::certSwitch(CertCtx& cc, const SwitchStmt* ss,
                                                       const cert::Assn& pre) {
  if (ss->getInit() || ss->getConditionVariable())
    return cc.failed("switch with an initialiser or a condition variable"), std::nullopt;
  Scan sc = scanOf(ss->getCond(), cc.var);
  if (sc.writes) return cc.failed("switch test with an assignment"), std::nullopt;
  CertPiece acc{mk(Node{}), pre, 0};
  if (sc.calls) {
    std::optional<CertPiece> c = certCallsIn(cc, ss->getCond(), pre);
    if (!c) return std::nullopt;
    acc = *c;
  }
  {
    Node t;
    t.kind = Node::Havoc;
    t.w = costOf(ss->getCond()) + w_.branch;
    t.x = cc.dummy;
    acc = seqPiece(acc, CertPiece{mk(t), acc.post, t.w});
  }
  // Case groups: the statements from one label to the next. Each group runs or not,
  // nondeterministically: this covers every entry label and every fall-through, and
  // costs the sum of the cases, like the analysis.
  const auto* body = dyn_cast<CompoundStmt>(ss->getBody());
  if (!body) return cc.failed("switch without a block"), std::nullopt;
  std::vector<std::vector<const Stmt*>> groups;
  for (const Stmt* st : body->body()) {
    if (const auto* sw = dyn_cast<SwitchCase>(st)) {
      const Stmt* sub = sw->getSubStmt();
      while (const auto* inner = dyn_cast_or_null<SwitchCase>(sub)) sub = inner->getSubStmt();
      groups.push_back({});
      if (sub) groups.back().push_back(sub);
    } else if (!groups.empty()) {
      groups.back().push_back(st);
    }
  }
  struct CaseScan : RecursiveASTVisitor<CaseScan> {
    bool nested = false;
    bool TraverseSwitchStmt(SwitchStmt*) { return true; }
    bool VisitCaseStmt(CaseStmt*) { nested = true; return false; }
    bool VisitDefaultStmt(DefaultStmt*) { nested = true; return false; }
  };
  for (const auto& g : groups)
    for (const Stmt* st : g) {
      CaseScan cs;
      cs.TraverseStmt(const_cast<Stmt*>(st));
      if (cs.nested) return cc.failed("case label inside a nested statement"), std::nullopt;
    }
  // The unknown test of the groups: a variable of its own per `switch` nesting depth
  // (`?case<s>`), a ghost variable of the mini-C source (Lean `JStmt.switch`).
  std::size_t swDepth = 0;
  for (const CertCtx::Exit& x : cc.exits) swDepth += !x.loop;
  const std::size_t caseVar = cc.flagVar(cc.prefix + "?case" + std::to_string(swDepth));
  cc.exits.push_back(CertCtx::Exit{});
  for (const auto& g : groups) {
    Assn chosen = cert::eliminate(acc.post, caseVar);
    std::optional<std::vector<Farkas>> pc = cert::farkasAll(acc.post, chosen);
    if (!pc) { cc.exits.pop_back(); return cc.failed("internal: choice"), std::nullopt; }
    Node h;
    h.kind = Node::Havoc;
    h.x = caseVar;
    acc = seqPiece(acc, CertPiece{weaken(chosen, *pc, 0, chosen, identityCerts(chosen), mk(h)), chosen, 0});
    std::optional<CertPiece> c = certIfThen(
        cc, PExp{cert::unitVec(caseVar), 0}, 0,
        [&](const Assn& p) { return certList(cc, g, 0, p); },
        [&](const Assn& p) -> std::optional<CertPiece> { return CertPiece{mk(Node{}), p, 0}; }, acc.post);
    if (!c) { cc.exits.pop_back(); return std::nullopt; }
    acc = seqPiece(acc, *c);
  }
  cc.exits.pop_back();
  return acc;
}

bool Analyzer::certTestList(CertCtx& cc, const Expr* e, std::vector<cert::PExp>& out, bool& nondet,
                            std::optional<cert::PExp>* ne) {
  if (!e) return true;  // no test: true
  if (std::optional<std::int64_t> v = constantValue(e)) {
    if (*v == 0) out.push_back(PExp{{}, 1});  // false: 1 <= 0
    return true;
  }
  const Expr* x = e->IgnoreParenImpCasts();
  if (const auto* bo = dyn_cast<BinaryOperator>(x); bo && bo->getOpcode() == BO_LAnd)
    return certTestList(cc, bo->getLHS(), out, nondet, ne) && certTestList(cc, bo->getRHS(), out, nondet, ne);
  if (std::optional<PExp> g = certTest(cc, e)) {
    out.push_back(*g);
    return true;
  }
  // `a == b` (affine sides): `a - b <= 0` and `b - a <= 0`. `a != b` or `!(a == b)`: the
  // difference `a - b` for a `whileNe` loop (`ne`, the first one only).
  {
    const Expr* y = x;
    bool negated = false;
    if (const auto* uo = dyn_cast<UnaryOperator>(y); uo && uo->getOpcode() == UO_LNot) {
      y = uo->getSubExpr()->IgnoreParenImpCasts();
      negated = true;
    }
    if (const auto* eq = dyn_cast<BinaryOperator>(y); eq && eq->isEqualityOp()) {
      auto a = certAffine(cc, eq->getLHS()), b = certAffine(cc, eq->getRHS());
      std::optional<PExp> diff = a && b ? addP(*a, *b, -1) : std::nullopt;
      bool isEq = (eq->getOpcode() == BO_EQ) != negated;
      if (diff) {
        trimP(*diff);
        if (isEq) {
          out.push_back(*diff);
          if (std::optional<PExp> m = scaleP(*diff, -1)) {
            trimP(*m);
            out.push_back(*m);
            return true;
          }
          out.pop_back();
        } else if (ne && !*ne) {
          *ne = *diff;
          return true;
        }
      }
    }
  }
  nondet = true;  // a conjunct the fragment cannot express: an unknown boolean
  return true;
}

std::optional<Analyzer::CertPiece> Analyzer::certIf(CertCtx& cc, const IfStmt* is,
                                                   const std::vector<const Stmt*>& thenList,
                                                   const std::vector<const Stmt*>& elseList,
                                                   const cert::Assn& pre) {
  if (is->getInit() || is->getConditionVariable() || is->isConsteval() || is->isConstexpr())
    return cc.failed("if with an initialiser, a condition variable or constexpr"), std::nullopt;
  Scan sc = scanOf(is->getCond(), cc.var);
  if (sc.writes) {
    // `if (v++ > e) a else b`: `v = v + 1; if (v - 1 > e) a else b`, as the exporter writes it.
    minic::MovedScope moved(movedNow);
    bool any = false;
    std::optional<CertPiece> u = certUpdates(cc, is->getCond(), true, moved, any, pre);
    if (!u) return std::nullopt;
    if (any) {
      std::optional<CertPiece> i = certIf(cc, is, thenList, elseList, u->post);
      if (!i) return std::nullopt;
      return seqPiece(*u, *i);
    }
  }
  if (sc.writes) return cc.failed("test with an assignment"), std::nullopt;
  auto thenG = [&](const Assn& p) { return certList(cc, thenList, 0, p); };
  auto elseG = [&](const Assn& p) { return certList(cc, elseList, 0, p); };
  if (const BinaryOperator* bo = minic::guardedCalls(is); bo && elseList.empty()) {
    // `if (a && b) s`, the calls of `b` only when `a` holds: `if (a) { calls of b; if (b) s }`,
    // as the exporter writes it (`minic::guardedCalls`).
    BranchF inner = [&](const Assn& q) -> std::optional<CertPiece> {
      std::optional<CertPiece> c = certCallsIn(cc, bo->getRHS(), q);
      if (!c) return std::nullopt;
      std::optional<CertPiece> t = certCond(cc, bo->getRHS(), 0, thenG, elseG, c->post);
      if (!t) return std::nullopt;
      return seqPiece(*c, *t);
    };
    return certCond(cc, bo->getLHS(), costOf(is->getCond()) + w_.branch, inner, elseG, pre);
  }
  std::optional<CertPiece> calls;
  if (sc.calls) {
    calls = certCallsIn(cc, is->getCond(), pre);
    if (!calls) return std::nullopt;
  }
  const Assn& pre0 = calls ? calls->post : pre;
  std::uint64_t w = costOf(is->getCond()) + w_.branch;
  auto thenF = [&](const Assn& p) { return certList(cc, thenList, 0, p); };
  auto elseF = [&](const Assn& p) { return certList(cc, elseList, 0, p); };
  std::optional<CertPiece> out = certCond(cc, is->getCond(), w, thenF, elseF, pre0);
  if (!out) return std::nullopt;
  if (calls) return seqPiece(*calls, *out);
  return out;
}

// The lowering of a test, as mini-C's `lowerCond` lowers the test the exporter writes
// (`MiniC.cpp`, `ifCond`): `a && b` tests `a`, then `b` if `a` holds; `a || b` tests `a`, then
// `b` if `a` fails; `a == b` is `a <= b && a >= b`, one node `iteEq`; `!e` is one test if it has a guard, else `e`
// with the branches exchanged; a comparison of affine values is one test; any other test
// (and a part with a field that is not followed, a dereference, an array element or a call, which the exporter
// writes as unknown values) is a choice of `cc.choice`, made where it is tested. The first
// test has weight `w`, the others weight 0.
std::optional<Analyzer::CertPiece> Analyzer::certCond(CertCtx& cc, const Expr* e, std::uint64_t w,
                                                     const BranchF& thenF, const BranchF& elseF,
                                                     const cert::Assn& pre) {
  auto plain = [&cc](const Expr* x) {
    struct V : RecursiveASTVisitor<V> {
      const CertCtx* cc = nullptr;
      bool ok = true;
      bool TraverseMemberExpr(MemberExpr* m) {  // (but a field that is a variable, `minic::Inputs::fields`)
        auto k = fieldOf(m);
        if (!k || !cc->fieldVar.count(*k) || !certInt(k->second->getType())) ok = false;
        return ok;
      }
      bool TraverseBinaryOperator(BinaryOperator* b) {  // (a moved assignment is its variable)
        return movedNow.count(b) ? true : RecursiveASTVisitor::TraverseBinaryOperator(b);
      }
      bool TraverseCompoundAssignOperator(CompoundAssignOperator* b) {
        return movedNow.count(b) ? true : RecursiveASTVisitor::TraverseCompoundAssignOperator(b);
      }
      bool VisitArraySubscriptExpr(ArraySubscriptExpr*) { ok = false; return false; }
      bool VisitCallExpr(CallExpr*) { ok = false; return false; }
      bool VisitUnaryOperator(UnaryOperator* u) {
        if (u->getOpcode() == UO_Deref) ok = false;
        return ok;
      }
    } v;
    v.cc = &cc;
    v.TraverseStmt(const_cast<Expr*>(x));
    return v.ok;
  };
  // `a == b` as the exporter's `a <= b && a >= b` (`b` absent: 0): one node `iteEq` (mini-C's
  // `lowerCond`), its else branch certified once; one unknown test (one choice, the
  // exporter's `other`) if a side is not affine.
  auto eqCase = [&](const Expr* l, const Expr* r, const BranchF& t, const BranchF& f) {
    std::optional<PExp> a, b;
    if (plain(l) && (!r || plain(r))) {
      a = certAffine(cc, l);
      b = r ? certAffine(cc, r) : std::optional<PExp>(PExp{});
    }
    std::optional<PExp> g1 = a && b ? addP(*a, *b, -1) : std::nullopt;
    std::optional<PExp> g2 = a && b ? addP(*b, *a, -1) : std::nullopt;
    if (!g1 || !g2) return certLeaf(cc, std::nullopt, w, t, f, pre);
    trimP(*g1);
    return certIfThen(cc, *g1, w, t, f, pre, true);
  };
  const Expr* x = e->IgnoreParenImpCasts();
  // An integer as a test (`if (v)`, not a comparison or a logical operator): `!(v == 0)`, as
  // the exporter writes it.
  if (minic::integerTest(x)) return eqCase(x, nullptr, elseF, thenF);
  if (const auto* bo = dyn_cast<BinaryOperator>(x)) {
    if (bo->getOpcode() == BO_NE) return eqCase(bo->getLHS(), bo->getRHS(), elseF, thenF);
    if (bo->getOpcode() == BO_LAnd) {
      BranchF inner = [&](const Assn& q) { return certCond(cc, bo->getRHS(), 0, thenF, elseF, q); };
      return certCond(cc, bo->getLHS(), w, inner, elseF, pre);
    }
    if (bo->getOpcode() == BO_LOr) {
      BranchF inner = [&](const Assn& q) { return certCond(cc, bo->getRHS(), 0, thenF, elseF, q); };
      return certCond(cc, bo->getLHS(), w, thenF, inner, pre);
    }
    if (bo->getOpcode() == BO_EQ) return eqCase(bo->getLHS(), bo->getRHS(), thenF, elseF);
  }
  if (const auto* uo = dyn_cast<UnaryOperator>(x); uo && uo->getOpcode() == UO_LNot) {
    if (plain(x))
      if (std::optional<PExp> g = certTest(cc, x)) return certLeaf(cc, g, w, thenF, elseF, pre);
    return certCond(cc, uo->getSubExpr(), w, elseF, thenF, pre);
  }
  std::optional<PExp> g = plain(x) ? certTest(cc, x) : std::nullopt;
  return certLeaf(cc, g, w, thenF, elseF, pre);
}

// One test of `certCond`: `if (g <= 0)`, or, without a guard, a choice of `cc.choice` and
// `if (choice <= 0)` (mini-C `condLeaf`).
std::optional<Analyzer::CertPiece> Analyzer::certLeaf(CertCtx& cc, const std::optional<cert::PExp>& g,
                                                     std::uint64_t w, const BranchF& thenF,
                                                     const BranchF& elseF, const cert::Assn& pre) {
  if (g) return certIfThen(cc, *g, w, thenF, elseF, pre);
  Assn start = cert::eliminate(pre, cc.choice);
  std::optional<std::vector<Farkas>> pc = cert::farkasAll(pre, start);
  if (!pc) return cc.failed("internal: choice"), std::nullopt;
  Node h;
  h.kind = Node::Havoc;
  h.x = cc.choice;
  CertPiece choose{weaken(start, *pc, 0, start, identityCerts(start), mk(h)), start, 0};
  std::optional<CertPiece> t = certIfThen(cc, PExp{cert::unitVec(cc.choice), 0}, w, thenF, elseF, start);
  if (!t) return std::nullopt;
  return seqPiece(choose, *t);
}

namespace {
/// The `v++`, `v--`, `++v` or `--v` (v tracked) on one side of a loop test that is one
/// comparison with no write, call or mention of `v` on its other side; else null.
const UnaryOperator* testIncOf(const Expr* cond, const std::map<const VarDecl*, std::size_t>& vars) {
  const auto* bo = cond ? dyn_cast<BinaryOperator>(cond->IgnoreParenImpCasts()) : nullptr;
  if (!bo || !bo->isComparisonOp()) return nullptr;
  for (const Expr* side : {bo->getLHS(), bo->getRHS()}) {
    const auto* uo = dyn_cast<UnaryOperator>(side->IgnoreParenImpCasts());
    const auto* dr = uo && uo->isIncrementDecrementOp()
                         ? dyn_cast<DeclRefExpr>(uo->getSubExpr()->IgnoreParenImpCasts()) : nullptr;
    const auto* v = dr ? dyn_cast<VarDecl>(dr->getDecl()) : nullptr;
    if (!v || !vars.count(v)) continue;
    const Expr* other = side == bo->getLHS() ? bo->getRHS() : bo->getLHS();
    Scan so = scanOf(other, vars);
    struct Mentions : RecursiveASTVisitor<Mentions> {
      const VarDecl* v = nullptr;
      bool any = false;
      bool VisitDeclRefExpr(DeclRefExpr* d) { if (d->getDecl() == v) any = true; return true; }
    } m;
    m.v = v;
    m.TraverseStmt(const_cast<Expr*>(other));
    if (!so.writes && !so.calls && !m.any) return uo;
  }
  return nullptr;
}
}  // namespace

std::optional<Analyzer::CertPiece> Analyzer::certLoop(CertCtx& cc, const Stmt* loop, const Expr* cond,
                                                     const Stmt* body, const Expr* inc,
                                                     const cert::Assn& pre) {
  // an inner loop is not an end of the enclosing case: its own body joins as usual
  struct TailGuard {
    bool& flag;
    bool old;
    ~TailGuard() { flag = old; }
  } tailGuard{cc.endTail, cc.endTail};
  cc.endTail = false;
  cc.neUnsigned.reset();
  std::string failBefore = cc.fail;
  // A loop that the analysis bounded once per case of its entry: `if (case) L1 else L2`,
  // the test of weight 0, each copy with the potential of its case.
  if (const LoopPotential* lpp = cc.potFor(loop); lpp && lpp->caseT && lpp->caseF && !cc.potMode) {
    PExp g;
    for (std::size_t i = 0; i < lpp->slots.size() && i < lpp->caseW.size(); ++i) {
      if (lpp->caseW[i] == 0) continue;
      auto it = cc.var.find(lpp->slots[i]);
      if (it == cc.var.end()) return cc.failed("loop case over a variable outside the fragment"), std::nullopt;
      if (g.sv.size() <= it->second) g.sv.resize(it->second + 1, 0);
      g.sv[it->second] += lpp->caseW[i];
    }
    g.c = lpp->caseC;
    trimP(g);
    auto withCase = [&](const LoopPotential* sub) {
      return [&, sub](const Assn& q) -> std::optional<CertPiece> {
        auto saved = cc.potOverride.find(loop);
        const LoopPotential* old = saved == cc.potOverride.end() ? nullptr : saved->second;
        cc.potOverride[loop] = sub;
        std::optional<CertPiece> r = certLoop(cc, loop, cond, body, inc, q);
        if (old) cc.potOverride[loop] = old;
        else cc.potOverride.erase(loop);
        return r;
      };
    };
    return certIfThen(cc, g, 0, withCase(lpp->caseT.get()), withCase(lpp->caseF.get()), pre);
  }
  // A loop with a potential per case (Lean `whileCase`): the case of the entry decides which
  // potential bounds the loop, `if (c <= 0) L else L` with a test of weight 0, both copies
  // the same `whileCase` loop started in a different case.
  if (const LoopPotential* lpp = cc.potFor(loop);
      lpp && lpp->pw && lpp->pwForms.size() == 1 && !cc.pwStart && !cc.potMode) {
    PExp g;
    for (std::size_t i = 0; i < lpp->slots.size() && i < lpp->pwW.size(); ++i) {
      if (lpp->pwW[i] == 0) continue;
      auto it = cc.var.find(lpp->slots[i]);
      if (it == cc.var.end()) return cc.failed("loop case over a variable outside the fragment"), std::nullopt;
      if (g.sv.size() <= it->second) g.sv.resize(it->second + 1, 0);
      g.sv[it->second] += lpp->pwW[i];
    }
    g.c = lpp->pwC;
    trimP(g);
    auto withStart = [&](bool t) {
      return [&, t](const Assn& q) -> std::optional<CertPiece> {
        cc.pwStart = t;
        std::optional<CertPiece> r = certLoopCore(cc, loop, cond, body, inc, q);
        cc.pwStart.reset();
        return r;
      };
    };
    return certIfThen(cc, g, 0, withStart(true), withStart(false), pre);
  }
  // A test `a || b` (each a conjunction of comparisons, no side effect): first as a
  // `whileOr` loop, the body once given `a` and once given `b`.
  if (const auto* bo = cond ? dyn_cast<BinaryOperator>(cond->IgnoreParenImpCasts()) : nullptr;
      bo && bo->getOpcode() == BO_LOr && !cond->HasSideEffects(ctx_) && !cc.inDead && !cc.potMode) {
    cc.orMode = true;
    std::optional<CertPiece> o = certLoopCore(cc, loop, cond, body, inc, pre);
    cc.orMode = false;
    if (o) return o;
    cc.fail = failBefore;
  }
  const std::size_t entryDepth = cc.caseEntryDepth;
  cc.caseEntryDepth = 0;  // not for the loops of the body
  cc.caseEntryForms.clear();
  std::optional<CertPiece> l = certLoopCore(cc, loop, cond, body, inc, pre);
  cc.caseEntryDepth = entryDepth;
  if (!l && entryDepth < cc.caseEntryForms.size() && !cc.inDead && !cc.potMode) {
    // The entry cases of a loop with cases have no common bound: the loop once per side of the
    // next form (the same program, a test of weight 0, dropped by mini-C's normal form), each
    // copy bounded from the cases it can start in; the bound of the two is their maximum.
    const PExp g = cc.caseEntryForms[entryDepth];
    const std::string failSplit = cc.fail;
    cc.fail = failBefore;
    auto copy = [&, entryDepth](const Assn& q) -> std::optional<CertPiece> {
      cc.caseEntryDepth = entryDepth + 1;
      std::optional<CertPiece> r = certLoop(cc, loop, cond, body, inc, q);
      cc.caseEntryDepth = entryDepth;
      return r;
    };
    std::optional<CertPiece> split = certIfThen(cc, g, 0, copy, copy, pre);
    cc.caseEntryForms.clear();
    if (split) return split;
    cc.fail = failSplit;
  }
  cc.caseEntryForms.clear();
  const std::optional<PExp> unsignedDiff = l ? std::nullopt : cc.neUnsigned;
  const std::string failFirst = cc.fail;
  bool splitTried = false;
  if (!l && unsignedDiff && cc.neSplits < 2 && !cc.inDead && !cc.potMode) {
    splitTried = true;
    // `x != y` whose sign is fixed by the entry only: the loop once per sign (the same
    // program: `if (a >= 0) L else L`, the test of weight 0), each copy with its sign.
    PExp a = *unsignedDiff;
    cc.neUnsigned.reset();
    cc.fail = failBefore;
    ++cc.neSplits;
    std::optional<CertPiece> split = certIfThen(
        cc, PExp{cert::vsmul(-1, a.sv), -a.c}, 0,
        [&](const Assn& q) { return certLoop(cc, loop, cond, body, inc, q); },
        [&](const Assn& q) { return certLoop(cc, loop, cond, body, inc, q); }, pre);
    --cc.neSplits;
    if (split) return split;
    cc.fail = failFirst;
  }
  if (!l && unsignedDiff && cc.neSplits == 0 && !cc.inDead && !cc.potMode) {
    // `x != y` whose sign may change from one iteration to the next: the body once per
    // sign of the difference (Lean `whileNeD`); tried only where the other forms failed.
    cc.fail = failBefore;
    cc.neDMode = true;
    l = certLoopCore(cc, loop, cond, body, inc, pre);
    cc.neDMode = false;
    if (!l) cc.fail = failFirst;
  }
  if (std::getenv("CROSSCHECK_GEN_DEBUG") && !l)
    llvm::errs() << "[gen] after the loop's forms: fail=" << cc.fail << " testSplits=" << cc.testSplits
                 << " potMode=" << cc.potMode << "\n";
  if (!l && cond && cc.testSplits == 0 && !cc.inDead && !cc.potMode &&
      (cc.fail.find("not shown positive") != std::string::npos ||
       cc.fail.find("unbounded on entry") != std::string::npos) &&
      !cond->HasSideEffects(ctx_)) {
    // A potential shown positive, or bounded, only once the loop has been entered (`i = 1;
    // while (n > 0 && i >= 1) { ... i = 2i ... }`, `i <= n` true from the first test that
    // passes; `while (0 < x && x < 255)`, `255 - x` bounded where `0 < x`): the loop
    // once per side of a comparison of its test that the entry does not decide (the same
    // program, `if (g <= 0) L else L`, a test of weight 0 that mini-C's normal form drops),
    // each copy with the invariants of its side; where the comparison fails the loop is not
    // entered.
    std::vector<PExp> gs;
    bool nd = false;
    const std::string failNow = cc.fail;
    if (certTestList(cc, cond, gs, nd) && !nd) {
      for (const PExp& g : gs) {
        if (g.sv.empty() || cert::farkas(pre, cert::toLin(g)) ||
            cert::farkas(pre, cert::toLin(PExp{cert::vsmul(-1, g.sv), 1 - g.c})))
          continue;
        cc.fail = failBefore;
        ++cc.testSplits;
        std::optional<CertPiece> split = certIfThen(
            cc, g, 0, [&](const Assn& q) { return certLoop(cc, loop, cond, body, inc, q); },
            [&](const Assn& q) { return certLoop(cc, loop, cond, body, inc, q); }, pre);
        --cc.testSplits;
        if (split) return split;
      }
    }
    cc.fail = failNow;
  }
  if (!l) {
    // As before `whileNeD`: after a split, the enclosing loop does not split on this
    // difference.
    if (splitTried) cc.neUnsigned.reset();
    else cc.neUnsigned = unsignedDiff;
    return std::nullopt;
  }
  Scan sc = scanOf(cond, cc.var);
  const UnaryOperator* ti = l && sc.writes && !sc.calls ? testIncOf(cond, cc.var) : nullptr;
  // (the potential mode: inside the body, except for the loops of `minic::postfixLoopTest`)
  if ((cc.potMode && !minic::postfixLoopTest(cond, body, ctx_)) || !ti || !ti->isPostfix()) return l;
  // `while (v-- > c) b`: the update after the last test, unless the body left the loop
  // (the same flags as in `certLoopCore`, found by name).
  std::vector<std::size_t> exitFlags;
  const std::string nest = std::to_string(cc.loopNest);
  if (jumpsOf(body).brk) exitFlags.push_back(cc.flagVar(cc.prefix + "?break" + nest));
  if (hasReturn(body) && cc.ret != CertCtx::none) exitFlags.push_back(cc.ret);
  auto skipF = [&](const Assn& p) -> std::optional<CertPiece> { return CertPiece{mk(Node{}), p, 0}; };
  std::function<std::optional<CertPiece>(const Assn&)> f = [&](const Assn& q) -> std::optional<CertPiece> {
    // In the potential mode the update costs nothing of its own: the test's weight counts it,
    // as in the exporter's `v = v - 1` of weight 0 (`minic::postfixLoopTest`).
    if (cc.potMode)
      if (std::optional<std::size_t> x = incVar(ti, cc.var))
        return certAssign(cc, 0, *x, PExp{cert::unitVec(*x), (ti->isIncrementOp() ? 1 : -1) * certStep(ti->getSubExpr())}, q);
    return certExpr(cc, ti, q);
  };
  for (std::size_t x : exitFlags) {
    auto inner = f;
    f = [&, x, inner](const Assn& q) { return certIfThen(cc, PExp{cert::unitVec(x), 0}, 0, inner, skipF, q); };
  }
  std::optional<CertPiece> u = f(l->post);
  if (!u) return std::nullopt;
  return seqPiece(*l, *u);
}

std::optional<Analyzer::CertPiece> Analyzer::certLoopCore(CertCtx& cc, const Stmt* loop, const Expr* cond,
                                                         const Stmt* body, const Expr* inc,
                                                         const cert::Assn& pre) {
  const LoopPotential* lpp = cc.potFor(loop);
  // In the potential mode only the analysis' invariants serve (as candidates).
  std::optional<LoopPotential> invOnly;
  if (cc.potMode) {
    invOnly.emplace();
    if (lpp) {
      invOnly->slots = lpp->slots;
      invOnly->invs = lpp->invs;
    }
    lpp = &*invOnly;
  }
  const std::optional<bool> pwStart = cc.pwStart;
  cc.pwStart.reset();  // not for the loops of the body
  // Code that is not reached has no potential; inside a dead node nothing is checked,
  // so the potential 0 serves (the node only records the program).
  static const LoopPotential zeroPotential{};
  if (!lpp && !cc.inDead)
    return cc.failed("loop without a derived potential (annotated or not bounded)"), std::nullopt;
  Scan sc = scanOf(cond, cc.var);
  // A test that is one comparison with `v++`, `v--`, `++v` or `--v` (v tracked) on one
  // side and no write on the other: `while (--v >= c) b` is `v--; while (v >= c) { b; v--; }`
  // and `while (v-- > c) b` is `while (v > c) { v--; b } v--`, the last `v--` unless the
  // body left the loop.
  // In the potential mode, only `while (v-- > e) b` with a body without jumps, as the exporter
  // writes it (`minic::postfixLoopTest`).
  const UnaryOperator* testInc =
      sc.writes && !sc.calls && (!cc.potMode || minic::postfixLoopTest(cond, body, ctx_)) ? testIncOf(cond, cc.var) : nullptr;
  if (sc.writes && !testInc && !cc.potMode) return cc.failed("loop test with an assignment"), std::nullopt;
  const bool incBefore = testInc && testInc->isPrefix(), incAfter = testInc && testInc->isPostfix();
  // Calls in the test (of functions that write no tracked variable): run before the first
  // test and at the end of every iteration that does not leave the loop, as C evaluates
  // the test (calls behind `&&` are run in every case: more cost, never less).
  // The potential mode: a test that is not a conjunction of comparisons is split, as the
  // exporter writes it (`minic::Inputs::splitTests`).
  minic::SplitTest sp;
  if (cc.potMode && cond && !constantValue(cond) && !testInc)
    sp = minic::splitTest(cond, [&](const Expr* e) { return !scanOf(e, cc.var).writes && certAffine(cc, e).has_value(); },
                          [&](const Expr* e) { Scan s = scanOf(e, cc.var); return s.calls || s.writes; });
  const bool split = !sp.nested.empty();
  const bool testCalls = sc.calls && !split;
  std::vector<PExp> gs;
  bool nondet = false;
  cc.incAsVar = testInc;
  std::optional<PExp> neDiff;
  // With `orMode`, a test `a || b` (Lean `whileOr`): the conjunctions of `a` and of `b`, the
  // alternatives, apart from the guards `gs` (the exit flags, shared by both).
  const bool orMode = cc.orMode;
  cc.orMode = false;  // not for the loops of the body
  std::optional<std::pair<std::vector<PExp>, std::vector<PExp>>> alts;
  // The same test for a loop with cases (Lean `whileP`), where an alternative may also be a
  // disequality `e != 0`.
  std::vector<std::pair<std::vector<PExp>, std::optional<PExp>>> orTest;
  bool inFragment;
  if (orMode) {
    const auto* bo = cast<BinaryOperator>(cond->IgnoreParenImpCasts());
    std::vector<PExp> ga, gb;
    bool na = false, nb = false;
    std::optional<PExp> da, db;
    inFragment = certTestList(cc, bo->getLHS(), ga, na, &da) && certTestList(cc, bo->getRHS(), gb, nb, &db) &&
                 !na && !nb && (da || !ga.empty()) && (db || !gb.empty());
    if (inFragment) orTest = {{ga, da}, {gb, db}};
    if (inFragment && !da && !db) alts = std::make_pair(ga, gb);
  } else {
    inFragment = split ? std::all_of(sp.top.begin(), sp.top.end(), [&](const Expr* e) {
                           std::optional<PExp> g = certTest(cc, e);
                           if (g) gs.push_back(*g);
                           return g.has_value();
                         })
                       : certTestList(cc, cond, gs, nondet, &neDiff);
    if (split) gs.insert(gs.begin(), PExp{{}, 0});
  }
  cc.incAsVar = nullptr;
  if (!inFragment) return cc.failed("loop test not in the fragment"), std::nullopt;
  // A disequality `a != 0` of the test (Lean `whileNe`): with the sign that the loop's
  // precondition gives `a` (else `-a`), the guard `1 - a <= 0` first in the list, as the
  // checker puts it (`neLin`); the invariant must keep `a >= 0` (the Houdini candidate
  // made from the first guard below is that fact).
  std::optional<PExp> neGuard;
  // Without a sign: with `neDMode`, the disequality of a `whileNeD` loop (`neD`, not among
  // the guards `gs`; the body runs once given `a >= 1` and once given `a <= -1`).
  std::optional<PExp> neD;
  const bool neDMode = cc.neDMode;
  cc.neDMode = false;  // not for the loops of the body
  const Expr* doTest = cc.doTest;
  cc.doTest = nullptr;
  std::optional<PExp> doG;
  if (doTest && !(doG = certTest(cc, doTest)))
    return cc.failed("do loop test not in the fragment"), std::nullopt;
  // With a potential per case, the disequality stays apart (an atom `ne` of the test of Lean
  // `whileP`), with its sign proved in each case.
  std::optional<PExp> pwNe;
  if (neDiff && lpp && lpp->pw && (pwStart || lpp->pwForms.size() > 1)) {
    pwNe = neDiff;
  } else if (neDiff) {
    auto nonneg = [](const PExp& a) { return Lin{cert::vsmul(-1, a.sv), {}, -a.c}; };
    std::optional<PExp> sgn;
    if (cert::farkas(pre, nonneg(*neDiff))) sgn = neDiff;
    else if (std::optional<PExp> m = scaleP(*neDiff, -1)) {
      trimP(*m);
      if (cert::farkas(pre, nonneg(*m))) sgn = m;
    }
    if (sgn) {
      neGuard = sgn;
      gs.insert(gs.begin(), PExp{cert::vsmul(-1, sgn->sv), 1 - sgn->c});
    } else if (neDMode) {
      neD = neDiff;
    } else {
      nondet = true;  // no sign on entry: an unknown boolean, as before
      cc.neUnsigned = neDiff;
    }
  }
  std::uint64_t w = cond ? costOf(cond) + w_.branch : 0;
  if (auto tw = cc.testWeight.find(loop); tw != cc.testWeight.end()) w = tw->second;

  // The potential, scaled to integer coefficients: pot = D * V, decrease d = D.
  const LoopPotential& lp = lpp ? *lpp : zeroPotential;
  std::int64_t den = std::max<std::int64_t>(1, lp.rank.offset.den);
  for (const Rational& q : lp.rank.weights) den = std::lcm(den, std::max<std::int64_t>(1, q.den));
  PExp pot;
  for (std::size_t i = 0; i < lp.slots.size() && i < lp.rank.weights.size(); ++i) {
    const Rational& q = lp.rank.weights[i];
    if (q.num == 0) continue;
    auto it = cc.var.find(lp.slots[i]);
    if (it == cc.var.end()) return cc.failed("potential over a variable outside the fragment"), std::nullopt;
    if (pot.sv.size() <= it->second) pot.sv.resize(it->second + 1, 0);
    pot.sv[it->second] += q.num * (den / q.den);
  }
  pot.c = lp.rank.offset.num * (den / lp.rank.offset.den);
  trimP(pot);
  std::uint64_t dA = static_cast<std::uint64_t>(den);
  std::size_t j = cc.depth;
  // Once the search budget is spent, no more candidates in the enclosing potentials:
  // they lower loop bodies again (the bound may be the product instead of the sum).
  if (cc.ghostSym && !searchBudgetLeft()) cc.ghostSym = false;

  // Jumps out of the body become flags tested by the loop: break, continue, return.
  JumpScan js = jumpsOf(body);
  bool rets = hasReturn(body);
  CertCtx::Exit ex;
  ex.loop = true;
  // Named by the nesting depth of the loop (0: in no other loop), which the mini-C
  // exporter computes from the syntax.
  const std::string nest = std::to_string(cc.loopNest);
  if (js.brk || doTest || split) ex.brk = cc.flagVar(cc.prefix + "?break" + nest);
  if (js.cnt) ex.cnt = cc.flagVar(cc.prefix + "?continue" + nest);
  if (rets && cc.ret == CertCtx::none) cc.ret = cc.flagVar(cc.prefix + "?return");
  std::size_t choiceVar = nondet ? cc.freshVar(cc.prefix + "?test" + std::to_string(j)) : CertCtx::none;
  std::vector<std::size_t> exitFlags;
  if (ex.brk != CertCtx::none) exitFlags.push_back(ex.brk);
  if (rets) exitFlags.push_back(cc.ret);
  std::size_t nC = gs.size();  // conjuncts of the C test
  for (std::size_t f : exitFlags) gs.push_back(PExp{cert::unitVec(f), 0});
  if (nondet) gs.push_back(PExp{cert::unitVec(choiceVar), 0});
  if (gs.empty() && !neD && !alts && !pwNe && orTest.empty()) return cc.failed("loop without a test or a break"), std::nullopt;
  // One test (a C conjunct, or the flag of a loop without a test): Lean `while`, as mini-C lowers it.
  bool single = gs.size() == 1 && !nondet;

  // Prologue: flags cleared, the unknown part of the test chosen.
  CertPiece prolog{mk(Node{}), pre, 0};
  auto then = [&](std::optional<CertPiece> p) {
    if (!p) return false;
    prolog = seqPiece(prolog, *p);
    return true;
  };
  for (std::size_t f : exitFlags)
    if (!then(certAssign(cc, 0, f, PExp{{}, 0}, prolog.post))) return std::nullopt;
  if (testCalls && !then(certCallsIn(cc, cond, prolog.post))) return std::nullopt;
  if (incBefore && !then(certExpr(cc, testInc, prolog.post))) return std::nullopt;
  if (nondet && !then(certAssign(cc, 0, choiceVar, std::nullopt, prolog.post))) return std::nullopt;
  const Assn& entry = prolog.post;

  std::vector<const Stmt*> stmts = flatten(body);
  bool bodyLoops = false;
  {
    LoopScan ls;
    ls.TraverseStmt(const_cast<Stmt*>(body));
    bodyLoops = ls.found;
  }
  auto skipF = [&](const Assn& p) -> std::optional<CertPiece> { return CertPiece{mk(Node{}), p, 0}; };
  auto runBody1 = [&](const Assn& p, const Assn& hint) -> std::optional<CertPiece> {
    ++cur().lowerings;
    ++cc.depth;
    ++cc.loopNest;
    cc.exits.push_back(ex);
    cc.hints.push_back(hint);
    CertPiece acc{mk(Node{}), p, 0};
    bool ok = true;
    auto add = [&](std::optional<CertPiece> q) {
      if (!q) { ok = false; return; }
      acc = seqPiece(acc, *q);
    };
    if (incAfter) {
      std::optional<std::size_t> x = cc.potMode ? incVar(testInc, cc.var) : std::nullopt;
      add(x ? certAssign(cc, 0, *x, PExp{cert::unitVec(*x), (testInc->isIncrementOp() ? 1 : -1) * certStep(testInc->getSubExpr())}, acc.post)
            : certExpr(cc, testInc, acc.post));
    }
    if (ok && ex.cnt != CertCtx::none) add(certAssign(cc, 0, ex.cnt, PExp{{}, 0}, acc.post));
    if (ok && split) {
      BranchF f = [&](const Assn& q) { return certList(cc, stmts, 0, q); };
      BranchF out = [&](const Assn& q) { return certAssign(cc, 0, ex.brk, PExp{{}, 1}, q); };
      for (std::size_t k = sp.nested.size(); k-- > 0;) {
        const Expr* e = sp.nested[k];
        f = [&cc, this, e, f, out](const Assn& q) -> std::optional<CertPiece> {
          // `v-- > e`: the update, then the comparison of the old value.
          minic::MovedScope moved(movedNow);
          bool any = false;
          std::optional<CertPiece> u = certUpdates(cc, e, true, moved, any, q);
          if (!u) return std::nullopt;
          if (scanOf(e, cc.var).writes) return cc.failed("loop test with an assignment"), std::nullopt;
          CertPiece pre = *u;
          const bool calls = scanOf(e, cc.var).calls;
          if (calls) {
            std::optional<CertPiece> c = certCallsIn(cc, e, u->post);
            if (!c) return std::nullopt;
            pre = any ? seqPiece(*u, *c) : *c;
          }
          std::optional<CertPiece> r = certCond(cc, e, 0, f, out, pre.post);
          if (!r || (!calls && !any)) return r;
          return seqPiece(pre, *r);
        };
      }
      add(f(acc.post));
    }
    else if (ok)
      add(certList(cc, stmts, 0, acc.post));
    if (ok && doTest) {
      // `if (!test) break;` at the end of the body, unless the body left the loop: the
      // test's cost, and the break flag set when it fails.
      const PExp& g = *doG;
      const std::uint64_t tw = costOf(doTest) + w_.branch;
      std::function<std::optional<CertPiece>(const Assn&)> testF;
      auto setBrk = [&](const Assn& q) { return certAssign(cc, 0, ex.brk, PExp{{}, 1}, q); };
      testF = [&](const Assn& q) { return certIfThen(cc, g, tw, skipF, setBrk, q); };
      for (std::size_t f : exitFlags) {
        auto inner = testF;
        testF = [&, f, inner](const Assn& q) {
          return certIfThen(cc, PExp{cert::unitVec(f), 0}, 0, inner, skipF, q);
        };
      }
      add(testF(acc.post));
    }
    if (ok && inc) {
      // The increment runs unless the body left the loop (continue does run it).
      std::function<std::optional<CertPiece>(const Assn&)> incF = [&](const Assn& q) {
        return certExpr(cc, inc, q);
      };
      for (std::size_t f : exitFlags) {
        auto inner = incF;
        incF = [&, f, inner](const Assn& q) {
          return certIfThen(cc, PExp{cert::unitVec(f), 0}, 0, inner, skipF, q);
        };
      }
      add(incF(acc.post));
    }
    if (ok && (testCalls || incBefore)) {
      // The test's calls or update, unless the body left the loop (break, return).
      std::function<std::optional<CertPiece>(const Assn&)> callF = [&](const Assn& q) {
        return testCalls ? certCallsIn(cc, cond, q) : certExpr(cc, testInc, q);
      };
      for (std::size_t f : exitFlags) {
        auto inner = callF;
        callF = [&, f, inner](const Assn& q) {
          return certIfThen(cc, PExp{cert::unitVec(f), 0}, 0, inner, skipF, q);
        };
      }
      add(callF(acc.post));
    }
    if (ok && nondet) add(certAssign(cc, 0, choiceVar, std::nullopt, acc.post));
    cc.hints.pop_back();
    cc.exits.pop_back();
    --cc.depth;
    --cc.loopNest;
    if (!ok) return std::nullopt;
    return acc;
  };
  // With `neD`: the body once given `a >= 1` and once given `a <= -1`, joined like the two
  // branches of a test of weight 0 (the children are the bodies of a `whileNeD` node).
  // With `alts` (`whileOr`), the same with the conjunctions of the two alternatives.
  auto altLins = [&](bool first) {
    Assn a;
    if (alts)
      for (const PExp& g : first ? alts->first : alts->second) a.push_back(cert::toLin(g));
    else
      a.push_back(first ? Lin{cert::vsmul(-1, neD->sv), {}, 1 - neD->c} : Lin{neD->sv, {}, neD->c + 1});
    return a;
  };
  const bool twoBodies = neD.has_value() || alts.has_value();
  // With a test `a || b` that has a disequality: its alternatives as linear constraints (a
  // disequality gives two).
  std::vector<Assn> orAlts;
  if (!alts)
    for (const auto& [g, ne] : orTest) {
      Assn a;
      for (const PExp& e : g) a.push_back(cert::toLin(e));
      if (!ne) { orAlts.push_back(a); continue; }
      Assn a1 = a, a2 = a;
      a1.insert(a1.begin(), cert::negLin(*ne));           // e >= 1
      a2.insert(a2.begin(), Lin{ne->sv, {}, ne->c + 1});  // e <= -1
      orAlts.push_back(a1);
      orAlts.push_back(a2);
    }
  auto runBody = [&](const Assn& p, const Assn& hint) -> std::optional<CertPiece> {
    // A body that the invariant and the test do not let run (a loop not entered in its case of
    // the entry): a dead node around its lowering, as for a branch (`certIfThen`); the checker
    // accepts it with any postcondition (Lean `check` of `dead`: the premise is contradictory),
    // so it states the one asked for (`hint`: the candidates, or the decrease of the potential).
    if (!cert::feasible(p))
      if (auto d = deadNode(p, deadCode(cc, [&] { return runBody1(p, hint); })))
        return CertPiece{*d, hint, 0};
    if (!twoBodies && !orAlts.empty()) {
      // For the search of invariants only (a loop with cases lowers its bodies itself): the
      // body once per alternative of the test, the postconditions joined.
      std::vector<CertPiece> bs;
      std::vector<Assn> ps;
      for (const Assn& a : orAlts) {
        Assn pa = a;
        pa.insert(pa.end(), p.begin(), p.end());
        if (!cert::feasible(pa)) continue;
        std::optional<CertPiece> b = runBody1(pa, hint);
        if (!b) return std::nullopt;
        bs.push_back(*b);
        ps.push_back(pa);
      }
      if (bs.empty()) return runBody1(p, hint);
      Assn cands = hint;
      for (const CertPiece& b : bs) cands.insert(cands.end(), b.post.begin(), b.post.end());
      Assn join;
      for (const Lin& e : cert::normalize(cands))
        if (std::all_of(bs.begin(), bs.end(), [&](const CertPiece& b) { return cert::farkas(b.post, e).has_value(); }))
          join.push_back(e);
      NodeP node;
      cert::SB bound;
      for (std::size_t i = bs.size(); i-- > 0;) {
        std::optional<std::vector<Farkas>> q = cert::farkasAll(bs[i].post, join);
        if (!q) return cc.failed("internal: join"), std::nullopt;
        NodeP wi = weaken(ps[i], identityCerts(ps[i]), bs[i].bound, bs[i].post, *q, bs[i].node);
        if (!node) { node = wi; bound = bs[i].bound; continue; }
        Node n;
        n.kind = Node::Ite;  // a container only
        n.b1 = bs[i].bound;
        n.b2 = bound;
        n.c1 = wi;
        n.c2 = node;
        node = mk(n);
        bound = cert::smax(bs[i].bound, bound);
      }
      return CertPiece{node, join, bound};
    }
    if (!twoBodies) return runBody1(p, hint);
    Assn p1 = p, p2 = p;
    const Assn a1 = altLins(true), a2 = altLins(false);
    p1.insert(p1.begin(), a1.begin(), a1.end());
    p2.insert(p2.begin(), a2.begin(), a2.end());
    std::optional<CertPiece> b1 = runBody1(p1, hint);
    if (!b1) return std::nullopt;
    std::optional<CertPiece> b2 = runBody1(p2, hint);
    if (!b2) return std::nullopt;
    Assn cands = b1->post;
    cands.insert(cands.end(), b2->post.begin(), b2->post.end());
    cands.insert(cands.end(), hint.begin(), hint.end());
    Assn join;
    for (const Lin& e : cert::normalize(cands))
      if (cert::farkas(b1->post, e) && cert::farkas(b2->post, e)) join.push_back(e);
    std::optional<std::vector<Farkas>> q1 = cert::farkasAll(b1->post, join);
    std::optional<std::vector<Farkas>> q2 = cert::farkasAll(b2->post, join);
    if (!q1 || !q2) return cc.failed("internal: join"), std::nullopt;
    Node n;
    n.kind = Node::Ite;
    n.w = 0;
    n.a = neD ? PExp{cert::vsmul(-1, neD->sv), 1 - neD->c} : PExp{};  // a container only
    n.b1 = b1->bound;
    n.b2 = b2->bound;
    n.c1 = weaken(p1, identityCerts(p1), b1->bound, b1->post, *q1, b1->node);
    n.c2 = weaken(p2, identityCerts(p2), b2->bound, b2->post, *q2, b2->node);
    return CertPiece{mk(n), join, cert::smax(b1->bound, b2->bound)};
  };
  auto testLins = [&]() {
    Assn t;
    for (const PExp& g : gs) t.push_back(cert::toLin(g));
    return t;
  };

  // Invariant: Houdini over the constraints known on entry, the guard relaxed by one,
  // and the ranges of the flags.
  Assn cands = cert::normalize(entry);
  if (gs.size() >= 1 && !gs.empty()) {
    Lin relaxed = cert::toLin(gs[0]);
    relaxed.c -= 1;
    Assn one = cert::normalize({relaxed});
    if (!one.empty() && cert::farkas(entry, one[0])) cands.push_back(one[0]);
  }
  for (std::size_t f : exitFlags) {
    cands.push_back(Lin{cert::vsmul(-1, cert::unitVec(f)), {}, 0});  // f >= 0
    cands.push_back(Lin{cert::unitVec(f), {}, -1});                  // f <= 1
  }
  // The analysis' potential is not negative: it proves `pot >= 1` only where the body
  // takes a step (`y < n` or `y < m` before `y++`), the certificate needs a fact at the
  // head; an iteration that leaves by a jump keeps it (`n + m - y >= 0`, then
  // `pot + c (1 - f) >= 1` while no flag is set).
  if (std::optional<Lin> nonneg = [&]() -> std::optional<Lin> {
        Assn one = cert::normalize({Lin{cert::vsmul(-1, pot.sv), {}, -pot.c}});
        if (one.empty() || !cert::farkas(entry, one[0])) return std::nullopt;
        return one[0];
      }())
    cands.push_back(*nonneg);
  // In the second attempt (`preferSize`), the entry's own facts too: a relation that the
  // entry sets and the body keeps (`b = size`, then `b = t` with `t < b`: `b <= size`).
  if (cc.preferSize && entry.size() <= 64) cands.insert(cands.end(), entry.begin(), entry.end());
  // When the loop is lowered again (`tierMode`, below): the interval at the entry of each
  // variable (`y >= -1000` from `y = h`, `h >= -1000`), and, with exit flags, those facts
  // and the entry's on the variables of the potential weakened by a flag, `e - M*f <= 0`
  // (M = 1, 2, 4): they need to hold only while the loop runs (`y >= -1000 - f` when the
  // iteration that breaks leaves `y = h - 1`). Not more: assertions are cut at 64
  // constraints (`cert::eliminate`), and too many candidates lose facts inner loops need.
  std::vector<Assn> tiers{{}};
  const std::uint64_t z3AtStart = cert::z3Calls();
  const int myTier = cc.tierMode;
  cc.tierMode = 0;
  if (myTier != 0) {
    // The entry's facts with its logical variables eliminated (Fourier-Motzkin: the logical
    // variables moved to program slots after the last one), none if it grows past 64 facts.
    auto entryOnProgram = [&]() {
      std::size_t nv = 0, nl = 0;
      for (const Lin& e : entry) nv = std::max(nv, e.sv.size()), nl = std::max(nl, e.lv.size());
      if (nl == 0 || entry.size() > 64) return Assn{};
      Assn m;
      for (Lin e : entry) {
        e.sv.resize(nv + nl, 0);
        for (std::size_t i = 0; i < e.lv.size(); ++i) e.sv[nv + i] = e.lv[i];
        e.lv.clear();
        m.push_back(std::move(e));
      }
      m = cert::normalize(m);
      for (std::size_t i = 0; i < nl; ++i) {
        if (cert::mentions(m, nv + i)) m = cert::normalize(cert::eliminatePlain(m, nv + i));
        if (m.size() > 64) return Assn{};
      }
      return m;
    };
    auto tier = [&](bool potOnly, std::size_t maxBase, std::int64_t maxM) {
      Assn out, ivs;
      for (const auto& [vd, x] : cc.var) {
        if (potOnly && cert::coeff(pot.sv, x) == 0) continue;
        const PExp px{cert::unitVec(x), 0}, nx{cert::vsmul(-1, cert::unitVec(x)), 0};
        if (std::optional<std::int64_t> hi = cert::upperBound(entry, px)) ivs.push_back(Lin{px.sv, {}, -*hi});
        if (std::optional<std::int64_t> lo = cert::upperBound(entry, nx)) ivs.push_back(Lin{nx.sv, {}, -*lo});
      }
      out = ivs;
      if (!exitFlags.empty() && entry.size() <= 64) {
        auto onPot = [&](const Lin& e) {
          for (std::size_t x = 0; x < pot.sv.size(); ++x)
            if (pot.sv[x] != 0 && cert::coeff(e.sv, x) != 0) return true;
          return false;
        };
        // First the facts on the program variables alone: the ranges, the entry's facts
        // without logical variables and what the entry says of the program variables once
        // its logical variables are eliminated (in `symbolic` mode `l < h` may be only
        // `l - h <= g`, `g <= -1`: `l - h + 1 <= 0` weakened by the flag holds after the
        // iteration that breaks, `l - h - g <= 0` does not). Then the entry's facts with
        // logical variables, as long as the base stays within `maxBase` (in `symbolic`
        // mode the entry relates every variable to its logical ones, which crowded these out).
        Assn base;
        for (const Lin& e : ivs) if (onPot(e)) base.push_back(e);
        for (const Lin& e : entry) if (onPot(e) && e.lv.empty()) base.push_back(e);
        for (const Lin& e : entryOnProgram()) if (onPot(e)) base.push_back(e);
        base = cert::normalize(base);
        Assn withLv = base;
        for (const Lin& e : entry) if (onPot(e) && !e.lv.empty()) withLv.push_back(e);
        withLv = cert::normalize(withLv);
        if (withLv.size() <= maxBase) base = std::move(withLv);
        if (base.size() <= maxBase)
          for (const Lin& e : base)
            for (std::size_t f : exitFlags)
              for (std::int64_t m = 1; m <= maxM; m *= 2) {
                Lin w = e;
                if (w.sv.size() <= f) w.sv.resize(f + 1, 0);
                w.sv[f] -= m;
                out.push_back(std::move(w));
              }
      }
      return out;
    };
    tiers = {tier(false, 12, 4)};
  }
  // The sign of the difference of a disequality test, if the entry gives it.
  for (const Expr* ne : sp.nested) {
    const auto* b = dyn_cast<BinaryOperator>(ne);
    if (!b || b->getOpcode() != BO_NE) continue;
    std::optional<PExp> l = certAffine(cc, b->getLHS()), r = certAffine(cc, b->getRHS());
    std::optional<PExp> g = l && r ? addP(*l, *r, -1) : std::nullopt;
    if (!g) continue;
    for (std::int64_t sg : {-1, 1}) {
      Lin e{cert::vsmul(sg, g->sv), {}, sg * g->c};
      if (!cert::farkas(entry, e)) continue;
      cands.push_back(std::move(e));
      // `g` keeps the sign `-sg` and the loop stops on `g == 0` by setting an exit flag `f`:
      // `-sg*g <= U*(1 - f)`, `U` its largest value at the entry, so that `g = 0` once the flag is set.
      const PExp up{cert::vsmul(-sg, g->sv), -sg * g->c};
      if (std::optional<std::int64_t> U = cert::upperBound(entry, up); U && *U > 0)
        for (std::size_t f : exitFlags) {
          Lin l{up.sv, {}, up.c - *U};
          if (l.sv.size() <= f) l.sv.resize(f + 1, 0);
          l.sv[f] += *U;
          if (cert::farkas(entry, l)) cands.push_back(std::move(l));
        }
    }
  }
  // `v++ < e` in the test: `v <= e` at the head, and one more step once the loop has stopped
  // (`v - e - f <= 0` with the break flag `f`), if the entry gives them.
  for (const Expr* te : sp.nested) {
    std::optional<minic::IncTest> t = minic::incTest(te, ctx_);
    if (const auto* u = dyn_cast<UnaryOperator>(te->IgnoreParenImpCasts()); !t && u && incVar(u, cc.var))  // `v--`
      t = minic::IncTest{cast<VarDecl>(cast<DeclRefExpr>(u->getSubExpr()->IgnoreParenImpCasts())->getDecl()),
                         u->isIncrementOp() ? 1 : -1, u->isPrefix(), true, BO_NE, nullptr};
    auto it = t ? cc.var.find(t->v) : cc.var.end();
    std::optional<PExp> oth = it == cc.var.end() ? std::nullopt : t->other ? certAffine(cc, t->other) : std::optional<PExp>(PExp{});
    std::optional<PExp> g = oth ? addP(PExp{cert::unitVec(it->second), 0}, *oth, -1) : std::nullopt;
    if (!g) continue;
    // the difference that the updates push towards the exit (`v` up: v - e; down: e - v)
    Lin e{cert::vsmul(t->d, g->sv), {}, t->d * g->c};
    for (std::int64_t c : {-1, 0, 1}) {  // (-1: `--v`)
      if (c < 0 && t->other) continue;
      Lin l = e;
      l.c -= c;
      if (cert::farkas(entry, l)) cands.push_back(l);
      for (std::size_t f : exitFlags) {
        Lin lf = l;
        if (lf.sv.size() <= f) lf.sv.resize(f + 1, 0);
        lf.sv[f] -= 1;
        if (cert::farkas(entry, lf)) cands.push_back(std::move(lf));
      }
    }
  }
  // In the potential mode, also the sums of two entry facts that cancel a variable (`x >= t`
  // from `x >= y`, `t = y`); kept like the others only if the body keeps them.
  if (cc.potMode) {
    const Assn base = cert::normalize(entry);
    std::size_t added = 0;
    for (std::size_t i = 0; i < base.size() && added < 40; ++i)
      for (std::size_t k = i + 1; k < base.size() && added < 40; ++k) {
        bool cancels = false;
        for (std::size_t x = 0; x < base[i].sv.size(); ++x)
          cancels = cancels || (base[i].sv[x] != 0 && base[i].sv[x] == -cert::coeff(base[k].sv, x));
        if (!cancels) continue;
        Lin e{cert::vadd(base[i].sv, base[k].sv), cert::vadd(base[i].lv, base[k].lv), base[i].c + base[k].c};
        if (std::any_of(e.lv.begin(), e.lv.end(), [](std::int64_t v) { return v != 0; })) continue;
        if (std::all_of(e.sv.begin(), e.sv.end(), [](std::int64_t v) { return v == 0; })) continue;
        cands.push_back(std::move(e));
        ++added;
      }
  }
  // The invariants of the analysis, as further candidates.
  for (const auto& [ws, c0] : lp.invs) {
    Lin e;
    e.c = c0;
    bool known = true;
    for (std::size_t i = 0; i < ws.size() && i < lp.slots.size(); ++i) {
      if (ws[i] == 0) continue;
      auto it = cc.var.find(lp.slots[i]);
      if (it == cc.var.end()) { known = false; break; }
      if (e.sv.size() <= it->second) e.sv.resize(it->second + 1, 0);
      e.sv[it->second] += ws[i];
    }
    if (known) cands.push_back(std::move(e));
  }
  cands = cert::normalize(cands);
  // Each rounded over the integers (`2y >= 1` becomes `y >= 1`): at least as strong, and
  // proved like the original (one rounding of the goal, which the checker's Farkas test
  // allows), with no further candidate to try.
  for (Lin& c : cands)
    if (std::optional<Lin> t = cert::tightened(c)) c = *t;
  cands = cert::normalize(cands);
  const Assn cands0 = cands;
  for (std::size_t t = 0; t < tiers.size(); ++t) {
  cands = cands0;
  cands.insert(cands.end(), tiers[t].begin(), tiers[t].end());
  cands = cert::normalize(cands);
  cands.erase(std::remove_if(cands.begin(), cands.end(),
                             [&](const Lin& e) {
                               return cert::coeff(e.lv, j) != 0 || !cert::farkas(entry, e);
                             }),
              cands.end());
  if (std::getenv("CROSSCHECK_GEN_DEBUG") && myTier != 0) {
    llvm::errs() << "[gen] candidates (tier " << myTier << "):";
    for (const Lin& e : cands) llvm::errs() << "  " << cert::linString(e, cc.names) << " <= 0;";
    llvm::errs() << "\n";
  }
  bool failed = false;
  for (std::size_t round = 0; round <= cands.size() + 1; ++round) {
    if (myTier != 0 && round >= 6) { failed = true; break; }
    Assn p = testLins();
    p.insert(p.end(), cands.begin(), cands.end());
    // A body that the candidates and the test do not let run (a loop not entered in its case
    // of the entry, `size <= 0` against `size > 0`): every candidate is kept.
    if (cert::farkas(p, Lin{{}, {}, 1})) break;
    std::optional<CertPiece> b = runBody(p, cands);
    if (!b) { failed = true; break; }
    Assn kept;
    for (const Lin& e : cands)
      if (cert::farkas(b->post, e)) kept.push_back(e);
    if (round == 0) {
      // What the entry says of the values the body does not write (its projection, by
      // Fourier-Motzkin on the written variables): invariant, and often implied by the
      // entry only through the written ones (`gamma >= 1` from `gamma = y - z`, `y > z`).
      // Only the facts on the ghosts of enclosing loops: those on the function's own
      // logical variables only (their definitions, in `symbolic` mode) crowd the invariant.
      // In the second attempt (`preferSize`) all of them: the size facts of a value that
      // grows by an unwritten one (`x1 += x2`) need that one's range in the invariant.
      auto mentionsOuterGhost = [&](const Lin& e) {
        for (std::size_t g = cc.depthBase; g < j; ++g)
          if (cert::coeff(e.lv, g) != 0) return true;
        return false;
      };
      std::vector<std::vector<std::size_t>> mods;
      for (const cert::FunJson& f : certFuns_) mods.push_back(f.mods);
      Assn proj = cert::normalize(entry);
      for (std::size_t x : cert::writes(*b->node, mods)) {
        if (proj.size() > 64) break;
        if (cert::mentions(proj, x)) proj = cert::normalize(cert::eliminate(proj, x));
      }
      bool done = proj.size() <= 64;
      for (std::size_t x : cert::writes(*b->node, mods)) done = done && !cert::mentions(proj, x);
      std::size_t before = kept.size();
      if (done)
        for (const Lin& e : proj)
          if (cert::coeff(e.lv, j) == 0 && (cc.preferSize || mentionsOuterGhost(e)) &&
              std::find(kept.begin(), kept.end(), e) == kept.end())
            kept.push_back(e);
      if (kept.size() != before) {
        cands = std::move(kept);
        continue;
      }
    }
    if (kept.size() == cands.size()) break;
    cands = std::move(kept);
  }
  if (!failed) break;
  if (t + 1 == tiers.size()) return std::nullopt;
  }
  // A fact weakened by a flag is implied by the same fact with a smaller weight (`f >= 0`):
  // keep the strongest.
  if (myTier != 0 && !exitFlags.empty()) {
    auto implies = [&](const Lin& u, const Lin& w) {
      if (u.lv != w.lv || u.c != w.c || &u == &w) return false;
      bool weaker = false;
      const std::size_t n = std::max(u.sv.size(), w.sv.size());
      for (std::size_t x = 0; x < n; ++x) {
        const std::int64_t a = cert::coeff(u.sv, x), b = cert::coeff(w.sv, x);
        if (a == b) continue;
        if (std::find(exitFlags.begin(), exitFlags.end(), x) == exitFlags.end() || b > a) return false;
        weaker = true;
      }
      return weaker;
    };
    Assn pruned;
    for (const Lin& w : cands)
      if (std::none_of(cands.begin(), cands.end(), [&](const Lin& u) { return implies(u, w); }))
        pruned.push_back(w);
    cands = std::move(pruned);
  }
  const Assn& inv = cands;
  if (std::getenv("CROSSCHECK_GEN_DEBUG")) {
    llvm::errs() << "[gen] invariant (tier " << myTier << ", nest " << cc.loopNest << ", line "
                 << ctx_.getSourceManager().getSpellingLineNumber(loop->getBeginLoc()) << "):";
    for (const Lin& e : inv) llvm::errs() << "  " << cert::linString(e, cc.names) << " <= 0;";
    llvm::errs() << "\n  entry:";
    for (const Lin& e : entry) llvm::errs() << "  " << cert::linString(e, cc.names) << " <= 0;";
    llvm::errs() << "\n";
  }

  // The potential mode: the loop with its invariant, no potential (core/PotSynth).
  if (cc.potMode) {
    if (twoBodies) return cc.failed("loop form not in certificates with potentials"), std::nullopt;
    // `a != 0` is lowered to `a >= 1` only if the invariant keeps `a >= 0` (Lean `whileNe`,
    // `sgnCert`): else the loop goes on with `a < 0`, which this program would not.
    if (neGuard && !cert::farkas(inv, Lin{cert::vsmul(-1, neGuard->sv), {}, -neGuard->c}))
      return cc.failed("a disequality whose sign the loop does not keep"), std::nullopt;
    Assn bodyPre = testLins();
    bodyPre.insert(bodyPre.end(), inv.begin(), inv.end());
    std::optional<CertPiece> b = runBody(bodyPre, inv);
    if (!b) return std::nullopt;
    std::optional<std::vector<Farkas>> qc = cert::farkasAll(b->post, inv);
    if (!qc) return cc.failed("internal: the invariant is not kept by the body"), std::nullopt;
    Node wn;
    wn.w = w;
    wn.inv = inv;
    wn.j = cert::kNoGhost;
    Assn qw = inv;
    if (single) {
      wn.kind = Node::While;
      wn.a = gs[0];
      qw.insert(qw.begin(), cert::negLin(gs[0]));
    } else {
      wn.kind = Node::WhileAnd;
      wn.gs = gs;
    }
    wn.c1 = weaken(bodyPre, identityCerts(bodyPre), b->bound, b->post, *qc, b->node);
    return seqPiece(prolog, CertPiece{mk(wn), qw, cert::SB(0)});
  }

  // A loop with cases (Lean `whileP`): the cases are the sign combinations of the forms
  // `pwForms`, each with its own potential. With one form, the loop has been split on the
  // case of its entry (`pwStart`); with more, every case where the loop can start is bounded.
  // A test `a || b` with a disequality, and one potential: a loop with one case.
  const bool oneCase = !orTest.empty() && !alts && !lp.pw;
  if (!orTest.empty() && !alts && !oneCase)
    return cc.failed("loop test with \"or\" and a disequality (not in the fragment yet)"), std::nullopt;
  if (oneCase || (lp.pw && !lp.pwForms.empty() && (pwStart || lp.pwForms.size() > 1))) {
    if (!exitFlags.empty() || nondet || neD || neGuard || incBefore || incAfter || doTest || testCalls)
      return cc.failed("loop with a potential per case and an early exit, a call or an update in its test "
                       "(not in the fragment yet)"),
             std::nullopt;
    const std::size_t m = oneCase ? 0 : lp.pwForms.size(), P = std::size_t{1} << m;
    const std::vector<RankingResult> pieces = oneCase ? std::vector<RankingResult>{lp.rank} : lp.pwPieces;
    if (pieces.size() != P) return cc.failed("internal: the pieces of a loop with cases"), std::nullopt;
    std::int64_t D = 1;
    for (const RankingResult& r : pieces) {
      D = std::lcm(D, std::max<std::int64_t>(1, r.offset.den));
      for (const Rational& q : r.weights) D = std::lcm(D, std::max<std::int64_t>(1, q.den));
    }
    auto overVars = [&](const std::vector<std::int64_t>& ws, std::int64_t c0) -> std::optional<PExp> {
      PExp e;
      for (std::size_t i = 0; i < lp.slots.size() && i < ws.size(); ++i) {
        if (ws[i] == 0) continue;
        auto it = cc.var.find(lp.slots[i]);
        if (it == cc.var.end()) return std::nullopt;
        if (e.sv.size() <= it->second) e.sv.resize(it->second + 1, 0);
        e.sv[it->second] += ws[i];
      }
      e.c = c0;
      trimP(e);
      return e;
    };
    std::vector<PExp> forms, pots;
    for (const auto& [ws, c0] : oneCase ? decltype(lp.pwForms){} : lp.pwForms) {
      std::optional<PExp> q = overVars(ws, c0);
      if (!q) return cc.failed("potential over a variable outside the fragment"), std::nullopt;
      forms.push_back(*q);
    }
    for (const RankingResult& r : pieces) {
      std::vector<std::int64_t> ws;
      for (const Rational& q : r.weights) ws.push_back(q.num * (D / std::max<std::int64_t>(1, q.den)));
      std::optional<PExp> e = overVars(ws, r.offset.num * (D / std::max<std::int64_t>(1, r.offset.den)));
      if (!e) return cc.failed("potential over a variable outside the fragment"), std::nullopt;
      pots.push_back(*e);
    }
    const std::uint64_t d = static_cast<std::uint64_t>(D);
    const Assn gsL = testLins();
    // The constraints of a case: bit i of c clear for form_i <= 0, set for form_i >= 1.
    auto caseOf = [&](std::size_t c) {
      Assn a;
      for (std::size_t i = 0; i < m; ++i) a.push_back((c >> i & 1) ? cert::negLin(forms[i]) : cert::toLin(forms[i]));
      return a;
    };
    // What a case is given by the test: the sign of the disequality (from the case and the
    // invariant; nothing if the case cannot occur) and the other constraints of the test.
    auto factsOf = [&](const Assn& cs, std::size_t caseIdx) -> std::optional<Assn> {
      Assn F;
      if (!orTest.empty()) {
        // The facts that every alternative of the test gives in this case (an alternative that
        // the case excludes gives everything): candidates are the constraints of the
        // alternatives and the positivity of the case's potential.
        Assn base = cs;
        base.insert(base.end(), inv.begin(), inv.end());
        Assn cands;
        for (const Assn& a : orAlts) cands.insert(cands.end(), a.begin(), a.end());
        const PExp& pot = pots[caseIdx];
        cands.push_back(Lin{cert::vsmul(-1, pot.sv), {}, static_cast<std::int64_t>(d) - pot.c});
        for (const Lin& e : cert::normalize(cands)) {
          bool all = true;
          for (const Assn& a : orAlts) {
            Assn C = a;
            C.insert(C.end(), base.begin(), base.end());
            if (!cert::farkas(C, e) && !cert::farkas(C, Lin{{}, {}, 1})) { all = false; break; }
          }
          if (all) F.push_back(e);
        }
        return F;
      }
      if (pwNe) {
        Assn C = cs;
        C.insert(C.end(), inv.begin(), inv.end());
        if (cert::farkas(C, Lin{cert::vsmul(-1, pwNe->sv), {}, -pwNe->c})) F.push_back(cert::negLin(*pwNe));
        else if (cert::farkas(C, cert::toLin(*pwNe))) F.push_back(Lin{pwNe->sv, {}, pwNe->c + 1});
        else if (!cert::farkas(C, Lin{{}, {}, 1})) return std::nullopt;
      }
      F.insert(F.end(), gsL.begin(), gsL.end());
      return F;
    };
    Assn hint = inv;
    for (const PExp& e : pots) hint.push_back(cert::ghost(e, j, static_cast<std::int64_t>(d)));
    Assn deadQ;
    for (const PExp& e : pots) deadQ.push_back(cert::ghost(e, j, static_cast<std::int64_t>(d)));
    deadQ.insert(deadQ.end(), inv.begin(), inv.end());
    std::vector<cert::CaseBody> bodies;
    cert::SB wb;
    for (std::size_t c = 0; c < P; ++c) {
      const Assn cs = caseOf(c);
      std::optional<Assn> F = factsOf(cs, c);
      if (!F) return cc.failed("the sign of the disequality of the test is not shown in a case"), std::nullopt;
      // The precondition of the case exactly as the checker forms it: the ghost, the facts from
      // the test, the tests on the way to the case (the last one first), the invariant.
      Assn path(cs.rbegin(), cs.rend());
      Assn pre = *F;
      pre.insert(pre.end(), path.begin(), path.end());
      pre.insert(pre.end(), inv.begin(), inv.end());
      pre.insert(pre.begin(), cert::ghost(pots[c], j, 0));
      // The body ends in its own ends: a conditional at its end keeps its branches apart, so
      // that the transitions are proved on each path (Lean `checkEnd`).
      cc.endTail = true;
      std::optional<CertPiece> b = runBody1(pre, hint);
      cc.endTail = false;
      if (!b) return std::nullopt;
      cert::CaseBody cb{b->node, pre, b->post, pots[c], *F};
      // A case that the invariant excludes: its body is dead code, with the postcondition that
      // makes the transitions immediate.
      if (std::optional<NodeP> dn = deadNode(pre, b->node)) {
        cb.body = *dn;
        cb.post = deadQ;
      }
      wb = c ? cert::smax(wb, b->bound) : b->bound;
      bodies.push_back(std::move(cb));
    }
    // The bound of the potential on entry, in every case where the loop can start: one bound
    // for all of them. A symbolic bound if every case has the same symbolic part (the largest
    // constant), else the largest constant bound if every case has one.
    struct EntryBound {
      std::optional<std::int64_t> k;
      std::optional<std::pair<std::int64_t, std::vector<std::uint64_t>>> sym;
      bool useSym = false, useProd = false;
    };
    std::vector<EntryBound> ebs;
    for (std::size_t c = 0; c < P; ++c) {
      Assn ec = entry;
      for (const Lin& l : caseOf(c)) ec.push_back(l);
      if (pwStart) ec.push_back((*pwStart) ? cert::toLin(forms[0]) : cert::negLin(forms[0]));
      if (!cert::feasible(ec)) continue;
      EntryBound eb;
      if (cc.gammas) {
        eb.sym = cert::symbolicUpper(ec, pots[c], cc.temp(), cc.gammas);
        if (eb.sym && eb.sym->second.empty()) eb.sym.reset();
      }
      eb.k = cert::upperBound(ec, pots[c]);
      if (!eb.k && !eb.sym && cc.inDead) eb.k = 0;
      eb.useSym = eb.sym && wb.constant();
      if (eb.useSym && eb.k) {
        std::vector<std::uint64_t> hi;
        for (const auto& h : cc.gammaHi) hi.push_back(h ? *h : 0);
        if (!cc.atHi(eb.sym->first, eb.sym->second) ||
            cert::sbAt(cert::whileBoundSym(eb.sym->first, eb.sym->second, d, w, wb.c), hi) >
                cert::whileBound(*eb.k, d, w, wb).c)
          eb.useSym = false;
      }
      eb.useProd = !eb.useSym && !eb.k && eb.sym && d == 1 && wb.q.empty();
      if (!eb.useSym && !eb.k && !eb.useProd)
        return cc.failed("the potential of an entry case is unbounded on entry"), std::nullopt;
      ebs.push_back(std::move(eb));
    }
    std::int64_t kk = 0;
    std::vector<std::uint64_t> kl;
    bool useSym = false, useProd = false;
    if (!ebs.empty()) {
      const EntryBound& e0 = ebs.front();
      const bool sameSym = std::all_of(ebs.begin(), ebs.end(), [&](const EntryBound& e) {
        return (e.useSym || e.useProd) && e.useSym == e0.useSym && e.useProd == e0.useProd &&
               e.sym->second == e0.sym->second;
      });
      const bool allConst = std::all_of(ebs.begin(), ebs.end(), [](const EntryBound& e) { return e.k.has_value(); });
      if (sameSym) {
        useSym = e0.useSym;
        useProd = e0.useProd;
        kl = e0.sym->second;
        kk = e0.sym->first;
        for (const EntryBound& e : ebs) kk = std::max(kk, e.sym->first);
      } else if (allConst) {
        kk = *e0.k;
        for (const EntryBound& e : ebs) kk = std::max(kk, *e.k);
      } else {
        cc.caseEntryForms = forms;
        return cc.failed("the entry cases of a loop with cases have no common bound"), std::nullopt;
      }
    }
    cert::SB kSB(static_cast<std::uint64_t>(std::max<std::int64_t>(0, kk)));
    kSB.co = kl;
    const cert::SB bw = useProd  ? cert::sbMul(cert::SB(w) + wb, kSB, false) + cert::SB(w)
                        : useSym ? cert::whileBoundSym(kk, kl, d, w, wb.c)
                                 : cert::whileBound(kk, d, w, wb);
    Node wn;
    wn.kind = Node::WhileCases;
    wn.w = w;
    wn.hasNe = pwNe.has_value();
    if (pwNe) wn.ne = *pwNe;
    wn.gs = gs;
    wn.inv = inv;
    wn.d = d;
    wn.k = kk;
    wn.kl = kl;
    wn.j = j;
    wn.b1 = wb;
    wn.forms = forms;
    wn.cases = bodies;
    wn.orTest = orTest;
    // The precondition: the invariant and what is known on entry (the case of the entry
    // among them when the loop was split on it).
    Assn pw = inv;
    if (pwStart) pw.insert(pw.begin(), (*pwStart) ? cert::toLin(forms[0]) : cert::negLin(forms[0]));
    for (const Lin& l : entry) pw.push_back(l);
    wn.entryP = pw;
    // every certificate of the loop with cases, found now (the writer only writes them)
    if (std::optional<std::string> why = cert::whilePProblem(wn)) return cc.failed("loop with cases: " + *why), std::nullopt;
    std::optional<std::vector<Farkas>> pc = entryProofs(cc, entry, pw);
    if (!pc) return cc.failed("internal: loop entry (loop with cases)"), std::nullopt;
    const Assn qw = inv;
    return seqPiece(prolog, CertPiece{weaken(pw, *pc, bw, qw, identityCerts(qw), mk(wn)), qw, bw});
  }

  // Potentials to try. In a function with parameters, first the one the loop test
  // suggests (`1 - g` for the test `g <= 0`, e.g. `n - i` for `i < n`), whose entry bound
  // is often a function of the parameters (a summary); then the analysis' potential. The
  // checker verifies either.
  // Also inside another loop, where its entry bound may be the enclosing potential.
  std::vector<std::pair<PExp, std::uint64_t>> potentials;
  if ((cc.gammas || (cc.ghostSym && j > cc.depthBase)) && nC > 0) {
    PExp gp{cert::vsmul(-1, gs[0].sv), 1 - gs[0].c};
    trimP(gp);
    if (!(gp.sv == pot.sv && gp.c == pot.c)) potentials.push_back({gp, 1});
  }
  potentials.push_back({pot, dA});
  std::vector<PExp> testPots;  // their failures do not replace the others' (`lastWhy`)
  // Then those of the other comparisons of the test (`255 - x` for `0 < x && x < 255`): the
  // analysis' potential may be valid but unbounded on entry (`-x - 255 b` where `b <= -1`).
  if ((cc.gammas || (cc.ghostSym && j > cc.depthBase)) && nC > 1)
    for (std::size_t i = 1; i < nC && i < gs.size(); ++i) {
      PExp gp{cert::vsmul(-1, gs[i].sv), 1 - gs[i].c};
      trimP(gp);
      bool seen = false;
      for (const auto& [q, dq] : potentials) seen = seen || (q.sv == gp.sv && q.c == gp.c);
      if (!seen && !gp.sv.empty()) potentials.push_back({gp, 1}), testPots.push_back(gp);
    }
  // With `--x` or `++x` in the test, the analysis' potential is of the value before the
  // update, the certificate's loop head after it: also the potential shifted by the update
  // (`i + 1` for `for (i = n; --i >= 0; )`).
  if (incBefore)
    if (const auto* dr = dyn_cast<DeclRefExpr>(testInc->getSubExpr()->IgnoreParenImpCasts()))
      if (const auto* v = dyn_cast<VarDecl>(dr->getDecl()); v && cc.var.count(v)) {
        const std::int64_t a = cert::coeff(pot.sv, cc.var.at(v));
        const std::int64_t delta = (testInc->isIncrementOp() ? 1 : -1) * certStep(testInc->getSubExpr());
        if (a != 0) potentials.push_back({PExp{pot.sv, pot.c - a * delta}, dA});
      }
  // A potential whose entry bound is a fraction of a parameter (`blockSize >> 2`) has a
  // summary once scaled: `a*pot` with decrease `a*d`. Tried first (a tie keeps it).
  if (cc.gammas) {
    std::vector<std::pair<PExp, std::uint64_t>> scaled;
    for (const auto& [p0, d0] : potentials) {
      std::int64_t a = cert::symbolicScale(entry, p0, cc.temp(), cc.gammas);
      if (a > 1 && a <= 64) {
        PExp ps{cert::vsmul(a, p0.sv), a * p0.c};
        scaled.push_back({ps, d0 * static_cast<std::uint64_t>(a)});
      }
    }
    potentials.insert(potentials.begin(), scaled.begin(), scaled.end());
  }
  // Last, each potential with decrease 1 where its decrease is larger (it also decreases
  // by 1): a loop whose body bound is symbolic needs decrease 1 for the product bound
  // (Lean `loopBoundOk`, third form); `h - l` falls by 2 when `l++` and `h--` both run.
  {
    std::vector<std::pair<PExp, std::uint64_t>> unit;
    for (const auto& [p0, d0] : potentials)
      if (d0 > 1 && std::none_of(potentials.begin(), potentials.end(), [&](const auto& q) {
            return q.second == 1 && q.first.sv == p0.sv && q.first.c == p0.c;
          }))
        unit.push_back({p0, 1});
    potentials.insert(potentials.end(), unit.begin(), unit.end());
  }
  std::string lastWhy, mainWhy;
  bool prevIsTest = false;
  auto isTestPot = [&](const PExp& p) {
    return std::any_of(testPots.begin(), testPots.end(), [&](const PExp& q) { return q.sv == p.sv && q.c == p.c; });
  };
  // The candidates are compared by their bound at the largest admissible parameters;
  // the first one wins a tie.
  std::optional<CertPiece> best;
  std::uint64_t bestValue = 0;
  std::optional<std::uint64_t> rising;  // the least sum of iterations that cost more as the potential falls
  std::vector<std::uint64_t> hiVec;
  for (const auto& h : cc.gammaHi) hiVec.push_back(h ? *h : 0);
  for (const auto& [pot0, d] : potentials) {
  if (!prevIsTest && !lastWhy.empty()) mainWhy = lastWhy;  // the previous potential's reason
  prevIsTest = isTestPot(pot0);
  // The iteration that leaves by a jump need not decrease the potential: it is paid by
  // a term c * (1 - flags), which is c while the loop runs and 0 once a flag is set.
  std::vector<std::int64_t> extras{0};
  if (!exitFlags.empty()) {
    extras.clear();
    for (std::int64_t m = 1; m <= 64; m *= 2) extras.push_back(m * static_cast<std::int64_t>(d));
  }
  for (std::int64_t c : extras) {
    PExp potc = pot0;
    potc.c += c;
    for (std::size_t f : exitFlags) {
      if (potc.sv.size() <= f) potc.sv.resize(f + 1, 0);
      potc.sv[f] -= c;
    }
    Assn guardInv = testLins();
    guardInv.insert(guardInv.end(), inv.begin(), inv.end());
    const Lin posGoal{cert::vsmul(-1, potc.sv), {}, static_cast<std::int64_t>(d) - potc.c};
    // With `neD`, positivity under each sign (Lean `whileNeD`: `posCert`, `negCert`).
    // With `alts`, positivity under each alternative (Lean `whileOr`: `cert₁`, `cert₂`).
    auto withFirst = [&](const Assn& e) { Assn a = guardInv; a.insert(a.begin(), e.begin(), e.end()); return a; };
    std::optional<Farkas> posCert = twoBodies ? cert::farkas(withFirst(altLins(true)), posGoal)
                                              : cert::farkas(guardInv, posGoal);
    std::optional<Farkas> negCert;
    if (twoBodies && posCert) {
      negCert = cert::farkas(withFirst(altLins(false)), posGoal);
      if (!negCert) posCert.reset();
    }
    // Not positive, but bounded below by the invariant: the potential plus a constant
    // (`y + 1001` where the first iteration may start from `y = h >= -1000`).
    if (!posCert && !twoBodies) {
      const PExp negPot{cert::vsmul(-1, potc.sv), -potc.c};
      if (std::optional<std::int64_t> m = cert::upperBound(guardInv, negPot))  // potc >= -m
        if (*m < 1000000) {
          const std::int64_t shift = static_cast<std::int64_t>(d) + *m;
          PExp shifted{potc.sv, potc.c + shift};
          const Lin goal{cert::vsmul(-1, shifted.sv), {}, static_cast<std::int64_t>(d) - shifted.c};
          if (std::optional<Farkas> pc2 = cert::farkas(guardInv, goal)) {
            potc = shifted;
            posCert = pc2;
          }
        }
    }
    if (!posCert && std::getenv("CROSSCHECK_GEN_DEBUG")) {
      llvm::errs() << "[gen] not positive (tier " << myTier << "): pot " << cert::linString(Lin{potc.sv, {}, potc.c}, cc.names)
                   << " >= " << d << " under\n";
      for (const Lin& e : guardInv) llvm::errs() << "    " << cert::linString(e, cc.names) << " <= 0\n";
    }
    if (!posCert) { lastWhy = "the potential is not shown positive by the invariant"; continue; }
    // Entry bound: symbolic in the parameters if possible, else a constant.
    std::optional<std::pair<std::int64_t, std::vector<std::uint64_t>>> sym;
    // First an entry bound in the potentials of the enclosing loops only (`m - i` for an
    // inner loop `j` from `i` to `m`): the enclosing loop may then get an amortised bound,
    // which it compares with the bound it gets from a body lowered without this one.
    bool ghostBound = false;
    if (cc.ghostSym && j > cc.depthBase) {
      sym = cert::symbolicUpper(entry, potc, cc.temp(), j, cc.depthBase);
      if (sym && sym->second.empty()) sym.reset();
      ghostBound = sym.has_value();
    }
    if (cc.gammas && !sym) {
      sym = cert::symbolicUpper(entry, potc, cc.temp(), cc.gammas);
      if (sym && sym->second.empty()) sym.reset();
    }
    std::optional<std::int64_t> k = cert::upperBound(entry, potc);
    if (!k && !sym && cc.inDead) k = 0;  // not reached: no bound is checked
    if (!k && !sym) {
      if (std::getenv("CROSSCHECK_GEN_DEBUG")) {
        llvm::errs() << "[gen] unbounded on entry: pot " << cert::linString(Lin{potc.sv, {}, potc.c}, cc.names)
                     << " gammas=" << (cc.gammas ? 1 : 0) << "; entry:";
        for (const Lin& e : entry) llvm::errs() << "  " << cert::linString(e, cc.names) << " <= 0;";
        llvm::errs() << "\n";
      }
      lastWhy = "the potential is unbounded on entry";
      continue;
    }
    Assn bodyPre = guardInv;
    bodyPre.insert(bodyPre.begin(), cert::ghost(potc, j, 0));
    Assn bodyPost = inv;
    bodyPost.insert(bodyPost.begin(), cert::ghost(potc, j, static_cast<std::int64_t>(d)));
    std::optional<CertPiece> b = runBody(bodyPre, bodyPost);
    if (!b) return std::nullopt;
    // An inner loop up to this loop's counter: an iteration costs more as the potential falls. Read
    // with `gamma_j = k - pot` (what it has lost), the body's bound is `a + c * gamma_j`, and the sum over
    // the iterations may be below the bounds of this program certificate, which has no such rule:
    // then the function is lowered again for the search for potentials (`Node::again`), which can
    // amortise it.
    if (k && cc.ghostSym && bodyLoops && !opts_.potCertificatesPath.empty() && searchBudgetLeft()) {
      Assn upPre = guardInv;
      upPre.insert(upPre.begin(), Lin{potc.sv, cert::unitVec(j), potc.c - *k});
      upPre.insert(upPre.begin(), Lin{cert::vsmul(-1, potc.sv), cert::vsmul(-1, cert::unitVec(j)), *k - potc.c});
      Assn upPost = inv;
      upPost.insert(upPost.begin(), Lin{potc.sv, cert::unitVec(j), potc.c - *k + static_cast<std::int64_t>(d)});
      const std::string savedFail = cc.fail;
      std::optional<CertPiece> ub = runBody(upPre, upPost);
      cc.fail = savedFail;
      if (ub && j < ub->bound.co.size() && ub->bound.co[j] != 0 && !neGuard && !twoBodies) {
        bool onlyJ = true;
        for (std::size_t g = 0; g < ub->bound.co.size(); ++g) onlyJ = onlyJ && (g == j || ub->bound.co[g] == 0);
        if (onlyJ && cert::farkasAll(ub->post, upPost))
          if (const auto sum = cert::risingSum(*k, d, w, ub->bound.c, ub->bound.co[j]))
            rising = rising ? std::min(*rising, *sum) : *sum;
      }
    }
    // A body bound `a + c * gamma_j` (inner loops bounded by this loop's potential): the
    // amortised bound (Lean `triOk`), compared below with the body lowered again without
    // such inner bounds.
    if (j < b->bound.co.size() && b->bound.co[j] != 0) {
      bool onlyJ = true;
      for (std::size_t g = 0; g < b->bound.co.size(); ++g)
        if (g != j && b->bound.co[g] != 0) onlyJ = false;
      std::optional<std::vector<Farkas>> qt = cert::farkasAll(b->post, bodyPost);
      std::optional<std::uint64_t> tb;
      if (onlyJ && qt && k) tb = cert::triBound(*k, d, w, b->bound.c, b->bound.co[j]);
      if (tb && !neGuard && !twoBodies) {
        Node wn;
        wn.kind = single ? Node::While : Node::WhileAnd;
        wn.again = lp.logarithmic;
        wn.w = w;
        if (single) wn.a = gs[0];
        else wn.gs = gs;
        wn.inv = inv;
        wn.pot = potc;
        wn.d = d;
        wn.k = *k;
        wn.j = j;
        wn.posCert = *posCert;
        wn.b1 = b->bound;
        wn.c1 = weaken(bodyPre, identityCerts(bodyPre), b->bound, b->post, *qt, b->node);
        Assn pw = inv;
        pw.insert(pw.begin(), Lin{potc.sv, {}, potc.c - *k});
        Assn qw = inv;
        if (single) qw.insert(qw.begin(), cert::negLin(gs[0]));
        cert::SB bw(*tb);
        if (std::optional<std::vector<Farkas>> pc = entryProofs(cc, entry, pw)) {
          CertPiece tp{weaken(pw, *pc, bw, qw, identityCerts(qw), mk(wn)), qw, bw};
          if (!best || *tb < bestValue) {
            best = seqPiece(prolog, tp);
            bestValue = *tb;
          }
        }
      }
      bool saved = cc.ghostSym;
      cc.ghostSym = false;
      b = runBody(bodyPre, bodyPost);
      cc.ghostSym = saved;
      if (!b) {
        if (best) return best;
        return std::nullopt;
      }
    }
    std::optional<std::vector<Farkas>> qc = cert::farkasAll(b->post, bodyPost);
    if (!qc) {
      if (std::getenv("CROSSCHECK_GEN_DEBUG")) {
        llvm::errs() << "[gen] decrease failed: pot " << cert::linString(Lin{potc.sv, {}, potc.c}, cc.names)
                     << " by " << d << ", bodyPre feasible=" << cert::feasible(bodyPre) << "; post:";
        for (const Lin& e : b->post) llvm::errs() << "  " << cert::linString(e, cc.names) << " <= 0;";
        llvm::errs() << "\n  wanted:";
        for (const Lin& e : bodyPost) llvm::errs() << "  " << cert::linString(e, cc.names) << " <= 0;";
        llvm::errs() << "\n";
      }
      lastWhy = "the decrease of the potential could not be certified"; continue; }
    // A symbolic entry bound needs a constant body bound (the bound stays affine), and is
    // used only if it is no looser than the constant one at the largest parameter values
    // (a bound in the enclosing loops' potentials is always used: the enclosing loop
    // compares the amortised bound with the one of a constant entry bound).
    bool useSym = sym && b->bound.constant();
    if (useSym && k && !ghostBound) {
      std::vector<std::uint64_t> hi;
      for (const auto& h : cc.gammaHi) hi.push_back(h ? *h : 0);
      bool allBounded = cc.atHi(sym->first, sym->second).has_value();
      std::uint64_t vs = cert::sbAt(cert::whileBoundSym(sym->first, sym->second, d, w, b->bound.c), hi);
      std::uint64_t vn = cert::whileBound(*k, d, w, b->bound).c;
      if (!allBounded || vs > vn) useSym = false;
    }
    // A symbolic entry bound and a symbolic (linear) body bound, decrease 1: the bound is
    // the product `(w + Wb) * max(0, K) + w`, quadratic in the parameters (Lean
    // `loopBoundOk`, third form).
    const bool useProd = !useSym && !k && sym && d == 1 && b->bound.q.empty();
    if (!useSym && !k && !useProd) {
      lastWhy = d != 1 ? "symbolic entry bound with a symbolic body bound (decrease above 1)"
                       : "symbolic entry bound with a symbolic body bound";
      continue;
    }
    std::int64_t kk = (useSym || useProd) ? sym->first : *k;
    std::vector<std::uint64_t> kl = (useSym || useProd) ? sym->second : std::vector<std::uint64_t>{};

    Node wn;
    wn.kind = single ? Node::While : Node::WhileAnd;
    wn.again = lp.logarithmic;
    wn.w = w;
    if (single) wn.a = gs[0];
    else wn.gs = gs;
    wn.inv = inv;
    wn.pot = potc;
    wn.d = d;
    wn.k = kk;
    wn.kl = kl;
    wn.j = j;
    wn.posCert = *posCert;
    wn.b1 = b->bound;
    wn.c1 = weaken(bodyPre, identityCerts(bodyPre), b->bound, b->post, *qc, b->node);
    Assn pw = inv;
    {
      Vec lv;
      for (std::uint64_t x : kl) lv.push_back(-static_cast<std::int64_t>(x));
      pw.insert(pw.begin(), Lin{potc.sv, lv, potc.c - kk});
    }
    Assn qw = inv;
    if (single && !twoBodies) qw.insert(qw.begin(), cert::negLin(gs[0]));
    cert::SB kSB(static_cast<std::uint64_t>(std::max<std::int64_t>(0, kk)));
    kSB.co = kl;
    cert::SB bw = useProd  ? cert::sbMul(cert::SB(w) + b->bound, kSB, false) + cert::SB(w)
                  : useSym ? cert::whileBoundSym(kk, kl, d, w, b->bound.c)
                           : cert::whileBound(kk, d, w, b->bound);
    if (neGuard) {
      // `whileNe`: the disequality apart, the rest of the guards as the test's list.
      std::optional<Farkas> sc = cert::farkas(inv, Lin{cert::vsmul(-1, neGuard->sv), {}, -neGuard->c});
      if (!sc) { lastWhy = "the sign of a disequality of the test is not invariant"; continue; }
      wn.kind = Node::WhileNe;
      wn.ne = *neGuard;
      wn.gs.assign(gs.begin() + 1, gs.end());
      wn.sgnCert = *sc;
    }
    if (twoBodies) {
      // `whileNeD`, `whileOr`: the two bodies (the children of `runBody`'s test), each from
      // the checker's precondition `ghost :: (alternative ++ gs ++ inv)`.
      const Node& it = *b->node;
      const Assn a1 = altLins(true), a2 = altLins(false);
      Assn P1 = bodyPre, P2 = bodyPre, p1 = bodyPre, p2 = bodyPre;
      P1.insert(P1.begin() + 1, a1.begin(), a1.end());
      P2.insert(P2.begin() + 1, a2.begin(), a2.end());
      p1.insert(p1.begin(), a1.begin(), a1.end());
      p2.insert(p2.begin(), a2.begin(), a2.end());
      std::optional<std::vector<Farkas>> e1 = cert::farkasAll(P1, p1), e2 = cert::farkasAll(P2, p2);
      if (it.kind != Node::Ite || !e1 || !e2) { lastWhy = "internal: bodies of the two cases"; continue; }
      wn.negCert = *negCert;
      if (neD) {
        wn.kind = Node::WhileNeD;
        wn.ne = *neD;
        wn.gs = gs;
      } else {
        wn.kind = Node::WhileOr;
        wn.gs = alts->first;
        wn.gs.insert(wn.gs.end(), gs.begin(), gs.end());
        wn.gs2 = alts->second;
        wn.gs2.insert(wn.gs2.end(), gs.begin(), gs.end());
      }
      wn.c1 = weaken(p1, *e1, b->bound, b->post, *qc, it.c1);  // p1 proved from P1
      wn.c2 = weaken(p2, *e2, b->bound, b->post, *qc, it.c2);
    }
    std::optional<std::vector<Farkas>> pc = entryProofs(cc, entry, pw);
    if (!pc) { lastWhy = "internal: loop entry"; continue; }
    CertPiece lp{weaken(pw, *pc, bw, qw, identityCerts(qw), mk(wn)), qw, bw};
    std::uint64_t value = cert::sbAt(bw, hiVec);
    if (!best || value < bestValue) {
      best = seqPiece(prolog, lp);
      bestValue = value;
    }
    break;  // the first accepted extra term is the smallest for this potential
  }
  }
  if (best) {
    if (rising && *rising < bestValue && best->node) {
      Node n = *best->node;
      n.again = true;
      best->node = mk(std::move(n));
    }
    return best;
  }
  // the reason of the last potential that is not one of the test's comparisons
  if (prevIsTest && !mainWhy.empty()) lastWhy = mainWhy;
  if (std::getenv("CROSSCHECK_GEN_DEBUG"))
    llvm::errs() << "[gen] loop failed (line " << ctx_.getSourceManager().getSpellingLineNumber(loop->getBeginLoc())
                 << "): why=" << lastWhy << " preferSize=" << cc.preferSize << " tiered=" << cc.tiered
                 << " tier=" << myTier << " nest=" << cc.loopNest << " budget=" << searchBudgetLeft()
                 << " z3=" << (cert::z3Calls() - z3AtStart) << "\n";
  // Second attempt: an outermost loop again with more candidate invariants (`tierMode`),
  // its inner loops lowered with the usual ones (not for inner loops: an enclosing loop
  // lowers them many times), at most six rounds of the invariant search, and only if the
  // first lowering cost at most 4000 Z3 problems (work, not time: the same on every
  // machine; a loop that is costly to lower is costly to lower again).
  if (cc.preferSize && !cc.tiered && myTier == 0 && cc.loopNest == 0 && searchBudgetLeft() &&
      cert::z3Calls() - z3AtStart <= 4000 &&
      lastWhy == "the potential is not shown positive by the invariant") {
    const std::string why = lastWhy;
    for (int t : {1}) {
      cc.tierMode = t;
      cc.tiered = true;
      std::optional<CertPiece> r = certLoopCore(cc, loop, cond, body, inc, pre);
      cc.tiered = false;
      cc.tierMode = 0;
      if (r) return r;
    }
    lastWhy = why;
  }
  return cc.failed(lastWhy), std::nullopt;
}

namespace {
/// The calls of an expression that are not inside another call's arguments.
struct OuterCalls : RecursiveASTVisitor<OuterCalls> {
  bool TraverseBinaryOperator(BinaryOperator* b) {  // (the calls of a moved assignment have run)
    return movedNow.count(b) ? true : RecursiveASTVisitor::TraverseBinaryOperator(b);
  }
  bool TraverseCompoundAssignOperator(CompoundAssignOperator* b) {
    return movedNow.count(b) ? true : RecursiveASTVisitor::TraverseCompoundAssignOperator(b);
  }
  std::vector<const CallExpr*> calls;
  bool TraverseCallExpr(CallExpr* c) { calls.push_back(c); return true; }
  bool TraverseCXXMemberCallExpr(CXXMemberCallExpr* c) { calls.push_back(c); return true; }
  bool TraverseCXXOperatorCallExpr(CXXOperatorCallExpr* c) { calls.push_back(c); return true; }
  bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
  bool TraverseLambdaExpr(LambdaExpr*) { return true; }
};
}  // namespace

std::optional<Analyzer::CertPiece> Analyzer::certCallsIn(CertCtx& cc, const Expr* e,
                                                        const cert::Assn& pre) {
  OuterCalls oc;
  oc.TraverseStmt(const_cast<Expr*>(e));
  CertPiece acc{mk(Node{}), pre, 0};
  for (const CallExpr* c : oc.calls) {
    std::optional<CertPiece> p = certCall(cc, c, acc.post);
    if (!p) return std::nullopt;
    acc = seqPiece(acc, *p);
  }
  return acc;
}

namespace {
/// The constraint `e` of a callee read at the call site (Lean `Lin.inst`; only its
/// meaning matters, the checker computes the list itself).
Lin instLin(const Lin& e, const std::vector<PExp>& inst) {
  Lin r{e.sv, {}, e.c};
  for (std::size_t j = 0; j < e.lv.size() && j < inst.size(); ++j) {
    r.sv = cert::vadd(r.sv, cert::vsmul(e.lv[j], inst[j].sv));
    r.c += e.lv[j] * inst[j].c;
  }
  return r;
}
/// `a - ub <= 0` (Lean `ubLin`).
Lin ubLin(const PExp& a, const cert::SB& ub) {
  Vec lv;
  for (std::uint64_t x : ub.co) lv.push_back(-static_cast<std::int64_t>(x));
  return Lin{a.sv, lv, a.c - static_cast<std::int64_t>(ub.c)};
}
/// The constraints of `p` that do not mention `mods` (Lean `frameOf`).
Assn frameOf(const std::vector<std::size_t>& mods, const Assn& p) {
  Assn out;
  for (const Lin& e : p) {
    bool keep = true;
    for (std::size_t x : mods) {
      if (cert::coeff(e.sv, x) != 0) keep = false;
      // with arrays, also the cells whose index mentions `x` (Lean `frameOfA`)
      if (const cert::ArraysC* ac = cert::currentArrays())
        if (!cert::freeA(*ac, e, x)) keep = false;
    }
    if (keep) out.push_back(e);
  }
  return out;
}
}  // namespace

/// A call of the function `ci` of the program certificate: its parameters (variables
/// of the callee) are set to the arguments, its precondition and the bounds of its
/// arguments are proved, and only the facts that do not mention its variables survive.
/// An argument `y / c` (`>>`, `%`, `&` by a constant) of a call, for a parameter of the same signed
/// type: first stored into a scratch variable (one per argument expression, as the mini-C exporter
/// numbers it, `in.scratch`), then passed. Returns the step and the scratch variable, else none.
std::optional<std::pair<Analyzer::CertPiece, std::size_t>> Analyzer::certDivArg(CertCtx& cc, const Expr* arg,
                                                                              QualType pt, const cert::Assn& pre) {
  if (!signedInt(pt) || pt->isBooleanType()) return std::nullopt;
  if (constantValue(arg)) return std::nullopt;
  const auto* d = dyn_cast<BinaryOperator>(arg->IgnoreParenImpCasts());
  if (!d) return std::nullopt;
  switch (d->getOpcode()) {
    case BO_Shr: case BO_Div: case BO_Rem: case BO_And: break;
    default: return std::nullopt;
  }
  std::size_t t;
  if (auto it = cc.oldVar.find(d); it != cc.oldVar.end()) {
    t = it->second;
  } else {
    t = cc.oldVar[d] = cc.freshVar(cc.prefix + "?arg" + std::to_string(cc.names.size()));
    cc.oldOrder.push_back(t);
  }
  std::optional<CertPiece> p = certStoreDivision(cc, 0, t, pt, d->getLHS(), d->getOpcode(), d->getRHS(),
                                                 d->getType(), pre);
  if (!p) return std::nullopt;
  return std::make_pair(*p, t);
}

std::optional<Analyzer::CertPiece> Analyzer::certCallNode(CertCtx& cc, const CertFunInfo& ci,
                                                         const std::vector<const Expr*>& args,
                                                         const cert::Assn& pre) {
  const cert::FunJson& F = certFuns_.at(ci.index);
  CertPiece acc{mk(Node{}), pre, 0};
  for (std::size_t g = 0; g < ci.ghostVars.size(); ++g) {
    const ParmVarDecl* p = ci.ghostParams[g];
    unsigned i = p->getFunctionScopeIndex();
    if (i >= args.size()) return std::nullopt;
    std::size_t x = ci.ghostVars[g];
    std::optional<PExp> a = ctx_.hasSameUnqualifiedType(args[i]->getType(), p->getType()) ||
                                    widens(args[i]->getType(), p->getType()) || cc.uwidth.count(x)
                                ? certValueFor(cc, x, args[i])
                                : std::nullopt;
    if (!a && !cc.uwidth.count(x))
      if (auto da = certDivArg(cc, args[i], p->getType(), acc.post)) {
        acc = seqPiece(acc, da->first);
        a = PExp{cert::unitVec(da->second), 0};
      }
    std::optional<CertPiece> b = certStore(cc, 0, x, a, acc.post);
    if (!b) return std::nullopt;
    acc = seqPiece(acc, *b);
  }
  std::vector<PExp> inst;
  for (std::size_t x : ci.ghostVars) inst.push_back(PExp{cert::unitVec(x), 0});
  const bool slim = cc.potMode && slimSummary(ci);
  if (!slim)
    for (const PExp& e : ci.extraGhosts) inst.push_back(e);
  Assn goals;
  for (const Lin& e : F.pre) {
    if (slim && e.lv.size() > ci.ghostVars.size() &&
        std::any_of(e.lv.begin() + static_cast<std::ptrdiff_t>(ci.ghostVars.size()), e.lv.end(),
                    [](std::int64_t v) { return v != 0; }))
      continue;  // a fact over an extra variable: not in the shorter summary
    goals.push_back(instLin(e, inst));
  }
  std::optional<std::vector<Farkas>> pcs = cert::farkasAll(acc.post, goals);
  if (!pcs) return std::nullopt;
  std::vector<cert::SB> ubs;
  std::vector<Farkas> ucs;
  std::vector<std::uint64_t> co = F.bound.co;
  while (!co.empty() && co.back() == 0) co.pop_back();
  std::size_t nUbs = co.size();
  for (const cert::QT& t : F.bound.q) nUbs = std::max(nUbs, std::max(t.i, t.j) + 1);
  if (nUbs > inst.size()) return std::nullopt;
  for (std::size_t g = 0; g < nUbs; ++g) {
    // A bound in the caller's parameters if there is one (summaries compose), else a
    // constant.
    std::optional<cert::SB> ub;
    std::optional<std::int64_t> k = cert::upperBound(acc.post, inst[g]);
    if (auto sy = cert::symbolicUpper(acc.post, inst[g], cc.temp(), cc.gammas)) {
      std::optional<std::int64_t> v = cc.atHi(std::max<std::int64_t>(0, sy->first), sy->second);
      if (!k || (v && *v <= std::max<std::int64_t>(0, *k))) {
        cert::SB u(static_cast<std::uint64_t>(std::max<std::int64_t>(0, sy->first)));
        u.co = sy->second;
        ub = u;
      }
    }
    if (!ub && k) ub = cert::SB(static_cast<std::uint64_t>(std::max<std::int64_t>(0, *k)));
    if (!ub) return std::nullopt;
    std::optional<Farkas> fk = cert::farkas(acc.post, ubLin(inst[g], *ub));
    if (!fk) return std::nullopt;
    ubs.push_back(*ub);
    ucs.push_back(*fk);
  }
  Node n;
  n.kind = Node::Call;
  n.w = 0;  // the call's own cost is charged by the enclosing expression (costOf)
  n.f = ci.index;
  n.inst = inst;
  n.preCerts = *pcs;
  n.ubs = ubs;
  n.postCerts = ucs;
  // Lean `callBound`: w + F.c + Σ co[g] ubs[g] + Σ a ubs[i] ubs[j] (the ubs are linear).
  cert::SB bound(F.bound.c);
  for (std::size_t g = 0; g < co.size(); ++g) bound = bound + cert::scale(co[g], ubs[g]);
  for (const cert::QT& t : F.bound.q) bound = bound + cert::scale(t.a, cert::sbMul(ubs[t.i], ubs[t.j]));
  return seqPiece(acc, CertPiece{mk(n), frameOf(F.mods, acc.post), bound});
}

/// The assumed contract of a function with a trusted cost, created at its first use:
/// `CROSSCHECK_COST(n)` gives the constant bound `n`; a contract file a bound
/// `c + sum a_i * max(0, arg_i)`, its arguments being variables of the contract.
std::optional<Analyzer::CertFunInfo> Analyzer::contractFun(CertCtx& cc, const FunctionDecl* fd) {
  const FunctionDecl* key = fd->getCanonicalDecl();
  if (auto it = certContractOf_.find(key); it != certContractOf_.end()) return it->second;
  cert::FunJson F;
  CertFunInfo info;
  F.name = "contract " + fd->getQualifiedNameAsString();
  if (const AnnotateAttr* a = findAnnotation(fd, "crosscheck::cost")) {
    auto n = annotationArg(a, 0, ctx_);
    if (!n || *n < 0) return std::nullopt;
    F.bound = cert::SB(static_cast<std::uint64_t>(*n));
  } else if (const LibContract* lc = libContract(fd)) {
    F.bound = cert::SB(lc->c);
    for (unsigned i = 0; i < fd->getNumParams(); ++i) {
      auto pa = lc->perArg.find(i);
      if (pa == lc->perArg.end()) continue;
      const ParmVarDecl* p = fd->getParamDecl(i);
      if (!certInt(p->getType())) return std::nullopt;
      std::size_t x = cc.freshVar(F.name + "::" + (p->getName().empty() ? "arg" + std::to_string(i) : p->getNameAsString()));
      cc.noteType(x, p->getType(), ctx_);
      std::size_t g = info.ghostVars.size();
      info.ghostVars.push_back(x);
      info.ghostParams.push_back(p);
      F.pre.push_back(Lin{cert::unitVec(x), cert::vsmul(-1, cert::unitVec(g)), 0});
      F.pre.push_back(Lin{cert::vsmul(-1, cert::unitVec(x)), cert::unitVec(g), 0});
      if (F.bound.co.size() <= g) F.bound.co.resize(g + 1, 0);
      F.bound.co[g] = pa->second;
      F.mods.push_back(x);
    }
  } else {
    return std::nullopt;
  }
  info.index = certFuns_.size();
  certFuns_.push_back(std::move(F));
  certContractOf_[key] = info;
  return info;
}

std::optional<Analyzer::CertPiece> Analyzer::certCall(CertCtx& cc, const CallExpr* call,
                                                     const cert::Assn& pre) {
  const FunctionDecl* fd = call->getDirectCallee();
  if (!fd) return cc.failed("indirect call"), std::nullopt;
  std::vector<const Expr*> cargs(call->arg_begin(), call->arg_end());
  if (isa<CXXOperatorCallExpr>(call))
    if (const auto* md = dyn_cast<CXXMethodDecl>(fd); md && md->isInstance() && !cargs.empty())
      cargs.erase(cargs.begin());
  auto argCalls = [&](const Assn& p0) -> std::optional<CertPiece> {
    CertPiece acc{mk(Node{}), p0, 0};
    for (const Expr* a : cargs) {
      Scan sc = scanOf(a, cc.var);
      if (sc.writes) return cc.failed("assignment in an argument"), std::nullopt;
      if (sc.calls) {
        std::optional<CertPiece> inner = certCallsIn(cc, a, acc.post);
        if (!inner) return std::nullopt;
        acc = seqPiece(acc, *inner);
      }
    }
    return acc;
  };
  // A function with a trusted cost (CROSSCHECK_COST, contract file): an assumed contract.
  if (std::optional<CertFunInfo> ci = contractFun(cc, fd)) {
    std::optional<CertPiece> acc = argCalls(pre);
    if (!acc) return std::nullopt;
    // The potential mode: a call of a contract with a constant bound that writes no variable
    // (Lean `PCmd.call`).
    if (const cert::FunJson& F = certFuns_.at(ci->index);
        cc.potMode && F.mods.empty() && F.pre.empty() && F.bound.constant()) {
      Node n;
      n.kind = Node::Call;
      n.f = ci->index;
      return seqPiece(*acc, CertPiece{mk(n), acc->post, F.bound});
    }
    std::optional<CertPiece> c = certCallNode(cc, *ci, cargs, acc->post);
    if (!c) return cc.failed("call of '" + fd->getQualifiedNameAsString() + "': its contract's precondition or argument bounds could not be shown"), std::nullopt;
    return seqPiece(*acc, *c);
  }
  // A recursive call in the potential mode: the arguments stored into the parameters, one
  // after the other (as mini-C does), the call of the summary, then any value for every own
  // variable (Lean `MiniC.lower` of the exported call). The precondition at the call is kept
  // in the node (`pre`), for the choice of the rank.
  if (auto rm = cc.recGroup ? cc.recGroup->find(fd->getCanonicalDecl()) : decltype(cc.recGroup->end()){};
      cc.potMode && cc.recGroup && rm != cc.recGroup->end()) {
    std::optional<CertPiece> before = argCalls(pre);
    if (!before) return std::nullopt;
    // Before the frame: each argument `y / c` stored into its scratch variable.
    std::map<std::size_t, std::size_t> divArg;  // parameter's variable -> scratch variable
    for (const auto& [p, x] : rm->second.params) {
      unsigned i = p->getFunctionScopeIndex();
      if (i >= cargs.size()) return cc.failed("a recursive call with fewer arguments than parameters"), std::nullopt;
      if (cc.uwidth.count(x) || certValueFor(cc, x, cargs[i])) continue;
      if (auto da = certDivArg(cc, cargs[i], p->getType(), before->post)) {
        before = seqPiece(*before, da->first);
        divArg[x] = da->second;
      }
    }
    // Inside the frame: the arguments stored into the callee's parameters, then the call.
    CertPiece acc{mk(Node{}), before->post, 0};
    for (const auto& [p, x] : rm->second.params) {
      unsigned i = p->getFunctionScopeIndex();
      if (i >= cargs.size()) return cc.failed("a recursive call with fewer arguments than parameters"), std::nullopt;
      std::optional<PExp> a = ctx_.hasSameUnqualifiedType(cargs[i]->getType(), p->getType()) ||
                                      widens(cargs[i]->getType(), p->getType()) || cc.uwidth.count(x)
                                  ? certValueFor(cc, x, cargs[i])
                                  : std::nullopt;
      if (auto it = divArg.find(x); !a && it != divArg.end()) a = PExp{cert::unitVec(it->second), 0};
      std::optional<CertPiece> b = certStore(cc, 0, x, a, acc.post);
      if (!b) return std::nullopt;
      acc = seqPiece(acc, *b);
    }
    Node n;
    n.kind = Node::Call;
    n.w = 0;
    n.f = rm->second.placeholder;
    for (const auto& [p, x] : rm->second.params) n.inst.push_back(PExp{cert::unitVec(x), 0});
    n.pre = acc.post;
    acc = seqPiece(acc, CertPiece{mk(n), frameOf(cc.recMods, acc.post), 0});
    // The frame: the caller's own variables are put back after the call, as in C (Lean
    // `PCmd.frame`). Known after it: the facts after the call that do not mention them, then
    // the facts known before about them alone (Lean `frameOf`, `keptOf`, in this order).
    std::vector<std::size_t> own;
    for (const auto& [v, i] : cc.var)
      if (v->isLocalVarDeclOrParm() && v->getDeclContext() == cc.recSelfDef) own.push_back(i);
    std::sort(own.begin(), own.end());
    auto mentions = [&](const Lin& e) {
      for (std::size_t x : own)
        if (cert::coeff(e.sv, x) != 0) return true;
      return false;
    };
    auto onlyOwn = [&](const Lin& e) {
      for (std::size_t x = 0; x < e.sv.size(); ++x)
        if (e.sv[x] != 0 && !std::binary_search(own.begin(), own.end(), x)) return false;
      return true;
    };
    Assn after;
    for (const Lin& e : acc.post)
      if (!mentions(e)) after.push_back(e);
    for (const Lin& e : before->post)
      if (onlyOwn(e)) after.push_back(e);
    Node fr;
    fr.kind = Node::Frame;
    fr.keep = own;
    fr.mid = acc.post;
    fr.c1 = acc.node;
    return seqPiece(*before, CertPiece{mk(fr), after, 0});
  }
  // The potential mode: a call of a function with only a certificate with potentials, through the
  // summary its certificate will give (a placeholder, `potCallee_`): the arguments stored into its
  // parameters, its precondition proved, then any value for what it writes.
  if (const FunctionDecl* d0 = nullptr; cc.potMode && fd->hasBody(d0) && d0 && !certFunOf_.count(d0->getCanonicalDecl()))
    if (auto pit = potCallee_.find(d0->getCanonicalDecl()); pit != potCallee_.end()) {
      const PotCallee& pc = pit->second;
      std::optional<CertPiece> acc = argCalls(pre);
      if (!acc) return std::nullopt;
      for (std::size_t g = 0; g < pc.info.ghostVars.size(); ++g) {
        const ParmVarDecl* p = pc.info.ghostParams[g];
        const unsigned i = p->getFunctionScopeIndex();
        if (i >= cargs.size()) return cc.failed("a call with fewer arguments than parameters"), std::nullopt;
        const std::size_t x = pc.info.ghostVars[g];
        std::optional<PExp> a = ctx_.hasSameUnqualifiedType(cargs[i]->getType(), p->getType()) ||
                                        widens(cargs[i]->getType(), p->getType()) || cc.uwidth.count(x)
                                    ? certValueFor(cc, x, cargs[i])
                                    : std::nullopt;
        if (!a && !cc.uwidth.count(x))
          if (auto da = certDivArg(cc, cargs[i], p->getType(), acc->post)) {
            acc = seqPiece(*acc, da->first);
            a = PExp{cert::unitVec(da->second), 0};
          }
        std::optional<CertPiece> b = certStore(cc, 0, x, a, acc->post);
        if (!b) return std::nullopt;
        acc = seqPiece(*acc, *b);
      }
      std::vector<PExp> inst;
      for (std::size_t x : pc.info.ghostVars) inst.push_back(PExp{cert::unitVec(x), 0});
      Assn goals;
      for (const Lin& e : pc.pre) goals.push_back(instLin(e, inst));
      std::optional<std::vector<Farkas>> pcs = cert::farkasAll(acc->post, goals);
      if (!pcs)
        return cc.failed("call of '" + fd->getQualifiedNameAsString() + "': its precondition could not be shown"), std::nullopt;
      Node n;
      n.kind = Node::Call;
      n.w = 0;  // the call's own cost is charged by the enclosing expression (costOf)
      n.f = pc.placeholder;
      n.inst = inst;
      n.preCerts = *pcs;
      return seqPiece(*acc, CertPiece{mk(n), frameOf(pc.mods, acc->post), 0});
    }
  auto kit = cc.callKeys->find(call);
  if (kit == cc.callKeys->end())
    return cc.failed("call to a function without an analysed body"), std::nullopt;
  auto sit = cache_.find(kit->second);
  const FunctionDecl* def = nullptr;
  if (sit == cache_.end() || !fd->hasBody(def) || !def || !sit->second.ok)
    return cc.failed("call to a function that is not bounded"), std::nullopt;
  const Summary& sm = sit->second;
  const auto* body = dyn_cast_or_null<CompoundStmt>(def->getBody());
  if (!body) return cc.failed("callee without a body"), std::nullopt;
  if (cc.inlining.count(def->getCanonicalDecl()) || cc.inlining.size() > 8)
    return cc.failed("recursive or deeply nested calls"), std::nullopt;
  std::vector<const Expr*> args(call->arg_begin(), call->arg_end());
  if (isa<CXXOperatorCallExpr>(call))
    if (const auto* md = dyn_cast<CXXMethodDecl>(fd); md && md->isInstance() && !args.empty())
      args.erase(args.begin());
  // Calls in the arguments first. The cost of the arguments and of the call itself is
  // charged by the enclosing expression (costOf); here only the callee's body.
  CertPiece acc{mk(Node{}), pre, 0};
  for (const Expr* a : args) {
    Scan sc = scanOf(a, cc.var);
    if (sc.writes) return cc.failed("assignment in an argument"), std::nullopt;
    if (sc.calls) {
      std::optional<CertPiece> inner = certCallsIn(cc, a, acc.post);
      if (!inner) return std::nullopt;
      acc = seqPiece(acc, *inner);
    }
  }
  // A callee with its own certificate: a call of its summary instead of its body. A summary
  // holds for every input: when it is a constant above the analyser's bound of the callee in
  // this call's context, the body is also inlined (only in the body of the certified function,
  // the one entry of `inlining`), and the lower of the two kept.
  std::optional<CertPiece> viaSummary;
  std::string failBefore = cc.fail;
  if (auto ci = certFunOf_.find(def->getCanonicalDecl()); ci != certFunOf_.end()) {
    if (std::optional<CertPiece> c = certCallNode(cc, ci->second, args, acc.post)) {
      CertPiece whole = seqPiece(acc, *c);
      if (!(cc.inlining.size() <= 1 && whole.bound.constant() && !sm.wcet.inf && sm.wcet.v < whole.bound.c))
        return whole;
      viaSummary = whole;
    }
    cc.fail = failBefore;  // otherwise inline it
  }
  auto fallback = [&]() -> std::optional<CertPiece> {
    if (viaSummary) cc.fail = failBefore;
    return viaSummary;
  };
  std::string savedPrefix = cc.prefix;
  cc.prefix = def->getNameAsString() + "::";
  // A callee with a certificate of its own keeps its variables: the inlined code is then
  // its certified body (the names of flags of callees that it inlines itself already have
  // their prefix).
  if (auto ci = certFunOf_.find(def->getCanonicalDecl()); ci != certFunOf_.end()) {
    for (const auto& [v, i] : ci->second.vars) cc.var.emplace(v, i);
    for (const auto& [n, i] : ci->second.flags)
      cc.flagIdx.emplace(n.find("::") != std::string::npos ? n : cc.prefix + n, i);
    for (const auto& [e, i] : ci->second.olds) cc.oldVar.emplace(e, i);
  }
  // Parameters receive the arguments (evaluated in the caller's variables).
  std::vector<std::pair<std::size_t, std::optional<PExp>>> binds;
  for (unsigned i = 0; i < def->getNumParams() && i < args.size(); ++i) {
    const ParmVarDecl* p = def->getParamDecl(i);
    if (!sm.tracked.count(p) || !certNum(p->getType())) continue;
    cc.addVar(p);
    if (!cc.var.count(p)) continue;
    std::size_t x = cc.var.at(p);
    // The argument as converted to the parameter's type (an implicit conversion of
    // args[i] itself is part of the expression).
    std::optional<PExp> a = ctx_.hasSameUnqualifiedType(args[i]->getType(), p->getType()) ||
                                    widens(args[i]->getType(), p->getType()) || cc.uwidth.count(x)
                                ? certValueFor(cc, x, args[i])
                                : std::nullopt;
    binds.push_back({x, a});
  }
  for (const VarDecl* v : sm.tracked)
    if (!isa<ParmVarDecl>(v) && certNum(v->getType())) cc.addVar(v);
  // Simultaneous binding: arguments only mention the caller's variables.
  for (const auto& [x, a] : binds) {
    std::optional<CertPiece> b = certStore(cc, 0, x, a, acc.post);
    if (!b) { cc.prefix = savedPrefix; return fallback(); }
    acc = seqPiece(acc, *b);
  }
  const auto* savedPot = cc.potentials;
  const auto* savedKeys = cc.callKeys;
  cc.potentials = sm.potentials.get();
  cc.callKeys = &sm.callKeys;
  cc.inlining.insert(def->getCanonicalDecl());
  // A `return` of the callee ends the callee only: its body gets its own exits,
  // return flag and join hints, not those of the caller's enclosing loops.
  std::vector<CertCtx::Exit> savedExits;
  std::vector<cert::Assn> savedHints;
  std::swap(savedExits, cc.exits);
  std::swap(savedHints, cc.hints);
  std::size_t savedRet = cc.ret;
  cc.ret = CertCtx::none;
  std::vector<const Stmt*> list(body->body_begin(), body->body_end());
  std::optional<CertPiece> b = certList(cc, list, 0, acc.post);
  std::swap(savedExits, cc.exits);
  std::swap(savedHints, cc.hints);
  cc.ret = savedRet;
  cc.inlining.erase(def->getCanonicalDecl());
  cc.potentials = savedPot;
  cc.callKeys = savedKeys;
  cc.prefix = savedPrefix;
  if (!b) return fallback();
  CertPiece inlined = seqPiece(acc, *b);
  if (viaSummary && !(inlined.bound.constant() && inlined.bound.c < viaSummary->bound.c)) return fallback();
  ++cc.inlinedCalls;
  return inlined;
}

std::optional<Analyzer::CertPiece> Analyzer::certPeeled(CertCtx& cc, const Stmt* loop, const Expr* cond,
                                                        const Stmt* body, std::vector<const Stmt*> first,
                                                        const cert::Assn& pre) {
  first.push_back(loop);
  const std::optional<CertCtx::Peeled> saved = cc.peeled;
  cc.peeled = CertCtx::Peeled{loop, cond, body, cc.loopNest};
  ++cc.loopNest;
  std::optional<CertPiece> r = certList(cc, first, 0, pre);
  --cc.loopNest;
  cc.peeled = saved;
  return r;
}

std::optional<Analyzer::CertPiece> Analyzer::certStmt(CertCtx& cc, const Stmt* st, const cert::Assn& pre) {
  if (cc.prefix.empty()) cc.line = lineOf(st->getBeginLoc());
  if (const auto* cs = dyn_cast<CompoundStmt>(st)) {
    std::vector<const Stmt*> list(cs->body_begin(), cs->body_end());
    return certList(cc, list, 0, pre);
  }
  if (isa<NullStmt>(st)) return CertPiece{mk(Node{}), pre, 0};
  if (const auto* ds = dyn_cast<DeclStmt>(st)) {
    std::vector<const Stmt*> none;
    CertPiece acc{mk(Node{}), pre, 0};
    bool firstDone = false;
    for (const Decl* d : ds->decls()) {
      const auto* vd = dyn_cast<VarDecl>(d);
      if (!vd) continue;
      if (vd->isStaticLocal()) continue;  // initialised once, before the first call
      const Expr* init = vd->getInit();
      minic::MovedScope moved(movedNow);
      bool any = false;
      std::optional<CertPiece> u = certUpdates(cc, init, true, moved, any, acc.post);
      if (!u) return std::nullopt;
      if (any) {
        acc = firstDone ? seqPiece(acc, *u) : *u;
        firstDone = true;
      }
      Scan sc = scanOf(init, cc.var);
      if (sc.writes) return cc.failed("assignment inside an expression"), std::nullopt;
      std::optional<CertPiece> p;
      auto it = cc.var.find(vd);
      CertPiece before{mk(Node{}), acc.post, 0};
      if (sc.calls) {
        std::optional<CertPiece> c = certCallsIn(cc, init, acc.post);
        if (!c) return std::nullopt;
        before = *c;
      }
      std::uint64_t wd = (init ? costOf(init) : 0) + (init && isIntType(vd->getType()) ? w_.assign : 0);
      if (it != cc.var.end()) {
        std::optional<PExp> a = init ? certValueFor(cc, it->second, init) : std::nullopt;
        p = std::nullopt;
        if (!a && init && !sc.calls)
          if (auto el = minic::constElement(init, vd->getType(), ctx_))
            p = certRead(cc, wd, it->second, el->first, el->second, before.post);
        if (!p && !a && init) p = certStoreTable(cc, wd, it->second, vd->getType(), init, before.post);
        if (!p && !a && init) p = certStoreCond(cc, wd, it->second, init, before.post);
        if (!p && !a && init)
          if (const auto* d = dyn_cast<BinaryOperator>(init->IgnoreParenImpCasts()))
            p = certStoreDivision(cc, wd, it->second, vd->getType(), d->getLHS(), d->getOpcode(),
                                  d->getRHS(), d->getType(), before.post);
        if (!p) p = certStore(cc, wd, it->second, a, before.post);
      } else {
        Node n;
        n.kind = Node::Havoc;
        n.w = wd;
        n.x = cc.dummy;
        p = CertPiece{mk(n), before.post, wd};
      }
      if (p && sc.calls) p = seqPiece(before, *p);
      if (!p) return std::nullopt;
      if (!firstDone) {
        acc = *p;
        firstDone = true;
      } else {
        Node s;
        s.kind = Node::Seq;
        s.c1 = acc.node;
        s.mid = acc.post;
        s.b1 = acc.bound;
        s.b2 = p->bound;
        s.c2 = p->node;
        acc = CertPiece{mk(s), p->post, acc.bound + p->bound};
      }
    }
    return acc;
  }
  if (const auto* is = dyn_cast<IfStmt>(st))
    return certIf(cc, is, flatten(is->getThen()), flatten(is->getElse()), pre);
  if (const auto* sw = dyn_cast<SwitchStmt>(st)) return certSwitch(cc, sw, pre);
  if (cc.peeled && cc.peeled->loop == st) {
    // the loop after its first iteration (`certPeeled`), at its own depth
    const CertCtx::Peeled p = *cc.peeled;  // kept: a guarded continuation may lower it twice
    const std::size_t inner = cc.loopNest;
    cc.loopNest = p.nest;
    std::optional<CertPiece> r = certLoop(cc, st, p.cond, p.body, nullptr, pre);
    cc.loopNest = inner;
    return r;
  }
  if (const auto* ws = dyn_cast<WhileStmt>(st)) {
    if (ws->getConditionVariable()) return cc.failed("condition variable"), std::nullopt;
    return certLoop(cc, ws, ws->getCond(), ws->getBody(), nullptr, pre);
  }
  if (const auto* dw = dyn_cast<DoStmt>(st)) {
    // `do b while (c)` as `b; while (c) b` (Lean `MiniC.JStmt.desugar`), for a body
    // without jumps or `switch` anywhere inside (the two copies of the body would need
    // their flags named alike). A body left only by `return`: the first copy is lowered
    // with the loop after it in the same list, so that a `return` there guards the loop
    // as the elimination of jumps does (`MiniC.elim`, case `doLoop`: the loop is the
    // continuation of the first copy).
    {
      struct OnlyRet : RecursiveASTVisitor<OnlyRet> {
        bool ret = false, other = false;
        bool VisitBreakStmt(BreakStmt*) { other = true; return true; }
        bool VisitContinueStmt(ContinueStmt*) { other = true; return true; }
        bool VisitReturnStmt(ReturnStmt*) { ret = true; return true; }
        bool VisitSwitchStmt(SwitchStmt*) { other = true; return true; }
        bool VisitGotoStmt(GotoStmt*) { other = true; return true; }
      } orr;
      orr.TraverseStmt(const_cast<Stmt*>(dw->getBody()));
      Scan tsc = scanOf(dw->getCond(), cc.var);
      if (orr.ret && !orr.other && !tsc.writes && !tsc.calls && !std::getenv("CROSSCHECK_DO_FLAGS"))
        if (std::optional<CertPiece> r = certPeeled(cc, dw, dw->getCond(), dw->getBody(), flatten(dw->getBody()), pre))
          return r;
    }
    struct JumpAny : RecursiveASTVisitor<JumpAny> {
      bool any = false;
      bool VisitBreakStmt(BreakStmt*) { any = true; return true; }
      bool VisitContinueStmt(ContinueStmt*) { any = true; return true; }
      bool VisitReturnStmt(ReturnStmt*) { any = true; return true; }
      bool VisitSwitchStmt(SwitchStmt*) { any = true; return true; }
      bool VisitGotoStmt(GotoStmt*) { any = true; return true; }
    } ja;
    ja.TraverseStmt(const_cast<Stmt*>(dw->getBody()));
    if (ja.any) {
      // Left by `break` or `return` only (no `continue`, which would go to the test, no
      // `switch` or `goto`): `for (;;) { body; if (!test) break; }`, the same executions.
      struct Other : RecursiveASTVisitor<Other> {
        bool any = false, next = false;
        bool VisitContinueStmt(ContinueStmt*) { next = true; return true; }
        bool VisitSwitchStmt(SwitchStmt*) { any = true; return true; }
        bool VisitGotoStmt(GotoStmt*) { any = true; return true; }
      } ot;
      ot.TraverseStmt(const_cast<Stmt*>(dw->getBody()));
      Scan tsc = scanOf(dw->getCond(), cc.var);
      // With a `continue`, only for a graph certificate: its program is the exported source
      // (`minic::Result::graphOnly`), and this one, which is not that loop, gives names and hints.
      const bool graphOnly = cc.potMode && !lowering_ && opts_.minic && !opts_.graphCertificatesPath.empty();
      if (ot.any || (ot.next && !graphOnly) || tsc.writes || tsc.calls)
        return cc.failed("do loop with a jump or a switch in its body"), std::nullopt;
      cc.doTest = dw->getCond();
      return certLoop(cc, dw, nullptr, dw->getBody(), nullptr, pre);
    }
    std::optional<CertPiece> first = certList(cc, flatten(dw->getBody()), 0, pre);
    if (!first) return std::nullopt;
    std::optional<CertPiece> l = certLoop(cc, dw, dw->getCond(), dw->getBody(), nullptr, first->post);
    if (!l) return std::nullopt;
    return seqPiece(*first, *l);
  }
  if (const auto* fs = dyn_cast<ForStmt>(st)) {
    if (fs->getConditionVariable()) return cc.failed("condition variable"), std::nullopt;
    CertPiece init{mk(Node{}), pre, 0};
    if (fs->getInit()) {
      std::optional<CertPiece> i = certStmt(cc, fs->getInit(), pre);
      if (!i) return std::nullopt;
      init = *i;
    }
    // `for (init; ; ) { b; if (c) break; }` as `init; b; while (!c) b` (the exporter's
    // `do { b } while (!c)`, `minic::breakAtEndLoop`), the test of the `if` paid as the loop's.
    if (std::optional<minic::BreakAtEnd> be = minic::breakAtEndLoop(fs, ctx_)) {
      Expr* neg = UnaryOperator::Create(ctx_, const_cast<Expr*>(be->test), UO_LNot, ctx_.IntTy, VK_PRValue,
                                        OK_Ordinary, be->test->getExprLoc(), false, FPOptionsOverride());
      std::vector<Stmt*> bs;
      for (const Stmt* b : be->body) bs.push_back(const_cast<Stmt*>(b));
      Stmt* body = CompoundStmt::Create(ctx_, bs, FPOptionsOverride(), fs->getBeginLoc(), fs->getEndLoc());
      cc.testWeight[fs] = costOf(be->test) + w_.branch;
      std::vector<const Stmt*> first;
      for (const Stmt* b : be->body)
        for (const Stmt* x : flatten(b)) first.push_back(x);
      std::optional<CertPiece> r = certPeeled(cc, fs, neg, body, first, init.post);
      if (!r) return std::nullopt;
      return fs->getInit() ? seqPiece(init, *r) : *r;
    }
    std::optional<CertPiece> l = certLoop(cc, fs, fs->getCond(), fs->getBody(), fs->getInc(), init.post);
    if (!l) return std::nullopt;
    if (!fs->getInit()) return l;
    Node s;
    s.kind = Node::Seq;
    s.c1 = init.node;
    s.mid = init.post;
    s.b1 = init.bound;
    s.b2 = l->bound;
    s.c2 = l->node;
    return CertPiece{mk(s), l->post, init.bound + l->bound};
  }
  if (const auto* rs = dyn_cast<ReturnStmt>(st)) {
    const Expr* v = rs->getRetValue();
    minic::MovedScope moved(movedNow);
    bool any = false;
    std::optional<CertPiece> u = certUpdates(cc, v, true, moved, any, pre);
    if (!u) return std::nullopt;
    if (any) {
      std::optional<CertPiece> r = certStmt(cc, st, u->post);
      if (!r) return std::nullopt;
      return seqPiece(*u, *r);
    }
    Scan sc = scanOf(v, cc.var);
    if (sc.writes) return cc.failed("assignment inside an expression"), std::nullopt;
    Node n;
    n.kind = Node::Havoc;
    n.x = cc.dummy;
    if (sc.calls) {
      std::optional<CertPiece> c = certCallsIn(cc, v, pre);
      if (!c) return std::nullopt;
      n.w = costOf(v) + w_.ret;
      return seqPiece(*c, CertPiece{mk(n), c->post, n.w});
    }
    n.w = costOf(v) + w_.ret;
    return CertPiece{mk(n), pre, n.w};
  }
  if (const auto* e = dyn_cast<Expr>(st)) {
    if (asMarker(e, "require") || asMarker(e, "forall")) return CertPiece{mk(Node{}), pre, 0};
    // A trusted assumption (listed in the report's assumptions): the node `assume` keeps the
    // conjuncts that the fragment expresses (dropping the others only weakens it) and
    // blocks the executions where they fail (Lean `check`, case `assume`).
    if (const CallExpr* m = asMarker(e, "assume")) {
      const Expr* c = m->getNumArgs() ? m->getArg(0) : nullptr;
      Scan sc = scanOf(c, cc.var);
      if (sc.calls || sc.writes) return cc.failed("CROSSCHECK_ASSUME with a call or an assignment"), std::nullopt;
      std::vector<PExp> gs;
      bool unknown = false;
      if (!certTestList(cc, c, gs, unknown)) return cc.failed("CROSSCHECK_ASSUME not in the fragment"), std::nullopt;
      Node n;
      n.kind = Node::Assume;
      n.gs = gs;
      Assn post = pre;
      for (const PExp& g : gs) post.push_back(cert::toLin(g));
      return CertPiece{mk(n), post, 0};
    }
    if (asMarker(e, "loop_bound"))
      return cc.failed("trusted annotation (CROSSCHECK_LOOP_BOUND) not in the fragment yet"), std::nullopt;
    return certExpr(cc, e, pre);
  }
  if (const auto* as = dyn_cast<AttributedStmt>(st)) return certStmt(cc, as->getSubStmt(), pre);
  if (const auto* ls = dyn_cast<LabelStmt>(st); minic::inertLabel(ls)) return certStmt(cc, ls->getSubStmt(), pre);
  return cc.failed(std::string("statement not in the fragment (") + st->getStmtClassName() + ")"),
         std::nullopt;
}

namespace {
/// Variables that can influence control: those of tests and potentials, closed
/// under the assignments and parameter passing that feed them. The others are not
/// variables of the certificate (their assignments only cost their weight).
struct FlowScan : RecursiveASTVisitor<FlowScan> {
  std::set<const VarDecl*> control;
  /// The arguments whose values a function's contract cost depends on.
  std::function<std::vector<unsigned>(const FunctionDecl*)> costArgs;
  std::vector<std::pair<const VarDecl*, std::set<const VarDecl*>>> flows;
  std::set<const FunctionDecl*> seen;
  static std::set<const VarDecl*> varsOf(const Stmt* s) {
    struct V : RecursiveASTVisitor<V> {
      std::set<const VarDecl*> out;
      bool VisitDeclRefExpr(DeclRefExpr* d) {
        if (const auto* v = dyn_cast<VarDecl>(d->getDecl())) out.insert(v);
        return true;
      }
    } v;
    if (s) v.TraverseStmt(const_cast<Stmt*>(s));
    return v.out;
  }
  static const VarDecl* lhsVar(const Expr* e) {
    if (const auto* d = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts())) return dyn_cast<VarDecl>(d->getDecl());
    return nullptr;
  }
  void test(const Expr* e) {
    auto vs = varsOf(e);
    control.insert(vs.begin(), vs.end());
  }
  bool VisitIfStmt(IfStmt* s) { test(s->getCond()); return true; }
  bool VisitWhileStmt(WhileStmt* s) { test(s->getCond()); return true; }
  bool VisitForStmt(ForStmt* s) { test(s->getCond()); return true; }
  bool VisitDoStmt(DoStmt* s) { test(s->getCond()); return true; }
  bool VisitSwitchStmt(SwitchStmt* s) { test(s->getCond()); return true; }
  bool VisitConditionalOperator(ConditionalOperator* c) { test(c->getCond()); return true; }
  bool VisitBinaryOperator(BinaryOperator* e) {
    if (e->isLogicalOp()) test(e);
    if (e->isAssignmentOp())
      if (const VarDecl* v = lhsVar(e->getLHS())) {
        auto src = varsOf(e->getRHS());
        if (e->isCompoundAssignmentOp()) src.insert(v);
        flows.push_back({v, src});
      }
    return true;
  }
  bool VisitVarDecl(VarDecl* v) {
    if (v->getInit()) flows.push_back({v, varsOf(v->getInit())});
    return true;
  }
  bool VisitCallExpr(CallExpr* c) {
    const FunctionDecl* fd = c->getDirectCallee();
    const FunctionDecl* def = nullptr;
    if (fd && costArgs)
      for (unsigned i : costArgs(fd))
        if (i < c->getNumArgs()) test(c->getArg(i));
    if (!fd || !fd->hasBody(def) || !def) return true;
    unsigned first = 0;
    if (isa<CXXOperatorCallExpr>(c))
      if (const auto* md = dyn_cast<CXXMethodDecl>(fd); md && md->isInstance()) first = 1;
    for (unsigned i = 0; i + first < c->getNumArgs() && i < def->getNumParams(); ++i)
      flows.push_back({def->getParamDecl(i), varsOf(c->getArg(i + first))});
    if (seen.insert(def->getCanonicalDecl()).second && def->getBody())
      TraverseStmt(def->getBody());
    return true;
  }
  /// Not evaluated, except that the variables of an assumption are the certificate's: the
  /// source states it as it is written (`n == m` with `m` read nowhere else).
  bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr* s) {
    if (const CallExpr* m = asMarker(s, "assume"); m && m->getNumArgs()) test(m->getArg(0));
    return true;
  }
  std::set<const VarDecl*> close() {
    std::set<const VarDecl*> r = control;
    for (bool changed = true; changed;) {
      changed = false;
      for (const auto& [t, src] : flows)
        if (r.count(t))
          for (const VarDecl* v : src) changed |= r.insert(v).second;
    }
    return r;
  }
};
}  // namespace

bool Analyzer::certificate(const FunctionDecl* def, std::string& reason, cert::SB& bound,
                           std::optional<std::uint64_t>& numeric, std::string& summary, bool potMode) {
  FnCtx& fc = cur();
  CertCtx cc;
  cc.potMode = potMode;
  // A function of a recursive group: only in the potential mode, lowered with its group
  // (`certifyGroup`, which sets `lowering_`), with a summary of its own (Lean `recGroupOk`).
  if (potMode && lowering_) {
    cc.recGroup = &lowering_->members;
    cc.recSelfDef = def;
    cc.recMods = lowering_->mods;
    // the variables of its parameters are fixed for the group; its other variables are those
    // of the round before, if any (so that the rounds agree)
    for (const auto& [q, x] : lowering_->members.at(def->getCanonicalDecl()).params) cc.var[q] = x;
    if (auto sv = lowering_->saved.find(def->getCanonicalDecl()); sv != lowering_->saved.end()) {
      for (const auto& [v, i] : sv->second.vars) cc.var.emplace(v, i);
      cc.flagIdx = sv->second.flags;
      cc.oldVar = sv->second.olds;
    }
  } else if (std::vector<const FunctionDecl*> grp = recGroupOf(def); !grp.empty()) {
    if (potMode && std::find(pendingGroups_.begin(), pendingGroups_.end(), grp) == pendingGroups_.end())
      pendingGroups_.push_back(grp);
    reason = potMode ? "recursive: certified with its group, once all its functions are analysed"
                     : "recursive function (not in the fragment yet)";
    return false;
  }
  // The variables of the program certificate of the translation unit; this function's
  // own variables are added to them (kept only if its certificate is emitted).
  cc.names = certNames_;
  cc.uwidth = certUWidth_;
  cc.narrow = certNarrow_;
  cc.globalVar = certGlobalVar_;
  cc.prefix = def->getQualifiedNameAsString() + "::";
  cc.potentials = &fc.potentials;
  cc.callKeys = &fc.callKeys;
  cc.inlining.insert(def->getCanonicalDecl());
  {
    FlowScan fs;
    fs.costArgs = [this](const FunctionDecl* f) {
      std::vector<unsigned> out;
      if (const LibContract* lc = libContract(f))
        for (const auto& [i, a] : lc->perArg) out.push_back(i);
      return out;
    };
    fs.seen.insert(def->getCanonicalDecl());
    fs.TraverseStmt(def->getBody());
    auto addSlots = [&](const std::map<const Stmt*, LoopPotential>& m) {
      for (const auto& [l, lp] : m)
        for (std::size_t i = 0; i < lp.slots.size() && i < lp.rank.weights.size(); ++i)
          if (lp.rank.weights[i].num != 0) fs.control.insert(lp.slots[i]);
    };
    addSlots(fc.potentials);
    for (const auto& [key, sm] : cache_)
      if (sm.potentials && fs.seen.count(key.first)) addSlots(*sm.potentials);
    cc.relevant = fs.close();
  }
  // Variables: integer parameters, then tracked locals (signed or unsigned).
  for (unsigned i = 0; i < def->getNumParams(); ++i) {
    const ParmVarDecl* p = def->getParamDecl(i);
    if (fc.tracked.count(p) && certNum(p->getType())) cc.addVar(p);
  }
  std::vector<const VarDecl*> locals;
  for (const VarDecl* v : fc.tracked)
    if (!isa<ParmVarDecl>(v) && certNum(v->getType())) locals.push_back(v);
  std::sort(locals.begin(), locals.end(),
            [](const VarDecl* a, const VarDecl* b) { return a->getLocation() < b->getLocation(); });
  for (const VarDecl* v : locals) cc.addVar(v);
  for (const auto& [k, id] : fc.summary.fieldSyms)
    cc.fieldVar[k] = cc.freshVar(cc.prefix + k.first->getNameAsString() + "->" + k.second->getNameAsString());
  cc.prefix.clear();

  // Precondition: the declared ranges and requirements on the parameters, and
  // `x_p = gamma_p` for each integer parameter: its value at entry is a logical
  // variable, in which the bound is expressed (a summary).
  Assn pre;
  CertFunInfo info;
  for (unsigned i = 0; i < def->getNumParams(); ++i) {
    auto it = cc.var.find(def->getParamDecl(i));
    if (it == cc.var.end()) continue;
    std::size_t g = info.ghostVars.size();
    info.ghostVars.push_back(it->second);
    info.ghostParams.push_back(def->getParamDecl(i));
    pre.push_back(Lin{cert::unitVec(it->second), cert::vsmul(-1, cert::unitVec(g)), 0});
    pre.push_back(Lin{cert::vsmul(-1, cert::unitVec(it->second)), cert::unitVec(g), 0});
  }
  // An integer parameter named only by a `CROSSCHECK_FORALL` (potential mode) gets a variable and a
  // logical variable too, so that the property can mention its value at entry.
  if (potMode)
    if (const auto* cb = dyn_cast_or_null<CompoundStmt>(def->getBody()))
      for (const Stmt* st : cb->body()) {
        if (asMarker(st, "require")) continue;
        if (!asMarker(st, "forall")) break;
        std::function<void(const Stmt*)> visit = [&](const Stmt* x) {
          if (!x) return;
          if (const auto* d = dyn_cast<DeclRefExpr>(x))
            if (const auto* q = dyn_cast<ParmVarDecl>(d->getDecl()))
              if (q->getDeclContext() == def && q->getType()->isIntegerType() && !cc.var.count(q)) {
                const std::size_t v = cc.freshVar(cc.prefix + q->getNameAsString());
                cc.var[q] = v;
                const std::size_t g = info.ghostVars.size();
                info.ghostVars.push_back(v);
                info.ghostParams.push_back(q);
                pre.push_back(Lin{cert::unitVec(v), cert::vsmul(-1, cert::unitVec(g)), 0});
                pre.push_back(Lin{cert::vsmul(-1, cert::unitVec(v)), cert::unitVec(g), 0});
              }
          for (const Stmt* c : x->children()) visit(c);
        };
        visit(st);
      }
  if (opts_.symbolic && !potMode) {  // (a potential's coefficients may be negative)
    // gamma = -x for each parameter, and gamma = x - y for each pair of up to three.
    auto ghost = [&](const PExp& e, const std::string& name) {
      std::size_t g = info.ghostVars.size() + info.extraGhosts.size();
      info.extraGhosts.push_back(e);
      info.extraNames.push_back(name);
      pre.push_back(Lin{e.sv, cert::vsmul(-1, cert::unitVec(g)), e.c});
      pre.push_back(Lin{cert::vsmul(-1, e.sv), cert::unitVec(g), -e.c});
    };
    const std::size_t n = info.ghostVars.size();
    for (std::size_t i = 0; i < n; ++i)
      ghost(PExp{cert::vsmul(-1, cert::unitVec(info.ghostVars[i])), 0}, "-" + info.ghostParams[i]->getNameAsString());
    if (n <= 3)
      for (std::size_t i = 0; i < n; ++i)
        for (std::size_t j = 0; j < n; ++j)
          if (i != j)
            ghost(PExp{cert::vadd(cert::unitVec(info.ghostVars[i]), cert::vsmul(-1, cert::unitVec(info.ghostVars[j]))), 0},
                  info.ghostParams[i]->getNameAsString() + "-" + info.ghostParams[j]->getNameAsString());
  }
  if (potMode && lowering_) {
    // A function of a recursive group: gamma = x - y for each pair of up to three parameters,
    // defined from the parameters (Lean `FunCert.defs`, computed by the checker at each call), so
    // that its summary's bound may be in `hi - lo` (its facts are in the precondition from the start).
    std::vector<Lin>& defs = potDefs_[def->getQualifiedNameAsString()];
    defs.clear();
    const std::size_t n = info.ghostVars.size();
    if (n >= 2 && n <= 3)
      for (std::size_t i = 0; i < n; ++i)
        for (std::size_t j = 0; j < n; ++j)
          if (i != j) {
            const std::size_t g = info.ghostVars.size() + info.extraGhosts.size();
            const PExp e{cert::vadd(cert::unitVec(info.ghostVars[i]), cert::vsmul(-1, cert::unitVec(info.ghostVars[j]))), 0};
            info.extraGhosts.push_back(e);
            info.extraNames.push_back(info.ghostParams[i]->getNameAsString() + " - " + info.ghostParams[j]->getNameAsString());
            pre.push_back(Lin{e.sv, cert::vsmul(-1, cert::unitVec(g)), 0});
            pre.push_back(Lin{cert::vsmul(-1, e.sv), cert::unitVec(g), 0});
            defs.push_back(Lin{{}, cert::vadd(cert::unitVec(i), cert::vsmul(-1, cert::unitVec(j))), 0});
          }
  }
  cc.gammas = info.ghostVars.size() + info.extraGhosts.size();
  cc.depth = cc.gammas;
  cc.depthBase = cc.gammas;
  // The arrays the function reads (potential mode): numbered by the parameter's position, with the
  // properties of the leading `CROSSCHECK_FORALL`s (over the parameters' logical variables).
  for (unsigned i = 0; i < def->getNumParams(); ++i) cc.arrays.names.push_back(def->getParamDecl(i)->getNameAsString());
  if (potMode)
    if (const auto* cb = dyn_cast_or_null<CompoundStmt>(def->getBody()))
      for (const Stmt* st : cb->body()) {
        if (asMarker(st, "require")) continue;
        const CallExpr* m = asMarker(st, "forall");
        if (!m) break;
        readForall(cc, def, info.ghostParams, m);
      }
  if (const char* d = std::getenv("CROSSCHECK_ARR_DEBUG"); d && *d == '1' && potMode)
    llvm::errs() << "[arr] " << def->getNameAsString() << ": " << cc.arrays.pres.size() << " properties\n";
  std::map<SymId, std::size_t> paramIndex;
  for (unsigned i = 0; i < def->getNumParams(); ++i)
    if (i < fc.summary.paramSyms.size() && fc.summary.paramSyms[i])
      if (auto it = cc.var.find(def->getParamDecl(i)); it != cc.var.end())
        paramIndex[*fc.summary.paramSyms[i]] = it->second;
  for (const auto& [k, id] : fc.summary.fieldSyms)
    if (auto it = cc.fieldVar.find(k); it != cc.fieldVar.end()) paramIndex[id] = it->second;
  std::vector<Constraint> entryFacts = fc.summary.requires_;
  entryFacts.insert(entryFacts.end(), fc.summary.assumedInputs.begin(), fc.summary.assumedInputs.end());
  for (const Constraint& c : entryFacts) {
    if (c.e.poisoned()) continue;
    Lin l;
    l.c = c.e.constantTerm();
    bool ok = true;
    for (const auto& [s, k] : c.e.terms()) {
      auto it = paramIndex.find(s);
      if (it == paramIndex.end()) { ok = false; break; }
      if (l.sv.size() <= it->second) l.sv.resize(it->second + 1, 0);
      l.sv[it->second] = k;
    }
    if (ok) pre.push_back(l);
  }
  // Unsigned parameters lie in [0, 2^w - 1] (upper limit only for w <= 32, so that
  // the constant fits; leaving it out only weakens the precondition).
  std::vector<Lin> big;  // the ranges of unsigned parameters (and `p <= 2^62` for 64 bits)
  for (unsigned i = 0; i < def->getNumParams(); ++i) {
    auto it = cc.var.find(def->getParamDecl(i));
    if (it == cc.var.end()) continue;
    auto uw = cc.uwidth.find(it->second);
    if (uw == cc.uwidth.end()) continue;
    if (const auto nr = cc.narrow.find(it->second); nr != cc.narrow.end()) {
      for (const Lin& e : {Lin{cert::vsmul(-1, cert::unitVec(it->second)), {}, nr->second.first},
                           Lin{cert::unitVec(it->second), {}, -nr->second.second}})
        pre.push_back(e), big.push_back(e);
      continue;
    }
    Lin lo;
    lo.sv = cert::vsmul(-1, cert::unitVec(it->second));
    pre.push_back(lo);
    big.push_back(lo);
    if (uw->second <= 32) {
      Lin up;
      up.sv = cert::unitVec(it->second);
      up.c = -((std::int64_t(1) << uw->second) - 1);
      pre.push_back(up);
      big.push_back(up);
    } else {
      // A 64-bit unsigned parameter: at most 2^62, a condition of the certificate (not given by
      // its type), proved at every call; so that a counter up to it can be stored without
      // wrap-around (the stores of certStore are checked up to 2^62)
      Lin up;
      up.sv = cert::unitVec(it->second);
      up.c = -(std::int64_t(1) << 62);
      pre.push_back(up);
      big.push_back(up);
    }
  }
  pre = cert::normalize(pre);
  std::vector<PExp> ghostExprs;
  for (std::size_t x : info.ghostVars) ghostExprs.push_back(PExp{cert::unitVec(x), 0});
  for (const PExp& e : info.extraGhosts) ghostExprs.push_back(e);
  for (const PExp& ge : ghostExprs) {
    std::optional<std::int64_t> hi = cert::upperBound(pre, ge);
    cc.gammaHi.push_back(hi ? std::optional<std::uint64_t>(static_cast<std::uint64_t>(std::max<std::int64_t>(0, *hi)))
                            : std::nullopt);
  }

  const auto* body = dyn_cast_or_null<CompoundStmt>(def->getBody());
  if (!body) { reason = "no body"; return false; }
  std::vector<const Stmt*> list(body->body_begin(), body->body_end());
  const CertCtx initial = cc;
  // while it is lowered, substitutions and eliminations follow the cells (`cert::ArraysScope`)
  cert::ArraysScope arraysScope(&cc.arrays);
  std::optional<CertPiece> p = certList(cc, list, 0, pre);
  if (!p && searchBudgetLeft()) {
    const std::string why = cc.fail;
    cc = initial;
    cc.preferSize = true;
    p = certList(cc, list, 0, pre);
    if (!p) cc.fail = why;
  }
  // The ranges of unsigned parameters left out when the function does not need them: callers
  // then need not prove them (`isqrt_usqrt(isqrt_l, ...)`, a global of unknown value; `x` only
  // shifted): the same constant bound without them
  // (only for a constant bound: a bound in a parameter may need its range in the searches that
  // follow, a counter up to a 64-bit size, `copyBytes`)
  // (not for certificates with potentials, whose lowering computes no bound)
  if (p && !potMode && !big.empty() && p->bound.constant() && searchBudgetLeft()) {
    Assn pre2;
    for (const Lin& e : pre)
      if (std::find(big.begin(), big.end(), e) == big.end()) pre2.push_back(e);
    CertCtx c2 = initial;
    c2.gammaHi.clear();
    for (const PExp& ge : ghostExprs) {
      std::optional<std::int64_t> hi = cert::upperBound(pre2, ge);
      c2.gammaHi.push_back(hi ? std::optional<std::uint64_t>(static_cast<std::uint64_t>(std::max<std::int64_t>(0, *hi)))
                              : std::nullopt);
    }
    std::optional<CertPiece> p2 = certList(c2, list, 0, pre2);
    if (p2 && p2->bound == p->bound) {
      p = std::move(p2);
      cc = std::move(c2);
      pre = std::move(pre2);
    }
  }
  // The variables created (also those of contracts) stay in the program's table.
  certNames_ = cc.names;
  certUWidth_ = cc.uwidth;
  certNarrow_ = cc.narrow;
  certGlobalVar_ = cc.globalVar;
  if (!p) {
    reason = cc.fail.empty() ? "unsupported construct" : cc.fail;
    return false;
  }
  NodeP top = weaken(pre, identityCerts(pre), p->bound, p->post, {}, p->node);
  if (opts_.certMaxNodes) {
    // The size of the tree as written, shared parts at each use; stopped past the limit.
    std::uint64_t n = 0;
    std::function<void(const cert::Node*)> count = [&](const cert::Node* x) {
      if (!x || n > opts_.certMaxNodes) return;
      ++n;
      count(x->c1.get());
      count(x->c2.get());
    };
    count(top.get());
    if (n > opts_.certMaxNodes) {
      reason = "certificate too large (above " + std::to_string(opts_.certMaxNodes) + " nodes, option cert-max-nodes)";
      return false;
    }
  }
  auto exportSource = [&](cert::FunJson& fj) {
    // The C function as mini-C, from its syntax alone (not from the certificate).
    minic::Inputs in;
    in.vars = &cc.var;
    in.fields = &cc.fieldVar;
    in.costOf = [this](const Expr* e) { return costOf(e); };
    in.splitTests = cc.potMode;
    in.forGraph = cc.potMode && !lowering_;  // (a recursive group needs its other certificates)
    in.assign = w_.assign;
    in.branch = w_.branch;
    in.ret = w_.ret;
    in.isRequire = [](const Stmt* st) {
      return asMarker(st, "require") != nullptr || asMarker(st, "forall") != nullptr;
    };
    in.isTrusted = [](const Stmt* st) {
      return asMarker(st, "loop_bound") != nullptr;
    };
    in.assumed = [](const Stmt* st) -> const Expr* {
      const CallExpr* m = asMarker(st, "assume");
      return m && m->getNumArgs() ? m->getArg(0) : nullptr;
    };
    in.scratch = cc.oldVar;
    in.flag = [&cc](const std::string& name) -> std::optional<std::size_t> {
      auto it = cc.flagIdx.find(name);
      if (it == cc.flagIdx.end()) return std::nullopt;
      return it->second;
    };
    in.callee = [this, &cc, potMode](const FunctionDecl* fd) -> std::optional<minic::CalleeInfo> {
      if (cc.recGroup)
        if (auto rm = cc.recGroup->find(fd->getCanonicalDecl()); rm != cc.recGroup->end()) {
          minic::CalleeInfo r;
          r.index = rm->second.placeholder;
          r.params = rm->second.params;
          return r;
        }
      const CertFunInfo* ci = nullptr;
      const FunctionDecl* d = nullptr;
      if (auto it = certContractOf_.find(fd->getCanonicalDecl()); it != certContractOf_.end())
        ci = &it->second;
      else if (fd->hasBody(d) && d)
        if (auto it2 = certFunOf_.find(d->getCanonicalDecl()); it2 != certFunOf_.end()) ci = &it2->second;
      if (!ci && potMode && d)  // a function with only a certificate with potentials: its placeholder
        if (auto it3 = potCallee_.find(d->getCanonicalDecl()); it3 != potCallee_.end()) {
          minic::CalleeInfo r;
          r.index = it3->second.placeholder;
          for (std::size_t g = 0; g < it3->second.info.ghostVars.size(); ++g)
            r.params.push_back({it3->second.info.ghostParams[g], it3->second.info.ghostVars[g]});
          r.plain = true;
          return r;
        }
      if (!ci) return std::nullopt;
      minic::CalleeInfo r;
      r.index = ci->index;
      for (std::size_t g = 0; g < ci->ghostVars.size(); ++g) r.params.push_back({ci->ghostParams[g], ci->ghostVars[g]});
      r.plain = ci->extraGhosts.empty() || (potMode && slimSummary(*ci));
      return r;
    };
    minic::Result r = minic::exportFunction(def, ctx_, in);
    fj.source = r.json;
    fj.sourceRefused = r.reason;
    fj.graphOnly = r.graphOnly;
  };
  if (potMode) {
    cert::FunJson pj;
    pj.name = def->getQualifiedNameAsString();
    pj.pre = pre;
    pj.body = top;
    pj.inlines = cc.inlinedCalls > 0;
    if (!cc.arrays.cells.empty()) {
      // the partners of the cells at each assignment, once (Lean `ACtx.partner`): the cells that a
      // potential over the cells read becomes before the assignment (`i = 0`: `a[0]`)
      std::vector<std::pair<std::size_t, PExp>> asg;
      std::function<void(const NodeP&)> collect = [&](const NodeP& m) {
        if (!m) return;
        if (m->kind == Node::Assign) asg.push_back({m->x, m->a});
        collect(m->c1);
        collect(m->c2);
        for (const cert::CaseBody& cb : m->cases) collect(cb.body);
      };
      collect(top);
      const std::vector<cert::CellC> read = cc.arrays.cells;
      for (const auto& [x, a] : asg)
        for (const cert::CellC& c : read)
          if (cert::coeff(c.idx.sv, x) != 0) {
            const Lin moved = cert::subst(Lin{c.idx.sv, {}, c.idx.c}, x, a);
            PExp i2{moved.sv, moved.c};
            trimP(i2);
            if (cc.arrays.noCellIndex(i2)) cc.cellFor(c.arr, i2);
          }
      pj.arrays = std::make_shared<const cert::ArraysC>(cc.arrays);
      certNames_ = cc.names;  // the cells created here are variables of the program too
    }
    if (opts_.minic) exportSource(pj);
    if (lowering_) {  // a function of a group: kept by `certifyGroup`
      // the names of its logical variables: parameters, then those defined from them
      std::vector<std::string>& gn = potGhosts_[def->getQualifiedNameAsString()];
      gn.clear();
      for (const ParmVarDecl* q : info.ghostParams) gn.push_back(q->getNameAsString());
      for (const std::string& q : info.extraNames) gn.push_back(q);
      pj.mods = cc.recMods;
      lowering_->saved[def->getCanonicalDecl()] = GroupLowering::Saved{cc.var, cc.flagIdx, cc.oldVar};
      lowering_->out = std::move(pj);
      return true;
    }
    {
      // callable through a summary by later callers in the potential mode: its precondition over
      // its parameters' logical variables, what it writes (with what its own such callees write)
      PotCallee pc;
      pc.placeholder = kPotPlaceholder + potCallee_.size();
      pc.name = pj.name;
      pc.info = info;
      for (const Lin& e : pj.pre) {
        if (e.lv.size() > info.ghostVars.size() &&
            std::any_of(e.lv.begin() + static_cast<std::ptrdiff_t>(info.ghostVars.size()), e.lv.end(),
                        [](std::int64_t v) { return v != 0; }))
          continue;  // a fact over an extra variable (`-x`): not in the summary
        pc.pre.push_back(e);
      }
      std::vector<std::vector<std::size_t>> mods;
      for (const cert::FunJson& f : certFuns_) mods.push_back(f.mods);
      pc.mods = cert::writes(*top, mods);
      std::set<const cert::Node*> seen;
      std::function<void(const cert::Node&)> callees = [&](const cert::Node& m) {
        if (!seen.insert(&m).second) return;
        if (m.kind == Node::Call && m.f >= kPotPlaceholder)
          for (const auto& [d, q] : potCallee_)
            if (q.placeholder == m.f) pc.mods.insert(pc.mods.end(), q.mods.begin(), q.mods.end());
        if (m.c1) callees(*m.c1);
        if (m.c2) callees(*m.c2);
        for (const cert::CaseBody& cb : m.cases)
          if (cb.body) callees(*cb.body);
      };
      callees(*top);
      std::sort(pc.mods.begin(), pc.mods.end());
      pc.mods.erase(std::unique(pc.mods.begin(), pc.mods.end()), pc.mods.end());
      if (!pj.inlines) potCallee_.emplace(def->getCanonicalDecl(), std::move(pc));
    }
    if (pj.inlines) potInlined_.push_back({potFuns_.size(), def});
    potFuns_.push_back(std::move(pj));
    for (const ParmVarDecl* q : info.ghostParams)
      potGhosts_[def->getQualifiedNameAsString()].push_back(q->getNameAsString());
    return true;
  }
  bound = p->bound;
  std::vector<std::vector<std::size_t>> mods;
  for (const cert::FunJson& f : certFuns_) mods.push_back(f.mods);
  cert::FunJson fj;
  fj.name = def->getQualifiedNameAsString();
  fj.pre = pre;
  fj.bound = bound;
  fj.mods = cert::writes(*top, mods);
  fj.body = top;
  fj.inlines = cc.inlinedCalls > 0;
  if (opts_.minic) exportSource(fj);
  for (const ParmVarDecl* q : info.ghostParams)
    potGhosts_[def->getQualifiedNameAsString()].push_back(q->getNameAsString());
  for (const std::string& q : info.extraNames)
    potGhosts_[def->getQualifiedNameAsString()].push_back("(" + q + ")");
  info.index = certFuns_.size();
  info.vars = cc.var;
  info.flags = cc.flagIdx;
  info.olds = cc.oldVar;
  certFuns_.push_back(std::move(fj));
  certFunOf_[def->getCanonicalDecl()] = info;
  // The bound at the largest parameter values the precondition allows (for the report).
  std::vector<std::string> gnames;
  std::vector<std::uint64_t> at;
  numeric = bound.c;
  for (std::size_t g = 0; g < ghostExprs.size(); ++g) {
    gnames.push_back(g < info.ghostParams.size() ? info.ghostParams[g]->getNameAsString()
                                                  : info.extraNames[g - info.ghostParams.size()]);
    std::uint64_t v = 0;
    if (g < bound.co.size() && bound.co[g]) {
      std::optional<std::int64_t> hi = cert::upperBound(pre, ghostExprs[g]);
      if (!hi) numeric.reset();
      else v = static_cast<std::uint64_t>(std::max<std::int64_t>(0, *hi));
    }
    at.push_back(v);
  }
  if (numeric) numeric = cert::sbAt(bound, at);
  summary = cert::sbString(bound, gnames);
  return true;
}

// ===========================================================================
// Translation-unit driver.
// ===========================================================================

class Collector : public RecursiveASTVisitor<Collector> {
 public:
  Collector(ASTContext& ctx, bool all) : ctx_(ctx), all_(all) {}
  std::vector<const FunctionDecl*> roots;

  bool shouldVisitTemplateInstantiations() const { return true; }
  bool VisitFunctionDecl(FunctionDecl* fd) {
    if (!fd->doesThisDeclarationHaveABody() || fd->isDependentContext()) return true;
    bool annotated = findAnnotation(fd, "crosscheck::realtime") ||
                     findAnnotation(fd, "crosscheck::deadline") ||
                     findAnnotation(fd, "crosscheck::deadline_cycles") ||
                     findAnnotation(fd, "crosscheck::deadline_us") ||
                     findAnnotation(fd, "crosscheck::interrupt");
    bool inMain = ctx_.getSourceManager().isInMainFile(
        ctx_.getSourceManager().getExpansionLoc(fd->getLocation()));
    if (annotated || (all_ && inMain && !fd->isImplicit())) roots.push_back(fd);
    return true;
  }

 private:
  ASTContext& ctx_;
  bool all_;
};

/// Fills the "in context" fields of the report: what holds for a function in
/// the calling contexts in which the program actually uses it. The analyses
/// that count are those reachable, through the calls they rely on, from the
/// entry functions: the function named by the `entry` option, or else every
/// analysed function that no analysed function calls.
void Analyzer::fillInContext(Report& report, const std::vector<const FunctionDecl*>& order) {
  std::set<const FunctionDecl*> called;
  for (const auto& [key, sm] : cache_)
    for (const SummaryKey& c : sm.callees) called.insert(c.first);
  std::vector<SummaryKey> work;
  for (std::size_t i = 0; i < order.size(); ++i) {
    bool entry = opts_.entry.empty() ? !called.count(order[i]) : report.functions[i].name == opts_.entry;
    if (entry) work.push_back({order[i], Context{}});
  }
  std::set<SummaryKey> reach;
  while (!work.empty()) {
    SummaryKey k = std::move(work.back());
    work.pop_back();
    auto it = cache_.find(k);
    if (it == cache_.end() || !reach.insert(k).second) continue;
    for (const SummaryKey& c : it->second.callees) work.push_back(c);
  }
  for (std::size_t i = 0; i < order.size(); ++i) {
    FunctionReport& f = report.functions[i];
    std::vector<const FunctionReport*> uses;
    for (const SummaryKey& k : reach)
      if (k.first == order[i]) uses.push_back(&cache_.at(k).report);
    if (uses.empty()) continue;
    f.reachable = true;
    f.contexts = static_cast<unsigned>(uses.size());
    bool allBounded = true;
    std::uint64_t worst = 0;
    for (const FunctionReport* u : uses) {
      allBounded = allBounded && u->bounded;
      worst = std::max(worst, u->wcet);
    }
    if (allBounded) f.wcetInContext = worst;
    for (std::size_t j = 0; j < f.loops.size(); ++j) {
      bool all = true;
      std::uint64_t k = 0;
      for (const FunctionReport* u : uses) {
        if (u->loops.size() != f.loops.size() || u->loops[j].line != f.loops[j].line ||
            !u->loops[j].verified) {
          all = false;
          break;
        }
        k = std::max(k, u->loops[j].bound);
      }
      if (all) f.loops[j].inContext = k;
    }
  }
}

namespace {
cert::Pot sbPotL(const cert::SB& b, const std::vector<std::pair<std::uint64_t, std::size_t>>& lgb);
cert::Pot sbPotC(const cert::SB& b);
std::optional<cert::SB> sbAbove(const cert::Pot& A, const std::vector<std::size_t>& vars);
cert::NodeP renumberCalls(const cert::NodeP& n, const std::map<std::size_t, std::size_t>& to,
                          std::map<const cert::Node*, cert::NodeP>& done);
}  // namespace

namespace {
/// The functions, each after those of them that it calls (in the order of the source otherwise): a caller's
/// certificate then calls the certificate of a callee defined after it, instead of a copy of its body that
/// the export of the source cannot name.
std::vector<const FunctionDecl*> calleesFirst(const std::vector<const FunctionDecl*>& roots) {
  std::map<const FunctionDecl*, const FunctionDecl*> of;
  for (const FunctionDecl* fd : roots) of.emplace(fd->getCanonicalDecl(), fd);
  std::vector<const FunctionDecl*> out;
  std::set<const FunctionDecl*> seen;
  std::function<void(const FunctionDecl*)> visit = [&](const FunctionDecl* fd) {
    if (!seen.insert(fd->getCanonicalDecl()).second) return;
    struct Calls : RecursiveASTVisitor<Calls> {
      std::vector<const FunctionDecl*> out;
      bool VisitCallExpr(CallExpr* c) {
        if (const FunctionDecl* g = c->getDirectCallee()) out.push_back(g->getCanonicalDecl());
        return true;
      }
    } calls;
    const FunctionDecl* def = nullptr;
    if (fd->hasBody(def) && def) calls.TraverseStmt(def->getBody());
    for (const FunctionDecl* g : calls.out)
      if (auto it = of.find(g); it != of.end()) visit(it->second);
    out.push_back(fd);
  };
  for (const FunctionDecl* fd : roots) visit(fd);
  return out;
}
}  // namespace

Report Analyzer::run() {
  Collector collector(ctx_, opts_.analyzeAll);
  collector.TraverseDecl(ctx_.getTranslationUnitDecl());

  Report report;
  std::set<const FunctionDecl*> seen;
  std::vector<const FunctionDecl*> order, defs;
  for (const FunctionDecl* fd : calleesFirst(collector.roots)) {
    if (!seen.insert(fd->getCanonicalDecl()).second) continue;
    order.push_back(fd->getCanonicalDecl());
    defs.push_back(fd);
    FunctionReport rep = analyzeFunction(fd).report;

    DiagnosticsEngine& diags = ctx_.getDiagnostics();
    if (const AnnotateAttr* a = findAnnotation(fd, "crosscheck::deadline")) {
      auto n = annotationArg(a, 0, ctx_);
      if (!n || *n < 0) {
        std::string msg = "CROSSCHECK_DEADLINE needs a non-negative constant";
        diags.Report(fd->getLocation(), errorId_) << msg;
        rep.errors.push_back(msg);
        rep.errorSites.push_back(siteOf("rejected", fd->getLocation(), msg));
        rep.ok = rep.loopErrorsOnly = false;
      } else {
        rep.deadline = static_cast<std::uint64_t>(*n);
        if (rep.bounded && rep.wcet > *rep.deadline && potentialsAnswer()) {
          // a certificate with potentials may give a smaller number: decided with it
          rep.overDeadline = rep.wcet;
          rep.ok = rep.loopErrorsOnly = false;
        } else if (rep.bounded && rep.wcet > *rep.deadline) {
          std::string msg = "worst-case cost bound " + std::to_string(rep.wcet) + " of '" +
                            rep.name + "' exceeds its deadline " + std::to_string(*rep.deadline);
          diags.Report(fd->getLocation(), errorId_) << msg;
          rep.errors.push_back(msg);
          rep.errorSites.push_back(siteOf("deadline", fd->getLocation(), msg));
          rep.ok = rep.loopErrorsOnly = false;
        }
      }
    }
    // Time budgets: recorded for the check after linking (scripts/crosscheck_link.py).
    for (auto [attr, field, macro] : {std::tuple{"crosscheck::deadline_cycles", &rep.deadlineCycles, "CROSSCHECK_DEADLINE_CYCLES"},
                                      std::tuple{"crosscheck::deadline_us", &rep.deadlineUs, "CROSSCHECK_DEADLINE_US"}}) {
      const AnnotateAttr* a = findAnnotation(fd, attr);
      if (!a) continue;
      auto n = annotationArg(a, 0, ctx_);
      if (!n || *n < 0) {
        std::string msg = std::string(macro) + " needs a non-negative constant";
        diags.Report(fd->getLocation(), errorId_) << msg;
        rep.errors.push_back(msg);
        rep.errorSites.push_back(siteOf("rejected", fd->getLocation(), msg));
        rep.ok = rep.loopErrorsOnly = false;
      } else {
        *field = static_cast<std::uint64_t>(*n);
      }
    }
    if (rep.bounded) {
      std::string msg = "'" + rep.name + "': worst-case cost bound " + std::to_string(rep.wcet) +
                        " units";
      if (rep.deadlineCycles) msg += " (time budget " + std::to_string(*rep.deadlineCycles) + " cycles, checked after linking)";
      if (rep.deadlineUs) msg += " (time budget " + std::to_string(*rep.deadlineUs) + " us, checked after linking)";
      if (rep.deadline) msg += " (deadline " + std::to_string(*rep.deadline) + ")";
      if (!rep.assumptions.empty())
        msg += ", under " + std::to_string(rep.assumptions.size()) + " assumption(s)";
      diags.Report(fd->getLocation(), remarkId_) << msg;
    }
    report.functions.push_back(std::move(rep));
  }
  // the report in the order of the source
  {
    std::map<const FunctionDecl*, std::size_t> at;
    for (const FunctionDecl* fd : collector.roots) at.emplace(fd->getCanonicalDecl(), at.size());
    std::vector<std::size_t> ix(order.size());
    for (std::size_t i = 0; i < ix.size(); ++i) ix[i] = i;
    std::stable_sort(ix.begin(), ix.end(), [&](std::size_t a, std::size_t b) { return at[order[a]] < at[order[b]]; });
    std::vector<FunctionReport> fs;
    std::vector<const FunctionDecl*> o2, d2;
    for (std::size_t i : ix) fs.push_back(std::move(report.functions[i])), o2.push_back(order[i]), d2.push_back(defs[i]);
    report.functions = std::move(fs), order = std::move(o2), defs = std::move(d2);
  }
  // recursive groups, now that all their functions are analysed
  for (const std::vector<const FunctionDecl*>& g : pendingGroups_) certifyGroup(g);
  if (!opts_.potCertificatesPath.empty()) relowerPotCallers();
  fillInContext(report, order);
  std::vector<std::string> responses = responseTimes(report, defs);
  if (!certFuns_.empty())
    report.certificates.push_back(cert::programJson(
        ctx_.getSourceManager().getFileEntryRefForID(ctx_.getSourceManager().getMainFileID())
            ? std::string(ctx_.getSourceManager()
                              .getFileEntryRefForID(ctx_.getSourceManager().getMainFileID())
                              ->getName())
            : std::string("translation unit"),
        certNames_, certFuns_, responses));
  // Certificates with potentials (core/PotSynth): potentials for each certified function's
  // certificate, checked by the checker's `checkPot` (Lean `checkPot_sound`).
  // The summaries that calls may use (Lean `ContractsOk`: each callee meets its summary): an
  // assumed contract's, or the summary of a function with a certificate of its own.
  std::vector<std::optional<cert::CallSummary>> potContracts;
  auto hintsOf = [](const cert::FunJson& f) {
    cert::Assn hints;
    std::function<void(const cert::Node&)> walk = [&](const cert::Node& n) {
      for (const cert::Lin& e : n.inv) hints.push_back(e);
      if (n.c1) walk(*n.c1);
      if (n.c2) walk(*n.c2);
      for (const cert::CaseBody& cb : n.cases)
        if (cb.body) walk(*cb.body);
    };
    if (f.body) walk(*f.body);
    return hints;
  };
  for (std::size_t k = 0; k < certFuns_.size(); ++k) {
    const cert::FunJson& f = certFuns_[k];
    if (!f.post.empty()) {
      potContracts.push_back(std::nullopt);
      continue;
    }
    cert::Assn pre = f.pre;
    for (const auto& [fd, ci] : certFunOf_)
      if (ci.index == k && slimSummary(ci)) {  // the shorter summary (`slimSummary`)
        cert::Assn kept;
        for (const cert::Lin& e : f.pre)
          if (!(e.lv.size() > ci.ghostVars.size() &&
                std::any_of(e.lv.begin() + static_cast<std::ptrdiff_t>(ci.ghostVars.size()), e.lv.end(),
                            [](std::int64_t v) { return v != 0; })))
            kept.push_back(e);
        pre = kept;
      }
    potContracts.push_back(cert::CallSummary{pre, f.bound, f.mods});
  }
  // the recursive groups, each searched once (`recGroupSearch`)
  std::map<std::string, RecFound> recFound;
  std::map<std::size_t, std::string> recWhy;
  if (!opts_.potCertificatesPath.empty()) {
    std::map<std::size_t, std::vector<const PotRec*>> groups;
    for (const PotRec& q : potRec_) groups[q.group].push_back(&q);
    for (const auto& [g, members] : groups) {
      std::string why;
      bool ready = true;
      for (const PotRec* q : members) {
        const cert::FunJson& f = potFuns_[q->at];
        if (f.inlines) why = "a callee's code is copied into it", ready = false;
        else if (!f.source)
          why = "no source to compare it with" + (f.sourceRefused.empty() ? std::string() : " (" + f.sourceRefused + ")"),
          ready = false;
      }
      if (ready)
        for (auto& [name, rf] : recGroupSearch(members, potContracts, why)) recFound.emplace(name, std::move(rf));
      recWhy[g] = why;
    }
  }
  // the summaries of the functions with only certificates with potentials (`potCallee_`), at the
  // numbers after the others: placeholder -> number, number -> name
  std::map<std::size_t, std::size_t> potNum;
  std::map<std::size_t, std::string> potNumName;
  auto contractName = [&](std::size_t k) {
    if (k >= certFuns_.size()) return potNumName[k];
    return certFuns_[k].name.rfind("contract ", 0) == 0 ? certFuns_[k].name.substr(9) : certFuns_[k].name;
  };
  if (!opts_.potCertificatesPath.empty())
    for (std::vector<cert::FunJson>* fs : {&certFuns_, &potFuns_})
    for (cert::FunJson& f : *fs) {
      if (!f.body) continue;
      if (fs == &certFuns_ &&
          std::any_of(potFuns_.begin(), potFuns_.end(), [&](const cert::FunJson& q) { return q.name == f.name; }))
        continue;  // the other program, below
      std::string why;
      // its calls of functions with only certificates with potentials, at their summaries' numbers
      // (in its program and its source); a callee without one leaves it without a certificate
      std::string unresolved;
      if (fs == &potFuns_ && !potCallee_.empty()) {
        std::map<std::size_t, std::size_t> to;
        std::set<const cert::Node*> seen;
        std::function<void(const cert::Node&)> walk = [&](const cert::Node& m) {
          if (!seen.insert(&m).second) return;
          if (m.kind == cert::Node::Call && m.f >= kPotPlaceholder) {
            if (auto it = potNum.find(m.f); it != potNum.end()) to[m.f] = it->second;
            else
              for (const auto& [d, q] : potCallee_)
                if (q.placeholder == m.f) unresolved = q.name;
          }
          if (m.c1) walk(*m.c1);
          if (m.c2) walk(*m.c2);
          for (const cert::CaseBody& cb : m.cases)
            if (cb.body) walk(*cb.body);
        };
        walk(*f.body);
        if (!to.empty()) {
          std::map<const cert::Node*, cert::NodeP> done;
          f.body = renumberCalls(f.body, to, done);
          if (f.source) {
            std::string src = *f.source;
            for (const auto& [from0, to0] : to) {
              const std::string from = "\"f\":" + std::to_string(from0), into = "\"f\":" + std::to_string(to0);
              for (std::size_t at = src.find(from); at != std::string::npos; at = src.find(from, at + into.size()))
                src.replace(at, from.size(), into);
            }
            f.source = src;
          }
        }
      }
      std::optional<cert::PotResult> r;
      // a recursive function: its own summary, a rank and the bound searched (`recPotSearch`)
      const PotRec* pr = nullptr;
      if (fs == &potFuns_)
        for (const PotRec& q : potRec_)
          if (q.at == static_cast<std::size_t>(&f - potFuns_.data())) pr = &q;
      std::optional<RecFound> rf;
      // Without its source the checker has nothing to compare the program with, and refuses it:
      // no search.
      if (pr) {
        if (auto it = recFound.find(f.name); it != recFound.end()) {
          rf = it->second;
          r = rf->r;
        } else {
          why = recWhy[pr->group];
        }
      } else if (!unresolved.empty())
        why = "it calls '" + unresolved + "', which has no certificate with potentials";
      else if (f.inlines)
        why = "a callee's code is copied into it (the checker compares the certificate with the source, "
              "which calls the callee)";
      else if (f.graphOnly)
        why = "a construct that only graph certificates take (a break in a do loop, a call that a test may skip)";
      else if (f.source) {
        cert::ArraysScope arraysScope(f.arrays.get());
        // No search where a loop may run for ever for all that the graph's invariants say (the graph's
        // cheap answer), and the analysis, whose invariants are others, found no potential for some
        // loop either (it did for TPDB `MenloPark` and `Bangalore_v4`).
        bool openLoop = false;
        for (const FunctionReport& rep : report.functions)
          if (rep.name == f.name)
            for (const LoopReport& l : rep.loops) openLoop = openLoop || l.potential.empty();
        if (openLoop && !opts_.graphCertificatesPath.empty() && !f.arrays &&
            cert::mayRunForever(*f.source, f.pre, hintsOf(f), potContracts))
          why = "a loop may run for ever for all that the invariants found say (its end depends on values that are not followed)";
        else
          r = cert::synthesizePotentials(*f.body, f.pre, f.post, &why, potContracts, nullptr, f.arrays.get());
      }
      else
        why = "no source to compare it with" + (f.sourceRefused.empty() ? std::string() : " (" + f.sourceRefused + ")");
      // a function that others call through its summary: the summary from its potential at the
      // entry (`sbAbove`, divided by its divisor rounded up), checked to be at least it here
      // (the checker assumes it in the callers, as any contract, and checks this certificate apart)
      if (r && fs == &potFuns_ && !pr)
        for (const auto& [d, pc] : potCallee_)
          if (pc.name == f.name) {
            std::optional<cert::SB> sb = sbAbove(r->potential, pc.info.ghostVars);
            if (!sb) break;
            const std::uint64_t dv = r->scale;
            cert::SB sd = *sb;
            auto up = [dv](std::uint64_t v) { return (v + dv - 1) / dv; };
            sb->c = up(sb->c);
            for (auto& c : sb->co) c = up(c);
            sd.c = sb->c * dv;
            for (std::size_t j = 0; j < sd.co.size(); ++j) sd.co[j] = sb->co[j] * dv;
            if (!cert::potLeCert(f.pre, 0, r->potential, sbPotC(sd))) break;
            potNum[pc.placeholder] = potContracts.size();
            potNumName[potContracts.size()] = f.name;
            potContracts.push_back(cert::CallSummary{pc.pre, *sb, pc.mods});
            break;
          }
      std::string text;
      if (r) {
        // The contracts it calls, at their numbers in the source's calls.
        std::vector<std::optional<std::pair<std::string, cert::CallSummary>>> used;
        std::string names;
        for (std::size_t k : rf ? rf->calls : r->calls) {
          if (used.size() <= k) used.resize(k + 1);
          if (rf)  // a summary of its group
            if (auto it = rf->summaries.find(k); it != rf->summaries.end()) {
              used[k] = it->second;
              continue;
            }
          const std::string cn = contractName(k);
          used[k] = std::make_pair(cn, *potContracts[k]);
          names += " " + cn;
        }
        report.potCertificates.push_back(cert::potCertificateJson(
            f.name, certNames_, rf ? rf->pre : f.pre, r->potential, f.post, cert::Pot{}, r->program, rf ? rf->source : f.source, used,
            r->numeric, r->scale, rf ? std::optional<cert::RecJson>(rf->rec) : std::nullopt, f.arrays.get()));
        text = "potential " + cert::potString(r->potential, certNames_, potGhosts_[f.name]);
        if (rf) {
          text = "recursive, bound " + cert::sbString(rf->bound, potGhosts_[f.name]);
          // the logarithm is of twice the rank's parameter
          const std::vector<std::string>& g = potGhosts_[f.name];
          std::string p = "rank";
          for (std::size_t j = 0; j < rf->rec.rank.lv.size(); ++j)
            if (rf->rec.rank.lv[j] && j < g.size()) p = g[j];
          for (const auto& [a, j] : rf->lgb)
            text += " + " + (a != 1 ? std::to_string(a) + " * " : std::string()) + "log2(2 * " + p + ")";
        }
        if (r->scale > 1) text = "potential (" + text.substr(10) + ") / " + std::to_string(r->scale);
        if (r->numeric) text += ", at most " + std::to_string(r->numeric->first);
        if (!names.empty()) text += ", assuming the contracts" + names;
        if (r->clockStopped) text += " (a search was stopped by time: another machine may find another bound)";
      } else {
        text = "no certificate with potentials: " + why;
      }
      for (FunctionReport& rep : report.functions)
        if (rep.name == f.name) {
          // a certificate that reads elements of arrays: they keep their contents while it runs
          if (r && f.arrays && !f.arrays->cells.empty()) {
            std::set<std::size_t> used;
            for (const cert::CellC& c : f.arrays->cells) used.insert(c.arr);
            std::string names;
            for (std::size_t a : used)
              names += (names.empty() ? "" : ", ") + (a < f.arrays->names.size() ? f.arrays->names[a] : "?");
            rep.assumptions.push_back("the arrays " + names + " of '" + rep.name + "' are not written while it runs");
          }
          rep.potCertificate = text;
          rep.potFound = r.has_value();
          if (r && r->numeric) rep.potBound = r->numeric->first;
        }
    }
  for (FunctionReport& rep : report.functions)
    if (auto it = potFail_.find(rep.name); it != potFail_.end())
      rep.potCertificate = "no certificate with potentials: " + it->second;
  // Certificates on the graph (core/GraphCert; Lean `MiniC.graphValidated_sound`): every function
  // with a mini-C source, except those that call themselves (a summary would be assumed of itself)
  //
  // Calling contexts: a callee that a function calls in one context only (the intervals of its
  // arguments, `contextFor`) gets a second graph certificate under its precondition plus those
  // intervals, named `f@i`; the caller is certified again with it as the callee's contract (its
  // precondition, the intervals, proved at the call like any contract's), and keeps that
  // certificate when its number is lower. The checker checks `f@i` as any certificate; the
  // contract's `mods` are those of the callee's own certificate (a frame does not depend on the
  // precondition).
  //
  // Callees before their callers: a function whose graph certificate has a lower bound than its
  // summary is called with that bound from then on (`gContracts`, `betterContract` below).
  std::vector<std::optional<cert::CallSummary>> gContracts = potContracts;
  std::map<std::pair<std::size_t, Context>, std::optional<std::pair<std::string, cert::CallSummary>>> ctxDone;
  std::map<std::string, std::string> ctxJson;  // name of a context certificate -> its JSON
  std::map<std::string, unsigned> ctxCount;
  // the measures of a function's loops, in every certificate it has
  auto measuresOf = [&](const std::string& name) {
    std::vector<cert::Lin> ms;
    auto put = [&](const cert::PExp& p) {
      cert::Lin t{p.sv, {}, p.c};
      while (!t.sv.empty() && t.sv.back() == 0) t.sv.pop_back();
      if (!t.sv.empty() && ms.size() < 6 && std::find(ms.begin(), ms.end(), t) == ms.end()) ms.push_back(t);
    };
    std::function<void(const cert::Node&)> walk = [&](const cert::Node& n) {
      if (n.kind == cert::Node::While || n.kind == cert::Node::WhileAnd) put(n.pot);
      if (n.c1) walk(*n.c1);
      if (n.c2) walk(*n.c2);
      for (const cert::CaseBody& cb : n.cases) {
        put(cb.pot);
        if (cb.body) walk(*cb.body);
      }
    };
    for (const auto* l : {&certFuns_, &potFuns_})
      for (const cert::FunJson& f : *l)
        if (f.name == name && f.body) walk(*f.body);
    return ms;
  };
  auto usedOf = [&](const std::set<std::size_t>& calls,
                    const std::map<std::size_t, std::pair<std::string, cert::CallSummary>>& over) {
    std::vector<std::optional<std::pair<std::string, cert::CallSummary>>> used;
    for (std::size_t k : calls) {
      if (used.size() <= k) used.resize(k + 1);
      if (auto it = over.find(k); it != over.end()) used[k] = it->second;
      else used[k] = std::make_pair(contractName(k), *gContracts[k]);
    }
    return used;
  };
  // the context certificate of contract `k` in `ctx`, or none
  auto ctxCert = [&](std::size_t k, const FunctionDecl* gd, const Context& ctx)
      -> std::optional<std::pair<std::string, cert::CallSummary>> {
    auto key = std::make_pair(k, ctx);
    if (auto it = ctxDone.find(key); it != ctxDone.end()) return it->second;
    std::optional<std::pair<std::string, cert::CallSummary>>& out = ctxDone[key];
    if (k >= certFuns_.size() || k >= potContracts.size() || !potContracts[k]) return out;
    const CertFunInfo* ci = nullptr;
    if (auto it = certFunOf_.find(gd); it != certFunOf_.end() && it->second.index == k) ci = &it->second;
    if (!ci) return out;
    const cert::FunJson* gj = &certFuns_[k];
    for (const cert::FunJson& q : potFuns_)
      if (q.name == gj->name && q.body) gj = &q;
    if (!gj->source || !gj->body || !gj->post.empty()) return out;
    // the intervals as facts over the parameters' logical variables
    std::size_t nsv = 0, nlv = 0, csv = 0, clv = 0;
    for (const cert::Lin& e : gj->pre) nsv = std::max(nsv, e.sv.size()), nlv = std::max(nlv, e.lv.size());
    for (const cert::Lin& e : potContracts[k]->pre) csv = std::max(csv, e.sv.size()), clv = std::max(clv, e.lv.size());
    cert::Assn facts;
    for (std::size_t j = 0; j < ci->ghostParams.size(); ++j) {
      const unsigned i = ci->ghostParams[j]->getFunctionScopeIndex();
      if (i >= ctx.size()) continue;
      for (int side = 0; side < 2; ++side) {
        const std::optional<std::int64_t> v = side ? ctx[i].hi : ctx[i].lo;
        if (!v) continue;
        cert::Lin e;
        e.lv.assign(j + 1, 0);
        e.lv[j] = side ? 1 : -1;  // gamma_j - hi <= 0, lo - gamma_j <= 0
        e.c = side ? -*v : *v;
        facts.push_back(e);
      }
    }
    if (facts.empty()) return out;
    cert::Assn gpre = gj->pre, spre = potContracts[k]->pre;
    for (cert::Lin e : facts) {
      cert::Lin a = e, b = e;
      a.sv.assign(nsv, 0), a.lv.resize(std::max(nlv, e.lv.size()), 0);
      b.sv.assign(csv, 0), b.lv.resize(std::max(clv, e.lv.size()), 0);
      gpre.push_back(a);
      spre.push_back(b);
    }
    std::string why;
    std::optional<cert::GraphCertResult> g =
        cert::graphCertificate(*gj->source, gpre, hintsOf(*gj), gContracts, &why, gj->arrays.get());
    if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
      llvm::errs() << "[graph] " << gj->name << " in a calling context: "
                   << (g ? g->numeric ? std::to_string(g->numeric->first) : std::string("no number") : why) << "\n";
    if (!g || !g->numeric) return out;
    const std::string name = gj->name + "@" + std::to_string(++ctxCount[gj->name]);
    ctxJson[name] = cert::graphCertificateJson(name, certNames_, g->cert, *gj->source, usedOf(g->calls, {}), g->numeric,
                                               g->arrays ? g->arrays.get() : gj->arrays.get(), std::nullopt);
    out = std::make_pair(name, cert::CallSummary{spre, cert::SB(g->numeric->first), potContracts[k]->mods});
    return out;
  };
  // the callees that `name` calls in one context only, with that context
  auto contextsOf = [&](const std::string& name) {
    std::map<const FunctionDecl*, std::set<Context>> by;
    for (const auto& [key, sm] : cache_)
      if (key.second.empty() && sm.report.name == name)
        for (const SummaryKey& c : sm.callees) by[c.first].insert(c.second);
    std::vector<std::pair<const FunctionDecl*, Context>> out;
    for (const auto& [d, cs] : by)
      if (cs.size() == 1 && !cs.begin()->empty() &&
          !std::all_of(cs.begin()->begin(), cs.begin()->end(), [](const Interval& i) { return i.unconstrained(); }))
        out.push_back({d, *cs.begin()});
    return out;
  };
  // the functions to certify, each after those it calls
  using FunRef = std::pair<const std::vector<cert::FunJson>*, const cert::FunJson*>;
  std::vector<FunRef> graphOrder;
  if (!opts_.graphCertificatesPath.empty() && !opts_.potCertificatesPath.empty()) {
    std::vector<FunRef> all;
    std::map<std::string, std::vector<std::size_t>> byName;
    for (const std::vector<cert::FunJson>* fs : {&certFuns_, &potFuns_})
      for (const cert::FunJson& f : *fs) {
        if (!f.body) continue;
        if (fs == &certFuns_ &&
            std::any_of(potFuns_.begin(), potFuns_.end(), [&](const cert::FunJson& q) { return q.name == f.name; }))
          continue;
        byName[f.name].push_back(all.size());
        all.push_back({fs, &f});
      }
    std::vector<bool> placed(all.size(), false);
    std::function<void(std::size_t)> place = [&](std::size_t i) {
      if (placed[i]) return;
      placed[i] = true;  // before its callees: a recursive group is entered once
      std::set<std::size_t> calls;
      std::set<const cert::Node*> seen;
      std::function<void(const cert::Node&)> walk = [&](const cert::Node& n) {
        if (!seen.insert(&n).second) return;
        if (n.kind == cert::Node::Call && n.f < gContracts.size()) calls.insert(n.f);
        if (n.c1) walk(*n.c1);
        if (n.c2) walk(*n.c2);
        for (const cert::CaseBody& cb : n.cases)
          if (cb.body) walk(*cb.body);
      };
      walk(*all[i].second->body);
      // and those of its source: a callee whose code is copied into the certificate is a call there
      if (const auto& src = all[i].second->source) {
        const std::string key = "\"f\":";
        for (std::size_t at = src->find(key); at != std::string::npos; at = src->find(key, at + 1))
          if (const std::size_t k = std::strtoull(src->c_str() + at + key.size(), nullptr, 10); k < gContracts.size())
            calls.insert(k);
      }
      for (std::size_t k : calls)
        if (auto it = byName.find(contractName(k)); it != byName.end())
          for (std::size_t j : it->second) place(j);
      graphOrder.push_back(all[i]);
    };
    for (std::size_t i = 0; i < all.size(); ++i) place(i);
  }
  // `f`'s summary with the bound of its graph certificate `g`, when that is lower: a number below a
  // constant bound, or a bound in the parameters that is lower and that the certificate's is proved to meet.
  // The certificate must hold wherever the summary promises it: the precondition it was made under
  // is the summary's (but for facts over the extra variables, defined from the parameters,
  // `slimSummary`), and it reads no array, whose properties a summary does not state.
  auto betterSummary = [&](std::size_t k, const cert::FunJson& f, const cert::GraphCertResult& g) {
    if (!f.post.empty() || (f.arrays && !f.arrays->cells.empty())) return;
    const std::vector<std::size_t>* vars = nullptr;
    for (const auto& [fd, ci] : certFunOf_)
      if (ci.index == k) vars = &ci.ghostVars;
    if (k >= certFuns_.size())
      for (const auto& [fd, pc] : potCallee_)
        if (pc.name == f.name) vars = &pc.info.ghostVars;
    if (!vars) return;
    cert::CallSummary& old = *gContracts[k];
    if (!old.defs.empty() || !old.lgb.empty()) return;
    for (const cert::Lin& e : f.pre) {
      const bool extra = e.lv.size() > vars->size() &&
                         std::any_of(e.lv.begin() + static_cast<std::ptrdiff_t>(vars->size()), e.lv.end(),
                                     [](std::int64_t v) { return v != 0; });
      if (!extra && std::find(old.pre.begin(), old.pre.end(), e) == old.pre.end()) return;
    }
    const bool constant = std::all_of(old.bound.co.begin(), old.bound.co.end(), [](std::uint64_t c) { return c == 0; }) &&
                          std::all_of(old.bound.q.begin(), old.bound.q.end(), [](const cert::QT& t) { return t.a == 0; });
    if (constant) {
      if (g.numeric && g.numeric->first < old.bound.c) old.bound = cert::SB(g.numeric->first);
      return;
    }
    std::optional<cert::SB> sb = sbAbove(g.cert.bound, *vars);
    if (!sb) return;
    const std::uint64_t d = std::max<std::uint64_t>(1, g.cert.scale);
    cert::SB times = *sb;  // the summary times the divisor, at least the certificate's bound
    auto up = [d](std::uint64_t v) { return v / d + (v % d != 0); };
    sb->c = up(sb->c);
    if (__builtin_mul_overflow(sb->c, d, &times.c)) return;
    for (std::size_t j = 0; j < sb->co.size(); ++j) {
      sb->co[j] = up(sb->co[j]);
      if (__builtin_mul_overflow(sb->co[j], d, &times.co[j])) return;
    }
    if (!cert::potLeCert(f.pre, 0, g.cert.bound, sbPotC(times))) return;
    // Lower? Both summaries hold, so this only chooses one: at every point of a grid of the
    // parameters no higher, and lower somewhere (`10 n` against `6 n + 4 n^2`: whole numbers only);
    // with extra variables (`-x`), whose values depend on the parameters', by proofs.
    const std::size_t n = vars->size();
    const bool plain = std::all_of(old.bound.co.begin() + static_cast<std::ptrdiff_t>(std::min(n, old.bound.co.size())),
                                   old.bound.co.end(), [](std::uint64_t c) { return c == 0; }) &&
                       std::all_of(old.bound.q.begin(), old.bound.q.end(),
                                   [&](const cert::QT& t) { return t.a == 0 || (t.i < n && t.j < n); });
    if (plain) {
      auto value = [](const cert::SB& b, const std::vector<double>& v) {
        double r = static_cast<double>(b.c);
        for (std::size_t j = 0; j < b.co.size() && j < v.size(); ++j) r += static_cast<double>(b.co[j]) * v[j];
        for (const cert::QT& t : b.q)
          if (t.a) r += static_cast<double>(t.a) * v[t.i] * v[t.j];
        return r;
      };
      // every parameter at `a`, but one at `b`
      const double grid[] = {0, 1, 2, 3, 10, 100, 1000};
      bool lower = false;
      for (double a : grid)
        for (double b : grid)
          for (std::size_t i = 0; i < n; ++i) {
            std::vector<double> v(n, a);
            v[i] = b;
            const double x = value(*sb, v), y = value(old.bound, v);
            if (x > y) return;
            lower = lower || x < y;
          }
      if (!lower) return;
    } else if (!cert::potLeCert(old.pre, 0, sbPotC(*sb), sbPotC(old.bound)) ||
               cert::potLeCert(old.pre, 0, sbPotC(old.bound), sbPotC(*sb))) {
      return;
    }
    old.bound = *sb;
  };
  // its summaries: the one of its ordinary certificate and the one of its certificate with
  // potentials (`potCallee_`), whichever its callers use
  auto betterContract = [&](const cert::FunJson& f, const cert::GraphCertResult& g) {
    for (const std::vector<cert::FunJson>* fs : {&certFuns_, &potFuns_})
      if (std::count_if(fs->begin(), fs->end(), [&](const cert::FunJson& q) { return q.name == f.name; }) > 1)
        return;  // two functions of this name (overloads)
    for (std::size_t k = 0; k < gContracts.size(); ++k)
      if (gContracts[k] && contractName(k) == f.name && (k >= certFuns_.size() || certFuns_[k].body)) betterSummary(k, f, g);
  };
  for (const auto& [fs, fp] : graphOrder) {
    const cert::FunJson& f = *fp;
    std::string text;
    if (!f.source) text = "no graph certificate: no source";
    else if (fs == &potFuns_ && std::any_of(potRec_.begin(), potRec_.end(), [&](const PotRec& q) {
               return q.at == static_cast<std::size_t>(&f - potFuns_.data());
             }) && !recFound.count(f.name))
      text = "no graph certificate: a recursive function without the summaries of its group";
    else {
      // a function of a recursive group: the group's summaries (found with the certificates with
      // potentials, `recGroupSearch`) as contracts, the ranks checked at its calls of the group
      // (Lean `MiniC.recGraph_sound`)
      const RecFound* rf = nullptr;
      if (fs == &potFuns_)
        if (auto it = recFound.find(f.name); it != recFound.end()) rf = &it->second;
      std::vector<std::optional<cert::CallSummary>> rContracts = gContracts;
      if (rf)
        for (const auto& [k, sm] : rf->summaries) {
          if (rContracts.size() <= k) rContracts.resize(k + 1);
          rContracts[k] = sm.second;
        }
      // candidate invariants: the loop invariants of its certificate
      const cert::Assn hints = hintsOf(f);
      std::string why;
      const cert::LoopMeasuresScope measures(measuresOf(f.name));
      std::optional<cert::GraphCertResult> g =
          rf ? cert::graphCertificate(*rf->source, rf->pre, hints, rContracts, &why, nullptr, &rf->ctx)
             : cert::graphCertificate(*f.source, f.pre, hints, gContracts, &why, f.arrays.get());
      // in a group: divisor 1, the bound at most the summary's (Lean `recGraphOk`)
      std::optional<cert::RecJson> rj;
      if (g && rf) {
        rj = rf->rec;
        // the summary times the divisor (Lean `FunCert.scaleB`, `SB.smul`)
        const std::uint64_t d = g->cert.scale;
        cert::SB sb = rf->bound;
        sb.c *= d;
        for (auto& c : sb.co) c *= d;
        for (auto& t : sb.q) t.a *= d;
        std::vector<std::pair<std::uint64_t, std::size_t>> lgb = rf->lgb;
        for (auto& t : lgb) t.first *= d;
        const cert::Pot cap = sbPotL(sb, lgb);
        std::optional<cert::QCert> bc = cert::potLeCert(rf->pre, 0, g->cert.bound, cap);
        if (!bc) {
          if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
            llvm::errs() << "[graph] " << f.name << ": bound " << cert::potString(g->cert.bound, certNames_, potGhosts_[f.name])
                         << " / " << g->cert.scale << " against the summary's "
                         << cert::potString(cap, certNames_, potGhosts_[f.name]) << "\n";
          why = "recursive, and its graph's potential is not at most its summary's bound";
          g.reset();
        } else {
          rj->boundCert = *bc;
          g->numeric = rf->r.numeric;  // the number of the summary's bound
        }
      }
      // the callees' certificates in their calling contexts, kept when the number is lower
      std::map<std::size_t, std::pair<std::string, cert::CallSummary>> over;
      if (!rf && (!g || g->numeric)) {
        std::map<std::size_t, std::pair<std::string, cert::CallSummary>> cand;
        for (const auto& [d, ctx] : contextsOf(f.name))
          if (auto ci = certFunOf_.find(d); ci != certFunOf_.end() && (!g || g->calls.count(ci->second.index)))
            if (auto cs = ctxCert(ci->second.index, d, ctx)) cand[ci->second.index] = *cs;
        if (!cand.empty()) {
          std::vector<std::optional<cert::CallSummary>> cc = gContracts;
          for (const auto& [k, cs] : cand) cc[k] = cs.second;
          std::string why2;
          std::optional<cert::GraphCertResult> g2 =
              cert::graphCertificate(*f.source, f.pre, hints, cc, &why2, f.arrays.get());
          if (const char* d = std::getenv("CROSSCHECK_GRAPH_DEBUG"); d && *d == '1')
            llvm::errs() << "[graph] " << f.name << " with its callees in their contexts: "
                         << (g2 ? g2->numeric ? std::to_string(g2->numeric->first) : std::string("no number") : why2)
                         << "\n";
          if (g2 && g2->numeric && (!g || g2->numeric->first < g->numeric->first)) {
            g = std::move(g2);
            for (const auto& [k, cs] : cand)
              if (g->calls.count(k)) over[k] = cs;
          }
        }
      }
      if (!g) {
        text = "no graph certificate: " + why;
      } else {
        for (const auto& [k, cs] : over)
          if (auto it = ctxJson.find(cs.first); it != ctxJson.end()) {
            report.graphCertificates.push_back(it->second);
            ctxJson.erase(it);  // once
          }
        std::vector<std::optional<std::pair<std::string, cert::CallSummary>>> used;
        std::set<std::size_t> callsUsed = g->calls;
        if (rf) callsUsed.insert(rf->calls.begin(), rf->calls.end());
        for (std::size_t k : callsUsed) {
          if (used.size() <= k) used.resize(k + 1);
          if (rf)
            if (auto it = rf->summaries.find(k); it != rf->summaries.end()) {
              used[k] = it->second;
              continue;
            }
          if (auto it = over.find(k); it != over.end()) {
            used[k] = it->second;
            continue;
          }
          const std::string cn = contractName(k);
          used[k] = std::make_pair(cn, *gContracts[k]);
        }
        report.graphCertificates.push_back(cert::graphCertificateJson(
            f.name, certNames_, g->cert, rf ? *rf->source : *f.source, used, g->numeric,
            rf ? nullptr : g->arrays ? g->arrays.get() : f.arrays.get(), rj));
        text = "bound " + cert::potString(g->cert.bound, certNames_, potGhosts_[f.name]) +
               (g->cert.scale == 1 ? std::string() : " / " + std::to_string(g->cert.scale)) + " (" +
               std::to_string(g->copies) + " node copies, " + std::to_string(g->edges) + " edges)";
        if (g->numeric) text += ", at most " + std::to_string(g->numeric->first);
        if (!rf) betterContract(f, *g);
      }
    }
    for (FunctionReport& rep : report.functions)
      if (rep.name == f.name) rep.graphCertificate = text;
  }
  settleLoopErrors(report, defs);
  return report;
}

namespace {
/// `n` with its calls of each function `f` of `to` made calls of `to[f]` (shared parts renumbered once).
cert::NodeP renumberCalls(const cert::NodeP& n, const std::map<std::size_t, std::size_t>& to,
                          std::map<const cert::Node*, cert::NodeP>& done) {
  if (!n) return n;
  if (auto it = done.find(n.get()); it != done.end()) return it->second;
  cert::Node m = *n;
  bool changed = false;
  if (auto t = to.find(m.f); m.kind == cert::Node::Call && t != to.end()) m.f = t->second, changed = true;
  for (cert::NodeP* c : {&m.c1, &m.c2}) {
    cert::NodeP r = renumberCalls(*c, to, done);
    if (r != *c) *c = r, changed = true;
  }
  for (cert::CaseBody& cb : m.cases) {
    cert::NodeP r = renumberCalls(cb.body, to, done);
    if (r != cb.body) cb.body = r, changed = true;
  }
  return done[n.get()] = changed ? mk(std::move(m)) : n;
}

void callsOf(const cert::Node& n, std::size_t f, std::set<const cert::Node*>& out) {
  if (n.kind == cert::Node::Call && n.f == f) out.insert(&n);
  if (n.c1) callsOf(*n.c1, f, out);
  if (n.c2) callsOf(*n.c2, f, out);
  for (const cert::CaseBody& cb : n.cases)
    if (cb.body) callsOf(*cb.body, f, out);
}

/// The summary's bound as a potential (Lean `sbPot`; terms of coefficient 0 left out, as Lean
/// `QPot.toPP` does).
cert::Pot sbPotC(const cert::SB& b) {
  cert::Pot p;
  p.k = b.c;
  for (std::size_t j = 0; j < b.co.size(); ++j)
    if (b.co[j]) p.po.push_back({b.co[j], {Lin{{}, cert::unitVec(j), 0}}});
  for (const cert::QT& t : b.q)
    if (t.a) p.po.push_back({t.a, {Lin{{}, cert::unitVec(t.i), 0}, Lin{{}, cert::unitVec(t.j), 0}}});
  return p;
}

/// `sbPotC(b)` with the logarithmic terms `a * log2 max(1, gamma_j)` of a summary (Lean `funPot`).
cert::Pot sbPotL(const cert::SB& b, const std::vector<std::pair<std::uint64_t, std::size_t>>& lgb) {
  cert::Pot p = sbPotC(b);
  for (const auto& [a, j] : lgb) p.lg.push_back(cert::LgTermC{a, cert::Lin{{}, cert::unitVec(j), 0}, cert::Lin{{}, {}, 1}});
  return p;
}

/// A summary's bound at least the potential `A` of terms `max(0, a x_j + d)` (`a > 0`, `x_j` the
/// variable of parameter `j`): `max(0, d) + a max(0, gamma_j)`; none for other terms.
std::optional<cert::SB> sbAbove(const cert::Pot& A, const std::vector<std::size_t>& vars) {
  if (!A.ex.empty() || !A.hi.empty() || !A.mo.empty()) return std::nullopt;
  cert::SB b(A.k);
  b.co.assign(vars.size(), 0);
  auto term = [&](std::uint64_t q, const Lin& e) {
    if (!e.alts.empty() || std::any_of(e.lv.begin(), e.lv.end(), [](std::int64_t v) { return v != 0; })) return false;
    std::optional<std::size_t> j;
    for (std::size_t x = 0; x < e.sv.size(); ++x)
      if (e.sv[x] != 0) {
        auto it = std::find(vars.begin(), vars.end(), x);
        if (j || e.sv[x] < 0 || it == vars.end()) return false;
        j = static_cast<std::size_t>(it - vars.begin());
      }
    b.c += q * static_cast<std::uint64_t>(std::max<std::int64_t>(0, e.c));
    if (j) b.co[*j] += q * static_cast<std::uint64_t>(e.sv[vars[*j]]);
    return true;
  };
  for (const Lin& e : A.es)
    if (!term(1, e)) return std::nullopt;
  for (const auto& [q, fs] : A.po)
    if (fs.size() != 1 || !term(q, fs[0])) return std::nullopt;
  return b;
}
}  // namespace

namespace {
/// Ranks `r_i = sum_j a_ij gamma_j + c_i` for the functions of a recursive group, from one linear
/// program (HiGHS): at each call inside the group, of function `k` from function `i` under the
/// facts `P` there, Farkas multipliers show `r_i >= 1` and `r_k(arguments) <= r_i - 1` (each
/// goal a linear combination of the facts, its constant at most theirs). The answer is scaled to
/// whole numbers and proved again exactly (`cert::farkas`); none if that fails.
std::optional<std::vector<Lin>> groupRanksLp(const std::vector<std::size_t>& params,
                                             const std::vector<std::vector<const cert::Node*>>& sites,
                                             const std::map<std::size_t, std::size_t>& member) {
  cert::BigLp lp;
  const double inf = cert::BigLp::kInf;
  const std::size_t n = params.size();
  std::vector<std::vector<int>> a(n);
  std::vector<int> c(n);
  // the smallest ranks: sum |a_ij| + |c_i| / 100 as low as possible (each `|v|` an unknown `u`
  // with `u >= v`, `u >= -v`)
  auto absCost = [&](int v, double w) {
    const int u = lp.var(0, inf, w);
    lp.geq(cert::LinX::var(u).add(cert::LinX::var(v), -1));
    lp.geq(cert::LinX::var(u).add(cert::LinX::var(v)));
  };
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = 0; j < params[i]; ++j) {
      a[i].push_back(lp.var(-1000, 1000));
      absCost(a[i].back(), 1);
    }
    c[i] = lp.var(-1000000, 1000000);
    absCost(c[i], 0.01);
  }
  // one goal: `sv . x + lv . gamma + k <= 0`, each part linear in the unknowns
  struct Goal {
    std::map<std::size_t, cert::LinX> sv, lv;
    cert::LinX k;
  };
  auto entailed = [&](const cert::Assn& P, const Goal& g) {
    std::vector<int> lam;
    for (std::size_t m = 0; m < P.size(); ++m) lam.push_back(lp.var(0, inf));
    std::set<std::size_t> xs, ys;
    for (const auto& [x, e] : g.sv) xs.insert(x);
    for (const auto& [y, e] : g.lv) ys.insert(y);
    for (const Lin& e : P) {
      for (std::size_t x = 0; x < e.sv.size(); ++x) if (e.sv[x]) xs.insert(x);
      for (std::size_t y = 0; y < e.lv.size(); ++y) if (e.lv[y]) ys.insert(y);
    }
    auto row = [&](bool lvPart, std::size_t idx) {
      cert::LinX r;
      const auto& part = lvPart ? g.lv : g.sv;
      if (auto it = part.find(idx); it != part.end()) r.add(it->second);
      for (std::size_t m = 0; m < P.size(); ++m) {
        const std::vector<std::int64_t>& v = lvPart ? P[m].lv : P[m].sv;
        if (idx < v.size() && v[idx]) r.add(cert::LinX::var(lam[m]), -static_cast<double>(v[idx]));
      }
      lp.eq(r);
    };
    for (std::size_t x : xs) row(false, x);
    for (std::size_t y : ys) row(true, y);
    cert::LinX r;  // sum lam P.c - k >= 0
    for (std::size_t m = 0; m < P.size(); ++m) r.add(cert::LinX::var(lam[m]), static_cast<double>(P[m].c));
    r.add(g.k, -1);
    lp.geq(r);
  };
  for (std::size_t i = 0; i < n; ++i)
    for (const cert::Node* s : sites[i]) {
      const std::size_t k = member.at(s->f);
      Goal pos;  // 1 - r_i <= 0
      for (std::size_t j = 0; j < params[i]; ++j) pos.lv[j] = cert::LinX().add(cert::LinX::var(a[i][j]), -1);
      pos.k = cert::LinX(1).add(cert::LinX::var(c[i]), -1);
      entailed(s->pre, pos);
      Goal dec;  // r_k(inst) - r_i + 1 <= 0
      for (std::size_t j = 0; j < params[k] && j < s->inst.size(); ++j) {
        for (std::size_t x = 0; x < s->inst[j].sv.size(); ++x)
          if (s->inst[j].sv[x]) dec.sv[x].add(cert::LinX::var(a[k][j]), static_cast<double>(s->inst[j].sv[x]));
        dec.k.add(cert::LinX::var(a[k][j]), static_cast<double>(s->inst[j].c));
      }
      for (std::size_t j = 0; j < params[i]; ++j) dec.lv[j].add(cert::LinX::var(a[i][j]), -1);
      dec.k.add(cert::LinX::var(c[k])).add(cert::LinX::var(c[i]), -1);
      dec.k.k += 1;
      entailed(s->pre, dec);
    }
  std::vector<double> x;
  if (lp.solve(100000, 10.0, &x) != cert::BigLp::Result::Optimal) return std::nullopt;
  // whole numbers: the smallest scale (up to 1000) that makes every value whole
  std::vector<double> vals;
  for (std::size_t i = 0; i < n; ++i) {
    for (int v : a[i]) vals.push_back(x[static_cast<std::size_t>(v)]);
    vals.push_back(x[static_cast<std::size_t>(c[i])]);
  }
  for (std::int64_t d = 1; d <= 1000; ++d) {
    bool whole = true;
    for (double v : vals) whole = whole && std::abs(v * d - std::round(v * d)) < 1e-6;
    if (!whole) continue;
    std::vector<Lin> out(n);
    std::size_t t = 0;
    for (std::size_t i = 0; i < n; ++i) {
      out[i].lv.assign(params[i], 0);
      for (std::size_t j = 0; j < params[i]; ++j) out[i].lv[j] = std::llround(vals[t++] * d);
      out[i].c = std::llround(vals[t++] * d);
    }
    return out;
  }
  return std::nullopt;
}
}  // namespace

/// Ranks for a group from the linear program `groupRanksLp`, kept only if every goal is proved
/// exactly (the scaled ranks keep both goals: `D r >= D >= 1`, `D r_k <= D r_i - D`).
std::optional<std::vector<Lin>> Analyzer::groupRanks(const std::vector<const PotRec*>& grp,
                                                     const std::vector<std::vector<const cert::Node*>>& sites,
                                                     const std::map<std::size_t, std::size_t>& member) {
  std::vector<std::size_t> params;
  for (const PotRec* pr : grp) params.push_back(pr->params);
  std::optional<std::vector<Lin>> rank = groupRanksLp(params, sites, member);
  if (!rank) return std::nullopt;
  for (std::size_t i = 0; i < grp.size(); ++i)
    for (const cert::Node* s : sites[i]) {
      const Lin& cur = (*rank)[i];
      const Lin& rk = (*rank)[member.at(s->f)];
      Lin a{{}, {}, rk.c};
      for (std::size_t j = 0; j < rk.lv.size() && j < s->inst.size(); ++j)
        if (rk.lv[j]) a.sv = cert::vadd(a.sv, cert::vsmul(rk.lv[j], s->inst[j].sv)), a.c += rk.lv[j] * s->inst[j].c;
      if (!cert::farkas(s->pre, Lin{{}, cert::vsmul(-1, cur.lv), 1 - cur.c}) ||
          !cert::farkas(s->pre, Lin{a.sv, cert::vsmul(-1, cur.lv), a.c - cur.c + 1}))
        return std::nullopt;
    }
  return rank;
}

/// The functions that `def` may call and that may call `def` (directly or through functions
/// with bodies, by the syntax): its recursive group, definitions in source order; empty if
/// `def` cannot run again during its own call.
std::vector<const FunctionDecl*> Analyzer::recGroupOf(const FunctionDecl* def) {
  const FunctionDecl* key = def->getCanonicalDecl();
  if (auto it = recGroups_.find(key); it != recGroups_.end()) return it->second;
  auto callees = [&](const FunctionDecl* f) -> const std::vector<const FunctionDecl*>& {
    if (auto it = calleesOf_.find(f); it != calleesOf_.end()) return it->second;
    std::vector<const FunctionDecl*> out;
    const FunctionDecl* d = nullptr;
    if (f->hasBody(d) && d && d->getBody()) {
      struct Refs : RecursiveASTVisitor<Refs> {
        std::vector<const FunctionDecl*>* out;
        bool VisitDeclRefExpr(DeclRefExpr* e) {
          if (const auto* g = dyn_cast<FunctionDecl>(e->getDecl())) out->push_back(g->getCanonicalDecl());
          return true;
        }
      } refs;
      refs.out = &out;
      refs.TraverseStmt(d->getBody());
    }
    return calleesOf_[f] = std::move(out);
  };
  auto reach = [&](const FunctionDecl* from) {
    std::set<const FunctionDecl*> seen;
    std::vector<const FunctionDecl*> work = callees(from);
    while (!work.empty()) {
      const FunctionDecl* f = work.back();
      work.pop_back();
      if (!seen.insert(f).second) continue;
      for (const FunctionDecl* g : callees(f)) work.push_back(g);
    }
    return seen;
  };
  std::vector<const FunctionDecl*> grp;
  if (std::set<const FunctionDecl*> fwd = reach(key); fwd.count(key))
    for (const FunctionDecl* g : fwd) {
      const FunctionDecl* d = nullptr;
      if (reach(g).count(key) && g->hasBody(d) && d) grp.push_back(d);
    }
  std::sort(grp.begin(), grp.end(), [](const FunctionDecl* a, const FunctionDecl* b) {
    return a->getBeginLoc() < b->getBeginLoc();
  });
  return recGroups_[key] = grp;
}

/// The programs of the functions of a recursive group for certificates with potentials, once
/// each is analysed for itself (no calling context): the variables of every function's
/// parameters fixed first, so that each call can store its arguments into them; every function
/// lowered with the others' summaries (`lowering_`), each call of the group's summaries
/// allowed to write the same variables, all those that any function of the group writes
/// (lowered again until that set is stable). Kept in `potFuns_` and `potRec_`; their bounds
/// are searched together at the end (`recGroupSearch`).
/// The functions whose program in the potential mode copies a callee's code (which the checker
/// refuses: the source calls the callee) and that call a function which, analysed after them, has
/// only a certificate with potentials: lowered again, calling its summary (`potCallee_`). The new
/// program goes after its callees' in `potFuns_` (searched in that order); the old one is emptied.
void Analyzer::relowerPotCallers() {
  if (potCallee_.empty()) return;
  const std::vector<std::pair<std::size_t, const FunctionDecl*>> todo = potInlined_;
  cert::CertStats& cs = cert::certStats();
  for (const auto& [at, def] : todo) {
    bool calls = false;
    std::function<void(const Stmt*)> scan = [&](const Stmt* st) {
      if (!st || calls) return;
      if (const auto* ce = dyn_cast<CallExpr>(st))
        if (const FunctionDecl* fd = ce->getDirectCallee(); fd)
          if (const FunctionDecl* d = nullptr; fd->hasBody(d) && d && potCallee_.count(d->getCanonicalDecl())) calls = true;
      for (const Stmt* c : st->children()) scan(c);
    };
    scan(def->getBody());
    if (!calls) continue;
    auto it = cache_.find(SummaryKey{def->getCanonicalDecl(), Context{}});
    if (it == cache_.end()) continue;
    const Summary& sm = it->second;
    auto fc = std::make_unique<FnCtx>();
    fc->fn = def;
    if (sm.potentials) fc->potentials = *sm.potentials;
    fc->callKeys = sm.callKeys;
    fc->tracked = sm.tracked;
    fc->summary.paramSyms = sm.paramSyms;
    fc->summary.requires_ = sm.requires_;
    fc->summary.assumedInputs = sm.assumedInputs;
    fc->summary.fieldSyms = sm.fieldSyms;
    stack_.push_back(std::move(fc));
    const std::uint64_t outerLimit = cs.limit;
    const bool outerSpent = cs.spent;
    if (opts_.certBudget) cs.limit = outerLimit ? std::min(outerLimit, cs.work + opts_.certBudget) : cs.work + opts_.certBudget;
    cs.spent = false;
    std::string reason, summary;
    cert::SB cb;
    std::optional<std::uint64_t> numeric;
    const std::string name = def->getQualifiedNameAsString();
    const std::vector<std::string> ghosts = potGhosts_[name];
    potGhosts_[name].clear();
    const std::size_t before = potFuns_.size();
    const bool ok = certificate(def, reason, cb, numeric, summary, true);
    cs.limit = outerLimit;
    cs.spent = outerSpent || cs.spent;
    stack_.pop_back();
    if (ok && potFuns_.size() == before + 1 && !potFuns_.back().inlines) {
      potFuns_[at].body = nullptr;  // the new program replaces it
      potFuns_[at].source.reset();
    } else {
      if (potFuns_.size() == before + 1) potFuns_.pop_back();
      potCallee_.erase(def->getCanonicalDecl());
      potGhosts_[name] = ghosts;
    }
  }
  potInlined_.clear();
}

void Analyzer::certifyGroup(const std::vector<const FunctionDecl*>& group) {
  auto fail = [&](const std::string& why) {
    for (const FunctionDecl* d : group) potFail_[d->getQualifiedNameAsString()] = why;
  };
  std::vector<const Summary*> sms;
  for (const FunctionDecl* d : group) {
    auto it = cache_.find(SummaryKey{d->getCanonicalDecl(), Context{}});
    if (it == cache_.end()) return fail("recursive, and a function of its group was not analysed for itself");
    sms.push_back(&it->second);
  }
  GroupLowering gl;
  for (std::size_t i = 0; i < group.size(); ++i) {
    const FunctionDecl* d = group[i];
    RecMember m;
    m.placeholder = kRecPlaceholder + potRec_.size() + i;
    for (unsigned k = 0; k < d->getNumParams(); ++k) {
      const ParmVarDecl* q = d->getParamDecl(k);
      if (!sms[i]->tracked.count(q) || !certNum(q->getType())) continue;
      const std::size_t x = certNames_.size();
      certNames_.push_back(d->getQualifiedNameAsString() + "::" + q->getNameAsString());
      if (q->getType()->isUnsignedIntegerType()) certUWidth_[x] = ctx_.getIntWidth(q->getType());
      m.params.push_back({q, x});
      gl.mods.push_back(x);
    }
    gl.members[d->getCanonicalDecl()] = std::move(m);
  }
  std::sort(gl.mods.begin(), gl.mods.end());
  std::vector<cert::FunJson> outs;
  cert::CertStats& cs = cert::certStats();
  for (int round = 0;; ++round) {
    if (round == 5) return fail("recursive, and the variables its group writes did not settle");
    outs.clear();
    for (std::size_t i = 0; i < group.size(); ++i) {
      auto fc = std::make_unique<FnCtx>();
      fc->fn = group[i];
      if (sms[i]->potentials) fc->potentials = *sms[i]->potentials;
      fc->callKeys = sms[i]->callKeys;
      fc->tracked = sms[i]->tracked;
      fc->summary.paramSyms = sms[i]->paramSyms;
      fc->summary.requires_ = sms[i]->requires_;
      fc->summary.assumedInputs = sms[i]->assumedInputs;
      fc->summary.fieldSyms = sms[i]->fieldSyms;
      stack_.push_back(std::move(fc));
      const std::uint64_t outerLimit = cs.limit;
      const bool outerSpent = cs.spent;
      if (opts_.certBudget) cs.limit = outerLimit ? std::min(outerLimit, cs.work + opts_.certBudget) : cs.work + opts_.certBudget;
      cs.spent = false;
      std::string reason, summary;
      cert::SB cb;
      std::optional<std::uint64_t> numeric;
      lowering_ = &gl;
      gl.out.reset();
      const bool ok = certificate(group[i], reason, cb, numeric, summary, true);
      lowering_ = nullptr;
      const bool spent = cs.spent;
      cs.limit = outerLimit;
      cs.spent = outerSpent || cs.spent;
      stack_.pop_back();
      if (!ok || !gl.out) return fail(spent ? "budget spent (" + reason + ")" : reason);
      outs.push_back(std::move(*gl.out));
    }
    std::vector<std::vector<std::size_t>> fmods;
    for (const cert::FunJson& f : certFuns_) fmods.push_back(f.mods);
    std::vector<std::size_t> all = gl.mods;
    for (const cert::FunJson& f : outs) {
      std::vector<std::size_t> w = cert::writes(*f.body, fmods);
      all.insert(all.end(), w.begin(), w.end());
    }
    std::sort(all.begin(), all.end());
    all.erase(std::unique(all.begin(), all.end()), all.end());
    if (all == gl.mods) break;
    gl.mods = all;
  }
  const std::size_t gid = groupCount_++;
  for (std::size_t i = 0; i < group.size(); ++i) {
    const RecMember& m = gl.members.at(group[i]->getCanonicalDecl());
    std::vector<std::size_t> vars;
    for (const auto& [q, x] : m.params) vars.push_back(x);
    potRec_.push_back(PotRec{outs[i].name, potFuns_.size(), m.placeholder, m.params.size(), vars, gid});
    std::vector<std::string>& names = potGhosts_[outs[i].name];
    names.clear();
    for (const auto& [q, x] : m.params) names.push_back(q->getNameAsString());
    potFuns_.push_back(std::move(outs[i]));
  }
}

/// The certificates with potentials of a recursive group (Lean `recGroupOk`, theorem
/// `MiniC.recValidated_sound`): the calls inside the group are calls of the functions' own
/// summaries, numbered after the other summaries; each function gets a rank (one of its
/// parameters) such that at every call inside the group the caller's rank is at least 1 and the
/// callee's rank at the arguments is below it; each summary gets a bound
/// `c + sum_j c_j max(0, p_j)` such that the potential found with all the bounds is at most it.
/// The bounds are guessed with every number `t` = 1, 2, 4, ... (the search for potentials kept
/// below them), then each number lowered by bisection while every function still passes. The
/// checker decides.
std::map<std::string, Analyzer::RecFound> Analyzer::recGroupSearch(
    const std::vector<const PotRec*>& grp, const std::vector<std::optional<cert::CallSummary>>& contracts,
    std::string& why) {
  const std::size_t n = grp.size();
  std::vector<const cert::FunJson*> fs;
  std::vector<std::size_t> K;  // the number of each summary
  std::map<std::size_t, std::size_t> member, renum;  // summary number -> function; placeholder -> number
  for (std::size_t i = 0; i < n; ++i) {
    fs.push_back(&potFuns_[grp[i]->at]);
    K.push_back(contracts.size() + (grp[i]->placeholder - kRecPlaceholder));
    member[K[i]] = i;
    renum[grp[i]->placeholder] = K[i];
  }
  const std::size_t size = *std::max_element(K.begin(), K.end()) + 1;
  std::vector<cert::NodeP> bodies;
  std::vector<std::vector<const cert::Node*>> sites(n);
  for (std::size_t i = 0; i < n; ++i) {
    std::map<const cert::Node*, cert::NodeP> done;
    bodies.push_back(renumberCalls(fs[i]->body, renum, done));
    std::set<const cert::Node*> calls;
    for (std::size_t k : K) callsOf(*bodies[i], k, calls);
    sites[i].assign(calls.begin(), calls.end());
  }
  // the ranks: one parameter of each function, every combination tried in order
  std::vector<Lin> rank(n);
  bool found = false;
  std::size_t combos = 1;
  for (const PotRec* pr : grp) combos *= std::max<std::size_t>(pr->params, 1);
  for (std::size_t c = 0; c < std::min<std::size_t>(combos, 4096) && !found; ++c) {
    bool ok = true;
    std::size_t rest = c;
    for (std::size_t i = 0; i < n; ++i) {
      if (grp[i]->params == 0) { ok = false; break; }
      rank[i] = Lin{{}, cert::unitVec(rest % grp[i]->params), 0};
      rest /= grp[i]->params;
    }
    for (std::size_t i = 0; i < n && ok; ++i)
      for (const cert::Node* s : sites[i]) {
        const Lin& cur = rank[i];
        const Lin& rk = rank[member.at(s->f)];
        Lin a{{}, {}, rk.c};  // the callee's rank at the arguments (Lean `Lin.inst`)
        for (std::size_t j = 0; j < rk.lv.size() && j < s->inst.size(); ++j)
          if (rk.lv[j]) a.sv = cert::vadd(a.sv, cert::vsmul(rk.lv[j], s->inst[j].sv)), a.c += rk.lv[j] * s->inst[j].c;
        ok = ok && cert::farkas(s->pre, Lin{{}, cert::vsmul(-1, cur.lv), 1 - cur.c}) &&
             cert::farkas(s->pre, Lin{a.sv, cert::vsmul(-1, cur.lv), a.c - cur.c + 1});
        if (!ok) break;
      }
    found = ok;
  }
  if (!found) {
    if (std::optional<std::vector<Lin>> r = groupRanks(grp, sites, member)) rank = *r, found = true;
  }
  if (!found) {
    why = "recursive, but no rank (an affine function of the parameters per function) is at least 1 at the calls "
          "inside its group and falls there";
    return {};
  }
  std::vector<cert::RecCtxC> rc(n);
  std::vector<std::pair<std::size_t, Lin>> grpRanks;
  for (std::size_t i = 0; i < n; ++i) grpRanks.push_back({K[i], rank[i]});
  // A rank over several parameters (`hi - lo`): the logical variable defined as it from the start
  // (`potDefs_`, Lean `FunCert.defs`, computed by the checker at each call), in which the summary's
  // bound is written: `t max(0, hi - lo)` and its square.
  std::vector<cert::Assn> preA(n);
  std::vector<std::vector<Lin>> defs(n);
  std::vector<std::optional<std::size_t>> defIdx(n);
  for (std::size_t i = 0; i < n; ++i) {
    preA[i] = fs[i]->pre;
    defs[i] = potDefs_[fs[i]->name];
    const std::size_t g = grp[i]->params;
    for (std::size_t d = 0; d < defs[i].size(); ++d) {
      Lin term{{}, {}, 0};
      for (std::size_t j = 0; j < defs[i][d].lv.size() && j < grp[i]->vars.size(); ++j)
        if (defs[i][d].lv[j]) term.sv = cert::vadd(term.sv, cert::vsmul(defs[i][d].lv[j], cert::unitVec(grp[i]->vars[j])));
      rc[i].defTerms.push_back(term);
      auto trim = [](std::vector<std::int64_t> v) { while (!v.empty() && v.back() == 0) v.pop_back(); return v; };
      if (!defIdx[i] && trim(defs[i][d].lv) == trim(rank[i].lv)) {
        defIdx[i] = g + d;
        rc[i].rankDef = d;
        rc[i].terms.push_back(term);
      }
    }
  }
  for (std::size_t i = 0; i < n; ++i) {
    rc[i].grp = grpRanks;
    rc[i].cur = rank[i];
    // the parameters as terms, unless the rank is a defined difference (`hi - lo`): their signs
    // are unknown, and each such term doubles the cases of every comparison
    if (!defIdx[i])
      for (std::size_t x : grp[i]->vars) rc[i].terms.push_back(Lin{cert::unitVec(x), {}, 0});
    rc[i].vars = grp[i]->vars;
    rc[i].pre = preA[i];
  }
  // the logarithmic terms of the bounds being tried (Lean `FunCert.lgb`), none outside the search below
  std::vector<std::vector<std::pair<std::uint64_t, std::size_t>>> lgbNow(n);
  struct Try {
    std::vector<std::optional<cert::PotResult>> r;
    std::vector<cert::QCert> qc;
    bool all = false;    // every function has potentials
    bool some = false;   // a potential with a divisor or exponential terms was found (not kept)
    bool below = false;  // and each potential is at most its bound
  };
  auto attempt = [&](const std::vector<cert::SB>& B, bool capped) {
    Try t;
    std::vector<std::optional<cert::CallSummary>> cs = contracts;
    cs.resize(size);
    for (std::size_t i = 0; i < n; ++i) {
      cs[K[i]] = cert::CallSummary{preA[i], B[i], fs[i]->mods, defs[i]};
      cs[K[i]]->lgb = lgbNow[i];
      rc[i].capLg.clear();
      for (const auto& [a, j] : lgbNow[i]) rc[i].capLg.push_back(a);
    }
    t.all = t.below = true;
    for (std::size_t i = 0; i < n && t.all; ++i) {
      rc[i].cap = capped && !std::getenv("CROSSCHECK_REC_NOCAP") ? std::optional<cert::SB>(B[i]) : std::nullopt;
      std::optional<cert::PotResult> r = cert::synthesizePotentials(*bodies[i], preA[i], fs[i]->post, &why, cs, &rc[i]);
      if (r && (r->scale != 1 || !r->potential.ex.empty())) {
        t.some = true;  // potentials exist, if not of this form: a tighter bound may give one
        if (std::getenv("CROSSCHECK_REC_DEBUG"))
          std::fprintf(stderr, "%s: refused potential (%s) / %llu\n", fs[i]->name.c_str(),
                       cert::potString(r->potential, certNames_, {}).c_str(), static_cast<unsigned long long>(r->scale));
        why = "recursive, and its potential has a divisor or exponential terms";
        r.reset();
      }
      cert::QCert q;
      if (!r) {
        t.all = t.below = false;
      } else if (auto c = cert::potLeCert(preA[i], 0, r->potential, sbPotL(B[i], lgbNow[i]))) {
        q = *c;
      } else {
        t.below = false;
      }
      if (std::getenv("CROSSCHECK_REC_DEBUG"))
        std::fprintf(stderr, "%s, bound %s: %s\n", fs[i]->name.c_str(), cert::sbString(B[i]).c_str(),
                     r ? (cert::potString(r->potential, certNames_, {}) + (q.poly ? " (below)" : "")).c_str()
                       : ("none: " + why).c_str());
      t.r.push_back(std::move(r));
      t.qc.push_back(q);
    }
    return t;
  };
  // `t (rank + shift)`, the same shift for every function so that each constant is at least 1
  // (the differences between the ranks' constants kept), the rank's negative coefficients left
  // out; or `t` for every parameter as well (`all`)
  std::int64_t shift = 1;
  for (const Lin& r : rank) shift = std::max(shift, 1 - r.c);
  // `f`: the coefficients `f` times the constant (a call that makes two calls of the group whose
  // ranks add up to its own pays two constants out of its coefficient)
  std::uint64_t f = 1;
  bool sq = false;  // also `t` times the square of the rank's parameter
  auto uniform = [&](std::uint64_t t, bool all) {
    std::vector<cert::SB> B;
    for (std::size_t i = 0; i < n; ++i) {
      cert::SB b(t * static_cast<std::uint64_t>(rank[i].c + shift));
      b.co.assign(grp[i]->params, all ? f * t : 0);
      if (defIdx[i]) {  // the rank is the defined variable: its terms
        b.co.resize(*defIdx[i] + 1, 0);
        b.co[*defIdx[i]] = f * t;
        if (sq) b.q.push_back(cert::QT{t, *defIdx[i], *defIdx[i]});
        B.push_back(b);
        continue;
      }
      for (std::size_t j = 0; j < rank[i].lv.size() && j < b.co.size(); ++j)
        if (rank[i].lv[j] > 0) {
          b.co[j] = std::max(b.co[j], f * t * static_cast<std::uint64_t>(rank[i].lv[j]));
          if (sq) b.q.push_back(cert::QT{t * static_cast<std::uint64_t>(rank[i].lv[j]), j, j});
        }
      B.push_back(b);
    }
    return B;
  };
  // Halving: every rank one parameter `p`, at most half of it at every call of the group (`bits(n /
  // 2)`). The bounds tried first are `c + a log2 max(1, 2 p)`: `2 p` a logical variable defined from
  // the start (`FunCert.defs`), so that a call on `p = 1` (an argument 0) still frees `a` (Lean
  // `LgCert.half`: `2 * 0 <= 2` and `2 <= 2`). If none is found, the search below as before.
  std::optional<std::pair<std::vector<cert::SB>, Try>> best;
  bool logBest = false;
  {
    bool halving = true;
    for (std::size_t i = 0; i < n && halving; ++i) {
      std::size_t ones = 0;
      for (std::int64_t c : rank[i].lv) ones += c == 1 ? 1 : c == 0 ? 0 : 100;
      halving = rank[i].c == 0 && ones == 1;
      for (const cert::Node* st : sites[i]) {
        if (!halving) break;
        const Lin& cur = rank[i];
        const Lin& rk = rank[member.at(st->f)];
        Lin a{{}, {}, rk.c};
        for (std::size_t j = 0; j < rk.lv.size() && j < st->inst.size(); ++j)
          if (rk.lv[j]) a.sv = cert::vadd(a.sv, cert::vsmul(rk.lv[j], st->inst[j].sv)), a.c += rk.lv[j] * st->inst[j].c;
        halving = cert::farkas(st->pre, Lin{cert::vsmul(2, a.sv), cert::vsmul(-1, cur.lv), 2 * a.c - cur.c}).has_value();
      }
    }
    if (halving) {
      const auto preS = preA;
      const auto defsS = defs;
      const auto rcS = rc;
      std::vector<std::size_t> idx(n);
      for (std::size_t i = 0; i < n; ++i) {
        idx[i] = grp[i]->params + defs[i].size();
        defs[i].push_back(Lin{{}, cert::vsmul(2, rank[i].lv), 0});
        const std::vector<std::int64_t> d = cert::vadd(cert::unitVec(idx[i]), cert::vsmul(-2, rank[i].lv));
        preA[i].push_back(Lin{{}, d, 0});
        preA[i].push_back(Lin{{}, cert::vsmul(-1, d), 0});
        Lin term{{}, {}, 0};
        for (std::size_t j = 0; j < rank[i].lv.size() && j < grp[i]->vars.size(); ++j)
          if (rank[i].lv[j]) term.sv = cert::vadd(term.sv, cert::vsmul(2 * rank[i].lv[j], cert::unitVec(grp[i]->vars[j])));
        rc[i].defTerms.push_back(term);
        rc[i].logTerms = {term};
      }
      auto logB = [&](std::uint64_t c, std::uint64_t a) {
        std::vector<cert::SB> B;
        for (std::size_t i = 0; i < n; ++i) {
          cert::SB b(c);
          b.co.assign(idx[i] + 1, 0);
          B.push_back(b);
          lgbNow[i] = {{a, idx[i]}};
        }
        return B;
      };
      for (std::uint64_t t = 1; t <= (std::uint64_t{1} << 12) && !best; t *= 2) {
        std::vector<cert::SB> B = logB(t, t);
        Try a = attempt(B, true);
        if (a.below) best = std::make_pair(B, std::move(a));
        else if (!a.all && t == 1 && !attempt(logB(t, t), false).all) break;  // no potentials at all
      }
      if (best) {
        logBest = true;
        // the coefficient of the logarithm, then each constant, lowered by bisection
        auto bisect = [&](auto get, auto set) {
          std::uint64_t lo = 0, hi = get();
          while (hi - lo > 1) {
            const std::uint64_t mid = lo + (hi - lo) / 2;
            const auto keepB = best->first;
            const auto keepL = lgbNow;
            set(mid);
            Try a = attempt(best->first, true);
            if (a.below) {
              hi = mid;
              best->second = std::move(a);
            } else {
              lo = mid;
              best->first = keepB;
              lgbNow = keepL;
            }
          }
          set(hi);
        };
        bisect([&] { return lgbNow[0][0].first; }, [&](std::uint64_t v) { for (auto& l : lgbNow) l[0].first = v; });
        for (std::size_t i = 0; i < n; ++i)
          bisect([&] { return best->first[i].c; }, [&](std::uint64_t v) { best->first[i].c = v; });
        // the potentials of the bounds finally kept
        best->second = attempt(best->first, true);
        if (!best->second.below) logBest = false, best.reset();
      }
      if (!best) {
        preA = preS;
        defs = defsS;
        rc = rcS;
        for (auto& l : lgbNow) l.clear();
      }
    }
  }
  // first without the limits: whether the programs have potentials at all
  // (with a defined variable, also with its terms only: those of the other parameters may make
  // the comparisons harder, `lo` being of any sign)
  auto any = [](const Try& a) { return a.all || a.some; };
  if (!logBest && !any(attempt(uniform(1, true), false)) &&
      !(std::any_of(defIdx.begin(), defIdx.end(), [](const auto& d) { return d.has_value(); }) &&
        any(attempt(uniform(1, false), false))))
    return {};
  for (const bool sq0 : {false, true})
  for (const std::uint64_t f0 : {1, 2, 4})
  for (const bool all : {false, true}) {
    if (best) break;
    f = f0;
    sq = sq0;
    std::uint64_t t = 1;
    for (; t <= (std::uint64_t{1} << 20) && !best; t *= 2) {
      std::vector<cert::SB> B = uniform(t, all);
      Try a = attempt(B, true);
      if (a.below) best = std::make_pair(B, std::move(a));
    }
    if (!best) continue;
    // `t` lowered by bisection for every function at once (their bounds may depend on each
    // other: a call of the group pays the callee's bound)
    std::uint64_t lo = t / 4, hi = t / 2;
    while (hi - lo > 1) {
      const std::uint64_t mid = lo + (hi - lo) / 2;
      std::vector<cert::SB> B = uniform(mid, all);
      Try a = attempt(B, true);
      if (a.below) {
        hi = mid;
        best = std::make_pair(B, std::move(a));
      } else {
        lo = mid;
      }
    }
    break;
  }
  if (!best) {
    why = "recursive, and no bounds c + sum c_j max(0, p_j) of the summaries are above their potentials";
    return {};
  }
  // each number of each bound lowered by bisection
  auto lower = [&](std::size_t i, std::uint64_t* (*field)(cert::SB&, std::size_t), std::size_t j) {
    std::uint64_t lo = 0, hi = *field(best->first[i], j);
    while (hi - lo > 1) {
      std::vector<cert::SB> B = best->first;
      *field(B[i], j) = lo + (hi - lo) / 2;
      Try a = attempt(B, true);
      if (a.below) {
        hi = *field(B[i], j);
        best = std::make_pair(B, std::move(a));
      } else {
        lo = *field(B[i], j);
      }
    }
  };
  // again while a number falls: a smaller constant lets a coefficient fall that could not before
  // (each part's constant is paid from the coefficient)
  for (int pass = 0; pass < 3 && !logBest; ++pass) {
    const std::vector<cert::SB> before = best->first;
    for (std::size_t i = 0; i < n; ++i) {
      for (std::size_t j = 0; j < best->first[i].co.size(); ++j)  // the defined differences too (`hi - lo`)
        lower(i, [](cert::SB& b, std::size_t k) { return &b.co[k]; }, j);
      for (std::size_t j = 0; j < best->first[i].q.size(); ++j)
        lower(i, [](cert::SB& b, std::size_t k) { return &b.q[k].a; }, j);
      lower(i, [](cert::SB& b, std::size_t) { return &b.c; }, 0);
    }
    if (best->first == before) break;
  }
  // then each bound lowered to its potential, while that still passes
  for (int round = 0; round < 3 && !logBest; ++round) {
    std::vector<cert::SB> B = best->first;
    bool changed = false;
    for (std::size_t i = 0; i < n; ++i)
      if (std::optional<cert::SB> b = sbAbove(best->second.r[i]->potential, grp[i]->vars); b && !(*b == B[i]))
        B[i] = *b, changed = true;
    if (!changed) break;
    Try a = attempt(B, true);
    if (!a.below) break;
    best = std::make_pair(B, std::move(a));
  }
  std::map<std::string, RecFound> out;
  std::set<std::size_t> calls;
  for (std::size_t i = 0; i < n; ++i) calls.insert(best->second.r[i]->calls.begin(), best->second.r[i]->calls.end());
  for (std::size_t i = 0; i < n; ++i) {
    RecFound f;
    f.r = std::move(*best->second.r[i]);
    f.bound = best->first[i];
    f.rec.group = grpRanks;
    f.rec.index = K[i];
    f.rec.rank = rank[i];
    f.rec.boundCert = best->second.qc[i];
    f.ctx = rc[i];
    // the summary's bound as the limit of the potential at the entry (slot 0 of the graph's search)
    f.ctx.cap = best->first[i];
    f.ctx.capLg.clear();
    for (const auto& [a, j] : lgbNow[i]) f.ctx.capLg.push_back(a);
    // the number: of the summary's bound (what the checker compares it with)
    f.lgb = lgbNow[i];
    f.r.numeric = cert::numericBound(preA[i], sbPotL(f.bound, lgbNow[i]));
    f.pre = preA[i];
    f.calls = calls;
    for (std::size_t k = 0; k < n; ++k) {
      calls.insert(K[k]);
      f.summaries[K[k]] = {fs[k]->name, cert::CallSummary{preA[k], best->first[k], fs[k]->mods, defs[k]}};
      f.summaries[K[k]].second.lgb = lgbNow[k];
    }
    f.calls = calls;
    if (fs[i]->source) {
      std::string src = *fs[i]->source;
      for (const auto& [from0, to0] : renum) {
        const std::string from = "\"f\":" + std::to_string(from0), to = "\"f\":" + std::to_string(to0);
        for (std::size_t at = src.find(from); at != std::string::npos; at = src.find(from, at + to.size()))
          src.replace(at, from.size(), to);
      }
      f.source = src;
    }
    out[fs[i]->name] = std::move(f);
  }
  return out;
}

/// Options `symbolic` and `pot-certificates`: a function whose only errors are loops without an
/// iteration bound, and for which a certificate with potentials was written, is reported like a
/// symbolic one (no numeric bound, `ok` stays false, no error): its bound is the checker's. With
/// a deadline (`CROSSCHECK_DEADLINE`), only if the precondition gives the potential a number
/// within it (the certificate's `numeric`, Lean `checkPot_num_le`); not with a time budget,
/// checked after linking from loop bounds, and not if another function has its name (the
/// certificates are found by name). The other errors held back are reported.
void Analyzer::settleLoopErrors(Report& report, const std::vector<const FunctionDecl*>& defs) {
  DiagnosticsEngine& diags = ctx_.getDiagnostics();
  std::set<const FunctionDecl*> answered, roots;
  bool all = true;  // every function analysed for itself is accepted or answered
  for (std::size_t i = 0; i < defs.size(); ++i) {
    FunctionReport& f = report.functions[i];
    roots.insert(defs[i]->getCanonicalDecl());
    const bool named = std::count_if(report.functions.begin(), report.functions.end(),
                                     [&](const FunctionReport& g) { return g.name == f.name; }) == 1;
    const bool inTime = !f.deadline || (f.potBound && *f.potBound <= *f.deadline);
    if (f.overDeadline && f.deadline && f.errors.empty()) {
      // the analysis' bound is above the deadline: the certificate's number decides
      if (inTime && f.potBound && named) {
        diags.Report(defs[i]->getLocation(), warningId_)
            << "the analysis bounds '" + f.name + "' by " + std::to_string(*f.overDeadline) +
                   " units; a certificate with potentials was written: " + f.potCertificate +
                   " units (deadline " + std::to_string(*f.deadline) +
                   "). It holds only once crosscheck-check accepts '" + opts_.potCertificatesPath + "'";
      } else {
        const std::string msg = "worst-case cost bound " + std::to_string(*f.overDeadline) + " of '" + f.name +
                                "' exceeds its deadline " + std::to_string(*f.deadline);
        diags.Report(defs[i]->getLocation(), errorId_) << msg;
        f.errors.push_back(msg);
        f.errorSites.push_back(siteOf("deadline", defs[i]->getLocation(), msg));
        all = false;
      }
      continue;
    }
    if (potentialsAnswer() && !f.ok && !f.errors.empty() && f.loopErrorsOnly && f.potFound && named && inTime &&
        !f.deadlineCycles && !f.deadlineUs && !f.interruptHandler) {
      answered.insert(defs[i]->getCanonicalDecl());
      f.symbolic = true;
      f.errors.clear();
      f.errorSites.clear();
      diags.Report(defs[i]->getLocation(), warningId_)
          << "'" + f.name + "' has no numeric bound from the analysis; a certificate with potentials was written: " +
                 f.potCertificate + " units" +
                 (f.deadline ? " (deadline " + std::to_string(*f.deadline) + ")" : std::string()) +
                 ". It holds only once crosscheck-check accepts '" + opts_.potCertificatesPath + "'";
    } else if (f.symbolic && f.deadline && f.errors.empty()) {
      // Bounded in the parameters only (option `symbolic`): a deadline needs a number, which
      // only the potential and the precondition can give (Lean `checkPot_num_le`).
      if (inTime && f.potBound && named) {
        diags.Report(defs[i]->getLocation(), warningId_)
            << "'" + f.name + "' has no numeric bound from the analysis; a certificate with potentials was written: " +
                   f.potCertificate + " units (deadline " + std::to_string(*f.deadline) +
                   "). It holds only once crosscheck-check accepts '" + opts_.potCertificatesPath + "'";
      } else {
        const std::string msg =
            f.potBound && named
                ? "the potential of '" + f.name + "' gives at most " + std::to_string(*f.potBound) +
                      " units, above its deadline " + std::to_string(*f.deadline)
                : "'" + f.name + "' has a deadline but no numeric bound (its inputs need ranges)";
        diags.Report(defs[i]->getLocation(), errorId_) << msg;
        f.errors.push_back(msg);
        f.errorSites.push_back(siteOf("deadline", defs[i]->getLocation(), msg));
        all = false;
      }
    } else if (!f.ok && !f.symbolic) {
      all = false;
    }
  }
  for (const HeldError& h : held_) {
    // (a function called only: covered by the certificates of its callers, if all have one)
    const bool covered = roots.count(h.fn) ? answered.count(h.fn) != 0 : all;
    if (!covered) diags.Report(h.loc, errorId_) << h.msg;
  }
}

/// Interrupt handlers (`CROSSCHECK_INTERRUPT(T)`): every other analysed function gets a
/// response-time bound under their interference (Lean `Interrupts.response_time_bound`):
/// the least R with C + sum_k (c_k + overhead) * ceil(R / T_k) <= R, where C is the
/// function's bound (in context if known) and c_k the handlers' bounds. With
/// certificates, the same claim with the certified bounds is written for the checker.
std::vector<std::string> Analyzer::responseTimes(Report& report,
                                                 const std::vector<const FunctionDecl*>& defs) {
  struct H {
    std::size_t idx;
    std::uint64_t T;
  };
  std::vector<H> hs;
  DiagnosticsEngine& diags = ctx_.getDiagnostics();
  for (std::size_t i = 0; i < defs.size(); ++i) {
    const AnnotateAttr* a = findAnnotation(defs[i], "crosscheck::interrupt");
    if (!a) continue;
    FunctionReport& f = report.functions[i];
    f.interruptHandler = true;
    auto n = annotationArg(a, 0, ctx_);
    if (!n || *n <= 0) {
      std::string msg = "CROSSCHECK_INTERRUPT needs a positive constant minimum inter-arrival time";
      diags.Report(defs[i]->getLocation(), errorId_) << msg;
      f.errors.push_back(msg);
      f.errorSites.push_back(siteOf("rejected", defs[i]->getLocation(), msg));
      f.ok = f.loopErrorsOnly = false;
      continue;
    }
    hs.push_back({i, static_cast<std::uint64_t>(*n)});
  }
  std::vector<std::string> claims;
  if (hs.empty()) return claims;
  const std::uint64_t o = opts_.interruptOverhead;
  auto certConst = [&](const FunctionDecl* fd) -> std::optional<std::uint64_t> {
    auto it = certFunOf_.find(fd->getCanonicalDecl());
    if (it == certFunOf_.end()) return std::nullopt;
    const cert::SB& b = certFuns_.at(it->second.index).bound;
    for (std::uint64_t c : b.co)
      if (c) return std::nullopt;
    return b.c;
  };
  for (std::size_t i = 0; i < defs.size(); ++i) {
    FunctionReport& f = report.functions[i];
    if (f.interruptHandler || !f.bounded) continue;
    std::vector<std::pair<std::uint64_t, std::uint64_t>> load;
    bool all = true;
    for (const H& h : hs) {
      const FunctionReport& hr = report.functions[h.idx];
      if (!hr.bounded) { all = false; break; }
      load.push_back({hr.wcet + o, h.T});
    }
    for (const H& h : hs) {
      const FunctionReport& hr = report.functions[h.idx];
      f.assumptions.push_back("interrupt handler '" + hr.name + "': at least " + std::to_string(h.T) +
                              " units between activations, " + std::to_string(o) +
                              " units of entry/exit overhead per activation");
    }
    f.assumptions.push_back("response time: no handler activation is pending when '" + f.name +
                            "' starts, and one cost unit takes one time unit");
    if (!all) continue;
    std::uint64_t C = f.wcetInContext ? *f.wcetInContext : f.wcet;
    f.responseTime = cert::responseTime(C, load);
    if (f.responseTime && f.deadline && *f.responseTime > *f.deadline) {
      std::string msg = "response time " + std::to_string(*f.responseTime) + " of '" + f.name +
                        "' under interrupts exceeds its deadline " + std::to_string(*f.deadline);
      diags.Report(defs[i]->getLocation(), errorId_) << msg;
      f.errors.push_back(msg);
      f.errorSites.push_back(siteOf("deadline", defs[i]->getLocation(), msg));
      f.ok = f.loopErrorsOnly = false;
    }
    // The claim for the checker, with the certified bounds.
    if (!opts_.certificates) continue;
    std::optional<std::uint64_t> Cc = certConst(defs[i]);
    if (!Cc) continue;
    std::vector<std::pair<std::uint64_t, std::uint64_t>> cload;
    std::vector<std::tuple<std::string, std::uint64_t, std::uint64_t>> named;
    for (const H& h : hs) {
      std::optional<std::uint64_t> c = certConst(defs[h.idx]);
      if (!c) break;
      cload.push_back({*c + o, h.T});
      named.emplace_back(defs[h.idx]->getQualifiedNameAsString(), h.T, o);
    }
    if (cload.size() != hs.size()) continue;
    if (std::optional<std::uint64_t> R = cert::responseTime(*Cc, cload))
      claims.push_back(cert::responseJson(defs[i]->getQualifiedNameAsString(), named, *R));
  }
  return claims;
}

}  // namespace

Report analyzeTranslationUnit(ASTContext& context, const Options& options) {
  Analyzer analyzer(context, options);
  return analyzer.run();
}

}  // namespace crosscheck
