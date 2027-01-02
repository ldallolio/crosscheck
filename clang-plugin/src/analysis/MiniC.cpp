// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
//
// Export of C functions as mini-C programs (`MiniC.MStmt` in the Lean formalization).
// See MiniC.hpp. This file is independent of the certificate generator on purpose: the
// checker compares its output with the program of the certificate (`MiniC.validate`).

#include "analysis/MiniC.hpp"

#include <functional>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <llvm/Support/JSON.h>

#include <algorithm>
#include <map>
#include <set>
#include <vector>

namespace crosscheck::minic {
namespace {

using namespace clang;

struct Refused {
  std::string why;
};

std::string num(std::int64_t v) { return std::to_string(v); }
std::string unum(std::uint64_t v) { return std::to_string(v); }

class Exporter {
 public:
  Exporter(ASTContext& ctx, const Inputs& in) : ctx_(ctx), in_(in) {}

  bool graphOnly() const { return graphOnly_; }
  std::string function(const FunctionDecl* def) {
    const auto* body = dyn_cast_or_null<CompoundStmt>(def->getBody());
    if (!body) throw Refused{"no body"};
    checkVariables(def);
    def_ = def;
    std::string b = jlist(body);
    // The return flag; a function without a `return` inside a loop or `switch` has none,
    // and any index that no variable of the certificate uses serves.
    std::optional<std::size_t> r = optFlag("?return");
    return "{\"ret\":" + unum(r ? *r : (std::size_t{1} << 20)) + ",\"body\":" + b + "}";
  }

 private:
  ASTContext& ctx_;
  const Inputs& in_;
  const FunctionDecl* def_ = nullptr;  ///< the function exported

  // -- recursion -----------------------------------------------------------------------
  //
  // Mini-C has one variable per local of a function, shared by all its runs: a call that may
  // run the function again (a recursive call, directly or through other functions) changes the
  // caller's locals in mini-C, which C keeps. Such a call is wrapped in `frame`, which puts the
  // caller's locals back after it (Lean `MStmt.frame`, `Cmd.frame`). The flags of `break`,
  // `continue`, `switch` and of `return` inside loops are variables the checker adds
  // (`MiniC.elim`), which the source cannot name: such calls are refused in a function with
  // jumps.

  /// Can a call of `fd` run `def_` again (through functions with bodies; by syntax)?
  bool reaches(const FunctionDecl* fd) const {
    if (auto it = reaches_.find(fd->getCanonicalDecl()); it != reaches_.end()) return it->second;
    return reaches_[fd->getCanonicalDecl()] = reachesWalk(fd);
  }
  mutable std::map<const FunctionDecl*, bool> reaches_;
  bool reachesWalk(const FunctionDecl* fd) const {
    std::vector<const FunctionDecl*> work{fd};
    std::set<const FunctionDecl*> seen;
    const FunctionDecl* self = def_->getCanonicalDecl();
    while (!work.empty()) {
      const FunctionDecl* f = work.back();
      work.pop_back();
      if (f->getCanonicalDecl() == self) return true;
      if (!seen.insert(f->getCanonicalDecl()).second) continue;
      const FunctionDecl* d = nullptr;
      if (!f->hasBody(d) || !d) continue;
      struct Refs : RecursiveASTVisitor<Refs> {
        std::vector<const FunctionDecl*>* out;
        bool VisitDeclRefExpr(DeclRefExpr* e) {
          if (const auto* g = dyn_cast<FunctionDecl>(e->getDecl())) out->push_back(g);
          return true;
        }
      } refs;
      refs.out = &work;
      refs.TraverseStmt(d->getBody());
    }
    return false;
  }

  /// Does `def_` have jumps that the checker eliminates with flags?
  bool hasFlags() const {
    struct J : RecursiveASTVisitor<J> {
      int loops = 0;
      bool any = false;
      bool TraverseWhileStmt(WhileStmt* s) { ++loops; RecursiveASTVisitor::TraverseWhileStmt(s); --loops; return true; }
      bool TraverseDoStmt(DoStmt* s) { ++loops; RecursiveASTVisitor::TraverseDoStmt(s); --loops; return true; }
      bool TraverseForStmt(ForStmt* s) { ++loops; RecursiveASTVisitor::TraverseForStmt(s); --loops; return true; }
      bool VisitBreakStmt(BreakStmt*) { any = true; return true; }
      bool VisitContinueStmt(ContinueStmt*) { any = true; return true; }
      bool VisitSwitchStmt(SwitchStmt*) { any = true; return true; }
      bool VisitReturnStmt(ReturnStmt*) { any = any || loops > 0; return true; }
    } j;
    j.TraverseStmt(def_->getBody());
    return j.any;
  }

  /// The variables of the certificate that `e` reads.
  std::set<std::size_t> reads(const Expr* e) const {
    struct R : RecursiveASTVisitor<R> {
      const Exporter* ex;
      std::set<std::size_t> out;
      bool VisitDeclRefExpr(DeclRefExpr* d) {
        if (const auto* v = dyn_cast<VarDecl>(d->getDecl()))
          if (auto i = ex->tracked(v)) out.insert(*i);
        return true;
      }
    } r;
    r.ex = this;
    r.TraverseStmt(const_cast<Expr*>(e));
    return r.out;
  }

  // -- variables -----------------------------------------------------------------------

  std::optional<std::size_t> tracked(const VarDecl* v) const {
    auto it = in_.vars->find(v);
    if (it == in_.vars->end()) return std::nullopt;
    return it->second;
  }

  /// The tracked variables used by `def` are its own integer locals and parameters, are
  /// not volatile, static or unsigned, and their address is never taken (so that the
  /// assignments the exporter sees are the only writes).
  void checkVariables(const FunctionDecl* def) {
    struct V : RecursiveASTVisitor<V> {
      Exporter* ex;
      const FunctionDecl* def;
      std::string bad;
      bool VisitDeclRefExpr(DeclRefExpr* d) {
        const auto* v = dyn_cast<VarDecl>(d->getDecl());
        if (!v || !ex->tracked(v)) return true;
        // Globals are variables of the program certificate shared by every function: a
        // call runs the callee's certificate on them (so its writes are seen). What is
        // assumed is that no other code (an interrupt handler, another thread) writes
        // them while the function runs; `volatile` ones are refused below. Static locals
        // are globals visible in one function: their declaration runs once, before the
        // first call, and is exported as nothing (see `decl`).
        if (v->hasLocalStorage() && v->getDeclContext() != def) bad = "a tracked variable of another function";
        else if (v->getType().isVolatileQualified()) bad = "a volatile tracked variable";
        else if (!signedNonBool(v->getType()) && !ex->uwidth(v->getType()) && !ptrObj(v->getType()) &&
                 !narrowRange(v->getType(), ex->ctx_))
          bad = "a tracked variable that is neither an integer nor a pointer to an object";
        else if (v->getType()->isReferenceType()) bad = "a reference";
        return true;
      }
      bool VisitUnaryOperator(UnaryOperator* u) {
        if (u->getOpcode() == UO_AddrOf)
          if (const auto* d = dyn_cast<DeclRefExpr>(u->getSubExpr()->IgnoreParens()))
            if (const auto* v = dyn_cast<VarDecl>(d->getDecl()); v && ex->tracked(v))
              bad = "the address of a tracked variable is taken";
        return true;
      }
      bool VisitLambdaExpr(LambdaExpr*) { bad = "a lambda"; return true; }
      bool VisitVarDecl(VarDecl* v) {
        if (v->getType()->isReferenceType()) bad = "a reference variable";
        return true;
      }
    } vis;
    vis.ex = this;
    vis.def = def;
    vis.TraverseStmt(def->getBody());
    if (!vis.bad.empty()) throw Refused{vis.bad};
    findFixedFields(def);
  }

  /// A pointer to an object of known size, followed as its address: an integer that never
  /// wraps (pointer arithmetic outside one array is undefined behaviour, assumed absent).
  static bool ptrObj(QualType t) {
    if (t.isNull() || !t->isPointerType()) return false;
    const QualType e = t->getPointeeType();
    return e->isObjectType() && !e->isIncompleteType() && !e->isVoidType() && !e->isVariablyModifiedType();
  }
  /// The size in bytes of what a pointer of type `t` points to.
  std::int64_t esize(QualType t) const { return ctx_.getTypeSizeInChars(t->getPointeeType()).getQuantity(); }

  static bool signedNonBool(QualType t) {
    return !t.isNull() && t->isIntegerType() && t->isSignedIntegerType() && !t->isBooleanType() &&
           !t->isEnumeralType();
  }

  /// The width of `t` if it is `unsigned int`, `unsigned long` or `unsigned long long`
  /// (the unsigned types that the integer promotions leave alone): the unsigned variables
  /// of the fragment.
  std::optional<unsigned> uwidth(QualType t) const {
    if (t.isNull()) return std::nullopt;
    const auto* bt = t.getCanonicalType()->getAs<BuiltinType>();
    if (!bt) return std::nullopt;
    switch (bt->getKind()) {
      case BuiltinType::UInt: case BuiltinType::ULong: case BuiltinType::ULongLong:
        return static_cast<unsigned>(ctx_.getIntWidth(t));
      default: return std::nullopt;
    }
  }
  /// The largest value the certificate's program lets an unsigned variable of this width
  /// receive from an affine expression: 2^width - 1, and 2^62 for 64 bits.
  static std::int64_t uhi(unsigned width) {
    return width >= 63 ? (std::int64_t{1} << 62) : ((std::int64_t{1} << width) - 1);
  }

  /// `t` is not changed by the integer promotions (so `x + 1` is computed in `x`'s type).
  bool unpromoted(QualType t) const { return !ctx_.isPromotableIntegerType(t); }

  /// Every value of `from` is a value of `to`.
  bool preserves(QualType from, QualType to) const {
    if (!from->isIntegerType() || !to->isIntegerType() || from->isBooleanType() ||
        to->isBooleanType())
      return false;
    unsigned wf = ctx_.getIntWidth(from), wt = ctx_.getIntWidth(to);
    bool sf = from->isSignedIntegerType(), st = to->isSignedIntegerType();
    if (sf == st) return wt >= wf;
    if (!sf && st) return wt > wf;  // unsigned into a wider signed type
    return false;                   // signed into unsigned: negative values change
  }

  // -- scans ---------------------------------------------------------------------------

  /// Calls, writes to tracked variables, jumps and statement expressions in `s`
  /// (unevaluated operands, e.g. of `sizeof`, are skipped).
  struct Effects {
    bool calls = false, writes = false;
    bool opaque = false;  ///< constructor calls, statement expressions, inline assembly
  };
  Effects effects(const Stmt* s) const {
    struct V : RecursiveASTVisitor<V> {
      const Exporter* ex;
      Effects e;
      bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
      bool VisitCallExpr(CallExpr*) { e.calls = true; return true; }
      bool VisitCXXConstructExpr(CXXConstructExpr*) { e.calls = e.opaque = true; return true; }
      bool VisitStmtExpr(StmtExpr*) { e.calls = e.opaque = true; return true; }
      bool VisitGCCAsmStmt(GCCAsmStmt*) { e.calls = e.opaque = true; return true; }
      void target(const Expr* t) {
        if (const auto* d = dyn_cast<DeclRefExpr>(t->IgnoreParenImpCasts()))
          if (const auto* v = dyn_cast<VarDecl>(d->getDecl()); v && ex->tracked(v)) e.writes = true;
      }
      bool VisitBinaryOperator(BinaryOperator* b) {
        if (b->isAssignmentOp()) target(b->getLHS());
        return true;
      }
      bool VisitUnaryOperator(UnaryOperator* u) {
        if (u->isIncrementDecrementOp() && !ex->moved_.count(u)) target(u->getSubExpr());
        return true;
      }
      // (a moved assignment has run, with its calls: only its variable is read)
      bool TraverseBinaryOperator(BinaryOperator* b) {
        return ex->moved_.count(b) ? true : RecursiveASTVisitor::TraverseBinaryOperator(b);
      }
      bool TraverseCompoundAssignOperator(CompoundAssignOperator* b) {
        return ex->moved_.count(b) ? true : RecursiveASTVisitor::TraverseCompoundAssignOperator(b);
      }
    } vis;
    vis.ex = this;
    vis.TraverseStmt(const_cast<Stmt*>(s));
    return vis.e;
  }

  /// True while the calls of the expression being exported have been written as `call`
  /// statements before it: the expression's own value is then unknown where it uses them.
  mutable bool callsDone_ = false;
  bool graphOnly_ = false;  ///< `Result::graphOnly`
  /// Updates written as statements before the expression being exported (`movableUpdates`).
  Updates moved_;
  /// The value of a moved update (any value if it is not `known`): `v` for `++v` and assignments; for `v++`, `v - 1` where the step cannot wrap
  /// around (`int` and wider signed types, pointers), else unknown.
  std::optional<std::string> movedValue(const Expr* e) const {
    if (!moved_.count(e)) return std::nullopt;
    if (isa<DeclRefExpr>(e) || moved_.count(updateTarget(e)->IgnoreParenImpCasts())) return other();  // not moved
    const std::string var = "{\"e\":\"var\",\"x\":" + unum(*targetOf(updateTarget(e))) + "}";
    const auto* u = dyn_cast<UnaryOperator>(e);
    if (!u) return var;  // `v = a`, `v += a`
    if (u->isPrefix()) return var;
    const QualType xt = u->getSubExpr()->getType();
    if (!ptrObj(xt) && !(signedNonBool(xt) && ctx_.getIntWidth(xt) >= ctx_.getIntWidth(ctx_.IntTy))) return other();
    return std::string("{\"e\":\"") + (u->isIncrementOp() ? "sub" : "add") + "\",\"a\":" + var +
           ",\"b\":{\"e\":\"lit\",\"k\":" + num(ptrObj(xt) ? esize(xt) : 1) + "}}";
  }
  /// Writes to `out` the updates that run before `e` (`movableUpdates`), marked as moved in `m`;
  /// whether there are any. None if `e` has a write that cannot be moved: it is refused later.
  bool moveUpdates(const Expr* e, bool value, MovedScope& m, std::vector<std::string>& out) {
    if (!e || !effects(e).writes) return false;
    auto us = movableUpdates(e, value, [&](const VarDecl* v) { return tracked(v).has_value(); }, moved_);
    if (!us) return false;
    std::set<std::size_t> lost;
    for (const Update& u : *us) {
      const Expr* t = updateTarget(u.e);
      if (u.known) out.push_back(effect(u.e, 0));
      else if (std::size_t x = *targetOf(t->IgnoreParenImpCasts()); lost.insert(x).second)
        out.push_back(unknown(0, x, t->getType()));
      m.add(u);
    }
    return !us->empty();
  }
  void pure(const Expr* e, const char* what, bool callsOk = false) const {
    Effects f = effects(e);
    if (f.calls && !(callsOk && !f.opaque) && !(callsDone_ && !f.opaque)) throw Refused{std::string("a call in ") + what};
    if (f.writes) throw Refused{std::string("an assignment in ") + what};
  }

  /// A value that the generator describes by facts (`havocC`): `y >> k`, `y / c`,
  /// `y % c`, `y & m`, a read of a constant table. Not in the fragment yet: refused, so
  /// that the source is never less precise than the certificate's program.
  static bool describedByFacts(const Expr* e) {
    const Expr* x = e->IgnoreParenImpCasts();
    if (const auto* b = dyn_cast<BinaryOperator>(x)) {
      switch (b->getOpcode()) {
        case BO_Shr: case BO_Div: case BO_Rem: case BO_And: return true;
        default: return false;
      }
    }
    if (const auto* as = dyn_cast<ArraySubscriptExpr>(x)) {
      // an array variable of const elements (whose initialiser gives a range)
      const auto* d = dyn_cast<DeclRefExpr>(as->getBase()->IgnoreParenImpCasts());
      const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
      if (!v) return false;
      const ArrayType* at = v->getType()->getAsArrayTypeUnsafe();
      return at && at->getElementType().isConstQualified();
    }
    return false;
  }

  // -- expressions ---------------------------------------------------------------------

  std::optional<std::int64_t> constant(const Expr* e) const {
    if (!e || e->isValueDependent() || !e->getType()->isIntegralOrEnumerationType() ||
        e->isGLValue() || e->HasSideEffects(ctx_))
      return std::nullopt;
    Expr::EvalResult r;
    if (!e->EvaluateAsInt(r, ctx_)) return std::nullopt;
    const llvm::APSInt& v = r.Val.getInt();
    if (v.isSigned() ? v.getSignificantBits() > 64 : v.getActiveBits() > 63) return std::nullopt;
    return v.isSigned() ? v.getSExtValue() : static_cast<std::int64_t>(v.getZExtValue());
  }

  static std::string other() { return "{\"e\":\"other\"}"; }

  /// The value of `e` as an integer of ℤ, exactly, or `other`.
  /// The variable of a field `p->f` (`Inputs::fields`).
  std::optional<std::size_t> fieldVar(const Expr* e) const {
    const auto k = fieldKey(e);
    if (!k || !in_.fields || fixed_.count(*k) == 0) return std::nullopt;
    auto it = in_.fields->find(*k);
    return it == in_.fields->end() ? std::nullopt : std::optional<std::size_t>(it->second);
  }
  using FieldKey = std::pair<const ParmVarDecl*, const FieldDecl*>;
  static std::optional<FieldKey> fieldKey(const Expr* e) {
    const auto* me = dyn_cast<MemberExpr>(e->IgnoreParenImpCasts());
    if (!me) return std::nullopt;
    const auto* f = dyn_cast<FieldDecl>(me->getMemberDecl());
    const Expr* base = me->getBase()->IgnoreParenImpCasts();
    if (!me->isArrow()) {  // `(*p).f`
      const auto* u = dyn_cast<UnaryOperator>(base);
      if (!u || u->getOpcode() != UO_Deref) return std::nullopt;
      base = u->getSubExpr()->IgnoreParenImpCasts();
    }
    const auto* d = dyn_cast<DeclRefExpr>(base);
    const auto* p = d ? dyn_cast<ParmVarDecl>(d->getDecl()) : nullptr;
    if (!f || !p || f->isBitField() || !f->getType()->isIntegerType() || f->getType()->isBooleanType() ||
        f->getType()->isEnumeralType() || f->getType().isVolatileQualified())
      return std::nullopt;
    return FieldKey{p, f};
  }
  /// The fields that `def` reads, but neither writes nor takes the address of, through parameters that it does
  /// not change.
  std::set<FieldKey> fixed_;
  void findFixedFields(const FunctionDecl* def) {
    struct V : RecursiveASTVisitor<V> {
      std::set<FieldKey> read, written;
      std::set<const ParmVarDecl*> moved;
      void lhs(const Expr* e) {
        if (auto k = fieldKey(e)) written.insert(*k);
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
        if (auto k = fieldKey(m)) read.insert(*k);
        return true;
      }
    } v;
    v.TraverseStmt(def->getBody());
    for (const FieldKey& k : v.read)
      if (!v.written.count(k) && !v.moved.count(k.first)) fixed_.insert(k);
  }

  std::string exp(const Expr* e) const {
    if (std::optional<std::int64_t> k = constant(e)) return "{\"e\":\"lit\",\"k\":" + num(*k) + "}";
    e = e->IgnoreParens();
    if (const auto* ce = dyn_cast<ImplicitCastExpr>(e)) {
      CastKind k = ce->getCastKind();
      if (k == CK_LValueToRValue || k == CK_NoOp) return exp(ce->getSubExpr());
      if (k == CK_IntegralCast && preserves(ce->getSubExpr()->getType(), ce->getType()))
        return exp(ce->getSubExpr());
      return other();
    }
    if (std::optional<std::string> m = movedValue(e)) return *m;
    if (const auto* d = dyn_cast<DeclRefExpr>(e)) {
      if (const auto* v = dyn_cast<VarDecl>(d->getDecl()))
        if (std::optional<std::size_t> x = tracked(v)) return "{\"e\":\"var\",\"x\":" + unum(*x) + "}";
      return other();
    }
    if (std::optional<std::size_t> x = fieldVar(e)) return "{\"e\":\"var\",\"x\":" + unum(*x) + "}";
    // Pointers, as addresses: `p + k`, `k + p`, `p - k` move by k elements; `p - q` counts the
    // elements between, a difference of addresses only for elements of one byte.
    if (const auto* b = dyn_cast<BinaryOperator>(e); b && (b->getOpcode() == BO_Add || b->getOpcode() == BO_Sub)) {
      const QualType lt = b->getLHS()->getType(), rt = b->getRHS()->getType();
      const bool sub = b->getOpcode() == BO_Sub;
      if (ptrObj(lt) && ptrObj(rt)) {
        if (!sub || esize(lt) != 1 || esize(rt) != 1) return other();
        return "{\"e\":\"sub\",\"a\":" + exp(b->getLHS()) + ",\"b\":" + exp(b->getRHS()) + "}";
      }
      if (ptrObj(lt) || ptrObj(rt)) {
        if (sub && !ptrObj(lt)) return other();
        const Expr* pe = ptrObj(lt) ? b->getLHS() : b->getRHS();
        const Expr* ke = ptrObj(lt) ? b->getRHS() : b->getLHS();
        if (!(ke->getType()->isIntegerType() && !ke->getType()->isBooleanType())) return other();
        return std::string("{\"e\":\"") + (sub ? "sub" : "add") + "\",\"a\":" + exp(pe) +
               ",\"b\":{\"e\":\"mul\",\"a\":" + exp(ke) + ",\"b\":{\"e\":\"lit\",\"k\":" +
               num(esize(pe->getType())) + "}}}";
      }
    }
    // Arithmetic is exact in signed types only (unsigned arithmetic wraps).
    if (!signedNonBool(e->getType())) return other();
    if (const auto* u = dyn_cast<UnaryOperator>(e)) {
      if (u->getOpcode() == UO_Minus) return "{\"e\":\"neg\",\"a\":" + exp(u->getSubExpr()) + "}";
      if (u->getOpcode() == UO_Plus) return exp(u->getSubExpr());
      return other();
    }
    if (const auto* b = dyn_cast<BinaryOperator>(e)) {
      const char* op = nullptr;
      switch (b->getOpcode()) {
        case BO_Add: op = "add"; break;
        case BO_Sub: op = "sub"; break;
        case BO_Mul: op = "mul"; break;
        case BO_Shl: {
          // x << k in a signed type is x * 2^k (overflow is undefined behaviour)
          std::optional<std::int64_t> k = constant(b->getRHS());
          if (!k || *k < 0 || *k >= 62) return other();
          return "{\"e\":\"mul\",\"a\":" + exp(b->getLHS()) + ",\"b\":{\"e\":\"lit\",\"k\":" +
                 num(std::int64_t{1} << *k) + "}}";
        }
        default: return other();
      }
      return std::string("{\"e\":\"") + op + "\",\"a\":" + exp(b->getLHS()) + ",\"b\":" +
             exp(b->getRHS()) + "}";
    }
    return other();
  }

  /// The value of `e` modulo 2^width, as an expression over ℤ whose value is congruent to
  /// it: sums, differences, products and negations are computed in ℤ, which is correct
  /// modulo 2^width as long as no intermediate result is truncated to fewer than `width`
  /// bits (an unsigned type narrower than `width`, or a conversion to one). Signed
  /// subexpressions are exact (no overflow) and their conversion to unsigned is the
  /// reduction. Used only for a store into an unsigned variable (`assignU`), which keeps
  /// the value only if it lies in the variable's range.
  std::string expMod(const Expr* e, unsigned width) const {
    if (std::optional<std::int64_t> k = constant(e)) return "{\"e\":\"lit\",\"k\":" + num(*k) + "}";
    e = e->IgnoreParens();
    if (const auto* ce = dyn_cast<ImplicitCastExpr>(e)) {
      CastKind k = ce->getCastKind();
      QualType to = ce->getType(), from = ce->getSubExpr()->getType();
      if (k == CK_LValueToRValue || k == CK_NoOp) return expMod(ce->getSubExpr(), width);
      if (k == CK_IntegralCast && from->isIntegerType() && to->isIntegerType() && !from->isBooleanType() &&
          !to->isBooleanType() &&
          (preserves(from, to) || (to->isUnsignedIntegerType() && ctx_.getIntWidth(to) >= width)))
        return expMod(ce->getSubExpr(), width);
      return other();
    }
    if (std::optional<std::string> m = movedValue(e)) return *m;
    if (const auto* d = dyn_cast<DeclRefExpr>(e)) {
      if (const auto* v = dyn_cast<VarDecl>(d->getDecl()))
        if (std::optional<std::size_t> x = tracked(v)) return "{\"e\":\"var\",\"x\":" + unum(*x) + "}";
      return other();
    }
    if (std::optional<std::size_t> x = fieldVar(e)) return "{\"e\":\"var\",\"x\":" + unum(*x) + "}";
    QualType t = e->getType();
    if (!t->isIntegerType() || t->isBooleanType() || t->isEnumeralType()) return other();
    if (t->isUnsignedIntegerType() && ctx_.getIntWidth(t) < width) return other();
    if (const auto* u = dyn_cast<UnaryOperator>(e)) {
      if (u->getOpcode() == UO_Minus) return "{\"e\":\"neg\",\"a\":" + expMod(u->getSubExpr(), width) + "}";
      if (u->getOpcode() == UO_Plus) return expMod(u->getSubExpr(), width);
      return other();
    }
    if (const auto* b = dyn_cast<BinaryOperator>(e)) {
      if (b->getOpcode() == BO_Shl) {
        // x << k is x * 2^k modulo the width of its type (k below that width, else undefined)
        std::optional<std::int64_t> k = constant(b->getRHS());
        if (!k || *k < 0 || *k >= 62 || *k >= static_cast<std::int64_t>(ctx_.getIntWidth(t))) return other();
        return "{\"e\":\"mul\",\"a\":" + expMod(b->getLHS(), width) + ",\"b\":{\"e\":\"lit\",\"k\":" +
               num(std::int64_t{1} << *k) + "}}";
      }
      const char* op = b->getOpcode() == BO_Add ? "add" : b->getOpcode() == BO_Sub ? "sub" : b->getOpcode() == BO_Mul ? "mul" : nullptr;
      if (!op) return other();
      return std::string("{\"e\":\"") + op + "\",\"a\":" + expMod(b->getLHS(), width) + ",\"b\":" +
             expMod(b->getRHS(), width) + "}";
    }
    return other();
  }

  /// A test, as the truth of a comparison, its negation, or `other`.
  std::string cond(const Expr* e) const {
    e = e->IgnoreParenImpCasts();
    if (const auto* u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_LNot)
      return "{\"c\":\"not\",\"a\":" + cond(u->getSubExpr()) + "}";
    if (const auto* b = dyn_cast<BinaryOperator>(e)) {
      const char* op = nullptr;
      switch (b->getOpcode()) {
        case BO_LT: op = "<"; break;
        case BO_LE: op = "<="; break;
        case BO_GT: op = ">"; break;
        case BO_GE: op = ">="; break;
        default: break;
      }
      if (op)
        return std::string("{\"c\":\"cmp\",\"op\":\"") + op + "\",\"a\":" + exp(b->getLHS()) +
               ",\"b\":" + exp(b->getRHS()) + "}";
    }
    return "{\"c\":\"other\"}";
  }

  /// Lean `MExp.affine` on an expression as written (its JSON): whether it is affine, and
  /// whether it mentions a variable (a product is affine if a factor does not).
  static std::optional<bool> affineVars(const llvm::json::Value& v) {
    const llvm::json::Object* o = v.getAsObject();
    std::optional<llvm::StringRef> e = o ? o->getString("e") : std::nullopt;
    if (!e) return std::nullopt;
    auto side = [&](llvm::StringRef k) -> std::optional<bool> {
      const llvm::json::Value* x = o->get(k);
      return x ? affineVars(*x) : std::nullopt;
    };
    if (*e == "var") return true;
    if (*e == "lit") return false;
    if (*e == "neg") return side("a");
    if (*e == "add" || *e == "sub" || *e == "mul") {
      std::optional<bool> a = side("a"), b = side("b");
      if (!a || !b) return std::nullopt;
      if (*e == "mul" && *a && *b) return std::nullopt;
      return *a || *b;
    }
    return std::nullopt;  // other
  }
  static bool affine(const std::string& json) {
    llvm::Expected<llvm::json::Value> v = llvm::json::parse(json);
    if (!v) {
      llvm::consumeError(v.takeError());
      return false;
    }
    return affineVars(*v).has_value();
  }

  /// Lean `MCond.test` gives a test: a comparison of affine sides, or its negation.
  static bool exactTest(const std::string& json) {
    llvm::Expected<llvm::json::Value> v = llvm::json::parse(json);
    if (!v) {
      llvm::consumeError(v.takeError());
      return false;
    }
    const llvm::json::Object* o = v->getAsObject();
    while (o && o->getString("c") == std::optional<llvm::StringRef>("not")) o = o->getObject("a");
    if (!o || o->getString("c") != std::optional<llvm::StringRef>("cmp")) return false;
    const llvm::json::Value *a = o->get("a"), *b = o->get("b");
    return a && b && affineVars(*a) && affineVars(*b);
  }

  /// The test of a conditional: `a && b` and `a == b` (as `a <= b && a >= b`) are
  /// conjunctions (Lean `MCond.and`), `a != b` and an integer `v` tested as a boolean are
  /// `!(a == b)` and `!(v == 0)`, `a || b` a disjunction (Lean `MCond.or`), `!e` the
  /// negation of the test of `e`, all lowered to nested tests (Lean `lowerCond`); anything
  /// else as `cond`. An equality with a side the fragment does not give exactly is one
  /// unknown test (`other`, one choice), not two unknown comparisons.
  std::string ifCond(const Expr* e) const {
    auto eq = [&](const std::string& l, const std::string& r) -> std::string {
      if (!affine(l) || !affine(r)) return "{\"c\":\"other\"}";
      return "{\"c\":\"and\",\"a\":{\"c\":\"cmp\",\"op\":\"<=\",\"a\":" + l + ",\"b\":" + r +
             "},\"b\":{\"c\":\"cmp\",\"op\":\">=\",\"a\":" + l + ",\"b\":" + r + "}}";
    };
    const Expr* x = e->IgnoreParenImpCasts();
    // An integer as a test (`if (v)`): `!(v == 0)`.
    if (integerTest(x)) return "{\"c\":\"not\",\"a\":" + eq(exp(x), "{\"e\":\"lit\",\"k\":0}") + "}";
    if (const auto* b = dyn_cast<BinaryOperator>(x)) {
      // `a != b`: `!(a == b)`.
      if (b->getOpcode() == BO_NE)
        return "{\"c\":\"not\",\"a\":" + eq(exp(b->getLHS()), exp(b->getRHS())) + "}";
      if (b->getOpcode() == BO_LAnd)
        return "{\"c\":\"and\",\"a\":" + ifCond(b->getLHS()) + ",\"b\":" + ifCond(b->getRHS()) + "}";
      if (b->getOpcode() == BO_LOr)
        return "{\"c\":\"or\",\"a\":" + ifCond(b->getLHS()) + ",\"b\":" + ifCond(b->getRHS()) + "}";
      if (b->getOpcode() == BO_EQ) return eq(exp(b->getLHS()), exp(b->getRHS()));
    }
    if (const auto* u = dyn_cast<UnaryOperator>(x); u && u->getOpcode() == UO_LNot)
      return "{\"c\":\"not\",\"a\":" + ifCond(u->getSubExpr()) + "}";
    return cond(e);
  }

  /// A loop test as a conjunction (`&&`); a constant conjunct is dropped if true and is
  /// `1 <= 0` if false.
  void conjuncts(const Expr* e, std::vector<std::string>& out) const {
    if (std::optional<std::int64_t> k = constant(e)) {
      if (*k == 0)
        out.push_back("{\"c\":\"cmp\",\"op\":\"<=\",\"a\":{\"e\":\"lit\",\"k\":1},\"b\":{\"e\":\"lit\",\"k\":0}}");
      return;
    }
    const Expr* x = e->IgnoreParenImpCasts();
    if (const auto* b = dyn_cast<BinaryOperator>(x); b && b->getOpcode() == BO_LAnd) {
      conjuncts(b->getLHS(), out);
      conjuncts(b->getRHS(), out);
      return;
    }
    out.push_back(cond(e));
  }

  // -- statements ----------------------------------------------------------------------

  static std::string skip() { return "{\"s\":\"skip\"}"; }
  static std::string cost(std::uint64_t w) { return "{\"s\":\"cost\",\"w\":" + unum(w) + "}"; }
  static std::string assign(std::uint64_t w, std::size_t x, const std::string& e) {
    return "{\"s\":\"assign\",\"w\":" + unum(w) + ",\"x\":" + unum(x) + ",\"e\":" + e + "}";
  }
  /// `x = p[e]` with `p` a parameter pointing to `const` integers (`constElement`): the array is
  /// numbered by the parameter's position.
  std::optional<std::string> readStore(std::uint64_t w, std::size_t x, QualType xt, const Expr* rhs) const {
    auto r = constElement(rhs, xt, ctx_);
    if (!r) return std::nullopt;
    return "{\"s\":\"read\",\"w\":" + unum(w) + ",\"x\":" + unum(x) + ",\"a\":" +
           unum(r->first->getFunctionScopeIndex()) + ",\"e\":" + exp(r->second) + "}";
  }
  /// `x = c ? a : b` into a signed variable `x`, with `c` a comparison and no write or call:
  /// `if (c) x = a; else x = b;`, the test of weight 0 and each store of the whole
  /// expression's weight `w`. Conversions above the operator must keep every value.
  /// No value: not of this form (the caller exports the store as usual).
  std::optional<std::string> condStore(std::uint64_t w, std::size_t x, QualType xt, const Expr* e) const {
    if (uwidth(xt) || !signedNonBool(xt) || narrowRange(xt, ctx_)) return std::nullopt;
    const Expr* y = e->IgnoreParens();
    while (const auto* ce = dyn_cast<ImplicitCastExpr>(y)) {
      CastKind k = ce->getCastKind();
      if (!(k == CK_LValueToRValue || k == CK_NoOp ||
            (k == CK_IntegralCast && preserves(ce->getSubExpr()->getType(), ce->getType()))))
        return std::nullopt;
      y = ce->getSubExpr()->IgnoreParens();
    }
    const auto* co = dyn_cast<ConditionalOperator>(y);
    if (!co || !preserves(co->getType(), xt)) return std::nullopt;
    Effects f = effects(co);
    if (f.calls || f.writes || f.opaque) return std::nullopt;
    std::string c = cond(co->getCond());
    const std::string a = exp(co->getTrueExpr()), b = exp(co->getFalseExpr());
    if (c.find("\"other\"") != std::string::npos || !affine(a) || !affine(b)) return std::nullopt;  // any value
    return "{\"s\":\"if\",\"w\":0,\"c\":" + c + ",\"a\":" + assign(w, x, a) + ",\"b\":" + assign(w, x, b) + "}";
  }

  /// `x = y OP c` for OP in `/`, `>>`, `%`, `&` and a constant `c` (Lean `divStore`): a
  /// value described by facts. No value: not of a form the fragment models exactly, the
  /// caller refuses. The conditions are checked here, on the C types:
  /// - `c >= 0`; a divisor is positive; a shift count is below 62 (it becomes a quotient);
  /// - the result of the operation, of type `rt`, is stored into `x` without change of
  ///   value (`preserves(rt, xt)`): the facts are about the result, not about a converted
  ///   value;
  /// - the operand `y` is a value the fragment gives exactly (`exp`), else `x` is unknown.
  /// The facts of `div` and `rem` are stated for `y >= 0` only, so conversions of a negative `y`
  /// to an unsigned computation type do not matter; `sdiv` and `srem`, whose facts are for every `y`,
  /// are for a signed computation (`signedDivision`).
  std::optional<std::string> divStore(std::uint64_t w, std::size_t x, QualType xt, const Expr* y,
                                      BinaryOperatorKind op, const Expr* rhs, QualType rt) const {
    std::optional<std::int64_t> c = constant(rhs);
    if (op == BO_And && !c) {  // the mask may be on the left
      std::swap(y, rhs);
      c = constant(rhs);
    }
    if (!c || *c < 0 || !(preserves(rt, xt) || resultFits(op, y, *c, xt, ctx_))) {
      // (into a narrow type otherwise: some value of the type)
      if (narrowRange(xt, ctx_)) return assignN(w, x, xt, other());
      return std::nullopt;
    }
    const char* name = nullptr;
    std::int64_t k = *c;
    switch (op) {
      case BO_Div: name = "div"; if (k < 1) return std::nullopt; break;
      case BO_Rem: name = "rem"; if (k < 1) return std::nullopt; break;
      case BO_Shr: name = "div"; if (k >= 62) return std::nullopt; k = std::int64_t{1} << k; break;
      case BO_And: name = "and"; break;
      default: return std::nullopt;
    }
    if (signedDivision(op, rt, xt, ctx_)) name = op == BO_Div ? "sdiv" : "srem";
    std::string ys = exp(y);
    if (ys.find("\"other\"") != std::string::npos)
      return narrowRange(xt, ctx_) ? assignN(w, x, xt, other()) : assign(w, x, other());
    std::string s = std::string("{\"s\":\"div\",\"w\":") + unum(w) + ",\"x\":" + unum(x) + ",\"op\":\"" +
                    name + "\",\"y\":" + ys + ",\"c\":" + num(k);
    if (ys.find("{\"e\":\"var\",\"x\":" + unum(x) + "}") != std::string::npos) {
      // y mentions x: its old value goes to a scratch variable first.
      auto sc = in_.scratch.find(y);
      if (sc == in_.scratch.end()) throw Refused{"a division of a variable by a constant, stored in itself, without a scratch variable"};
      std::size_t t = sc->second;
      for (const auto& [v, i] : *in_.vars)
        if (i == t) throw Refused{"internal: a scratch variable that is a variable of the source"};
      if (t < 2) throw Refused{"internal: a scratch variable that is reserved"};
      s += ",\"old\":" + unum(t);
    }
    return s + "}";
  }
  /// The operation and operands if `e` is `y OP c` with OP in `/`, `>>`, `%`, `&`.
  const BinaryOperator* divisionLike(const Expr* e) const {
    if (constant(e)) return nullptr;  // a constant expression is its value
    const auto* b = dyn_cast<BinaryOperator>(e->IgnoreParenImpCasts());
    if (!b) return nullptr;
    switch (b->getOpcode()) {
      case BO_Shr: case BO_Div: case BO_Rem: case BO_And: return b;
      default: return nullptr;
    }
  }
  /// A store into an unsigned variable of `width` bits (Lean `assignU`).
  static std::string assignU(std::uint64_t w, std::size_t x, unsigned width, const std::string& e) {
    return "{\"s\":\"assignU\",\"w\":" + unum(w) + ",\"x\":" + unum(x) + ",\"hi\":" + num(uhi(width)) +
           ",\"e\":" + e + "}";
  }
  /// A store into a variable of a type narrower than `int` (Lean `StoreTy.within`): `e` is congruent to the value
  /// modulo 2^width (`expMod`), which the conversion to the type keeps when it lies within its limits.
  std::string assignN(std::uint64_t w, std::size_t x, QualType xt, const std::string& e) const {
    const auto r = narrowRange(xt, ctx_);
    return "{\"s\":\"assignU\",\"w\":" + unum(w) + ",\"x\":" + unum(x) + ",\"lo\":" + num(r->first) + ",\"hi\":" +
           num(r->second) + ",\"e\":" + e + "}";
  }
  /// `x = ?`: a value that the fragment does not describe (a shift by a variable, a division whose result is
  /// converted), any value of the variable's type.
  std::string unknown(std::uint64_t w, std::size_t x, QualType xt) const {
    return narrowRange(xt, ctx_) ? assignN(w, x, xt, other()) : assign(w, x, other());
  }
  static std::string seq(const std::vector<std::string>& ss) {
    std::string s = "{\"s\":\"seq\",\"ss\":[";
    for (std::size_t i = 0; i < ss.size(); ++i) s += (i ? "," : "") + ss[i];
    return s + "]}";
  }

  std::string ret(const ReturnStmt* rs) {
    const Expr* v = rs->getRetValue();
    std::string c = cost((v ? in_.costOf(v) : 0) + in_.ret);
    if (!v) return c;
    std::vector<std::string> ups;
    MovedScope moved(moved_);
    if (moveUpdates(v, true, moved, ups)) {
      ups.push_back(ret(rs));
      return seq(ups);
    }
    Effects f = effects(v);
    if (f.calls && !f.opaque && !f.writes) {  // the calls first, then the return
      std::vector<std::string> ss;
      callStmts(v, ss);
      ss.push_back(c);
      return seq(ss);
    }
    pure(v, "a return value");
    return c;
  }

  static std::vector<const Stmt*> flatten(const Stmt* s) {
    if (!s) return {};
    if (const auto* cs = dyn_cast<CompoundStmt>(s)) return {cs->body_begin(), cs->body_end()};
    return {s};
  }

  // -- statements with jumps (Lean `MiniC.JStmt`) -------------------------------------
  //
  // `break`, `continue`, `return` and `switch` are written as they are in C: their
  // meaning is given in Lean (`MiniC.JExec`), and their elimination with flag variables
  // is done by the checker (`MiniC.elim`, proved: `MiniC.validatedJ_sound`). The exporter
  // only names the flag variables of the certificate (found by name: `?break<d>`,
  // `?continue<d>` for a loop at nesting depth `d`, `?case<s>` for a `switch` at
  // `switch` nesting depth `s`, `?return`); the checker refuses flags that are variables
  // of the source or that are not fresh along a nesting path.

  std::size_t loopDepth_ = 0, switchDepth_ = 0;

  std::optional<std::size_t> optFlag(const std::string& name) const {
    std::optional<std::size_t> f = in_.flag ? in_.flag(name) : std::nullopt;
    if (!f) return std::nullopt;
    for (const auto& [v, i] : *in_.vars)
      if (i == *f) throw Refused{"internal: a flag variable that is a variable of the source"};
    return f;
  }

  static std::string jbasic(const std::string& s) { return "{\"j\":\"basic\",\"s\":" + s + "}"; }
  static std::string jseq(const std::vector<std::string>& js) {
    std::string s = "{\"j\":\"seq\",\"js\":[";
    for (std::size_t i = 0; i < js.size(); ++i) s += (i ? "," : "") + js[i];
    return s + "]}";
  }

  std::string jlist(const Stmt* s) {
    UnmovedScope unmoved(moved_);
    std::vector<std::string> js;
    for (const Stmt* c : flatten(s)) js.push_back(jstmt(c));
    return jseq(js);
  }

  /// A `switch`: the cost of the test and the case groups (the statements from one label
  /// to the next); statements before the first label are not reachable. Labels inside
  /// nested statements are refused.
  std::string switchStmt(const SwitchStmt* ss) {
    if (ss->getInit() || ss->getConditionVariable())
      throw Refused{"switch with an initialiser or a condition variable"};
    pure(ss->getCond(), "a test");
    const auto* body = dyn_cast<CompoundStmt>(ss->getBody());
    if (!body) throw Refused{"switch without a block"};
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
        if (cs.nested) throw Refused{"a case label inside a nested statement"};
      }
    std::optional<std::size_t> sc = optFlag("?case" + std::to_string(switchDepth_));
    if (!sc) throw Refused{"a switch without its variable in the certificate (?case" +
                           std::to_string(switchDepth_) + ")"};
    ++switchDepth_;
    std::string gs;
    try {
      for (std::size_t i = 0; i < groups.size(); ++i) {
        std::vector<std::string> js;
        for (const Stmt* st : groups[i]) js.push_back(jstmt(st));
        gs += (i ? "," : "") + jseq(js);
      }
    } catch (...) {
      --switchDepth_;
      throw;
    }
    --switchDepth_;
    return "{\"j\":\"switch\",\"w\":" + unum(in_.costOf(ss->getCond()) + in_.branch) + ",\"sc\":" +
           unum(*sc) + ",\"groups\":[" + gs + "]}";
  }

  /// A `while` or `for` loop: `init; while (test) { body; inc }`, with the flags of its
  /// jumps if the certificate has them. A loop without a test is `while` with no conjunct.
  std::string loop(const Stmt* init, const Expr* test, const Expr* inc, const Stmt* body) {
    if (in_.splitTests)
      if (std::optional<IncTest> t = postfixLoopTest(test, body, ctx_)) {
        // `while (v-- > e) b`: `while (v > e) { v = v - 1; b } v = v - 1` (`postfixLoopTest`).
        std::optional<std::size_t> x = tracked(t->v);
        const std::string oth = exp(t->other);
        if (!x || !affine(oth)) throw Refused{"an assignment in a loop test"};
        const std::string var = "{\"e\":\"var\",\"x\":" + unum(*x) + "}";
        const std::string upd = jbasic("{\"s\":\"assign\",\"w\":0,\"x\":" + unum(*x) + ",\"e\":{\"e\":\"" +
                                       (t->d > 0 ? "add" : "sub") + "\",\"a\":" + var +
                                       ",\"b\":{\"e\":\"lit\",\"k\":1}}}");
        const char* op = t->op == BO_LT ? "<" : t->op == BO_LE ? "<=" : t->op == BO_GT ? ">" : ">=";
        const std::string c = std::string("{\"c\":\"cmp\",\"op\":\"") + op + "\",\"a\":" + (t->left ? var : oth) +
                              ",\"b\":" + (t->left ? oth : var) + "}";
        std::string u = inc ? effect(inc, in_.costOf(inc)) : std::string();
        ++loopDepth_;
        std::string bd;
        try {
          bd = jlist(body);
        } catch (...) {
          --loopDepth_;
          throw;
        }
        --loopDepth_;
        std::string l = "{\"j\":\"loop\",\"w\":" + unum(in_.costOf(test) + in_.branch) + ",\"cs\":[" + c +
                        "],\"body\":" + jseq({upd, bd});
        if (inc) l += ",\"inc\":" + u;
        l += "}";
        std::vector<std::string> out;
        if (init) out.push_back(jbasic(stmt(init)));
        out.push_back(l);
        out.push_back(upd);
        return jseq(out);
      }
    if (test) {
      Effects f = effects(test);
      if (!in_.splitTests || f.opaque) pure(test, "a loop test");
    }
    std::string d = std::to_string(loopDepth_);
    std::optional<std::size_t> fb = optFlag("?break" + d), fc = optFlag("?continue" + d);
    std::string u = inc ? effect(inc, in_.costOf(inc)) : std::string();
    ++loopDepth_;
    std::string bd;
    try {
      bd = jlist(body);
    } catch (...) {
      --loopDepth_;
      throw;
    }
    --loopDepth_;
    SplitTest sp;
    if (in_.splitTests && test && !constant(test))
      sp = splitTest(test, [&](const Expr* e) { return !effects(e).calls && affine(exp(e)); },
                     [&](const Expr* e) { return effects(e).calls || effects(e).writes; });
    if (!sp.nested.empty()) {
      if (!fb) throw Refused{"a loop test split in the body and no break flag"};
      for (std::size_t k = sp.nested.size(); k-- > 0;) bd = nestedTest(sp.nested[k], bd);
    }
    std::string lt = loopTest(test, sp.nested.empty() ? nullptr : &sp);
    std::string l = "{\"j\":\"loop\"," + lt + ",\"body\":" + bd;
    if (inc) l += ",\"inc\":" + u;
    if (fb) l += ",\"fb\":" + unum(*fb);
    if (fc) l += ",\"fc\":" + unum(*fc);
    l += "}";
    if (!init) return l;
    return jseq({jbasic(stmt(init)), l});
  }

  /// `calls of e; if (e) a else break`, of weight 0.
  std::string nestedTest(const Expr* e, const std::string& a) {
    std::vector<std::string> js;
    std::vector<std::string> ups;
    MovedScope moved(moved_);
    moveUpdates(e, true, moved, ups);
    for (const std::string& u : ups) js.push_back(jbasic(u));
    pure(e, "a loop test", true);
    if (effects(e).calls) {
      if (!alwaysRun(e)) throw Refused{"a call in a loop test that C may skip"};
      std::vector<std::string> ss;
      callStmts(e, ss);
      for (const std::string& c : ss) js.push_back(jbasic(c));
    }
    const bool saved = callsDone_;
    callsDone_ = true;
    std::string c;
    try {
      c = ifCond(e);
    } catch (...) {
      callsDone_ = saved;
      throw;
    }
    callsDone_ = saved;
    js.push_back("{\"j\":\"if\",\"w\":0,\"c\":" + c + ",\"a\":" + a + ",\"b\":{\"j\":\"break\",\"w\":0}}");
    return js.size() == 1 ? js[0] : jseq(js);
  }

  /// No call of `e` is behind `&&`, `||` or `?:`.
  static bool alwaysRun(const Expr* e) {
    struct V : RecursiveASTVisitor<V> {
      bool ok = true;
      int under = 0;
      bool TraverseBinaryOperator(BinaryOperator* b) {
        const bool sc = b->isLogicalOp();
        under += sc;
        RecursiveASTVisitor::TraverseBinaryOperator(b);
        under -= sc;
        return true;
      }
      bool TraverseConditionalOperator(ConditionalOperator* c) {
        ++under;
        RecursiveASTVisitor::TraverseConditionalOperator(c);
        --under;
        return true;
      }
      bool VisitCallExpr(CallExpr*) { ok = ok && under == 0; return true; }
    } v;
    v.TraverseStmt(const_cast<Expr*>(e));
    return v.ok;
  }

  /// `if (e) yes else no` in C's order of evaluation (graph certificates, `Inputs::forGraph`): the
  /// calls of `b` in `a && b` and `a || b` run only where C reaches it. The first test has the weight
  /// of the whole, as `lowerCond` weighs it; at most 8 tests, since the branches are written again.
  std::string inOrder(const Expr* e, const std::string& yes, const std::string& no, std::uint64_t w, int& tests) {
    const Expr* r = e->IgnoreParenImpCasts();
    if (effects(r).calls) {
      if (const auto* u = dyn_cast<UnaryOperator>(r); u && u->getOpcode() == UO_LNot)
        return inOrder(u->getSubExpr(), no, yes, w, tests);
      if (const auto* b = dyn_cast<BinaryOperator>(r); b && b->isLogicalOp()) {
        const std::string rest = inOrder(b->getRHS(), yes, no, 0, tests);
        return b->getOpcode() == BO_LAnd ? inOrder(b->getLHS(), rest, no, w, tests) : inOrder(b->getLHS(), yes, rest, w, tests);
      }
    }
    if (++tests > 8) throw Refused{"a test with more than 8 parts around its calls"};
    if (!alwaysRun(r)) throw Refused{"a call in a part of a test that C may skip"};
    std::vector<std::string> ss, js;
    callStmts(r, ss);
    for (const std::string& c : ss) js.push_back(jbasic(c));
    const bool saved = callsDone_;
    callsDone_ = true;
    std::string c;
    try {
      pure(r, "a test");
      c = ifCond(r);
    } catch (...) {
      callsDone_ = saved;
      throw;
    }
    callsDone_ = saved;
    js.push_back("{\"j\":\"if\",\"w\":" + unum(w) + ",\"c\":" + c + ",\"a\":" + yes + ",\"b\":" + no + "}");
    return js.size() == 1 ? js[0] : jseq(js);
  }

  void checkIf(const IfStmt* is) const {
    if (is->getInit() || is->getConditionVariable() || is->isConsteval() || is->isConstexpr())
      throw Refused{"if with an initialiser, a condition variable or constexpr"};
    pure(is->getCond(), "a test");
  }

  /// A statement, with jumps.
  std::string jstmt(const Stmt* st) {
    if (isa<CompoundStmt>(st)) return jlist(st);
    if (isa<BreakStmt>(st)) return "{\"j\":\"break\",\"w\":" + unum(in_.branch) + "}";
    if (isa<ContinueStmt>(st)) return "{\"j\":\"continue\",\"w\":" + unum(in_.branch) + "}";
    if (const auto* rs = dyn_cast<ReturnStmt>(st)) return "{\"j\":\"return\",\"s\":" + ret(rs) + "}";
    if (const auto* is = dyn_cast<IfStmt>(st);
        is && !is->getInit() && !is->getConditionVariable() && !is->isConsteval() && !is->isConstexpr()) {
      // `if (v++ > e) a else b`: `v = v + 1; if (v - 1 > e) a else b` (`movableUpdates`)
      std::vector<std::string> ups;
      MovedScope moved(moved_);
      if (moveUpdates(is->getCond(), true, moved, ups)) {
        std::vector<std::string> js;
        for (const std::string& u : ups) js.push_back(jbasic(u));
        js.push_back(jstmt(st));
        return jseq(js);
      }
    }
    if (const auto* is = dyn_cast<IfStmt>(st); is && !callsDone_ && guardedCalls(is)) {
      // `if (a && b) s`, the calls of `b` run only when `a` holds: `if (a) { calls of b;
      // if (b) s }`, the second test of weight 0 (as `lowerCond` weighs the second test of `&&`).
      const BinaryOperator* bo = guardedCalls(is);
      if (is->isConsteval() || is->isConstexpr()) throw Refused{"if with constexpr"};
      if (effects(is->getCond()).writes) throw Refused{"an assignment in a test"};
      if (effects(bo->getRHS()).opaque) throw Refused{"a call"};
      pure(bo->getLHS(), "a test");
      const std::string outer = ifCond(bo->getLHS());
      std::vector<std::string> ss;
      callStmts(bo->getRHS(), ss);
      std::vector<std::string> js;
      for (const std::string& c : ss) js.push_back(jbasic(c));
      callsDone_ = true;
      std::string inner;
      try {
        inner = ifCond(bo->getRHS());
      } catch (...) {
        callsDone_ = false;
        throw;
      }
      callsDone_ = false;
      js.push_back("{\"j\":\"if\",\"w\":0,\"c\":" + inner + ",\"a\":" + jlist(is->getThen()) + ",\"b\":" +
                   jlist(nullptr) + "}");
      return "{\"j\":\"if\",\"w\":" + unum(in_.costOf(is->getCond()) + in_.branch) + ",\"c\":" + outer +
             ",\"a\":" + jseq(js) + ",\"b\":" + jlist(nullptr) + "}";
    }
    if (const auto* is = dyn_cast<IfStmt>(st); is && in_.forGraph && !callsDone_ && !is->getInit() &&
        !is->getConditionVariable() && !is->isConsteval() && !is->isConstexpr()) {
      // a call that C may skip, in any test (`inOrder`); the other certificates keep the form above
      if (const Effects f = effects(is->getCond()); f.calls && !f.opaque && !f.writes && !alwaysRun(is->getCond())) {
        const std::string yes = jlist(is->getThen()), no = jlist(is->getElse());
        int tests = 0;
        graphOnly_ = true;
        return inOrder(is->getCond(), yes, no, in_.costOf(is->getCond()) + in_.branch, tests);
      }
    }
    if (const auto* is = dyn_cast<IfStmt>(st)) {
      // Calls in the test run before it: written before the conditional, if C always runs them
      // (not behind `&&`, `||` or `?:`).
      std::vector<std::string> pre;
      if (Effects f = effects(is->getCond()); f.calls && !f.opaque && !f.writes && !callsDone_ && alwaysRun(is->getCond())) {
        std::vector<std::string> ss;
        callStmts(is->getCond(), ss);
        for (const std::string& c : ss) pre.push_back(jbasic(c));
      }
      std::string out;
      {
        const bool saved = callsDone_;
        if (!pre.empty()) callsDone_ = true;
        try {
          checkIf(is);
          out = ifCond(is->getCond());
        } catch (...) {
          callsDone_ = saved;
          throw;
        }
        callsDone_ = saved;
      }
      out = "{\"j\":\"if\",\"w\":" + unum(in_.costOf(is->getCond()) + in_.branch) + ",\"c\":" +
             out + ",\"a\":" + jlist(is->getThen()) + ",\"b\":" + jlist(is->getElse()) + "}";
      if (pre.empty()) return out;
      pre.push_back(out);
      return jseq(pre);
    }
    if (const auto* ws = dyn_cast<WhileStmt>(st)) {
      if (ws->getConditionVariable()) throw Refused{"condition variable"};
      return loop(nullptr, ws->getCond(), nullptr, ws->getBody());
    }
    if (const auto* fs = dyn_cast<ForStmt>(st)) {
      if (fs->getConditionVariable()) throw Refused{"condition variable"};
      // `for (init; ; ) { b; if (c) break; }` as `init; do { b } while (!c)` (`breakAtEndLoop`;
      // Lean `JStmt.doLoop`): the same executions, the test of the `if` paid as the loop's.
      if (std::optional<BreakAtEnd> be = breakAtEndLoop(fs, ctx_)) {
        pure(be->test, "a loop test");
        const std::string c = cond(be->test);
        if (c.find("\"other\"") != std::string::npos)
          throw Refused{"a loop test that is not a conjunction of comparisons of tracked values"};
        std::string d = std::to_string(loopDepth_);
        std::optional<std::size_t> fb = optFlag("?break" + d), fc = optFlag("?continue" + d);
        ++loopDepth_;
        std::vector<std::string> js;
        try {
          for (const Stmt* b : be->body)
            for (const Stmt* x : flatten(b)) js.push_back(jstmt(x));
        } catch (...) {
          --loopDepth_;
          throw;
        }
        --loopDepth_;
        std::string l = "{\"j\":\"do\",\"w\":" + unum(in_.costOf(be->test) + in_.branch) +
                        ",\"cs\":[{\"c\":\"not\",\"a\":" + c + "}],\"body\":" + jseq(js);
        if (fb) l += ",\"fb\":" + unum(*fb);
        if (fc) l += ",\"fc\":" + unum(*fc);
        l += "}";
        if (!fs->getInit()) return l;
        return jseq({jbasic(stmt(fs->getInit())), l});
      }
      return loop(fs->getInit(), fs->getCond(), fs->getInc(), fs->getBody());
    }
    if (const auto* dw = dyn_cast<DoStmt>(st)) {
      // `do { body } while (test)` (Lean `JStmt.doLoop`); the checker accepts it when the
      // body has no `break` or `continue` of its own, so the exporter refuses the others.
      struct OwnJump : RecursiveASTVisitor<OwnJump> {
        bool any = false;
        bool TraverseWhileStmt(WhileStmt*) { return true; }
        bool TraverseDoStmt(DoStmt*) { return true; }
        bool TraverseForStmt(ForStmt*) { return true; }
        bool TraverseSwitchStmt(SwitchStmt*) { return true; }
        bool VisitBreakStmt(BreakStmt*) { any = true; return true; }
        bool VisitContinueStmt(ContinueStmt*) { any = next = true; return true; }
        bool next = false;
      } oj;
      oj.TraverseStmt(const_cast<Stmt*>(dw->getBody()));
      if (oj.any && !in_.forGraph) throw Refused{"a do loop with a break or continue of its own"};
      graphOnly_ = graphOnly_ || oj.any;
      // A call in the test (certificates with potentials split such tests): `do b while (c)`
      // written as `b; while (c) b`, which is its meaning (Lean `JStmt.doLoop`, desugared the
      // same way) and the form of the generator (`certStmt`, a body without jumps).
      if (!oj.any && in_.splitTests && effects(dw->getCond()).calls && !effects(dw->getCond()).opaque)
        return jseq({jlist(dw->getBody()), loop(nullptr, dw->getCond(), nullptr, dw->getBody())});
      // `do { b } while (--v > e)`: `do { b; v = v - 1 } while (v > e)` (`movableUpdates`; weight 0, the
      // test's weight has it), for a body without a `continue` of its own, which would skip the update
      // (graph certificates only: the generator's form is another)
      std::vector<std::string> ups;
      std::string test;
      {
        MovedScope moved(moved_);
        if (in_.forGraph && !oj.next && effects(dw->getCond()).writes && moveUpdates(dw->getCond(), true, moved, ups)) graphOnly_ = true;
        pure(dw->getCond(), "a loop test");
        test = loopTest(dw->getCond());
      }
      std::string d = std::to_string(loopDepth_);
      std::optional<std::size_t> fb = optFlag("?break" + d), fc = optFlag("?continue" + d);
      ++loopDepth_;
      std::string bd;
      try {
        bd = jlist(dw->getBody());
      } catch (...) {
        --loopDepth_;
        throw;
      }
      --loopDepth_;
      if (!ups.empty()) {
        std::vector<std::string> js{bd};
        for (const std::string& u : ups) js.push_back(jbasic(u));
        bd = jseq(js);
      }
      std::string l = "{\"j\":\"do\"," + test + ",\"body\":" + bd;
      if (fb) l += ",\"fb\":" + unum(*fb);
      if (fc) l += ",\"fc\":" + unum(*fc);
      return l + "}";
    }
    if (const auto* sw = dyn_cast<SwitchStmt>(st)) return switchStmt(sw);
    if (const auto* as = dyn_cast<AttributedStmt>(st)) return jstmt(as->getSubStmt());
    if (const auto* ls = dyn_cast<LabelStmt>(st); inertLabel(ls)) return jstmt(ls->getSubStmt());
    return jbasic(stmt(st));
  }

  std::optional<std::size_t> targetOf(const Expr* t) const {
    if (const auto* d = dyn_cast<DeclRefExpr>(t->IgnoreParens()))
      if (const auto* v = dyn_cast<VarDecl>(d->getDecl())) return tracked(v);
    return std::nullopt;
  }

  /// An expression evaluated for its effect, of weight `w`.
  /// The calls of `e` that are not inside another call, in source order, each as a
  /// `call` statement (Lean `MStmt.call`) preceded by those of its arguments: the
  /// arguments are stored into the variables of the callee's tracked integer parameters,
  /// exactly (`exp`, or `expMod` for an unsigned parameter) or as unknown values.
  void callStmts(const Expr* e, std::vector<std::string>& out) const {
    struct OC : RecursiveASTVisitor<OC> {
      const Updates* moved = nullptr;
      std::vector<const CallExpr*> calls;
      bool TraverseBinaryOperator(BinaryOperator* b) {
        return moved->count(b) ? true : RecursiveASTVisitor::TraverseBinaryOperator(b);
      }
      bool TraverseCompoundAssignOperator(CompoundAssignOperator* b) {
        return moved->count(b) ? true : RecursiveASTVisitor::TraverseCompoundAssignOperator(b);
      }
      bool TraverseCallExpr(CallExpr* c) { calls.push_back(c); return true; }
      bool TraverseCXXMemberCallExpr(CXXMemberCallExpr* c) { calls.push_back(c); return true; }
      bool TraverseCXXOperatorCallExpr(CXXOperatorCallExpr* c) { calls.push_back(c); return true; }
      bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
      bool TraverseLambdaExpr(LambdaExpr*) { return true; }
    } oc;
    oc.moved = &moved_;
    oc.TraverseStmt(const_cast<Expr*>(e));
    for (const CallExpr* c : oc.calls) {
      const FunctionDecl* fd = c->getDirectCallee();
      if (!fd) throw Refused{"an indirect call"};
      if (isa<CXXMemberCallExpr>(c) || isa<CXXOperatorCallExpr>(c)) throw Refused{"a call of a member function"};
      std::optional<CalleeInfo> ci = in_.callee ? in_.callee(fd) : std::nullopt;
      if (!ci) throw Refused{"a call of a function without an entry in the certificate file"};
      if (!ci->plain) throw Refused{"a call of a function whose summary has more logical variables than parameters"};
      for (const Expr* a : c->arguments()) {
        Effects f = effects(a);
        if (f.writes) throw Refused{"an assignment in an argument"};
        if (f.opaque) throw Refused{"a call"};
        if (f.calls) callStmts(a, out);
      }
      std::string s = "{\"s\":\"call\",\"f\":" + unum(ci->index) + ",\"args\":[";
      bool first = true;
      // an argument `y / c` (`>>`, `%`, `&` by a constant) is first stored into a scratch variable
      // (Lean `divStore`), then passed: as C computes it before the call
      std::vector<std::string> before;
      // The arguments are stored one after the other (Lean `lower`): an argument must not read
      // a parameter stored before it (possible when the callee is the function itself).
      std::set<std::size_t> stored;
      for (const auto& [p, x] : ci->params) {
        unsigned i = p->getFunctionScopeIndex();
        if (i >= c->getNumArgs()) throw Refused{"a call with fewer arguments than parameters"};
        const Expr* a = c->getArg(i);
        for (std::size_t y : reads(a))
          if (stored.count(y)) throw Refused{"a call whose argument reads a parameter stored before it"};
        stored.insert(x);
        QualType pt = p->getType();
        s += first ? "" : ",";
        first = false;
        s += "{\"x\":" + unum(x);
        if (const auto nr = narrowRange(pt, ctx_))
          s += ",\"lo\":" + num(nr->first) + ",\"hi\":" + num(nr->second) + ",\"e\":" + expMod(a, ctx_.getIntWidth(pt)) + "}";
        else if (std::optional<unsigned> uw = uwidth(pt))
          s += ",\"hi\":" + num(uhi(*uw)) + ",\"e\":" + expMod(a, *uw) + "}";
        else if (const BinaryOperator* d = signedNonBool(pt) ? divisionLike(a) : nullptr;
                 d && in_.scratch.count(d)) {
          std::size_t t = in_.scratch.at(d);
          for (const auto& [v, i] : *in_.vars)
            if (i == t) throw Refused{"internal: a scratch variable that is a variable of the source"};
          if (t < 2) throw Refused{"internal: a scratch variable that is reserved"};
          std::optional<std::string> ds = divStore(0, t, pt, d->getLHS(), d->getOpcode(), d->getRHS(), d->getType());
          if (ds && ds->find("\"other\"") == std::string::npos) {
            before.push_back(*ds);
            s += ",\"e\":{\"e\":\"var\",\"x\":" + unum(t) + "}}";
          } else {
            s += ",\"e\":" + other() + "}";  // not described: any value, passed as it is
          }
        } else if (signedNonBool(pt) && preserves(a->getType(), pt))
          s += ",\"e\":" + exp(a) + "}";
        else if (ptrObj(pt))  // a pointer passes its address (`exp` keeps only casts that keep it)
          s += ",\"e\":" + exp(a) + "}";
        else
          s += ",\"e\":" + other() + "}";
      }
      s += "]}";
      if (reaches(fd)) {
        // the call may run this function again: its locals are put back after it (Lean
        // `MStmt.frame`), as in C, where each run of a function has its own
        if (hasFlags()) throw Refused{"a recursive call in a function with break, continue, switch or a return inside a loop"};
        std::vector<std::size_t> own;
        for (const auto& [v, i] : *in_.vars)
          if (v->isLocalVarDeclOrParm() && v->getDeclContext() == def_) own.push_back(i);
        std::sort(own.begin(), own.end());
        std::string xs = "[";
        for (std::size_t k = 0; k < own.size(); ++k) xs += (k ? "," : "") + unum(own[k]);
        s = "{\"s\":\"frame\",\"xs\":" + xs + "],\"body\":" + s + "}";
      }
      for (const std::string& b : before) out.push_back(b);
      out.push_back(s);
    }
  }

  std::string effect(const Expr* e, std::uint64_t w) {
    const Expr* x = e->IgnoreParenImpCasts();
    if (const auto* co = dyn_cast<BinaryOperator>(x); co && co->getOpcode() == BO_Comma)
      return seq({effect(co->getLHS(), in_.costOf(co->getLHS())),
                  effect(co->getRHS(), in_.costOf(co->getRHS()))});
    std::vector<std::string> ups;
    MovedScope moved(moved_);
    if (moveUpdates(e, false, moved, ups)) {
      ups.push_back(effect(e, w));
      return seq(ups);
    }
    Effects f = effects(e);
    if (f.opaque) throw Refused{"a call"};
    if (f.calls) {
      // The calls first, then the expression itself, whose value is unknown where it
      // uses their results; its weight (the cost model's, calls included) is unchanged.
      std::vector<std::string> ss;
      callStmts(e, ss);
      callsDone_ = true;
      try {
        ss.push_back(effectOf(e, x, f, w));
      } catch (...) {
        callsDone_ = false;
        throw;
      }
      callsDone_ = false;
      return seq(ss);
    }
    return effectOf(e, x, f, w);
  }

  std::string effectOf(const Expr* /*e*/, const Expr* x, const Effects& f, std::uint64_t w) {
    if (!f.writes) return cost(w);  // stores to memory or untracked variables only
    if (const Expr* inner = chainedStore(dyn_cast<BinaryOperator>(x)); inner && !moved_.count(inner)) {
      // `a = b = e`: the inner store, then `a = b` (same type: no conversion).
      const auto* bo = cast<BinaryOperator>(x);
      std::optional<std::size_t> t = targetOf(bo->getLHS());
      if (!t) throw Refused{"an assignment inside an expression"};
      const std::uint64_t wi = std::min(w, in_.costOf(inner));
      const std::string first = effectOf(inner, inner, effects(inner), wi);
      return seq({first, assign(w - wi, *t, exp(chainedTarget(inner)))});
    }
    if (const auto* b = dyn_cast<BinaryOperator>(x); b && b->isAssignmentOp()) {
      std::optional<std::size_t> t = targetOf(b->getLHS());
      if (!t) throw Refused{"an assignment inside an expression"};
      pure(b->getRHS(), "the right-hand side of an assignment");
      QualType xt = b->getLHS()->getType();
      if (b->getOpcode() == BO_Assign) {
        if (const BinaryOperator* d = divisionLike(b->getRHS())) {
          if (auto s = divStore(w, *t, xt, d->getLHS(), d->getOpcode(), d->getRHS(), d->getType())) return *s;
          return unknown(w, *t, xt);
        }
        if (std::optional<DivPlus> dp = divisionPlus(b->getRHS(), ctx_);
            dp && signedNonBool(xt) && xt.getCanonicalType() == b->getRHS()->getType().getCanonicalType()) {
          // x = d + k: x = d, then x = x + k (no signed overflow)
          const BinaryOperator* d = dp->div;
          auto s = divStore(w, *t, xt, d->getLHS(), d->getOpcode(), d->getRHS(), d->getType());
          if (!s) return unknown(w, *t, xt);
          if (s->find("\"other\"") != std::string::npos) return assign(w, *t, other());
          return seq({*s, assign(0, *t, "{\"e\":\"add\",\"a\":{\"e\":\"var\",\"x\":" + unum(*t) +
                                             "},\"b\":{\"e\":\"lit\",\"k\":" + num(dp->k) + "}}")});
        }
        if (describedByFacts(b->getRHS())) throw Refused{"a table read (not in the fragment yet)"};
        if (std::optional<std::string> r = readStore(w, *t, xt, b->getRHS())) return *r;
        if (narrowRange(xt, ctx_)) return assignN(w, *t, xt, expMod(b->getRHS(), ctx_.getIntWidth(xt)));
        if (std::optional<unsigned> uw = uwidth(xt)) return assignU(w, *t, *uw, expMod(b->getRHS(), *uw));
        if (!callsDone_)
          if (std::optional<std::string> c = condStore(w, *t, xt, b->getRHS())) return *c;
        return assign(w, *t, exp(b->getRHS()));
      }
      switch (b->getOpcode()) {
        case BO_DivAssign: case BO_RemAssign: case BO_ShrAssign: case BO_AndAssign: {
          // x op= c is x = (T) (x op c): the result type of the operation is the
          // computation result type.
          const auto* cao = cast<CompoundAssignOperator>(b);
          BinaryOperatorKind op = b->getOpcode() == BO_DivAssign   ? BO_Div
                                  : b->getOpcode() == BO_RemAssign ? BO_Rem
                                  : b->getOpcode() == BO_ShrAssign ? BO_Shr
                                                                   : BO_And;
          if (auto s = divStore(w, *t, xt, b->getLHS(), op, b->getRHS(), cao->getComputationResultType()))
            return *s;
          return unknown(w, *t, xt);
        }
        default: break;
      }
      const bool narrow = narrowRange(xt, ctx_).has_value();
      if (std::optional<unsigned> uw = narrow ? std::optional<unsigned>(ctx_.getIntWidth(xt)) : uwidth(xt)) {
        auto store = [&](const std::string& e) { return narrow ? assignN(w, *t, xt, e) : assignU(w, *t, *uw, e); };
        // An unsigned x: x op= e is (x op e) modulo 2^width when the computation is not
        // done in a narrower type; the store keeps the value only if it is in range.
        const auto* cu = cast<CompoundAssignOperator>(b);
        QualType ct = cu->getComputationResultType();
        std::string self = "{\"e\":\"var\",\"x\":" + unum(*t) + "}";
        bool wide = ct->isIntegerType() && !ct->isBooleanType() &&
                    (ct->isUnsignedIntegerType() ? ctx_.getIntWidth(ct) >= *uw : preserves(xt, ct));
        const char* op = b->getOpcode() == BO_AddAssign   ? "add"
                         : b->getOpcode() == BO_SubAssign ? "sub"
                         : b->getOpcode() == BO_MulAssign ? "mul"
                                                          : nullptr;
        if (wide && b->getOpcode() == BO_ShlAssign) {
          std::optional<std::int64_t> k = constant(b->getRHS());
          if (k && *k >= 0 && *k < 62 && *k < static_cast<std::int64_t>(ctx_.getIntWidth(ct)))
            return store("{\"e\":\"mul\",\"a\":" + self + ",\"b\":{\"e\":\"lit\",\"k\":" +
                                          num(std::int64_t{1} << *k) + "}}");
        }
        if (!wide || !op) return narrow ? assignN(w, *t, xt, other()) : assign(w, *t, other());
        return store(std::string("{\"e\":\"") + op + "\",\"a\":" + self + ",\"b\":" +
                                      expMod(b->getRHS(), *uw) + "}");
      }
      const auto* ca = cast<CompoundAssignOperator>(b);
      if (ptrObj(xt)) {  // a pointer moved by `+=` / `-=`: by elements
        if (b->getOpcode() != BO_AddAssign && b->getOpcode() != BO_SubAssign) return assign(w, *t, other());
        const QualType kt = b->getRHS()->getType();
        if (!(kt->isIntegerType() && !kt->isBooleanType())) return assign(w, *t, other());
        return assign(w, *t, std::string("{\"e\":\"") + (b->getOpcode() == BO_AddAssign ? "add" : "sub") +
                                 "\",\"a\":{\"e\":\"var\",\"x\":" + unum(*t) + "},\"b\":{\"e\":\"mul\",\"a\":" +
                                 exp(b->getRHS()) + ",\"b\":{\"e\":\"lit\",\"k\":" + num(esize(xt)) + "}}}");
      }
      // x op= e is x = (T) (x op e), computed in the computation type: exact only if
      // that type is signed and converting back to x's type preserves values.
      QualType ct = ca->getComputationResultType();
      bool exact = signedNonBool(ct) && preserves(ct, xt) &&
                   (b->getOpcode() == BO_AddAssign || b->getOpcode() == BO_SubAssign ||
                    b->getOpcode() == BO_MulAssign || b->getOpcode() == BO_ShlAssign);
      if (!exact) return assign(w, *t, other());
      std::string self = "{\"e\":\"var\",\"x\":" + unum(*t) + "}";
      if (b->getOpcode() == BO_MulAssign)
        return assign(w, *t, "{\"e\":\"mul\",\"a\":" + self + ",\"b\":" + exp(b->getRHS()) + "}");
      if (b->getOpcode() == BO_ShlAssign) {
        std::optional<std::int64_t> k = constant(b->getRHS());
        if (!k || *k < 0 || *k >= 62) return assign(w, *t, other());
        return assign(w, *t, "{\"e\":\"mul\",\"a\":" + self + ",\"b\":{\"e\":\"lit\",\"k\":" +
                                 num(std::int64_t{1} << *k) + "}}");
      }
      return assign(w, *t, std::string("{\"e\":\"") + (b->getOpcode() == BO_AddAssign ? "add" : "sub") +
                               "\",\"a\":" + self + ",\"b\":" + exp(b->getRHS()) + "}");
    }
    if (const auto* u = dyn_cast<UnaryOperator>(x); u && u->isIncrementDecrementOp()) {
      std::optional<std::size_t> t = targetOf(u->getSubExpr());
      if (!t) throw Refused{"an assignment inside an expression"};
      QualType xt = u->getSubExpr()->getType();
      if (ptrObj(xt))  // a pointer moves by one element (no wrap-around)
        return assign(w, *t, std::string("{\"e\":\"") + (u->isIncrementOp() ? "add" : "sub") +
                                 "\",\"a\":{\"e\":\"var\",\"x\":" + unum(*t) + "},\"b\":{\"e\":\"lit\",\"k\":" +
                                 num(esize(xt)) + "}}");
      if (!unpromoted(xt) && !narrowRange(xt, ctx_)) return assign(w, *t, other());
      std::string self = "{\"e\":\"var\",\"x\":" + unum(*t) + "}";
      if (narrowRange(xt, ctx_))  // x + 1, computed in `int`, converted back
        return assignN(w, *t, xt, std::string("{\"e\":\"") + (u->isIncrementOp() ? "add" : "sub") + "\",\"a\":" + self +
                                      ",\"b\":{\"e\":\"lit\",\"k\":1}}");
      if (std::optional<unsigned> uw = uwidth(xt))
        return assignU(w, *t, *uw, std::string("{\"e\":\"") + (u->isIncrementOp() ? "add" : "sub") +
                                      "\",\"a\":" + self + ",\"b\":{\"e\":\"lit\",\"k\":1}}");
      return assign(w, *t, std::string("{\"e\":\"") + (u->isIncrementOp() ? "add" : "sub") + "\",\"a\":" +
                               self + ",\"b\":{\"e\":\"lit\",\"k\":1}}");
    }
    throw Refused{"an assignment inside an expression"};
  }

  std::string decl(const DeclStmt* ds) {
    std::vector<std::string> ss;
    for (const Decl* d : ds->decls()) {
      const auto* vd = dyn_cast<VarDecl>(d);
      if (!vd) continue;
      // A static local is initialised once, before the first call: its declaration does
      // nothing at a call (a dynamic C++ initialiser, run at the first call, is refused).
      if (vd->isStaticLocal()) {
        if (vd->getInit() && !vd->getInit()->isConstantInitializer(ctx_, false))
          throw Refused{"a static local variable with a dynamic initialiser"};
        continue;
      }
      const Expr* init = vd->getInit();
      MovedScope moved(moved_);
      moveUpdates(init, true, moved, ss);
      bool withCalls = false;
      if (init) {
        Effects f = effects(init);
        if (f.calls && !f.opaque && !f.writes) {  // the calls first (Lean `MStmt.call`)
          callStmts(init, ss);
          withCalls = true;
        } else {
          pure(init, "an initialiser");
        }
      }
      std::uint64_t w = (init ? in_.costOf(init) : 0) +
                        (init && vd->getType()->isIntegralOrEnumerationType() ? in_.assign : 0);
      if (std::optional<std::size_t> x = tracked(vd)) {
        if (const BinaryOperator* d = init ? divisionLike(init) : nullptr) {
          auto s = divStore(w, *x, vd->getType(), d->getLHS(), d->getOpcode(), d->getRHS(), d->getType());
          ss.push_back(s ? *s : unknown(w, *x, vd->getType()));
          continue;
        }
        if (init && describedByFacts(init)) throw Refused{"a table read (not in the fragment yet)"};
        if (std::optional<std::string> r = init && !withCalls ? readStore(w, *x, vd->getType(), init)
                                                              : std::nullopt)
          ss.push_back(*r);
        else if (narrowRange(vd->getType(), ctx_))
          ss.push_back(assignN(w, *x, vd->getType(), init ? expMod(init, ctx_.getIntWidth(vd->getType())) : other()));
        else if (std::optional<unsigned> uw = init ? uwidth(vd->getType()) : std::nullopt)
          ss.push_back(assignU(w, *x, *uw, expMod(init, *uw)));
        else if (std::optional<std::string> c = init && !withCalls ? condStore(w, *x, vd->getType(), init)
                                                                   : std::nullopt)
          ss.push_back(*c);
        else
          ss.push_back(assign(w, *x, init ? exp(init) : other()));
      }
      else
        ss.push_back(cost(w));
    }
    return seq(ss);
  }

  /// The conjuncts of an assumption: comparisons (an equality is two), exact ones only.
  void assumedConjuncts(const Expr* e, std::vector<std::string>& out) const {
    const Expr* x = e->IgnoreParenImpCasts();
    const auto* b = dyn_cast<BinaryOperator>(x);
    if (b && b->getOpcode() == BO_LAnd) {
      assumedConjuncts(b->getLHS(), out);
      assumedConjuncts(b->getRHS(), out);
      return;
    }
    const std::size_t from = out.size();
    if (!constant(e) && b && b->getOpcode() == BO_EQ) {
      const std::string l = exp(b->getLHS()), r = exp(b->getRHS());
      for (const char* op : {"<=", ">="})
        out.push_back(std::string("{\"c\":\"cmp\",\"op\":\"") + op + "\",\"a\":" + l + ",\"b\":" + r + "}");
    } else {
      conjuncts(e, out);
    }
    for (std::size_t i = from; i < out.size(); ++i)
      if (!exactTest(out[i])) throw Refused{"a CROSSCHECK_ASSUME that is not a conjunction of affine comparisons"};
  }

  /// `CROSSCHECK_ASSUME(c)` as Lean `MStmt.assume`: no cost, the executions in which `c` fails
  /// stop there. A condition with an effect or a call is refused (it is not evaluated in C).
  std::string assumption(const Expr* c) const {
    if (c->HasSideEffects(ctx_)) throw Refused{"a CROSSCHECK_ASSUME with a call or an assignment"};
    std::vector<std::string> cs;
    assumedConjuncts(c, cs);
    std::string s = "{\"s\":\"assume\",\"cs\":[";
    for (std::size_t i = 0; i < cs.size(); ++i) s += (i ? "," : "") + cs[i];
    return s + "]}";
  }

  /// A statement without jumps (declarations, expressions), as `MStmt`.
  std::string stmt(const Stmt* st) {
    if (isa<NullStmt>(st)) return skip();
    if (const auto* ds = dyn_cast<DeclStmt>(st)) return decl(ds);
    if (const auto* e = dyn_cast<Expr>(st)) {
      if (in_.isRequire && in_.isRequire(e)) return skip();
      if (in_.isTrusted && in_.isTrusted(e)) throw Refused{"a trusted annotation (CROSSCHECK_LOOP_BOUND)"};
      if (const Expr* c = in_.assumed ? in_.assumed(e) : nullptr) return assumption(c);
      return effect(e, in_.costOf(e));
    }
    if (const auto* as = dyn_cast<AttributedStmt>(st)) return stmt(as->getSubStmt());
    if (const auto* ls = dyn_cast<LabelStmt>(st); minic::inertLabel(ls)) return stmt(ls->getSubStmt());
    throw Refused{std::string("statement not in the fragment (") + st->getStmtClassName() + ")"};
  }

  /// The weight and the conjuncts of a loop test (a constant false conjunct is `1 <= 0`).
  /// With `sp`, only its comparisons and `0 <= 0` (`Inputs::splitTests`).
  std::string loopTest(const Expr* c, const SplitTest* sp = nullptr) const {
    std::vector<std::string> cs;
    if (sp) {
      cs.push_back("{\"c\":\"cmp\",\"op\":\"<=\",\"a\":{\"e\":\"lit\",\"k\":0},\"b\":{\"e\":\"lit\",\"k\":0}}");
      for (const Expr* e : sp->top) cs.push_back(cond(e));
    } else if (c) {
      conjuncts(c, cs);
    }
    // Mini-C gives no meaning to a loop whose test has an unknown part (Lean `lower`
    // returns none): refuse, so that no source is written for the function.
    for (const std::string& x : cs)
      if (x.find("\"other\"") != std::string::npos)
        throw Refused{"a loop test that is not a conjunction of comparisons of tracked values"};
    std::string s = "\"w\":" + unum(c ? in_.costOf(c) + in_.branch : 0) + ",\"cs\":[";
    for (std::size_t i = 0; i < cs.size(); ++i) s += (i ? "," : "") + cs[i];
    return s + "]";
  }
};

}  // namespace

Result exportFunction(const FunctionDecl* def, ASTContext& ctx, const Inputs& in) {
  Result r;
  try {
    Exporter ex(ctx, in);
    r.json = ex.function(def);
    r.graphOnly = ex.graphOnly();
  } catch (const Refused& e) {
    r.reason = e.why;
  }
  return r;
}

const clang::Expr* updateTarget(const clang::Expr* u) {
  using namespace clang;
  if (const auto* o = dyn_cast_or_null<UnaryOperator>(u)) return o->isIncrementDecrementOp() ? o->getSubExpr() : nullptr;
  if (const auto* b = dyn_cast_or_null<BinaryOperator>(u)) return b->isAssignmentOp() ? b->getLHS() : nullptr;
  return nullptr;
}

std::optional<std::vector<Update>> movableUpdates(const clang::Expr* e, bool value,
                                                  const std::function<bool(const clang::VarDecl*)>& tracked,
                                                  const Updates& done) {
  using namespace clang;
  struct Found { const Expr* e; const VarDecl* v; bool always, calls, global; };
  using Range = std::pair<std::size_t, std::size_t>;  // updates found in [first, second)
  struct Mention { const VarDecl* v; const Expr* read; std::vector<Range> after; std::vector<const Expr*> inside; };
  std::vector<Found> found;
  std::vector<Mention> mentions;
  std::vector<Update> result;
  if (!e) return result;
  const Expr* root = e->IgnoreParenImpCasts();
  if (!value)
    if (const auto* b = dyn_cast<BinaryOperator>(root);
        b && (b->getOpcode() == BO_Comma || (chainedStore(b) && !done.count(chainedStore(b)))))
      return result;
  auto varOf = [&](const Expr* x) -> const VarDecl* {
    const auto* d = x ? dyn_cast<DeclRefExpr>(x->IgnoreParenImpCasts()) : nullptr;
    const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
    return v && tracked(v) ? v : nullptr;
  };
  bool ok = true;
  std::size_t calls = 0;
  bool global = false;                // a global was read since it was last set to false
  std::vector<Range> after;           // the updates that C runs before the part being read
  std::vector<const Expr*> inside;    // the updates whose right-hand side is being read
  std::function<void(const Stmt*, bool)> go = [&](const Stmt* s, bool always) {
    if (!s || isa<UnaryExprOrTypeTraitExpr>(s)) return;  // (not evaluated)
    if (isa<StmtExpr>(s) || isa<LambdaExpr>(s) || isa<GCCAsmStmt>(s)) { ok = false; return; }
    if (const auto* x = dyn_cast<Expr>(s); x && done.count(x)) {  // already run: only its variable is read
      if (const VarDecl* v = varOf(updateTarget(x))) mentions.push_back({v, nullptr, after, inside});
      return;
    }
    if (isa<CallExpr>(s) || isa<CXXConstructExpr>(s)) ++calls;
    if (const auto* d = dyn_cast<DeclRefExpr>(s)) {
      if (const auto* v = dyn_cast<VarDecl>(d->getDecl())) {
        mentions.push_back({v, d, after, inside});
        global = global || v->hasGlobalStorage();
      }
      return;
    }
    if (const auto* x = dyn_cast<Expr>(s))
      if (const VarDecl* v = varOf(updateTarget(x)); v && (value || x != root)) {
        const std::size_t c0 = calls;
        const bool g0 = global;
        global = false;
        inside.push_back(x);
        if (const auto* b = dyn_cast<BinaryOperator>(x)) go(b->getRHS(), always);
        inside.pop_back();
        mentions.push_back({v, nullptr, after, inside});  // the write itself, a mention for the other updates
        mentions.back().inside.push_back(x);
        found.push_back({x, v, always, calls != c0, global});
        global = global || g0 || v->hasGlobalStorage();
        return;
      }
    const Expr* first = nullptr;
    std::vector<const Expr*> later;
    if (const auto* b = dyn_cast<BinaryOperator>(s); b && b->isLogicalOp()) {
      first = b->getLHS();
      later = {b->getRHS()};
    } else if (const auto* c = dyn_cast<ConditionalOperator>(s)) {
      first = c->getCond();
      later = {c->getTrueExpr(), c->getFalseExpr()};
    }
    if (first) {
      const std::size_t n = found.size();
      go(first, always);
      after.push_back({n, found.size()});
      for (const Expr* x : later) go(x, false);
      after.pop_back();
      return;
    }
    const bool inner = always && !isa<AbstractConditionalOperator>(s);
    for (const Stmt* c : s->children()) go(c, inner);
  };
  go(e, true);
  std::set<const VarDecl*> lost;  // variables with an update that is not moved
  for (std::size_t i = 0; i < found.size(); ++i) {
    const Found& u = found[i];
    bool known = u.always && !(calls > 0 && !u.calls && u.global);
    for (const Mention& m : mentions) {
      if (m.v != u.v || std::find(m.inside.begin(), m.inside.end(), u.e) != m.inside.end()) continue;
      if (std::none_of(m.after.begin(), m.after.end(), [&](const Range& r) { return r.first <= i && i < r.second; }))
        known = false;
    }
    if (calls > 0 && u.v->hasGlobalStorage()) ok = false;
    if (u.calls && calls != 1) ok = false;
    if (!known) lost.insert(u.v);
  }
  for (const Found& u : found) {
    if (lost.count(u.v) && u.calls) ok = false;
    Update r{u.e, !lost.count(u.v), {}};
    if (!r.known)
      for (const Mention& m : mentions)
        if (m.v == u.v && m.read) r.reads.push_back(m.read);
    result.push_back(std::move(r));
  }
  if (!ok) return std::nullopt;
  return result;
}

std::optional<IncTest> incTest(const clang::Expr* e, const clang::ASTContext& ctx) {
  using namespace clang;
  const auto* b = dyn_cast<BinaryOperator>(e->IgnoreParenImpCasts());
  if (!b || !b->isRelationalOp()) return std::nullopt;
  for (const bool left : {true, false}) {
    const auto* u = dyn_cast<UnaryOperator>((left ? b->getLHS() : b->getRHS())->IgnoreParenImpCasts());
    const auto* d = u && u->isIncrementDecrementOp()
                        ? dyn_cast<DeclRefExpr>(u->getSubExpr()->IgnoreParenImpCasts()) : nullptr;
    const auto* v = d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
    if (!v || !v->getType()->isSignedIntegerType() || v->getType()->isBooleanType() ||
        ctx.getIntWidth(v->getType()) < ctx.getIntWidth(ctx.IntTy))
      continue;
    const Expr* other = left ? b->getRHS() : b->getLHS();
    struct Mentions : RecursiveASTVisitor<Mentions> {
      const VarDecl* v = nullptr;
      bool any = false;
      bool VisitDeclRefExpr(DeclRefExpr* x) { any = any || x->getDecl() == v; return true; }
    } m;
    m.v = v;
    m.TraverseStmt(const_cast<Expr*>(other));
    if (m.any || other->HasSideEffects(ctx)) continue;
    return IncTest{v, u->isIncrementOp() ? 1 : -1, u->isPrefix(), left, b->getOpcode(), other};
  }
  return std::nullopt;
}

std::optional<DivPlus> divisionPlus(const clang::Expr* e, const clang::ASTContext& ctx) {
  using namespace clang;
  const auto* b = e ? dyn_cast<BinaryOperator>(e->IgnoreParens()) : nullptr;
  if (!b || (b->getOpcode() != BO_Add && b->getOpcode() != BO_Sub)) return std::nullopt;
  auto signedT = [](QualType t) { return t->isSignedIntegerType() && !t->isBooleanType(); };
  auto cst = [&](const Expr* x) -> std::optional<std::int64_t> {
    if (x->isValueDependent() || !x->getType()->isIntegralOrEnumerationType() || x->HasSideEffects(ctx))
      return std::nullopt;
    Expr::EvalResult r;
    if (!x->EvaluateAsInt(r, ctx)) return std::nullopt;
    const llvm::APSInt& v = r.Val.getInt();
    if (v.getSignificantBits() > 40) return std::nullopt;  // small constants only
    return v.getSExtValue();
  };
  auto divOf = [&](const Expr* x) -> const BinaryOperator* {
    if (cst(x)) return nullptr;
    // the division itself, of the type of the sum (no conversion between them)
    const auto* d = dyn_cast<BinaryOperator>(x->IgnoreParens());
    if (!d || d->getType().getCanonicalType() != b->getType().getCanonicalType()) return nullptr;
    switch (d->getOpcode()) {
      case BO_Div: case BO_Shr: case BO_Rem: case BO_And: return d;
      default: return nullptr;
    }
  };
  if (!signedT(b->getType())) return std::nullopt;
  const Expr* l = b->getLHS();
  const Expr* r = b->getRHS();
  if (const BinaryOperator* d = divOf(l))
    if (std::optional<std::int64_t> k = cst(r)) return DivPlus{d, b->getOpcode() == BO_Add ? *k : -*k};
  if (b->getOpcode() == BO_Add)
    if (const BinaryOperator* d = divOf(r))
      if (std::optional<std::int64_t> k = cst(l)) return DivPlus{d, *k};
  return std::nullopt;
}

std::optional<BreakAtEnd> breakAtEndLoop(const clang::ForStmt* fs, const clang::ASTContext& ctx) {
  using namespace clang;
  if (!fs || fs->getCond() || fs->getInc() || fs->getConditionVariable()) return std::nullopt;
  const auto* cs = dyn_cast_or_null<CompoundStmt>(fs->getBody());
  if (!cs || cs->body_empty()) return std::nullopt;
  const auto* is = dyn_cast<IfStmt>(cs->body_back());
  if (!is || is->getElse() || is->getInit() || is->getConditionVariable() || is->isConsteval()) return std::nullopt;
  const Stmt* th = is->getThen();
  if (const auto* tc = dyn_cast<CompoundStmt>(th)) {
    if (tc->size() != 1) return std::nullopt;
    th = tc->body_front();
  }
  if (!isa<BreakStmt>(th)) return std::nullopt;
  const auto* b = dyn_cast<BinaryOperator>(is->getCond()->IgnoreParenImpCasts());
  if (!b || !(b->getOpcode() == BO_LT || b->getOpcode() == BO_LE || b->getOpcode() == BO_GT ||
              b->getOpcode() == BO_GE))
    return std::nullopt;
  if (b->HasSideEffects(ctx)) return std::nullopt;
  struct OwnJump : RecursiveASTVisitor<OwnJump> {
    bool any = false;
    bool TraverseWhileStmt(WhileStmt*) { return true; }
    bool TraverseDoStmt(DoStmt*) { return true; }
    bool TraverseForStmt(ForStmt*) { return true; }
    bool TraverseCXXForRangeStmt(CXXForRangeStmt*) { return true; }
    bool TraverseSwitchStmt(SwitchStmt*) { return true; }
    bool TraverseLambdaExpr(LambdaExpr*) { return true; }
    bool VisitBreakStmt(BreakStmt*) { any = true; return true; }
    bool VisitContinueStmt(ContinueStmt*) { any = true; return true; }
  } oj;
  BreakAtEnd r;
  r.test = is->getCond();
  for (const Stmt* s : cs->body()) {
    if (s == is) break;
    oj.TraverseStmt(const_cast<Stmt*>(s));
    if (oj.any) return std::nullopt;
    r.body.push_back(s);
  }
  return r;
}

std::optional<IncTest> postfixLoopTest(const clang::Expr* test, const clang::Stmt* body,
                                       const clang::ASTContext& ctx) {
  using namespace clang;
  if (!test || !body) return std::nullopt;
  std::optional<IncTest> t = incTest(test, ctx);
  if (!t || t->prefix) return std::nullopt;
  struct Jumps : RecursiveASTVisitor<Jumps> {
    bool any = false;
    bool VisitBreakStmt(BreakStmt*) { any = true; return true; }
    bool VisitContinueStmt(ContinueStmt*) { any = true; return true; }
    bool VisitReturnStmt(ReturnStmt*) { any = true; return true; }
    bool VisitGotoStmt(GotoStmt*) { any = true; return true; }
    bool VisitIndirectGotoStmt(IndirectGotoStmt*) { any = true; return true; }
    bool VisitSwitchStmt(SwitchStmt*) { any = true; return true; }
  } j;
  j.TraverseStmt(const_cast<Stmt*>(body));
  if (j.any) return std::nullopt;
  return t;
}

SplitTest splitTest(const clang::Expr* test, const std::function<bool(const clang::Expr*)>& affine,
                    const std::function<bool(const clang::Expr*)>& calls) {
  using namespace clang;
  SplitTest r;
  bool called = false;  // a conjunct with a call was met: the later ones stay after it
  std::function<void(const Expr*)> go = [&](const Expr* e) {
    const Expr* x = e->IgnoreParenImpCasts();
    if (const auto* b = dyn_cast<BinaryOperator>(x); b && b->getOpcode() == BO_LAnd) {
      go(b->getLHS());
      go(b->getRHS());
      return;
    }
    const auto* b = dyn_cast<BinaryOperator>(x);
    const bool c = calls(x);
    if (!called && !c && b && b->isRelationalOp() && affine(b->getLHS()) && affine(b->getRHS()))
      r.top.push_back(x);
    else
      r.nested.push_back(x);
    called = called || c;
  };
  if (test) go(test);
  return r;
}

const clang::Expr* chainedTarget(const clang::Expr* inner) {
  using namespace clang;
  if (const auto* b = dyn_cast<BinaryOperator>(inner); b && b->getOpcode() == BO_Assign) return b->getLHS();
  if (const auto* u = dyn_cast<UnaryOperator>(inner); u && u->isPrefix() && u->isIncrementDecrementOp())
    return u->getSubExpr();
  return nullptr;
}

std::optional<std::pair<const clang::ParmVarDecl*, const clang::Expr*>>
constElement(const clang::Expr* rhs, clang::QualType xt, const clang::ASTContext& ctx) {
  using namespace clang;
  if (!rhs) return std::nullopt;
  // only the read of the value itself (no conversion that could change it)
  const Expr* e = rhs->IgnoreParens();
  while (const auto* ce = dyn_cast<ImplicitCastExpr>(e)) {
    if (ce->getCastKind() != CK_LValueToRValue && ce->getCastKind() != CK_NoOp) return std::nullopt;
    e = ce->getSubExpr()->IgnoreParens();
  }
  const auto* as = dyn_cast<ArraySubscriptExpr>(e);
  if (!as) return std::nullopt;
  const auto* d = dyn_cast<DeclRefExpr>(as->getBase()->IgnoreParenImpCasts());
  const auto* p = d ? dyn_cast<ParmVarDecl>(d->getDecl()) : nullptr;
  if (!p || !p->getType()->isPointerType()) return std::nullopt;
  QualType el = p->getType()->getPointeeType();
  if (!el.isConstQualified() || !el->isIntegerType() || el->isBooleanType() || !el->isSignedIntegerType())
    return std::nullopt;
  if (!ctx.hasSameUnqualifiedType(el, xt)) return std::nullopt;
  return std::make_pair(p, as->getIdx());
}

const clang::Expr* chainedStore(const clang::BinaryOperator* bo) {
  using namespace clang;
  if (!bo || bo->getOpcode() != BO_Assign) return nullptr;
  const Expr* inner = bo->getRHS()->IgnoreParenImpCasts();
  const Expr* target = chainedTarget(inner);
  auto varOf = [](const Expr* e) -> const VarDecl* {
    const auto* d = e ? dyn_cast<DeclRefExpr>(e->IgnoreParens()) : nullptr;
    return d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
  };
  const VarDecl* a = varOf(bo->getLHS());
  const VarDecl* b = varOf(target);
  if (!a || !b || a == b) return nullptr;
  QualType ta = a->getType().getCanonicalType().getUnqualifiedType();
  QualType tb = b->getType().getCanonicalType().getUnqualifiedType();
  if (ta != tb || !ta->isSignedIntegerType() || ta->isBooleanType()) return nullptr;
  return inner;
}

const clang::BinaryOperator* guardedCalls(const clang::IfStmt* is) {
  using namespace clang;
  if (is->getElse() || is->getInit() || is->getConditionVariable()) return nullptr;
  const auto* bo = dyn_cast<BinaryOperator>(is->getCond()->IgnoreParenImpCasts());
  if (!bo || bo->getOpcode() != BO_LAnd) return nullptr;
  // Calls (and constructs that run code) in `e`, and whether one is behind `&&`, `||` or `?:`.
  struct V : RecursiveASTVisitor<V> {
    int calls = 0, under = 0;
    bool skipped = false;
    bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr*) { return true; }
    bool TraverseBinaryOperator(BinaryOperator* b) {
      const bool sc = b->isLogicalOp();
      under += sc;
      RecursiveASTVisitor::TraverseBinaryOperator(b);
      under -= sc;
      return true;
    }
    bool TraverseConditionalOperator(ConditionalOperator* c) {
      ++under;
      RecursiveASTVisitor::TraverseConditionalOperator(c);
      --under;
      return true;
    }
    void call() { ++calls; skipped = skipped || under > 0; }
    bool VisitCallExpr(CallExpr*) { call(); return true; }
    bool VisitCXXConstructExpr(CXXConstructExpr*) { call(); return true; }
    bool VisitStmtExpr(StmtExpr*) { call(); return true; }
  };
  V a, b;
  a.TraverseStmt(const_cast<Expr*>(bo->getLHS()));
  b.TraverseStmt(const_cast<Expr*>(bo->getRHS()));
  if (a.calls || !b.calls || b.skipped) return nullptr;
  return bo;
}

bool integerTest(const clang::Expr* x) {
  using namespace clang;
  x = x->IgnoreParenImpCasts();
  if (const auto* b = dyn_cast<BinaryOperator>(x); b && (b->isComparisonOp() || b->isLogicalOp())) return false;
  if (const auto* u = dyn_cast<UnaryOperator>(x); u && u->getOpcode() == UO_LNot) return false;
  return x->getType()->isIntegerType() && !x->getType()->isBooleanType();
}

std::optional<std::pair<std::int64_t, std::int64_t>> narrowRange(QualType t, const ASTContext& ctx) {
  if (t.isNull()) return std::nullopt;
  const auto* bt = t.getCanonicalType()->getAs<BuiltinType>();
  if (!bt) return std::nullopt;
  switch (bt->getKind()) {
    case BuiltinType::Char_S: case BuiltinType::SChar: case BuiltinType::Short: {
      const unsigned w = ctx.getIntWidth(t);
      if (w >= 32) return std::nullopt;
      return std::make_pair(-(std::int64_t{1} << (w - 1)), (std::int64_t{1} << (w - 1)) - 1);
    }
    case BuiltinType::Char_U: case BuiltinType::UChar: case BuiltinType::UShort: {
      const unsigned w = ctx.getIntWidth(t);
      if (w >= 32) return std::nullopt;
      return std::make_pair(std::int64_t{0}, (std::int64_t{1} << w) - 1);
    }
    default: return std::nullopt;
  }
}

bool signedDivision(BinaryOperatorKind op, QualType rt, QualType xt, const ASTContext& ctx) {
  auto sgn = [](QualType t) { return t->isSignedIntegerType() && !t->isBooleanType(); };
  return (op == BO_Div || op == BO_Rem) && sgn(rt) && sgn(xt) && ctx.getIntWidth(rt) <= ctx.getIntWidth(xt);
}
bool resultFits(BinaryOperatorKind op, const Expr* y, std::int64_t c, QualType xt, const ASTContext& ctx) {
  const auto r = narrowRange(xt, ctx);
  if (!r || c < 0) return false;
  if (op == BO_And) return c <= r->second;
  if (op == BO_Rem) return c >= 1 && c - 1 <= r->second;
  if (op != BO_Div && op != BO_Shr) return false;
  const auto yr = narrowRange(y->IgnoreParenImpCasts()->getType(), ctx);
  if (!yr || (op == BO_Shr ? c >= 62 : c < 1)) return false;
  return (op == BO_Shr ? yr->second >> c : yr->second / c) <= r->second;
}
}  // namespace crosscheck::minic
