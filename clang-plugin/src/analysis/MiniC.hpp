// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#pragma once

#include <clang/AST/ASTContext.h>
#include <clang/AST/Decl.h>
#include <clang/AST/Expr.h>
#include <clang/AST/Stmt.h>

#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace crosscheck::minic {

/// An integer expression used as a test (`if (v)`), not a comparison, a logical operator or a
/// negation: the exporter writes it `!(v == 0)` and the certificate generator lowers it so.
bool integerTest(const clang::Expr* x);

/// `if (a && b) s` without an else branch, `a` without calls and every call of `b` run
/// whenever `b` is evaluated (none behind `&&`, `||` or `?:` inside `b`): C runs the calls
/// of `b` only when `a` holds. The exporter writes it `if (a) { calls of b; if (b) s }` and
/// the certificate generator lowers it so. Returns the `&&`, else null.
const clang::BinaryOperator* guardedCalls(const clang::IfStmt* is);

/// A label that no `goto` and no `&&label` names (Clang marks the label used when one does):
/// the statement it labels runs as if the label were not there. Exporter and generator both
/// read such a label as its statement.
inline bool inertLabel(const clang::LabelStmt* ls) { return ls && !ls->getDecl()->isUsed(); }

/// `a = b = e`, `a = ++b` or `a = --b`, `a` and `b` two different variables of the same signed
/// integer type: C stores into `b` first, and `a` receives `b`'s new value. Returns the inner
/// store (`b = e`, `++b`), else null. The exporter writes `inner; a = b`, the inner store with its
/// own weight and the copy with the rest; the certificate generator lowers it so.
const clang::Expr* chainedStore(const clang::BinaryOperator* bo);
/// The variable that the inner store of `chainedStore` writes (`b`).
const clang::Expr* chainedTarget(const clang::Expr* inner);

/// `p[e]` stored into a variable of type `xt`: `p` a parameter of the function pointing to
/// `const` integers of the same signed type as `xt` (not `bool`), so the element is stored
/// unchanged. Returns the parameter and the index expression, else none. The exporter writes it
/// as a read of the array numbered by the parameter's position (mini-C `read`), and the
/// certificate generator lowers it so. That the function does not write the array while it runs
/// (no other pointer to it is written) is an assumption.
std::optional<std::pair<const clang::ParmVarDecl*, const clang::Expr*>>
constElement(const clang::Expr* rhs, clang::QualType xt, const clang::ASTContext& ctx);

/// The limits of a type narrower than `int` (`char`, `short` and their unsigned forms), if `t` is one: a store
/// converts the value to the type (Lean `StoreTy.within`).
std::optional<std::pair<std::int64_t, std::int64_t>> narrowRange(clang::QualType t, const clang::ASTContext& ctx);

/// Whether the result of `y op c` (`op` in `/`, `>>`, `%`, `&`) that the facts of a division describe is a value
/// of the narrow type `xt`: a mask or a remainder below its largest value, or a quotient of a `y` whose own
/// type is small enough (before the promotions).
/// Whether `x = y OP c` (`/` or `%`) is computed in a signed type whose values `x` keeps: then a negative
/// `y` counts as it is, and the result is rounded towards zero (Lean `DivOp.sdiv`, `DivOp.srem`).
bool signedDivision(clang::BinaryOperatorKind op, clang::QualType rt, clang::QualType xt, const clang::ASTContext& ctx);
bool resultFits(clang::BinaryOperatorKind op, const clang::Expr* y, std::int64_t c, clang::QualType xt,
                const clang::ASTContext& ctx);

/// Where a function is in the certificate file: its number, and the variables of its
/// tracked integer parameters (the others are not listed). `plain` is false when its
/// certificate has logical variables other than those of its parameters (option
/// `symbolic`), which a mini-C call does not describe.
struct CalleeInfo {
  std::size_t index = 0;
  std::vector<std::pair<const clang::ParmVarDecl*, std::size_t>> params;
  bool plain = true;
};

/// What the exporter needs from the analysis: the variable numbering of the program
/// certificate (any injective numbering of non-aliased integer locals and parameters),
/// and the cost model. Neither the generator of certificates nor any analysis result is
/// used: the exporter reads the C syntax only.
struct Inputs {
  const std::map<const clang::VarDecl*, std::size_t>* vars = nullptr;
  /// Integer fields `p->f` read through a pointer parameter, numbered like the variables: used by the exporter
  /// for a field that the function does not write, through a pointer that it does not change (which it checks).
  /// Assumed, as the report says: nothing else writes the field while the function runs.
  const std::map<std::pair<const clang::ParmVarDecl*, const clang::FieldDecl*>, std::size_t>* fields = nullptr;
  std::function<std::uint64_t(const clang::Expr*)> costOf;  ///< the cost model
  std::uint64_t assign = 1, branch = 1, ret = 1;            ///< weights of the cost model
  /// Scratch variables of the certificate for this function: for a statement of the form
  /// `x = x / c`, keyed by its operand expression, the variable that receives the old
  /// value of `x`. The exporter uses an index only after checking that it is not a
  /// variable of `vars`: nothing else about them is trusted, and a wrong choice makes
  /// validation fail.
  std::map<const clang::Expr*, std::size_t> scratch;
  /// Ghost variables of the certificate for the jumps of this function, by name:
  /// `?break<d>` and `?continue<d>` for a loop at nesting depth `d` (0 for a loop that is
  /// in no other loop), `?case<s>` for a `switch` at `switch` nesting depth `s`,
  /// `?return` for a `return` inside a loop or `switch`. As for `scratch`, only the index
  /// is used, after checking that it is not a variable of `vars`; the checker refuses
  /// ghost variables that are named by the source or not fresh along a nesting path.
  std::function<std::optional<std::size_t>(const std::string&)> flag;
  /// The layout of the certificate file for a called function (none: it has no entry of
  /// its own, the exporter refuses the call). Only this layout is used; whether the
  /// certificate's program really calls it there is what validation checks.
  std::function<std::optional<CalleeInfo>(const clang::FunctionDecl*)> callee;
  /// `CROSSCHECK_REQUIRE(...)` markers (no code; their content is the precondition).
  std::function<bool(const clang::Stmt*)> isRequire;
  /// `CROSSCHECK_ASSUME(cond)`: its condition, written as the statement `assume` (a conjunction
  /// of comparisons; the checker prints it as `ASSUMED`); null for any other statement.
  std::function<const clang::Expr*(const clang::Stmt*)> assumed;
  /// `CROSSCHECK_LOOP_BOUND`: a trusted annotation that mini-C does not model: refused.
  std::function<bool(const clang::Stmt*)> isTrusted;
  /// A loop test that is not a conjunction of comparisons of affine values is split
  /// (`splitTest`): the loop keeps `0 <= 0` and the comparisons `top`, with the weight of the
  /// whole test, and its body becomes, for each conjunct of `nested` in order, its calls and
  /// `if (conjunct) ... else break` (weight 0), the body innermost. The same executions: the
  /// conjuncts of `top` have no side effect and none of them moves before a call that C runs
  /// first. A conjunct with an update (`v--`, `--v > e`, `*p++ != 0`) is written as the update
  /// (weight 0: the test's weight has it) and the test of its old or new value (`movableUpdates`).
  /// For certificates with potentials, whose generator builds that program.
  bool splitTests = false;
  /// Sources that only a graph certificate can be validated against are written too (`Result::graphOnly`):
  /// a `do` loop with a `break` or `continue` of its own, an edge like any other in the checker's graph
  /// (Lean `buildG`), refused by the elimination of jumps of the other certificates (Lean `elim`).
  bool forGraph = false;
};

/// A comparison with `v++`, `v--`, `++v` or `--v` on one side, `v` an int (or wider signed)
/// variable that the other side does not mention.
struct IncTest {
  const clang::VarDecl* v = nullptr;
  int d = 0;                          ///< the update: +1 or -1
  bool prefix = false, left = false;  ///< the new value is compared; `v` is on the left
  clang::BinaryOperatorKind op{};
  const clang::Expr* other = nullptr;
};
std::optional<IncTest> incTest(const clang::Expr* e, const clang::ASTContext& ctx);

/// A loop test `v++ OP e` or `v-- OP e` (postfix, `incTest`) of a loop whose body has no jump
/// (`break`, `continue`, `return`, `goto`, `switch`): `while (v-- > e) b` runs as
/// `while (v > e) { v = v - 1; b } v = v - 1` (each test updates `v`, the one that fails too).
/// The exporter writes it so in the potential mode, and the certificate generator lowers it so.
std::optional<IncTest> postfixLoopTest(const clang::Expr* test, const clang::Stmt* body,
                                       const clang::ASTContext& ctx);

/// `for (init; ; ) { b; if (c) break; }`: no test, no increment, no condition variable, the
/// last statement of the body `if (c) break;` (no `else`), `c` a comparison (`<`, `<=`, `>`,
/// `>=`) without side effects, and no `break` or `continue` of the loop in `b` (those of
/// nested loops and `switch` statements are theirs). It runs as `init; do { b } while (!c)`,
/// each iteration paying the test of the `if` as the test of the `do` loop. The exporter
/// writes it so (Lean `JStmt.doLoop`), and the certificate generator lowers it so.
struct BreakAtEnd {
  const clang::Expr* test = nullptr;  ///< `c`, the test that leaves the loop
  std::vector<const clang::Stmt*> body;  ///< `b`
};
std::optional<BreakAtEnd> breakAtEndLoop(const clang::ForStmt* fs, const clang::ASTContext& ctx);

/// `e` is `d + k` or `d - k` (also `k + d`), with `d` a division, shift, remainder or mask
/// (`y / c`, `y >> c`, `y % c`, `y & c`, not a constant) and `k` an integer constant, all of
/// the same signed type (not `bool`). Stored into a variable `x` of that type, it runs as
/// `x = d; x = x + k`, exact under the hypothesis of no signed overflow. The exporter writes
/// it so, and the certificate generator lowers it so (TPDB `realheapsort`: `j = (j+1)/2 - 1`).
struct DivPlus {
  const clang::BinaryOperator* div = nullptr;  ///< `d`
  std::int64_t k = 0;                          ///< the constant added (negative for `- k`)
};
std::optional<DivPlus> divisionPlus(const clang::Expr* e, const clang::ASTContext& ctx);

/// The updates of tracked variables inside `e` (`v++`, `--v`, `v = a`, `v += a`) that can run
/// before it, in this order, as statements of their own: `x = *p++` is `p = p + 1; x = <the value
/// read>`, `(t = a + b) > m ? m : t` is `t = a + b`, then `t > m ? m : t`. The conditions, for each:
///  - it is evaluated whenever `e` is: not in the right operand of `&&`, `||` nor in a branch of `?:`;
///  - every other mention of `v` in `e` is in the update's own right-hand side (read before it, as in
///    C), or in a right operand or branch whose left operand or condition has the update (C runs it
///    after the update). Any other mention would see the move (or is undefined behaviour in C);
///  - with a call elsewhere in `e` (C fixes no order between the two): `v` is local and the
///    right-hand side has no call and reads no global. No tracked local has its address taken.
/// The value of `v++` is then `v - 1`, that of the others `v`. An update that fails a condition
/// (`known` false: `p && (t = 1)`) is not moved: `v` gets any value of its type before `e`, and every
/// read of `v` in `e` (`reads`), like the update's own value, is any value. So is what follows `e`.
/// `value`: `e` is used as a value (a test, an initialiser), so it may itself be the update; else `e`
/// is a statement, and an update, a chained store or a comma at its top is lowered by the caller.
/// Empty: nothing to do. Nothing (nullopt): refused (a call inside an update that is not moved, or
/// a call next to an update of a global). `done`: updates and reads already treated. The exporter
/// and the certificate generator both use this function, so the checker's comparison does not test
/// it: it is part of the trusted translation (tests: `tests/c/minic.c`, `fuzz_bounds.py --updates`).
using Updates = std::set<const clang::Expr*>;
struct Update {
  const clang::Expr* e = nullptr;
  bool known = false;
  std::vector<const clang::Expr*> reads;
};
std::optional<std::vector<Update>> movableUpdates(const clang::Expr* e, bool value,
                                                  const std::function<bool(const clang::VarDecl*)>& tracked,
                                                  const Updates& done);
/// The left-hand side of an assignment, the operand of `++`/`--`; null for any other expression.
const clang::Expr* updateTarget(const clang::Expr* u);
/// Marks updates as moved while an expression is lowered.
struct MovedScope {
  Updates& set;
  std::vector<const clang::Expr*> added;
  explicit MovedScope(Updates& s, const std::vector<const clang::Expr*>& us = {}) : set(s) {
    for (const auto* u : us) add(u);
  }
  void add(const clang::Expr* u) {
    if (set.insert(u).second) added.push_back(u);
  }
  void add(const Update& u) {
    add(u.e);
    for (const auto* x : u.reads) add(x);
  }
  ~MovedScope() { for (const auto* u : added) set.erase(u); }
  MovedScope(const MovedScope&) = delete;
  MovedScope& operator=(const MovedScope&) = delete;
};

/// No mark while a list of statements is lowered: the branch of an `if` may hold what follows it,
/// so the same expression again (the next iteration of a loop whose first one is lowered apart),
/// where its updates have not run.
struct UnmovedScope {
  Updates& set;
  Updates saved;
  explicit UnmovedScope(Updates& s) : set(s) { saved.swap(set); }
  ~UnmovedScope() { saved.swap(set); }
  UnmovedScope(const UnmovedScope&) = delete;
  UnmovedScope& operator=(const UnmovedScope&) = delete;
};

/// The two parts of a loop test; `nested` empty: nothing to split.
struct SplitTest {
  std::vector<const clang::Expr*> top, nested;
};
/// `affine(e)`: the operand of a comparison is an affine value; `calls(e)`: it has a call or an
/// assignment.
SplitTest splitTest(const clang::Expr* test, const std::function<bool(const clang::Expr*)>& affine,
                    const std::function<bool(const clang::Expr*)>& calls);

/// The mini-C program of `def` (JSON `{"ret": r, "body": ...}`: the fragment `MiniC.JStmt`
/// of the Lean formalization, statements with `break`, `continue`, `return` and `switch`,
/// whose jump-free parts are `MiniC.MStmt`, and the return flag `r`), or the reason why
/// `def` is outside the fragment.
///
/// The translation is the trusted part of a validated certificate (theorem
/// `MiniC.validated_sound`), so it is meant to be read: it is syntactic, and every
/// construct it does not model exactly is either an unknown value (`other`: reads of
/// memory and of untracked variables, non-affine or possibly-wrapping arithmetic,
/// narrowing conversions), a statement that only costs (stores to memory or to untracked
/// variables), or a refusal (indirect calls, `goto`, `do` loops, aliased tracked
/// variables, ...). `break`, `continue`, `return` and `switch` are written as in C; their
/// meaning (`MiniC.JExec`) and their elimination with flag variables (`MiniC.elim`) are
/// in Lean, and the elimination is proved (`MiniC.validatedJ_sound`).
/// Signed arithmetic is exact: signed overflow is undefined behaviour, assumed absent.
struct Result {
  std::optional<std::string> json;
  std::string reason;
  bool graphOnly = false;  ///< see `Inputs::forGraph`
};
Result exportFunction(const clang::FunctionDecl* def, clang::ASTContext& ctx, const Inputs& in);

}  // namespace crosscheck::minic
