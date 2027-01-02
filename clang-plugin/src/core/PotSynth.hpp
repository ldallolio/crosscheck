// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// Potentials for a certificate: from an accepted certificate {pre} c {post} (Lean `check`),
// a certificate with potentials {pre; A} c {post; 0} (Lean `checkPot`, `checkPot_sound`),
// the potentials found by one integer linear program over the Farkas conditions of the
// rules (Paper I `prop:pot-rules`), as in Carbonneaux, Hoffmann and Shao's analysis. The
// assertions are those of the certificate, without the constraints on the logical variables
// of its loop potentials (`ghost`); the Farkas certificates are found afterwards by `farkas`.
// Untrusted: the checker decides.
#ifndef CROSSCHECK_CORE_POTSYNTH_HPP
#define CROSSCHECK_CORE_POTSYNTH_HPP

#include <cstdint>
#include <optional>
#include <set>
#include <string>
#include <map>
#include <vector>

#include "Cert.hpp"

namespace crosscheck::cert {

/// The `j` of a loop node without a logical variable of its own (the generator's potential
/// mode): its invariant mentions no loop ghost.
inline constexpr std::size_t kNoGhost = static_cast<std::size_t>(-1);

struct PotResult {
  PNode program;   ///< the certificate with potentials
  std::set<std::size_t> calls;  ///< the functions called
  bool clockStopped = false;    ///< a search was stopped by time: another machine may differ
  Pot potential;   ///< the potential at the entry: every execution costs at most it
  /// A number: the precondition bounds the potential at the entry by it (Lean
  /// `checkPot_num_le`), with the certificate of the comparison; none if a term is unbounded.
  std::optional<std::pair<std::uint64_t, QCert>> numeric;
  /// A divisor (Lean `MiniC.scaledValidated_sound`): the certificate proves `scale · cost <=
  /// potential`; `numeric` is then already divided by it.
  std::uint64_t scale = 1;
};

/// Only nodes that `synthesizePotentials` reads (no loops with cases, ...):
/// otherwise the potential mode lowers the function again for it.
bool potReadable(const Node& n);

/// The least `N` with `pre |- potential <= N` that the checker can be shown, term by term
/// (each `max(0, e)` by the largest value of `e`, each polynomial term by the product of the
/// largest values of its factors), with the certificate of the comparison (Lean
/// `qLe pre 0 potential (kq N)`); none if a term has no largest value. `potential` is flat
/// (`flatten`).
std::optional<std::pair<std::uint64_t, QCert>> numericBound(const Assn& pre, const Pot& potential);

/// The value of a potential with every variable at `v` times its weight (1 where none is given);
/// none for exponential terms (only to choose between two potentials)
std::optional<long double> potAt(const Pot& p, long double v, const std::vector<long double>& wsv = {},
                                 const std::vector<long double>& wlv = {});
using PotWeights = std::vector<std::pair<std::vector<long double>, std::vector<long double>>>;
PotWeights potWeights(const Assn& pre);
/// Whether the potential `p / d` is lower than `p0 / d0` at sample values of the variables
bool lowerAtPoints(const Pot& p0, std::uint64_t d0, const Pot& p, std::uint64_t d, const PotWeights& weights);

/// Supported nodes: skip, assignments, unknown values (with constraints), assumptions,
/// sequences, conditionals (`ite`, `iteEq`), `while`/`whileAnd` loops, weakenings and dead code; anything else
/// (calls without a constant contract, other loop forms) gives none, with the reason in `why`.
/// `contracts`: for each function number, the summary assumed of it (none: a call of it is not
/// supported). A call pays the callee's bound at its arguments (Lean `QPot.addCall`).
/// A function of a recursive group (Lean `RecCtx`): the group's functions with their ranks, and
/// the rank of the function certified. At each call of a function of the group, the rank of the
/// caller must be at least 1 and the callee's rank at the arguments below it (Lean
/// `rankGoals`): proved after the callee's precondition, in `preCerts`.
struct RecCtxC {
  std::vector<std::pair<std::size_t, Lin>> grp;
  Lin cur;
  /// Extra candidate terms of the potentials (those of the summary's bound at the entry).
  std::vector<Lin> terms;
  /// The summary's bound, as a limit for the potential at the entry: the linear search keeps
  /// it at most `cap.c + sum_j cap.co[j] max(0, vars[j])` term by term (each term
  /// `max(0, a vars[j] + d)` counted as `a max(0, vars[j]) + max(0, d)`; other terms left out).
  std::optional<SB> cap;
  std::vector<std::size_t> vars;
  /// The logical variables after the parameters' (`CallSummary::defs`), each as the expression of
  /// the parameters' variables it is equal to at the entry (`hi - lo`).
  std::vector<Lin> defTerms;
  /// Which of them is the rank, if one is (the first multiplier of the searches).
  std::optional<std::size_t> rankDef;
  Assn pre;  ///< the precondition, under which the polynomial search compares with `cap`
  /// Logarithms: the expressions `e` of the function's own terms `log2 max(1, e)` at the entry (its
  /// summary's logarithmic terms, e.g. `2 n`), and the summary's coefficient of each (the limit of
  /// the linear search).
  std::vector<Lin> logTerms;
  std::vector<std::uint64_t> capLg;
};

/// A certificate of `w + B <= A` (Lean `qLe`), if one is found.
std::optional<QCert> potLeCert(const Assn& P, std::uint64_t w, Pot B, Pot A);

std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why = nullptr,
                                              const std::vector<std::optional<CallSummary>>& contracts = {},
                                              const RecCtxC* rec = nullptr,
                                              const ArraysC* arrays = nullptr);

/// A segment of a graph certificate: a loop-free program `body` with its assertions, from `P`
/// with the potential of slot `A` to `Q` with the potential of slot `B`. Slot 0 is the
/// potential at the entry (under `pre`), slot 1 the potential 0.
struct SegC {
  NodeP body;
  Assn P;
  int A = 0;
  Assn Q;
  int B = 1;
};
struct SegResult {
  std::vector<PNodeP> progs;  ///< one per segment
  std::vector<Pot> pots;      ///< one per slot
  Pot potential;              ///< slot 0
  std::uint64_t scale = 1;    ///< the divisor of the potentials (Lean `GraphCert.scale`)
  std::optional<std::pair<std::uint64_t, QCert>> numeric;
  std::set<std::size_t> calls;
  bool clockStopped = false;
};
/// The potentials of every slot at once, by the searches of `synthesizePotentials` over the
/// obligations of all segments (one linear program; Lean `checkPot` on each segment).
/// `loopTerms`, `testTerms`: candidate terms of the potentials (the tests of the graph's loops,
/// of its other tests), as those of loops and conditionals in a structured program. `light`:
/// without products of multipliers, parameters times a potential, and exponential terms.
std::optional<SegResult> synthesizeSegments(const std::vector<SegC>& segs, int nslots, const Assn& pre,
                                            std::string* why,
                                            const std::vector<std::optional<CallSummary>>& contracts,
                                            const std::vector<Lin>& loopTerms = {},
                                            const std::vector<Lin>& testTerms = {}, bool light = false,
                                            const std::vector<Lin>& constTerms = {},
                                            const std::vector<Lin>& onlyTerms = {},
                                            const std::vector<int>& loopDepths = {}, bool relaxed = false,
                                            const RecCtxC* rec = nullptr);

/// Whether some cycle of segments of positive cost can go on for ever. Either it brings a state back to itself: a state `s` that
/// satisfies the assertion where the cycle starts, and values for what the cycle reads as unknown,
/// after which every variable has its value again. Then a potential `P` would need `P(s) >= w + P(s)`
/// with `w > 0`: no certificate with these assertions exists, whatever the shape of its potentials
/// (a loop on floating-point values, or that waits for memory to change). Or a cycle that moves
/// variables by constants and can be taken 10^15 times from a state of numbers up to 10^10 (a loop whose
/// limit is a value that is not followed: `i < p->n` where `p->n` is any value at each test): the limits
/// of the loop's tests are linear, so nothing ends it. The first answer yes is exact (a model of Z3
/// over the integers), the second up to these numbers; no means only that none was found within the limits (`kCycleChecks`
/// queries, limited in work). A call leaves any value in what its
/// summary says it may write, and costs at least the constant of its bound, which the potential must pay.
/// Segments with calls without a summary, arrays or frames are not followed.
bool mayRepeatForever(const std::vector<SegC>& segs, int nslots,
                      const std::vector<std::optional<CallSummary>>& contracts = {});

/// Graph certificates, the refinement for precision: while one lives, the terms of loop tests with
/// the same linear part and different constants are kept apart (`20 - f` and `8 - f` of two loops
/// over `f`), where the first searches keep one of them; each loop term less one is a term too, and
/// a matched term of smaller constant is credited with what it loses (`3 - f` against `4 - f` after
/// `f < 4`).
/// The logarithm of a quotient, `floor(log_base floor(first / second))`.
struct LogQuot {
  Lin first, second;
  std::int64_t base = 2;
  bool operator==(const LogQuot&) const = default;
};
/// Graph certificates: while one lives, the logarithms `log2 max(1, e)` of `terms` are candidate
/// terms of the potentials (what loops divide by a constant, and its value before the division).
struct LogTermsScope {
  /// `terms`: numerators and denominators (`1` for the logarithm of a form), and the bases
  explicit LogTermsScope(const std::vector<LogQuot>& terms);
  ~LogTermsScope();
  LogTermsScope(const LogTermsScope&) = delete;
  LogTermsScope& operator=(const LogTermsScope&) = delete;
};
/// Graph certificates: while one lives, the search with products also has these products (each a
/// list of factors) wherever their variables have values: the shapes that summing the inner loops'
/// counts over the enclosing loops gives (`nestShapes` in `GraphCert.cpp`).
struct NestShapesScope {
  explicit NestShapesScope(const std::vector<std::vector<Lin>>& shapes);
  ~NestShapesScope();
  NestShapesScope(const NestShapesScope&) = delete;
  NestShapesScope& operator=(const NestShapesScope&) = delete;
};
/// Graph certificates: while one lives, the search looks only for potentials with these products (factors
/// that are maxima of several loop terms, `Lin::alts`, or logarithms times loop terms) and up to `terms` of
/// the loops' terms besides.
struct MaxTermsScope {
  explicit MaxTermsScope(const std::vector<std::vector<Lin>>& shapes, std::size_t terms = 4);
  ~MaxTermsScope();
  MaxTermsScope(const MaxTermsScope&) = delete;
  MaxTermsScope& operator=(const MaxTermsScope&) = delete;
  const std::vector<std::vector<Lin>>* old;
};
/// Graph certificates: while one lives, the searches are the linear ones only (the refinement's
/// copies by the signs of loop tests, tried for precision after a certificate is found).
struct LinearOnlyScope {
  LinearOnlyScope();
  ~LinearOnlyScope();
  LinearOnlyScope(const LinearOnlyScope&) = delete;
  LinearOnlyScope& operator=(const LinearOnlyScope&) = delete;
  bool was;
};
/// A last attempt of a graph certificate, when the others found none: terms over every variable assigned on all
/// paths to a slot (not only those with a fact there), and the variables that reach the loops' counters
/// through assignments and divisions. Not before: a product found first kept a linear bound from
/// being found (test `onePhase`).
struct LateTermsScope {
  LateTermsScope();
  ~LateTermsScope();
  LateTermsScope(const LateTermsScope&) = delete;
  LateTermsScope& operator=(const LateTermsScope&) = delete;
};
/// Graph certificates: the guards of the loops (`guards`, each `limit - counter`, with the number of
/// loops around its own, `depths`) for a small first search for products, loop by loop.
struct LoopGuardsScope {
  LoopGuardsScope(const std::vector<Lin>* guards, const std::vector<int>* depths);
  ~LoopGuardsScope();
  LoopGuardsScope(const LoopGuardsScope&) = delete;
  LoopGuardsScope& operator=(const LoopGuardsScope&) = delete;
  const std::vector<Lin>* oldG;
  const std::vector<int>* oldD;
};
void loopwiseReset();   ///< forgets that the search loop by loop found potentials
bool loopwiseFound();   ///< whether it has since then
/// Graph certificates: while one lives, a search with the shapes of `NestShapesScope` may have up
/// to `kRefitWeights` unknowns, not `kNestWeights` (the last retry of a function without a
/// certificate, whose size products are few but whose programs are large; limited by work).
struct LargeNestScope {
  /// `flows`: also programs by flows of up to twice that size.
  explicit LargeNestScope(bool flows = false);
  ~LargeNestScope();
  LargeNestScope(const LargeNestScope&) = delete;
  LargeNestScope& operator=(const LargeNestScope&) = delete;
  bool was, wasFlows;
};
/// How many searches of this thread so far were stopped by a clock (the emergency stops, far above
/// the work limits): the refinement for precision skips its costlier attempts where they occur.
std::uint64_t searchClockStops();
/// Graph certificates: while one lives, the linear search takes whole coefficients only when they
/// cost no more than its fractions, which otherwise become the certificate's divisor.
struct FractionsScope {
  FractionsScope();
  ~FractionsScope();
  FractionsScope(const FractionsScope&) = delete;
  FractionsScope& operator=(const FractionsScope&) = delete;
  bool was;
};
/// Whether a linear search of this thread took whole coefficients that cost more than its
/// fractions since the flag was last cleared (`clear`: and clears it).
bool wholeLost(bool clear);
/// While one lives (nested ones share it), the polynomial search reuses the answer of a linear
/// program it solved before when it builds the same program again with the same limits: the
/// refinements of a graph certificate often do. Only the time changes. Cleared when the outermost
/// one ends.
struct RefitCacheScope {
  RefitCacheScope();
  ~RefitCacheScope();
  RefitCacheScope(const RefitCacheScope&) = delete;
  RefitCacheScope& operator=(const RefitCacheScope&) = delete;
};
struct LoopConstsScope {
  LoopConstsScope();
  ~LoopConstsScope();
  LoopConstsScope(const LoopConstsScope&) = delete;
  LoopConstsScope& operator=(const LoopConstsScope&) = delete;
};
/// Graph certificates: while one lives, products of two loop terms also in larger programs, and
/// preferred without numbers when lower at sample values.
struct LargePairsScope {
  /// `moreTerms`: with up to 12 terms instead of 8, in programs twice as large.
  explicit LargePairsScope(bool moreTerms = false);
  ~LargePairsScope();
  LargePairsScope(const LargePairsScope&) = delete;
  LargePairsScope& operator=(const LargePairsScope&) = delete;
};
/// Whether a search since the last reset would have been different under a `LargePairsScope`.
bool pairsWanted(bool reset = false);
/// Whether a search since the last reset left out terms that `LargePairsScope(true)` takes.
bool termsCut(bool reset = false);
/// Graph certificates, the refinement for precision tried again when the first gives nothing lower:
/// while one lives, a term of unknown sign may be paid by any larger term of the larger potential,
/// `max(0, e) <= max(0, e')` for `e <= e'` (`x - y` below `x` with `y >= 1`), not only by a term
/// with its linear part (which forces that term at a loop's head).
struct DominanceScope {
  DominanceScope();
  ~DominanceScope();
  DominanceScope(const DominanceScope&) = delete;
  DominanceScope& operator=(const DominanceScope&) = delete;
};
/// Graph certificates: while one lives, the variables of `vals` (each only ever holds one constant
/// in the function) are those constants in the candidate terms of the searches.
struct ConstVarsScope {
  explicit ConstVarsScope(const std::vector<std::pair<std::size_t, std::int64_t>>& vals);
  ~ConstVarsScope();
  ConstVarsScope(const ConstVarsScope&) = delete;
  ConstVarsScope& operator=(const ConstVarsScope&) = delete;
};
/// Graph certificates, the search by parts: while one lives, the linear search takes the potentials
/// of the listed slots as given (those of the later part, found first), and its objective counts the
/// entry's terms over variables of known values (`entry`) by their value there.
/// A linear potential (constant, `max(0, e)` and logarithmic terms) multiplied by `f`, its numbers
/// below 2^62; false (and `x` unchanged) for any other potential or a larger number.
bool scalePotBy(Pot& x, std::uint64_t f);

struct FixedSlotsScope {
  /// `units`: the weights counted in units of 1/units (a divisor shared with the later part)
  /// `seen`: the variables some fact constrains where runs enter; a term over another one (not yet
  /// assigned there) has no value there, and the objective counts it as dear
  FixedSlotsScope(const std::map<int, Pot>& fixed, const std::map<std::size_t, std::int64_t>& entry,
                  std::uint64_t units = 1, const std::set<std::size_t>* seen = nullptr);
  ~FixedSlotsScope();
  FixedSlotsScope(const FixedSlotsScope&) = delete;
  FixedSlotsScope& operator=(const FixedSlotsScope&) = delete;
};
/// Graph certificates: the light attempts (copies by signs, refinement), when their search fails,
/// try a linear search again with the open signs split as cases before any term is matched.
/// While a scope lives: `Off`, not tried (a first pass over the tests to split on); `Only`, tried
/// alone, without the usual searches (the second pass, once every test failed in the first).
enum class SignSplit { Retry, Off, Only };
struct SignSplitScope {
  explicit SignSplitScope(SignSplit mode);
  ~SignSplitScope();
  SignSplitScope(const SignSplitScope&) = delete;
  SignSplitScope& operator=(const SignSplitScope&) = delete;
};

}  // namespace crosscheck::cert

#endif
