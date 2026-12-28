// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// Cost certificates in the format checked by the verified Lean checker
// (formalization/ImperativeOptimization/CheckerCore.lean, soundness theorem
// `Checker.check_sound`; format: docs/certificate-format.md).
//
// Everything is dense integer data, exactly as in Lean: a constraint `Lin` is
// `sum sv[i]*x_i + sum lv[j]*gamma_j + c <= 0` over program variables `x_i` and
// logical variables `gamma_j`. Where the checker compares lists syntactically
// (assignments, loop pre/postconditions), this file reproduces the checker's own
// vector operations (`vadd`, `vsmul`, `unit`, `Lin.subst`, `toLin`, `negLin`,
// `ghost`) so that the lists coincide element by element, trailing zeros included.
//
// Nothing here needs to be trusted: a certificate that is wrong is rejected by
// the checker. This layer is independent of Clang.
#ifndef CROSSCHECK_CORE_CERT_HPP
#define CROSSCHECK_CORE_CERT_HPP

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace crosscheck::cert {

using Vec = std::vector<std::int64_t>;

/// `sum sv[i]*x_i + c` (Lean `PExp`).
struct PExp {
  Vec sv;
  std::int64_t c = 0;
};

/// `sum sv[i]*x_i + sum lv[j]*gamma_j + c <= 0` (Lean `Lin`).
struct Lin {
  Vec sv, lv;
  std::int64_t c = 0;
  bool operator==(const Lin& o) const { return sv == o.sv && lv == o.lv && c == o.c; }
};

using Assn = std::vector<Lin>;

/// Symbolic bound `c + sum co[j] * max(0, gamma_j)` over the logical variables (Lean
/// `SB`). A constant converts implicitly.
/// A quadratic term `a * max(0, gamma_i) * max(0, gamma_j)` (Lean `SB.q`).
struct QT {
  std::uint64_t a = 0;
  std::size_t i = 0, j = 0;
  bool operator==(const QT& o) const { return a == o.a && i == o.i && j == o.j; }
};
struct SB {
  std::uint64_t c = 0;
  std::vector<std::uint64_t> co;
  std::vector<QT> q;  ///< quadratic terms (products of logical variables)
  SB() = default;
  SB(std::uint64_t v) : c(v) {}  // NOLINT: constants are bounds
  bool constant() const;
  bool operator==(const SB& o) const;
};
SB operator+(const SB& a, const SB& b);
/// Componentwise maximum (an upper bound of both, for every valuation).
SB smax(const SB& a, const SB& b);
SB scale(std::uint64_t k, const SB& a);
/// Componentwise `<=`, the quadratic terms of `a` a subsequence of those of `b` (Lean `SB.le`).
bool sbLe(const SB& a, const SB& b);
/// The product of two linear bounds (Lean `SB.mul`, with `crossQ` over the coefficient
/// lists as the certificate writes them: trailing zeros removed).
/// `trimB = false` keeps `b.co` as it is (the `kl` of a loop node is written untrimmed).
SB sbMul(const SB& a, const SB& b, bool trimB = true);
/// `a.c + sum a.co[j] * v[j]` for natural values `v`.
std::uint64_t sbAt(const SB& a, const std::vector<std::uint64_t>& v);
/// Readable form, e.g. `5 + 7*max(0,g1)`.
std::string sbString(const SB& a, const std::vector<std::string>& gammaNames = {});

/// Farkas certificate `(mu, lam)` for `premises |- goal` (Lean `entails1`).
struct Farkas {
  std::uint64_t mu = 1;
  std::vector<std::uint64_t> lam;
};

// --- the checker's vector operations, reproduced exactly ---------------------
Vec vadd(const Vec& a, const Vec& b);
Vec vsmul(std::int64_t k, const Vec& a);
Vec unitVec(std::size_t i);
std::int64_t coeff(const Vec& a, std::size_t i);
Lin toLin(const PExp& g);      ///< the test `g <= 0` as a constraint
Lin negLin(const PExp& g);     ///< its negation over the integers: `1 - g <= 0`
Lin nonnegLin(const PExp& g);  ///< `-g <= 0` (Lean `nonnegLin`)
Lin neLin(const PExp& g);      ///< `1 - g <= 0`, i.e. `g >= 1` (Lean `neLin`)
Lin neNegLin(const PExp& g);   ///< `g + 1 <= 0`, i.e. `g <= -1` (Lean `neNegLin`)
Lin subst(const Lin& e, std::size_t x, const PExp& a);  ///< `e[a/x]`

/// A cell (Lean `Cell`): the variable `code` stands for the element `idx` of the array `arr`.
struct CellC {
  std::size_t code = 0;
  std::size_t arr = 0;
  PExp idx;
  /// The denominator of a quotient (`arr == kQuotArr`: the cell stands for `floor(max(0, idx) /
  /// max(1, den))`, Lean `Cell.den`), or of a logarithm cell of the search (`log2 (idx / den)`); `1`
  /// for the cells of arrays, which therefore move as their index does.
  PExp den{{}, 1};
  std::int64_t base = 2;  ///< of a logarithm cell: the logarithm's base
};
/// The array number that marks a quotient.
inline constexpr std::size_t kQuotArr = static_cast<std::size_t>(-3);
/// A property assumed of the arrays for every index `j` (Lean `ArrPre`): slot 0 of the program
/// variables of `guards` and `fact` is `j`, slot `i + 1` the element `j + elems[i].second` of the
/// array `elems[i].first`; their logical variables are the function's.
struct ArrPreC {
  std::vector<std::pair<std::size_t, std::int64_t>> elems;
  std::vector<Lin> guards;
  Lin fact;
};
/// The arrays of a function (Lean `ACtx`), with their names.
struct ArraysC {
  std::vector<std::string> names;
  std::vector<CellC> cells;
  std::vector<ArrPreC> pres;
  bool empty() const { return cells.empty() && pres.empty(); }
  bool hasQuot() const {
    for (const CellC& c : cells)
      if (c.arr == kQuotArr) return true;
    return false;
  }
  /// The index mentions no cell (an index of a cell must not: Lean `ACtx.wf`).
  bool noCellIndex(const PExp& i) const {
    for (const CellC& c : cells)
      if (c.code < i.sv.size() && i.sv[c.code] != 0) return false;
    return true;
  }
};
/// The cells whose index mentions `x` (Lean `ACtx.dep`).
std::vector<CellC> depCells(const ArraysC& ac, std::size_t x);
/// After `x := a`, the cell that `c` was before (Lean `ACtx.partner`), if any.
std::optional<CellC> partnerCell(const ArraysC& ac, std::size_t x, const PExp& a, const CellC& c);
/// Lean `Lin.substA`: `e[a/x]` with each cell whose index mentions `x` moved to its partner.
Lin substA(const ArraysC& ac, const Lin& e, std::size_t x, const PExp& a);
/// Lean `Lin.substOk`: every cell of `e` whose index mentions `x` has a partner.
bool substOk(const ArraysC& ac, const Lin& e, std::size_t x, const PExp& a);
/// Lean `Lin.freeA`: `e` depends on `x` neither directly nor through a cell.
bool freeA(const ArraysC& ac, const Lin& e, std::size_t x);
/// `p` with `x` and the cells whose index mentions `x` eliminated.
Assn eliminateA(const ArraysC& ac, const Assn& p, std::size_t x);
/// The arrays of the function being lowered or searched, if any: while they are set, `subst` is
/// Lean `Lin.substA` and `eliminate` also forgets the cells whose index mentions the variable.
const ArraysC* currentArrays();
struct ArraysScope {
  const ArraysC* prev;
  explicit ArraysScope(const ArraysC* a);
  ~ArraysScope();
};
/// `eliminate` without the cells.
Assn eliminatePlain(const Assn& p, std::size_t x);
/// Lean `Lin.slots`: `f` with the expressions `sl` for its program-variable slots.
Lin slotsLin(const Lin& f, const std::vector<PExp>& sl);
Lin ghost(const PExp& pot, std::size_t j, std::int64_t extra);  ///< `pot - gamma_j + extra <= 0`
Lin ghostMul(const PExp& pot, std::size_t j, std::uint64_t b);  ///< `b*pot - gamma_j <= 0` (Lean `ghostMul`)
Lin growEntry(const PExp& pot);                                  ///< `1 - pot <= 0` (Lean `growEntry`)
Lin ghostLow(const PExp& pot, std::size_t j);
Lin upLo(const PExp& pot, std::size_t j, std::int64_t k);                       ///< `k - pot - gamma_j <= 0` (Lean `upLo`)
Lin upHi(const PExp& pot, std::size_t j, std::int64_t k, std::int64_t extra);   ///< `pot + gamma_j - k + extra <= 0` (Lean `upHi`)                    ///< `gamma_j - pot <= 0` (Lean `ghostLow`)
Lin ghostGrow(const PExp& pot, std::size_t j, std::uint64_t b);  ///< `b*gamma_j - pot <= 0` (Lean `ghostGrow`)
/// floor(log_b n) and the iterations of a loop whose potential is divided or multiplied by b (Lean
/// `downIters b 0 k`, `upIters b 0 k`, both equal to this count for c = 0).
std::uint64_t ilog(std::uint64_t b, std::uint64_t n);
std::uint64_t logIters(std::uint64_t b, std::int64_t k);

// --- reasoning (rational; results are checked by the Lean checker) -----------
/// Is the conjunction satisfiable over the rationals? "Unknown" counts as yes.
bool feasible(const Assn& p);
/// Number of Z3 problems solved by this module so far (feasibility, Farkas, bounds): a
/// measure of the generator's work that does not depend on the machine.
std::uint64_t& z3Calls();

/// The generator's queries (`feasible`, `farkas`, `upperBound`) in this thread: how many
/// were asked, and the work of those that went to Z3 (premises + 1 each; an answer from
/// the cache costs none). Work, not time, so that a limit on it gives the same result
/// on every machine and under any load.
/// With `limit` set (not 0), once `work` reaches it every query not in the cache is
/// answered "not proved" (no certificate, infeasible not shown, no bound) without Z3, and
/// `spent` is set: the generator then fails, on every machine at the same point.
struct CertStats {
  std::uint64_t queries = 0;
  std::uint64_t work = 0;
  std::uint64_t limit = 0;
  bool spent = false;
};
CertStats& certStats();
/// Integer Farkas multipliers for `p |- g`, if `g` follows rationally from `p`.
std::optional<Farkas> farkas(const Assn& p, const Lin& g);
/// `g e + c <= 0` with `g > 1` the gcd of the coefficients and `c` not a multiple of `g`,
/// rounded over the integers to `e + ceil(c / g) <= 0` (one Chvatal-Gomory rounding, which
/// `farkas` and the checker justify); nothing when no rounding applies.
std::optional<Lin> tightened(const Lin& e);
/// One certificate per goal, or nothing if one goal does not follow.
std::optional<std::vector<Farkas>> farkasAll(const Assn& p, const Assn& goals);
/// The least integer `k` with `p |- e - k <= 0` (rational maximum, rounded up),
/// for `e` over program variables only. No value if `e` is unbounded.
std::optional<std::int64_t> upperBound(const Assn& p, const PExp& e);
/// Fourier-Motzkin elimination of the program variable `x` (exact over the
/// rationals; the result is capped in size, which only weakens it).
Assn eliminate(const Assn& p, std::size_t x);
/// Removes trivial and duplicate constraints, divides by the gcd, trims zeros.
Assn normalize(const Assn& p);
/// Is `x` mentioned (with a non-zero coefficient) by a constraint of `p`?
bool mentions(const Assn& p, std::size_t x);

// --- certificates --------------------------------------------------------------
struct Node;
using NodeP = std::shared_ptr<const Node>;

/// One case of a loop with cases (`Node::WhileCases`): its body, checked from `pre` to `post`,
/// its potential, and the facts `F` it is given by the loop test.
struct CaseBody {
  NodeP body;
  std::vector<Lin> pre, post;
  PExp pot;
  std::vector<Lin> F;
};

/// A fact about quotients (Lean `QuotRule`): `NonNeg` `0 <= c`; `Le` `a c + k <= c2`; `Ub` `c <= k`;
/// `Mul` `a c <= numerator of c`; with the Farkas certificates of its conditions.
struct QuotRuleC {
  enum Kind { NonNeg, Le, Ub, Mul } kind = NonNeg;
  std::size_t c = 0, c2 = 0;
  std::int64_t a = 0, k = 0;
  std::vector<Farkas> certs;
};
/// The rule with its certificates under `P`, if its conditions are proved.
std::optional<QuotRuleC> proveQuot(const ArraysC& ac, const Assn& P, QuotRuleC r);
/// The fact it gives (Lean `QuotRule.fact`).
Lin quotFactLin(const ArraysC& ac, const QuotRuleC& r);

/// A node of the Lean type `ACmd`. The kinds `WhileNe`, `WhileNeD`, `WhileOr` and `WhileCase`
/// are the generator's own: since 2026-12-06 the checker has one node for loops with cases,
/// `whileP`, and the JSON writer turns each of them into it (`asWhileP` in `Cert.cpp`).
struct Node {
  enum Kind { Skip, Assign, Havoc, HavocC, Seq, Ite, IteEq, While, WhileAnd, WhileLog, WhileGrow, WhileUp, WhileNe, WhileNeD, WhileOr, WhileCase, Assume, Weaken, Dead, Call, WhileCases, Frame, Read, ArrFact, QuotFact } kind = Skip;
  /// Frame (certificates with potentials only, Lean `PCmd.frame`): `c1`, then the variables
  /// `keep` put back; `mid` is what is known after `c1`, `post` after the frame.
  std::vector<std::size_t> keep;

  std::uint64_t w = 0;          // Assign, Havoc, Ite, While
  std::size_t x = 0;            // Assign, Havoc
  PExp a;                       // Assign: expression; Ite, While: test `g <= 0`
  std::vector<PExp> gs;         // WhileAnd: the conjuncts of the test; HavocC, Assume: the constraints
  Assn mid;                     // Seq
  SB b1, b2;                    // Seq, Ite: bounds of the parts; While: Wb in b1
  Assn inv;                     // While
  PExp pot;                     // While
  std::uint64_t d = 1;          // While; WhileLog: the base b
  std::int64_t k = 0;           // While: constant part of the entry bound
  std::vector<std::uint64_t> kl; // While: symbolic part of the entry bound (may be empty)
  std::size_t j = 0;            // While
  Farkas posCert;               // While
  Assn pre, post;               // Weaken: P', Q'
  std::vector<Farkas> preCerts, postCerts;  // Weaken; Call: callee precondition, argument bounds
  SB bound;                     // Weaken: B'
  std::size_t f = 0;            // Call: index of the callee in the program
  std::vector<PExp> inst;       // Call: the callee's logical variables, as expressions
  std::vector<SB> ubs;          // Call: bounds of `inst`
  Farkas deadCert;              // Dead
  PExp ne;                      // WhileNe, WhileNeD: the disequality `ne != 0` of the test (`gs`: the rest)
  Farkas sgnCert;               // WhileNe: `inv |- ne >= 0`; IteEq: the sign of `a` (`hasNe`, `sT`)
  Farkas negCert;               // WhileNeD: the potential positive given `ne <= -1` (posCert: `ne >= 1`);
                                // WhileOr: given `gs2` (posCert: given `gs`)
  std::vector<PExp> gs2;        // WhileOr: the second alternative of the test `gs || gs2`
  // WhileCase (a potential per case of `a <= 0`, Lean `whileCase`): `a` the case, `gs` the
  // rest of the test, `pot`/`pot2` the potentials of the cases `a <= 0` / `a >= 1`, `hasNe`
  // and `ne` the disequality of the test, `sT`/`sF` its sign in each case (true: `ne >= 0`)
  // with `nT`/`nF`, `posCert`/`negCert` the positivity of each potential, `QT`/`QF` the
  // bodies' postconditions (in `pre`/`post`), `iT`/`iF` the invariant from them, `tr` the
  // four transitions (TT, TF, FT, FF), `startT` the case of the entry; bodies `c1`, `c2`.
  PExp pot2;
  bool hasNe = false, sT = true, sF = true, startT = true;
  Farkas nT, nF;
  std::vector<Farkas> iT, iF;
  Farkas tr[4];
  // IteEq (`if (a = 0) c1 else c2`, Lean `iteEq`): `hasNe` when the else branch is given
  // the sign of `a` left by the disequality, `sT` true for `a >= 1` (the precondition gives
  // `a >= 0`), false for `a <= -1`, proved by `sgnCert`.
  // WhileCases (Lean `whileP`, any number of cases): the cases are the sign combinations of
  // `forms` (case `c`: bit `i` set where `forms[i] >= 1`), each in `cases`; `entryP` is the
  // precondition of the loop.
  std::vector<PExp> forms;
  std::vector<CaseBody> cases;
  /// WhileCases with a test `a || b`: each alternative, its comparisons `g <= 0` and possibly a
  /// disequality `e != 0` (then `gs` and `ne` are not used).
  std::vector<std::pair<std::vector<PExp>, std::optional<PExp>>> orTest;
  std::vector<Lin> entryP;
  /// Weaken: an end of the body of a case of a loop with cases (Lean `checkEnd`): the writer
  /// proves the invariant and the transitions from its postcondition.
  bool isEnd = false;
  NodeP c1, c2;                 // children (Seq, Ite, IteEq: both; While, Weaken, Dead: c1; WhileNeD:
                                // the bodies given `ne >= 1` (c1) and `ne <= -1` (c2))
  /// Read (Lean `read`): `x := arr[a]`. ArrFact (Lean `arrFact`): the array property `pre` (its
  /// number in `arr`) at the index `a`, its elements the cells `cells`, its guards proved by
  /// `preCerts`; `post` is the assertion with the fact added. Certificates with potentials only.
  std::size_t arr = 0;
  std::vector<std::size_t> cells;
  std::vector<QuotRuleC> rules;  ///< QuotFact (Lean `quotFact`)
};

/// The bound of a `while` node with a constant entry bound `k`: `floor(k/d) * (w + Wb) + w`
/// (Lean `loopBoundOk`, first case).
SB whileBound(std::int64_t k, std::uint64_t d, std::uint64_t w, const SB& wb);
/// The bound of a `while` node with a symbolic entry bound `k + kl.gamma` and a constant
/// body bound `wb`: the least `B` with `w <= B.c`, `(w+wb)*k <= d*(B.c - w)` and
/// `(w+wb)*kl <= d*B.co` (Lean `loopBoundOk`, second case).
/// The bound of an amortised loop (Lean `triOk`): constant entry bound `k`, decrease `d`,
/// test cost `w`, body bound `a + c * gamma_j` (the potential before the body):
/// `N (w + a) + c (N k - d N (N-1)/2) + w` with `N = floor(k/d)`; none on overflow.
std::optional<std::uint64_t> triBound(std::int64_t k, std::uint64_t d, std::uint64_t w,
                                      std::uint64_t a, std::uint64_t c);
/// The bound of an amortised loop whose iterations cost more as the potential falls (Lean
/// `upOk`, node `whileUp`): body bound `a + c * gamma_j` with `gamma_j = k - pot` before the
/// body: `N (w + a) + c (N k - d N (N+1)/2) + w` with `N = floor(k/d)`; none on overflow.
std::optional<std::uint64_t> upBound(std::int64_t k, std::uint64_t d, std::uint64_t w,
                                     std::uint64_t a, std::uint64_t c);
SB whileBoundSym(std::int64_t k, const std::vector<std::uint64_t>& kl, std::uint64_t d,
                 std::uint64_t w, std::uint64_t wb);

/// A symbolic upper bound `k + sum kl[j] * gamma_j` (kl >= 0) of `e` under `p`, by
/// Fourier-Motzkin projection on `e` (kept in the scratch variable `t`) and the logical
/// variables. Only bounds that mention a logical variable and have integer coefficients
/// are returned (constant bounds are found by `upperBound`).
/// Only the logical variables from `lo` to `gammas - 1` may occur (the parameters' values,
/// or the potentials of enclosing loops).
std::optional<std::pair<std::int64_t, std::vector<std::uint64_t>>>
symbolicUpper(const Assn& p, const PExp& e, std::size_t t, std::size_t gammas, std::size_t lo = 0);
/// The least `a >= 1` such that `a*e` has such a bound with integer coefficients (0: none).
std::int64_t symbolicScale(const Assn& p, const PExp& e, std::size_t t, std::size_t gammas);

/// The variables a certificate's program may modify (Lean `writes`); `mods[f]` are the
/// declared variables of function `f`.
std::vector<std::size_t> writes(const Node& n, const std::vector<std::vector<std::size_t>>& mods);
/// For a loop with cases (written as Lean `whileP`): nothing if every certificate of the node is
/// found, else what is missing.
std::optional<std::string> whilePProblem(const Node& n);
/// The program ends in ends of a case (`Node::isEnd`): an end, a sequence whose last part has
/// ends, or a conditional whose branches have ends or are dead code (at least one with ends).
bool hasEnds(const Node& n);

/// A function of a program certificate (Lean `FunCert`); no body: an assumed contract.
struct FunJson {
  std::string name;
  Assn pre, post;
  SB bound;
  std::vector<std::size_t> mods;
  NodeP body;
  /// The function as a mini-C program (JSON of `MiniC.MStmt`), if exported, or why not.
  std::optional<std::string> source;
  std::string sourceRefused;
  /// The body has a callee's code copied into it (inlined): a certificate with potentials of it
  /// cannot be compared with its source, which calls the callee.
  bool inlines = false;
  /// The arrays it reads (cells and assumed properties), for certificates with potentials.
  std::shared_ptr<const ArraysC> arrays;
};

/// JSON of one program certificate (format version 2).
std::string programJson(const std::string& name, const std::vector<std::string>& variables,
                        const std::vector<FunJson>& functions,
                        const std::vector<std::string>& responses = {});

/// A response-time claim (JSON): `task` completes within `R` under the handlers
/// (function name, minimum inter-arrival time, overhead per activation).
std::string responseJson(const std::string& task,
                         const std::vector<std::tuple<std::string, std::uint64_t, std::uint64_t>>& handlers,
                         std::uint64_t R);

/// The least `R >= C` with `C + sum_k c_k * ceil(R / T_k) <= R`, by the usual iteration
/// (Lean `Interrupts.rtaSearch`), or none above `limit`.
std::optional<std::uint64_t> responseTime(std::uint64_t C,
                                          const std::vector<std::pair<std::uint64_t, std::uint64_t>>& handlers,
                                          std::uint64_t limit = std::uint64_t(1) << 60);

/// The whole file around program certificates produced by `programJson`.
std::string fileJson(const std::vector<std::string>& programs);

// --- Certificates with potentials (Lean `PCmd`, `checkPot`, theorem `checkPot_sound`) -------
// Format `crosscheck-potential-certificates`, version 1 (docs/certificate-format.md).

struct CaseTreeC;

/// Lean `ExCert`: how one exponential term of the smaller potential is compared with the one of
/// the same rank of the larger. `cmp`: the same base, the same exponent or one step down
/// (`step`: `e_B <= e_A - 1`, certificate `ce`; `e_A >= 1`, certificate `one`), `p_B <= p_A` or
/// `p_B <= b p_A` (`p`, a tree of cases). Otherwise `split`: `A`'s term counts as its `p` in `A`'s base if `relA`;
/// `B`'s term counts as `b^E p_B` in `B`'s base when `e_B <= E` (`relB`), or is `0`.
struct ExCert {
  bool cmp = true;
  bool step = false;
  Farkas ce, one;
  std::shared_ptr<const CaseTreeC> p;
  bool relA = false;
  std::optional<std::pair<std::uint64_t, Farkas>> relB;
};

/// Lean `CaseTree`: a comparison of polynomial potentials, by cases on the signs of affine
/// expressions; at a leaf, a certificate `n (A - w - B) = sum c * product of facts` (Lean
/// `handelmanOk`), at a dead leaf the same for `-1`.
struct CaseTreeC {
  enum Kind { Leaf, Dead, Split, Fix } kind = Leaf;
  Lin e;                                                   ///< Split, Fix
  bool sgn = true;                                         ///< Fix: `e >= 0` (true) or `e <= 0`
  std::uint64_t n = 1;                                     ///< Leaf, Dead, Fix
  std::uint64_t r = 0;                                     ///< Leaf, Dead, Fix: the slack, below `n`
  std::vector<std::pair<std::uint64_t, std::vector<std::size_t>>> cs;  ///< Leaf, Dead, Fix
  /// Leaf, when they do not all fit in 64 bits: `n`, `r` and the weights of `cs` in decimal.
  std::vector<std::string> big;
  std::shared_ptr<const CaseTreeC> pos, neg;               ///< Split; Fix: `pos`, the rest
};

/// Lean `QCert`: a comparison of potentials, as polynomials (`poly`), or, with exponential terms,
/// one comparison per exponential term (`ex`) and the linear parts (`base`, a tree of cases).
/// Lean `LgCert`: how one logarithmic term of the smaller potential compares with the one of the
/// larger at the same position (`x / d` the smaller's quotient, `y / d'` the other's; written for base
/// 2, else with the powers of the terms' common base): `Up`
/// (`x <= 2^k y`, and `d' <= d` by `d1` unless the same form: costs `k` times its coefficient),
/// `Down` (`2^(k-b) x <= y` and `2^k <= y`; unless `b = 0` and the same form, `2^b d' <= d` and
/// `2^b <= d` by `d1`, `d2`; unless `d' = 1`, `2^k d' <= y` by `cy`: frees `k` times its
/// coefficient), `Bound` (`x <= 2^(k+1) - 1`: costs `k` times its coefficient).
struct LgCertC {
  enum Kind { Up, Down, Bound } kind = Up;
  std::uint64_t k = 0;
  Farkas c1, c2;
  std::uint64_t b = 0;
  std::optional<Farkas> d1, d2, cy;
};
/// Lean `LgTerm`: `q * floor(log_base floor(max(0, e) / max(1, d)))`.
struct LgTermC {
  std::uint64_t q = 0;
  Lin e;
  Lin d{{}, {}, 1};
  std::int64_t base = 2;
  bool operator==(const LgTermC&) const = default;
};
/// `d` without trailing zero coefficients: the form the checker reads (it compares denominators
/// syntactically).
inline Lin trimLin(Lin d) {
  while (!d.sv.empty() && d.sv.back() == 0) d.sv.pop_back();
  while (!d.lv.empty() && d.lv.back() == 0) d.lv.pop_back();
  return d;
}
/// Whether the denominator `d` is the constant 1 (written by leaving it out).
inline bool isOne(const Lin& d) { const Lin t = trimLin(d); return t.sv.empty() && t.lv.empty() && t.c == 1; }
/// Whether two denominators are the same form for the checker.
inline bool sameDen(const Lin& a, const Lin& b) { return isOne(a) ? isOne(b) : trimLin(a) == trimLin(b); }

struct QCert {
  std::shared_ptr<const CaseTreeC> base;
  std::vector<ExCert> ex;  ///< one per exponential term (Lean `QCert.ex`)
  /// The whole potentials compared as polynomials (Lean `QCert.poly`); the other fields then unused.
  std::shared_ptr<const CaseTreeC> poly;
  std::vector<LgCertC> lg;  ///< one per logarithmic term of the smaller potential (Lean `QCert.lg`)
  QCert() = default;
};

struct PNode;
using PNodeP = std::shared_ptr<const PNode>;

struct Pot;

/// An exponential term `b^max(0, e) * p` (Lean `ExpTerm`); `p` has no multiplier nor exponential
/// term of its own.
struct ExpTerm {
  std::uint64_t b = 1;
  Lin e;
  std::uint64_t pk = 0;
  std::vector<Lin> pes;
};

/// A product of multipliers (their indices, at least two) times a potential (Lean `MonoPot`).
struct MonoPotC {
  std::vector<std::size_t> ms;
  std::uint64_t pk = 0;
  std::vector<Lin> pes;
};

/// A potential `k + sum of max(0, e)`, plus its exponential and polynomial terms (Lean `QPot`).
/// The search also uses `max(0, M_i) * hi[i]` for each multiplier `M_i` and products of
/// multipliers `mo`; `flatten` writes them as polynomial terms before a certificate is made.
struct Pot {
  std::uint64_t k = 0;
  std::vector<Lin> es;
  std::vector<Pot> hi;
  std::vector<ExpTerm> ex;
  std::vector<MonoPotC> mo;
  std::vector<std::pair<std::uint64_t, std::vector<Lin>>> po;  ///< polynomial terms (Lean `QPot.po`)
  std::vector<LgTermC> lg;  ///< logarithmic terms (Lean `QPot.lg`)
  Pot() = default;
  Pot(Lin l) : es{std::move(l)} {}  // NOLINT: a Lin is the potential max(0, l)
  Pot(std::uint64_t k0, std::vector<Lin> l) : k(k0), es(std::move(l)) {}
};

/// The summary of a callee for certificates with potentials (Lean `FunCert`, as assumed by
/// `ContractsOk`): its precondition and bound in its logical variables (the values of its
/// parameters), the variables it may change.
struct CallSummary {
  Assn pre;
  SB bound;
  std::vector<std::size_t> mods;
  /// Logical variables defined from the others (Lean `FunCert.defs`): the one numbered
  /// `arguments + k` is `defs[k]` at the arguments, computed by the checker (`instX`).
  std::vector<Lin> defs;
  /// Logarithmic terms of the bound (Lean `FunCert.lgb`): `(a, j)` is `a * floor(log2 max(1, gamma_j))`.
  std::vector<std::pair<std::uint64_t, std::size_t>> lgb;
};
/// The callee's logical variables at a call (Lean `instX`): the arguments, then the defined ones.
std::vector<PExp> instX(const CallSummary& F, const std::vector<PExp>& inst);

/// A node of a certificate with potentials (Lean `PCmd`).
struct PNode {
  enum Kind { Skip, Assign, Havoc, HavocC, Assume, Seq, Ite, IteEq, While, WhileAnd, Call, Weaken, Dead, Frame, Read, ArrFact, QuotFact } kind = Skip;
  std::uint64_t w = 0;
  std::size_t x = 0;
  PExp a;                ///< Assign
  std::vector<QCert> certsExit;  ///< WhileAnd: one per test
  QCert cert, cert2;   ///< Skip/Assign/Havoc: cert; Ite: cert1, cert2; While: certTest,
                         ///< certExit; Weaken: certPot, certPotAfter
  PNodeP c1, c2;         ///< Seq, Ite: both; While: c1 = body; Weaken: c1 = c
  Assn mid;              ///< Seq
  Pot midPot;            ///< Seq
  PExp g;                ///< Ite, While
  Pot A1, A2;            ///< Ite: the potential of each branch
  Pot Ab;                ///< While: the potential of the body
  std::vector<PExp> gs;  ///< HavocC, Assume: the constraints; WhileAnd: the conjuncts
  std::size_t f = 0;     ///< Call: the function, by its index in the list of contracts
  std::vector<PExp> inst;          ///< Call: the callee's logical variables at the call (arguments)
  std::vector<Farkas> preCerts;    ///< Call: the callee's precondition at the call
  bool hasNe = false, sT = true;  ///< IteEq: the sign of `g` is known, and is >= 0
  Farkas sgnCert;        ///< IteEq: its proof
  Farkas deadCert;       ///< Dead: the precondition implies `1 <= 0`
  Assn pre, post;        ///< Weaken; Frame: `post` what is known after `c1`
  Pot pot, potAfter;     ///< Weaken; Frame: the potential of `c1` before and after it
  std::vector<Farkas> certsPre, certsPost;  ///< Weaken
  /// Frame: the variables put back after `c1`, and the part of the potential over them only,
  /// kept from before `c1` (`cert`: the potential before at least `pot + kept`).
  std::vector<std::size_t> xs;
  Pot kept;
  /// Read: `x := arr[a]`; ArrFact: the property number `arr` at the index `a`, elements `cells`,
  /// guards proved by `preCerts`.
  std::size_t arr = 0;
  std::vector<std::size_t> cells;
  std::vector<QuotRuleC> rules;  ///< QuotFact (Lean `quotFact`)
};

std::string potNodeJson(const PNode& n);
/// `e` as text (`5*a + 2*b + 1`), program variables named by `names`, logical ones `g<i>`.
std::string linString(const Lin& e, const std::vector<std::string>& names,
                      const std::vector<std::string>& ghosts = {});
/// A potential as text.
std::string potString(const Pot& p, const std::vector<std::string>& names,
                      const std::vector<std::string>& ghosts = {});
/// One function: `{pre; potential} program {post; potential_after}`.
/// A function of a recursive group (field `recursive`; Lean `RecCert`): the group (numbers in the
/// contracts and ranks), its own number and rank, the certificate that its potential at the entry
/// is at most its summary's bound (Lean `qLe pre 0 pot (sbPot bound)`), and those of its
/// summary's postcondition (none: summaries have no postcondition).
struct RecJson {
  std::vector<std::pair<std::size_t, Lin>> group;
  std::size_t index = 0;
  Lin rank;
  QCert boundCert;
};

std::string potCertificateJson(const std::string& function, const std::vector<std::string>& variables,
                               const Assn& pre, const Pot& potential, const Assn& post,
                               const Pot& potentialAfter, const PNode& program,
                               const std::optional<std::string>& source = std::nullopt,
                               const std::vector<std::optional<std::pair<std::string, CallSummary>>>& contracts = {},
                               const std::optional<std::pair<std::uint64_t, QCert>>& numeric = std::nullopt,
                               std::uint64_t scale = 1, const std::optional<RecJson>& recursive = std::nullopt,
                               const ArraysC* arrays = nullptr);
std::string potFileJson(const std::vector<std::string>& certificates);

// --- Certificates on the graph (Lean `GraphCert`, `checkGraph`; `MiniC.graphValidated_sound`) ---

/// Lean `GTree`: the copy an edge leads to, chosen by the state after it.
struct GTreeC {
  enum Kind { Leaf, Dead, Split } kind = Leaf;
  std::size_t v = 0;  ///< Leaf: the copy
  PNodeP cert;        ///< Leaf, Dead
  PExp g;             ///< Split: `g <= 0`
  std::shared_ptr<const GTreeC> t, f;
};
/// Lean `GNode`: a copy of a source node.
struct GNodeC {
  std::size_t src = 0;
  Assn inv;
  Pot pot;
};
/// Lean `GCopy`: the case tree of a copy for one source edge (by its number in the graph).
struct GCopyC {
  std::size_t node = 0, edge = 0;
  std::shared_ptr<const GTreeC> tree;
};
/// Lean `GraphCert`.
struct GraphCertC {
  Assn pre;
  Pot bound;
  std::uint64_t scale = 1;  ///< the divisor of the potentials (Lean `GraphCert.scale`)
  Assn post;
  std::vector<GNodeC> nodes;
  std::shared_ptr<const GTreeC> entry;
  std::vector<GCopyC> copies;
  std::vector<std::pair<std::size_t, PNodeP>> exits;
};
/// One graph certificate (format `crosscheck-graph-certificates`, version 1); `source` the JSON of
/// the function's mini-C with jumps (`{"ret": r, "body": ...}`).
std::string graphCertificateJson(const std::string& function, const std::vector<std::string>& variables,
                                 const GraphCertC& c, const std::string& source,
                                 const std::vector<std::optional<std::pair<std::string, CallSummary>>>& contracts,
                                 const std::optional<std::pair<std::uint64_t, QCert>>& numeric,
                                 const ArraysC* arrays = nullptr,
                                 const std::optional<RecJson>& recursive = std::nullopt);
std::string graphFileJson(const std::vector<std::string>& certificates);

}  // namespace crosscheck::cert

#endif
