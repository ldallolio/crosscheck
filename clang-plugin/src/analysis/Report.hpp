// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#ifndef CROSSCHECK_ANALYSIS_REPORT_HPP
#define CROSSCHECK_ANALYSIS_REPORT_HPP

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace crosscheck {

struct LoopReport {
  std::string file;         ///< source file of the loop keyword (as the compiler names it)
  unsigned line = 0;
  unsigned column = 0;
  /// Last line of the loop statement (its body included; 0 if unknown): binary loops are
  /// matched with the source loops whose line range holds their code (benchmarks/cycles/wcet.py).
  unsigned endLine = 0;
  std::uint64_t bound = 0;  ///< maximal number of iterations
  /// True when the bound was derived from a synthesised ranking potential;
  /// false when it comes from a user annotation (an assumption).
  bool verified = false;
  std::string potential;    ///< the ranking potential, when synthesised
  /// Largest bound over the calling contexts in which the program uses the
  /// function, when the loop is bounded in all of them (see FunctionReport).
  std::optional<std::uint64_t> inContext;
  /// For the ACSL export (scripts/acsl_export.py): invariants proved at the loop head,
  /// as C expressions over the variables in scope at the loop, and an integer expression
  /// that is non-negative when an iteration starts and strictly decreases (empty: none).
  std::vector<std::string> invariants;
  std::string variant;
};

struct RecursionReport {
  std::uint64_t activations = 0;  ///< bound on the number of activations
  std::uint64_t branching = 0;    ///< maximal number of self-calls per activation
  std::optional<std::uint64_t> depth;  ///< bound on the recursion depth, if derived
  std::string potential;          ///< the potential the bound comes from
};

/// A diagnostic with its location, for machine-readable outputs (SARIF).
struct Site {
  std::string rule;  ///< "rejected" (profile or bound) or "deadline"
  std::string file;
  unsigned line = 0, column = 0;
  std::string message;
};

struct FunctionReport {
  std::string name;
  std::string symbol;       ///< linker (mangled) name
  std::string file;
  unsigned line = 0;
  bool ok = false;          ///< profile respected, bound derived, deadline met
  bool bounded = false;     ///< a finite cost bound was derived
  /// Option `symbolic`: every loop has a ranking potential but some have no numeric
  /// bound; the cost is bounded by a function of the inputs (see `certificateSummary`
  /// when a certificate was emitted), not by a number. Also, with `pot-certificates`, a
  /// function whose loops have none but for which a certificate with potentials was written.
  bool symbolic = false;
  std::uint64_t wcet = 0;   ///< worst-case cost bound in abstract units (if bounded)
  std::optional<std::uint64_t> deadline;
  /// The analysis' bound when it is above the deadline and certificates with potentials are
  /// written: the error waits for the certificate's number (`settleLoopErrors`).
  std::optional<std::uint64_t> overDeadline;
  /// Time budgets (`CROSSCHECK_DEADLINE_CYCLES` / `_US`): recorded, checked after linking.
  std::optional<std::uint64_t> deadlineCycles, deadlineUs;
  std::vector<LoopReport> loops;
  std::optional<RecursionReport> recursion;
  /// "In context": the function analysed with the argument intervals of the
  /// call sites through which the entry functions reach it. `wcet`, `bounded`
  /// and the loops' `bound` hold for every call that meets the preconditions;
  /// the in-context values only for the program as analysed.
  bool reachable = false;
  unsigned contexts = 0;  ///< number of analyses (contexts) that reach it
  std::optional<std::uint64_t> wcetInContext;
  /// Certificate: "emitted", or why none was produced (empty: not requested).
  std::string certificate;
  std::optional<std::uint64_t> certificateBound;  ///< the certified bound at the largest admissible arguments
  std::string certificateSummary;  ///< the certified bound as a function of the parameters
  std::string potCertificate;  ///< `pot-certificates`: the potential found, or why none
  std::string graphCertificate;  ///< `graph-certificates`: the bound found, or why none
  bool potFound = false;       ///< a certificate with potentials was written
  /// `pot-certificates`: a number that the precondition gives the potential (in the certificate;
  /// it holds only once crosscheck-check accepts it, Lean `checkPot_num_le`).
  std::optional<std::uint64_t> potBound;
  bool loopErrorsOnly = true;  ///< every error is a loop without an iteration bound
  /// With interrupt handlers in the translation unit: a bound on the time from the start of
  /// the function to its completion, under their interference (none if not derived).
  std::optional<std::uint64_t> responseTime;
  bool interruptHandler = false;
  /// Preconditions on the integer parameters (ranges, CROSSCHECK_REQUIRE), as C
  /// expressions over the parameter names, for the ACSL export.
  std::vector<std::string> requires_;
  std::uint64_t solverWork = 0;  ///< solver work of the analysis (`solverCalls`, with callees analysed for it)
  /// Z3 queries of the analysis stopped by the wall-clock backstop (`solverTimeouts`): when not
  /// 0, the result may differ on another machine.
  std::uint64_t solverTimeouts = 0;
  /// Work of the certificate generator for this function (`cert::certStats`: premises + 1 of
  /// each query sent to Z3), and the number of its queries, cached ones included.
  std::uint64_t certWork = 0;
  std::uint64_t certQueries = 0;
  bool certBudgetSpent = false;  ///< the generator's budget (option `cert-budget`) ran out
  /// The search budget (option `budget`) ran out: optional searches were skipped.
  bool budgetExhausted = false;
  std::vector<std::string> assumptions;  ///< everything trusted, not proved
  std::vector<std::string> errors;
  std::vector<Site> errorSites;  ///< the errors with their locations
};

struct Report {
  std::vector<FunctionReport> functions;
  /// Certificates in the JSON format of `cert::toJson` (one per emitted function).
  std::vector<std::string> certificates;
  std::vector<std::string> potCertificates;  ///< certificates with potentials (`pot-certificates`)
  std::vector<std::string> graphCertificates;  ///< certificates on the graph (`graph-certificates`)

  const FunctionReport* find(const std::string& name) const {
    for (const FunctionReport& f : functions)
      if (f.name == name) return &f;
    return nullptr;
  }
  bool allOk() const {
    for (const FunctionReport& f : functions)
      if (!f.ok) return false;
    return true;
  }
  std::string toJson() const;
};

/// `s` as a JSON string literal (with quotes).
std::string jsonQuote(const std::string& s);

}  // namespace crosscheck

#endif
