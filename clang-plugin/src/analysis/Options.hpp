// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
#ifndef CROSSCHECK_ANALYSIS_OPTIONS_HPP
#define CROSSCHECK_ANALYSIS_OPTIONS_HPP

#include <cstdint>
#include <string>

namespace crosscheck {

/// Weights of the abstract instruction classes (the cost norm of the paper:
/// a weighted trace length, Lean `wcost`). All default to 1.
struct CostModel {
  std::uint64_t arith = 1;    ///< arithmetic, logic, comparison operators
  std::uint64_t assign = 1;   ///< assignments, increments (stores)
  std::uint64_t memory = 1;   ///< array subscripts, pointer dereferences, `->`
  std::uint64_t call = 1;     ///< call overhead (callee cost is added)
  std::uint64_t branch = 1;   ///< every evaluated branch / loop test
  std::uint64_t ret = 1;      ///< return statements
  std::uint64_t convert = 1;  ///< int <-> floating-point conversions

  /// Sets a weight by class name; returns false for an unknown name.
  bool set(const std::string& name, std::uint64_t value) {
    if (name == "arith") arith = value;
    else if (name == "assign") assign = value;
    else if (name == "memory") memory = value;
    else if (name == "call") call = value;
    else if (name == "branch") branch = value;
    else if (name == "ret") ret = value;
    else if (name == "convert") convert = value;
    else return false;
    return true;
  }
};

struct Options {
  CostModel weights;
  /// Maximal number of symbolic paths kept through a loop body or function
  /// before they are joined.
  unsigned maxPaths = 16;
  /// When non-empty, a JSON report is written to this file.
  std::string reportPath;
  /// Analyse every function defined in the main file, not only annotated ones.
  bool analyzeAll = false;
  /// Entry function for the "in context" results of the report (qualified
  /// name). Empty: every analysed function that no analysed function calls.
  std::string entry;
  /// Emit a cost certificate for every analysed function that the certificate
  /// fragment covers (see docs/certificate-format.md); written by the tool and
  /// the plugin to `certificatesPath` when it is not empty.
  bool certificates = false;
  std::string certificatesPath;
  /// Certificates with potentials (`pot-certificates=FILE`, format
  /// `crosscheck-potential-certificates`): for each certified function, potentials found for
  /// its certificate (core/PotSynth), which may give an amortised bound.
  std::string potCertificatesPath;
  /// Certificates on the control-flow graph (`graph-certificates=FILE`, format
  /// `crosscheck-graph-certificates`; with `pot-certificates`): for each function with a mini-C
  /// source, copies of the graph's nodes with invariants and potentials (core/GraphCert).
  std::string graphCertificatesPath;
  /// Loop bounds as flow facts for WCET tools (src/analysis/Export.hpp), written to
  /// `flowFactsPath` in `flowFactsFormat` ("ffx": OTAWA; "ais": aiT, AIS;
  /// "ais2": aiT, AIS2), with the bounds valid for every call or, with
  /// `flowFactsContext == "program"`, in the calling contexts of the program.
  std::string flowFactsPath;
  std::string flowFactsFormat;   ///< empty: from the file extension (.ais: ais2, else ffx)
  std::string flowFactsContext = "every-call";
  /// SARIF 2.1.0 log of the results (src/analysis/Export.hpp); file paths that start
  /// with `sarifBase` are written relative to it (uriBaseId %SRCROOT%).
  std::string sarifPath;
  std::string sarifBase;
  /// Library contracts (JSON, docs/contracts.md): trusted cost bounds of functions,
  /// linear in their integer arguments; listed in the report's assumptions.
  std::string contractsPath;
  /// Assumed range of the integer inputs that have no declared range: parameters and the
  /// fields read through pointer parameters. Unsigned inputs get [inputLo, inputHi],
  /// signed ones [-inputHi, inputHi]. Listed as an assumption; not checked at call sites.
  bool inputRange = false;
  std::int64_t inputLo = 0, inputHi = 0;
  /// With certificates: also export each certified function as a mini-C program
  /// (src/analysis/MiniC.hpp), which the checker validates against the certificate's
  /// program; dead code in certificates then contains the program's real statements.
  bool minic = false;
  /// A loop that has a ranking potential but no numeric bound (its inputs have no
  /// range) is not an error: the function is reported as "symbolic", without a numeric
  /// bound, and with `certificates` a bound in its parameters is generated for the
  /// checker. For measuring programs without annotations; a real-time function still
  /// needs a numeric bound to be accepted (`ok` stays false).
  bool symbolic = false;
  /// Cost of entering and leaving an interrupt handler, added to each activation's bound
  /// (trusted, listed as an assumption).
  std::uint64_t interruptOverhead = 0;
  /// Search budget per analysed function, in solver work (constraints sent to the solver, `solverCalls`; 0: none). Once it is spent,
  /// the optional searches stop: the retry with more candidate invariants for a loop
  /// without a potential, and the extra certificate candidates (bounds in the enclosing
  /// potentials, amortised nests); and the refinement of candidate invariants stops after
  /// two rounds (a set that is not yet inductive is dropped). The result can only be less precise, never unsound;
  /// the report says when the budget ran out. Counted in work, not seconds, so that
  /// results do not depend on the machine.
  std::uint64_t budget = 500000;
  /// Work budget of the certificate generator per function (`cert::CertStats`: Z3's resource
  /// count of its queries plus a constant per query; 0: none). Once it is spent, every query
  /// not answered before gets "not proved", so the generator fails there: no certificate,
  /// reason "certificate search budget spent". Never unsound (the checker decides). Counted in
  /// work, not seconds, so that the result does not depend on the machine or its load. On
  /// TPDB (2026-11-30, Z3 5.1.0) the most a certified program used was 410 million (about 5
  /// minutes on the author's machine); most use under 60 million.
  std::uint64_t certBudget = 500000000;
  /// Largest certificate of a function, in nodes of its tree as written (shared parts counted
  /// at each use; 0: none). The lowering of tests copies a branch (jumping code: `a == b` is
  /// `a <= b && a >= b`), so a chain of tests can give a certificate exponential in the
  /// source, which the checker would take hours to read (TACLeBench statemate: 600,000
  /// nodes, 200 MB). Beyond it: no certificate, reason "certificate too large".
  std::uint64_t certMaxNodes = 50000;

  /// Parses one `name=value` option (`weight-arith=3`, `max-paths=8`,
  /// `report=out.json`, `all`). Returns false if it is not understood.
  bool parse(const std::string& arg) {
    if (arg == "all") { analyzeAll = true; return true; }
    if (arg == "minic") { minic = true; return true; }
    if (arg == "symbolic") { symbolic = true; return true; }
    auto eq = arg.find('=');
    if (eq == std::string::npos) return false;
    std::string key = arg.substr(0, eq), value = arg.substr(eq + 1);
    if (key == "report") { reportPath = value; return !value.empty(); }
    if (key == "entry") { entry = value; return !value.empty(); }
    if (key == "flowfacts") { flowFactsPath = value; return !value.empty(); }
    if (key == "flowfacts-format") {
      flowFactsFormat = value;
      return value == "ffx" || value == "ais" || value == "ais2";
    }
    if (key == "flowfacts-context") {
      flowFactsContext = value;
      return value == "every-call" || value == "program";
    }
    if (key == "sarif") { sarifPath = value; return !value.empty(); }
    if (key == "contracts") { contractsPath = value; return !value.empty(); }
    if (key == "input-range") {
      auto comma = value.find(',');
      std::string lo = comma == std::string::npos ? "0" : value.substr(0, comma);
      std::string hi = comma == std::string::npos ? value : value.substr(comma + 1);
      for (const std::string& x : {lo, hi})
        if (x.empty() || x.size() > 18 || x.find_first_not_of("0123456789") != std::string::npos) return false;
      inputLo = std::stoll(lo);
      inputHi = std::stoll(hi);
      inputRange = inputLo <= inputHi;
      return inputRange;
    }
    if (key == "sarif-base") { sarifBase = value; return !value.empty(); }
    if (key == "graph-certificates") {
      graphCertificatesPath = value;
      return !value.empty();
    }
    if (key == "pot-certificates") {
      certificates = true;  // the ordinary generator lowers the programs
      minic = true;         // and each must be compared with its source
      potCertificatesPath = value;
      return !value.empty();
    }
    if (key == "certificates") {
      certificates = true;
      certificatesPath = value;
      return !value.empty();
    }
    if (value.empty() || value.find_first_not_of("0123456789") != std::string::npos ||
        value.size() > 18)
      return false;
    std::uint64_t n = std::stoull(value);
    if (key == "interrupt-overhead") { interruptOverhead = n; return true; }
    if (key == "budget") { budget = n; return true; }
    if (key == "cert-budget") { certBudget = n; return true; }
    if (key == "cert-max-nodes") { certMaxNodes = n; return true; }
    if (key == "max-paths") { maxPaths = n == 0 ? 1 : static_cast<unsigned>(n); return true; }
    if (key.rfind("weight-", 0) == 0) return weights.set(key.substr(7), n);
    return false;
  }
};

}  // namespace crosscheck

#endif
