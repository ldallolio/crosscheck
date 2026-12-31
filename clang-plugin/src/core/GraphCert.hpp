// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// Certificates on the control-flow graph of a function (Lean `GraphCore.GraphCert`,
// `checkGraph`; theorem `MiniC.graphValidated_sound`): from the function's mini-C source with
// jumps, the same graph as the checker's `toGraph`; copies of its nodes with invariants (the
// candidates that every edge keeps, as in Houdini) and potentials (one search over the
// obligations of every edge, `synthesizeSegments`). Untrusted: the checker decides.
#ifndef CROSSCHECK_CORE_GRAPHCERT_HPP
#define CROSSCHECK_CORE_GRAPHCERT_HPP

#include <cstdint>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "Cert.hpp"
#include "PotSynth.hpp"

namespace crosscheck::cert {

struct GraphCertResult {
  GraphCertC cert;
  std::optional<std::pair<std::uint64_t, QCert>> numeric;
  std::set<std::size_t> calls;  ///< the functions called (numbers of `contracts`)
  std::size_t copies = 0, edges = 0;
  /// The function's arrays with the quotients that the certificate uses (none: the arrays given).
  std::shared_ptr<const ArraysC> arrays;
};

/// A graph certificate for the function whose mini-C source with jumps is `jsource` (the JSON
/// `{"ret": r, "body": ...}` of the exporter), under `pre`; `hints`: candidate invariants (the
/// loop invariants of its ordinary certificate, say); `contracts`: the summaries of the
/// functions it may call. None, with the reason in `why`, if no certificate was found.
/// While one lives, the measures of the function's loops that the analysis found (the potentials of its
/// program certificate), candidate terms of a last search (`withMeasures`): they need not occur in a
/// test (`2 x - y + 299`, which falls by 199 per round of `x = x - y; y = y - z; z = -z`).
struct LoopMeasuresScope {
  explicit LoopMeasuresScope(std::vector<Lin> measures);
  ~LoopMeasuresScope();
  LoopMeasuresScope(const LoopMeasuresScope&) = delete;
  LoopMeasuresScope& operator=(const LoopMeasuresScope&) = delete;
};
/// Whether a loop of the function may run for ever for all that its source and the invariants found
/// say (`mayRepeatForever` on the graph of the first attempt). Then no certificate with these
/// invariants exists; a search with others may still find one (TPDB `MenloPark`), so this alone does
/// not say that a search is hopeless. Costs the invariants of one attempt.
bool mayRunForever(const std::string& jsource, const Assn& pre, const Assn& hints,
                   const std::vector<std::optional<CallSummary>>& contracts);

std::optional<GraphCertResult> graphCertificate(const std::string& jsource, const Assn& pre, const Assn& hints,
                                                const std::vector<std::optional<CallSummary>>& contracts,
                                                std::string* why, const ArraysC* arrays = nullptr,
                                                const RecCtxC* rec = nullptr);

}  // namespace crosscheck::cert

#endif
