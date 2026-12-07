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

/// Only nodes that `synthesizePotentials` reads (no `whileLog`, `whileUp`, `whileSz`, ...):
/// otherwise the potential mode lowers the function again for it.
bool potReadable(const Node& n);

/// The least `N` with `pre |- potential <= N` that the checker can be shown, term by term
/// (each `max(0, e)` by the largest value of `e`, each polynomial term by the product of the
/// largest values of its factors), with the certificate of the comparison (Lean
/// `qLe pre 0 potential (kq N)`); none if a term has no largest value. `potential` is flat
/// (`flatten`).
std::optional<std::pair<std::uint64_t, QCert>> numericBound(const Assn& pre, const Pot& potential);

/// Supported nodes: skip, assignments, unknown values (with constraints), assumptions,
/// sequences, conditionals (`ite`, `iteEq`), `while`/`whileAnd` loops, weakenings and dead code; anything else
/// (calls without a constant contract, other loop forms) gives none, with the reason in `why`.
/// `contracts`: for each function number, the summary assumed of it (none: a call of it is not
/// supported). A call pays the callee's bound at its arguments (Lean `QPot.addCall`).
std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why = nullptr,
                                              const std::vector<std::optional<CallSummary>>& contracts = {});

}  // namespace crosscheck::cert

#endif
