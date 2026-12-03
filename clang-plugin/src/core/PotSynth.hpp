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
  std::vector<Lin> mults;       ///< the multipliers (logical variables)
  Pot potential;   ///< the potential at the entry: every execution costs at most it
};

/// Supported nodes: skip, assignments, unknown values (with constraints), assumptions,
/// sequences, conditionals (`ite`, `iteEq`), `while`/`whileAnd` loops, weakenings and dead code; anything else
/// (calls without a constant contract, other loop forms) gives none, with the reason in `why`.
/// `contracts`: for each function number, the constant cost assumed of it (none: a call of it is
/// not supported).
std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why = nullptr,
                                              const std::vector<std::optional<std::uint64_t>>& contracts = {});

}  // namespace crosscheck::cert

#endif
