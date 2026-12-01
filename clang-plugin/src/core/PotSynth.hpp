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

#include <optional>
#include <string>

#include "Cert.hpp"

namespace crosscheck::cert {

struct PotResult {
  PNode program;   ///< the certificate with potentials
  Lin potential;   ///< the potential at the entry: every execution costs at most max(0, it)
};

/// Supported nodes: skip, assignments, unknown values (with constraints), assumptions,
/// sequences, conditionals, `while`/`whileAnd` loops, weakenings and dead code; anything else
/// (calls, other loop forms, `iteEq`) gives none, with the reason in `why`.
std::optional<PotResult> synthesizePotentials(const Node& body, const Assn& pre, const Assn& post,
                                              std::string* why = nullptr);

}  // namespace crosscheck::cert

#endif
