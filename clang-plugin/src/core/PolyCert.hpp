// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#pragma once

#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include <z3++.h>

#include "Cert.hpp"

namespace crosscheck::cert {

/// A polynomial potential (Lean `PPot`): `k + sum q * product of max(0, f)`.
struct PPotC {
  std::uint64_t k = 0;
  std::vector<std::pair<std::uint64_t, std::vector<Lin>>> ts;
};

/// A potential without exponential terms as a polynomial potential (Lean `QPot.toPP`), its
/// multipliers `mults`: the base, the multiplied parts, the products, the polynomial terms.
PPotC toPP(const std::vector<Lin>& mults, const Pot& A);

/// The potential `A` of the search, its multiplied parts `hi` and products `mo` written as
/// polynomial terms `po` (the form of Lean `QPot`): `k`, `es` and `ex` kept.
Pot flatten(const std::vector<Lin>& mults, const Pot& A);

/// A certificate of `w + B <= A` under `prem` as polynomials (Lean `polyCheck` with the empty list
/// of signs): cases on the signs of the factors (a case that the premises refute is dead), the
/// factors of `A` as atoms, and at each leaf a certificate found by a linear program, checked
/// here as an identity of polynomials before it is returned. None when a leaf has no certificate,
/// when there are too many cases, or when a number does not fit.
std::shared_ptr<const CaseTreeC> polyCertificate(const Assn& prem, std::uint64_t w, const PPotC& B, const PPotC& A,
                                                 std::string* why = nullptr);

/// A term of a potential in the search: an unknown coefficient times a product of `max(0, f)`.
struct SymTerm {
  z3::expr q;
  std::vector<Lin> fs;
};
/// A potential in the search: an unknown constant and terms.
struct SymPot {
  z3::expr k;
  std::vector<SymTerm> ts;
};

/// Adds (through `add`) the conditions under which `w + B <= A` under `prem` has a certificate of the
/// form `polyCertificate` builds, the potentials' coefficients being unknowns: the same
/// cases, and in each a sum of products of facts with unknown weights equal to `A - w - B` (the
/// terms of `A` with a factor not known nonnegative left out). Counts the weights in `vars`.
/// False (with the reason in `why`) when the cases cannot be listed (too many).
bool polyConstraints(z3::context& ctx, const std::function<void(const z3::expr&)>& add, const Assn& prem, std::uint64_t w, const SymPot& B,
                     const SymPot& A, std::size_t& vars, std::string* why = nullptr);

}  // namespace crosscheck::cert
