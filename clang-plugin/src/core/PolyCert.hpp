// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#pragma once

#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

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

}  // namespace crosscheck::cert
