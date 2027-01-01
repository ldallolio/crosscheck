// Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
// Released under the MIT license as described in the file LICENSE.
#pragma once

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "BigLp.hpp"
#include "Cert.hpp"

namespace crosscheck::cert {

/// A polynomial potential (Lean `PPot`): `k + sum q * product of max(0, f)`.
struct PPotC {
  std::uint64_t k = 0;
  std::vector<std::pair<std::uint64_t, std::vector<Lin>>> ts;
};

constexpr std::uint64_t kLgShift = 30;   ///< the largest power tried in comparisons of logarithms
constexpr std::int64_t kLgDenShift = 3;  ///< the same on their denominators
/// `base^k`, none above `2^31`.
std::optional<std::int64_t> powOf(std::int64_t base, std::int64_t k);
/// `ka a + kc c + k`.
Lin lgComb(const Lin& a, std::int64_t ka, const Lin& c, std::int64_t kc, std::int64_t k);
/// The proofs of a rule about two logarithms (Lean `FnRule.lgDown`, `lgUp`), those of `x / dx` and `y / dy`.
std::optional<FnRuleC> lgDown(const Assn& P, const Lin& x, const Lin& dx, const Lin& y, const Lin& dy, std::int64_t k,
                              std::int64_t b, std::int64_t base);
std::optional<FnRuleC> lgUp(const Assn& P, const Lin& x, const Lin& dx, const Lin& y, const Lin& dy, std::int64_t k,
                            std::int64_t base);

/// A potential as a polynomial in its factors (Lean `QPot.toPP`), its
/// multipliers `mults`: the base, the multiplied parts, the products, the polynomial terms.
PPotC toPP(const std::vector<Lin>& mults, const Pot& A);

/// The potential `A` of the search, its multiplied parts `hi` and products `mo` written as
/// polynomial terms `po` (the form of Lean `QPot`): `k`, `es` and `ex` kept.
Pot flatten(const std::vector<Lin>& mults, const Pot& A);

/// Also products of fewer sign facts with one premise of an equality, when the products of
/// signs are too many (`n^2 (x - n) = 0` from `x = n`): set by the graph search only from the
/// retry that needs it on (more proved comparisons let an earlier stage keep a looser potential).
extern thread_local bool gEqProducts;
/// Four times the cases per comparison: for the small programs of the search loop by loop.
extern thread_local bool gMoreCases;
struct EqProductsScope {
  bool old = gEqProducts;
  EqProductsScope() { gEqProducts = true; }
  ~EqProductsScope() { gEqProducts = old; }
  EqProductsScope(const EqProductsScope&) = delete;
  EqProductsScope& operator=(const EqProductsScope&) = delete;
};

/// The search and the proofs of large product programs (`gWide`, set by the graph search for its
/// retries on deep nests; always with quotients): products of three facts in the proofs, chosen by a
/// linear program, exact weights of any size, answers solved with room and rounded.
extern thread_local bool gWide;
/// All its linear programs together may use `work` iterations times nonzeros (`gWideWork`: what is
/// left), so that a retry that finds nothing ends after a time that does not depend on the machine.
/// A numerical failure of a large one (`kWideLarge`) spends all of it: the simplex then makes an
/// iteration in up to ten seconds, and no such retry found anything afterwards (TPDB NO_04 with
/// input ranges: 4,719 s, most of it in such solves). `gWideStops`: how many more linear searches
/// may be stopped by their clock before the retry makes none (TACLeBench `fft_bit_reduct` finds its
/// potential after six or seven).
extern thread_local double gWideWork;
extern thread_local int gWideStops;
constexpr std::size_t kWideLarge = 5000;
struct WideScope {
  bool old = gWide;
  double oldWork = gWideWork;
  int oldStops = gWideStops;
  explicit WideScope(double work) { gWide = true, gWideWork = work, gWideStops = 10; }
  ~WideScope() { gWide = old, gWideWork = oldWork, gWideStops = oldStops; }
  WideScope(const WideScope&) = delete;
  WideScope& operator=(const WideScope&) = delete;
};

/// A certificate of `w + B <= A` under `prem` as polynomials (Lean `polyCheck` with the empty list
/// of signs): cases on the signs of the factors (a case that the premises refute is dead), the
/// factors of `A` as atoms, and at each leaf a certificate found by a linear program, checked
/// here as an identity of polynomials before it is returned. None when a leaf has no certificate,
/// when there are too many cases, or when a number does not fit.
std::shared_ptr<const CaseTreeC> polyCertificate(const Assn& prem, std::uint64_t w, const PPotC& B, const PPotC& A,
                                                 std::string* why = nullptr);

/// The proof `t` of a comparison `w + B <= A` under the premises `from`, as one of `w + B <= A + more`
/// under `to`, which has all of them: the same proof, its premises renumbered. None if a premise is
/// missing or a number does not fit.
std::shared_ptr<const CaseTreeC> withPremises(const std::shared_ptr<const CaseTreeC>& t, const Assn& from,
                                              const Assn& to, std::uint64_t more);

/// The least integer `k` with `p |- e <= k`, for `e` over program and logical variables
/// (the logical variables numbered after the program variables); none if `e` has no largest value.
std::optional<std::int64_t> supOf(const Assn& p, const Lin& e);

/// A term of a potential in the search: an unknown coefficient times a product of `max(0, f)`.
struct SymTerm {
  LinX q;
  std::vector<Lin> fs;
};
/// A potential in the search: an unknown constant and terms.
struct SymPot {
  LinX k;
  std::vector<SymTerm> ts;
};

/// Adds to `lp` the conditions under which `w + B <= A` under `prem` has a certificate of the
/// form `polyCertificate` builds, the potentials' coefficients being linear in unknowns of `lp`:
/// the same cases, and in each a sum, with unknown nonnegative weights, of products of one fact
/// and a piece of a term, equal to `A - w - B` (the terms of `A` with a factor not known
/// nonnegative left out). False (with the reason in `why`) when the cases cannot be listed.
/// With `margin`, `w + margin + B <= A`: room for rounding the answer.
bool polyConstraints(BigLp& lp, const Assn& prem, std::uint64_t w, const SymPot& B, const SymPot& A,
                     std::string* why = nullptr, double margin = 0);

}  // namespace crosscheck::cert
