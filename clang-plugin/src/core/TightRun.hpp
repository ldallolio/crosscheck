// Copyright (c) 2026 Luca Dall'Olio. Released under the MIT license.
//
// Is the bound of a graph certificate reached, or nearly? A run of the certificate's own graph (its copies,
// tests and unknown values) that costs as much as the bound: then no certificate for that graph has a lower
// one, and the search for a better bound can stop. After Wang and Hoffmann, "Type-Guided Worst-Case Input
// Generation" (POPL 2019), who look for a run on which the bound derived is attained.
//
// Not trusted and not part of a certificate: it only says when to stop searching.
#pragma once

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "Cert.hpp"
#include "PotSynth.hpp"

namespace crosscheck::cert {

struct RunEdge {
  std::size_t src = 0, dst = 0;
  NodeP cmd;
};
/// How far a bound is at most from the best one for the graph: a run costs `of - gap`, the bound is `of`.
struct RunGap {
  std::uint64_t gap = 0, of = 0;
};
/// The dearest run found, against `numeric` (the bound as a number, under the ranges of the precondition; when
/// a run reaches it, also against the bound as a formula at samples inside the ranges, the worst gap), or
/// without a number the worst such gap over samples of the inputs (at least two). `edges` by the numbers that
/// the certificate's copies use. The potentials guide the search: the cost of a run so far plus the potential
/// where it is bounds what it can still cost, so a run that cannot come near the bound any more is given up.
/// None when no run within a tenth of the bound is found, or for constructs that are not followed. A call
/// costs its summary's bound here: the gap is that of the certificate for its graph, not of the program.
std::optional<RunGap> runGap(const GraphCertC& c, const std::vector<RunEdge>& edges,
                             const std::vector<std::optional<CallSummary>>& contracts,
                             const std::optional<std::uint64_t>& numeric, std::string* note = nullptr);

/// Whether the bound of `b` is lower than that of `a` at some sample of the inputs inside the ranges of the
/// precondition, and higher at none (for two bounds with the same largest value).
bool lowerWithin(const GraphCertC& a, const GraphCertC& b);

}  // namespace crosscheck::cert
