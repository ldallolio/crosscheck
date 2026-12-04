# Plans and perspectives

Working notes on where CrossCheck stands against other tools and what to do next, kept by the
author and the assistant (re-introduced on 2026-11-28 at the author's request; the planning
documents of November 2026 were removed on 2026-11-22 and are in git history). This is a
planning document, not part of the papers or of the review record (`AI_USAGE.md` keeps no
list of open items). Each idea says what was measured and where the figures come from; update
or delete an entry when it is done or abandoned.

## Where CrossCheck stands (2026-11-28)

What no other tool gives: every bound comes with a certificate that a checker proved in Lean 4
accepts independently (source bounds, Cortex-M0 cycle bounds, loop bounds on the machine code).

| Benchmark | CrossCheck | Others | Source of the figures |
|---|---|---|---|
| TACLeBench loop bounds, 208 loops reached, in context | 142 bounded, 131 equal to the flow fact | oRange 131 / 127; LLVM ScalarEvolution 113 | `benchmarks/tacle/README.md`, Paper II `tab:tools` |
| TACLeBench functions with a bound (of 267) | 165 numeric | Infer 190 + 14 symbolic; KoAT2 119 + 23; CoFloCo 128 + 11 | same |
| TPDB `Complexity_C_Integer`, 553 programs | 13 as is; 284 with inputs in [-1000, 1000] (279 before the integer rounding, entry facts, disjunctive cases and skipped loops, 276 before the affine-equality candidates and entry-decided cases, 2026-12-01; 249 before the loops analysed per case of their entry and with a potential per case, 215 before the size bounds, 2026-11-28), 265 of them certified (262 and 260 before, 238 before the cases, 166 before `whileSz` and `assume`, 195 before loop tests with calls, 218 before conjunctions in `if` tests, 226 before `whileNeD`, 228 before disjunctions in `if` tests, 234 before partial conjunctions, 235 before the richer second attempt); 191 certified for all inputs (`symbolic`; 187 and 185 before, 168 before the cases, 147 before); with certificates with potentials (2026-12-04): **275** certified for all inputs (22 bounded by neither KoAT2 nor CoFloCo), and with ranges 319 (35 numbers from potentials) | KoAT2 288; CoFloCo 264 | `benchmarks/tpdb/README.md` |
| Cortex-M0 cycle bounds of the kernels | certified, every bound checked against emulated runs | OTAWA on the same flow facts | `benchmarks/cycles/README.md`, Paper III |
| Processors with caches and pipelines | Cortex-M0 model only; Cortex-M4/M7 through OTAWA, uncertified | aiT, OTAWA | — |

## Measurement independent of the machine (2026-11-30)

The TPDB script stopped every run after 120 s, so a loaded machine lost programs near that
limit (7 on 2026-11-29, at a load of about 11 on 4 cores). Profiling showed the time in the
certificate generator's Z3 queries (`cert::farkas`), which no budget counted. Now: the
generator's queries share one Z3 context and a cache of answers, its work is Z3's resource
count (`cert-budget`, default 500 million per function; the most a certified program of
TPDB used is 410 million), and the script's 120 s became a 30-minute backstop. On the
73-program subset (`benchmarks/tpdb/subset.txt`) the results with and without the budget,
and of two runs under different loads, are the same, certificates byte for byte. The script
caches results (a rerun redoes only what changed). Remaining:

- done 2026-11-30: full TPDB and TACLeBench runs on GitHub Actions, Paper II and the READMEs
  updated (TPDB 276 / 260 / 185; TACLeBench kernels 164 certified, sequential and app 228; 230 since the equality node, 2026-12-01);
  `run_tacle.py` checks one certificate file at a time (a backstop per file) and records
  each function's bound and certificate in its JSON;
- GitHub Actions (author's go-ahead, 2026-11-30): `.github/workflows/benchmarks.yml` builds the
  tool with the author's toolchain (conda-forge Clang 18.1.8, Z3 5.1.0) and runs TPDB in 16
  shards (`run_tpdb.py --shard K/N`, merged by `--merge`), on a push to the branch
  `run-benchmarks`; a cloud VM stays open (OTAWA, faster builds).
- found on the way: speed_pldi09_fig1 (a gain of the entry-case split) was exported to mini-C
  though the checker could not eliminate the `break` of a loop without a test (it can since
  2026-12-04: such a loop is tested on its exit flags alone); the exporter then
  refused those loops; now they are exported and validated (`ok_forever_break`).

## Loops whose case changes inside the loop (2026-11-30)

Checker node `whileCase` (Lean `loopV_sound`, example `caseCert_sound` on Fig. 8b of Cook,
See and Zuleger): a potential per case of a constraint `c ≤ 0`, four transitions each proved
or shown impossible; the two-piece piecewise ranking template of Leike and Heizmann (TACAS
2014, read). Analyser (`synthesizePiecewise`) and generator done the same day. TPDB (in Paper II
since 2026-11-30): bounded with ranges 264 -> 276, certified 253 -> 260, certified for all
inputs 179 -> 185, all accepted; among the gains with ranges `Piecewise`,
`UrbanMine-ESOP2014-Fig3`, `Pure2Phase`, `LeikeHeizmann-TACAS2014-Ex8`, which neither KoAT2
nor CoFloCo bounds (`Piecewise` also certified for all inputs, `7 + 15*max(0,p)`), and
`CookSeeZuleger-TACAS2013-Fig8b` for all inputs. TACLeBench: no change. Not certified: bodies whose paths lower different pieces
(`TelAviv-Amir-Minimum`, `min_rf`: per-path transitions would need a node of their own),
loops with early exits or updates in the test (3), symbolic entry bounds (2). Urban's piecewise-defined ranking
functions (SAS 2013) not read yet (no copy).

## Certificates exponential in the source (2026-11-30)

The lowering of tests copies a branch, as mini-C's `lowerCond` does (jumping code without
labels: `a == b` is `a <= b`, then `a >= b`, the else branch in both failures; `a && b` copies
the else branch, `a || b` the then branch). Since `if (v)` and `a != b` are negated equalities
(2026-11-29), chains of such tests grow exponentially: TACLeBench statemate's certificate went
from 1.6 MB to 166 MB (`KINDERSICHERUNG_CTRL`: 600,000 nodes, 4,500 outside dead branches,
which keep their command for `nf` and `writes`), and the checker did not finish it in hours.
Then: a size limit (`cert-max-nodes`, 50,000 nodes; beyond it no certificate), and an equality
with a side the fragment does not model is one choice (halves statemate).
Done 2026-12-01: the checker node `iteEq` (`if (g = 0) T else E`, `E` written and checked once,
given the precondition and the sign of `g` when proved; its meaning is the jumping code, so
`lowerCond_exec` is unchanged, `lowerCond_and_toCmd`); `lowerCond` emits it for the exporter's
`x <= y && x >= y`. Statemate's certificates total 35 MB, all its bounded functions certified;
sequential and app 228 -> 230 certified, 192 -> 194 validated; TPDB unchanged. `&&` and `||`
still copy a branch (a node with a shared continuation would be needed); no function reaches
the size limit now.

Done the same day: validation with calls inlined by the generator (`MiniC.vmatch`, a call of
weight 0 of the source matched by the callee's certified body; the generator reuses the
callee's variables when it inlines it): `isqrt_main`, `ludcmp_main` validated, kernels
154 -> 156 validated, none failing.

## Next: the TPDB gap (chosen 2026-11-28)

The programs bounded by KoAT2 or CoFloCo and not by CrossCheck with input ranges: 107 on
2026-11-28, **75 since the size bounds** (19 the other way). Their answers are stored
(`benchmarks/tpdb/results/`); `run_tpdb.py --jobs 30` reruns all modes in under a minute on
a 40-core machine, so every change can be measured.

Done (2026-11-28):

1. **Classified** the 107 by the analyser's diagnostics and by reading the sources: in 58 a
   variable of a loop test had no range where the loop starts, in 42 a loop had bounded
   variables and no potential, 7 other.
2. **Size bounds** (KoAT's, Brockschmidt et al., TOPLAS 2016, Section 4.2; read): a loop
   with at most k complete iterations, each changing v by an amount in [l, h], changes v by
   an amount in [k·min(0, l), k·max(0, h)]. In the analyser at the exits (16 programs) and, over
   a ghost count n <= k from a trial run of the body, at the head of a loop with a loop in its
   body (18 more): 215 -> 249, none lost; TACLeBench kernels and parallel category
   unchanged, larger programs 330 -> 333 loops bounded in context. Lean: `size_bound`, `size_bound_of_le` (`Certificate`). Tests: `SizeBounds.*`,
   `Unsound.SizeBound*`.

Open, by expected effect:

- **Certify the size bounds** (7 of the 34 new programs are certified, by other means).
  Done on 2026-11-28 (the author asked for the Paper I route): checker node `whileSz`
  (size facts `f <= U` on entry, growth `<= h` per iteration proved with one ghost logical
  variable per fact, `f <= U + max(h,0)(N-1)` in the body, `f <= U + max(h,0)N` after,
  `N = floor(k/d)`, constant `k`), Lean `sizeloop_sound` and the general rule
  `valid_whileSize`, Paper I `prop:size-facts`. The generator emits `whileSz` from the
  analyser's per-iteration changes (`LoopPotential::sizes`), only in a second attempt at a
  function whose certificate failed (`preferSize`), so other certificates are unchanged;
  example `clang-plugin/tests/certificates/sizes.cpp` (after a loop, inside a loop).
- **Loop tests with calls or an update**: done on 2026-11-28 (generator only, the checker
  unchanged): calls before the first test and at the end of every iteration that stays in
  the loop; `v--`/`--v` in a comparison placed after/before the test. TPDB certified 195 ->
  208, `symbolic` 147 -> 152; TACLeBench unchanged. Trusted (mini-C does not export these
  tests). Example `clang-plugin/tests/certificates/calls.cpp`.
- **Equalities, disequalities, `?:`**: done on 2026-11-28. Loop test `a == b` as two
  inequalities; `a != b` with an invariant sign: checker node `whileNe` (Lean `check_sound`,
  `loop_sound` generalized, example `neCert_exec`, Paper I `def:certificate` and the
  checker's proof); `x = c ? a : b` as a branch (generator and mini-C exporter); a loop
  `x != y` whose sign only the entry fixes lowered once per sign. TPDB 208 -> 218,
  `symbolic` 152 -> 157, TACLeBench unchanged.
- **Conjunctions in `if` tests, invariants in nests**: done on 2026-11-28. `if (a && b)` and
  `if (a == b)` lowered as nested tests (generator; mini-C `MCond.and`, the direct
  semantics `CondStep` in Lean, since unified in `lowerCond`, Paper I `def:minic`, `def:minic-jumps`);
  candidate invariants from the entry's facts on the values a loop does not write, on an
  enclosing loop's logical variable. TPDB 218 -> 226, `symbolic` 157 -> 164, TACLeBench
  unchanged. (Without the restriction to enclosing loops' logical variables, `symbolic` fell
  to 153: the definitions of the function's logical variables crowded the invariants.)
- **Disequalities whose sign changes**: done on 2026-11-29. Checker node `whileNeD` (the
  body checked given `a >= 1` and given `a <= -1`, positivity per sign; Lean through
  `loopT_sound`, whose body premise may use the whole test; example `gcdCert_sound`; Paper
  I `def:certificate` and the checker's proof). Tried only after the other forms. TPDB 226
  -> 228, `symbolic` 164 -> 166 (`gcd`, `BradleyMannaSipma`), TACLeBench unchanged.
- **Disjunctions in `if` tests, a richer second attempt**: done on 2026-11-29. `if (a || b)`
  lowered as `if (a) T else if (b) T else E` (generator; mini-C `MCond.or`, `CondStep` a
  disjunction in Lean, since unified in `lowerCond`, Paper I `def:minic`,
  `def:minic-jumps`); in the second attempt (`preferSize`), the entry's facts and its
  whole projection as candidate invariants, and joins with interval hulls and sums of two
  facts. TPDB 228 -> 234 (`amir2`, `amir3`, `size11`, `Loopus2015_ex2`,
  `terminatorbubble`, `CPU2006_analyse_other`), `symbolic` 166 -> 167, TACLeBench kernels
  161 -> 163 certified (`fft_bit_reduct`, `fft_main`), 152 -> 154 validated; the second
  attempt costs time (`fft` 4 s -> 18 s, `ludcmp` 58 s -> 89 s on the 40-core machine).
- **Conjunctions with parts the fragment cannot express**: done on 2026-11-29.
  `if (ge > gs && n != 1)` lowered as a choice for the unknown parts, then nested tests on
  the comparisons and the choice (generator, only parts whose syntax the exporter models;
  mini-C, since unified in `lowerCond`, Paper I
  `def:minic`, `def:minic-jumps`). TPDB 234 -> 235, `symbolic` 167 -> 168
  (`cBench_sendMTFValues`), TACLeBench unchanged (a first version gave guards to a field
  comparison that mini-C reads as unknown: one `powerwindow` function no longer validated).
- **A richer second attempt** (2026-11-29, generator only): run for every function whose
  first certificate failed; the potential shifted by a pre-update in the test; a potential
  raised by a constant when the invariant bounds it below; an outermost loop not shown
  positive lowered once more with entry intervals and flag-weakened facts as candidates
  (gated by the first lowering's Z3 work, `cert::z3Calls`, <= 4000; Houdini <= 6 rounds:
  without the gates `heapsort` and `analyse_other` exceeded 120 s); the size-fact node
  tried when the body does not prove an invariant found with size facts. TPDB 235 -> 238
  (`t62`, `set_color_ht`, `xdr3dfcoord`), DEBIE's `InitData_RAM` certified (480 -> 481).
- **The 11 bounded TPDB functions still without a certificate**: the potential not shown positive
  1 (`heapsort`: positive after the first iteration only, a disjunctive invariant), the decrease of the potential 4 (`rank1`,
  `complex`, `AliasDarteFeautrierGonnord-SAS2010-Fig1`), `do` loops with a jump 2,
  logarithmic with an early exit 2, a label 1, a test with an assignment 1.
- **Runs on the 40-core machine** (2026-11-28, the author's request): session directory
  `s1128` (a clone of `main`; build and runs there), TPDB both modes in 90 s, TACLeBench's
  three categories in 12.5 min; same figures as the 4-core machine.
- **The 38 with no potential**: disequalities and disjunctions in guards (`wise`:
  `x - y > 2 || y - x > 2`), loops in phases or that change direction (`GopanReps`),
  counters that are reset (`speedpldi2`). Multiphase / disjunctive potentials: read
  the prior work first (Ben-Amram and Genaim on multiphase ranking functions; Gulwani et al.,
  SPEED) before any Paper I result. On branch `unify-tests` (2026-11-29, measured locally
  on the programs only, not the full run): disjunctive loop tests (`whileOr`: wise x2,
  Parallel, svcomp_b.12/13, Gothenburg_v2) and loops bounded once per case of their entry
  (`if (c) L1 else L2`, test of weight 0, dropped by mini-C's `nf`, `ite_same`: Fig8a,
  Fig8a-modified, exclusive_phases, speed_pldi09_fig4_5, Loopus2011_ex3), all certified.
  Left: case changes inside the loop (Fig8b, svcomp_flag, Lobnya: a potential per case
  with transitions), DivMinus2 (the inner loop's effect on the outer potential), aaron1
  (3 alternatives). Done 2026-12-01: GopanReps (a potential per case whose case the entry
  decides) and MenloPark (affine equalities preserved by the body as candidate invariants);
  neither needed multiphase ranking functions (Ben-Amram and Genaim, CAV 2017, read: their
  linear bound for nested ranking functions can be made a measure for the measured loop
  rule, should a program need it).
- **The 29 still without a range**: exponential growth in an earlier loop (8: `size14`
  `b = b*b`, sums of variables; KoAT's "scaled sums"), relations between two variables
  (`end <= i`: `Loopus2015_big`, `CPU2006_XNU`), an inner loop's effect on a value that the
  outer loop resets (`perfect`, `Nested`), amortisation (`Loopus2014_ex1`), an `unsigned`
  parameter without a range in the harness (`CPU2006_SingleLinkCluster`).
- **How to report bounds in the parameters** (unchanged): the comparison "as is" (11
  programs) is unfair; complexity tools give bounds in the parameters, CrossCheck numeric
  bounds with ranges and symbolic ones only as certificates (`symbolic`, 185). Decide how to
  report them before comparing again.
- The trial run costs time on deep nests: `cjpeg_transupp` 197 s -> 278 s (TACLeBench
  sequential category).

Rules that stay: never make the checker accept more without a Lean proof (three standard
axioms); figures in papers and READMEs from the scripts' output; a new loop feature needs a
must-be-rejected test.

## The TPDB gap after 2026-12-01 (49 programs)

Done on 2026-12-01 (branches `invariants`, `integer-farkas`): potentials per case whose case
the entry decides, affine equalities preserved by the body (Karr) and bounds of negated
variables as candidates, the checker's Farkas test over the integers (Chvatal-Gomory
rounding, Lean `entails1_sound`) with rounded facts and candidates, entry facts as
candidates, the case split of a disjunctive test, loops skipped by paths that cannot enter
them. TPDB 276 -> 284 bounded, 260 -> 265 certified, 185 -> 191 for all inputs.

Tried and dropped the same day (no program gained): candidates `v >= entry`, `v <= entry` for
every variable in the second attempt (the second attempt runs only when the loop itself has
no potential; `Loopus2011_ex1` fails in its inner loop); the Karr equalities in the first
Houdini round (proved earlier, but the generator cannot use them: they relate the variables
to their entry values, and its invariants are over the loop's variables only).

What the remaining programs need, by expected number of programs:
- **Amortisation across nested loops** (about 10: `Loopus2014_ex1`, `CPU2006_SingleLinkCluster`,
  `Loopus2015_ex1`, `perfect*`, `unperfect`, `ex_paper1`, `ex_paper3`, `DivMinus2`,
  `MinusUserDefined`): an inner loop that consumes a counter that the outer loop (or the inner
  one) refills; one potential for the whole nest (Sinn et al.'s difference constraints). A
  general rule: a body that costs at most `W + c (Psi(s) - Psi(t))` for a `Psi >= 0`, the
  potential `floor(V)(w + W) + w + c Psi` (an instance of `valid_whilePot`).
- **Invariants relative to the entry in the generator** (3 bounded, not certified:
  `NoriSharma-FSE2013-Fig7`, `speed_popl10_simple_single_2`, `speedSingleSingle2`): `i - j =
  i0 - j0`, entry values as the certificate's logical variables.
- **An outer loop retried when an inner loop fails** (`Loopus2011_ex1`): the outer counter's
  lower bound is what the inner loop lacks.
- **Potentials with three pieces** (`GulwaniJainKoskinen-PLDI2009-Fig1`), exponential growth
  (8 programs, `size*`, `amir*`), non-linear updates (`svcomp_ex3a/b`), `goto` (2).

## Unification of the loop rules (2026-12-01)

Done: one measured loop rule (`valid_whileMono`, Paper I `prop:measured-loop`: an integer
measure and a monotone accounting function), of which `valid_while`, `valid_whileSum` and,
through them, every checker loop case are proved as instances (Table `tab:measures`); Paper
I's certificate definition and checker describe the ten loop forms by one scheme (entry,
exit, positivity per case, descent per case, bound; `tab:loop-forms`) instead of one clause
per node; the relational ranking variant folded into `prop:context-bound`; the tropical
collapse into the branch rule; validation (`lem:nf-equiv`) as a list of equations between
equivalent programs, of which normal forms and inlined calls are consequences.
Done the same day, second pass: one cost potential on call trees (`RTree.cost_le_potential`,
`prop:size-potential`), of which the size potential and the depth envelope (`geom_potential`)
are instances; loops as the unary case of branching recursion (`unary_exec_iff`,
`cor:unary`); the three trace propositions merged into one timing schema; the logarithmic
potential as an instance of `prop:context-bound`; the lowering of mini-C as a table.
Shorter Paper I (2026-12-01, the author's choice): the checker and validation described at
the level of their schemes, with the Lean `check` as the exact specification; interrupts,
fork-join and stack depth moved to Paper III; equation generation, the worked examples and
Table 1 in appendices; introduction around three ideas. 47 -> 39 pages, about 30 of main text.
The single checker node was considered and dropped by the author (no theorem gained, format
change).
Considered and dropped (2026-12-01): one checker node for the affine loop forms with cases
(`while`, `whileAnd`, `whileNe`, `whileNeD`, `whileOr`, `whileCase`) whose meaning is a loop
over a dispatch of cases; it changes the certificate format and the programs that
validation compares, so the old nodes would have to stay as abbreviations.

## Resets and increments of counters (next, 2026-12-04)

Sinn, Zuleger and Veith (J. Autom. Reasoning 2017, open access, read 2026-12-04 except the
figures, tables and proofs): a loop's bound from the increments and resets of its counter
(`TB`, `VB`, `Incr`, reset chains), so that a nest whose inner counter the outer loop refills
costs a sum, not a product. Our potentials already give some of these bounds
(`Loopus2015_big`). Tried by hand on 2026-12-04 on three programs of this shape: none needed
a new checker rule. `Loopus2014_ex1` was blocked by a call behind `&&` in a test (now
exported, quadratic bound in `n`), `DivMinus2` by the exit of `while (ytmp != 0)` (now a
candidate invariant, a number with ranges), `CPU2006_SingleLinkCluster` by its `unsigned`
parameter (`n - 1` may wrap; no range in the harness).

The rest of the gap (2026-12-04, 50 programs without ranges, 26 with): 13 stop at a code shape,
25 have no potential that fits, 13 hit the search's work limit. Ten times the work limit
gains only `DivMinus2` without ranges: the search is not short of effort. Code shapes done
that day: labels no `goto` names (`speedpldi2` certified), `a = b = e`, `if (v++ > e)`
(`unperfect`, `noiseTickSize`, `Perl_scan_vstring` then stop at their next construct). Open:
`speedSingleSingle2` fails when an early `return` precedes the loop (8 candidate terms, the
test terms of the early `return` take the places of `n - x`, `m - y`; putting the loops'
tests first lets them in but the search still fails: a second cause, not found); `unsigned`
arithmetic: postponed by the author on 2026-12-04 (what is left is the conversion of an
unsigned value to a signed one, `int a = n`; it would help only `CPU2006_SingleLinkCluster` in
TPDB and no TACLeBench loop that the diagnostics point to).

Faster-growing bounds (2026-12-04, the author's choice): `while (v-- > e)` lowered as
`while (v > e) { v--; ... } v--` in the potential mode (amir2, amir3, cBench_inflated_stored),
and exponential terms `b^max(0, e) * p` (Lean `ExpTerm`, Paper I `prop:pot-exp`, search
`solveE`: amir1, amir6, amir7, non_linear18). TPDB 277 -> 284 for all inputs (KoAT2 288); the gap
43 without ranges. Numbers from exponential terms with ranges: done when `b^E` is at most a
million (TPDB's ranges, up to 1000, give none). Products of two or more multipliers: Lean
`MonoPot`, Paper I `prop:pot-prod`, and a last retry of `solveL` with products of the parameters
(one or two, degree 2 and 3): a triple loop over `m` is certified (a bound of degree 4, looser
than `m^3`); TPDB unchanged. Open: jama_ex6 needs products of differences of inputs
(`(d - c + 1) d`), the search tries single parameters only; textbook_ex3 fails for a reason not
found yet; size02/size09/size12. `speedSingleSingle2`: a third set of 10 terms (the loops' tests,
the tests inside loops, their values at the entry) was tried and does not help either.

## Polynomial potentials (next, chosen by the author on 2026-12-04)

The multiplier rule (`prop:pot-mult`) and the product rule (`prop:pot-prod`) are special cases
of polynomial potentials: a bound is a polynomial of bounded degree (about 3) in terms
`max(0, e)`, `e` affine (loop ranges, inputs, differences of inputs). Read for it (local notes):
Carbonneaux et al. CAV 2017 (Pastis: monomials over `max(0, P)`, weakening by nonnegative
"rewrite functions" with LP weights), Handelman 1988 (a polynomial positive on a compact
polytope is a nonnegative combination of products of its linear facts; the linear case is
Farkas/Minkowski), Chatterjee, Fu, Goharshady CAV 2016 (Handelman certificates by LP for
polynomial ranking functions). Only the easy direction is needed by the checker.

State (2026-12-04, end of day): the checker side is done (Lean `PolyCore`/`Poly`: polynomials,
`handelman_sound`, `polyCheck_sound`; `QPot.po`, `QCert.poly`, `ppVal_toPP`; checker program reads
`"po"`/`"poly"`; Paper I `prop:pot-poly`). The producer is not: a first attempt (multipliers from
the inner loops' ranges over the inputs, e.g. `d - c + 1` for jama_ex6, which the search then picks
correctly) still fails on jama_ex6 and textbook_ex3: comparisons with 7-8 terms of unknown sign
(limit 6; with 9 and four times the cases, still no solution, 11 s); reverted. Next: a producer
that emits `poly` certificates (an LP over the potentials' coefficients and the Handelman weights,
cases on the signs of the factors), or a sharper case split in `solveL` (signs from the invariants
of each component's premises).

Producer, step 1 (2026-12-04): `core/PolyCert` builds the certificate of one comparison of
polynomial potentials (cases on the signs of the factors, impossible cases closed by Farkas, the
larger potential's terms telescoped against the atoms, a linear program for the rest) and checks
it as an identity before returning it. Test mode `CROSSCHECK_POLY_CERTS=1` re-proves every
comparison of the potentials found that way: on the 553 TPDB programs, 10,407 comparisons, 270
certificates accepted, 0 rejected; certificate tests pass with it.

Producer, step 2 (started 2026-12-04, branch `poly-search-wip`, not merged): a last retry of
`solveL` with multipliers over the inputs (`d - c + 1` for jama_ex6), its comparisons with terms of
unknown sign guessed positive (`optimistic`), every comparison then proved by `polyCertificate` or
the result dropped. It now proposes potentials for jama_ex6 and textbook_ex3, but cannot prove
them yet: jama_ex6 has more than 64 sign cases, textbook_ex3 a case without a certificate; and it
costs about 30 s on those functions. Kept on main: the checker leaves out terms of coefficient 0
(Lean `toPP`, `tsVal_filter`), so their factors need no sign. Next: see which terms and cases are
involved (fewer factors per comparison, signs from the invariants), then the cost.

Design (written in Lean first): each comparison `w + B <= A` is checked once per choice of
the signs of `B`'s terms (as `potLe` does), `B` then an exact polynomial; `A`'s terms are atoms
`t_j` with the facts `t_j >= 0`, `t_j - a_j >= 0` (true for `t_j = max(0, a_j)`; `A` has
nonnegative coefficients); the certificate is a polynomial identity
`A(t) - w - B = sum c_alpha prod f^alpha`, `c_alpha >= 0`, `f` the premises, the sign facts and the
atom facts, checked by expanding both sides (a computable polynomial library in the checker core,
no mathlib). Soundness: evaluate at `t_j = max(0, a_j)`. It would subsume `potLe` (degree 1),
multipliers and products; exponential terms stay a separate rule. Then the checker's JSON, then
the producer (an LP over the potentials' coefficients and the weights `c_alpha`, degree capped).

## Other directions, by expected effect on the comparisons

- **Across calls** (Infer bounds 25 more TACLeBench functions): summaries in the parameters.
- **Machine code**: 278 of 403 kernel loops certified (Clang, both assumptions); the others are
  grouped by `benchmarks/cycles/classify_loops.py` (exit on a value returned by a call 22, on
  data loaded from memory 16, a counter against a parameter 20, ...).
- **aiT**: a direct comparison needs a licence (academic licences have existed; the author's
  request to make).
- **Hardware**: `benchmarks/hardware/hw.py` on an STM32F0 board when it arrives (timing of the
  emulator and certified bounds against the board).

## Packaging (deferred by the author on 2026-11-28)

Goal: redistribution in distributions and integration in compilers and linkers. Done:
install rules and `--version` for the plugin (`166fb19`); the checker without `Lean.*`
(`JsonCore`, `e8ccebc`: 6.5 MB instead of 124 MB, 5 ms instead of 54 ms per run).

1. The checker without a Lean toolchain: ship its Lean-generated C (about 118,000 lines,
   `.lake/build/ir`) and Lean's runtime sources (Apache-2.0) with a CMake build,
   and a C interface (`@[export]`, e.g. `check_certificate(const char *json)`) for in-process
   use. The Lean sources stay the preferred form for modification.
2. The IPET cycle-certificate producer (`m0.py`, `wcet.py`, `ipet.py`, about 2,000 lines)
   ported to C++ with HiGHS's C++ API (MIT; untrusted: it only proposes multipliers);
   byte-identical certificates on TACLeBench required.
3. `binloops.py` (3,800 lines) ported the same way.

Integration model: the producer inside the compiler or linker (C++, Z3 and HiGHS optional)
emits certificates; the checker stays small and independent (like `llvm-objdump` beside the
compiler).

## Measured and set aside

- **Finer frame model** (2026-11-27): an address of the frame allowed in any register used
  only as a load base: +1 loop on the Clang kernels, 0 on GCC and on the larger programs; the
  loops that forcing `--frame` gained are in functions that do write their frame through other
  registers (`benchmarks/cycles/README.md`). Revisit only with a points-to model of the frame.
