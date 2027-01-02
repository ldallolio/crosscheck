# Plans and perspectives

Working notes on where CrossCheck stands against other tools and what to do next, kept by the
author and the assistant (re-introduced on 2026-11-28 at the author's request; the planning
documents of November 2026 were removed on 2026-11-22 and are in git history). This is a
planning document, not part of the papers or of the review record (`AI_USAGE.md` keeps no
list of open items). Each idea says what was measured and where the figures come from; update
or delete an entry when it is done or abandoned.

The order of the work ahead (completing the graph engine, generalizing it, a stronger theory) is
in `roadmap.md` (2026-12-25).

## Where CrossCheck stands (2026-11-28)

What no other tool gives: every bound comes with a certificate that a checker proved in Lean 4
accepts independently (source bounds, Cortex-M0 cycle bounds, loop bounds on the machine code).

| Benchmark | CrossCheck | Others | Source of the figures |
|---|---|---|---|
| TACLeBench loop bounds, 208 loops reached, in context | 151 bounded, 132 equal to the flow fact (2026-12-25) | oRange 131 / 127; LLVM ScalarEvolution 113 | `benchmarks/tacle/README.md`, Paper II `tab:tools` |
| TACLeBench functions with a bound (of 267) | 165 numeric | Infer 190 + 14 symbolic; KoAT2 119 + 23; CoFloCo 128 + 11 | same |
| TPDB `Complexity_C_Integer`, 553 programs | 13 as is; 285 with inputs in [-1000, 1000] (284 before the loops with four cases, 2026-12-06; 279 before the integer rounding, entry facts, disjunctive cases and skipped loops, 276 before the affine-equality candidates and entry-decided cases, 2026-12-01; 249 before the loops analysed per case of their entry and with a potential per case, 215 before the size bounds, 2026-11-28), 269 of them certified (266 before the ends of a body checked per path, 2026-12-06; 265, 262 and 260 before, 238 before the cases, 166 before `whileSz` and `assume`, 195 before loop tests with calls, 218 before conjunctions in `if` tests, 226 before `whileNeD`, 228 before disjunctions in `if` tests, 234 before partial conjunctions, 235 before the richer second attempt); 195 certified for all inputs (`symbolic`; 194, 192, 191, 187 and 185 before, 168 before the cases, 147 before); with certificates with potentials (2026-12-04): **275** certified for all inputs (22 bounded by neither KoAT2 nor CoFloCo), and with ranges 319 (35 numbers from potentials) | KoAT2 288; CoFloCo 264 | `benchmarks/tpdb/README.md` |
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
`CookSeeZuleger-TACAS2013-Fig8b` for all inputs. TACLeBench: no change. Not certified: loops with early exits or updates in the test (3), symbolic entry bounds (2). Urban's piecewise-defined ranking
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
  Retired on 2026-12-25 (node, Lean proof, generator): graph certificates bound every function
  that used it at least as low (`docs/plan/graph-engine.md`); `valid_whileSize` stays.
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

## Graph-based engine (started 2026-12-11)

Design and milestones in `docs/plan/graph-engine.md`: certificates as annotated refinements of
the source's control-flow graph (control-flow refinement checked, not trusted), one
obligation per edge by `checkPot`, potentials of all nodes from one linear program. Done
(2026-12-11): Lean (`graphValidated_sound`, an example by `decide`), the checker program, the
generator (option `graph-certificates`), Paper I. Measured: TPDB 240 functions against 280
for certificates with potentials (15 only by the graph), TACLeBench 157 against 160, about 7
times slower; no special case retired yet. Next steps in `graph-engine.md` (the `t07` gap,
straight-line chains as one segment).

Open after the precision work (2026-12-18; the author asked to keep them on the roadmap):
- **Amortised costs.** Potentials that carry what earlier iterations saved across a whole
  nest, so that a loop whose inner work is shared over the outer iterations is not bounded by
  the product of the two bounds. TACLeBench `fft_bit_reduct` (402,530,240, about 1.5 times its
  amortised cost) needs it; neither engine has it (only `triOk`/`whileUp` for triangular nests).
- **The minimum of two inputs** (closed 2026-12-19): TPDB `Amir-Minimum`'s program certificate
  has `5 + 15 y`, not a minimum; the graph certificate added up its two entry cases' potentials
  (`15 x + 15 y`) and now pays one with the other (`10 + 15 x`; `graph-engine.md`).
- **heapsort.** TPDB `heapsort` has `42 + 42 size` as a graph certificate, where the older
  engines gave about `6 size`. Understand why: the invariant `i <= size` holds only in the copy
  with `size > 0`, and that refinement is found (with 12 terms in the light attempts) but its
  bound is no lower; find what the older engines' certificate uses that the graph search
  cannot express or does not try.

## The TPDB gap on 2026-12-11 (36 programs)

Rebuilt from a full run: 38 programs bounded by KoAT2 or CoFloCo and not certified, by the
generator's stated cause: 6 "potential not shown positive by the invariant", 3 "symbolic entry
bound with a symbolic body bound" (nests whose inner bound is a product), 10 "potential unbounded
on entry" (mostly exponential: `size*`, `amir*`), about 13 where the search for certificates with
potentials reaches its work limit, about 6 code shapes (`goto`, labels, assignments in tests,
`do` loops with `break`), the rest not bounded by the analysis.

Done the same day (generator only, the checker decides): the analysis' potential not negative as
a candidate invariant (it proves `pot >= 1` only where the body takes a step; `speedSingleSingle2`,
open since 2026-12-04, now linear); in the second attempt, the entry's facts over the program
variables (logical variables eliminated) weakened by the exit flag, before the facts with logical
variables, which in `symbolic` mode had crowded them out of the 12-fact limit (`t62`); each
potential also tried with decrease 1, which the product bound needs (`t62`, `svcomp_b.18`,
quadratic where the tools are linear). Then a `do` loop left by `return` lowered as its first
iteration followed by the loop, the loop as the continuation of the first copy, as `MiniC.elim`
writes it (`cBench_noiseTickSize`: the potential is positive only from the second iteration on).
Then `for (;;) { b; if (c) break; }` read as `do { b } while (!c)` in the exporter and the
generator (`minic::breakAtEndLoop`) and peeled the same way (`cBench_set_color_ht`).
TPDB 196 -> 201 certified, 293 -> 297 either way, 325 -> 326 with ranges. The second attempt
(`tierMode`) runs only when the first lowering cost at most 4000 Z3 problems: the same shape with
other constants (`ticks` with `j++ > 100`, `int i = 0, j = 0`) crosses it and stays uncertified.

Then (same day): a loop whose potential is shown positive, or bounded at the entry, only once
its test has passed is certified once per side of a comparison of its test that the entry does
not decide (`if (g) L else L`, a test of weight 0 that `nf` drops; the copy where the loop is
not entered has a dead body), no new checker case (`heapsort`); the potentials of every
comparison of a conjunctive test are tried (`Loopus2011_ex3`); `symbolicUpper` falls back on a
projection that substitutes the equalities first when Fourier-Motzkin elimination reaches its
cap (`speed_pldi09_fig4_5`, and 12 programs certified only with potentials get an ordinary
certificate); `x = y / c + k` stored as `x = y / c; x = x + k` in the exporter and the
generator (`minic::divisionPlus`; `realheapsort`, `realheapsort_step1`, quadratic where the
cost is `n log n`). TPDB 201 -> 218 certified, 297 -> 302 either way, 326 with ranges.

Next by cause: (the three nests with a product body bound, `nestedLoop`, `nested_loop`,
`AliasDarte...-nestedLoop`, are bounded since the search loop by loop, 2027-01-01); `cBench_set_color_ht`'s certificate is not validated
(an assignment in the test of `for (i = nx; --i >= 0; )`); `realheapsort*` are not validated (a
call in a loop test); `complex`, `complex_tr` (decrease not certified: inner loop whose step
depends on a branch on `b`); the exponential ones (`size*`, `amir4`); `amir8` and `realshellsort` are bounded
since 2027-01-02 (terms over every assigned variable, over what reaches the counters through assignments, signed
quotients of negative numbers); `SingleLinkCluster` has no bound in `n` (`int i = n - 1` with an unsigned `n`); programs that the
analysis does not bound (`x*x` tests, `goto`).
`CROSSCHECK_GEN_DEBUG=1` prints, per loop of the certificate generator, the invariant kept with
the entry, the failed positivity checks and the cause of a failure.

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
`solveE`: amir1, amir6, amir7, non_linear18). TPDB 277 -> 284 for all inputs (285 since 2026-12-05; KoAT2 288); the gap
43 without ranges. Numbers from exponential terms with ranges: done when `b^E` is at most a
million (TPDB's ranges, up to 1000, give none). Products of two or more multipliers (a
special checker rule at first, polynomial terms since 2026-12-05), and a last retry of `solveL` with products of the parameters
(one or two, degree 2 and 3): a triple loop over `m` is certified (a bound of degree 4, looser
than `m^3`); TPDB unchanged. Open: jama_ex6 needs products of differences of inputs
(`(d - c + 1) d`), the search tries single parameters only; textbook_ex3 fails for a reason not
found yet; size02/size09/size12. `speedSingleSingle2`: a third set of 10 terms (the loops' tests,
the tests inside loops, their values at the entry) was tried and does not help either.

## Polynomial potentials (chosen by the author on 2026-12-04; checker side done 2026-12-05)

Done: one checker rule for every comparison of potentials without exponential terms (Lean
`PolyCore`/`Poly`, `polyCheck_sound`; Paper I `prop:pot-poly`; the easy half of Handelman 1988,
with the integer rounding `r < n` and signs proved instead of split, `CaseTree.fix`). The special
rules for multipliers and products (`hiLe`, `moLe`, Paper I `prop:pot-mult`, `prop:pot-prod`) were
removed from Lean, the checker program, the papers and the tool; certificate format version 2.
The tool's search still guesses multipliers and products, then writes them as polynomial terms
(`flatten`) and proves each comparison with `core/PolyCert`. Coverage before the switch, every
non-exponential TPDB comparison re-proved this way: 10,482 of 10,482, no extra time.

Done (2026-12-05, branch `poly-search2`): the search for bounds that are products of inputs, in
the manner of Carbonneaux et al. (CAV 2017): at each program point, the loop terms whose variables
have a value there, times products of at most two or three multipliers (ranges of inner loops
pushed out to the inputs); one linear program chooses every coefficient with every comparison's
certificate weights (one fact times a piece of a term per case). Z3 cannot solve these programs
(10^4 to 10^5 unknowns) in time; HiGHS does in about a second (`core/BigLp`, required since 2026-12-06,
limited in iterations). TPDB: 288 programs certified for all inputs, as
many as KoAT2 (291 on 2026-12-06, after the loops with cases of that day; 292 on 2026-12-07, after the search for products of two loop terms): textbook_ex3 (degree 4), jama_ex6 (degree 3), jama_ex4, CPU2006_xdr3dfcoord.
The checker needed a speed-up for these certificates (zero terms dropped, terms merged after each
product: 53 min -> 0.1 s).

## General theorems instead of special cases (chosen by the author on 2026-12-06)

The order agreed on 2026-12-06:

1. **Piecewise-linear certificates** (done 2026-12-06, branch `pl-certs`). One loop node,
   `whileP` (a loop with cases), replaced `whileNe`, `whileNeD`, `whileOr` and `whileCase`. The
   author had dropped a narrower version on 2026-12-01 and chose this one on 2026-12-06. Its parts:
   - the test: any disjunction of conjunctions of `g ≤ 0` and `a ≠ 0`;
   - the body: a tree of tests of weight 0 that picks a case, each case with its own potential
     and its own copy of the body;
   - the proof obligations, each a Farkas certificate or a proof that the situation cannot occur:
     the entry, positivity, every transition from one case to the next, and the exit.

   The cases form a partition (the tree of tests), so no proof of coverage is needed. Lean:
   `check_sound_cases` (with `checkCases`, mutually recursive with `check`); examples `neCert`,
   `gcdCert`, `orCert`, `caseCert` rewritten with it. The generator writes its four internal kinds
   as `whileP` (`asWhileP`, every certificate computed by the prover). GitHub run of 2026-12-06:
   all 70 special loops of TACLeBench and TPDB converted, every figure unchanged, 0 rejected.
   Reluplex (Katz, Barrett, Dill, Julian, Kochenderfer, CAV 2017) splits the cases of `max(0, x)`
   lazily in the simplex. Its successor's proofs are reported to be the same shape: trees of case
   splits with Farkas leaves. Both are to be read before they are cited.

   Done the same day: every comparison of potentials is a tree of cases (`polyCheck`; Lean
   `potLeT`, `potLeT_sound`). This replaced `potLe`, which checked one Farkas certificate per
   subset of the terms. Paper I lost `prop:pot-compare`. GitHub run: 21,231 comparisons that were
   already trees, plus 264 final-number certificates and 323 comparisons inside exponential terms
   moved to trees; every figure unchanged, 0 rejected.

   The machine-code checker (`ThumbDataCore`) needs no change: it already has cases of the
   invariant (`alt`), a potential per case (`potAlt`) and the case of each successor named in the
   certificate (`pick`), so no coverage proof. Merging the two would only share code across very
   different data (registers and flags against C variables).

   Done the same day: the generator finds loops with four cases (two conditions) where one
   condition is not enough, and writes every loop with cases through one path (`whileP`). TPDB with
   ranges: 285 bounded (was 284), nothing lost; certified figures unchanged. Then (2026-12-06, the two open
   points): a body that ends in a conditional now has one *end* per branch (`checkEnd`), where the
   checker proves the decrease on that path, so the lowering no longer loses what a branch knows
   (`min_rf`, `TelAviv-Amir-Minimum`, `Lobnya-Boolean-Reordered` certified); and an "or" test of
   disequalities is a loop with cases whose test has two parts (`walk`). `Lobnya-Boolean-Reordered` for all inputs
   followed the same day: when the starting cases have no common bound, the loop is certified once
   per starting case (`if_0 (form <= 0) L else L`).
2. **Cutting planes** (2026-12-06, done in part): Chvátal–Gomory proofs of any depth were already
   accepted, as nested `weaken` nodes, each step one rounding of `entails1`; stated and proved
   (`entailsCP_sound`, example `cpCert_checks`) and written in Paper I. Not done, on purpose:
   the gcd rounding of `PolyCert` is already that same single rounding, and the congruence rules
   of `ThumbDataCore` (a value is a multiple of 4) are not inequalities, so cutting planes
   cannot replace them (that would need Presburger arithmetic). Left as an experiment: a
   generator search for deeper roundings, only if a measurement shows programs that gain.
3. **Growth by a factor** (2026-12-06, done in the checker): one checker node `whileGeo` for a
   potential that shrinks (`a·V' + c ≤ V`) or grows (`a·V + c ≤ V'`, below a limit), `a ≥ 1`,
   `c ≥ 0`, not both `1` and `0`; it replaced `whileLog` and `whileGrow` (their JSON is no longer read:
   no compatibility with earlier certificate files until the release on Reservoir), proved by `geoDown_sound`, `geoUp_sound` through the linear loop rule. New: the
   step `c` (example `heapCert_checks`, a heap index `i := 2i + 1`). Not done: the generator
   still writes `c = 0` only (a search for `c` would need an analysis that finds such loops);
   the logarithmic potentials of machine code (`ThumbDataCore`, `LoopCert.log`) and the
   exponential terms of `PotChecker` keep their own rules (different checkers and data).
4. **One checker**: potentials only. It would replace `whileUp`, `triOk` and the
   quadratic terms of `SB`. It needs summaries of callees in their arguments (resource
   polymorphism, after Hoffmann).
5. **Recursion in the checker** (2026-12-07, done in the checker and for functions that call
   themselves in the generator). Certificates with potentials now cover recursive groups:
   functions that call themselves or each other, and that also call other functions, with no
   extra trust (Lean `PotRec`, `recGroupOk_sound`, `MiniC.recValidated_sound`). Each function
   has a summary of its own and a rank that falls at every call inside the group. The plugin
   writes them for functions that call themselves and for groups of functions that call each
   other (`tests/certificates/recursion.cpp`: TACLeBench `fac` with `n >= 0` required,
   `even`/`odd`, `ping`/`pong` whose ranks `2m - 3`, `2k` come from a linear program). Not done:
   - an argument like `n / 2`: done 2026-12-10 (stored first into a scratch variable with the facts
     of `div`, in the exporter and the generator), with logarithmic terms in potentials and
     summaries (Paper I `prop:pot-log`; `bits`: `3 + 6 log2(2 n)`). Only tried when every call of
     the group at least halves a rank that is one parameter; logarithms of other values (`hi - lo`
     halved, divide and conquer with two calls) are not searched yet; no number for a bound with
     logarithms (the checker's number has none);
   - potentials with halves, which would need a divisor in recursive certificates;
   - done since (2026-12-07): calls that give the caller its locals back (frames, `split`), and
     bounds with squares (`sorter`, `3 + 30 n + 30 n^2`);
   - squares of differences of parameters, such as `(hi - lo)^2`: done 2026-12-09 for a function that
     calls itself once (summaries define logical variables from the others, `FunCert.defs`, computed
     by the checker at each call; `rangeDown`), and on 2026-12-10 for a function that calls itself twice
     on the parts of its range (`rangeSort`, quicksort's shape: `3 + 18 d + 14 d^2`, `d = hi - lo`).
     The search adds the sizes of the parts at two calls (`hi - lo - 1`, taken before the arguments
     are stored into the parameters) and leaves out the parameters as terms when the rank is a
     defined difference (their unknown signs made the linear search give up after its 250 cases).
     Each number of the bound is lowered again while one falls (a smaller constant lets a
     coefficient fall); `split` then gets `3 + 23 n`;
   - TACLeBench `quicksort` (2026-12-11, analysis only): its two sorts get loop bounds in context
     (14 of its 16 loops, 6 before): pointers moved in steps of the element size `es`, a parameter
     (stride families), more invariant candidates (the loop test weakened by one, the tests of
     nested loops), and the recursion inside the outer loop counted by visits of the loop's head
     (`recLoop`). The partition bounds are the size of the range (up to 37 times the count of the
     built-in input). Left: `main` stays unbounded by `quicksort_init` (floating point) and
     `quicksort_strcmp` (a string's length); certificates do not follow stride families (the
     generator still models addresses), and the callee defined in another file.

Domains: loops bounded by the contents of arrays (sparse matrices, strings, fields of
structures; the main blocker of CMSIS-DSP), and the cost of CMSIS-NN inference.

**Arrays (started 2026-12-08, branch `arrays`; the first of the order chosen by the author that
day: arrays, loops as recursion, squares of differences, divide and conquer).** Done in Lean and
in the checker program: a *cell* is a variable that stands for an element `a[e]` of an array the
function does not write; its value is read from the array whenever it is evaluated, so after
`x := a` a cell whose index mentions `x` is its *partner* before (`Lin.substA`); properties of
the arrays for every index (`ArrPre`, assumed, printed as ASSUMED) are used at given indices
(node `arrFact`); `read` nodes in mini-C, `ACmd` and `PCmd`; `checkPotA_sound`,
`MiniC.potValidatedA_sound`. Next, the plugin:
1. annotation `CROSSCHECK_FORALL(j, guard, fact)` (statement expression declaring `j`), read at
   the start of a function into properties over the parameters' logical variables;
2. lowering: `x = p[e]` with `p` a parameter pointing to `const` integers, `e` affine, `x` a
   tracked signed variable: node `Read` with a cell for `p[e]` (created on demand); after each
   read, every property instantiated where its guards are proved (node `ArrFact`); every
   elimination of `x` (assignments, unknown values, calls) also eliminates the cells whose
   index mentions `x`; replicas of `substA`, `freeA`, `frameOfA` in `Cert.cpp`;
3. exporter: the same reads as `{"s":"read"}`, the array number being the parameter's index;
   `CROSSCHECK_FORALL` skipped like `CROSSCHECK_REQUIRE`;
4. `PotSynth`: cells as variables; an assignment moves the coefficients of cells to their
   partners (a term without a partner gets coefficient 0); the negations of the instantiated
   facts are candidate terms (`nnz - rowStart[i]`);
5. test `tests/certificates/arrays.cpp` (compressed sparse rows), must-reject mutations, a Lean
   example made from the generator's certificate (`scratchpad/tools/pot2lean.py`), docs.
To read before citing: Bradley, Manna and Sipma's array property fragment (VMCAI 2006).
State 2026-12-08: steps 1-4 done (`spmv`: `18 + 15 n + 10 (nnz - rowStart[0])`, linear in
`n + nnz`; `rows`). Fixed 2026-12-09: an inner loop right after the reads (`clearRows`) got no amortised
potential, because the search copied the potential back through the reads to the top of the outer
body, where the facts of the arrays are not known; each fact now keeps a potential of its own
(`Ob::cut`). Open: no `no_` case of mini-C for reads (every other form is an unknown value on both
sides). Also a Lean
checker for the proofs of neural-network verifiers (Marabou), with exact arithmetic. That would
certify the network with exact numbers, not its floating-point computation; this gap is open.

## Other directions, by expected effect on the comparisons

- **Speed on large programs** (2026-12-31, CPU with every format): `cjpeg_transupp` 45 minutes, `mpeg2` 43, `h264_dec` 25,
  `susan` 22. Nearly all of it in functions that end without a certificate. Done: no search, in either format, when a
  loop may run for ever for all the generator follows (`mayRunForever`: a state that comes back, or a counter that
  nothing stops, `ci < p->num_components`); no open-ended search of whole numbers with 32-bit constants. Open:
  (1) the analysis of deep nests (`h264_dec`, `cjpeg_transupp`: loops nested six or seven deep, each inner loop
  analysed again in every round of each loop around it): since 2026-12-31 the solver's questions are recognised when
  only the numbers of their symbols differ (`Renumber`, `CROSSCHECK_NO_RENUMBER` disables it) and the search for a
  loop's potential is remembered: 303 s to 143 s and 238 s to 144 s, the same reports. What is left is mostly the cost
  of forming the questions (1.1e8 facts in `h264_dec`): keep an inner loop's result for the same entry facts;
  (2) functions with a potential for every loop and no certificate (`mpeg2_dpframe_estimate`, 56 attempts).
- **Where the graph search's time goes** (2026-12-31, all attempts of a regression run, 1,225 functions, 37,000 s; logged in
  `CROSSCHECK_CLOCK_LOG`): 13% until the first certificate, 51% trying to improve it, 37% in the 264 functions that never
  get one. The first attempt finds it in 917 of the 961 that do, the latest success is attempt 40. Open: an option for the
  effort of the search (the first certificate and the cheap improvements, or everything), limited by work, not time.
- **When to stop, instead of trying everything** (2026-12-31, proposals; 394 functions measured). Of 352 whose bounds could be
  compared, 237 were never improved after the first certificate (half of the time spent improving) and 115 were, by 8% in
  the median, over 2 times for 23 and over 10 times for 14; 70 of the 115 had their last improvement at the next attempt.
  (1) A target: a bound given by the user or by the last run, never trusted. It may only say "not there yet, go on"; it is
  never a reason to stop (author's decision, 2026-12-31: a better CrossCheck must be free to go below it).
  (2) A run of the graph that costs as much as the bound: the certificate is then the best for its model (after Wang and
  Hoffmann, POPL 2019, who look for a run on which every inequality of the derivation is tight; roadmap C5). The only
  reason to stop early; done 2026-12-31 (`core/TightRun`). It is evidence at the inputs tried (the ends of the ranges
  exactly, and samples inside up to 1/32 of the bound, or samples when there are no ranges), for the graph as modelled, where a call costs its bound.
  Of the certificates with the same number, the one with the lowest formula inside the ranges is reported, kept apart so
  that the refinements' path does not change (21 formulas lower on the tests and TPDB, `textbook_ex4` 4,007,003 to
  `3 + 7 n + 4 n m`). Measured with the rule on numbers alone: 2,900 s to 911 s of CPU on the 140 programs with ranges
  where it stops a search, 9,954 s to 9,239 s on 87 without; about 7% of all: most time goes where no such run is found.
  The rule as merged also compares inside the ranges: 375 certificates reached instead of 415, 60 files with more
  attempts (at most 510 s of 38,700 s more); on the full regressions no certificate lost, no number changed, 23 formulas changed.
  (3) One growing program instead of many searches (author's decision, 2026-12-31; counterexamples as in Gonnord,
  Monniaux and Radanne, PLDI 2015). Done 2027-01-01 for the products of terms (`refit`), as a filter: the comparisons
  are required at sample points alone, points that the answer misses are added, and without an answer there the whole
  program has none and is not built; otherwise it is searched as before, so the filter never chooses the potentials.
  Tried first and set aside: the answers of the grown program taken as the potentials (other, less round coefficients:
  bounds higher, and proofs on which Z3 ran for minutes past its limits). The gain comes from the programs ruled out
  before they are built and from the conditions of each comparison, kept and reused (`gConditions`); added points ruled
  out only 7 of 341 programs, so they have a small work limit. Regressions: no certificate lost, no bound higher, one lower (TPDB `Ex3.09`
  with ranges, 24,012 to 18,008), CPU 17,200 to 14,587 s and, with ranges, 23,801 to 19,560 s (17% less together; the
  roadmap's goal is a third). Slower: TPDB `nestedLoop`, 44 to 77 s, in the filter's first solve.
  The linear search's answers are kept too (`solveLBounded`, 2027-01-01): of 22,346 searches on the programs without
  ranges, 1,899 repeat one made before with the same work left, among them those of TACLeBench `fft` that the clock
  stops after 80 s each. Every certificate, number and formula the same on the full regressions. Set aside
  (measured on the 26 certificate tests, 4,463 s): the same filter for the linear search. 3,639 searches are proved to
  have no answer, 0.1 s each; the points rule out 500 of them, about 50 s, and cost 109 s. Also set aside: for a program
  too large to build (TPDB `nestedLoop`, over 600,000 unknowns against a limit of 400,000), only the products of terms
  that an answer at the points uses, chosen for the whole program (70 to 110 products: still too large) or slot by slot
  with those of the next slots (10,000 to 50,000 unknowns: no solution). On eight programs, no new certificate for
  TPDB `nestedLoop` without ranges, the `nestedLoop` of SAS 2010 or `set_color_ht` (KoAT2 and CoFloCo bound all
  three). (`set_color_ht` lacked a fact, not size: bounded since
  the facts after a conditional inside an edge are joined. The TPDB figures in Paper II and `benchmarks/tpdb/README.md`
  are from before it: run again when the papers are updated.) The certificates of simpler variants use 3 products per copy on average, at most 5, and 15 to 29 in all.
  Also set aside: leaving out of the products the facts that are another one plus a constant (`n + 1 >= 0` beside
  `n >= 0`). The conditions keep the same solutions with a half to a third of the unknowns, but the solver's answer is
  another one of the same value, not always proved after rounding (test `insertion`: 90,296 to 18,010,100). Only for the
  programs too large with all facts: no new certificate on the files as they are, TACLeBench `ludcmp` 3,257 to 2,879,
  and 24% more CPU. Left: the product programs that have an answer, the searches with unknown terms, and the large
  functions.
  (4) Loop by loop. First step (2027-01-01, `LoopGuardsScope`, `roundTerms` in `GraphCert.cpp`): before the searches
  for products, one small program with the loops' guards alone, less one where the loop holds another, and their values
  where the loop is entered, carried out through the loops around it (`N - k`, `N - i`, `N`), times the inputs that limit
  the inner loops. TPDB `nestedLoop` (`13 + 15 n + 8 N + 16 m n`) and the `nestedLoop` of SAS 2010
  (`10 + 7 n + 4 N + 8 m n`) bounded for the first time, on their first attempt. Their obstacle was neither a missing
  fact nor size alone: in SAS 2010 no search had `m` as multiplier, `n - i - 1` and `N - i` together (the eight terms
  were taken by the tests that leave the loops), and for TPDB those with enough terms were too large. Not in the attempts
  with copies by signs (`counterex1b` became higher). Later retries now also win at the same number when their formula is
  lower inside the input ranges (`lowerThan`; test `decompose`, and 15 TPDB programs with ranges).
  Full regressions (the files whose search changed run again with the last version): no certificate lost, no bound
  higher; lower `nested_loop` with ranges (16,522,764 to 16,022,013), `inflate_stored`, `xdr3dfcoord`, `sendMTFValues`,
  tests `twoPhase` and `advance`; constants replaced by formulas of the inputs at the same number (`67` to `7 + 6 n`).
  CPU on the 53 files run again, 8,632 to 6,430 s: about 5% of the two regressions.
  Next: the large functions without a certificate.
- **Clock stops of the linear search** (60 s of CPU, `kLinearSeconds`): since 2026-12-31 the main solve by HiGHS is
  limited by work (`kHighsWork`, iterations times rows) and its time is not counted (`WorkLimited`): TPDB
  `counterex1a` with ranges no longer depends on the load. Left to the clock: steps of Z3 that do not look at their work
  limit (`z3 first`, `exact fractions`, `exp z3 first`: 9 of them on `cBench_set_color_ht`, without an answer) and
  whole coefficients by branch and bound.
- **The older format**: on TACLeBench's sequential programs graph certificates cover 252 functions, the older format
  195; only the older one: `g723_enc_g723_24_encoder`, `gsm_enc_Weighting_filter`, and DEBIE's `InitData_RAM`.
- **Random tests with memory**: done 2026-12-30 (`fuzz_bounds.py --memory`, ctest `random_loops_changing_memory`:
  loop tests that read an array, a volatile variable or a call; on 2,304 functions 38 wrong bounds with version 1.0,
  none with the fix).

- **Updates inside expressions** (`*p++`, nested assignments, loop tests): done 2026-12-30 (`minic::movableUpdates`).
  TACLeBench's sequential category: 195 of 210 functions certified in the ordinary format (171 before); 9 of the
  15 left have a loop test with an update, which only certificates with potentials and on graphs split. Open: a call
  inside an update that may not run (refused); `do` loops whose test has an update.

- **Across calls** (Infer bounds 25 more TACLeBench functions): summaries in the parameters.
- **Machine code**: 278 of 403 kernel loops certified (Clang, both assumptions); the others are
  grouped by `benchmarks/cycles/classify_loops.py` (exit on a value returned by a call 22, on
  data loaded from memory 16, a counter against a parameter 20, ...).
- **aiT**: a direct comparison needs a licence (academic licences have existed; the author's
  request to make).
- **Hardware**: `benchmarks/hardware/hw.py` on an STM32F0 board when it arrives (timing of the
  emulator and certified bounds against the board).
- **Non-polyhedral certificates** (noted 2026-12-19 at the author's request): if polynomial
  potentials are ever certified by sums of squares (semidefinite cones) instead of Handelman
  products and linear programs, the image of the cone may not be closed, and the classical Farkas
  alternative then fails (a certificate may exist only in the limit). Pouchol, Trélat and Zhang,
  "Generalisation of Farkas' lemma beyond closedness: a constructive approach via
  Fenchel-Rockafellar duality" (arXiv 2603.11859, 2026) give necessary and sufficient conditions
  without closedness and build the solution from an unconstrained dual problem. Not needed today:
  every cone of the current certificates is finitely generated, hence closed, and the checker's
  multipliers are exact.
- **Neural networks, after the graph checker replaces the old checker nodes** (author's decision,
  2026-12-19: only once the old loop nodes are retired): Reluplex (Katz, Barrett, Dill, Julian,
  Kochenderfer, CAV 2017) verifies ReLU networks with the simplex method, splitting a ReLU
  `max(0, x)` only when needed. Potentials are sums of `max(0, e)` and the graph engine splits
  their signs as cases, so two uses: (a) cost and other bounds of code that evaluates ReLU
  networks; (b) lazy splitting of signs in the generator's linear search, which now splits every
  open sign up front up to a limit (`kPlainCases`; TPDB `heapsort`'s refinement was refused at 251
  cases for 250).
- **Tropical (max-plus) foundations** (added 2026-12-22 at the author's request; prior work to be
  read before anything goes into a paper):
  (a) *Theory, Paper I.* The worst-case cost from a state is the least solution of a max-plus
  Bellman equation (`V s = max over steps (w + V s')`); potentials are its supersolutions and the
  certificates' Farkas multipliers the dual witnesses, of which Legendre-Fenchel duality is the
  general form. Restate the three ideas of Paper I (least element, potentials, checked derivations)
  and the cycle bounds of Paper III (IPET: a longest path, its dual potentials) in this language if
  it shortens them. To read: idempotent analysis and max-plus spectral theory (Maslov; Akian,
  Gaubert, Quadrat).
  (b) *Max-of-affine potentials, and min by DC decomposition.* Potentials are sums of `max(0, e)`, a
  small class of tropical polynomials; `max(e1, e2, ...)` would express phase loops and piecewise
  ranking functions (now copies by signs), and `min(a, b) = a + b - max(a, b)` bounds such as "the
  first of two exits". The checker already splits comparisons into cases (an extension with a Lean
  proof); the search becomes bilinear, for which DC programming (DCA) is an untrusted heuristic.
  Targets: TPDB phase loops and loops with two exits.
  (c) *Invariants by policy iteration* (Gaubert, Goubault and co-authors; tropical polyhedra as an
  abstract domain, Allamigeon, Gaubert, Goubault): exact max-of-affine invariants without widening,
  with Karr's equalities (step 2 of `graph-engine.md`), instead of the lists of candidates.
  Considered and set aside: soft-min/soft-max (log-sum-exp) in certificates, which must be exact
  (it fits expected or risk-sensitive cost, a different problem; the search is already an exact
  linear program); hypo-convergence formalized in Lean (the right notion for limits of
  approximations, but the prefix semantics already bounds diverging runs without limits, and mathlib
  has little on epi-convergence): a remark in the paper at most.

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
