# TPDB complexity programs (C)

The [Termination Problem Database](https://github.com/TermCOMP/TPDB) holds the
benchmarks of the Termination and Complexity Competition (Giesl et al., TACAS 2019,
[doi:10.1007/978-3-030-17502-3_10](https://doi.org/10.1007/978-3-030-17502-3_10)).
Its directory `Complexity_C_Integer` contains the C programs on which complexity
analysers such as KoAT2 and CoFloCo are evaluated: 553 programs at the pinned
revision (`bf19a3c`, 2025-08-19), in six families. They are functions of integer
parameters, often with nondeterministic values (`__VERIFIER_nondet_int()`,
`nondet()`), and their costs are symbolic (`O(n)`, `O(n^2)`, …).

Unlike TACLeBench, these programs are written for complexity analysers, not for
CrossCheck's question (numeric bounds for real-time code). They show where
CrossCheck is weak.

```bash
# from the repository root, after building the plugin (about 10 minutes)
python3 benchmarks/tpdb/run_tpdb.py --json=out.json [--jobs N]
#   on the author's machine add --extra-arg=--gcc-install-dir=/usr/lib/gcc/x86_64-linux-gnu/13
#   --jobs N: N programs in parallel (the same results; under a minute with 30 jobs)
#   --subset benchmarks/tpdb/subset.txt: 73 programs for day-to-day checks (the slow ones,
#     the recent gains, every 12th program); the figures below are of the full run
#   results are cached in .cache/results/ by a hash of the tool binary, the annotation
#     header, the command line and the source: a rerun redoes only what changed
#     (--no-cache: every program again)
#   --opt=NAME=VALUE: an option of the tool (e.g. --opt=cert-budget=N)
# KoAT2 and CoFloCo answers (stored in results/; to regenerate, several hours with 4 jobs):
benchmarks/tpdb/tools_in_containers.sh 4
```

Results are limited by work, not time, so they do not depend on the machine or its
load: the analyser's search by `budget` and Z3's resource counter, the certificate
generator by `cert-budget` (see `clang-plugin/README.md`). The script stops a run only
after 2 hours (30 minutes until 2026-12-25), as a backstop (`timeout` in the tables); until 2026-11-30 it stopped every run after 120 s, so that a program near that
limit could be bounded on one machine and not on a loaded one. The rows of `--json` give
each run's work (`work_<mode>`: solver, certificate, seconds).

## How each tool is run

- **CrossCheck, as is**: the file unchanged, compiled as C, `--all`.
- **CrossCheck, inputs in [-1000, 1000]**: a script (`harness()` in `run_tpdb.py`)
  adds `CROSSCHECK_RANGE(-1000, 1000)` to every `int` parameter,
  `CROSSCHECK_ASSUME(-1000 <= v && v <= 1000)` after every assignment from a declared
  but undefined function (the nondeterministic values), and `CROSSCHECK_COST(1)` to
  those functions; compiled as C++ for the annotation macros (2 of 553 programs do not
  compile as C++). A bound in this mode holds **for these inputs only**: it is not an
  asymptotic bound, and it is compared with the other tools only on *whether* a
  program gets a bound.
- **KoAT2 and CoFloCo**: as for TACLeBench (`../tacle/koat_in_container.sh`,
  `its_in_container.sh`, `cofloco_in_container.sh`): llvm2kittel per function, 60 s
  timeouts, containers without network. Their bounds hold for all inputs.

The *entry function* of a file is the defined function that no other function of the
file calls (the last one if there are several).

## Results (2026-12-25, GitHub Actions run)

Programs whose entry function gets a bound:

| Family | Programs | CrossCheck as is | CrossCheck, inputs in [-1000, 1000] | KoAT2 | CoFloCo |
|---|---:|---:|---:|---:|---:|
| Benamram_2025 | 14 | 0 | 3 | 8 | 0 |
| Flores-Montoya_2017 | 458 | 14 | 273 | 254 | 246 |
| Lommen_22 | 20 | 0 | 1 | 1 | 1 |
| Lommen_23 | 15 | 0 | 2 | 6 | 1 |
| Lommen_24 | 20 | 0 | 0 | 1 | 0 |
| Sinn_2016 | 26 | 0 | 15 | 18 | 16 |
| **Total** | **553** | **14** | **294** | **288** | **264** |

(2026-11-13: 165 with ranges; then one more in `Sinn_2016`; five more in
`Flores-Montoya_2017` since logarithmic potentials and exact unsigned division, 2026-11-15;
36 more on 2026-11-16, since the search for a potential is repeated with more candidate
invariants. One program, `sipmamergesort2`, exceeded the 120 s
limit in both modes in that run, on a machine shared with other work; it had no bound before.
2026-11-17: 8 more, since conditional expressions keep the facts true in both arms
(`len -= min(len, 64)`) and a disequality in a loop guard is split into two paths
(`while (p != q)`); all 8 are also bounded by KoAT2 or CoFloCo. 2026-11-28: 34 more, from
*size bounds* (KoAT's, Brockschmidt et al., TOPLAS 2016, Section 4.2): a loop with at most k
complete iterations, each of which changes a variable by an amount in [lo, hi], changes it
by an amount in [k·min(0, lo), k·max(0, hi)]. The analysis now adds this range where the loop
is left (16 programs: `t07`, `y += 2` in a first loop bounds a second loop on `y`) and, for a
loop with a loop in its body, at its head, over a ghost count n ≤ k of the iterations already
completed, with k from a first run of the body without these facts (18 more: C4B's `t13`, an
inner loop that empties a counter that the outer loop increments); 32 of the 34 are also
bounded by KoAT2 or CoFloCo, and none was lost; on TACLeBench, 3 more loops of the larger
programs are bounded in context, the rest is unchanged. 2026-11-29/30: 27 more (264 before
the potential per case), from loops analysed once per case of their entry, loops with a
potential per case (Leike and Heizmann's two-piece ranking functions, checker node
`whileCase`), and results limited by work rather than time (on a loaded machine the
120 s limit had lost programs); 19 of the 27 are also bounded by KoAT2 or CoFloCo. 2026-12-01:
3 more, all also bounded by KoAT2 and CoFloCo: `GopanReps-CAV2006-Fig1a` (a potential per case
whose case the entry decides, `x = 0`, kept for the piecewise search), `MenloPark` (candidate
invariants from the affine equalities that every path of the body preserves, the integer
null space of the update minus the identity, `2y - z = 199`, and the symmetric bounds of a
negated variable, `-1 <= z <= 1`), `NoriSharma-FSE2013-Fig7` (the same candidates; not
certified). The same day, 5 more: `HeizmannHoenickeLeikePodelski-ATVA2013-Fig8` (facts rounded
over the integers, `2y >= 1` gives `y >= 1`, which the checker's Farkas test now allows),
`Bangalore_v4` (the entry's facts as candidate invariants, `y > x`), `Gothenburg` and
`Copenhagen_disj` (a disjunctive test `x >= 0 || y >= 0`: the case `x <= y` from its two
sides, a potential per case), `IntPath` (a loop that no path enters, the paths kept apart;
also bounded as is); all but `Copenhagen_disj` also bounded by KoAT2 or CoFloCo. Runs on
GitHub Actions, `.github/workflows/benchmarks.yml`.)

KoAT2 or CoFloCo bound 305 programs. CrossCheck with ranges against them:

| | KoAT2 or CoFloCo: bound | no bound |
|---|---:|---:|
| CrossCheck (ranges): bound | 265 | 29 |
| no bound | 40 | 219 |

Reading the results:

- **As is**, the analysis bounds only the 14 programs whose loops have constant bounds
  (for bounds in the parameters without ranges, see the last section).
- **The 29 programs bounded only by CrossCheck** (2026-12-25): 14 also have a bound for all
  inputs (a certificate or a certificate with potentials), 12 assign a nondeterministic value
  inside the loop and have no bound in their inputs, and `counterex1c`,
  `CPU2006_ApplyBndRobin` and `CPU2006_analyse_other` are the rest. As described on 2026-12-01
  (27 programs, the 19 of 2026-11-28 first): Eleven (`CookSeeZuleger-TACAS2013-Fig1`,
  `Fig7a`, `Fig7b`, `Nyala-2lex`, `PastaC9`, `PodelskiRybalchenko-TACAS2011-Fig4`, and since
  2026-11-16 `ChenFlurMukhopadhyay-SAS2012-Ex2.22`, `Ex3.09`, `NonTermination2`, `aaron3`,
  `realheapsort`)
  assign a nondeterministic value to a variable inside the loop: they terminate, but
  their cost has no bound in terms of the inputs, so KoAT2 and CoFloCo are right to
  report none; CrossCheck bounds them only because the harness also restricts those
  values. `NonTermination2` does not terminate for unbounded inputs; with
  the nondeterministic value in [-1000, 1000] it does (a variable at least doubles at every
  iteration). `Sinn_2016/CPU2006_ApplyBndRobin` (four nested loops) is
  bounded for the given ranges; KoAT2 and CoFloCo timed out on it. Five have no
  nondeterministic value in a loop and are not bounded by the two tools:
  `ChenFlurMukhopadhyay-SAS2012-Ex2.13`, `Ex3.01`, `LeikeHeizmann-TACAS2014-Ex7`, `PlusSwap`
  and `C4B_examples/t30`. Their potentials (`1000 - y`, `1000 - x`, `q + z/2 + 500`,
  `x + y + 1000` twice) are in certificates that the Lean checker accepts (run on 2026-11-16 for these five):
  each decreases by 1 per iteration and is at least 1 under the loop test, using the
  ranges of the variables as invariants. Two more since the size bounds (2026-11-28),
  `Sinn_2016/CPU2006_xdr3dfcoord` and `CPU2006_analyse_other`, on which KoAT2 and CoFloCo
  timed out or failed; neither reads a nondeterministic value into a variable (their calls
  of `random()` are tests only). Eight more since 2026-11-29: four assign a
  nondeterministic value inside the loop, like the eleven (`Ben-Amram-LMCS2010-Ex2.3`,
  `LeikeHeizmann-TACAS2014-Ex8`, `Pure2Phase`, `UrbanMine-ESOP2014-Fig3`), and four have a
  bound in their inputs that neither tool finds: `Piecewise` (certified for all inputs,
  `7 + 15*max(0,p)`, potential `p` while `p <= q` and `q` otherwise),
  `TelAviv-Amir-Minimum` and `min_rf` (also the smaller of two variables; not certified:
  the paths of the body lower different pieces), and `counterex1c` (two phases that
  alternate, `x` lowered at each return to the first).
- **History.** The first run of this comparison gave 141 programs in the ranged mode.
  Keeping the facts of each `break` path at a loop exit, joining intervals where paths
  merge, and recognising `x = x + 1` as an increment (for invariant candidates) added
  24 programs and lost none; all 24 are also bounded by KoAT2 or CoFloCo.
- **The programs bounded by KoAT2 or CoFloCo and not by CrossCheck**: 49 on 2026-12-01 (53 earlier that day, 56 on 2026-11-30);
  the rest of this item is about the 75 of 2026-11-28 (107
  before the size bounds, 147 when the first sample below was drawn, 115 for the second),
  classified by the analyser's own diagnostics: in 38 a loop has bounded variables but no
  affine or logarithmic potential (disequalities and disjunctions in guards, phases, resets);
  in 29 a variable of a loop test has no range where the loop starts: 8 of these grow
  exponentially in an earlier loop (`size14`: `b = b*b`; `amir6`, `non_linear18`: sums of
  variables), the others need a relation between two variables (`end <= i` in
  `Loopus2015_big`, `CPU2006_XNU`), an inner loop's effect on a value that an outer loop
  resets or assigns (`perfect`, `Nested`), amortisation (`Loopus2014_ex1`), or a range for an
  `unsigned` parameter, which the harness does not give (`CPU2006_SingleLinkCluster`); in
  the other 8, loops without a test (2), tests that read no tracked integer variable (2),
  `goto` (2), a function without a definition (1), and a file that does not compile as
  C++ (1). Before the size bounds, almost all of
  CrossCheck's failures in this mode are "cannot derive an iteration bound" (the
  others: unstructured control flow in 3, a missing definition in 1, and the 2 programs
  that do not compile as C++). A sample of ten was drawn (`random.seed(1)`) from the
  171 programs of the first run; two of them are bounded now
  (`speed_popl10_sequential_single`, `HeizmannHoenickeLeikePodelski-ATVA2013-Fig1`).
  In the sample, the missing ingredients:
  - bounds not given by one linear potential: guards `x != y` (`svcomp_a.10`),
    `x - y > 2 || y - x > 2` (`wise`), counters that are reset (`speedpldi2`), a
    loop that changes direction (`GopanReps-CAV2006-Fig1a`);
  - relations carried from one loop to the next: `Loopus2015_ex2` needs `x <= m + 2n`
    from the first loop; nested loops sharing counters (`nested_loop`, `alain`,
    `sendMTFValues`) need amortisation;
  - (now handled) a fact needed after a loop that may exit by `break`
    (`speed_popl10_sequential_single`), and an invariant on a variable that grows
    (`HeizmannHoenickeLeikePodelski-ATVA2013-Fig1`).
- **A second sample (2026-11-16)**, to check that the first one is representative: ten
  programs drawn (`random.seed(2026)`) from the 115 of that day, classified by reading them.
  Guards that one linear potential does not handle: `y1 != y2` with subtractions
  (`BradleyMannaSipma-CAV2005-Fig1`), `p != q` (`LeikeHeizmann-TACAS2014-Ex9`, whose
  potential `p + q` decreases on every path that the guard allows, but the analysis does
  not split `p != q` in the body), `x - y > 2 || y - x > 2` (`wise`, drawn in both
  samples). Nested loops that share counters and need amortisation: `Loopus2014_ex1`,
  `Loopus2014_ex2` (pushes and pops), `rank2`, `cBench_s_SFD_process` (a counter that
  moves back), `cBench_subsetdump` (an inner loop that advances the outer counter). A
  relation carried out of an inner loop: `gcd1` (`r < y` after the inner loop makes `y`
  decrease). A conditional expression: `cBench_zwritehexstring_at` (`len -= min(len, 64)`),
  which the analysis did not relate to its arms; it now keeps the facts true in both arms
  (`m <= a` and `m <= b` for `a < b ? a : b`) and bounds it. The two samples give the same
  picture: disequalities and disjunctions in guards, and amortisation across nested
  loops, account for most of the programs that the other tools bound and CrossCheck does
  not.
- KoAT2's classes for the 305 programs it or CoFloCo bounds are mostly `O(n)` and
  `O(n^2)`; for the 165 that CrossCheck bounded on 2026-11-13, KoAT2 gives `O(n)` for 109, `O(n^2)` for
  29 and `O(1)` for 18.

What this does not show: the bounded mode answers a different question (a bound for
inputs in a range), and the ranges also make the nondeterministic values bounded, which
the other tools do not assume. Stored: `results/koat2/`, `results/cofloco/` (one
`.tsv` per program, named after its path), `results/tpdb.json` (the script's output).

## Certificates (2026-11-14, program certificates)

On 2026-12-28 (GitHub Actions run, after the nodes `whileGeo` and `whileUp` were retired): 264 of 294 with
a program certificate (160 summaries, 104 constants), 215 validated with `--minic`, none failing, 49 not
exported (a loop test that is not a conjunction of comparisons 29, a call in a loop test 14, an assignment in
a loop test 3, a call in a test 2, a `do` loop with a `break` of its own 1). Programs by checker node: `while` 184,
`whileAnd` 76, `assume` 36, `whileP` 27. The 30 without one: potential unbounded on entry 15, not shown positive
7, decrease not proved 4, a potential per case with an early exit or an update in the test 2, a loop that no path
enters 1, an assignment in a test 1. The five more than on 2026-12-25 are logarithmic loops outside the retired
node's conditions, now with a linear bound.

In some format **289 of the 294 are certified**, and 330 of all 553 programs (graph certificates alone: 322; one more,
`counterex1a`, in some runs: its search reaches a time limit on slower machines).
The five others: `complex` (two versions), `nd_loop`, `CPU2006_Perl_scan_vstring`, `cBench_send_tree`.

**Without ranges, 316 programs are certified for all inputs** in some format: 218 by program certificates, 302
with those with potentials, 311 by graph certificates alone. KoAT2 or CoFloCo bound 305 (288 and 264): both sides
283, only CrossCheck 33, only the tools 22. By class (the lowest of the formats; 2026-12-29, with maxima, logarithms times
loop terms and the loops' measures in the graph search): `O(1)` 18, `O(log n)` 3, `O(n)` 219, `O(n log n)` 5 (`loops`,
`PastaC1`, `LICS2004-Fig1`, `svcomp_c.01-no-inv`, `svcomp_c.01_assume`), `O(n^2)` 64, higher 7 (4 exponential). Against the lower of the two tools' degrees, on the 278 programs where
both are known: the same on 254, lower on 16, higher on 8 (`amir1`, `Ex1.03`, `MinusBuiltIn`, `PastaB4`, `svcomp_b.04`,
`Loopus2015_big`, `Loopus2015_original`, `CPU2006_XNU`).

On 2026-12-25 (GitHub Actions run, after the node `whileSz` was retired and assumptions
entered the mini-C source): 259 of 294 with a program certificate (159 summaries, 100
constants), 214 validated with `--minic`, none failing, 45 not exported (a loop test that is
not a conjunction of comparisons 27, a call in a loop test 12, an assignment in a loop test 3,
a call in a test 2, a `do` loop with a `break` of its own 1). Functions by checker node:
`while` 178, `whileAnd` 70, `assume` 34, `whileP` 27, `whileUp` 11, `whileGeo` 8. The 35
without one: potential unbounded on entry 15, not shown positive 7, decrease not proved 4, a
logarithmic loop with a symbolic body bound 3 or an early exit 2, a potential per case with an
early exit or an update in the test 2, a loop that no path enters 1, an assignment in a test 1.

In some format (program certificate, number of a certificate with potentials, or of a graph
certificate; `--graphs`) **288 of the 294 are certified**, and 328 of all 553 programs (graph
certificates alone: 316). The six others: `complex` (two versions), `nd_loop`, `realheapsort`,
`CPU2006_Perl_scan_vstring`, `cBench_send_tree`; none of them had a program certificate before
either. Without ranges, 315 programs are certified for all inputs in some format (310 by
graph certificates).

Before that change, on the same day: 280 of 294 (121 constants), 200 validated, 80 not exported
(33 of them for a trusted annotation), `whileSz` 21. Each of the 21 programs that lost its
program certificate has a graph certificate with a number, accepted and validated. The figures
below are those of the dates they give.

```bash
python3 benchmarks/tpdb/run_tpdb.py --extra-arg=... --certificates=DIR \
    --checker=.lake/build/bin/crosscheck-check
```

In the second mode (inputs in [-K, K]), before `whileSz` was retired, 280 of the 294 bounded
entry functions were certified, all accepted by the checker (2026-12-11, VM run, after the changes for loops left by `break` below; 279 then 277 earlier that day; 269 of 285 on 2026-12-06, with the ends of a body checked per path: `min_rf`, `TelAviv-Amir-Minimum`, `Lobnya-Boolean-Reordered`; 266 on 2026-12-04, since labels that no `goto` names are
read as their statement; 265 on 2026-12-01; 262 of 279 earlier that day, 260 of 276 on 2026-11-30): 159 with a *summary* in their
parameters (e.g. `c + a*max(0,n)`, valid for every input in the ranges), 121 with a
constant bound, 14 not certified. For 101 of the 159, KoAT2 also reports a linear bound.
2026-11-29: 238 of 249 (130 + 108), before loops analysed once per case of their entry
and loops with a potential per case (`whileCase`; since 2026-12-06 the four special loop
nodes `whileNe`, `whileNeD`, `whileOr`, `whileCase` are one, `whileP`, and the figures did not change).
Earlier figures: 159 of 215 (97 + 62) on 2026-11-17; on 2026-11-28, 166 (99 + 67) before
the size facts in certificates, 172 (99 + 73) before the `assume` node and 195 (112 + 83)
before the generator lowered loop tests with calls (`while (y <= m && nondet())`: the
calls before the first test and at the end of every iteration that does not leave the
loop) or with an increment or decrement (`while (n-- > 0)`, `--i >= 0`), 13 programs;
210 before equalities in loop tests were split into two inequalities and disequalities
certified by the node `whileNe` (Lean, `check_sound`; 4 certificates: `Cairo`, and, with
the loop lowered once per sign of `x - y` when only the entry fixes it, `PastaA10`,
`svcomp_a.10`, `LeikeHeizmann-TACAS2014-Ex9`, 215 before that; now 5 with
`svcomp_b.09-no-inv_assume`), 208 before conditional expressions were lowered (`x = c ? a :
b` as a branch), and 218 before the test of an `if` that is a conjunction or an equality
(`if (m > 0 && n > m)`, `if (a == b)`) was lowered as nested tests instead of an unknown
choice (mini-C describes it as `MCond.and`; `CondStep`, a conjunction, is proved to agree
with the nested tests; now `lowerCond_exec`) and before a loop's candidate invariants included
what its entry says of the values its body does not write, on the logical variable of an
enclosing loop (`gamma >= 1` in a nest whose inner loop runs the outer potential down);
the 8 programs: `Stockholm`, `speedpldi2`, `speedpldi3`, `speedpldi4`,
`svcomp_b.09-no-inv_assume`, `PastaB15`, `svcomp_b.15`, `svcomp_b.18`; and 226 before the
node `whileNeD` (2026-11-29, Lean `check_sound` through `loopT_sound`, example
`gcdCert_sound`): a disequality whose sign changes between iterations, the body checked once
given `a >= 1` and once given `a <= -1` (`gcd`, `BradleyMannaSipma-CAV2005-Fig1`, the
subtractive gcd; KoAT2 bounds neither, CoFloCo both); and 228 before the `||` test of an
`if` was lowered as nested tests (`if (g1) T else if (g2) T else E`; mini-C `MCond.or`,
`CondStep` a disjunction, proved to agree; now `lowerCond`) and before the second attempt
also took the entry's facts and its whole projection on the unwritten values as
candidate invariants and joined two arms with the hull of their intervals and the sums
of two facts (arms that swap two values): `amir2`, `amir3`, `size11` (a value grown by
an unwritten one, `x1 = x3 + x4` with `x3`, `x4` the swapped `x1`, `x2`),
`Loopus2015_ex2` (`x = m1` or `x = m2`), `terminatorbubble` (`if (1 > t || t >= b)
return`), `CPU2006_analyse_other`; and 234 before a conjunction of which only some parts
are comparisons of affine values (`if (ge > gs && nPart != nGroups && ... % 2 == 1)`) was
lowered as a choice for the other parts followed by nested tests on the comparisons and the
choice, instead of a choice for the whole test (mini-C, since unified in `lowerCond`: the choice where the part is tested; `CondStep` proved to
agree): `cBench_sendMTFValues`; and 235 before three generator changes in its second
attempt (now run for every function whose first certificate failed): the analysis'
potential shifted by an update in the test (`i + 1` for `for (i = nx; --i >= 0; )`), a
potential raised by a constant when the invariant bounds it below, an outermost loop
whose potential is not shown positive lowered once more with the entry intervals of the
variables and facts weakened by an exit flag as candidate invariants (`y >= -1000 - f`,
`l - h + 1 - 2f <= 0`: they hold while the loop runs), only if its first lowering cost at
most 4000 Z3 problems, and the loop with size facts tried when the body does not prove an
invariant found with them: `t62`, `cBench_set_color_ht`, `CPU2006_xdr3dfcoord`.
18 certificates use the loop node with size facts (`whileSz`, Lean `sizeloop_sound`), all
made in the generator's second attempt at a function whose first certificate failed; 33
use the node `assume` for the harness's `CROSSCHECK_ASSUME` on a value read from the
nondeterministic input function (the bound holds for the executions in which the value is
in the range, as the report's assumptions say); 7 use `whileNe`, 2 `whileNeD`, 7 `whileOr`,
8 `whileCase` (functions, 2026-12-01). With `--minic`, 192 of the 269 are
validated against their source, none fails, 77 are not exported (2026-12-06: a trusted
annotation 33, a loop test that is not a conjunction of comparisons of tracked values 25, a
call in a loop test 12, an assignment in a loop test 5, a call in a test 1, a `do` loop with
a `break` of its own 1; 165 and 100 on 2026-12-01, before calls in tests and loops without
a test left by a `break` were exported), which mini-C does not model:
for these the translation from C is trusted. The 18 not certified, by the generator's
reason: the potential not shown positive by the invariant 6 (`heapsort`: positive after
the first iteration only; `nd_loop`, `cBench_set_color_ht`, `NoriSharma-FSE2013-Fig7`,
`speedSingleSingle2`, `speed_popl10_simple_single_2`: the last two had a potential per case
with an early exit before 2026-12-01), the decrease of the potential 4
(`rank1`, `complex`, two of `AliasDarteFeautrierGonnord-SAS2010`), a potential per case in a
loop with an early exit or an update in its test 2 (`counterex1c`, `Copenhagen_disj`), a
loop that no path enters, bounded by the analysis with the paths kept apart, not by the
generator 1 (`IntPath`), a potential per case lowered by different paths in
different pieces 2 (`TelAviv-Amir-Minimum`, `min_rf`), a logarithmic loop with an early exit
2 (`realheapsort`, `realheapsort_step1`), a test with an assignment 1 (`cBench_send_tree`)
(`speedpldi2`, refused for its labels until 2026-12-04, is certified since). On 2026-11-29 (238 of 249) the 11 were: the potential not
shown positive 1, the decrease 4, a `do` loop with a jump 2, a logarithmic loop with an
early exit 2, a label 1, a test with an assignment 1.
Measured on the 40-core machine (`--jobs 30`, both modes in about 90 s; the same figures
as the 4-core machine with `--jobs 2`). Run with `--jobs 2` on a 4-core machine: with 4 jobs,
the 4-deep nest `textbook_ex3` (about 45 s alone) exceeded the 120 s limit.
Since the amortised loop rules, 17 functions get a
constant amortised bound instead of a summary: the generator compares its candidates at
the largest admissible inputs, where the amortised bound is about half the summary
(`jama_ex2`: 2,009,003 against `7003 + 4000*max(0,n)` = 4,007,003 at `n = 1000`), but
it no longer depends on the parameters (the amortised node needs a constant entry
bound), so for small inputs the summary was the better bound. The harness's
`CROSSCHECK_COST(1)` declarations become assumed contracts (46 entries). The analysis still
needs the ranges to bound a loop: in the first mode ("as is") the figures are unchanged.

## Without input ranges: certified bounds in the parameters (2026-11-17)

```bash
python3 benchmarks/tpdb/run_tpdb.py --extra-arg=... --certificates=DIR \
    --checker=.lake/build/bin/crosscheck-check --symbolic [--only-symbolic]
```

A third mode, with the tool's option `symbolic`: no range is added. A loop needs only a
ranking potential; the analysis gives no numeric bound, and the certificate generator
derives a bound in the parameters (in `max(0, x)`, `max(0, -x)` and `max(0, x - y)` of
the integer parameters), affine or, since 2026-11-17, quadratic (products of two such
terms, from a nest of two loops over parameters or from a call), which the checker
accepts or not. The harness
of this mode does two things to a file: undefined functions get a unit cost (as in the
bounded mode), and, in the entry function, **a value read from an undefined function
before the first loop becomes a parameter** (`x = nondet();` is replaced by `x = in_k;`,
and `main` is renamed `main_`). The competition's tools treat these values as inputs of
the program as well; a certified bound can only mention parameters. Values read inside or
after a loop stay unknown.

| Entry functions (553 programs) | |
|---|---:|
| certificate accepted, bound in the parameters | **202** |
| certificate accepted, constant bound | 16 |
| potentials for every loop, no certificate | 112 |
| a loop without a potential, or another error | 223 |
| timeout | 0 |

By the class of the bound (`run_tpdb.py --symbolic` prints this table; Paper II `tab:tpdb`), the
programs bounded for all inputs, for CrossCheck with a certificate accepted by the checker:

| Bounds for all inputs | CrossCheck (certified) | KoAT2 | CoFloCo |
|---|---:|---:|---:|
| O(1) | 16 | 23 | 22 |
| O(n) | 142 | 178 | 183 |
| O(n^2) | 60 | 70 | 57 |
| higher (KoAT2: 9 exponential) | 0 | 17 | 2 |
| total | 218 | 288 | 264 |

(2026-12-11, VM run, after a loop split on a comparison of its test that the entry does not
decide, each copy with the invariants of its side (`heapsort`: `i <= size` holds once
`size > 0` has passed), the potentials of every comparison of a conjunctive test
(`Loopus2011_ex3`), a projection that substitutes equalities first when Fourier-Motzkin
elimination reaches its cap (`speed_pldi09_fig4_5` and 12 programs that had only a
certificate with potentials), and `x = y / c + k` stored as `x = y / c; x = x + k`
(`realheapsort`, `realheapsort_step1`, quadratic); 201 earlier that day, after three changes for loops left by `break`: the analysis' potential not negative as a candidate invariant, the entry's facts over the program variables weakened by the exit flag in the second attempt, and each potential also with decrease 1 for the product bound: `speedSingleSingle2`, `t62`, `svcomp_b.18`; then a `do` loop left by `return` lowered as its first iteration followed by the loop, as the elimination of jumps writes it: `cBench_noiseTickSize`; then `for (;;) { b; if (c) break; }` read as `do { b } while (!c)` and lowered the same way: `cBench_set_color_ht` (quadratic); 196 earlier that day, with the comparisons of the tests of nested loops as candidate invariants: `serpent`; 195 on 2026-12-06, GitHub Actions run, after the ends of a body checked per path (`TelAviv-Amir-Minimum`, `min_rf`) and loops split by the case of their entry when the cases have no common entry bound (`Lobnya-Boolean-Reordered`); 192 on 2026-12-04, 191 on 2026-12-01 before `speedpldi2`'s labels were read,
187 earlier that day, 185 on 2026-11-30.) On the 213 of the 218 that KoAT2 or CoFloCo also bound,
the degree of the certified bound equals the lower of KoAT2's and CoFloCo's
degrees for 187 and is higher for 26, never lower: quadratic against linear for 21 (`t62`, `svcomp_b.18`: loops left by `break` around inner loops; `PastaB15`, `svcomp_b.15`; nests
whose inner loop continues a counter: `PastaB14`, `svcomp_b.16`, `speed_popl10_nested_*`,
`t15`, `Log`, ...), linear against constant for 5 (`MinusBuiltIn`, `PastaB4`,
`svcomp_b.04`, `ChenFlurMukhopadhyay-SAS2012-Ex1.03`, and since 2026-12-01 `Bangalore_v4`). The degree of a certified bound is the
largest number of `max(0, ·)` factors in a term of its summary.

- All 218 certificates are accepted by the checker: these bounds hold **for all inputs**,
  with no annotation and no assumption on ranges (signed overflow is assumed absent, as
  everywhere). 213 of the 218 programs are also bounded by KoAT2 or CoFloCo; the other five,
  `Piecewise`, `TelAviv-Amir-Minimum`, `min_rf`, `serpent` (`12 + 38 max(0, n+1) + 16 max(0, n+1)^2`) and `realheapsort` (quadratic in `N`), by neither. On the 202 with a bound in the parameters KoAT2 answers
  `O(n)` for 142, `O(n^2)` for 43, `O(1)` for 5 (there our bound is looser than necessary)
  and none for 12 (`TelAviv-Amir-Minimum`, `min_rf`, `serpent`, `realheapsort`, `speed_pldi09_fig4_5` and `Loopus2011_ex3`, which CoFloCo bounds, and these six): CoFloCo bounds five of them (`gcd`, `BradleyMannaSipma-CAV2005-Fig1`,
  the subtractive gcd; `CookSeeZuleger-TACAS2013-Fig8b`, a potential per case;
  `exclusive_phases`; `CPU2006_asctoeg`), and `Piecewise`. Before the loops analysed once
  per case of their entry and with a potential per case (2026-11-29/30) the count was 168
  (154 + 14). Before
  quadratic terms were added to the checker (2026-11-17) the count was 103; before loop
  tests with calls or with an increment or decrement were lowered (2026-11-28), 147
  (133 + 14); before conditional expressions, equalities and disequalities in loop tests
  (the same day), 152 (138 + 14); before conjunctions and equalities in the tests of `if`
  and the invariant candidates on an enclosing loop's logical variable (the same day), 157
  (143 + 14); before `whileNeD` (2026-11-29), 164 (150 + 14); before `||` tests of `if`
  (the same day), 166 (152 + 14): `terminatorbubble`; before conjunctions with parts the
  fragment cannot express (the same day), 167 (153 + 14): `cBench_sendMTFValues`.
- Before the two changes that followed the first run of this mode the count was 59 (45 +
  14): logical variables for `-x` and `x - y` (a loop `while (a < 30)` costs
  `max(0, -a)`), and nondeterministic inputs as parameters.
- 86 programs have a potential for every loop but no certificate (2026-12-11; 91 on 2026-12-01; 89 on 2026-11-30, 76 on
  2026-11-29, before the analysis split loops by the case of their entry; 95 before
  loop tests with calls were lowered, 85 before conjunctions in the tests of `if`, 78
  before `whileNeD`). Their causes
  were last classified before quadratic terms, on 139 programs: a product of two symbolic
  quantities (47, since partly covered by the quadratic terms), a potential with no bound
  of the required form on entry (36), a loop test with a call or an assignment (28), the
  generator's invariants too weak (16), `do` loops and labels (6), other (2).
- KoAT2 or CoFloCo bound 305 programs: 121 of them have no certificate here.
- 2026-12-04: the counts of the first table are those of a run with `--potentials`, where a
  function whose only errors are loops without a ranking potential, but which gets a
  certificate with potentials, is reported like a symbolic one (86 and 266 without it, 2026-12-11).

## Certificates with potentials (`--potentials`, 2026-12-04)

```bash
python3 benchmarks/tpdb/run_tpdb.py --extra-arg=... --certificates=DIR --minic --symbolic --potentials \
    --checker=.lake/build/bin/crosscheck-check
```

The option `pot-certificates` of the tool writes certificates with potentials (Lean
`checkPot_sound`; amortised bounds, whose potential an inner loop may pass on to an outer
one). The script asks for them in the mode without ranges, and in a fourth mode with the
ranges of the second mode plus the option `symbolic`, where the precondition also gives the
potential a number (Lean `checkPot_num_le`). A result counts only if the checker accepts the
certificate and validates it against the function's mini-C source.

| Bounds for all inputs | CrossCheck (certificate) | CrossCheck (certificate or potentials) | KoAT2 | CoFloCo |
|---|---:|---:|---:|---:|
| O(1) | 16 | 16 | 23 | 22 |
| O(n) | 142 | 213 | 178 | 183 |
| O(n^2) | 60 | 66 | 70 | 57 |
| higher | 0 | 7 | 17 | 2 |
| total | 218 | 302 | 288 | 264 |

(VM run of 2026-12-11; 297, 296, 295 and 293 earlier that day, 292 in the GitHub Actions run of 2026-12-07, with the search for products of inputs (HiGHS, a required part of
the build since 2026-12-06); a program counts in the class of the lower of its two degrees.
"Higher": 4 exponential bounds and 3 polynomials of degree 3 or 4 for CrossCheck.)

- Without ranges, 280 entry functions get a certificate with potentials that the checker
  accepts and validates; 84 of them have no ordinary certificate, so **302 programs are
  certified for all inputs**, 14 more than KoAT2's 288 (2026-12-11: 297 before the loop
  split on a comparison of its test that the entry does not decide (`heapsort`), the
  potentials of every comparison of a conjunctive test (`Loopus2011_ex3`), a projection
  that substitutes equalities first when Fourier-Motzkin elimination reaches its cap
  (`speed_pldi09_fig4_5`, and 12 programs certified with potentials before now also get
  an ordinary certificate), and `x = y / c + k` (`realheapsort`, `realheapsort_step1`); before, `serpent`, then `t62`, `speedSingleSingle2`, `cBench_noiseTickSize` and `cBench_set_color_ht`; 292 on 2026-12-07, with the search for
  products of two loop terms, which certifies `sipma91`; 291 on 2026-12-06, with the loops with
  cases of that day; 288 before; 195 with ordinary certificates only; 285 before the search for products
  of inputs with HiGHS, 2026-12-05, which certifies `textbook_ex3` (`10 + 8 max(0, m+1)^4`, where
  KoAT2 reports O(n^6) and CoFloCo O(n^4)), `jama_ex6` (degree 3), `jama_ex4` and
  `CPU2006_xdr3dfcoord` (degree 2); 284 before every comparison with products was proved
  by polynomial certificates, 2026-12-05, which certifies
  `AliasDarteFeautrierGonnord-SAS2010-Fig1`; 277 before `while (v-- > e)` was lowered as
  `while (v > e) { v--; ... } v--` (amir2, amir3, cBench_inflated_stored) and exponential terms
  `b^max(0, e) * p` were searched (amir1, amir6, amir7, non_linear18; Paper I `prop:pot-exp`),
  276 before labels that no `goto` names were read, 275 before a call behind `&&` in a test was
  exported: `Loopus2014_ex1` now gets `4 + max(0, 8n) + max(0, n)*max(0, 10n)`). 275 of them are also bounded by KoAT2 or CoFloCo.
- 27 are bounded by neither tool (both answer infinity or fail): `TelAviv-Amir-Minimum`, `min_rf`, `serpent`, `realheapsort` (ordinary certificates, above), 14 examples of Chen, Flur and
  Mukhopadhyay (SAS 2012), `CPU2006_xdr3dfcoord`, `BradleyMannaSipma-ICALP2005-Fig1`,
  `HeizmannHoenickeLeikePodelski-ATVA2013-Fig9`, `LeikeHeizmann-TACAS2014-Ex7`, `PlusSwap`,
  `Thun`, `Copenhagen_disj`, `Singapore`, `C4B_examples/t30`, and `Piecewise` (ordinary
  certificate, above). For instance `ChenFlurMukhopadhyay-SAS2012-Ex2.07`,
  `while (x > 0 && x < y) { x = 2*x; y = y + 1; }`, gets
  `5 + max(0, 8y - 8x) + max(0, 16 - 8x)`, and `PlusSwap`, which swaps `x` and `y - 1`, gets
  `6 + max(0, 8y) + max(0, 8x)`.
- With the ranges, **32 entry functions that the analysis leaves without a number get one
  from their potential**, all accepted and validated: 326 programs are bounded either way
  (294 by the analysis), 282 of them also by KoAT2 or CoFloCo (2026-12-11, VM run; 39, 324, 285
  and 280 on 2026-12-07). Among them `Loopus2015_big`,
  `Loopus2011_ex1`, `Loopus2015_ex1`, `ex_paper3`, `Nested`, `CPU2006_XNU`, `CPU2006_load_mems`,
  `GCD3`, `perfect`, `Loopus2014_ex1`, `DivMinus2` (`while (ytmp != 0)` inside a loop: the search
  is given `ytmp <= U*(1 - f)`, `f` the loop's exit flag, so that `ytmp = 0` after it; 35 before
  that and the call behind `&&`, 31 before the function was lowered again for the search when its
  certificate uses loop forms that the search does not read, 2026-12-04).
