# A graph-based engine: certificates on control-flow graphs, one global search

Started 2026-12-11 (author's decision). Goal: replace the syntax-directed lowerings of the
certificate generator (peeled iterations, `for (;;)` read as `do`, loops split on a test,
loops with cases, flags for `break`/`return`) by one general method, with one theorem.

## Idea

1. **The source is a graph.** The checker lowers the mini-C source of a function (`JStmt`,
   with `break`, `continue`, `return`, `switch`) to a control-flow graph whose edges are
   straight-line commands of `Language` (an assignment, an unknown value, a test as
   `assume`, a call). `break` and `return` are edges, not flags.
2. **The certificate is a refinement of the graph.** Its nodes are copies of source nodes
   (`h : node' -> node`), each with an invariant (linear facts) and a potential (`QPot`).
   Each source edge leaving `h u'` is copied from `u'` once per leaf of a case tree on the
   state after the edge (atoms `g <= 0`), each leaf going to a copy of the edge's target or
   proved unreachable. The leaves partition the states, so every run of the source lifts to
   a run of the refined graph: no coverage proof. This is control-flow refinement
   (Gulwani, Jain and Koskinen, PLDI 2009; by partial evaluation, Domenech, Gallagher and
   Genaim, TPLP 2019; used in KoAT2, Giesl et al. 2022), with the refined program checked
   instead of trusted.
3. **One obligation per edge.** For a refined edge `u' -> v'` copying a command `c`:
   `{I_u', A_u'} c ; assume(leaf) {I_v', A_v'}` as a triple with potentials, checked by the
   existing `checkPot` (Farkas certificates, polynomial comparisons, calls with summaries).
4. **Bound by telescoping.** Along any run, terminated or not, the cost is at most the
   entry potential minus the current one, so at most the entry potential (potentials are
   natural numbers). The function's bound is compared with the entry potential once.

Peeling a first iteration, splitting a loop by the case of its entry, a potential per case
of a loop with several paths, `do` loops, loops left by `break` or `return`, `goto` (once
exported) are all refinements of this one form.

## Theorems (Lean)

- `Graph` (generic, over `Cmd ι S`): graphs with command edges, runs and run prefixes;
  refined graphs with a cover map; **`graph_sound`**: edge triples (`ValidPot`) and the
  partition of each edge's copies imply that every run prefix from the entry costs at most
  the entry potential, and that a completed run satisfies the exit assertion.
- `GraphCore` (no mathlib, executable): the certificate format, `checkGraph` (edge
  obligations by `checkPot`, case trees, the map to the source graph), and `toGraph`
  (mini-C with jumps to a graph).
- **`toGraph` simulation**: every `JExec` execution of the source (including stopped ones)
  is a run of `toGraph` with the same cost; with `graph_sound`, a validated graph
  certificate bounds the source (`graphValidated_sound`).
- Paper I: one theorem for the graph rule; the loop forms of `tab:loop-forms` become
  instances (peeling, cases, jumps).

## Generator (C++), one global search

1. Read the exporter's mini-C (`jsource`), build the same graph (a replica of `toGraph`).
2. Refine: one copy per node first; copies from properties (guards of incoming and
   outgoing edges, as in Domenech et al.) only where the search fails, within a budget of
   nodes.
3. Invariants at each node: candidates from the guards, the entry, and the analysis, kept
   if every edge preserves them (local checks).
4. Potentials at all nodes at once: one linear program (HiGHS) over templates
   `k + sum c_i max(0, l_i)` and products of up to two or three terms, with the weights of
   each edge's comparison certificate (as `refit`, after Carbonneaux et al. CAV 2017,
   Section 7); amortisation across any number of nested loops comes from the global
   program, not from rules.
5. Exact rounding, certificates per edge (`polyCertificate`, Farkas), emitted only if the
   in-process check passes; the checker decides.

## Status (2026-12-11, branch `graph-engine`, milestones 1-4 done)

Lean, no `sorry`: `Graph` (`graph_sound`), `GraphCore` (`toGraph`, `checkGraph`), `GraphSim`
(`toGraph_sim`), `GraphCheck` (**`graphValidated_sound`**), `GraphExamples` (the plugin's
certificate of `sum` by `decide +kernel`). Checker program: format
`crosscheck-graph-certificates`, `--lean`; schema `docs/graph-certificate.schema.json`.
Generator `core/GraphCert.cpp` (option `graph-certificates`): Houdini invariants, one search
over every copy (`synthesizeSegments`), copies of a loop's nodes by one of its tests when that
fails (direction loop certified). Paper I `subsec:graph-certs`, Table 1.

Measured 2026-12-11 against the certificates with potentials (validated functions):

| | potentials | graph | both | graph only | potentials only | time (potentials / both) |
|---|---|---|---|---|---|---|
| TPDB, 553 programs, symbolic | 280 | 240 | 225 | 15 | 55 | 1,561 s / 11,443 s |
| TACLeBench, 29 kernels | 160 | 157 | 156 | 1 | 4 | 113 s / 535 s |

Equal numbers wherever both give one (TACLeBench). Graph only: direction and phase loops
(`speed_pldi09_fig4_5` shape, Cook-See-Zuleger Fig. 8a/8b, `gcd`, `alain`, `t62`,
`speedSingleSingle2`, two cBench functions).

**Decision: no special case retired yet.**

Step 1 of the plan agreed on 2026-12-12 (make the graph engine complete and fast before
retiring anything or rewriting Paper I), branch `graph-fast`:

- the potential before an `assume` is a slot of its own (it was copied back from the one after
  it and so compared at the loop head without the test): `t07` and every two-loop variant
  certified;
- a term of unknown sign in the smaller potential paid by the term of the larger one with the
  same linear part (fewer sign cases; `gcd` certified);
- the copies made by splitting searched without products of multipliers, parameters times a
  potential and exponential terms;
- the linear search hands its linear program to HiGHS (limited in iterations) instead of Z3,
  whose simplex ran to the clock on the largest programs; fractions in the potentials removed by
  branch and bound over the coefficients (limited in nodes), else rounded up and proved again;
  programs with constants above 10^6 keep Z3 (HiGHS's tolerances hid whole units there);
- the polynomial search of graph certificates limited in iterations times rows.

Measured 2026-12-12 (same scripts):

| | potentials | graph | both | graph only | potentials only | time (potentials / both) |
|---|---|---|---|---|---|---|
| TPDB, 553 programs, symbolic | 280 | 285 | 266 | 19 | 14 | 1,244 s / 5,498 s |
| TACLeBench, 29 kernels | 160 | 158 | 157 | 1 | 3 | 113 s / 496 s |

The graph search now takes about 3.4 times the structured one (7 before); slowest program
`sendMTFValues`, 81 s (950 s before). Bounds: equal on 283 of the 285 TPDB functions against
the Z3 run; on TACLeBench equal or smaller except `__kernel_cosf` (41 against 38).
Remaining misses: TACLeBench `__ieee754_rem_pio2f` (a comparison of the solution not proved
again: the general case of a potential found that the exact certificate step refuses); TPDB
14 functions (Fig2a, Fig2b, Avery Table1, Benghazi, aaron1, textbook_ex3 (a quadruple
nest), heapsort, size11, sipma91, terminatorbubble, local_alloc, xdr3dfcoord, ...).
Later the same day: the linear search with large constants keeps exact whole coefficients
(Z3 with integer unknowns, every comparison proved again): `__ieee754_rem_pio2f` certified,
bound 102 (the structured search: 97,715,776,860); candidate invariants from constant
assignments carried through copies (Benghazi). TACLeBench: graph 162, structured 160, none
only structured. TPDB: graph 287, structured 280 (21 graph only, 14 structured only).
Remaining TPDB misses and why: invariants the candidates do not give (MenloPark `y - z >= 99`;
heapsort `max >= i` after a join of `max = 2i` and `max = i`: a convex hull at joins); a
potential with halves (`realheapsort_step1`: graph certificates have no divisor); a solution of
the last searches that the certificate step cannot prove (`Configure`). Measured and set aside:
12 candidate terms instead of 8 (heapsort still unsolved); whole postconditions at nodes with one
incoming edge (282 instead of 287).
Then graph certificates with a divisor (field `scale`, Lean `div_step`, `graphValidated_sound`
with `bound / scale`; must-reject mutations): TPDB graph 289 (`realheapsort_step1`,
`counterex1b` gained, none lost), TACLeBench 162.
Then joins of template facts (each fact after one edge into a node, at the largest value of its
linear part after the other edges), the equality of each assignment as a candidate, and the
linear search tried again with 12 terms when some were left out at 8: TPDB graph 292 (heapsort,
`alain`, `sendMTFValues` gained, none lost; 13 left that only the structured generator
certifies), TACLeBench 162 (`bsort` 119,962 against 230,905), time +7%.
Then relational candidates: two variables that a loop writes, each set to one constant before
it, give their sum and difference at those constants (give or take one), carried forward through
the loop's assignments `x = +-x + e` (octagonal facts only); tried in a second, light attempt
only when the first fails and one of them is kept inside a loop where the first attempt's
invariant did not imply it (in the first attempt they crowded out other candidates: three
functions lost; run again in full, they doubled `minver`'s time). The precondition's facts no
longer count under the cap of candidates. TPDB graph 293 (MenloPark gained, none lost; 12 left
that only the structured generator certifies), TACLeBench 162, time +4% (TACLeBench) and +9%
(TPDB).
`Configure` (an amortised bound over two inner loops) is still missed: its invariants are right
and a potential exists with the search's terms, but the linear program has no solution; the
unsat core (`CROSSCHECK_LIN_CORE=1`) mixes the paths into the outer loop with the inner loop's
exit, and the cause is not found. Set aside: coefficient 0 for terms over variables no premise
mentions (130 -> 51 cases on `Configure`, but four functions lost).
Then (2026-12-13, at the author's request: recover the functions only the structured generator
certifies) more terms and a fairer comparison: what is left of each loop test before one of the
loop's steps `x = x + k` (`111 - n` before `n -= 10`) and each test plus one (`2 - x`), kept apart
from terms with the same linear part (`Builder::constTerms`), in a second search only when the
first fails and only without copies by signs (in the first search they gave higher bounds, and
in every attempt they doubled the time); a term of unknown sign paid by all the terms of the
larger potential with its linear part, in parts, not only the first (with `101 - n` first, the
potential over `c` and `111 - n` of McCarthy's 91 loop was out of reach). The retry tries the
extra terms with the usual 8 terms first, then 12 (with 12, more signs stay open). TPDB graph 297
(McCarthyIterative, McCarthy91_Iteration, sipma91, speed_pldi10_ex1 gained, none lost; bounds 7
lower, 3 higher),
TACLeBench 162 with the same bounds, time unchanged relative to the structured search.
Set aside: a case per sign before matching terms (two functions lost, TACLeBench bounds changed).
Then the search whose terms are unknown too with its full work after a linear search without
solution (a tenth before; Ex2.09 in 0.9 s), and a last linear search over terms that follow the
loop's assignments alone (the sum of what is left of two tests that cancels a variable, `y - 2 oldx`;
the difference `y - e` of an assignment `y = e`; the sums with `y` replaced by `e`, `z - 2 oldx`;
`kElimTerms` = 8; mixed with the other terms, more than six signs stay open): TPDB graph 300 (Ex2.09,
Ex3.09, Configure gained, none lost, no bound changed), TACLeBench 162 unchanged, time 6,300 s.
Then the product search (`refit`) with the loops' nesting: the depth of each edge by nested
components (Bourdoncle: the components, then each without its head), so the inner loops' ranges
become multipliers as in the structured generator; tried only after every other search (with
them first, jama_ex5 was lost and four bounds rose), without products of two terms, two then
three multipliers (three only when one is a value a variable is reset to, `y = z`), once per
attempt, with a budget per function in iterations times unknowns (`kDeepWork` = 1.5e9; sizes
found too large not tried again). TPDB graph 302 (jama_ex6, ex_paper3; none lost, no bound
changed), TACLeBench 162 unchanged; graph time +9% on TPDB (6,890 s), +5% on TACLeBench. ex_paper3's
bound has a cubic term where the structured one is quadratic.
Then the last three (2026-12-14): candidate invariants for a flag set to a constant just after a
test (`i + is_small <= size`) and for a test carried through `x = x + e` (`b <= a` after
`a = a + b` below `a >= 0`); extra terms of the retry: each loop test at the loop's entry, where an
edge from outside sets a variable the loop writes to a constant (`run` from `k < run` after
`k = 0`), innermost first; and a last attempt, after every other one failed, with a relaxed
linear search: the extra terms may go two beyond the cap, an open term is matched with a term of
A only when that costs nothing (the others split by cases), and a matched term with a smaller
constant is credited with what it loses (`run - k - 3` against `run - k` below `k < run`). In
every search, the credit let the objective prefer higher bounds (Fig8a, PastaA10, wise) and the
terms beyond the cap lost speed_pldi10_ex1; hence the last attempt. TPDB graph 305, every
function the structured generator certifies (Ex2.07, Masse Fig1a with the structured bounds;
xdr3dfcoord `8 + 19 size`, the structured one `8 + 22 size + 18 limit size`); none lost, no bound
higher (svcomp_c.08 mixed: `16 + 18(i+1) + 3.5(i+1)^2` instead of `4 + 5(i+1) + 4(i+1)^2`);
TACLeBench 162 unchanged, two bounds lower; time unchanged (6,967 s).
Then: decide which loop nodes and lowerings to retire.

### Before retiring anything (2026-12-14)

Coverage, every function of the repository's certificate tests, TACLeBench and TPDB, with all
three generators (program certificates, certificates with potentials, graph certificates;
`--all --opt=minic`, TPDB with `symbolic`), each function's graph bound compared with the other
two (the number when both have one, else every variable at 1, 10, 100 and 1000):

- certified without a graph certificate: 23 functions. Recursion (14 in `recursion.cpp`: graph
  certificates refuse functions that call themselves), arrays (3 in `arrays.cpp`), logarithmic
  loops (TACLeBench `fft_bit_reduct`, `whileGeo`; `binarysearch_binary_search`, `isqrt_main`),
  `ludcmp_test` (`whileAnd`, `whileUp`), TPDB Fig9a (`while`) and Amir-Minimum (`whileP`);
- higher bounds: TACLeBench 27 numbers above the program certificates' (most by 1 to 6:
  paths joined after a test that decides a later one, which the structured lowering keeps apart
  by copying what follows a `return`; `iir_init` 1,253 against 20,256, `ludcmp_main` 3,474
  against 11.7 million); the tests' logarithmic loops (`digits` 35 against 599,948: no logarithmic
  terms in the graph search); loops whose direction is fixed on entry bounded by a product
  (`phases` 2,405 against 163,205) where the structured lowering splits the loop by the case.

So no node is retired yet.

Done (1): a refinement for precision once a certificate is found, kept only when its bound is
lower (the number, else with every variable at 100 and 1000), searched light: copies by the sign
of a test a loop does not change (loop unswitching) and of a test outside loops that decides a
later one with the paths joined in between; the terms of loop tests with the same linear part and
different constants kept apart (`20 - f`, `8 - f` of two loops over `f`); each loop term less one,
with the credit of a matched term of smaller constant, so a loop pays an iteration from its term at
the test and its head's constant is not one iteration's cost (`iir_main` 256 -> 210). Measured:
102 graph bounds lower, one mixed (TPDB Ex9: linear instead of quadratic), none higher, none lost;
TACLeBench: 2 numbers above the program certificates' (from 27: `ludcmp_init` 1,122 against 1,109,
`ludcmp_main` waits for `ludcmp_test`); time +3%. Order: (1) precision: copies by tests a loop does not change and by
earlier tests that decide later ones, kept only when the bound is lower; (2) logarithmic terms in
the graph search; (3) arrays; (4) recursion in graph certificates (Lean: a group's summaries, as
`PotRec`); (5) the remaining functions; then measure again and retire the nodes nothing needs.

Done (2): the checker's rules for logarithms made general (`LgCert`: `up k`, x <= 2^k y, costs
k q; `down k`, 2^k x <= y and 2^k <= y, frees k q; `bound m`, x <= 2^(m+1) - 1, costs m q; they
replace `same`, `half`, `small`, `dbl`, which are the cases k = 0, 1 and m = 0), so a division by
4 or 10 and a range up to 1024 are covered; in the graph search, the logarithms of twice what a
loop divides by a constant (before and after), in the refinement for precision and as a last
attempt (`LogTermsScope`). Measured: `halvings` 82 (from 49,156), `digits` 39 (from 599,948),
`stages` 39 (from 6,144); nothing else changed, none lost, time unchanged. Binary search
(TACLeBench) and `fft_bit_reduct` still have no graph certificate: their invariants, not the
logarithms, are what is missing (with (5)).

Done (3): arrays in graph certificates (Lean `GraphCert.arrays`, an `ACtx`: the leaves checked by
`checkPotR` with the cells, `graphValidated_sound` for arrays holding `M` with the assumed
properties); in the generator a read of an element with a cell is an assignment of the cell
followed by the properties whose guards hold, and assignments forget the cells whose index
mentions the variable. Measured: `spmv`, `rows`, `clearRows` gained with the bounds of their
certificates with potentials; nothing else changed, none lost, time unchanged.

## Milestones

1. Lean `Graph`: generic theorem, examples (the direction loop of `speed_pldi09_fig4_5`
   with two copies, a peeled loop, a three-loop amortised nest) by `decide`.
2. Lean `GraphCore`: format, `checkGraph`, `toGraph` and its simulation theorem; the checker
   program reads `crosscheck-graph-certificates`; JSON schema.
3. Generator: option `graph-certificates=FILE`; must-reject mutations.
4. Measure on TPDB and TACLeBench against the current generator; then decide which special
   lowerings and checker nodes to retire.

Done (4): recursion in graph certificates (Lean `RecGraph`, `checkGraphR`, `recGraphOk`,
`recGraphGroupOk`, `recGraph_sound`, by induction on the ranks as `recGroup_sound`; the frame of a
summary from the copies' invariants: variables no leaf writes stay as at the entry). The generator
reuses the summaries, ranks and mini-C source that `recGroupSearch` finds, with the summary's bound
as the cap of the graph's entry potential, and lowers frames. Measured on `recursion.cpp`: 13 of
the 15 recursive functions with a source, with their summaries' bounds; `rangeSort` (its rank falls,
but no graph potential below its quadratic summary is found) and `splitLoop` (no potential) not
yet. An argument passed unchanged (`lo := lo`) keeps every fact (the elimination's cap had dropped
`lo >= lo0`). Measured (TACLeBench, TPDB, tests): 12 gained, nothing else changed, time unchanged.

Measured and set aside (5, 2026-12-15): TPDB Fig9a's shape, a triangular nest after a branch
that sets its outer counter (`if (k >= 1) { i = 0; while (i < n) ... }`), fails in `refit` because
the free slot before the branch does not offer the shapes of the nest's potential after `i := 0`
(`[n - 1]`, `[n][n - 1]`, with constant factors). A last retry of `refit` with those shapes carried
back to each free slot through the assignments, constant factors folded, and multipliers that
leave out the variables the function writes, with its own work budget: TPDB 1 graph certificate
gained (`AliasDarteFeautrierGonnord nestedLoop`), `direction` lower, but `Loopus2011_ex3` higher
(the retry succeeds in an early attempt of the graph search with a looser potential, and the later
attempt that found the better one is no longer made) and TPDB 14-23% slower (the retry runs on
every large function that fails anyway); Fig9a itself still without a graph certificate, the
small variant certified with a cubic bound. Not merged; better: understand why the regular search
misses these shapes rather than add a retry.

Done (5, part): an open sign after an unknown value. The linear search of graph certificates pays a
term of unknown sign with the term of the larger side that has the same linear part (matching, a
restriction that saves cases); after `x = any` the larger side has no term in `x`, so
`max(0, x) <= max(0, y)` under `x < y` (copies by the sign of `x - y`) was out of reach. The light
attempts now search again, when they fail, with up to two open signs split as cases before any is
matched (linear search only, up to 900 cases), and the copies by signs try every test the usual way
before any test this way (`SignSplitScope`), so a looser solution for one test does not hide a
better one for a later test. Measured: TPDB TelAviv-Amir-Minimum and Piecewise gained, `direction`
lower (798), nothing lost or higher, time +2 to 8%; test `minimum` in `graph.cpp`.

Done (5, part): a limit doubled around an inner loop (`lim *= 2` while `lim < n`, an inner loop up
to `lim`): the costs add up to about `2n`, but the gap `n - lim` falls by too little in the last
round, so the search found only a quadratic bound. A loop's test under a geometric step `x = a x`
(also `x = y` after `y = a x`) gives the term `a (n - x) + (a - 1) x` (`2n - lim`) among the first
search's terms, only for loops with a loop inside (with a body of constant cost the gap is better:
the term raised three TPDB bounds). Test `doublingNest` (linear bound). TACLeBench
`fft_bit_reduct` is still uncertified (see below).

Done (5, part): the comparisons of a function with logarithms were proved from the facts of the
logarithms that only the search reads (`Ob::premN`), so the checker rejected the certificate of a
halving loop inside a loop; they are now proved from the premises the checker has (test
`halvingInLoop`). A variable that only ever holds one constant (`n = 2048`) is that constant in the
candidate terms (`ConstVarsScope`): `ludcmp_init` lower. Each half of `fft_bit_reduct` is now
certified alone; the whole function is not: the first search keeps 8 terms for the whole function
and the bit reversal's terms (`i`, `j`, `m`) take most of them; with 12 HiGHS reaches its
iteration limit. Next idea: terms chosen per loop nest (per region of the graph), not one list.

Measured and set aside (6, 2026-12-15): for `fft_bit_reduct`, functions with several outermost
loops given candidate terms per loop (each loop, and the tests of no loop, with room for 8; a loop's
terms only where the loop can still be reached, not outside it if they mention a variable another
loop writes; none of variables dead at a copy, or not yet set in the entry's segment; tests that end
no loop as plain terms, before the others: `if (j > i)`). The search then has the 22 terms the
function needs, but HiGHS gives no answer (also with ten times the iterations, 3 minutes).
On the benchmarks: TPDB 5 lost (Benamram amir1/6/7/9, Lommen non_linear18), 7 higher, 1 gained
(Lommen size02). Ordering the tests that end a loop first, alone and for every function: about 20
bounds lower (`zig` 26,121 -> 1,584, `walk` 22,295 -> 11,005) but 5 TPDB higher (DivMinus2,
Gothenburg x2, t13, realbubble). Local branch `per-nest-setaside`. Lesson, again: changes to the
first search's terms move many functions; such a change needs to be a retry. For `fft`, the size
of the linear program is the obstacle (about 250 obligations over 40 nodes and 22 terms): a
search by loop nest (one linear program per outermost loop, joined at the edges between them)
would be the next step.

Done (5, part, 2026-12-16): the search by parts. When the whole search fails, the graph is cut at
copies after which no run returns (loop heads included), kept when each side holds a loop; the
last part is searched first, from its entering edge when one copy enters it, with as objective its
potential where runs enter (variables of one value there given their value); each earlier part
then with the potential at its cut given (`FixedSlotsScope`), in the units of the later parts. Each
part is searched as is and with loop terms by constant, the smaller number kept, its terms those
of its own tests. An earlier part that needs a finer divisor (a multiple) takes it, and the later
parts are made again in it from the same terms (deterministic, so the same potentials, checked).
Needed on the way: a fractional linear answer kept exact as the certificate's divisor (re-solved
over the rationals; before, the bound was multiplied by the denominator), and terms that only the
folding of one-value variables makes alike kept apart (`2n - max` is not `n - max`, though both
are `... - max` with n = 2048). `fft_bit_reduct`: certified, 402,530,240 (the rounds from the
cut: 394 million; the bit reversal before it adds about 8 million). Test `twoNests`.

Done (5, part, 2026-12-16): binary search, `isqrt_main`, `ludcmp_test`. Binary search: the
comparison needs `mid >= low`, which follows from `2 mid >= low + up - 1` and `low <= up` only
after a rounding over the integers; the producer of the comparisons (`PolyCert`) now also tries a
linear rest `g e + c` (`g > 1`) as the fact `e + floor(c/g) >= 0` proved first (bound 202, the
analyser's 384). `isqrt_main`: its callee's certificate stated the ranges of its unsigned
parameter, which a call with a global of unknown value cannot prove; a function is now lowered
again without these ranges and keeps that version when the bound is the same. `ludcmp_test`: three
nests one after the other with an early `return` in the first; the copies of the `return` node
are shared by the parts (found by the later part, given to the earlier), a part with a part before
it keeps a linear potential at its start, and a part that fails is searched again with its terms
ordered (loop guards first, exit tests of inner loops last; first with the usual order, which
`fft_bit_reduct` needs). Left: TPDB Fig9a, `rangeSort`, `splitLoop`; and `isqrt_usqrt` itself
(it inlines `basicmath_memcpy`, certified only with potentials: calls of such summaries).

Done (5, part, 2026-12-16): TPDB Fig9a and `rangeSort`. Fig9a: when the product search finds
nothing, it is tried again with the parameters the function never writes first as multipliers
(`n`, not `i` of `i = 0`), and from then on a comparison whose products of sign facts are too
many also tries products of fewer signs times one premise of an equality (`n^2 (x - n) = 0` from
`x = n` and two signs; `gEqProducts`). Both at once from the start changed four TPDB bounds
(an earlier stage then succeeded with a looser potential); as a retry, none. Bound
`6 + 9 n + 2 n^2 + 2 n^3`, cubic where the program certificate is quadratic (`6 + 7 n + 4 n^2`).
`rangeSort`: the graph search found `(6 + 36 d + 28 d^2) / 2`, its summary exactly, but a
recursive graph certificate needed divisor 1; the checker now compares the bound with the divisor
times the summary (Lean `recGraphOk`, `FunCert.cost_scaleB`), and the producer of the comparisons
pays a callee's bound times the divisor at a call, as the checker does (`FunCert.scaleB`; before,
a certificate with a divisor and a call was rejected).

Done (5, part, 2026-12-16): `splitLoop` (quicksort's loop, a call of itself inside a loop), at its
summary's bound `2 + 20 n`. Two causes: (1) after `j = n - 1; n = n - j - 1` the graph's invariants
did not know `n = 0` (the certificate with potentials substitutes); the equality of an assignment
is now also carried through a later `x = x + e` as a candidate invariant (test `lastRound`);
(2) the terms the potential needs, `j` (the call's argument) and `n - j - 1` (what the loop has
left), were merged with `j + 1` and `n - j` of the tests (one term per linear part): a constant
too many per round is more than the summary has. For a recursive function, the summary's terms
before each assignment and the calls' arguments before their stores are now kept apart by
constant: last in the first search (where there is room), right after the summary's terms in the
retry with 12 terms. Paired timings: no change. Done (5, part, 2026-12-16): `isqrt_usqrt` (graph certificate 861, the analysis 854). Its program
copied `basicmath_memcpy` in (which has only a certificate with potentials: its bound depends on
`c`), and the checker refuses a copied callee against the source. A function with only a
certificate with potentials is now called through the summary its certificate gives (a
placeholder number, renumbered once the callee's potential gives a summary, `sbAbove`); a caller
lowered before its callee is lowered again at the end of the run. Its certificate with potentials
is still not found (the graph search finds one).

### Measured again before retiring (2026-12-17)

Every function that a program certificate or a certificate with potentials certifies now has a
graph certificate (tests, TACLeBench, TPDB); graph only: TPDB 26, TACLeBench 2. Bounds: by
complexity class (TPDB, `symbolic`, what `tab:tpdb` reports) the same on 271 functions, lower on 3,
higher on 9 (`rsd`, Fig9a, `jama_ex7`, `textbook_ex4`, `exp_paper3`, `speedNestedMultipleDep`: a
third factor `gamma_0 gamma_1 n` where `n m` suffices; `Loopus2011_ex3`, `ex_paper1`,
`local_alloc`: a product where the others are linear); about 36 TPDB bounds higher in the same
class; TACLeBench `ludcmp_main` 11,713,853 against 3,474 (its program certificate copies
`ludcmp_test` in at `n = 5`; the graph certificate pays the callee's summary, a number for
`n <= 99`), `fft_bit_reduct` 402,530,240 against 271,351,275. So nothing is retired yet.

Done: a term of unknown sign paid by a larger term of another linear part, in a second refinement
for precision (`DominanceScope`; in the first refinement it moved `count_down`'s optimum, in the
last attempt it lost Ex2.07): 12 bounds lower (Introduction, Bangalore, Benghazi, Ex2.10,
ATVA2013-Fig1, Singapore, ...), none higher, none lost. Next: the nests with a third factor
(`speedNestedMultipleDep`: the linear searches find nothing and the product search with the
multipliers `n` and `m` keeps `gamma_0 gamma_1 (n - x)`), then `ludcmp_main` (summaries for a
calling context, or a cubic potential for `ludcmp_test`).

Done (2026-12-17, continued): the product search of graph certificates charges each further
factor 100 times more also without products of two terms (two and three factors cost the same
before, and the solver took `gamma_0 gamma_1 n` for `n m`); bounds compared also at points where
the variables differ (parameters at 1, 2, 3 times the value, and the reverse: at equal values
`n - i` is 0 and a product `fwd (n - i)` costs nothing); a bound with products also searched by the
relaxed linear search, kept when lower (`xdr3dfcoord`, whose linear bound came from that last
attempt, which a product found earlier now hid). TPDB classes: rsd, Fig9a, jama_ex7, textbook_ex4,
exp_paper3, speedNestedMultipleDep, unperfect, textbook_ex3 from cubic to quadratic; ex_paper1,
local_alloc linear. Same class but higher: `Configure` 12 + 18 ac (5 + 18 ac before: the first search
now succeeds in 1 s where it took 35 s), and two bounds lower where the variables are equal but
higher where they differ, now refused (`PodelskiRybalchenko-VMCAI2004-Ex1`, `wise`). Left of the
class gaps: `Loopus2011_ex3` (its direction test `if (b)` is a disequality, which the copies by
signs do not take) and `ludcmp_main` (next: certificates for calling contexts).

Done (2026-12-17): certificates of callees in their calling contexts (`g@i`, a graph certificate
under the arguments' intervals, used as the caller's contract when its number is lower):
`ludcmp_main` from 11,713,853 to 4,199 (program certificate: 3,474, which inlines the callee).

Done (2026-12-17): `Loopus2011_ex3` linear, by copies by both atoms of `b != 0` at once (when a
split's bound has products, kept when lower); its linear bound was found before but judged not
lower, because the comparison counted "lower" only at the large point, where the product with `b`
vanishes.

Done (2026-12-17): terms `gap + D - 1` for a loop test whose gap falls by `D >= 2` per iteration,
in one more refinement attempt (`fallTerms`): TPDB genady 69,995 to 40,006, Sequence 471 to 441.

Done (2026-12-18): when no refinement is lower, copies of a loop's nodes by the sign of each of its
tests, in linear searches only (`LinearOnlyScope`; with every search the run took up to three times
longer), kept when lower; skipped once a search of the function has reached its clock, and stopped
at the first attempt that does (the copies only make the programs larger). TPDB: 19 bounds lower
(`Parallel` `8(x + 1) + 8(y + 1)` where it was `16(x + 1) + 8(y + 1)`, `svcomp_b.12`, `b.14`, `b.18`,
`Ex2.13`, `Ex2.16`, `rsd`, `PastaB14`, `Continue1`, `speed_pldi10_ex4`, `hc_compute`, `XNU`, ...),
4 mixed (lower asymptotically: `Fig2a`, `Fig2b`, `Log`, `rank3`); test `twoPhases`.

Done (2026-12-18): the exponential search (`solveE`) multiplied its answer by the common
denominator without keeping it as the divisor, so TPDB `non_linear18` had a bound four times the
other engines'; the denominator is now the certificate's divisor, as in the linear search (test
`mixGrow`). Of the other TPDB graph bounds above the old engines' (all variables at 1000), most
are within one iteration's cost or compare bounds over different logical variables; open:
`Amir-Minimum` (`15 (x + y)` where the program certificate has `15 min(x, y)` through a logical
variable: an entry potential `sum max(0, e)` has no minimum), and the products `gamma x3` of `amir9`
and `rsd` against `x3^2` (lower or higher depending on the logical variable's value).

Done (2026-12-18): the linear search takes whole coefficients when they cost at most twice the
fractional answer plus 10; when an attempt found a potential that way (whole coefficients above the
fractional optimum), the same attempt runs again keeping the fractions as the divisor
(`FractionsScope`, `wholeLost`), kept when lower. TPDB: `Sequence` 441 to 431, `sipma91`, `Fig2b`,
`Ex1.04` lower; tests `reset` 1821 to 1788, `gcd` 2398 to 1200, `twoCounts` (`j += 3`
with a fractional potential, 430). Measured and dropped: the 12-term retry also in the light attempts
(heapsort's refinement by `size > 0` is then found, but no lower, and its run took half again as
long).

### Measured again before retiring (2026-12-18, run gcov42)

Every function that a program certificate or a certificate with potentials certifies has a graph
certificate (tests, TACLeBench, TPDB); graph only: tests 14 + 17 examples, TACLeBench 3, TPDB 26.
Graph bounds higher than another engine's (the number when both have one, else every variable at
1, 10, 100 and 1000; logical variables at those values too, so some of these are not comparable),
by the loop nodes the other engine's certificate uses, which therefore cannot be retired yet:
- `whileGeo` (4): `fft_bit_reduct` (402,530,240 against 271,351,275), tests `halvingInLoop`
  (5,304 against 2,654), `twoNests` (40,576 against 24,111), `doubling` (`12n` against `6n`);
- `whileUp` (2): `ludcmp_main` (4,199 against 3,474), test `insertion`;
- `whileSz` (1): test `nested`; `whileP` (1): TPDB `Amir-Minimum`;
- `whileAnd` (5): `ludcmp_main`, `insertion`, TPDB `heapsort`, `twn16`, `Amir-Minimum`;
- `while` (17): the above plus `ludcmp_init` (1,117 against 1,109), TPDB `jama_ex2`, `jama_ex7`,
  `realselect`, `sipmabubble`, `speed_pldi10_ex1`, `textbook_ex2`, `textbook_ex4`, tests `meet`,
  `ctxCallee`, `rectangle`, `bubble`.
So nothing is retired yet. The `whileGeo` group is the smallest: amortisation over a nest whose
inner loop halves or doubles (`fft_bit_reduct`, `twoNests`) and the constant of `doubling`.

Done (2026-12-18, run gcov45 against gcov43): logarithms of quotients, `log2(2^b U / x)` for a loop
that multiplies `x` by `m >= 2` under `x <= U` (Lean `LgTerm.d`, Paper I `prop:pot-log` restated):
`doubling` 66 (the older engine 65); the gaps' falls again after a refinement that was lower:
`halvingInLoop` 2,681 (2,654); a part's entry potential uses no variable unassigned there:
`twoNests` 33,292 (24,111). Nothing lost or higher; times within 2% after limiting the quotient
terms to graphs of at most 40 nodes (with the cell, `cosf` took 125 s instead of 73 s). The bound
of `twoNests` depends on a template search stopped by its work (45,097 to 65,265 with small changes
of the encoding). Left in the group: the amortisation of `fft_bit_reduct` and `twoNests`.

Done (2026-12-18, run gcov47 against gcov45): in the linear search without multipliers, an open
term over a variable that nothing constrains in a comparison (not yet assigned) gets coefficient 0
instead of a case per sign, so the search with `64 - i` and the logarithm stays within its cases:
the bit reversal alone (test `bitReverse`) 3,841 to 1,926 (the older engine 1,926); each part of
the search by parts also tried with the logarithms' terms and the falls of the gaps: `twoNests`
33,292 to 29,121 (24,111), `fft_bit_reduct` 402,530,240 to 394,194,920 (271,351,275); also
`ludcmp_main` 4,199 to 3,651 (3,474). Nothing lost or higher; times within 1%. With multipliers the
rule made TPDB `textbook_ex3` find a product that the comparisons' certificates could not prove,
so it is not used there. Left: the second nest of `twoNests` as a part (56,441, alone 24,191 by
the template search; as a part the template search gives 1,777,279), and `fft_bit_reduct`.

Done (2026-12-19, run gcov49 against gcov45): the template search at a part's entry minimised the
size of the coefficients before the value, also for variables of one known value there (`max = 2`
after the first nest of `twoNests`); these now count by their term's value. A part is also given only
the logarithms without a variable of another part's tests that none of its own mentions
(`log2(2m / max)` of the second nest, which reuses `m`, gave the first nest's search facts between
cells that the checker's comparisons did not reproduce, and its potential was refused). `twoNests`
33,292 to 26,357 with Z3 5.1 (the older engine 24,111; the first nest's part 1,924, as alone), alone
in a file 60,925 to 26,503; with Ubuntu's Z3 4.8.12 in the full test file 28,553 to 32,037 (its
template search stops at 30,113 for the second nest, 24,253 when the function is alone in a file).
Nothing else changed; nothing lost. Left: `fft_bit_reduct` (394,194,920 against 271,351,275).

Done (2026-12-19, run gcov50 against gcov49): the terms `a n - x` of a loop under a geometric step
come first among the loop terms (after the others, the cap of terms left them out in a nest with
several loops, and the logarithm then paid the nest's largest round on every round): the second nest
of `fft_bit_reduct` with a reduction loop, simplified, 452,890,588 to 56,747,247 (the older engine
52,090,416); test `doublingNest` 2 lower; TPDB `loops` mixed (the same bound within a fraction);
nothing else changed. `fft_bit_reduct` itself is unchanged: its second nest alone gets no
certificate (the simplified variants with its pointers, table reads and products each get one, e.g.
788,744,015), and a linear potential pays the nest as a rectangle, about `n^2 / 4` inner steps over all
rounds where there are `n / 4` per round: the precise bound needs `n / level` as a term, a quotient
that the potentials (and the checker) do not have. That nest's certificate also depends on the clock: as the
source writes its reduction loop (`f < 2 * N_FFT`, a test of cost 3), the last stage of the linear
search (whole coefficients by Z3, the answer's denominators being too large) is stopped by the
processor-time limit of the search process; with `f < 2048` it ends in time.

Done (2026-12-19, run gcov51 against gcov50), `whileUp`: the search with products of two terms
snapped the linear program's answer to fractions of denominators up to 1000; on a comparison with no
slack the error left it unproved (by `i / 20`) and the triangle was dropped for the linear search's
rectangle. Now, when finer fractions (up to 100,000) differ and prove every comparison, these are
kept: test `insertion` 177,609 to 90,296 (the certificate with potentials 90,296), checked in
`check_certificates.sh`. Nothing else changed; times the same (a program slowed twice in the run
took 24.6 s alone, 27 s before: another project's jobs). Left in `whileUp`: `ludcmp_main` (3,651
against 3,474).

Done (2026-12-19, run gcov52 against gcov51): the search with products of two terms rounded its
coefficients up whenever every comparison stayed proved, also when the exact coefficients over
their common denominator gave a lower number; now the lower is kept: test `bubble` 99,805 to 94,855
(the certificate with potentials 94,845), `meet` 4,004 to 3,505, TPDB `genady` 40,006 to 35,006,
`ludcmp_test` 22,507,693 to 22,507,599; nothing higher or lost; times the same. `ludcmp_main` stays
at 3,651: its potentials are linear in `i`, `j`, `k` (a chord over each triangle with `n = 5`); the
products of two terms there exceed `kPairWeights` (20,000 unknowns) and, allowed up to 400,000, give
nothing lower (and the run 26% slower).

Done (2026-12-19, run gcov53 against gcov52), `whileP`: a certificate found with copies by the signs
of a loop test (`SignSplitScope`) added up its entry copies' potentials in the bound (`15 x` under
`x < y` and `15 y` under `x >= y` gave `15 x + 15 y`); it is searched again with terms paid by larger
terms (`DominanceScope`), kept when lower: TPDB `TelAviv-Amir-Minimum` `10 + 15 x` (the program
certificate `5 + 15 y`, the same by symmetry; not a minimum, as written above), `Piecewise`, `min_rf`,
tests `minStep` 3,007 to 1,507, `gcd` 1,200 to 597, `minimum`; nothing higher or lost; times the same
(fft 141 s alone, where the retry does not run). `whileSz`, test `nested` (16,370 against 15,756):
measured and dropped, the candidate invariant `b x - a y = b k - a l` for two counters stepped by
constants `a`, `b` (`x = 2 i`): with it the search finds `1370 + 6 n^2`, the same number at `n = 50`
(each inner loop paid at `x <= 2 n`); the triangle (`3 n^2`) needs products it does not try there.

Done (2026-12-19, run gcov54 against gcov53), `whileAnd`/`while`: bounds were compared at every
variable 100 and 1000 only, where a term that falls as a variable grows (`258 - 6 y` under
`y <= 42`) is 0, so a lower bound of that kind was never kept; two bounds the same there are now also
compared at 1 and 10: TPDB `twn16` `5 + (258 - 6 y) + (258 - 12 y)` to `5 + 6 log2(84 / y)` (at most
41; the other engines `5 + (258 - 6 y)`), `HeizmannHoenickeLeikePodelski Fig8` to `12 + 6 x` (as the
program certificate); nothing else changed; times the same (five programs slower in the run were
faster than in both runs alone). Measured and left: TPDB `heapsort` (`42 + 42 size` against `6 + 42
size`): with the term `size - i` (left out by the cap of 8 terms) a refinement gives `42 size`, lower
for `size >= 1` and higher for `size <= 0`; the 12-term retry in the light attempts costs half again
(measured on 2026-12-18). `jama_ex7`, `textbook_ex4` (`+ 4 m` beside `4 m n`): the product's factor is
`i`, not `i - 1`, inside the body, so one inner loop is paid ahead.

Checked (2026-12-19): test `nested` is not a triangle paid as a rectangle. Its inner loop costs
about 6 per iteration and runs `2 (i + 1)` times, so the cost is about `6 n^2`; with `n <= 50` the
linear bounds `327 n` (graph) and `315 n` (with potentials) are within a linear term of it, and the
product search with the invariant `x = 2 i` finds `1370 + 6 n^2`, the same number. What remains in
the triangle family is `ludcmp_test` (22,507,599 against 11,713,849): its first nest is three loops
deep (`i`, then `j > i`, then `k < i`), a cubic cost; the graph certificate pays each outer
iteration the largest inner work (linear potentials with constants from `n <= 99`). Products of two
terms do not express it (allowed up to 400,000 unknowns they give nothing lower); it needs products
of three terms, or the older engine's amortised rule (`whileUp`).

## Generic bounding instead of special searches (proposed 2026-12-19, author: "proceed")

The author asked for fewer, more generic rules in the graph engine's search (the checker is already
general: polynomial potentials, Handelman products, copies of nodes). Candidates, in the order
proposed (prior work to be read before anything goes into a paper):
1. **Potentials by summation, loop by loop.** Innermost loop first: a ranking function of the loop
   alone and its cost as a polynomial of the variables at its entry; the enclosing loop's potential
   is the sum of that cost over its counter's remaining values (Faulhaber's formulas for a counter
   stepped by a constant), then the next loop out. The result is a polynomial potential at every
   node, checked by the existing comparison rule (only the certificate weights are searched, no
   coefficients), so no large linear program. Covers nests of any depth with dependent bounds
   (triangles, `ludcmp_test`'s cubic nest). Wegbreit 1975; ABC, Blanc, Henzinger, Hottelier and
   Kovacs, LPAR 2010 (exact bounds for 87 of 90 JAMA nests by symbolic summation).
2. **Invariants by analysis, not by candidates.** Karr's affine equalities (Acta Informatica 6,
   1976: the strongest affine equalities of affine programs, `x = 2 i`) plus intervals or octagons
   instead of the lists of candidates (pairs, assignment equalities, template joins, ...).
3. **One polynomial template, degree by nesting depth** (products of the terms of the enclosing
   loops), the global linear program kept for what summation cannot do (amortisation across
   loops); it would replace the products of two terms and the multipliers.
4. **Signs split lazily** (counterexample-guided, as Reluplex splits ReLUs) instead of every open
   sign up front with case limits.
5. Later: multiphase ranking functions (Ben-Amram and Genaim, CAV 2017: linear bounds for phase
   loops) instead of copies by signs for phases; difference constraints for resets and increments
   (Sinn, Zuleger and Veith, JAR 59(1), 2017; Loopus); compositional cost structures
   (Flores-Montoya, FM 2016; CoFloCo); alternating size and runtime bounds (Brockschmidt et al.,
   TACAS 2014, TOPLAS; KoAT).
Each replaces special searches only once the regression shows nothing lost. Started with 1.


**Step 1, first part done (2026-12-20, run gcov62).** The shapes that summation gives, handed to
the existing polynomial search rather than a separate one: for each loop of a nest of at least
three loops, its own terms (and each less one) to the powers 1 .. D times the entry counts of a
chain of loops nested in it, at most D factors, D = min(its depth, 3) (`nestShapes` in
`GraphCert.cpp`, `NestShapesScope`; at most `kNestShapes` = 60; `CROSSCHECK_NO_NEST` disables
them). A search they make larger than `kPairWeights` unknowns runs without them. Results: test
`three` 16,076 to 12,393 (cubic); a copy of the three-loop triangle `i < n`, `j = i+1..n`,
`k = 0..i` 2,946,641 to 1,035,347; nothing else changed. Measured and left: shapes in two-loop
nests too (gcov55: seven TPDB gains but `stepNest` and Fig9a lost, `insertion`, `bubble` and five
TPDB programs higher); five factors in TPDB `NO_04` (five loops deep, no bound: three solves at the
solver's 300 s limit). Still open: `ludcmp_test`'s two nests (its stand-alone copy stays at 11.8M
with the shapes: not the shapes); the solver's 300 s wall-clock limit, to be replaced by work.
The regression records each program's CPU time from now on.

**Step 1, second part (2026-12-20, runs gcov64-66).** Kept (gcov64: nothing lost or higher, CPU
time slightly lower): a loop's own terms are its guards only (tests at a node with an edge
leaving the loop), so `if (i != 0)` around an inner loop is no longer taken as a counter (test
`guarded` 2,913,190 to 1,030,991); the powers 0 .. D (a whole inner nest still to run); an
innermost loop's terms alone. Measured and left: the cause of `ludcmp_test`'s two nests inside
one loop (copies `lu`, `lu6`, `lu10`) is the size limit, not the shapes. With the shapes
rewritten through the assignments before the nest (`(n - i)^3` is `n^3` before `i = 0`, offered
only where the counter has no value yet) and up to 60,000 unknowns in a search that receives
shapes, `lu` went from 11.8M to 2.08M, `lu6` from 5.89M to 2.07M and `lu10` from 11.66M to 5.90M,
with nothing higher (gcov66). But TACLeBench `minver` went from 395 s to 1,261 s CPU, TPDB `NO_04`
from 176 s to 708 s and `textbook_ex3` from 23 s to 231 s, while the benchmark gains were small
(`ludcmp` 0.2%, two TPDB programs). In `minver` two linear programs of 32,000 unknowns run to
HiGHS's 300 s clock (15,000 iterations, 20 ms each) and three spend 31 s in the fallbacks. With
the 20,000 limit, the rewritten shapes only crowd out others (`guarded` back to 2.9M). Next: make
such solves cheap or stop them by work (iterations are not enough: their cost per iteration
varies a hundredfold), then the 60,000 limit again.

**Sample points before large polynomial searches (2026-12-21, runs gcov67-69).** A necessary
condition tested before `refit` solves a program of at least 2,000 unknowns (`sampleCheck`): each
comparison required only at up to 30 whole points of its premises (within 20 of 0, found by
interval propagation, no solver), a program over the potentials' coefficients alone. A certificate
proves its comparison at every whole point of its premises, so no solution there means none in the
full program. On `minver` it refutes 55 of 84 large programs, mostly in under a second each, among
them programs the full solver had given up on. Its limits change the time only: stopped, the full
program is solved as before. Without work limits it was costly: a dense sample program in TPDB
`Pure3Phase` ran at 25 ms an iteration (12 s to 136 s), and a numerical failure in `size12` spent a
minute in `BigLp`'s retries; with iterations times nonzeros at most 1e9, no retry and a 2 s
backstop, gcov69 against gcov64: every bound the same, `minver` 395 s to 309 s CPU, TACLeBench
1,539 s to 1,500 s, TPDB 10,485 s to 10,514 s, the tests 1,890 s to 2,039 s (`graph`, `recursion`
about 10% higher, near the machine's noise). It misses infeasibilities that come from the form of
the certificates rather than from the points (TPDB `nestedLoop`: 2 of 11).

Proofs of infeasibility reused (2026-12-21, run gcov70). The recursive bound search solves the
same programs again and again with other guesses of the bound: on the `recursion` tests 2,034
programs of 78 shapes. When a matrix (`BigLp::matrixKey`) has had no solution twice, `refit` asks
HiGHS for a Farkas ray (`farkasRay`, without presolve) and later programs with the same matrix
are first tested against it (`refutedBy`: the combination of the rows has no solution within the
variables' bounds, with a margin). It skipped 663 solves there (solve time 104 s to 75 s); only 4
to 10 per shape, as the infeasibility depends on the guessed bound, which grows. A version that
left the rows of the guessed bound out of the proof found the same ones. gcov70 against gcov69:
every bound the same, CPU the tests 2,039 s to 1,881 s, TACLeBench 1,500 s to 1,415 s, TPDB
10,514 s to 10,042 s (partly the machine's load). `CROSSCHECK_NO_RAYS` disables it. Rays for
diagnosis (which comparison lacks a term) stay a research item.

The 60,000 limit again (2026-12-21, runs gcov71-72). Searches with the products of summed loop
counts may now reach 60,000 unknowns (`kNestWeights`); above 20,000 they are limited by work
(iterations times nonzeros at most 2e9, `kNestWork`; each such solve took at most 1.3 s on
`minver`, which had run to the 300 s clock) and made again without the shapes when stopped.
gcov72 against gcov70: nothing higher; lower `ludcmp_main` 3,651 to 3,552, `ludcmp_test` 22.51M
to 22.46M, `ludcmp_test@1` 3,647 to 3,548, TPDB counterex1b; CPU the tests and TPDB the same,
TACLeBench 1,415 s to 1,503 s (`ludcmp` +46 s, `minver` +34 s). The shapes rewritten back
through the assignments before a nest (gcov66) were measured again with it (gcov71): no further
gain, the tests 10% more CPU (`triangular` 52 s to 143 s); left out.

Clock stops counted (2026-12-22, run gcov73, `CROSSCHECK_CLOCK_LOG=FILE`: one line per query or
solve stopped by the clock rather than by its work limit). HiGHS's clock and Z3's never fired in
the whole regression, so the planned HiGHS patch (deterministic ticks) is not needed. The only
stops: the linear search's child process at its 20 s of CPU time (`kLinearSeconds`, Z3's simplex
not obeying its limits while fractions grow), 17 times in 7 programs (`fft` 6, `unsigned` 3,
LarrazOliverasRodriguez-CarbonellRubio Fig1 3, `crc_table` 2, three with 1), none changing a
bound in that run; a much slower machine could. Next there: such searches by HiGHS with exact
re-checking, or a work count Z3 obeys.

Why a search has no solution (2026-12-22, `CROSSCHECK_SAMPLE_WHY=1`): when the sample program has
none, HiGHS's proof of it (a Farkas ray) names the comparisons it combines, usually two or three, at
one point. On `ludcmp_test` it showed the terms of the second nest's loops missing: with two nests
in one loop the loop terms outnumber the 8 the search takes, and tests such as `1 - i` of
`if (i != 0)` came first. Now one more refinement with each loop's guard first, kept when lower
(gcov75 against gcov73: nothing else changed; test `twoInner` 14,643,887 to 2,075,243). Measured and
left: that order in every search (gcov74: 17 lower, 11 higher, `ludcmp_main` 3,552 to 11.7M as
`ludcmp_test@1` was lost); guards that differ by a constant merged into the larger (`fir2dim_init`,
`iir_init`, `sha_transform` higher). `ludcmp_test` itself stays at 22.46M: with its guards its
searches have 110,000 to 180,000 unknowns; at that size (work 5e10) HiGHS solves them in 3-7 s, but
the rounding's proofs and the following search then fail. Next: those stages.

Those stages (2026-12-22, run gcov81 against gcov76). The answer of a large program is snapped to
fractions; on two nests followed by a triangle (test `twoPhase`) one comparison then missed by
1 / 22,308 at `n = 99`. A comparison not proved after snapping now gets the smallest constant on
its larger side that proves it (one unit first, then at most `8 scale`, bisected), and the
comparisons with that slot on their smaller side are proved again (`repairConstants`, only where
a proof failed: in every search it cost `triangular` 10 times its time). Coefficients are rounded
up from the snapped fraction (floating-point noise of 2e-6 became a whole term), and the prover
refuses weights beyond 64 bits instead of wrapping them (a "certificate that is not an
identity"); coefficients reach Z3 in full. `kNestWork` 2e9 to 3e9 (`twoPhase` needs 2.04e9; at
1e10 other searches of 50,000 unknowns ran 10 s each, `textbook_ex3` 38 s to 196 s). Result:
`twoPhase` 11,734,002 to 2,135,343; nothing else changed; CPU tests 2,054 s to 2,099 s
(`triangular` 89 s to 220 s with the new test), TACLeBench 1,678 s to 1,570 s, TPDB 10,681 s to
10,115 s. `ludcmp_test` stays at 22.46M: its guards-first search has 165,000 unknowns, which
HiGHS does not finish at work 4e10 (18 s): the summation step itself (each loop's cost computed
innermost first) is what remains for it.

Summation for `ludcmp_test`, three routes measured and set aside (2026-12-22, not merged):
- Coefficients from the sample points alone (`sampleCheck` with the full objective, points also
  over the premises' ranges), each comparison proved afterwards: the comparisons hold at whole
  points but the certificates are over the reals within each case, and a cubic that fits the
  points dips below 0 between them (`x2` in 0..6); more points narrow the gap without closing it.
  `g4` 14 s to 27 s, nothing gained.
- The polynomial search (`refit`) in the search by parts, with the later part's potential given
  (constants in units of 1/d, the divisor kept a multiple of d, every comparison proved): earlier
  parts had the linear search only (`FixedSlotsScope` sets `gLinearOnly`), so the LU part of
  `ludcmp_test` never had a polynomial search. With it, HiGHS solves that part (81,119 unknowns at
  work 4e10, 2 s), but the proofs fail: comparisons that bound a quadratic by a linear term over a
  range (`1010 g0 n <= 153,102 n`, `n <= 99`) need weights beyond the prover's 10^6
  (`kMaxScale`); `ludcmp` 150 s to 1,168 s.
- Found on the way: `provedAll` has no budget; one pass over 264 comparisons (64 cases each, two
  Z3 solves per case) ran for hours. A budget of the prover's Z3 solves per pass (4 per comparison
  plus 256, work, not time) stopped it; to add with the next change that proves large programs.
What remains for it: the constructive summation (each loop's cost computed innermost first as a
polynomial, potentials given to the checker rather than searched), or a prover with larger
weights; neither is small.

Karr's affine equalities (2026-12-22, local branch `karr-setaside`, not merged): the affine hull of
the states at each node (Karr 1976, in the form of Mueller-Olm and Seidl 2004: a point and a basis
of directions, whole numbers, assignments exact, tests ignored, anything else forgets what it
writes), its equalities offered as relational candidates of the second attempt (with `pairC`).
gcov82 against gcov81: nothing lower, TPDB MenloPark lost (its pairs pushed out under the cap),
TPDB 5% more CPU. The equalities it finds are almost all candidates already (assignment
equalities, copies `y = x + c`, constants). Its use would be to replace those generators by one
(a simplification, not a gain); not done.
Karr's equalities instead of the assignment equalities and their carrying (2026-12-22, the
simplification; gcov83 against gcov81, not merged): binary search lost in TACLeBench and in the
tests (`bsearch`), TPDB `alain` higher, TPDB 4% more CPU. The candidates are checked on the copies
of the nodes (by the signs of tests), where `lo = mid + 1` still holds on its branch; Karr's
analysis on the graph itself joins the branches first and loses it. The old rule proposes the
equality without knowing where it holds, which is what the copies need. Karr would have to run on
the copied graph, which exists only inside the search; not done.

Retiring `whileSz` (2026-12-23): in the TPDB run with ranges (gcovr81, `GRANGES=1` in
`gx/gcov_dev.py`) the node is used by 11 functions; graph bounds lower on 7, the same on 3, and
none for CPU2006 `analyse_other` (bound 17,036,043,021 by the node), so the retirement (branch
`retire-whilesz`, complete: Lean, generator, schema, papers, docs; Lean build and ctest pass) is
not merged. Found on the way: the candidate rules read only edges of one command, so a constant
set among declarations (`int nrestp = 0, k;`, a sequence on one edge) gave no candidate; now, when
the whole search finds no certificate, it runs again with the steps inside sequences
(gcov87 against gcov81: `countThenNest` gained, TPDB with ranges `textbook_ex3` lower, nothing
higher or lost; the first search unchanged, since with those candidates first `twoNests` and
`noiseTickSize` rose slightly). `analyse_other` still fails: with counts rebuilt in every round of
an outer loop (`deep` in its inner part) the potential needs terms such as "count + iterations
left" (`naid + (nr - j)`), which the polynomial search lacks. A rule proposing `y - y0 <= c(x - x0)`
for a count `y` raised once per round of the loop of counter `x` was measured and dropped (nothing
gained, `mid` higher).

Size terms (2026-12-24, merged; the first version, with every product of 12 terms, is on branch
`size-terms-setaside`): a last retry, the first attempt only, when a loop raises a count that a
later loop apart from it tests; size terms `y + c G` and chosen products as shapes (CLAUDE.md,
GraphCert row). Certifies the test `countThenNests` (at most 12,537,520); over gcov81/gcovr81 no
bound higher or lost, TPDB +124 s CPU, the range run unchanged. What blocked it, found with
`CROSSCHECK_REFIT_WHY=1`: not the form of the proofs (sums of facts as multipliers are not needed)
but the terms (cap of 8) and the size limits of the product searches. TPDB `analyse_other` stays
uncertified: its potential is cubic (an outer loop over a count runs the whole count-and-nests
body) and its 534 slots with the products exceed `kRefitWeights`; next, if taken up, the search by
parts with polynomial earlier parts in this retry only, which would also let `whileSz` be retired.
Measured 2026-12-24 and set aside: the search by parts finds one cut in `analyse_other` (after its
first loop), so the remaining part (95 segments: the counting loop and the outer loop over the
count, which holds most of the graph) is as large as before and its products program is still
refused for size; offering only the plain terms and the chosen products (no multipliers, no
pairs) left `deep1` undecided (HiGHS `Unknown`) and gave `analyse_other` no program. Polynomial
earlier parts would not help without a smaller program for the outer loop itself: what is left is
a products search whose shapes are chosen per slot (only the products of the loops around that
slot), so that the program grows with the nesting rather than with the whole function.
Measured 2026-12-24 and set aside (branch `per-slot-products-setaside`): each size product offered
only at the copies where every factor's loop is around the copy or still ahead of it (ahead
within the current round of a loop around it, unless the product has that loop's factor). In
`analyse_other` it keeps 65% of the (copy, product) pairs; the full program has 3.1 million
unknowns with the products (`CROSSCHECK_REFIT_SIZE=1`; 266,000 without them, limit 400,000), and,
built in full, a comparison exceeds the 64 sign cases of the products search. `deep1` keeps its
bound but takes 227 s instead of 138 s. A cubic potential for `analyse_other` would need both far
fewer unknowns per comparison (the three-factor products times each premise) and fewer sign
cases; `whileSz` stays.

Comparisons by flows of terms (2026-12-25, `refit` with `gMatchTerms`, the fallback of a products
search refused for its size or its cases in the size retry): each term of the smaller potential
is a demand paid by terms of the larger one whose factors are equal up to a constant or a shift
proved from the premises (debits and credits routed two levels deep, demands and pools merged by
shape), bounds from sums of up to three premises, a linear layer for one-factor terms, and the
case-split comparison only for a rest of at most 8 terms. `deep1` (test `countThenNests`) is
certified by it alone at 13,536,518 (the cases search gives 12,537,520) in 225 s CPU. Every pool
is offered to every demand: capped at 4, 8 or 16 nearest, `deep1` lost its bound (30,020,018).
Flow programs are limited to 4e9 iterations times rows (`kFlowWork`). Programs built and solved
before in one graph certificate are reused (`RefitCacheScope`; also solves stopped by the clock).
HiGHS is retried after an error (another scaling, interior point, no presolve) or a stall.
`analyse_other` was not certified by this alone: at the steps of its last nest the premises had
`l <= natp` but not the guard `l < natp`.

`analyse_other` certified (2026-12-25), at most 12,539,056,489. What was missing: (1) the cap
of 64 candidate invariants per copy left out guards (`l < natp`, `j < nr`), taken by relational
candidates: a further retry, only when the size retry failed and the cap left candidates out, keeps
them all and allows flow programs of up to twice `kRefitWeights` unknowns (`gMoreCands`,
`LargeNestScope(true)`); as a change of the size retry itself it lost `deep1`'s certificate. (2) Flow
programs of 300,000 unknowns or more are solved by HiGHS's interior point method without crossover,
then the simplex on the unknowns it leaves above 0 (`BigLp::solveInterior`; 475,071 unknowns in
about 100 s, the simplex alone had no answer after 20 minutes); only an optimal interior answer is
used (without one, `deep1` gave 52,018,017). (3) The exact proof of a comparison is tried again with
only the terms it needs, then, with products of three factors or more, with any one premise times the
signs (`leafWith`, `gPremProducts` in `PolyCert.cpp`). (4) Products
at the counters' start: before `for (i = 0; i < nrestp; i++)`, `i` holds what the first loop left in
it, and a potential over `nrestp - i` paid the reset with `g0 g1^2` (25,067,556,489 in all); the last
retry offers such a guard at its counter's start times one or two of the counting loops' guards at
theirs (`nrestp N^2`): 12,539,056,489, below the 17,036,043,021 of the node `whileSz`. Offered as a
loop term in every size retry instead, it took the place of others under the cap and `deep1` lost
its certificate.
`CROSSCHECK_REFIT_WHY_FILTER=N` finds a set of comparisons in the way when HiGHS gives no ray.
Measured and set aside: the flow rules of branch
`flow-rules` (pools paying multi-factor terms, debits bounded by premises) change nothing there.

## Quotients by a variable, and deep nests in large programs (2026-12-26)

**Quotients.** A loop `for (i = m; i <= n; i += level)` runs `floor((n - i + level) / level)` more
times. The product of the rounds left and of that quotient is what a round of an FFT costs, and
`q level <= n` turns it back into `n / 4` per round. Neither engine could write it: both paid the
smallest step (4) in every round. Lean: a cell (as an array's element) may stand for the
quotient of two expressions (`Cell.den`), so it moves with assignments as cells do
(`eval_substA`); four linear facts (`QuotRule`: one step of the counter, a denominator that
doubles, constant limits), and `q >= 0`, `e - q d >= 0` in polynomial comparisons (`quotFacts`).
Nothing is assumed: a quotient is a value of the program's variables. Prior work read so far:
Chatterjee, Fu and Goharshady (CAV 2017, TOPLAS 2019) have quotients by constants and logarithms
as atoms of measure functions, with Farkas and Handelman; quotients by a variable were not found in
two searches (to be searched properly before anything goes into a paper).

Search (`gStride`, a retry of functions with a loop whose step is a variable that the loop does not
change; kept when lower): the cells of the quotient and of what it was before the assignments that
reach it, the products of each with the guards around it (and these less one), one logarithm.

**What made these programs solvable**, then used for cubic nests too (`gWide`, `WideScope`):
- HiGHS stops with an error on programs whose entries span 1 to 10^7, by every method; scaled to a
  geometric mean of 1 and without presolve they solve in seconds (`BigLp::solveScaled`);
- premises that the others imply are left out of the search program (they multiply every term);
- answers whose fractions have no common denominator: solved with room (0.25 per comparison), the
  coefficients of products rounded first to 1/20 and held, the rest solved again, then all rounded
  to 1/201,600 (a tiny coefficient of a product, 0.0239, cost 52 units when rounded last);
- the proofs: products of three facts, those a linear program picks (first without the
  potentials' own large coefficients), exact weights by Z3 over these alone, written in full when
  beyond 64 bits (`CaseTreeC::big`; the checker reads integers of any size).

Results, all accepted: `fft_bit_reduct` 394,194,920 to 10,377,331, `twoNests` 26,357 to 8,277,
`ludcmp_test` 22,459,584 to 4,192,683; tests `strides.cpp`: `round1` 28,668 (11,020,803 before),
`butterflies` 149,327 (40,409,615). The last solves the whole nest: 10 rounds of about 512 inner
steps of cost 7. `marks` (the sieve's loops) 197,490 (280,136): the harmonic sum would need the
logarithm of the outer counter times `n`, a product of a logarithm that potentials do not have.

**Limits of these retries (2026-12-26).** The first version doubled the CPU time of the kernels, and
TPDB `analyse_other` with ranges no longer finished within an hour. Nearly all of it was a few linear
programs on which HiGHS breaks down numerically (up to 10 s per iteration, for minutes, answer
`Unknown`), while every retry that helped had its large programs end as optimal or infeasible. So a
retry (`WideScope`) ends: when a program of 5,000 unknowns or more fails numerically before its
iteration limit; when its programs together have used 1.5e11 iterations times nonzeros (the most
expensive useful one, `nested_loop`, uses 1.36e11); when ten of its linear searches were stopped by
the clock. `CROSSCHECK_WIDE_WORK` changes the work, `CROSSCHECK_LP_VERBOSE=1` prints HiGHS's log.

## Inputs with ranges (2026-12-26)

TPDB `xdr3dfcoord` (an inner loop that moves the outer counter on) had `8 + 19 size` without ranges
and, with both inputs in `[-1000, 1000]`, 3,022,003 (1,019,003 until the node `whileSz` was retired,
through its hints). Evaluated at the ends of the ranges, the bounds found without them were lower for
47 of about 260 functions. Two causes, neither particular to a program:
- the constant limits mislead the search, which then minimizes one number. It now runs again without
  them, and its certificate is moved under the full precondition: only the entry's weakenings and the
  number are proved again, so the checker is unchanged. `xdr3dfcoord` 19,008; `Podelski-Rybalchenko
  VMCAI2004-Ex1` 83,996,004 to 38,008; numbers for `Amir-Minimum` and `MenloPark`, which had none.
- a number was the sum of the terms' largest values, though `max(0, x)` and `max(0, -x)` are never
  large together. It is now the largest value of the sum (over every set of at most six terms), tried
  first. `Fig8a` 30,003 to 6,016 with both.

The first version lost two programs to the one-hour limit of the regression runs. `jama_ex6`: the proof
of the number, and that of the entry, searched among the products of all the facts, the ranges included,
for hours. The number of a bound with products is now written down from each factor's largest value
(`constantLeaf`), and the entry's comparisons keep their proofs, the premises renumbered
(`withPremises`). `analyse_other`: the second search made every attempt again; when there is a
certificate already it now makes the first one only. 
The emergency stop of the linear search's process was too close: `Piecewise` needs an answer that takes
about 17 s, and at 20 s (`kLinearSeconds`) a busy machine lost it, lost `Amir-Minimum` and made two other
bounds higher (2026-12-27). It is now 60 s, and `CROSSCHECK_CLOCK_LOG` also lists the answers that took
5 s or more (`slow answer`). On the programs that had met the stop, all four bounds are back, no bound is
higher, and `Amir-Minimum` goes from 30,010 to 15,010, for 32% more CPU on these 43 programs (11,631 s to
15,305 s; the load differed). The slowest answer took 52 s, and 90 searches still end at the stop, so the
results of these programs can still depend on the machine: a limit of work is needed here (step A4).

Step A4 (2026-12-27): no limit of work, but a stop no longer throws away what was found. No count of
HiGHS or Z3 tracks their CPU time on these programs (iterations, the best: a spread of 60 to 100 times),
so the clock stays, and:
- the exact fractions of a linear answer are first computed from HiGHS's own basis (`BigLp::exactBasic`,
  modular elimination, about 0.1 s), Z3 only when that fails (`CROSSCHECK_NO_EXACT_BASIS`);
- a valid answer (coefficients rounded up) is kept while a better one is searched, and is the result when
  the clock stops that search; branch and bound for whole coefficients keeps its best solution
  (`kMipWork`) and leaves the search 30 s more for the fractions (`kAfterWhole`;
  `CROSSCHECK_NO_CLOCK_FALLBACK` disables both).
On the 38 programs that had met the stop: with the clock at 20 s (`CROSSCHECK_LINEAR_SECONDS=20`) the old
search loses `Piecewise` and makes two bounds higher; the new one loses none. One bound is higher at any
clock: TPDB `Fig2b` with ranges, 33,984 to 35,484 (the exact fractions succeed at the first set of terms,
in 10 s; before, two failures led to a third set, slightly better, after 198 s).

The logarithm of a quotient is also a term before the assignment that moves it (`log2(U / (2 len))`
before `len = 2 len`), so the costs between the test and the step are paid by its fall: `doubling` 66 to
65, the node `whileGeo`'s bound. `halvingInLoop` (2,681 against 2,654) needed exact quotients for constant
steps (`i += 2` counted 50.5 times): done, below.

Callers use their callees' graph bounds (2026-12-27, `betterContract` in `Analyzer.cpp`): functions are
certified callees first, and a callee's summary takes the bound of its graph certificate when that is
lower: a number below a constant bound, or a bound linear in the parameters, proved to cover the
certificate's (`potLeCert`) and no higher than the old one on a grid of values. Not for functions of a
recursive group, with a postcondition, or that read arrays, and only when the certificate's precondition
is the summary's. The checker is unchanged: a contract is an assumption there, named, and the callee's
certificate in the same file has that bound. TACLeBench `fft_main` 271,351,277 to 10,377,333; tests
`geoSumCaller` (a number) and `catchUpCaller` (`7 + 10 m`, before a term in `m^2`).

Weights over many products of facts by column generation (2026-12-27, `generate` in `leafWith`,
`PolyCert.cpp`): one comparison of TPDB's `nested_loop` with input ranges has 741 products, and Z3's
search for whole weights over all of them did not end (its work limit does not count the size of the
numbers). Now, above 100 products, exact weights are searched over a few: HiGHS's choice, and each fact
alone. When there are none, Z3's solution of the dual program gives a value to each monomial; the
products of negative value are the ones that could help, and the worst 20 are added; with none, there
is no answer over all of them. The program went from more than two hours to 4 minutes, and its graph
certificate gives 16,522,764 (the analysis: 8,016,015,013).

Exact counts for constant steps (2026-12-27, `gConstStride` in `GraphCert.cpp`): the invariants do not
say that `i` is even in `for (i = 0; i < 100; i += 2)`, so `(101 - i) / 2` counted 50.5 rounds. The
retry with quotients now also serves loops that step by a constant of 2 or more, when no loop steps by
a variable amount, a start is constant and the division is not exact; the checker's cells allowed
constant denominators already. It needs the terms `q - 1` beside `q` (the rounds left after this one),
or most of the cost stays on the linear term. `halvingInLoop` 2,681 to 2,654, the node `whileGeo`'s
bound; test `unevenSteps` 80.

Triangles and deep nests under input ranges (2026-12-28). The products of two loop terms were refused
above 20,000 unknowns, a limit from before the solver's current speed; graph certificates cut their
edges at each test, so a two-loop nest exceeds it. Where a program was refused, one more attempt goes
up to 60,000, limited by work above 20,000 (`LargePairsScope`), kept when lower: TPDB Fig9a `4 n^2` to
`2 n^2`, `perfect` with ranges 4,007,000 to 2,017,004. (As the usual limit it raised a few bounds, run
gcov184: an answer found earlier ended the search.) There, without numbers, a triangle is preferred
to a rectangle when lower at sample values (`lowerAtPoints`, the comparison of the refinements).
The retry of deep nests also runs without the inputs' ranges:
`textbook_ex3` 3,998,994,019,013 to 2,000,001,354,003, within a work limit of its own (`kFreeDeepWork`:
at that of the other retry `nested_loop` lost 3% more, 16,022,013, for 360 s, and others ran for minutes for
nothing).

A value that shrinks through a test (2026-12-28): `y = x` in a loop that tests `m x + c <= y`, `m >= 2`,
gives the logarithm of `y` to the refinement (before, only divisions and multiplications did). TPDB Ex1.04 and
Ex1.05: linear in `oldx` to `6 + 9 log2(oldx)`, with ranges 4,506 and 9,006 to 87 (the node `whileGeo`: 96).
A factor of 3 still counts as 2 (base 2 logarithms): 166 against the node's 116.

Steps by a variable that stays large (2026-12-28, `withVariableFalls` in `GraphCert.cpp`): the gap of a test
plus the least that a round takes from it, from the invariants found (`supLin`), less one: `x + 73` under
`x -= d`, `d >= 73`. A search of its own, then again with terms paid by any larger term, kept when lower. TPDB
Benghazi with ranges 8,366 to 138 (the older engine 131), ATVA2013-Fig1 6,010 to 271 (268); for all inputs
`6 x` to `x` and `9 x` to `2 x` (not `x / 23`: the credits of the larger terms are whole). MenloPark
(`2 y - z = 199` gives `y >= 99`) gets the term, but nothing lower with ranges: open.

Set aside (2026-12-28), bounds that need the larger of two inputs (with ranges: TPDB `simple_single_2` 14,007
against 8,010, and perhaps Copenhagen 10,014 against 9,014, `exmini`, `svcomp_c.07`): copies by the larger of a loop's
two limits (`n <= m`, the difference of two tests whose written part is constant by the invariants) and the
linear search minimizing each term's largest value under the ranges. Ten programs, none lower. Probable
reason, to check first: with many open signs a term is paid only by terms with the same linear part, never by
a constant, so `max(n, m)` costs `n + m` again.

Where the older nodes still win (2026-12-28, runs gcov200 and gcovr200; bounds without a number compared with every
logical variable at 1,000):
- `whileGeo`, in 18 certificates: lower than the graph's in one, test `digits` (35 against 39: a division by 10 counts
  as one by 8, logarithms being base 2; at worst a factor `log2 3 = 1.58`, for steps of 3);
- `whileUp`, in 19: lower in ten, eight of them by about 0.2% (`2 n^2 + 13 n` against `2 n^2 + 9 n`: TPDB Fig1, Fig9a,
  `jama_ex2`, `textbook_ex2`, `perfect`, `perfect1`, tests `upBy`, `divisors`), and by a factor of 2 in `textbook_ex3` and
  its copy `fourDeep` (`2 m^4` against `m^4`: products of four loop terms).

The gaps of the two nodes closed (2026-12-28):
- logarithms in any base (Lean `LgTerm.base`, `logb_mul_pow`, `logb_le_of_lt_succ_mul`): where a loop divides or
  multiplies by a factor that is no power of two, a search with that base: `digits` 39 to 35, as the node; steps of
  3 lower than the node's (106 against 116). Powers up to `2^31`: larger ones overflowed the multipliers of a
  Farkas proof (the checker refused the certificate);
- nests of four loops (`gMoreNest`): products of four factors, the inner counts before the loops between (`l <= k`
  with `k = i + 1` at its loop's entry), and again a count around them, by which they may grow: `textbook_ex3`
  `2 m^4` to `2/3 m^4` (the node `m^4`), 0.67e12 with ranges. An attempt of its own: in the retry of every deep nest
  they lost `nested_loop` and raised `ludcmp_test` and `jama_ex6`;
- the products of two terms with 12 terms where some of the 8 were left out (`LargePairsScope(true)`): the linear
  part of a triangle, `textbook_ex2`, `jama_ex2`, `upBy`, `divisors` as the node. Still higher by at most 0.2%: TPDB
  Fig1, Fig9a, `perfect`, `perfect1`. Both new attempts run only to lower a bound found (TPDB NO_04 has
  none: 657 s); the second within 2e9 of work and 30 s: those that succeed take at most 4 s, and one stalled for
  300 s at 1.75e9 (Ex3.09).

`whileGeo` and `whileUp` retired (2026-12-28). The graph search depends on the program it is given: a function whose
certificate used one of these nodes was lowered a second time for the search for potentials, and the hints came
from there. Without that second lowering `butterflies` went from 149,327 to 25,174,010 and `twoNests` from 8,277 to 25,990;
it is kept for loops with a
logarithmic potential and for nests whose iterations cost more as the outer potential falls (`Node::again`,
`risingSum`; `ludcmp_main` 2,088, 3,552 without).
