# Roadmap: complete the graph engine, generalize it, and a stronger theory

Written 2026-12-25 at the author's request. A planning document, like the rest of `docs/plan/`:
not part of the papers or of the review record. It orders the work that the other two files
describe in detail (`README.md`: standing and directions; `graph-engine.md`: design, milestones
and every measurement). Figures quoted here come from those files and from the regression runs
named there (latest baseline: `gcov98` / `gcovr98`, 2026-12-25). Works cited below are to be read
before anything goes into a paper; none is cited here from a reading.

Three phases, in this order. Each step has an exit test; a step that fails its test is recorded
under "measured and set aside" with its figures, as before.

| Phase | Goal | Done when |
|---|---|---|
| A | Complete the graph engine | every older loop node is retired from the checker with nothing lost or higher, and the engine's cost is bounded by work |
| B | Generalize it | one search made of a few generic parts covers what the special searches cover; the same engine runs on source and on machine code |
| C | A stronger theory | one soundness theorem with the present ones as instances, an exactness result, and Paper I rewritten around it |

Phases overlap where a later step is the natural fix of an earlier gap (B1 for A1, B3 for A2),
but nothing of C goes into a paper before A is done (author's decision of 2026-12-12).

## Phase A. Complete the graph engine

State: every function that an older certificate covers has a graph certificate (tests,
TACLeBench, TPDB, 2026-12-18), and the graph engine certifies more than the older ones. What
keeps the older loop nodes alive is precision on a short list, and one function with no graph
certificate in the run with ranges.

**A1. `analyse_other` (kept `whileSz`; done).** Certified on 2026-12-25: at most 12,539,056,489 with the
ranges, below the node's 17,036,043,021. What it took, each a general change:
- a last retry with every candidate invariant (the cap of 64 left out the guards of its last nest)
  and programs by flows of up to 800,000 unknowns;
- the interior point method without crossover, then the simplex on the 1% of the unknowns left
  above 0 (`BigLp::solveInterior`): 475,071 unknowns in about 100 s, where the simplex alone had no
  answer in 20 minutes;
- the exact proof of a comparison tried again without the terms it does not need, then with
  products of any one premise and the signs.
(Programs of more than 400,000 unknowns were at first built without their last comparisons, a bug
of the new limit; the exact proofs refused their answers.) The first bound, 25,067,556,489, paid
`g0 g1^2` for the reset of `i`, which the first loop had left at up to `g0`: the last retry now also
offers a later loop's guard at its counter's start (`nrestp`) times the counting loops' sizes.
`whileSz` was then retired (2026-12-25): every validated certificate that used it has a graph
certificate with a bound as low or lower; TPDB `size11` first needed assumptions in the source
(`MStmt.assume`), since the exporter refused functions with a `CROSSCHECK_ASSUME`.

**A2. Amortisation (keeps `whileGeo`, `whileUp`; the four functions done on 2026-12-26).** Two
different causes were behind it (details in `graph-engine.md`):
- a loop that steps by a variable amount (`i += level`, the FFT): its iterations are a quotient by
  a variable, which no potential could express. Potentials now have quotient cells
  (`Cell.den`): `fft_bit_reduct` at most 10,377,331 (the older engine 271,351,275), `twoNests`
  8,277 (24,111);
- cubic nests (`ludcmp_test`): the products were known, but the programs too large to solve, their
  answers lost to rounding, and their proofs beyond 64-bit weights. With these three removed,
  4,192,683 (11,713,849), and 2,084 in its context, for `ludcmp_main` (3,474).
Next for the nodes: the functions where another certificate is still lower by a unit or a few
(`doubling` and `halvingInLoop` closed on 2026-12-27), then A5.

**A3. Constants (keeps `while`, `whileAnd`, `whileP`).** About 17 functions whose graph bound is
higher by a constant factor or a few units (`heapsort` `42 + 42 size` against about `6 size`,
`ludcmp_init`, `jama_ex2`, `sipmabubble`, ...). Work per cause, not per function: first classify
them again on `gcov98` (several closed since 2026-12-18), then the largest group first.
`heapsort` needs its own diagnosis (which fact the older certificate uses).
Exit: no function whose graph bound is higher at any of the comparison points.

**A4. Cost limited by work everywhere.** The engine is about 3 times slower than the older
generators, and some results still depend on clocks (`CROSSCHECK_CLOCK_LOG` lists them). Every
remaining clock becomes a work limit with a clock only as a backstop that never fires in the
regression; the regression fails if the clock log is not empty.
Exit: two regression runs under different load give identical certificates.

**A5. Retire.** One node at a time: `whileSz` (2026-12-25), `whileGeo` and `whileUp` (2026-12-28, the author's
decision, four TPDB programs at most 0.2% higher; a loop that halves or doubles a value has a linear bound in its program
certificate). Next `whileP`, `whileAnd`, `while`: generator stops writing it, the regression shows nothing lost,
then the Lean node, its soundness case, its examples, Table 1, `formalization.yaml`,
`docs/certificate-format.md` and the schema go in the same change. First the remaining gaps (`aaron3` with ranges
without a graph certificate when last listed, MenloPark, `simple_single_2`) and the decision whether program
certificates remain for contracts and the Rust front-end; then Papers I and II are rewritten around graph
certificates, before any new arXiv version (agreed with the author on 2026-12-28).

Decided by the author on 2026-12-29: the program certificates stay as a secondary format, graph certificates are the main
result in the tool and the papers. Only the older format covers 5 TPDB programs for all inputs, 6 with ranges, and about 178
functions of TACLeBench whose source mini-C does not describe (a graph certificate needs it): next, the mini-C export
extended to more C (`*p++` first); the older format goes once almost nothing depends on it.

## Phase B. Generalize the engine

The checker is already general (copies of nodes, polynomial, exponential and logarithmic
potentials, one comparison rule). The generator is not: it is a sequence of some thirty
attempts and retries, each added for a benchmark shape. The goal is a search made of four
generic parts, each replacing special searches only once the regression shows nothing lost
(the order of `graph-engine.md`, "Generic bounding", kept).

**B1. Invariants by analysis.** A fixpoint in a relational domain (zones or octagons, with
Karr's affine equalities) on the graph, then Houdini only as the filter that the checker's
proofs require. Replaces the candidate lists and their cap, which A1 showed to be fragile.
Karr's equalities as extra candidates were measured twice and set aside (2026-12-22): the
lesson is that the analysis must run on the copies, not before them. The binary side already
has a zone analysis with congruences (`binloops.py`); share the design.
Exit: candidate rules deleted; nothing lost.

**B2. Refinement on demand.** Copies of nodes (by signs of tests, by phases, by both atoms of an
equality) are now tried in fixed orders. Replace by a loop: search; if it fails, the solver's
proof of infeasibility (`CROSSCHECK_REFIT_WHY`) names the comparisons; split the copy or the
sign those need; repeat within a work budget. This is counterexample-guided refinement with the
checker's own case trees as the refinement language. Multiphase ranking functions and
difference constraints become strategies that propose splits, not separate searches.
Exit: the fixed sign and phase attempts deleted; nothing lost; fewer solves in total.

**B3. Potentials by composition.** Bottom-up over the loop nest (strongly connected components
of the graph): a cost summary of the inner component as a polynomial of its entry values, then
the enclosing component with that summary as an edge cost, sums by Faulhaber's formulas where
the counter steps by a constant. The global linear program is kept for what composition cannot
give (amortisation across components, A2), on a program that is then small. This also bounds
the size of every program by the depth of nesting rather than the size of the function, which
is what `analyse_other`, `ludcmp_test`, `minver` and TPDB `NO_04` all need.
Exit: the product searches by multipliers, pairs and size terms deleted; the largest program in
the regression below a fixed number of unknowns.

**B4. One comparison producer.** Two producers exist (cases with products; flows of terms).
Keep one interface: flows first (few unknowns), cases only for the rest, both writing the same
certificate. Lazy sign splits (B2) replace the case limits.

**B5. The same engine in all cases.** In order of expected use:
1. calls: summaries as edge costs for every callee (today: linear bounds, quadratic through
   products; polynomial summaries in general), contexts as copies of the callee's graph;
2. recursion: groups searched as one graph with call edges (today a separate bound search with
   guesses `t (rank + shift)`), which is where non-linear recursion bounds would come from;
3. source features still refused or approximated: `do` loops with their own `break`, wider
   pointer differences, `switch` as a sum of cases, data-dependent loops over arrays;
4. machine code: the binary loop certificates are potentials on a graph too. Port the search
   (`binloops.py`) to the C++ engine, which is also step 3 of the packaging plan; the Lean side
   then follows from C2;
5. the Rust front-end needs nothing new (it goes through C).
Exit per item: its special path deleted, tests and regression unchanged or better.

## Phase C. A stronger, more general theory

Today's theory is three results that are proved separately and say the same thing: a
telescoping argument on a weighted graph (`Graph.graph_sound` for source graphs,
`Cycles.program_sound` and `Thumb.binary_sound` for machine code, `Stack.highWater_le_of_bound`
for stack depth), plus the structured rules of `Language`, of which the loop rules are already
instances of one (`valid_whileMono`) and loops are tail recursion (`LoopRec`).

**C1. One theorem.** State the annotated-refinement theorem once, for a weighted transition
system with calls: states, labelled steps with a cost, call and return steps, a refinement map,
an invariant and a potential per refined node. Prove it once; derive as instances
- `graph_sound` and `graphValidated_sound` (source graphs),
- `Cycles.program_sound`, `Thumb.binary_sound`, `data_sound` (machine code),
- `recGraph_sound` (calls and recursion: induction on ranks becomes part of the general
  statement),
- the rules of `Language` (structured programs are graphs).
Exit: the instances are corollaries of a few lines each; Table 1 shrinks.

**C2. Costs in an ordered structure.** The same theorem for costs in an ordered commutative
monoid with the operations the proof uses, instead of natural numbers: sums give time and
cycles, the max-plus structure gives stack depth (a call's frame is paid and given back), and
steps that give potential back give amortised analysis without a separate rule. `Stack` then
becomes an instance instead of a separate development. Check first that the hypotheses hold in
each instance (a theorem whose hypotheses cannot be satisfied proves nothing).

**C3. Exactness: the bound as an optimization problem.** The claim that gives Paper I its
title, made precise for graphs: on the refined graph, the worst remaining cost from a node is
itself a potential, and it is the least one; so the least certificate value equals the
worst-case cost of the refinement (relative completeness of the potential method), and what a
search loses is exactly (a) the refinement chosen, (b) the class of potential functions, and
(c) the comparison rule. For finite graphs with linear rows this is linear-programming duality,
the same duality that Paper III uses for IPET; stating both as one result joins the source and
the binary halves of the project. Mechanize the first part (least potential = supremum of
costs); the completeness of the comparison rule stays outside (Farkas and Handelman
completeness are classical and not mechanized here; say so).
Prior work to read first: weakest-precondition calculi for running time (Nielson 1987;
Kaminski, Katoen, Matheja and Olmedo's expected run-time transformer, of which the
deterministic case is this least potential), Carbonneaux, Hoffmann and Shao's quantitative
logic, Hoffmann's amortised resource analysis, cost relations (Albert et al.). The result is
likely known in each of these settings; the contribution to claim is the mechanized statement
on checked refinements, not the idea.

**C4. One comparison calculus.** The checker compares potentials by one rule for polynomials
(`polyCheck`) and separate rules for exponential and logarithmic terms. State one calculus:
terms over atoms `max(0, e)`, `b^max(0,e)`, `lgOf`, a case tree, and at the leaves a Handelman
identity over facts that include the atoms' defining inequalities. The exponential and
logarithmic rules become derived facts about atoms instead of rules of the checker.
Exit: `qLe` has one path; its special cases are lemmas.

Proposal of 2026-12-29 (maxima: checker and Lean done 2026-12-29, all 2,336 stored certificate files with the same
answers, generator done the same day: ten
TPDB bounds lower, two of them without input ranges, none higher, 5 to 9% more CPU; *other functions as atoms*: done
the same day for powers and logarithms, `Fac`, `FnRule`, with products of logarithms and loop terms in the search,
`withLogProducts`; the minimum of certificates not started; from the 36 bounds, 32 of them with input ranges, where an older certificate beats
the graph certificate):
- *Maxima as atoms.* `max(0, e_1, ..., e_k)` in place of `max(0, e)`. A sum of `max(0, e)` with coefficients >= 0 cannot
  equal `max(0, n, m)` (up to an affine term it is the support function of a zonotope; a triangle is none), the exact shape of
  `simple_single_2` and `Fig1b`. Comparison of `w + max_j B_j <= max_i A_i` on a polyhedron `P`: per piece `j`, weights
  `l_i >= 0` of sum 1 and a Farkas proof of `w + B_j <= sum l_i A_i` on `P`; complete over the rationals by Motzkin's
  transposition theorem, and no case split (`max(2x, 2y) >= x + y`: weights 1/2, 1/2). Sums and products of maxima keep
  the case tree.
- *Other functions as atoms with lemmas.* `b^max(0,e)`, logarithms, quotients, array cells: a variable plus instances of
  a fixed list of proved facts. One rule remains: a polynomial inequality from the facts.
- *Minimum of certificates.* If `A` and `B` are potentials for the same refinement and invariants, so is `min(A, B)`; in
  general the least of several accepted bounds holds. "Kept when lower" then keeps both when neither is lower everywhere.
- The searches (2026-12-29, `withMeasures` in `GraphCert.cpp`): a last linear program over the loops' terms and the measures
  of the older certificates (`LoopMeasuresScope`), its objective the number under the ranges: MenloPark 8,013 to 94, `t16`
  812,004 to 410,004, `aaron3` certified; left: `local_alloc`, `Ex3.09`, `SAS2010-rsd`, `Ex3.05` without a certificate.
- What this does not solve: the searches. For `t16`, `AG313`, `rsd`, `local_alloc`, `aaron3`, `Ex3.05` the older
  certificate with potentials already uses terms the graph checker has. The translated older certificates serve as the
  test set: the new search must reach each of them.
Prior work to read first: GUBS (max in interpretations, arXiv 1704.05586), tropical polyhedra (Allamigeon, Gaubert,
Goubault, SAS 2008), the survey of amortised resource analysis (Hoffmann, Jost 2022).

**C5. Tightness witnesses (optional).** A certificate of a lower bound: a family of runs of the
refined graph whose cost approaches the potential (for constant bounds, one run, as the
`ex*_tight` examples already do by hand). It would let the tool report the gap of each bound.

**C6. Paper I, second version.** After A and C1-C3: a short main line (execution as a least
element; the one theorem; exactness; the checker as its executable instance; validation
against the source), everything else in appendices (the structure the author asked for). Not a
new paper. Paper II's figures are regenerated once A5 is done; Paper III's theorems are restated
as instances of C1-C2.

## Order and decisions

Proposed order: A1, A4 (small, makes every later measurement reproducible), B1 (it is the
generic fix behind A1), A2 with B3, A3, A5; then B2, B4, B5; C1-C3 can start in Lean alongside
B, since they change no certificate format; C4 with the retirement of nodes; C6 last.

For the author to decide:
1. whether A5 may retire a node when a few constants are still higher (the bar so far: nothing
   higher anywhere);
2. whether program certificates remain a supported format after A5;
3. C2's scope: time and stack only, or the general ordered structure;
4. whether C3 goes into Paper I as its central result (it changes the paper's framing from
   "bounds as potentials" to "the bound as the optimum of a dual problem").

Risks: B1-B3 each replace searches that many bounds depend on, and past replacements moved
bounds both ways; each lands as a retry first, becomes the default when the regression is
clean, and only then deletes what it replaces. C1 touches every soundness proof; do it as new
modules with the old theorems re-proved from it, so that the build is green at every step.

## The next phase (2026-12-31, author's request: generic, performant, scientifically relevant, of industrial value, then the papers)

Five tracks; phases A to C above say how each step is made, this section the order. The author asked
on 2026-12-31 that the work proceed without waiting for approval at each step (releases, tags, arXiv
and the removal of the older format remain the author's decisions).

1. **Performant: a search that scales** (first: everything else benefits).
   One growing search instead of many (`README.md`, "When to stop", idea 3): the searches that never
   succeed removed or limited, proofs already made remembered, then the product programs grown by the
   terms their dual solution asks for instead of rebuilt. Large functions loop by loop (idea 4): about
   a third of the search time goes to functions that get no certificate. An effort option limited by
   work, not time. The last steps that a clock can stop (a few Z3 calls) limited by work.
   State on 2027-01-02, measured on the TACLeBench, example and TPDB regressions: of 53,300 s of CPU in
   the search for graph certificates, 20,100 s go to 257 function files where no attempt finds one (the
   first attempts only 3,800 s of it), 30,600 s to lowering a bound already found, 2,600 s to the failed
   attempts before a first success (35 files). Loops of at most half the graph are now searched alone
   before each later attempt until a certificate is found (`gLoopsOk`): TPDB `ParseFile` 751 s to 258 s; the
   whole regressions 22,500 s to 21,750 s, and 32,800 s to 29,200 s with input ranges (one run each on a shared
   machine, where the same solver work varies by up to 30%), no certificate lost, no bound higher. It does nothing for functions
   of one loop or whose inner loops all have potentials (`collatz`, `non_linear*`): next.
   After that change, by stage (both regressions, 44,400 s in the attempts): the template searches of Z3 over terms
   it chooses (`free terms`) take 12,500 s and answer in about 3% of their calls, though some functions have no other
   certificate; two free terms alone 6,300 s, 140 answers of 6,044 calls. Work limits alone do not separate them: at
   1 s a call, 19 of 124 attempts whose two-term search answers would lose the answer. Next to try: runs of the graph
   on growing inputs (as `core/TightRun`) before the search; where the cost grows faster than linearly and the inputs
   have no ranges, no linear potential exists and its searches are skipped. At most about 1,500 s (functions bounded
   with products), plus part of the 2,500 s of functions without a bound: the larger costs are elsewhere,
   the products of the attempts that lower a bound (`products: solve`, 7,600 s after a first certificate).
   Questions asked again took 2,655 s: proofs (1.0 of 1.35 million), programs already found without a solution and
   linear searches stopped by the clock in the retry of deep nests are now reused (`gProofs`, `RaySeen::program`,
   `RefitCache::Linear::stopped`), the reused ones charged to the limits by work as before. Set aside: the linear
   searches' comparisons at sample points first, as for products. On the 60 programs with the most fruitless linear
   searches it skipped 476 s of 4,340 s, wrongly never, and cost more: within a bounded range a steep enough line
   always fits.
   Regressions: nothing lost or higher but TPDB `Fig1` with ranges, 57,045 to 66,037 on the loaded machine, the same
   again alone: one Z3 minimization needs 33 to 42 s of the 60 s clock for only 4.4e5 units of its work (to do:
   limited by something that follows its time). About 10% less CPU, judged by the stages that did not change.
   Set aside: longer limits for the comparisons at sample points before a large product program. `minver` had a
   program of 88 s ruled out in 4 s, but over both regressions 2 of 41,000 solves were avoided.
   Kept as it is: the branch and bound for whole coefficients (2,260 s). Without it `ludcmp_test` loses its bound and
   `realshellsort` goes from 8e7 to 8e9; with 50 nodes `UrbanMine` from 2.4e7 to 3.6e7; of nine settings of HiGHS on
   103 of its programs the best with the same answers saves 7%.
   The stall of 1,200 s in `analyse_other` with ranges was `BigLp::solveScaled`, which solves without presolve: with
   it the same program has no solution after 1.8 s. Large programs are now tried with presolve first, briefly, for
   that answer only.
   Regressions after both changes (the untouched stages within a few percent of the baseline): nothing lost or
   higher; CPU 21,751 to 19,756 s and, with ranges, 29,191 to 26,789 s (9%); since the start of this track, 22,522
   and 32,770 s (16% in all).
   Linear solves stopped at 180 s: 17 of 18 had no solution, which the interior point method shows within seconds; it
   is now asked after 20 s. Z3's search for exact fractions (620 s) is needed when the common denominator of HiGHS's
   exact vertex is above 2^32; the program solved again with the coefficients below 1/1000 at 0 often gives a smaller
   one (330 s left).
   Done when: the regression run's CPU falls by a third or more with no certificate lost and no bound higher.
2. **Generic: one engine, one format.**
   Graph certificates for the last three TACLeBench functions and five TPDB programs that need the
   older format, then its removal (author's decision). More of C in the mini-C export (`do` loops with
   updates in the test, calls inside conditional updates, the 7 TACLeBench functions not exported).
   The Rust front-end on graph certificates. Summaries across calls in the parameters (Infer bounds 25
   more TACLeBench functions).
3. **Scientifically relevant.**
   The claim to establish against prior work before it is written: bounds accepted by a verified
   checker and shown reached by a run (`core/TightRun`). Tightness as a measured result (on how many
   functions the bound is reached, against KoAT2 and CoFloCo). The max-plus framing (`README.md`,
   "Tropical foundations"), after reading the prior work. More of the trusted export formalised.
4. **Papers** (after 1 and 2, so that they describe one format and are rewritten once).
   Paper I v2 around the graph theorem: a short main line, one comparison rule, appendices. Paper II
   v2: the generator as a search with a stopping proof, figures run again (CMSIS, TPDB, costs by
   work), tightness. Paper III: what follows from the framing.
5. **Industrial value.**
   Packaging (`README.md`, deferred plan): the checker as a small C library. Incremental use in CI
   (results kept per function, cost differences per pull request). Real targets: the STM32 board, a
   comparison with aiT (a licence request, the author's), CMSIS-DSP beyond 620 of 1,109. The
   qualification kit reviewed by a certification specialist.
