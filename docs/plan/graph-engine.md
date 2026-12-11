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

## Status (2026-12-11, branch `graph-engine`)

Done in Lean, no `sorry`: `Graph` (`graph_sound`, the direction loop as example),
`GraphCore` (`toGraph`, `GraphCert`, `checkGraph`), `GraphSim` (`toGraph_sim`: every `JExecD`
execution, `do` loops with `break`/`continue` included, is a run of the graph), `GraphCheck`
(`checkGraph_annotated`, **`graphValidated_sound`**). Not yet: an accepted certificate as a
Lean example (by `decide`; to be produced by the generator), the checker program's reader,
the JSON schema, the generator, Paper I and Table 1, `CLAUDE.md`'s module table.

## Milestones

1. Lean `Graph`: generic theorem, examples (the direction loop of `speed_pldi09_fig4_5`
   with two copies, a peeled loop, a three-loop amortised nest) by `decide`.
2. Lean `GraphCore`: format, `checkGraph`, `toGraph` and its simulation theorem; the checker
   program reads `crosscheck-graph-certificates`; JSON schema.
3. Generator: option `graph-certificates=FILE`; must-reject mutations.
4. Measure on TPDB and TACLeBench against the current generator; then decide which special
   lowerings and checker nodes to retire.
