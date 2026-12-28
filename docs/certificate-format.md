# Cost certificate format (version 2)

A certificate file is read by `crosscheck-check`
(`formalization/CheckerMain.lean`), which converts it into the Lean type
`Checker.ACmd` and runs the verified function `Checker.check`
(`formalization/ImperativeOptimization/CheckerCore.lean`; soundness:
`Checker.check_sound` in `Checker.lean`, paper `thm:checker-soundness`). The Clang
plugin writes this format with `--opt=certificates=FILE` (tool) or
`-fplugin-arg-crosscheck-certificates=FILE` (plugin).

Version 2 (written by the plugin): one *program certificate* per translation unit, a list
of functions that share one variable table (Lean `FunCert`, checked by `checkProgram`,
soundness `Checker.program_sound`, paper `thm:program-soundness`):

```json
{ "format": "crosscheck-certificates", "version": 2,
  "programs": [
    { "name": "file.cpp", "variables": ["?choice", "?cost", "sum::n", "sum::i", ...],
      "functions": [
        { "name": "sum", "pre": [ <Lin>... ], "bound": {"c": 5, "co": [7]}, "post": [],
          "mods": [3, 4], "body": <node> },
        { "name": "contract hal_read", "pre": [], "bound": 25, "post": [], "mods": [],
          "contract": true } ] } ] }
```

A function may call only the functions before it (no recursion). A function with
`"contract": true` and no body is an **assumed contract**: `crosscheck-check` prints it as
`ASSUMED` and the verdict of the program (`PROGRAM … ACCEPTED (relative to the assumed
contracts)`) holds only if the contracts hold. Every function's body must modify only its
`mods` (checked).

Earlier versions are not read: until the release on Reservoir, the format changes without
keeping compatibility with earlier files. The JSON schema
[`certificate-format.schema.json`](certificate-format.schema.json) describes the current
format; `formalization/test/check_schema.py` checks the sample files and the plugin's
output against it (CI). The schema checks the shape of a file; the checker decides whether
its certificates hold.

`variables` only names the indices for printing (`crosscheck-check --print`). Missing
`sv`/`lv` fields mean the empty list. `test/certificates/count.json` is a complete
example (a single loop, and a loop with a conjunctive test); every program of
`count_rejected.json` (five) must be rejected.

## Contents

The checker's input is the Lean type `ACmd` of
`formalization/ImperativeOptimization/Checker.lean`, with a precondition, a bound and a
postcondition. Everything is integer data:

- **Variables** are numbered `0, 1, 2, …`. The emitter assigns a number to every tracked
  program variable of the function (parameters first) and keeps the table in the
  certificate for readability.
- **`PExp`** `{sv, c}`: the affine expression `Σ sv[i]·xᵢ + c` (dense coefficient list).
- **`Lin`** `{sv, lv, c}`: an affine form over program variables (`sv`) and logical
  variables (`lv`); as a constraint it means `≤ 0`. An assertion is a list of `Lin`.
- **Symbolic bound** (Lean `SB`): a natural number, or `{c, co, q}` meaning
  `c + Σ co[j]·max(0, γⱼ) + Σ a·max(0, γᵢ)·max(0, γⱼ)` over the quadratic terms
  `q = [[a, i, j], ...]` (optional; absent = none), with natural coefficients over the
  logical variables. A function's precondition contains `x_p = γ_p` for its parameters, so
  its bound is a *summary* in its parameters, at most quadratic. Bounds are compared coefficient by coefficient, the quadratic terms of the
  smaller one being a subsequence of those of the larger (`SB.le`, `qsub`: syntactic, so
  the producer writes the expansion the checker computes, `SB.mul`/`crossQ`, which
  includes zero coefficients).
- **Farkas certificate** `(mu, lam)`: `mu ≥ 1` and one multiplier per premise, in the
  order of the premise list, such that `mu·goal − Σ lam[i]·premise[i]` is a constant
  `≤ mu − 1` (since 2026-12-01; `≤ 0` before): the variables are integers, so `mu·goal < mu`
  gives `goal ≤ 0`, one Chvátal–Gomory rounding (Lean `entails1_sound`). Z3 gives rational
  multipliers with a constant `< 1`: multiply by the common denominator. Binary loop
  certificates use the same test.
- **Nodes** (`ACmd`):

| Node | Fields | Accepted when |
|---|---|---|
| `skip` | – | `P = Q`, `B = 0` |
| `assign w x a` | weight, variable, `PExp` | `P = Q[a/x]` (syntactically, constraint by constraint), `B = w` |
| `havoc w x` | weight, variable | `P = Q`, `x` does not occur in `Q`, `B = w` |
| `havocC w x cs` | weight, variable, constraints `cs` (each `g ≤ 0`, program variables only) | `x` does not occur in `P`; `Q = P ++ cs`; `B ≥ w` (an unknown value of which the constraints hold) |
| `assume w cs` | weight, constraints `cs` (each `g ≤ 0`, program variables only) | `Q = P ++ cs`; `B ≥ w`. The state is kept; an execution in which a constraint fails is blocked (a trusted assumption of the source: the bound holds for the executions that satisfy it) |
| `seq c₁ mid B₁ B₂ c₂` | intermediate assertion, two bounds | both parts accepted, `B = B₁ + B₂` |
| `ite w g B₁ B₂ c₁ c₂` | test `g ≤ 0`, two bounds | `c₁` accepted from `g ≤ 0 :: P`, `c₂` from `1 − g ≤ 0 :: P`, `B = w + max B₁ B₂` |
| `iteEq w g sgn sgnCert B₁ B₂ c₁ c₂` | test `g = 0` (2026-12-01): the meaning of `if (g ≤ 0) { if (0 ≤ g) c₁ else c₂ } else c₂` (inner test of weight 0), with `c₂` written once; JSON `sgn` (`true`/`false`) and `sgnCert` optional | `c₁` accepted from `−g ≤ 0 :: g ≤ 0 :: P`; `c₂` from `P`, or from `1 − g ≤ 0 :: P` when `sgn = true` and `sgnCert` proves `g ≥ 0` from `P`, or from `g + 1 ≤ 0 :: P` when `sgn = false` and it proves `g ≤ 0` (`eqElse`, `eqSignOk`); `B = w + max B₁ B₂`. Mini-C's `lowerCond` emits it for `x ≤ y ∧ x ≥ y`, the exporter's `x == y` (`MCond.eqTest`, `lowerCond_and_toCmd`); example `eqCert_checks` |
| `while w g inv pot d k kl j posCert Wb body` | invariant, potential `pot/d`, entry bound `K = k + Σ kl[i]·γᵢ` (`kl` optional), logical variable `j`, certificate of `pot ≥ d`, body bound | `d ≥ 1`; `P = (pot − K ≤ 0) :: inv`; `Q = (1 − g ≤ 0) :: inv`; `γⱼ` not in `inv`; `posCert` proves `d − pot ≤ 0` from `g :: inv`; body accepted from `(pot − γⱼ ≤ 0) :: g :: inv` to `(pot + d − γⱼ ≤ 0) :: inv` with bound `Wb`; then (`loopOk`) either `γⱼ` not in `Wb` and: `kl = 0` and `B ≥ ⌊k/d⌋·(w + Wb) + w`, or `Wb` constant (no quadratic term), `B.c ≥ w`, `(w+Wb)·k ≤ d·(B.c − w)` and `(w+Wb)·kl ≤ d·B.co`, or, **a product**, `d = 1`, `Wb` linear and `B ≥ (w + Wb)·⟨max(0,k), kl⟩ + w` (`SB.mul`; a nest of two loops over parameters) (`loopBoundOk`; `γⱼ` in no linear or quadratic term of `Wb`, `qfree`); or, **amortised** (`triOk`, soundness `triloop_sound`, paper `prop:amortised-loop`): `kl = 0`, `Wb = a + c·max(0, γⱼ)` with no other logical variable, and `2·B.c ≥ 2((N+1)w + N·a) + c·(2Nk − dN(N−1))`, `N = ⌊k/d⌋` (`triBound2`) |
| `whileAnd w gs inv pot d k j posCert Wb body` | as `while`, with a list of tests `gs` (the loop runs while every `g ≤ 0`) | as `while` with `g :: inv` replaced by `gs ++ inv` (each `g` as the constraint `g ≤ 0`), except `Q = inv`: the negation of a conjunction is not an assertion |
| `whileGeo up w gs inv pot a c k j cert Wb body` | tests `gs`, invariant, potential `pot`, factor `a`, step `c`, constant `k`, logical variable `j`, a certificate, constant body bound: **a potential that shrinks or grows by a factor** (2026-12-06; replaces `whileLog` and `whileGrow`) | `a ≥ 1`, and `a ≥ 2` or `c ≥ 1`; `Q = (1 − g ≤ 0) :: inv` if `gs = [g]`, else `inv`; `γⱼ` not in `inv`; `Wb` constant. Shrinking (`up` false): `P = (pot − k ≤ 0) :: inv`; `cert` proves `1 − pot ≤ 0` from `gs ++ inv`; body accepted from `(pot − γⱼ ≤ 0) :: gs ++ inv` to `(a·pot + c − γⱼ ≤ 0) :: inv`; `B ≥ downIters(a, c, k)·(w + Wb) + w`, `downIters` the number of steps of `v ↦ ⌊(v − c)/a⌋` from `k` until `v ≤ 0`. Growing (`up` true): `P = (1 − pot ≤ 0) :: inv`; `cert` proves `pot − k ≤ 0` from `gs ++ inv` (`k` is the limit); body accepted from `(γⱼ − pot ≤ 0) :: (1 − pot ≤ 0) :: gs ++ inv` to `(a·γⱼ + c − pot ≤ 0) :: inv`; `B ≥ upIters(a, c, k)·(w + Wb) + w`, the steps of `v ↦ a·v + c` from `1` while `v ≤ k`. Lean `geoDown_sound`, `geoUp_sound` |
| `whileUp w gs inv pot d k j posCert Wb body` | as `whileAnd` without `kl` (constant entry bound `k`): **amortised with increasing cost** (an inner loop from `0` to the outer counter) | `d ≥ 1`; `P = (pot − k ≤ 0) :: inv`; `Q` as `whileGeo`; `γⱼ` not in `inv`; `posCert` proves `d − pot ≤ 0` from `gs ++ inv`; body accepted from `(k − pot − γⱼ ≤ 0) :: (pot + γⱼ − k ≤ 0) :: gs ++ inv` (`upLo`, `upHi`: `γⱼ = k − pot`, what the potential has lost) to `(pot + γⱼ − k + d ≤ 0) :: inv`; `Wb = a + c·max(0, γⱼ)` with no other logical variable; `2·B.c ≥ 2((N+1)w + N·a) + c·(2Nk − dN(N+1))`, `N = ⌊k/d⌋` (`upOk`, `upBound2`; soundness `uploop_sound`, paper `prop:amortised-loop`(2)) |
| `whileP w test inv cases d k kl j entryInv E exitCerts shape Wb body` | `while (test) body`, **a loop with cases** (2026-12-06; replaces `whileNe`, `whileNeD`, `whileOr`, `whileCase`): the test is a disjunction of conjunctions of atoms `g ≤ 0` (`le`) and `a ≠ 0` (`ne`); the body starts with a tree of `ite` nodes of weight 0 (its shape `shape`) that picks a case, each case (a leaf) a `weaken` node around its own copy of the body | `entryInv` proves `inv` from `P`; `Q = E ++ inv`, each fact of `E` proved from `inv` and each way the test can fail (`failNegs`: one failing atom per conjunction; `a ≠ 0` fails as `a ≤ 0` and `a ≥ 0`), one list of certificates per fact (`exitCerts`); per case (`cases`, one per leaf, from the left): its potential `pot`, the facts `F` it is given by the test (one list of certificates per fact in `fCerts`, one certificate per linear alternative of the test, `testLins`: `a ≠ 0` gives `a ≥ 1` or `a ≤ −1`), `posCert` (`pot ≥ d` from `F`, the path of tests to the leaf, `inv`), `entry` (`pot ≤ k + Σ kl γ` from the path and `P`), its body checked from `ghost(pot, 0) :: F ++ path ++ inv` with a bound at most `Wb`, ending in one or more *ends* (`checkEnd`, 2026-12-06): the leaf is a `weaken` node, or a `seq` whose last part has ends, or an `ite` whose two branches have ends; each end is a `weaken` node whose `postCerts` prove, from its own postcondition `Q′`, first `inv`, then for every case `c′` (from the left) `ghost(pot of c′, d)` from the path of `c′` and `Q′`, so that the decrease is proved on each path of the end of the body, not after a join; a test `a || b` is a test of two conjunctions (example `walk` in `clang-plugin/tests/certificates/cases.cpp`); every certificate of a fact, an entry or a transition may instead prove `1 ≤ 0` (`entailsOrNone`: the situation cannot occur); the bound forms of `loopBoundOk`. The cases form a partition (the tree of tests), so no proof that they cover the states is needed. Lean `check_sound_cases` (through `loopV_sound`), examples `neCert_exec`, `gcdCert_sound`, `orCert_sound`, `caseCert_sound` |
| `call w f inst preCerts ubs ubCerts` | callee index `f` (an earlier function), expressions `inst[j]` for the callee's `γⱼ`, certificates of its precondition, symbolic bounds `ubs[j]` of `inst[j]` in the caller's `γ` with their certificates | `preCerts` prove the callee's `pre` with `γⱼ := inst[j]` from `P`; `ubCerts` prove `inst[j] ≤ ubs[j]`; `len(callee.co) ≤ len(ubs) ≤ len(inst)`, every `ubs[j]` linear and every index of `callee.q` below `len(ubs)`; `B ≥ w + callee.c + Σ callee.co[j]·ubs[j] + Σ a·ubs[i]·ubs[j]` over `callee.q` (`callBound`, `SB.qcomb`); `Q` = the constraints of `P` that do not mention the callee's `mods` |
| `weaken P' preCerts B' Q' postCerts c` | inner triple and certificates | `P ⊢ P'` and `Q' ⊢ Q` constraint by constraint, `B' ≤ B`, `c` accepted for the inner triple |
| `dead cert c` | certificate | `P ⊢ 1 ≤ 0` |

Syntactic equalities (`P = …`) are exact list equalities: the emitter must produce the
vectors the checker computes (e.g. for `assign`, apply the same substitution as
`Lin.subst`), or wrap the node in a `weaken`. `countCert` in `Checker.lean` is a complete
worked example; use it as the first test.

JSON field names: `skip`; `assign {w, x, a}`; `havoc {w, x}`; `seq {c1, mid, B1, B2, c2}`;
`havocC {w, x, cs}`; `assume {w, cs}`; `ite {w, g, B1, B2, c1, c2}`; `while {w, g, inv, pot, d, k, j, posCert, Wb, body}`;
`whileAnd {w, gs, inv, pot, d, k, j, posCert, Wb, body}` (both with an optional `kl`);
`whileGeo {up, w, gs, inv, pot, a, c, k, j, cert, Wb, body}`;
`whileUp {w, gs, inv, pot, d, k, j, posCert, Wb, body}`;
`whileP {w, test, inv, cases, d, k, kl, j, entryInv, E, exitCerts, shape, Wb, body}` (`kl`
optional; `test` a list of lists of atoms `{"le": PExp}` or `{"ne": PExp}`; each case
`{pot, F, fCerts, posCert, entry, trans}`; `shape` is `"leaf"` or `{"split": [shape, shape]}`);
`call {w, f, inst, preCerts, ubs, ubCerts}`; bounds `B1`, `B2`, `Wb`, `B`, `bound`, `ubs[j]` are
symbolic bounds;
`weaken {P, preCerts, B, Q, postCerts, c}`; `dead {cert, c}`; a Farkas certificate is
`{mu, lam}`; `PExp` is `{sv, c}`; `Lin` is `{sv, lv, c}`.


## Mini-C sources (validation against the source)

With `--opt=minic` (and `--opt=certificates=FILE`), each function of a version-2 file may
also carry `"source"`: the C function as a **mini-C** program (Lean `MiniC.MStmt`,
`formalization/ImperativeOptimization/MiniCCore.lean`), written by
`clang-plugin/src/analysis/MiniC.cpp` from the C syntax alone, not from the certificate.
`crosscheck-check` then runs the verified `MiniC.validate`: it lowers the source
(`MiniC.lower`, the definition of mini-C's meaning) and compares it with the
certificate's program after removing annotations, `weaken` and `dead` nodes (keeping the
code they contain), `skip` and the nesting of sequences (`MiniC.nf`). The comparison
(`MiniC.vmatch`) is equality, except that a call of the source (`call 0 f`) may appear in
the certificate as the normal form of the body of function `f` of the same file, its
statements in the place of the call in the sequence: a callee certified again in its
calling context (inlined), which the generator does when the callee's summary is a
constant above its bound in that context; it then uses the callee's own variables, so that
the inlined code is the callee's certified body (`MiniC.vmatch_equiv`: a call of weight 0
has the executions of the callee's body). It prints

```
VALIDATED f: the certificate's program is the lowering of its source
VALIDATED f: the certificate's program is the lowering of its source (with calls inlined)
NOT VALIDATED f: the certificate's program is not the lowering of its source
```

(exit status 1 for `NOT VALIDATED`; `--print` then shows both normal forms). A validated
certificate bounds the cost of the source program (theorem `MiniC.validated_sound`,
paper `thm:validated`): the certificate generator is not trusted, the exporter and the
cost model are. When a function is outside the exporter's fragment, `"source_refused"`
gives the reason (the checker ignores it).

```
stmt  ::= {"s":"skip"} | {"s":"assign","w":W,"x":X,"e":exp} | {"s":"cost","w":W}
        | {"s":"div","w":W,"x":X,"op":"div"|"rem"|"and","y":exp,"c":C[,"old":T]}
        | {"s":"assignU","w":W,"x":X,"hi":H,"e":exp}
        | {"s":"call","f":F,"args":[{"x":X,"e":exp[,"hi":H]}...]}
        | {"s":"seq","ss":[stmt...]} | {"s":"if","w":W,"c":cond,"a":stmt,"b":stmt}
        | {"s":"while","w":W,"cs":[cond...],"body":stmt}
        | {"s":"for","init":stmt,"w":W,"cs":[cond...],"inc":stmt,"body":stmt}
exp   ::= {"e":"var","x":X} | {"e":"lit","k":K} | {"e":"add"|"sub"|"mul","a":exp,"b":exp}
        | {"e":"neg","a":exp} | {"e":"other"}
cond  ::= {"c":"cmp","op":"<"|"<="|">"|">=","a":exp,"b":exp} | {"c":"not","a":cond}
        | {"c":"and","a":cond,"b":cond} | {"c":"or","a":cond,"b":cond} | {"c":"other"}
```

The test of a conditional is a Boolean formula: the exporter writes `a && b` as `and`,
`a || b` as `or`, `!e` as `not` of the formula of `e`, and `a == b` as the `and` of `a <= b`
and `a >= b`. One function lowers it (Lean `lowerCond`, the jumping code of compilers):
`and a b` tests `a`, then `b` if `a` holds (`if (g1) { if (g2) A else B } else B`), `or a b`
tests `a`, then `b` if `a` fails (`if (g1) A else { if (g2) A else B }`), `not c` exchanges the
branches unless it is a negated comparison (one guard), a comparison of affine values is one
test, and any other test is a choice of the unknown variable followed by `if (x_c <= 0)`, at the
place where it is tested (`condLeaf`). The first test has the weight of the whole test, the
others weight 0. Its meaning in mini-C with jumps (`CondStep`) is C's evaluation, from left to
right with short circuit; `lowerCond_exec` proves that the nested tests run the branch it
selects. In a loop test, `and` is outside the fragment (loop tests are lists of conjuncts
already).

`div` is `x = y op c` for a constant `c` (a right shift by `k` is written as `div` by
`2^k`): `x` receives an unknown value constrained by the facts of Lean `divFacts` (for
`y >= 0`: `c*x <= y <= c*x + c - 1`, or `0 <= x <= c - 1` and `x <= y`, or `0 <= x <= c`
and `x <= y`; for a negative `y` nothing, except `0 <= x <= c` for a mask). When `y`
mentions `x`, `old` names a scratch variable that first receives `y`; the exporter takes
it from the certificate's variables after checking that it is not a variable of the
source.

`assignU` is a store into an unsigned variable (`unsigned int` or wider) whose largest
value is `hi`: `x` receives the value of `e`, computed over the integers, if it lies in
`[0, hi]`, and an unknown value otherwise (where C wraps). `hi` is `2^width - 1`, and
`2^62` for 64-bit variables.

`call` is a call of function number `F` of the same program: each listed argument is
stored into the variable `X` of the callee's parameter (an unsigned store when `hi` is
given), at no cost, then the callee's program runs. Only the callee's tracked integer
parameters are listed; the value of the call is unknown to the caller. The cost of
evaluating the call belongs to the statement that follows.

`w` are the weights of the cost model; `x` index the program's `variables`; `other` is an
unknown value (an unknown test, in a conditional, is a nondeterministic choice; in a loop
test it is outside the fragment). With `minic`, a `dead` node of the certificate
contains the code that is not reached (loops in it get the potential 0: nothing inside a
dead node is checked). `test/certificates/minic.json` validates; no source of
`minic_rejected.json` (four variations of the program) does.

What the exporter does (`MiniC.cpp`): tracked variables (those of the certificate) are
read as variables, every other read is `other`; assignments to them are `assign`, every
other statement is `cost`; signed `+`, `-`, `*`, unary `-` and value-preserving
conversions are exact (signed overflow is undefined behaviour, assumed absent);
compound `+=`/`-=` and `++`/`--` are exact only when converting the result back to the
variable's type preserves values. `return` ends the function: outside loops, the rest
of the body moves into the branches of a conditional that contains one. Quotients,
shifts, remainders and masks by a constant are `div` statements, stores into
`unsigned int` or wider variables are `assignU`, calls of functions with an entry in the
file are `call` (see the grammar above).

**Jumps, `switch` and `do` loops (`"jsource"`).** Since 2026-11-16 the exporter writes
every function as `"jsource": {"ret": r, "body": J}`, a statement of mini-C with jumps
(Lean `MiniC.JStmt`, `MiniCJumpCore.lean`):

    J ::= {"j":"basic","s":S} | {"j":"seq","js":[J...]} | {"j":"if","w","c","a":J,"b":J}
        | {"j":"loop","w","cs":[C...],"body":J,"inc":S?,"fb":n?,"fc":n?}
        | {"j":"do","w","cs":[C...],"body":J,"fb":n?,"fc":n?}
        | {"j":"break","w"} | {"j":"continue","w"} | {"j":"return","s":S}
        | {"j":"switch","w","sc":n,"groups":[J...]}

with `S` and `C` the mini-C statements and tests above. `fb`, `fc`, `sc` and `r` are the
certificate's ghost variables, found by name (`?break<d>`, `?continue<d>` for a loop at
nesting depth `d`; `?case<s>` for a `switch` at `switch` depth `s`; `?return`; `r` is an
unused index when there is none). The checker eliminates the jumps itself
(`MiniC.elim`): a jump stores 1 into its flag, loops test their exit flags, what follows a
jump moves into the branches that do not jump, the statements after a construct that may
set the return or continue flag run under `if (flag <= 0)`, each `switch` group runs
under `?case<s> := ?; if (?case<s> <= 0)`, and a `do` loop without own `break`/`continue`
is its body followed by the loop. It then validates as for `"source"` (`MiniC.validateJ`),
refusing ghost variables named by the source or not fresh along a nesting path, and
checks that no earlier function body reads or writes them (`MiniC.quietCmd`). Theorem
`MiniC.validatedJ_sound`: the bound holds for every execution prefix of the source in
its direct meaning (`MiniC.JExecD`). The rewriting is no longer trusted.

**`switch`.** Mini-C has no such statement and the tested value is not compared with
the labels: a `switch` is the cost of its test followed by each case group (the
statements from one label to the next) under an unknown test of weight 0, `if (other)
group`. Every execution of the C statement is one of these (the groups from the label
entered up to a `break`); the description has more of them, so it is an
over-approximation, like every unknown test. A `break` ends its group (weight: a
branch); `return` and `continue` use the flags above, and what follows a `switch` that
contains one of them runs under a test of the flag. Labels inside nested statements are
refused.

Calls in a test run before it when C always runs them; in `if (a && f()) s` without an
else branch, `a` without calls, they run only when `a` holds: `if (a) { f(); if (?) s }`
(`minic::guardedCalls`, which the generator follows too).

Also written as C runs them (2026-12-04): a label that no `goto` names, as the statement it
labels (`minic::inertLabel`); `a = b = e`, `a = ++b`, `a = --b` between two variables of the
same signed type, as the inner store followed by `a = b` (`minic::chainedStore`); and
`if (v++ > e)` (any comparison, `v` not on the other side), as `v = v + 1; if (v - 1 > e)`
(the value that C compares).

**Assumptions.** `CROSSCHECK_ASSUME(c)` is the statement `{"s": "assume", "cs": [...]}` (Lean
`MStmt.assume`, 2026-12-25): it costs nothing, and the executions in which one of the comparisons
`cs` fails stop there. The checker prints each one as `ASSUMED  condition in F (CROSSCHECK_ASSUME):
...` and the bounds of the function as `relative to the assumed conditions`: a validated bound says
nothing about executions that break them. The condition must be a conjunction of affine comparisons
(an equality is written as two); any other is a refusal, never dropped.

Refused (no source, reason in `source_refused`): `CROSSCHECK_LOOP_BOUND`; other calls that a test may skip (behind
`||`, `?:`, a second `&&`, or `&&` with an else branch), indirect calls, calls
of functions without an entry; `goto` and the labels it names; `do` loops whose body
has a `break` or `continue` of its own; other assignments inside expressions; tracked variables that are global, static, volatile, of a narrow unsigned
type, or whose address is taken; divisions and shifts outside the modelled forms; reads
of constant tables.

## Certificates with potentials (`"format": "crosscheck-potential-certificates"`)

Version 2 (2026-12-05; version 1 had separate multipliers and products, now polynomial terms;
Lean `PotCheckerCore.PCmd`, `checkPot`, theorem `checkPot_sound`, Paper I `thm:pot-checker`).
A certificate proves a triple with potentials `{pre; A} c {post; B}`: every execution of `c`
from `pre`, terminated or not, costs at most the value of `A`, and one that terminates ends in
`post` with its cost plus the value of `B` at most that of `A`. A potential left by a command
pays for what follows: this bounds nests whose inner loop consumes what the enclosing loop
provides, where the product of the iteration counts is a looser bound.

```json
{"format": "crosscheck-potential-certificates", "version": 2, "certificates": [
  {"function": "nest", "variables": ["a", "b"],
   "pre": [Lin, ...], "potential": Pot, "post": [Lin, ...], "potential_after": Pot,
   "program": PNode}]}
```

**Potentials.** A potential is `{"k": n, "es": [Lin, ...], "ex": [...], "po": [...]}` (`ex` and
`po` optional), of value `k + sum of max(0, e)`, plus its exponential and polynomial terms:

- `"po": [{"q": n, "fs": [Lin, ...]}, ...]`: terms `q * max(0, f1) * max(0, f2) * ...`
  (Lean `QPot.po`). A bound that is a product of inputs uses them, for example
  `max(0, γ0) * max(0, i)` for an outer loop over `i` whose turns each pay `γ0`.
- `"ex": [{"b": base, "e": Lin, "p": {"k", "es"}}, ...]`: terms `b^max(0, e) * p` (Lean
  `ExpTerm`, Paper I `prop:pot-exp`).
- `"lg": [{"q": n, "e": Lin, "d": Lin, "base": r}, ...]`: terms `q * floor(log_r floor(max(0, e) /
  max(1, d)))` (Lean `LgTerm`, `QPot.lg`, Paper I `prop:pot-log` for base 2; `d` optional, `1` by default:
  the logarithm of `e`; `base` optional, `2` by default, at least 2: 10 for `n = n / 10`). The plugin writes them for a function that calls itself on half of its argument (`bits`
  in `clang-plugin/tests/certificates/recursion.cpp`: `3 + 6 log2(2 n)`), for loops that divide a
  variable by a constant, and, with a denominator, for loops that multiply one up to a limit
  (`doubling` in `clang-plugin/tests/certificates/logarithmic.cpp`: `log2((2n - 2) / len)`).

**Comparisons.** Each node proves `w + B <= A` under the current assertion (Lean `qLe`) in one
of two ways (since 2026-12-06; before, potentials without products had a third form, one
Farkas certificate per sublist of the terms, Lean `potLe`):

1. `{"poly": tree}` (Lean `polyCheck`, Paper I `prop:pot-poly`), for potentials without `ex`:
   the whole potentials as polynomials. `tree` is one of
   - `{"split": {"e": Lin, "pos": tree, "neg": tree}}`: the cases `e >= 0` and `e <= 0`;
   - `{"fix": {"e": Lin, "s": 1 or 0, "c": cert, "t": tree}}`: `cert` proves `e >= 0` (`s = 1`)
     or `-e >= 0` (`s = 0`) from the facts of the case, which then continues as `t`;
   - `{"leaf": cert}`: `cert` proves `A - w - B >= 0`;
   - `{"dead": cert}`: `cert` proves `-1 >= 0`, so the case cannot happen.

   A `cert` is `{"n": n, "r": r, "cs": [{"c": c, "f": [indices]}, ...]}` (`r` optional, `0`)
   with `n >= 1` and `0 <= r < n`, and says `n * f + r = sum c * (product of the facts at the
   indices)` as polynomials. The facts of a case are, in order: `-p` for each premise `p <= 0`,
   the signs decided so far (most recent first; `e` or `-e`), then for each factor `a` of `A`, in
   order, `t >= 0` and `t - a >= 0`, where `t` stands for `max(0, a)`. A factor of `B` must have
   its sign decided (`split` or `fix`) where a leaf uses it.
2. `{"base": tree, "ex": [...]}` (Paper I `prop:pot-exp`), for potentials with exponential
   terms and no `po` in `B` (`po` terms of `A` are left out: they are at least `0`): one entry
   per position of the exponential terms (a missing term is `0`), each either
   `{"cmp": {"step": bool, "e": f, "one": f, "p": tree}}` (same base `b >= 1`;
   `e_B <= e_A`, or with `step` `e_B <= e_A - 1` and `e_A >= 1`; `p_B <= p_A`, or
   `p_B <= b p_A` after a step) or `{"split": {"a": bool, "b": null | {"E": n, "f": f}}}`
   (`A`'s term counts as its `p` in `A`'s base if `a`; `B`'s term counts as `b^E p_B` in `B`'s
   base when `e_B <= E`, or `p_B` must be `0`); `base` then compares the linear parts with
   what the exponential terms give them. Both `p` and `base` are trees as in form 1, for
   potentials `k + sum max(0, e)` (Lean `potLeT`).

With logarithmic terms, either form has a field `"lg": [...]` (Lean `QCert.lg`, `lgLe`): one entry
per logarithmic term `q' log2(x / d)` of `B` (written here for base 2; with
another base `r`, the powers below are of `r`), compared with the term `q log2(y / d')` of `A`, of the same base, at the
same position (a missing term is `0`), each inequality a Farkas certificate `f` under the
assertion: `{"up": f, "k": k}` (`x <= 2^k y`, `q' <= q`, and `d' <= d` by an optional `"d": f`,
without which `d` and `d'` must have the same value everywhere; costs `k q'`, added to `B`'s
constant), `{"down": [f1, f2], "k": k}` (`2^(k-b) x <= y` and `2^k <= y`, `q' <= q`; optional
`"b"` (default `0`, at most `k`) with `"d": [f3, f4]`, `2^b d' <= d` and `2^b <= d`, without which
`b` must be `0` and `d`, `d'` have the same value; `"y": f5`, `2^k d' <= y`, needed unless `d'` is
`1`; frees `k q'`, added to `A`'s constant) or `{"bound": f, "m": m}` (`x <= 2^(m+1) - 1`: the
logarithm is at most `m`; costs `m q'`, added to `B`'s constant), with `k`, `m`, `b` at most 256. The rest of the potentials is then
compared as above, without their logarithmic terms (Lean `qLe`, `qLe0`).

| Node | Fields | Accepted when (`checkPot P A c Q B`) |
|---|---|---|
| `skip` | `cert` | `P = Q`; `cert`: `0 + B <= A` under `P` |
| `assign` | `w`, `x`, `a` (PExp), `cert` | `P` is `Q` with `a` for `x`; `cert`: `w + B[a/x] <= A` under `P` |
| `havoc` | `w`, `x`, `cert` | `P = Q`, no `x` in `Q` nor in `B`; `cert`: `w + B <= A` under `P` |
| `seq` | `c1`, `mid`, `midPot`, `c2` | `{P; A} c1 {mid; midPot}` and `{mid; midPot} c2 {Q; B}` |
| `ite` | `w`, `g`, `A1`, `A2`, `cert1`, `cert2`, `c1`, `c2` | `{g <= 0, P; A1} c1 {Q; B}`, `{1 - g <= 0, P; A2} c2 {Q; B}`; `cert1`: `w + A1 <= A` under `g <= 0, P`; `cert2`: `w + A2 <= A` under `1 - g <= 0, P` |
| `while` | `w`, `g`, `Ab`, `certTest`, `certExit`, `body` | `P` is the invariant and `A` its potential; `Q = 1 - g <= 0, P`; `{g <= 0, P; Ab} body {P; A}`; `certTest`: `w + Ab <= A` under `g <= 0, P`; `certExit`: `w + B <= A` under `1 - g <= 0, P` |
| `havocC` | `w`, `x`, `cs` (PExps), `cert` | `Q = P ++ cs`; no `x` in `P` nor in `A`; `cert`: `w + B <= A` under `Q` |
| `assume` | `w`, `cs`, `cert` | `Q = P ++ cs`; `cert`: `w + B <= A` under `Q` |
| `whileAnd` | `w`, `gs` (PExps), `Ab`, `certTest`, `certsExit`, `body` | as `while` with the conjunction `gs` for `g <= 0`; `Q = P`; `certsExit`: one comparison per test, under its negation and `P` |
| `iteEq` | `w`, `g`, `sgn`, `sgnCert` (optional), `A1`, `A2`, `cert1`, `cert2`, `c1`, `c2` | `if (g = 0) c1 else c2`: as `ite`, with `-g <= 0, g <= 0` for `c1`; for `c2`, the sign of `g` if `sgn` is given (`sgnCert` proves `g >= 0` or `g <= 0` under `P`), as in ordinary certificates |
| `call` | `w`, `f`, `inst` (PExps, optional), `preCerts` (Farkas, optional), `cert` | entry `f` of the certificate's `contracts` (`[{"name", "pre" (optional), "bound", "mods" (optional)} or null, ...]`, `bound` a symbolic bound in the callee's logical variables) is the callee's summary; `preCerts` prove its `pre` with `inst` for its logical variables, under `P`; `Q` = the constraints of `P` that mention no variable of `mods`; `B` mentions no variable of `mods`; `cert`: `w + B + bound(inst) <= A` under `P`, the bound at the arguments as polynomial terms `co[j]·max(0, inst[j])` and `a·max(0, inst[i])·max(0, inst[j])` (Lean `PCmd.call`, `QPot.addCall`; `ContractsOk`: each callee meets its summary, `FunSpec`) |
| `dead` | `cert` (Farkas), `c` | `cert`: `1 <= 0` under `P` |
| `weaken` | `pre`, `pot`, `post`, `potAfter`, `certsPre`, `certPot`, `certsPost`, `certPotAfter`, `c` | `certsPre`: `P` gives each constraint of `pre`; `certPot`: `pot <= A` under `P`; `{pre; pot} c {post; potAfter}`; `certsPost`: `post` gives `Q`; `certPotAfter`: `B <= potAfter` under `post` |

**A number** (optional, 2026-12-04): `"numeric": {"bound": N, "cert": comparison}` claims that
the precondition bounds the potential at the entry by `N`: the comparison proves `0 + A <= N`
under `pre` (`qLe pre 0 A N`). Every execution from `pre` then costs at most `N` (Lean
`checkPot_num_le`, example `nestNum_checks`). The plugin computes `N` term by term, each factor
`max(0, e)` by the largest value of `e` under `pre`; none if a term has no largest value (an
input without a range).

**A divisor** (optional, 2026-12-07): `"scale": d` with `d >= 1`. The checker multiplies every
cost of the program by `d` (`PCmd.scaleW`), and the bound of every contract
(`FunCert.scaleB`), and checks the certificate on that program. The certificate then proves `d * cost <= A`, so every execution
costs at most `A / d` (Lean `MiniC.scaledValidated_sound`). With a number, the comparison proves
`A <= d * N` instead (`scaled_num_le`). The validation against the source uses the program as
written (costs not multiplied). Why: a potential has whole-number coefficients, but the tight
bound of a triangular nest has halves (`x (x + 1) / 2`); with `d = 2` the potential is `x (x + 1)`.
The plugin writes it when its search for polynomial potentials finds fractions.

**Recursive functions** (optional, 2026-12-07): a function that calls itself, or a group of
functions that call each other. The field is
`"recursive": {"group": [{"index": i, "rank": Lin}, ...], "index": i, "rank": Lin,
"bound_cert": cert, "post_certs": [...]}`:

- `group`: the functions of the group, by their number in `contracts`, each with its *rank*, a
  number computed from its logical variables (its parameters' values at the entry), for example
  `n` in `fac(n)`. `index` and `rank`: this function's own.
- Each function of the group lists its own summary in `contracts` (precondition, bound, the
  variables it may change), and every certificate of the group lists the same contracts.
- At every call of a function of the group, `preCerts` proves, after the callee's
  precondition, that the caller's rank is at least 1 and that the callee's rank at the
  arguments is at most the caller's rank minus 1 (Lean `rankGoals`).
- `bound_cert` proves that the potential at the entry is at most the summary's bound
  (`qLe pre 0 potential (sbPot bound)`). `post_certs` prove the summary's postcondition (the
  plugin writes summaries without one, so the list is empty).

The checker checks the certificates of the file that have the same `group` and the same
`contracts` together (Lean `recGroupOk`): every function of the group needs one. It prints the
group's summaries as `SUMMARY` (checked, not assumed) and `ACCEPTED f: potential A (recursive
group of k function(s))`. Accepted, every function meets its summary: every execution from its
precondition costs at most its bound (Lean `recGroupOk_sound`, with the source
`MiniC.recValidated_sound`). With a number, the number bounds the summary's bound. No divisor
in a recursive certificate.

In the source, a call that may run the calling function again is wrapped in a frame:
`{"s": "frame", "xs": [...], "body": call}`. A frame runs its body, then puts the variables
`xs` (the caller's locals, in increasing order) back to their values before it. This is what C
does: each run of a function has its own locals, while mini-C has one variable per local for
all runs. The exporter refuses such a call in a function with `break`, `continue`, `switch` or
a `return` inside a loop, and when an argument reads a parameter that an earlier argument has
just overwritten (the arguments are stored one after the other).

In the certificate, the matching node is
`{"node": "frame", "xs", "post", "pot", "potAfter", "kept", "cert", "c"}` (Lean `PCmd.frame`):

- `c` is checked from the potential `pot` to the facts `post` and the potential `potAfter`;
- `potAfter` must not mention `xs`, and `kept` mentions only `xs` (no exponential term);
- after the frame, the facts are those of `post` that do not mention `xs`, then the facts known
  before that mention only `xs` (Lean `frameOf`, `keptOf`, in this order);
- the potential after the frame is `potAfter` followed by `kept` (Lean `QPot.add`), and `cert`
  proves that the potential before is at least `pot` plus `kept`.

`kept` is paid before the call and still there after it, since its variables are put back.
The plugin writes these
certificates for functions that call themselves and for groups of functions that call each
other (option `pot-certificates`, with `minic`). The group is found from the code: the functions
that can each lead to a call of the other. All its functions are written together, once each is
analysed. The rank of each function is one of its parameters if that works, else found by a
linear program (smallest whole numbers, checked again exactly). The bounds are searched
together, each kept above its potential, then lowered as far as the checker still accepts them.
Example: `clang-plugin/tests/certificates/recursion.cpp`, checked with must-be-rejected
mutations in `check_certificates.sh`.

A summary (an entry of `contracts`) may have a field `"defs"`: logical variables defined from the
others (Lean `FunCert.defs`). With `k` arguments, the logical variable numbered `k + i` is `defs[i]`
at the arguments; the checker computes it at each call (Lean `instX`), so the certificate does not
give it. The plugin gives a function of a recursive group with two or three parameters the
differences of its parameters (`hi - lo`), with their facts in its precondition, and writes its
bound in the difference that is its rank (`rangeDown` in `recursion.cpp`: `6 + 8 (hi - lo) +
8 (hi - lo)^2`). A function that calls itself on both parts of its range (`rangeSort`, quicksort's shape) gets `3 + 18 (hi - lo) + 14 (hi - lo)^2`.

A summary may also have a field `"lgb": [[a, j], ...]`: logarithmic terms `a * floor(log2 max(1,
γj))` of its bound (Lean `FunCert.lgb`). A call pays them at the arguments (Lean `QPot.addLg`); a
program certificate (`check`) refuses a call of a summary with such terms. The plugin tries them
first for a recursive group whose calls each at least halve the rank `p`, with the logical
variable `2 p` defined from the start (`bits`: `"defs"` gives `γ1 = 2 γ0`, `"lgb": [[6, 1]]`).

**Arrays** (Lean `PotArray`, `checkPotA_sound`, `MiniC.potValidatedA_sound`). A function may read
arrays that it does not write, such as the row starts of a sparse matrix.
- In the source and in programs, `{"s": "read", "w", "x", "a", "e"}` and `{"node": "read", "w",
  "x", "a", "e"}` read element `e` of array `a` into `x` (the array is numbered by the position
  of its parameter). The ordinary checker treats a read as an unknown value.
- A certificate with potentials may have a field `"arrays": {"names", "cells", "properties"}`.
  - A *cell* `{"code", "arr", "idx"}` is a variable that stands for the element `idx` of array
    `arr`. Its value is read from the array each time, so it changes when the variables of
    `idx` change. After `x := t`, a cell whose index mentions `x` is checked as its *partner*
    before: the cell whose index is the old one with `t` for `x` (`a[i]` after `i := i + 1` is
    `a[i + 1]` before). The partner must be among the cells.
  - A cell `{"code", "idx", "den"}` (no `arr`) stands for the quotient
    `floor(max(0, idx) / max(1, den))` of two expressions: the iterations left of a loop that
    steps by a variable amount (`for (i = m; i <= n; i += level)`: `(n - i + level) / level`;
    Lean `Cell.den`). It is a value of the program's variables, so nothing is assumed. It moves
    with the variables of `idx` and `den` as an array's cell does. A comparison of potentials may
    use, after its other facts, `q >= 0` for each quotient (in the order of the cells), then, for
    each whose numerator `idx >= 0` is decided in the case, `idx - q * den >= 0` (Lean
    `quotFacts`).
  - A *property* `{"elems", "guards", "fact"}` holds for every index `j`: if the guards hold at
    `j`, the fact holds at `j`. Slot 0 of its variables is `j`; slot `k + 1` is the element
    `j + offset` of the array of `elems[k] = [array, offset]`; its logical variables are the
    function's. Properties are assumed (the checker prints them as `ASSUMED`).
- `{"node": "read", "w", "x", "a", "e", "cert"}`: with the cell of `a[e]`, the assignment of that
  cell to `x`; without one, an unknown value.
- `{"node": "arrFact", "i", "t", "cells", "certs", "cert"}`: property `i` at the index `t`, its
  elements the `cells`, its guards proved by `certs`; the fact is added to the assertion, and
  `cert` compares the potentials as for `skip`.
- `{"node": "quotFact", "rules", "cert"}`: facts about quotients added to the assertion (Lean
  `QuotRule`, `QuotRule.fact_sound`), with `x`, `d` the numerator and denominator of the cell
  named; each rule has the Farkas certificates of its conditions in `certs`:
  - `{"rule": "nonneg", "q"}`: `0 <= q`;
  - `{"rule": "le", "q", "q2", "a", "k", "certs"}`: `a q + k <= q2`, from `a d2 <= d`,
    `x + k d2 <= x2`, `k d2 <= x2` and `1 <= d2` (one step of the counter: `a = 1`, `k = 1`);
  - `{"rule": "ub", "q", "k", "certs"}`: `q <= k`, from `x + 1 <= (k + 1) d`;
  - `{"rule": "mul", "q", "a", "certs"}`: `a q <= x`, from `a <= d` and `0 <= x`.

The plugin writes these for `x = p[e]` with `p` a parameter pointing to `const` integers of
`x`'s type; the properties come from `CROSSCHECK_FORALL` (see the plugin's README). Example:
`clang-plugin/tests/certificates/arrays.cpp`, with must-be-rejected mutations in
`check_certificates.sh`.

The checker prints `ACCEPTED f: potential A` (with `, at most N` when the certificate has a number)
only if the certificate, its number included, is accepted and its program
is the lowering of its source, else `REJECTED` (exit status 1). Not yet: the other loop forms. Example and
must-be-rejected mutations: `formalization/test/pot_nest.py` (Lean CI); the plugin's structures
(`cert::PNode`, `potFileJson` in `clang-plugin/src/core/Cert.hpp`) write the same certificate
(ctest `pot_certificates_accepted`).

**Producer.** With `--opt=pot-certificates=FILE` the plugin writes certificates with potentials
(untrusted): for a function with an ordinary certificate, of the same program; for another, of
the program lowered with loop invariants only (`CertCtx::potMode`). A call
uses the callee's summary (an assumed contract, or the summary of a function with a certificate
of its own): the callee's bound at the arguments is paid by the potential (the fixed-term search
counts it; the other searches give no answer for such a program), linear bounds only. A function
into which the generator copied a callee's code gets no certificate with potentials (its source
calls the callee). The report's `pot_certificate` and the checker list the summaries as assumed.
`clang-plugin/src/core/PotSynth.cpp` finds the potentials as in Carbonneaux, Hoffmann and Shao's
analysis: straight-line code is computed backwards, the potentials at branches and loops are
unknown. First a linear program over fixed terms `max(0, t)`, taken from the program's tests and
loop invariants (`solveL`; only the coefficients are unknown, each condition linear; also with the
parameters as multipliers; with fewer terms when there are too many cases, and over the variables
and loop tests), in a child process with a limit of processor time, then mixed integer
programs in which the terms are unknown too (one term, two, one per multiplier). The search is limited by
solver work (the later searches less when the linear program is shown to have no solution), by the
size of the problem and, as an emergency stop, by time: the report says when a
search was stopped by time, since another machine may then find another bound (none of the 553
TPDB programs with Z3 5.1.0). Every certificate carries its
function's source (`jsource`), which the checker compares with the program without its
assertions and potentials (`PCmd.erase`, Lean `potValidated_sound`); a certificate without a
source, or whose program is another, is refused (exit status 1). Functions without an exported
source therefore get none. A loop test that is not a conjunction of
comparisons of affine values is split, in the source and in the program: the loop keeps the
comparisons, the rest becomes `if (...) body else break` in its body, after its calls
(`minic::Inputs::splitTests`). Not supported: calls of other functions, the other loop forms. The ctest
`certificates_accepted_by_lean_checker` writes and checks those of every example.

## Graph certificates (`"format": "crosscheck-graph-certificates"`)

A certificate on the control-flow graph of a function (Lean `GraphCore.checkGraph`,
`MiniC.graphValidated_sound`, Paper I `thm:graph-validated`; JSON schema
`docs/graph-certificate.schema.json`, version 1). The checker builds the graph itself from the
mini-C source with jumps (`jsource`, as in certificates with potentials): node `0` is the
entry, `1` the normal end, `2` the `return`, `3` a `break`/`continue` outside any loop; the
other nodes are numbered from `4` in the order `toGraph` creates them, and the edges from the
last created (`0`) to the first. Each certificate holds:

- `function`, `variables`, `pre`, `bound` (a potential, as `potential` in certificates with
  potentials), `scale` (optional, at least 1, default 1: a divisor; every leaf's `PCmd` is
  checked with its weights and the contracts' bounds multiplied by it, `PCmd.scaleW`,
  `FunCert.scaleB`, and the bound is `bound / scale` rounded down; `numeric` `N` is checked as
  `bound <= scale * N`), `post`, `contracts`, `numeric` (optional), `jsource` `{ret, body}`,
  `arrays` (optional: the cells and the assumed properties of the arrays the function reads, as
  in certificates with potentials; the leaves are then checked by `checkPotR` with them, and
  the precondition, bound and postcondition are read with each cell holding its element; the
  checker prints the properties as `ASSUMED`), `recursive` (optional: a function of a recursive
  group, as in certificates with potentials: `group` (`[{index, rank}]`), `index`, `rank`,
  `bound_cert` (a `QCert`: the graph's bound at most the summary's times the divisor `scale`), `post_certs`; Lean
  `RecGraph`, `recGraphOk`, `recGraphGroupOk`, `MiniC.recGraph_sound`. The leaves are checked
  with the group's ranks (`checkGraphR`); no arrays; every variable a leaf writes
  among the summary's `mods`; the certificates of the file with the same group and contracts
  are checked together, and each member of the group must have one; `numeric` bounds the
  summary's bound);
- `nodes`: the copies, each `{src, inv, pot}`: the source node, its invariant (a list of `Lin`)
  and its potential;
- `entry`: the case tree from the precondition and the bound to the copies of node `0`;
- `copies`: `{node, edge, tree}` for every copy and every edge leaving its source node;
- `exits`: `{node, cert}` for every copy of nodes `1` and `2`: a certificate with potentials of
  `skip` from the copy's invariant and potential to `post` and `0`.

A case tree is `{"leaf": copy, "cert": PCmd}`, `{"dead": PCmd}` or
`{"split": PExp, "then": tree, "else": tree}` (`then`: where the test `<= 0` holds). The `PCmd` of a leaf
is the edge's command followed by `assume` (weight 0) of the tests on the path to the leaf,
possibly inside `weaken` nodes, from the copy's invariant and potential to the leaf copy's
(checked by `checkPot`, or with arrays by `checkPotR` with the certificate's cells); the command must have the normal form of the edge's. A `dead` leaf
proves its path impossible (`post` = `[1 <= 0]`). `crosscheck-check --lean FILE` prints each
accepted certificate and its source as Lean terms (`GraphExamples`). The plugin writes them
with `--opt=graph-certificates=FILE` (with `pot-certificates`), `core/GraphCert.cpp`.

Calling contexts: a function `g` that a caller calls in one context only (intervals of its
arguments) may have a second certificate `g@i`, with the same source and a precondition
strengthened by those intervals over its parameters' logical variables, and a number. The
caller's certificate then lists `g@i` among its `contracts` (that precondition, the number as
bound, and the `mods` of `g`'s own certificate: what a function writes does not depend on its
precondition) and proves the intervals at the call like any contract's precondition. The checker
checks `g@i` as any certificate; as for every contract, a caller's result holds when the
certificate of the same name is accepted.

## Cycle certificates (`"format": "crosscheck-cycles"`)

Cycle bounds of machine code, in a file of their own (produced by
`benchmarks/cycles/ipet.py`, for the Cortex-M0; checked by the same `crosscheck-check`;
Lean `Cycles`, Paper I `prop:cycles`):

```json
{"format": "crosscheck-cycles", "version": 1,
 "programs": [{"name": "program", "functions": [
   {"name": "f", "entry": 0, "exit": 3,
    "edges": [{"src": 0, "dst": 1, "w": 2}, {"src": 1, "dst": 2, "w": 1},
              {"src": 2, "dst": 1, "w": 5, "calls": ["g"]}, {"src": 1, "dst": 3, "w": 3}],
    "rows": [{"coef": [[2, 1], [0, -10]], "rhs": 0, "note": "loop at 0x...: at most 10 back edges per entry"}],
    "certificate": {"scale": 1, "pot": [65, 3, 2, 0], "mult": [6], "bound": 65}}]}]}
```

- A function is a graph on nodes `0..`: `entry`, `exit`, `edges` (indexed by position:
  `w` = cycles when the edge is taken, `calls` = functions of the same program called
  on it, by name), and `rows` `Σ coef[e]·x_e ≤ rhs` on the number of times `x_e` each
  edge is taken (`[edge, coefficient]` pairs). The graph, weights and rows are trusted:
  they are the producer's description of the code, its timing and its loop bounds.
- The certificate: `scale` `D > 0`, potentials `pot` (one per node; missing ones are 0),
  multipliers `mult ≥ 0` (one per row; missing ones are 0), claimed `bound`. It is
  accepted if, for every edge `e = (u, v)`,
  `D·(w + Σ bound(callee)) + pot[v] − pot[u] ≤ Σ_k mult[k]·coef_k[e]`, and
  `pot[entry] − pot[exit] + Σ_k mult[k]·rhs[k] ≤ D·bound`.
- The program is accepted (`PROGRAM … ACCEPTED`) if every function is, with the claimed
  bounds of all; then every completed run of each function whose edge counts satisfy its
  rows costs at most its bound (`Cycles.program_sound`; recursion is allowed, the
  argument is by induction on the depth of calls).
- Other fields (`note`, `blocks`: the block addresses) are ignored by the checker.

## Cycle certificates on machine code (`"format": "crosscheck-binary-cycles"`)

The same certificates, but the graph is built by the checker from the machine code
(Lean `Thumb`, Paper III `thm:machine-cycles`); this is what `benchmarks/cycles/ipet.py`
produces for the Cortex-M0:

```json
{"format": "crosscheck-binary-cycles", "version": 1, "mul_cycles": 32,
 "code": {"base": 0, "halfwords": [8192, 10250, 55809, 12289, 59387, 18288]},
 "programs": [{"name": "program", "functions": [
   {"name": "f", "entry": 0, "nodes": [0, 2, 4, 6, 8, 10],
    "rows": [{"coef": [[8, 2, 1], [0, 2, -10]], "rhs": 0, "note": "loop at 0x2: ..."}],
    "certificate": {"scale": 1, "pot": [68, 7, 6, 5, 4, 3, 0], "mult": [6], "bound": 68}}]}]}
```

- `code`: the 16-bit halfwords of the code region from address `base`; `mul_cycles`: the
  cycles of MULS (1 or 32, a configuration of the processor).
- A function: its `entry`, the addresses of its instructions (`nodes`), its loop `rows`
  on transitions `[src, dst, coefficient]` (the number of times the instruction at `src`
  is followed by the one at `dst`), and the certificate: potentials in the order of
  `nodes`, then the exit node.
- The checker decodes every address of `nodes` (`Thumb.decode`: ARMv6-M Thumb, cycles of
  the Cortex-M0 with zero-wait-state memory), requires the entry to be in `nodes`, every
  successor to be in `nodes` and no instruction without a modelled effect on the program
  counter (indirect branches, `BLX`, `SVC`, `WFI`, undefined...), maps every `BL` target to
  a function of the program, builds one edge per successor (a conditional branch: 3
  cycles taken, 1 not taken; `BL`: 4 cycles plus the callee's bound), and checks the
  certificate on that graph (`Thumb.checkBinary`).
- Accepted: every run of the machine code of each function, in the semantics of
  `Thumb.MRun` (data abstracted: both successors of a conditional branch possible), on
  which its rows hold, costs at most its bound (`Thumb.binary_sound`). Trusted: the
  decoder and timing table, that the code is the binary's, the rows.
- `crosscheck-check --elf BINARY FILE.json`: before the check, the code and the function
  entries of the certificate are compared with the ELF file it was made from
  (`ImperativeOptimization.Elf`, the file read as `m0.load` reads it: an executable at the
  addresses of its sections in the code region, a relocatable object with its allocated
  sections in file order from 0 and `R_ARM_ABS32`, `R_ARM_THM_CALL`, `R_ARM_THM_JUMP24`
  applied, stubs for undefined symbols); every halfword must agree, and each function's entry
  must be the address of the function symbol of its name. A difference rejects the
  certificate (exit status 1); a file that is not a 32-bit little-endian Arm ELF file, or
  an unsupported relocation, is a malformed input (2). With `--elf`, "that the code is the
  binary's" becomes "that the binary is loaded as the checker reads it" (for an object:
  that the final link preserves the bound). `run_cycles.py` and `crosscheck_link.py` pass it;
  tests `benchmarks/cycles/test_elf.py`.
- `crosscheck-check --decode FILE` prints the decoding of the `addresses` of FILE
  (`mul_cycles`, `code`, `addresses`), for `benchmarks/cycles/test_thumb.py`.

### Version 2: loop bounds certified on the machine code

Version 2 (`"version": 2`, produced by `ipet.py` with `loops=True`, i.e. `run_cycles.py
--certify-loops` or `crosscheck_link.py --certify`; Paper III `thm:machine-loops`, Lean
`ThumbData.data_sound`) adds optional fields; a version-1 file is read as before.

- `"abi"` (program-wide, default `false`): with `true`, a call may change only `r0`-`r3`,
  `r12` and the flags (callees are assumed to preserve `r4`-`r11` and SP, as the AAPCS
  requires); the verdict says so.
- Per function, the stack (Lean `Thumb.stackEffect`, `StackOk`): `"sp"`: per instruction
  (order of `nodes`) the offset of SP from its value at the entry, or `null` (unknown; the
  entry's offset must be `0` or `null`; the checker verifies every transition against the
  effect: `PUSH`/`POP`/`ADD SP`/`SUB SP` move SP by their constants); `"slots"`: tracked
  words of the frame, distinct positive multiples of 4 below 2^20 (`k`: the word at
  `SP₀ − k`), certificate variables `30 + j` (and `30 + S + j` for their fresh values
  after an instruction; `S` the number of slots, `nVars = 30 + 2S`; since 2026-11-26, before
  that `20 + j`); `"frame"` (default
  `false`): assume that stores through registers other than SP and calls do not write the
  function's frame (words between SP and `SP₀`); refused if the function puts an address
  derived from SP into a register (`ADD rd, SP, #i`, `MOV rd, SP`, `ADD rd, SP`), except
  the frame pointer `ADD r7, SP, #i`, provided no instruction may then read r7 other than
  as the base address of a load or a `PUSH` at the entry (`Thumb.frameUseOk`).
- Per function, `"rows"` are now the **trusted** rows only; `"loops"` lists the certified
  loops, whose rows the checker generates (`Thumb.loopRow`) and appends to the trusted
  ones, in that order (the IPET certificate's `mult` follows that order):
  `{"header": h, "body": [addresses], "scale": D, "bound": N, "pot": [affine expressions,
  in the order of body], "log": true}` (`"log"` optional, default false: the potential of an
  instruction is then `⌊log₂ Ψ⌋` for the affine `Ψ` given, `0` below `1`; scale and bound at
  most 64; Lean `potGoals`: the descent `k + Φ(next) − Φ(here) ≤ 0` is checked as
  `2^k·Ψ(next) ≤ Ψ(here)` and `Ψ(next) ≥ 1` for `k > 0`, `Ψ(next) ≤ Ψ(here)` for `k = 0` (no goal if `Ψ(next)` is a constant at most `1`, as on an exit),
  `Ψ(next) ≤ 2^(1−k) − 1` for `k < 0`, one proof per goal, in this order); the row is `Σ_{u ∈ body} D·x(u→h) − Σ_{u ∉ body} N·x(u→h) ≤ N`
  if the entry is in the body, `≤ 0` otherwise (at most N/D back edges per entry).
  `"outer": {"header": h°, "body": [addresses]}` (optional): an **amortised** row, with an
  enclosing loop; `"pot"` is then in the order of the enclosing loop's body, the potential
  is `0` outside it, and the row is `Σ_{u ∈ body} D·x(u→h) − Σ_{u ∉ body°} N·x(u→h°) ≤ N`
  if the entry is in `body°`, `≤ 0` otherwise: at most N/D back edges of the loop per entry
  of the enclosing loop (Lean `LoopCert.outer`, `coefStep`; the same loop may also be listed
  with an ordinary row).
  `"pot_alt": [[affine expressions], ...]` (optional, in the order of `"pot"`): potentials
  per disjunct of the invariant; the list `k` gives, for the instruction of `"pot"[k]`, the
  potentials where its disjuncts `1, 2, ...` (`"alt"`) hold; missing ones are those of
  `"pot"` (Lean `LoopCert.potAlt`, `potAtD`). The obligation of a case uses the potential of
  its source disjunct and that of the disjunct it lands in (`"pick"`, the first one if that
  disjunct does not exist: `tgtN`).
- `"kinds"`: per instruction (order of `nodes`) the operation that set the flags,
  `"none"`, `"add"`, `"sub"` or `"nz"` (N and Z of the value in `8`, after `LSLS`, `LSRS`,
  `ASRS` or `MOVS` with an immediate; `9` is then 0); `"inv"`: per instruction a list of constraints
  `{"sv": [[variable, coefficient], ...], "c": c}` meaning `Σ coefficient·x + c ≤ 0`;
  variables `0`-`7` are `r0`-`r7`, `8` and `9` the operands of the operation that set the
  flags, `20`-`24` are `r8`-`r12` (Lean `rv`; `MOV`, `ADD` and `CMP` with a high register
  are exact, `effect`), `30 + j` the tracked words; `10`-`19` and `25`-`29` (the values
  after an instruction) do not appear (`wfSv`). Potentials have the same form (an affine
  expression `Σ coefficient·x + c`).
- `"cong"` (optional, default none): per instruction (order of `nodes`) a list of
  congruences `[v, e, r]`, "variable `v` is `r` modulo `2^e`", `e ≤ 32`, `v` a variable of
  a state (`0`-`9`, `20`-`24` or a tracked word `30 + j`); none at the entry. The checker verifies
  them without Farkas certificates (Lean `congOk`): after every transition, in every wrap
  case, the post-expression `Σ k_v·x_v + c` of `v` (the same as for the invariants) must
  have, for each term, `2^e` dividing `k_v·2^{e_v}` (`e_v` from the congruences before the
  instruction, `0` if none), and `Σ k_v·r_v + c ≡ r (mod 2^e)`; or `v` is the register
  written by `LSLS v, rm, #k` and `e ≤ k`, `r ≡ 0` (a multiple of `2^k`, overflow or not,
  Lean `shlCong`). At a conditional branch,
  if the ghosts `8` and `9` are congruent modulo `2^e` (largest such `e`, Lean `gExp`),
  the facts `±(x₈ − x₉) + c ≤ 0` of the condition are rounded to `c` a multiple of `2^e`
  (`tightenL`) before they become premises (Paper III, after `lem:cond-facts`). Likewise,
  if `x₈ + x₉` is a multiple of `2^e` (largest such `e`, at most both exponents, Lean
  `gExpS`), the facts `±(x₈ + x₉) + c ≤ 0` (those of the flags of an addition) are rounded
  (`tightenS`).
- `"alt"` (optional, default none): per instruction (order of `nodes`) a list of further
  disjuncts of the invariant, each a list of constraints like `"inv"`; the invariant at an
  instruction is then `inv` **or** one of these (Lean `invsAt`; disjunct `0` is `inv`). The
  producer gives them between an addition or subtraction that may wrap around and the next
  conditional branch (the loops of the division routines, `for (i = 31; i >= 0; i--)`).
- `"pick"` (optional, default none): per instruction a list of `[j, m, d, s, t]`: the case of
  transition `j`, wrap case `m`, fact `d` of the branch and source disjunct `s` lands in
  disjunct `t` of the next instruction's invariant (Lean `tgtIdx`, `tgtInv`); cases not
  listed land in disjunct `0`, as does a `t` without such a disjunct.
- `"jumps"` (optional, default none): the jumps through a table (`ADD PC, rm` /
  `MOV PC, rm`), each `{"start": s, "pos": p, "targets": [...]}` and optionally
  `"index": q` and `"bound": [d, lo, hi]` (Lean `JT`; allowed only in version 2). Without
  `index`: the window starts with `CMP rI, #n` at `s` and a `BHI`/`BLS` (`jumpOk`). With
  `index` alone: the instruction at `q` bounds the register it writes (`ANDS`, `LSRS`,
  `UXTB`, `LDRB`; `jumpRng`). With `bound`: every disjunct of the invariant at `q` states
  `r_d ≤ u` with `u ≤ hi` and, if `lo > 0`, `r_d ≥ l` with `l ≥ lo`; the window is
  evaluated for every value of `lo..hi` with the residue of the congruence of `d` at `q`
  (`jumpInv`; `hi < 1024`). In every form the checker evaluates the window for each value
  of the index, requires the address to be a listed target, and requires that nothing
  enters the window but from the instruction before (`interiorOk`); the targets are then
  the jump's transitions in the graph (`transJ`).
  A **far branch** is listed in the same list as `{"start": p, "pos": p, "targets": [],
  "far": true}`: the `BL` at `p` is a branch to its target inside the function (Clang's
  long branch where `B` cannot reach), not a call (Lean `JT.far`, `transF`); allowed in
  versions 1 and 2. The checker then requires (`farOk`) that it is a `BL` to an address
  other than the entry, that no transition goes to the entry, and that no instruction but
  the one at the entry may read the link register (`BX LR`, `PUSH` with `LR`, high-register
  `ADD`/`CMP`/`MOV` with `r14`); the calling convention is not established for such a
  function (`convOk`).
- `"proofs"`: one Farkas certificate `[mu, [[premise index, multiplier], ...]]` per
  obligation, in the order of `Thumb.obligations` (the entry's invariant and the
  potentials at the entry from the ranges alone; then, for every instruction, every
  transition, every wrap case of a written sum or difference, every disjunct of the
  facts of a branch and every disjunct of the instruction's invariant, the target disjunct
  of the successor's invariant and the descent `k + Φ(next) − Φ(here) ≤ 0` of every
  certified loop). The premises are the fact of the branch, the wrap case, the disjunct of
  the instruction's invariant and the ranges `[0, 2^32 − 1]` of the `20 + 2S` variables
  (`10`-`17`: registers written with any value, `18`, `19`: fresh ghosts, then the
  tracked words before and after).
- `"pre"` (optional, default none; since 2026-11-25): the precondition of the function,
  constraints like `"inv"` on `r0`-`r7` only (Lean `DFun.pre`, `wfPre`), produced by
  `run_cycles.py --contexts`. The obligations of the entry have it as premises before the
  ranges (`entryPrem`); refused in a function with a jump listed with `"bound"`.
  `"call_proofs"`: Farkas certificates of the obligations of the calls (`callObs`): for
  every instruction (order of `nodes`) that calls a function of the certificate with a
  precondition, for every disjunct of the invariant there, for every constraint of the
  callee's precondition, in this order; premises the disjunct then the ranges. A function
  with a precondition is bounded for the runs that start in it, that is for the calls of
  the program (the program line counts these functions).
- Accepted (the second line per function, `ACCEPTED f: loop bounds of the machine code`,
  and the program line): every run of the data semantics (`ThumbData.DRun`: effects of the
  instructions on `r0`-`r12` and the flags, `Thumb.effect`; a branch taken iff its
  condition holds, `Thumb.condHolds`) on which the trusted rows hold costs at most the
  bound. Trusted: the decoder, the timing table, the effects, flags and conditions
  (compared with `m0.py` by `test_effect.py`), the code and that it is not written during a
  run (a load from the literal pool, `LDR rt, [pc, #i]`, gives the word of the code at its
  address when both halfwords are in `"code"`, any value otherwise), the trusted rows, and
  the assumption on callees if `"abi"` is true. A callee's run starts with the caller's
  registers at the call, and the bound of a function with a precondition holds for the runs
  that start in it (`ThumbData.data_sound`, `PreAt`). Exact effects (since 2026-11-19, besides
  `ADDS`/`SUBS`/`MOVS`/`CMP`/`CMN`/`MOV`/`ADD` of low registers): `LSLS` by a constant
  (`rm·2^s` when it does not overflow, any value when `rm·2^s ≥ 2^32`), `NEGS`, `MVNS`, the
  literal load, the write-back of `STM`/`LDM` (base + 4 per register; `STM` keeps its list;
  `LDM` with the base in its list, or an empty list, gives any value).
- `crosscheck-check --effect FILE` prints, for each case (`a`, registers `r`, flags `f`),
  the registers and flags after the instruction as Lean computes them and the fourteen
  conditions, for `benchmarks/cycles/test_effect.py`.

Example (the counting loop of the version-1 example, its bound proved on the code; no
trusted row), excerpt:

```json
{"loops": [{"header": 258, "body": [258, 260, 262, 264], "scale": 1, "bound": 10, "pot": [{"sv": [[0, -1]], "c": 10}, {"sv": [[0, -1]], "c": 10}, {"sv": [[0, -1]], "c": 10}, {"sv": [[0, -1]], "c": 11}]}], "kinds": ["none", "none", "sub", "sub", "add", "sub"], "inv": [[], [{"sv": [[0, 1]], "c": -10}], [{"sv": [[0, 1]], "c": -10}, {"sv": [[0, 1], [8, -1]], "c": 0}, {"sv": [[8, 1]], "c": -10}, {"sv": [[0, -1], [8, 1]], "c": 0}, {"sv": [[9, 1]], "c": -10}, {"sv": [[9, -1]], "c": 10}], "..."]} ...
```

## How the plugin produces certificates

`src/analysis/Analyzer.cpp`, section "Certificates", and `src/core/Cert.{hpp,cpp}`:

- **Variables**: the tracked integer variables (signed or unsigned) that can influence control
  (those of tests and loop potentials, closed under the assignments and argument
  passing that feed them); index 0 is a variable for nondeterministic tests, index 1 a
  variable that no assertion mentions (statements that only cost are unknown values
  given to it). Other variables are not part of the certificate.
- **Assertions** are computed forwards (strongest postconditions, Fourier–Motzkin);
  every step is wrapped in `weaken` with Farkas multipliers found by Z3 and turned into
  integers. Joins after a conditional keep the constraints implied by both branches.
- **Loops** use the potential found by the analysis (scaled to integers), an invariant
  found by Houdini over the entry constraints, and the entry bound computed by Z3.
- **Calls** of a function that already has its own certificate (an earlier root of the
  translation unit) become `call` nodes: the callee's parameters (its variables) receive the
  arguments, its precondition is proved, and each argument is bounded by a symbolic bound
  of the caller's parameters (if one is no looser than a constant at the largest admissible
  arguments) or by a constant. Otherwise the callee's body is inlined in its calling
  context, as before.
- **Summaries**: in a function with parameters, the potential suggested by the loop test
  (`n − i` for `i < n`) is tried before the analysis' potential (which may use the range,
  `64 − i`); the entry bound is symbolic (`symbolicUpper`: Fourier–Motzkin projection on
  the potential and the parameters' logical variables) when the body bound is constant and
  the symbolic bound is no looser than the constant one at the largest admissible
  parameters. The report gives `certificate_summary` (e.g. `5 + 7*max(0,n)`) and
  `certificate_bound` (its value at those parameters).
- **Contracts**: `CROSSCHECK_COST(n)` functions and the functions of a contract file
  (`docs/contracts.md`) are contract entries (`"contract": true`); a contract with a cost per
  argument has variables for those arguments and `x = γ` in its precondition.
- **Early returns** are restructured: the statements after `if (c) return ...;` become
  the other branch (more generally, the rest of a list moves into the branches of any
  conditional or block that may leave it).
- **Early exits from loops**: each loop that needs them gets flag variables
  `?break<j>` and `?continue<j>`, and the function a flag `?return`; a jump sets its
  flag to 1. The rest of the body after a statement that may jump runs under `if (flag
  ≤ 0)`; the increment of a `for` runs unless `break` or `return` was taken; the loop
  test is the conjunction of the C test and `flag ≤ 0` for the `break` and `return`
  flags (node `whileAnd`), and after a loop containing a `return` the rest of the list
  is guarded by `?return ≤ 0`. The iteration that leaves through a flag does not
  decrease the C potential, so the potential becomes `pot + c·(1 − Σ flags)` for the
  first `c` in `d, 2d, …, 64d` that the checker's conditions accept; the invariant
  contains `0 ≤ flag ≤ 1`. A callee inlined inside a loop gets its own flags.
- **`switch`**: a cost atom for the test, then one conditional per group of cases,
  `havoc ?choice; if (?choice ≤ 0) group else skip` (the cases are taken
  nondeterministically, which is sound); fall-through is the sequence of groups; `break`
  in a case ends the group (the rest of the group moves into the branches). Case labels
  nested in other statements (Duff's device) are refused.
- **`&&` loop tests** become the list of a `whileAnd` node; a conjunct that is not a
  linear comparison (`||`, `!=`, a memory read) is replaced by a choice variable
  `?test<j>` havocked before the test.
- **Loop tests with calls or an update** (2026-11-28): the calls of a test (functions that
  write no tracked variable) are lowered before the first test and at the end of every
  iteration that does not leave the loop (`if (?break ≤ 0) calls`), as C evaluates the
  test; a call behind `&&` is counted in every iteration (more cost, never less). A test
  that is one comparison with `v++`, `v--`, `++v` or `--v` on one side (`v` tracked, not
  mentioned on the other side): `while (--v >= c) b` is `v--; while (v >= c) { b; v--; }`
  and `while (v-- > c) b` is `while (v > c) { v--; b } v--` (the last update unless the body
  left the loop). Mini-C does not describe these tests; their lowering is trusted.
- **Equalities and disequalities in loop tests** (2026-11-28): `a == b` becomes the two
  guards `a − b ≤ 0`, `b − a ≤ 0`; the first `a != b` (or `!(a == b)`) becomes a disequality
  of the loop's test (one case; written as `whileP`, like every loop with cases since 2026-12-06) with `a − b` or `b − a`, whichever the loop's precondition proves non-negative (the
  first guard `1 − a ≤ 0` gives Houdini the candidate `a ≥ 0`); without such a sign, the
  loop is lowered once per sign, `if (a ≥ 0) loop else loop` (the test of weight 0; nested
  at most twice), and, if that fails too, a loop with two cases, one per sign (2026-11-29: the body lowered
  once given `a ≥ 1` and once given `a ≤ −1`, the two posts joined; positivity per sign;
  for a sign that changes between iterations, as in the subtractive `gcd`), and, if that
  fails, the disequality is an unknown boolean as before. Not with the amortised,
  logarithmic or size-fact nodes.
- **Disjunctions in loop tests** (2026-11-29): a test `a || b` (no side effect, each side a
  conjunction of comparisons of tracked values) is first lowered as a loop with a disjunctive test and two cases: the
  body once given the conjunction of `a` and once given that of `b`, the two posts joined as
  for the two signs, positivity under each alternative; the exit flags of the body are guards
  of both alternatives. If that fails, the test is lowered as before (an unknown boolean).
  The analyser starts the body on one path per case of such a test (`condAlts`: the cases
  of `a || b`, `!(a && b)` and of a disequality, at most 8). Mini-C does not export these
  loops (a loop test that is not a conjunction), so their translation stays trusted.
- **Loops bounded once per case of their entry** (2026-11-29): when no potential holds for
  every entry, the analyser (`execLoop`) analyses the loop again from the entry with a case
  `c` as a fact and with its negation (`c`: an orientation `a <= b` of a disequality of the
  test or of an `if` of the body, or a comparison of such an `if`, evaluated at the head;
  not one that the entry decides; at most 4 cases, and 2 at the second of at most two
  nested splits; loops without inner loops and not `do` loops); each case is a loop
  analysis of its own, so what it derives is proved there. The bound is the larger of
  the two; `LoopPotential::caseT`/`caseF` hold the cases' potentials. The generator
  (`certLoop`) emits an `ite` node of weight 0 on `c` whose branches are the loop lowered
  with each case's potential (checked by the ordinary `ite` case); mini-C's normal form
  drops a test of weight 0 whose branches have the same normal form (Lean `MiniC.nf`,
  `ite_same`), so such a certificate is validated against the loop.
- **Loops with more cases** (2026-12-06): when one condition is not enough, the analyser
  tries every pair of the same candidate conditions, so four cases (`synthesizePiecewiseN`);
  conditions that split the states in exactly the same way count as one candidate. The
  generator writes every loop with cases as one `whileP` node (`Node::WhileCases`), its
  certificates found while generating (`whilePProblem`). With two or more conditions the loop
  is not split on its entry case: the bound holds in every case where it can start.
- **Loops with a potential per case** (2026-11-30): when no case of the entry keeps a
  potential, the analyser (`execLoop`) searches, for each of the same cases `c`, two affine
  potentials `VT`, `VF` such that on every path of the body and for every pair (case at the
  head, case after the body) whose premises are satisfiable the potential of the case before
  exceeds that of the case after by at least 1, and each is at least 1 in its case
  (`synthesizePiecewise` in `core/Solver.cpp`, one linear program; the potential of the entry
  bounded by `K`, minimal over both cases; with `symbolic`, no constant `K`). Not inside a
  loop bounded per case of its entry. `LoopPotential::pw` holds the case and the pieces. The
  generator (`certLoop`) emits `if (c <= 0) L else L` with a test of weight 0, both copies
  the same loop with a potential per case (two cases), started in a different case (`CertCtx::pwStart`); the
  disequality of the test is kept apart (`ne`) with its sign proved in each case; each body
  is lowered from its case to its own postcondition, the transitions proved from it (or
  shown impossible); a case that the invariant excludes (found from the entry of the other
  case) is a `dead` body with the postcondition that makes the transitions immediate. Not
  with early exits, calls or updates in the test. Not certified: bodies whose paths lower
  different pieces (`TelAviv-Amir-Minimum`, `min_rf` of TPDB: the post of the body is one
  conjunction, so `min(x, y)` falling is not expressed).
- **`do` loops left by `break` or `return`** (2026-11-29; no `continue`, `switch` or
  `goto` in the body, a test with no call or write): `for (;;) { body; if (!test) break; }`,
  the test, with its cost, unless the body left the loop; the mini-C exporter refuses them
  (Lean `elim` accepts `do` loops without jumps of their own only), so their translation
  from C is trusted.
- **Tests of an `if`** (2026-11-28, one lowering since 2026-11-29): `certCond` lowers the
  test as mini-C's `lowerCond` lowers what the exporter writes: `&&`, `||`, `!` and `==` as
  nested tests, a comparison of affine values as one test, and any other part (`!=`, a
  remainder, a field, a dereference, an array element or a call, which the exporter writes
  as unknown values) as a choice where it is tested (`certLeaf`), so that the source validates.
- **Second attempt** (`preferSize`, for a function whose certificate failed): besides the size facts, the candidate invariants of a loop
  include its entry's own facts and every fact of the projection of the entry on the
  values the body does not write; the join of two arms also tries, for each variable they
  write, the hull of its intervals in the arms, and the sums of two facts of an arm on
  those variables (arms that swap two values, `x3 = x1, x4 = x2` and `x3 = x2, x4 = x1`,
  agree only on `x3 + x4 = x1 + x2`). Also (2026-11-29): the potential of the analysis shifted
  by an update in the test (`i + 1` for `--i >= 0`); a potential raised by a constant when
  the invariant bounds it below; an outermost loop whose potential is not shown positive
  lowered once more with the intervals of the variables at its entry and facts weakened by
  an exit flag (`e - M*f <= 0`, M = 1, 2, 4) as candidates, only if its first lowering cost
  at most 4000 Z3 problems (`cert::z3Calls`) and with at most six rounds of Houdini; the
  loop with size facts when the body does not prove an invariant found with them.
- **Conditional expressions** `x = c ? a : b` (signed `x`, `c` a comparison, `a`, `b`
  affine, no write or call): `if (c) x = a; else x = b;`, the test of weight 0, each store of
  the whole expression's weight; join candidates from what the precondition says of `a` and
  `b`. The mini-C exporter writes the same `if` (`condStore`), so these are validated.
- **Shifts, quotients, remainders and masks by constants** (`x = y >> k`, `y / c`, `y % c`,
  `y & m`, and `x >>= k` …): `if (0 ≤ y) x := ? with c·x ≤ y ≤ c·x + c − 1` (or `0 ≤ x ≤
  c − 1, x ≤ y`; `0 ≤ x ≤ m`) `else x := ?` (`havocC`), when the result type fits `x`.
- **Constant tables**: `x = tab[i]` for a `const` integer array with a constant
  initializer is `x := ? with min ≤ x ≤ max` of its entries.
- **Globals and static locals**: one variable of the program certificate each, shared by all
  functions (a callee's writes are in its `mods`). **Fields** `p->f` read through pointer
  parameters: a variable never assigned (its value at entry); the precondition contains the
  `input-range` facts.
- **Unsigned variables** of width w: the plugin computes an affine `a` congruent to the
  stored value modulo 2^w (sums, differences and multiples, through conversions that
  keep values or reduce modulo at least 2^w), and emits
  `if (a ≤ 2^w − 1) { if (0 ≤ a) x := a else havoc x } else havoc x` (tests of weight 0;
  `2^62` instead of `2^64 − 1` for 64-bit types, which also excludes wrap-around). The
  checker proves the wrapping branches dead where they are; nothing about wrap-around is
  trusted. Values are exact only through value-preserving conversions; a comparison of a
  signed and an unsigned operand that changes values is a nondeterministic test.
  Unsigned parameters get `0 ≤ x` (and `x ≤ 2^w − 1` for w ≤ 32) in the precondition.
- The weights are those of the plugin's cost model, so the certified bound equals the
  plugin's bound unless the certificate prunes an infeasible path (lower) or the entry
  bound of a loop is rounded up (higher).

Outside the fragment (the report says why): `do`, `goto`, case labels inside nested
statements, recursion, calls to functions without a body or contract,
`CROSSCHECK_ASSUME` / `LOOP_BOUND`, loops whose entry bound and body bound are both
symbolic (a quadratic bound) when no constant entry bound exists, globals, struct fields
and pointer counters (not tracked by the analysis either).

What a certificate does **not** say: that its program is the C/C++ function. The
lowering is unverified; the checker verifies the certificate's program.
