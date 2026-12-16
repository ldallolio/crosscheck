/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.MiniCJumpCore
import ImperativeOptimization.PotCheckerCore

/-!
# The control-flow graph of mini-C (executable, no mathlib)

`toGraph` lowers a mini-C statement with jumps and `do` loops (`JStmt`) to a control-flow
graph whose edges are loop-free certificate programs (`ACmd`): the statements of the fragment
as `lower` gives them, the tests as `assume` (jumping code: `a ∧ b` tests `b` only where `a`
holds, and the two failures lead to the same node, so nothing is copied), a part of a test
that the fragment does not model as a choice of `choiceVar`, `break`, `continue` and `return`
as edges to the end of the loop, its next iteration and the return node, `switch` as a choice
of the case where the run starts. Node `0` is the entry, `1` the normal end, `2` the end by
`return`.

The meaning is in `GraphSim`: every execution of the source (`JExecD`), terminated or stopped,
is a run of the graph with the same cost. Fresh nodes are not needed for that: a graph with
more edges has more runs.
-/

namespace ImperativeOptimization.MiniC
open Checker

/-- An edge: from the node `src`, the loop-free program `cmd` leads to the node `dst`. -/
structure GEdge where
  src : Nat
  cmd : ACmd
  dst : Nat

/-- The graph under construction: the next unused node and the edges so far. -/
abbrev GB := Nat × List GEdge

def GB.edge (u : Nat) (c : ACmd) (v : Nat) (b : GB) : GB := (b.1, ⟨u, c, v⟩ :: b.2)

/-- The negation `1 - g ≤ 0` of an integer test `g ≤ 0`. -/
def negG (g : PExp) : PExp := ⟨(pscale (-1) g).sv, 1 - g.c⟩

/-- `assume (g ≤ 0)` at cost `w`, and its negation. -/
def assumeT (w : Nat) (g : PExp) : ACmd := .assume w [g]
def assumeF (w : Nat) (g : PExp) : ACmd := .assume w [negG g]

/-- A test the fragment does not model: a value of `choiceVar`, then its sign. -/
def chooseT (w : Nat) : ACmd := seqOf (.havoc 0 choiceVar) (.assume w [⟨unit choiceVar, 0⟩])
def chooseF (w : Nat) : ACmd := seqOf (.havoc 0 choiceVar) (.assume w [negG ⟨unit choiceVar, 0⟩])

/-- The edges of a test of cost `w` from `s` to `t` where it holds, to `f` where it fails
    (C's evaluation: from left to right, with short circuit, as `CondStep`). -/
def condG (w : Nat) : MCond → Nat → Nat → Nat → GB → GB
  | .and a c, s, t, f, b =>
      let m := b.1
      condG 0 c m t f (condG w a s m f (b.1 + 1, b.2))
  | .or a c, s, t, f, b =>
      let m := b.1
      condG 0 c m t f (condG w a s t m (b.1 + 1, b.2))
  | .not c, s, t, f, b =>
      match (MCond.not c).test with
      | some g => (b.edge s (assumeT w g) t).edge s (assumeF w g) f
      | none => condG w c s f t b
  | .cmp op x y, s, t, f, b =>
      match (MCond.cmp op x y).test with
      | some g => (b.edge s (assumeT w g) t).edge s (assumeF w g) f
      | none => (b.edge s (chooseT w) t).edge s (chooseF w) f
  | .other, s, t, f, b => (b.edge s (chooseT w) t).edge s (chooseF w) f

/-- The edges of a loop test (a conjunction of guards, `LoopTest`) of cost `w`. -/
def testG (w : Nat) : List PExp → Nat → Nat → Nat → GB → GB
  | [], s, t, _, b => b.edge s (.assume w []) t
  | g :: gs, s, t, f, b =>
      let m := b.1
      testG 0 gs m t f (GB.edge s (assumeF w g) f (GB.edge s (assumeT w g) m (b.1 + 1, b.2)))

/-- The cost `w` of a jump or of a `switch`, as `lower (.cost w)`. -/
def costA (w : Nat) : ACmd := .havoc w costVar

mutual
/-- **The graph of a statement** from `en` to `ex` (normal end); `bk`, `ct`, `rt`: the nodes
    of `break`, `continue` and `return`. `none` if a statement is outside the fragment. -/
def buildG : JStmt → Nat → Nat → Nat → Nat → Nat → GB → Option GB
  | .basic s, en, ex, _, _, _, b => (lower s).map fun c => b.edge en c ex
  | .seq a c, en, ex, bk, ct, rt, b => do
      let m := b.1
      let b ← buildG a en m bk ct rt (b.1 + 1, b.2)
      buildG c m ex bk ct rt b
  | .ite w c a d, en, ex, bk, ct, rt, b => do
      let na := b.1
      let nb := b.1 + 1
      let b := condG w c en na nb (b.1 + 2, b.2)
      let b ← buildG a na ex bk ct rt b
      buildG d nb ex bk ct rt b
  | .loop w cs body inc _ _, en, ex, _, _, rt, b => do
      let gs ← cs.mapM MCond.test
      let nb := b.1
      let ni := b.1 + 1
      let ci ← lower (inc.getD .skip)
      let b := testG w gs en nb ex ((GB.edge ni ci en (b.1 + 2, b.2)))
      buildG body nb ni ex ni rt b
  | .doLoop w cs body _ _, en, ex, _, _, rt, b => do
      let gs ← cs.mapM MCond.test
      let nt := b.1
      let b := testG w gs nt en ex (b.1 + 1, b.2)
      buildG body en nt ex nt rt b
  | .brk w, en, _, bk, _, _, b => some (b.edge en (costA w) bk)
  | .cont w, en, _, _, ct, _, b => some (b.edge en (costA w) ct)
  | .ret s, en, _, _, _, rt, b => (lower s).map fun c => b.edge en c rt
  | .switch w _ gs, en, ex, _, ct, rt, b => do
      let m := b.1
      let k := b.1 + 1
      let b := (GB.edge en (costA w) m (b.1 + 2, b.2))
      buildCases gs m k ex ex ct rt b
  | .fall gs, en, ex, bk, ct, rt, b => buildFall gs en ex bk ct rt b

/-- `fall gs` from `en` to `ex`: the statements one after the other. -/
def buildFall : List JStmt → Nat → Nat → Nat → Nat → Nat → GB → Option GB
  | [], en, ex, _, _, _, b => some (b.edge en .skip ex)
  | g :: gs, en, ex, bk, ct, rt, b => do
      let m := b.1
      let b ← buildG g en m bk ct rt (b.1 + 1, b.2)
      buildFall gs m ex bk ct rt b

/-- The cases of a `switch` after its cost, at `m`: the run may start at any case (`drop i`,
    an edge from `m` to the start `en` of each case) and falls through the next ones. -/
def buildCases : List JStmt → Nat → Nat → Nat → Nat → Nat → Nat → GB → Option GB
  | [], m, en, ex, _, _, _, b => some ((b.edge en .skip ex).edge m .skip en)
  | g :: gs, m, en, ex, bk, ct, rt, b => do
      let k := b.1
      let b := (GB.edge m .skip en (b.1 + 1, b.2))
      let b ← buildG g en k bk ct rt b
      buildCases gs m k ex bk ct rt b
end

/-- **The graph of a function's body**: entry `0`, normal end `1`, `return` `2` (a `break` or
    `continue` outside a loop, which the source does not have, goes to `3`). -/
def toGraph (j : JStmt) : Option (List GEdge) :=
  (buildG j 0 1 3 3 2 (4, [])).map Prod.snd

/-! ### Certificates on the graph (annotated refinements)

A certificate lists copies of the source's nodes (`GNode`: the source node, an invariant, a
potential). For each copy and each source edge leaving its node, a case tree on the state after
the edge (`GTree`, atoms `g ≤ 0` and their negations) leads to a copy of the edge's target, or
to `1 ≤ 0`; each leaf carries a certificate with potentials (`PCmd`) of the edge's program
followed by `assume` of the leaf's atoms, checked by `checkPotR` from the copy's invariant and
potential to the target's, with the cells of the arrays the function reads (`ACtx`, as
`checkPotA`; none: `checkPot`). The entry is a case tree on `skip` from the precondition and the
bound; each copy of an exit node has a certificate of `skip` from its invariant to the
postcondition. -/

/-- A copy of a source node. -/
structure GNode where
  src : Nat
  inv : List Lin
  pot : QPot
  deriving Repr

/-- The copies an edge leads to, chosen by the state after it. -/
inductive GTree where
  | leaf (v : Nat) (cert : PCmd)
  | dead (cert : PCmd)
  | split (g : PExp) (t f : GTree)
  deriving Repr

/-- The case tree of the copy `node` for the source edge numbered `edge`. -/
structure GCopy where
  node : Nat
  edge : Nat
  tree : GTree
  deriving Repr

/-- A certificate on the graph of a function's body: precondition, bound (a potential at the
    entry state), postcondition, copies, the entry's case tree, the edges' case trees, and the
    certificates of the exits (copy, certificate of `skip`). With a divisor `scale` (at least
    1), the edges' costs are multiplied by it (`PCmd.scaleW`, the contracts' bounds too) and the
    bound is the potential divided by it. `arrays`: the cells and the properties assumed of the
    arrays the function reads (none by default). -/
structure GraphCert where
  pre : List Lin
  bound : QPot
  scale : Nat
  post : List Lin
  nodes : List GNode
  entry : GTree
  copies : List GCopy
  exits : List (Nat × PCmd)
  arrays : ACtx := ACtx.empty
  deriving Repr

/-- The certificate of a leaf is the edge's program, then `assume` of the leaf's atoms,
    possibly inside weakenings (to the target's invariant and potential). -/
def leafOk (c : ACmd) (L : List PExp) : PCmd → Bool
  | .seq p _ _ (.assume 0 L' _) => L' == L && vmatch [] (nf p.erase) (nf c)
  | .weaken _ _ _ _ _ _ _ _ p => leafOk c L p
  | _ => false

/-- The case tree of an edge with the program `c` to the node `dst`, from the assertion `I`
    and the potential `A`; `L`: the atoms of the path so far. -/
def checkTree (ac : ACtx) (self : Option RecCtx) (Γ : List (Option FunCert)) (d : Nat)
    (ns : List GNode) (c : ACmd) (dst : Nat) (I : List Lin) (A : QPot) : List PExp → GTree → Bool
  | L, .leaf v p =>
      match ns[v]? with
      | some nd => nd.src == dst && leafOk c L p &&
          checkPotR ac self (Γ.map (Option.map (FunCert.scaleB d))) I A (p.scaleW d) nd.inv nd.pot
      | none => false
  | L, .dead p => leafOk c L p &&
      checkPotR ac self (Γ.map (Option.map (FunCert.scaleB d))) I A (p.scaleW d) [Lin.const 1] (kq 0)
  | L, .split g t f =>
      checkTree ac self Γ d ns c dst I A (L ++ [g]) t &&
        checkTree ac self Γ d ns c dst I A (L ++ [negG g]) f

/-- The variables the leaves of a case tree may write, as they are checked (costs multiplied by
    `d`, the contracts' bounds too). -/
def GTree.writesW (Γ : List (Option FunCert)) (d : Nat) : GTree → List Nat
  | .leaf _ p => (p.scaleW d).writes (Γ.map (Option.map (FunCert.scaleB d)))
  | .dead p => (p.scaleW d).writes (Γ.map (Option.map (FunCert.scaleB d)))
  | .split _ t f => t.writesW Γ d ++ f.writesW Γ d

/-- `f k a` for every element `a` of the list, `k` its position from `k₀`. -/
def allIdx {α : Type} (f : Nat → α → Bool) : List α → Nat → Bool
  | [], _ => true
  | a :: as, k => f k a && allIdx f as (k + 1)

/-- The case tree of the copy `u` for the edge `k`. -/
def copyOf (cs : List GCopy) (u k : Nat) : Option GTree :=
  (cs.find? fun c => c.node == u && c.edge == k).map GCopy.tree

/-- Every edge leaving the node of the copy `u` has its case tree. -/
def nodeOk (ac : ACtx) (self : Option RecCtx) (Γ : List (Option FunCert)) (d : Nat)
    (ns : List GNode) (es : List GEdge) (cs : List GCopy) (u : Nat) (nd : GNode) : Bool :=
  allIdx (fun k (e : GEdge) => e.src != nd.src ||
    match copyOf cs u k with
    | some t => checkTree ac self Γ d ns e.cmd e.dst nd.inv nd.pot [] t
    | none => false) es 0

/-- A copy of an exit node (`1` or `2`) proves the postcondition. -/
def exitOk (ac : ACtx) (self : Option RecCtx) (Γ : List (Option FunCert)) (post : List Lin)
    (xs : List (Nat × PCmd)) (u : Nat) (nd : GNode) : Bool :=
  (nd.src != 1 && nd.src != 2) ||
    match xs.lookup u with
    | some p => vmatch [] (nf p.erase) ACmd.skip && checkPotR ac self Γ nd.inv nd.pot p post (kq 0)
    | none => false

/-- The checker of graph certificates with the recursion context `self` (a function of a
    recursive group: the calls of the group checked with the ranks, as in `checkPotR`). -/
def checkGraphR (self : Option RecCtx) (Γ : List (Option FunCert)) (C : GraphCert) (j : JStmt) :
    Bool :=
  match toGraph j with
  | none => false
  | some es =>
      0 < C.scale && C.arrays.wf &&
      allIdx (nodeOk C.arrays self Γ C.scale C.nodes es C.copies) C.nodes 0 &&
      allIdx (exitOk C.arrays self Γ C.post C.exits) C.nodes 0 &&
      checkTree C.arrays self Γ C.scale C.nodes .skip 0 C.pre C.bound [] C.entry

/-- **The checker of graph certificates** for the function whose mini-C source is `j`. -/
def checkGraph (Γ : List (Option FunCert)) (C : GraphCert) (j : JStmt) : Bool :=
  checkGraphR none Γ C j

/-- The variables the edges of a certificate may write (the leaves of its copies' trees). -/
def GraphCert.writesW (Γ : List (Option FunCert)) (C : GraphCert) : List Nat :=
  C.copies.flatMap (fun k => k.tree.writesW Γ C.scale)

/-- A function of a recursive group with a graph certificate: its number, its rank, the
    certificate, its mini-C source, the certificates that the bound is at most the summary's and
    that the postcondition gives the summary's. -/
structure RecGraph where
  idx : Nat
  rank : Lin
  cert : GraphCert
  source : JStmt
  boundCert : QCert
  postCerts : List (Nat × List Nat)

/-- One function of a recursive group: its summary in `Γ` (its precondition the certificate's),
    the certificate checked with the group's ranks (no arrays), the bound at most the summary's
    times the certificate's divisor, the postcondition giving the summary's, the edges writing only the summary's
    variables; its rank over the logical variables only and the one of `grp`. -/
def recGraphOk (Γ : List (Option FunCert)) (grp : List (Nat × Lin)) (rg : RecGraph) : Bool :=
  match Γ[rg.idx]? with
  | some (some F) =>
      decide (rg.cert.arrays = ACtx.empty) &&
      decide (rg.cert.pre = F.pre) && checkGraphR (some (grp, rg.rank)) Γ rg.cert rg.source &&
      qLe F.pre 0 rg.cert.bound (funPot (F.scaleB rg.cert.scale)) rg.boundCert && entailsAll rg.cert.post F.post rg.postCerts &&
      (rg.cert.writesW Γ).all (fun x => decide (x ∈ F.mods)) && decide (rg.rank.sv = []) &&
      decide (grp.lookup rg.idx = some rg.rank)
  | _ => false

/-- A recursive group of graph certificates: every certificate accepted, every function of the
    group certified. -/
def recGraphGroupOk (Γ : List (Option FunCert)) (grp : List (Nat × Lin)) (rgs : List RecGraph) :
    Bool :=
  rgs.all (recGraphOk Γ grp) && grp.all (fun g => rgs.any (fun rg => rg.idx == g.1))

end ImperativeOptimization.MiniC
