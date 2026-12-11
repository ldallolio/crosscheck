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

end ImperativeOptimization.MiniC
