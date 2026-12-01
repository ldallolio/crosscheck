/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.CheckerCore

/-!
# Certificates with potentials: the executable checker

The linear instance of the triples with potentials of `Language` (Paper I
`def:pot-triple`, `prop:pot-rules`): a program is annotated with assertions and with
*potentials*, affine expressions `Lin` over the program and the logical variables whose
value is `max(0, ·)`. Where the rule needs `w + B ≤ A` (the command costs `w` and leaves
`B` of the potential `A`), two Farkas certificates prove `B + w - A ≤ 0` and `w - A ≤ 0`
under the assertion (`potLe`): together they give `w + max(0, B) ≤ max(0, A)`. A potential
may be left to what follows, which bounds a nest whose inner loop consumes what the outer
loop provides (an amortised bound, where a bound per iteration multiplied by the number of
iterations is a product). No mathlib: compiled into the checker program.
-/

namespace ImperativeOptimization.Checker

/-- Two Farkas certificates: for `B + w - A ≤ 0` and for `w - A ≤ 0`. -/
abbrev PotCert := (Nat × List Nat) × (Nat × List Nat)

/-- The constant `w` as a constraint expression. -/
def Lin.const (w : Int) : Lin := ⟨[], [], w⟩

/-- `B + w - A`. -/
def potGoal (w : Nat) (B A : Lin) : Lin := (B.add (Lin.const w)).add (A.smul (-1))

/-- `w - A`. -/
def potFloor (w : Nat) (A : Lin) : Lin := (Lin.const w).add (A.smul (-1))

/-- Under `P`, `w + max(0, B) ≤ max(0, A)`: `B + w ≤ A`, and `w ≤ A` unless `w = 0` (then
    `B ≤ A` suffices, `max(0, ·)` being monotone). -/
def potLe (P : List Lin) (w : Nat) (B A : Lin) (cert : PotCert) : Bool :=
  entails1 P (potGoal w B A) cert.1 && (w == 0 || entails1 P (potFloor w A) cert.2)

/-- A program annotated with assertions and potentials. -/
inductive PCmd where
  /-- `skip`, the potential before paying for the one after. -/
  | skip (cert : PotCert) : PCmd
  /-- `x := a` at cost `w`. -/
  | assign (w : Nat) (x : Nat) (a : PExp) (cert : PotCert) : PCmd
  /-- `x := ?` at cost `w`. -/
  | havoc (w : Nat) (x : Nat) (cert : PotCert) : PCmd
  /-- `c₁ ; c₂` with the intermediate assertion and potential. -/
  | seq (c₁ : PCmd) (mid : List Lin) (midPot : Lin) (c₂ : PCmd) : PCmd
  /-- `if (g ≤ 0) c₁ else c₂`, the test costing `w`, with the potential of each branch. -/
  | ite (w : Nat) (g : PExp) (A₁ A₂ : Lin) (cert₁ cert₂ : PotCert) (c₁ c₂ : PCmd) : PCmd
  /-- `while (g ≤ 0) body`, the test costing `w`: the precondition is the invariant, its
      potential the invariant potential, `Ab` the potential of the body. -/
  | while (w : Nat) (g : PExp) (Ab : Lin) (certTest certExit : PotCert) (body : PCmd) : PCmd
  /-- `x := ?` with the constraints `cs` holding afterwards, at cost `w`. -/
  | havocC (w : Nat) (x : Nat) (cs : List PExp) (cert : PotCert) : PCmd
  /-- `assume (cs)` at cost `w`. -/
  | assume (w : Nat) (cs : List PExp) (cert : PotCert) : PCmd
  /-- `while (gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body`: as `while`, after the loop only the invariant. -/
  | whileAnd (w : Nat) (gs : List PExp) (Ab : Lin) (certTest certExit : PotCert) (body : PCmd) :
      PCmd
  /-- Dead code: the precondition implies `1 ≤ 0`. -/
  | dead (cert : Nat × List Nat) (c : PCmd) : PCmd
  /-- Consequence: a stronger precondition with more potential, a weaker postcondition with
      less. -/
  | weaken (P' : List Lin) (A' : Lin) (Q' : List Lin) (B' : Lin)
      (certsP : List (Nat × List Nat)) (certA : PotCert) (certsQ : List (Nat × List Nat))
      (certB : PotCert) (c : PCmd) : PCmd

/-- The checker: `checkPot P A c Q B` accepts the triple `{P; A} c {Q; B}`. -/
def checkPot (P : List Lin) (A : Lin) : PCmd → List Lin → Lin → Bool
  | .skip cert, Q, B => decide (P = Q) && potLe P 0 B A cert
  | .assign w x a cert, Q, B =>
      decide (P = Q.map (fun e => e.subst x a)) && potLe P w (B.subst x a) A cert
  | .havoc w x cert, Q, B =>
      decide (P = Q) && Q.all (fun e => decide (coeff e.sv x = 0)) &&
        decide (coeff B.sv x = 0) && potLe P w B A cert
  | .seq c₁ mid midPot c₂, Q, B => checkPot P A c₁ mid midPot && checkPot mid midPot c₂ Q B
  | .ite w g A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      checkPot (g.toLin :: P) A₁ c₁ Q B && checkPot (g.negLin :: P) A₂ c₂ Q B &&
        potLe (g.toLin :: P) w A₁ A cert₁ && potLe (g.negLin :: P) w A₂ A cert₂
  | .while w g Ab certTest certExit body, Q, B =>
      decide (Q = g.negLin :: P) && checkPot (g.toLin :: P) Ab body P A &&
        potLe (g.toLin :: P) w Ab A certTest && potLe (g.negLin :: P) w B A certExit
  | .havocC w x cs cert, Q, B =>
      decide (Q = P ++ cs.map PExp.toLin) && P.all (fun e => decide (coeff e.sv x = 0)) &&
        decide (coeff A.sv x = 0) && potLe Q w B A cert
  | .assume w cs cert, Q, B => decide (Q = P ++ cs.map PExp.toLin) && potLe Q w B A cert
  | .whileAnd w gs Ab certTest certExit body, Q, B =>
      decide (Q = P) && checkPot (gs.map PExp.toLin ++ P) Ab body P A &&
        potLe (gs.map PExp.toLin ++ P) w Ab A certTest && potLe P w B A certExit
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .weaken P' A' Q' B' certsP certA certsQ certB c, Q, B =>
      entailsAll P P' certsP && potLe P 0 A' A certA && checkPot P' A' c Q' B' &&
        entailsAll Q' Q certsQ && potLe Q' 0 B B' certB

end ImperativeOptimization.Checker
