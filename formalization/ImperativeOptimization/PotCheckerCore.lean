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
value is `max(0, ·)`, plus a constant outside the maximum (`Pot`). Where the rule needs
`w + B ≤ A` (the command costs `w` and leaves `B` of the potential `A`), Farkas certificates
prove it under the assertion (`potLe`). A potential
may be left to what follows, which bounds a nest whose inner loop consumes what the outer
loop provides (an amortised bound, where a bound per iteration multiplied by the number of
iterations is a product). No mathlib: compiled into the checker program.
-/

namespace ImperativeOptimization.Checker

/-- Two Farkas certificates: for `B + w - A ≤ 0` and for `w - A ≤ 0` (with the constants of
    the potentials, `potGoal`, `potFloor`). -/
abbrev PotCert := (Nat × List Nat) × (Nat × List Nat)

/-- The constant `w` as a constraint expression. -/
def Lin.const (w : Int) : Lin := ⟨[], [], w⟩

/-- A potential `k + max(0, e)`: a constant outside the maximum and an affine expression. A
    program whose cost is a constant where its loops do not run and grows with an input
    where they do needs the constant outside (`max(0, e)` alone is `0` for some input). -/
structure Pot where
  k : Nat
  e : Lin
  deriving DecidableEq, Repr

instance : Coe Lin Pot := ⟨fun e => ⟨0, e⟩⟩

/-- `p[a/x]`. -/
def Pot.subst (p : Pot) (x : Nat) (a : PExp) : Pot := ⟨p.k, p.e.subst x a⟩

/-- `B.e + (w + B.k - A.k) - A.e`. -/
def potGoal (w : Nat) (B A : Pot) : Lin :=
  (B.e.add (Lin.const ((w : Int) + B.k - A.k))).add (A.e.smul (-1))

/-- `(w + B.k - A.k) - A.e`. -/
def potFloor (w : Nat) (B A : Pot) : Lin := (Lin.const ((w : Int) + B.k - A.k)).add (A.e.smul (-1))

/-- Under `P`, `w + B.k + max(0, B.e) ≤ A.k + max(0, A.e)`: either `B.e + w + B.k ≤ A.k + A.e`
    or `B.e ≤ 0` (the maximum of `B` is `0`), and either `w + B.k ≤ A.k` (then the maximum of
    `A` may be `0`) or `w + B.k ≤ A.k + A.e`. With `k = 0` and the first forms: `B + w ≤ A`,
    and `w ≤ A` unless `w = 0`. -/
def potLe (P : List Lin) (w : Nat) (B A : Pot) (cert : PotCert) : Bool :=
  (entails1 P (potGoal w B A) cert.1 || entails1 P B.e cert.1) &&
    (decide (w + B.k ≤ A.k) || entails1 P (potFloor w B A) cert.2)

/-- A program annotated with assertions and potentials. -/
inductive PCmd where
  /-- `skip`, the potential before paying for the one after. -/
  | skip (cert : PotCert) : PCmd
  /-- `x := a` at cost `w`. -/
  | assign (w : Nat) (x : Nat) (a : PExp) (cert : PotCert) : PCmd
  /-- `x := ?` at cost `w`. -/
  | havoc (w : Nat) (x : Nat) (cert : PotCert) : PCmd
  /-- `c₁ ; c₂` with the intermediate assertion and potential. -/
  | seq (c₁ : PCmd) (mid : List Lin) (midPot : Pot) (c₂ : PCmd) : PCmd
  /-- `if (g ≤ 0) c₁ else c₂`, the test costing `w`, with the potential of each branch. -/
  | ite (w : Nat) (g : PExp) (A₁ A₂ : Pot) (cert₁ cert₂ : PotCert) (c₁ c₂ : PCmd) : PCmd
  /-- `while (g ≤ 0) body`, the test costing `w`: the precondition is the invariant, its
      potential the invariant potential, `Ab` the potential of the body. -/
  | while (w : Nat) (g : PExp) (Ab : Pot) (certTest certExit : PotCert) (body : PCmd) : PCmd
  /-- `x := ?` with the constraints `cs` holding afterwards, at cost `w`. -/
  | havocC (w : Nat) (x : Nat) (cs : List PExp) (cert : PotCert) : PCmd
  /-- `assume (cs)` at cost `w`. -/
  | assume (w : Nat) (cs : List PExp) (cert : PotCert) : PCmd
  /-- `while (gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body`: as `while`, after the loop only the invariant. -/
  | whileAnd (w : Nat) (gs : List PExp) (Ab : Pot) (certTest certExit : PotCert) (body : PCmd) :
      PCmd
  /-- Dead code: the precondition implies `1 ≤ 0`. -/
  | dead (cert : Nat × List Nat) (c : PCmd) : PCmd
  /-- Consequence: a stronger precondition with more potential, a weaker postcondition with
      less. -/
  | weaken (P' : List Lin) (A' : Pot) (Q' : List Lin) (B' : Pot)
      (certsP : List (Nat × List Nat)) (certA : PotCert) (certsQ : List (Nat × List Nat))
      (certB : PotCert) (c : PCmd) : PCmd

/-- The checker: `checkPot P A c Q B` accepts the triple `{P; A} c {Q; B}`. -/
def checkPot (P : List Lin) (A : Pot) : PCmd → List Lin → Pot → Bool
  | .skip cert, Q, B => decide (P = Q) && potLe P 0 B A cert
  | .assign w x a cert, Q, B =>
      decide (P = Q.map (fun e => e.subst x a)) && potLe P w (B.subst x a) A cert
  | .havoc w x cert, Q, B =>
      decide (P = Q) && Q.all (fun e => decide (coeff e.sv x = 0)) &&
        decide (coeff B.e.sv x = 0) && potLe P w B A cert
  | .seq c₁ mid midPot c₂, Q, B => checkPot P A c₁ mid midPot && checkPot mid midPot c₂ Q B
  | .ite w g A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      checkPot (g.toLin :: P) A₁ c₁ Q B && checkPot (g.negLin :: P) A₂ c₂ Q B &&
        potLe (g.toLin :: P) w A₁ A cert₁ && potLe (g.negLin :: P) w A₂ A cert₂
  | .while w g Ab certTest certExit body, Q, B =>
      decide (Q = g.negLin :: P) && checkPot (g.toLin :: P) Ab body P A &&
        potLe (g.toLin :: P) w Ab A certTest && potLe (g.negLin :: P) w B A certExit
  | .havocC w x cs cert, Q, B =>
      decide (Q = P ++ cs.map PExp.toLin) && P.all (fun e => decide (coeff e.sv x = 0)) &&
        decide (coeff A.e.sv x = 0) && potLe Q w B A cert
  | .assume w cs cert, Q, B => decide (Q = P ++ cs.map PExp.toLin) && potLe Q w B A cert
  | .whileAnd w gs Ab certTest certExit body, Q, B =>
      decide (Q = P) && checkPot (gs.map PExp.toLin ++ P) Ab body P A &&
        potLe (gs.map PExp.toLin ++ P) w Ab A certTest && potLe P w B A certExit
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .weaken P' A' Q' B' certsP certA certsQ certB c, Q, B =>
      entailsAll P P' certsP && potLe P 0 A' A certA && checkPot P' A' c Q' B' &&
        entailsAll Q' Q certsQ && potLe Q' 0 B B' certB

end ImperativeOptimization.Checker
