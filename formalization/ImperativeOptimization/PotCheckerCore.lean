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

/-- The constant `w` as a constraint expression. -/
def Lin.const (w : Int) : Lin := ⟨[], [], w⟩

/-- A potential `k + Σ max(0, e)`: a constant and the positive parts of affine expressions. -/
structure Pot where
  k : Nat
  es : List Lin
  deriving DecidableEq, Repr

instance : Coe Lin Pot := ⟨fun e => ⟨0, [e]⟩⟩

/-- `p[a/x]`. -/
def Pot.subst (p : Pot) (x : Nat) (a : PExp) : Pot := ⟨p.k, p.es.map (fun e => e.subst x a)⟩

/-- `p` does not mention `x`. -/
def Pot.free (p : Pot) (x : Nat) : Bool := p.es.all (fun e => decide (coeff e.sv x = 0))

/-- The sublists of a list. -/
def subs : List Lin → List (List Lin)
  | [] => [[]]
  | e :: l => subs l ++ (subs l).map (fun S => e :: S)

/-- `Σ e`. -/
def linSum : List Lin → Lin
  | [] => Lin.const 0
  | e :: l => e.add (linSum l)

/-- `Σ mⱼ · eⱼ` (a missing weight is `0`). -/
def wSum : List Nat → List Lin → Lin
  | m :: ms, e :: es => (e.smul m).add (wSum ms es)
  | _, _ => Lin.const 0

/-- For one sublist of the terms of `B`: a scale `n ≥ 1`, a weight `mⱼ ≤ n` for each term of
    `A`, and a Farkas certificate. -/
abbrev PotCert := List (Nat × List Nat × (Nat × List Nat))

/-- `n · (Σ_S e + w + B.k - A.k) - Σ mⱼ · Aⱼ`. -/
def potGoal (n : Nat) (ms : List Nat) (w kB : Nat) (S : List Lin) (A : Pot) : Lin :=
  (((linSum S).add (Lin.const ((w : Int) + kB - A.k))).smul n).add ((wSum ms A.es).smul (-1))

def potLeAll (P : List Lin) (w kB : Nat) (A : Pot) : List (List Lin) → PotCert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | S :: Ss, (n, ms, f) :: cs =>
      decide (0 < n) && ms.all (fun m => decide (m ≤ n)) &&
        entails1 P (potGoal n ms w kB S A) f && potLeAll P w kB A Ss cs

/-- Under `P`, `w + B ≤ A` for potentials. The sum of the positive parts of the terms of `B`
    is the largest sum of a sublist `S` of them, and `Σ μⱼ Aⱼ ≤ Σ max(0, Aⱼ)` for weights `μⱼ`
    in `[0, 1]`: for each `S`, `w + B.k + Σ_S e ≤ A.k + Σ μⱼ Aⱼ` with `μⱼ = mⱼ / n`. -/
def potLe (P : List Lin) (w : Nat) (B A : Pot) (cert : PotCert) : Bool :=
  potLeAll P w B.k A (subs B.es) cert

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
  /-- `while (gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body`: as `while`, after the loop only the
      invariant; the potential left is checked once per test that may have failed. -/
  | whileAnd (w : Nat) (gs : List PExp) (Ab : Pot) (certTest : PotCert)
      (certsExit : List PotCert) (body : PCmd) :
      PCmd
  /-- `if (g = 0) c₁ else c₂` (the two nested tests of `ACmd.iteEq`), the test costing `w`: the
      else branch written once, given the sign of `g` when it is known. -/
  | iteEq (w : Nat) (g : PExp) (sgn : Option Bool) (sgnCert : Nat × List Nat) (A₁ A₂ : Pot)
      (cert₁ cert₂ : PotCert) (c₁ c₂ : PCmd) : PCmd
  /-- A call of the function `f`, at cost `w`, whose contract bounds its cost by a constant and
      leaves every variable as it is. -/
  | call (w : Nat) (f : Nat) (cert : PotCert) : PCmd
  /-- Dead code: the precondition implies `1 ≤ 0`. -/
  | dead (cert : Nat × List Nat) (c : PCmd) : PCmd
  /-- Consequence: a stronger precondition with more potential, a weaker postcondition with
      less. -/
  | weaken (P' : List Lin) (A' : Pot) (Q' : List Lin) (B' : Pot)
      (certsP : List (Nat × List Nat)) (certA : PotCert) (certsQ : List (Nat × List Nat))
      (certB : PotCert) (c : PCmd) : PCmd

/-- The program of a certificate with potentials, as a certificate program without
    annotations: what the validation against the source compares. -/
def PCmd.erase : PCmd → ACmd
  | .skip _ => .skip
  | .assign w x a _ => .assign w x a
  | .havoc w x _ => .havoc w x
  | .seq c₁ _ _ c₂ => .seq c₁.erase [] (SB.const 0) (SB.const 0) c₂.erase
  | .ite w g _ _ _ _ c₁ c₂ => .ite w g (SB.const 0) (SB.const 0) c₁.erase c₂.erase
  | .while w g _ _ _ body => .while w g [] ⟨[], 0⟩ 1 0 [] 0 (1, []) (SB.const 0) body.erase
  | .havocC w x cs _ => .havocC w x cs
  | .assume w cs _ => .assume w cs
  | .whileAnd w gs _ _ _ body =>
      .whileAnd w gs [] ⟨[], 0⟩ 1 0 [] 0 (1, []) (SB.const 0) body.erase
  | .iteEq w g _ _ _ _ _ _ c₁ c₂ =>
      .iteEq w g none (1, []) (SB.const 0) (SB.const 0) c₁.erase c₂.erase
  | .call w f _ => .call w f [] [] [] []
  | .dead _ c => c.erase
  | .weaken _ _ _ _ _ _ _ _ c => c.erase

/-- `potLe` under `P` and the negation of each test. -/
def exitAll (P : List Lin) (w : Nat) (B A : Pot) : List PExp → List PotCert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, c :: cs => potLe (g.negLin :: P) w B A c && exitAll P w B A gs cs

/-- The checker: `checkPot Γ P A c Q B`, with the contracts `Γ` (for each function its assumed
    constant cost, or none), accepts the triple `{P; A} c {Q; B}`. -/
def checkPot (Γ : List (Option Nat)) (P : List Lin) (A : Pot) : PCmd → List Lin → Pot → Bool
  | .skip cert, Q, B => decide (P = Q) && potLe P 0 B A cert
  | .assign w x a cert, Q, B =>
      decide (P = Q.map (fun e => e.subst x a)) && potLe P w (B.subst x a) A cert
  | .havoc w x cert, Q, B =>
      decide (P = Q) && Q.all (fun e => decide (coeff e.sv x = 0)) &&
        B.free x && potLe P w B A cert
  | .seq c₁ mid midPot c₂, Q, B => checkPot Γ P A c₁ mid midPot && checkPot Γ mid midPot c₂ Q B
  | .ite w g A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      checkPot Γ (g.toLin :: P) A₁ c₁ Q B && checkPot Γ (g.negLin :: P) A₂ c₂ Q B &&
        potLe (g.toLin :: P) w A₁ A cert₁ && potLe (g.negLin :: P) w A₂ A cert₂
  | .while w g Ab certTest certExit body, Q, B =>
      decide (Q = g.negLin :: P) && checkPot Γ (g.toLin :: P) Ab body P A &&
        potLe (g.toLin :: P) w Ab A certTest && potLe (g.negLin :: P) w B A certExit
  | .havocC w x cs cert, Q, B =>
      decide (Q = P ++ cs.map PExp.toLin) && P.all (fun e => decide (coeff e.sv x = 0)) &&
        A.free x && potLe Q w B A cert
  | .assume w cs cert, Q, B => decide (Q = P ++ cs.map PExp.toLin) && potLe Q w B A cert
  | .whileAnd w gs Ab certTest certsExit body, Q, B =>
      decide (Q = P) && checkPot Γ (gs.map PExp.toLin ++ P) Ab body P A &&
        potLe (gs.map PExp.toLin ++ P) w Ab A certTest && exitAll P w B A gs certsExit
  | .iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      eqSignOk P g sgn sgnCert && checkPot Γ (nonnegLin g :: g.toLin :: P) A₁ c₁ Q B &&
        checkPot Γ (eqElse g sgn ++ P) A₂ c₂ Q B &&
        potLe (nonnegLin g :: g.toLin :: P) w A₁ A cert₁ && potLe (eqElse g sgn ++ P) w A₂ A cert₂
  | .call w f cert, Q, B => match Γ[f]? with
      | some (some c) => decide (P = Q) && potLe P (w + c) B A cert
      | _ => false
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .weaken P' A' Q' B' certsP certA certsQ certB c, Q, B =>
      entailsAll P P' certsP && potLe P 0 A' A certA && checkPot Γ P' A' c Q' B' &&
        entailsAll Q' Q certsQ && potLe Q' 0 B B' certB

end ImperativeOptimization.Checker
