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

/-- A multiplier: an affine expression over the logical variables, constant during a run. -/
structure Mult where
  lv : List Int
  c : Int
  deriving DecidableEq, Repr

def Mult.lin (M : Mult) : Lin := ⟨[], M.lv, M.c⟩

/-- A potential with multipliers `M₁, M₂, …`: `base + Σ max(0, Mᵢ) · hiᵢ` (a missing `hiᵢ` is
    `0`). For fixed values of the logical variables it is a potential like `base`. -/
structure QPot where
  base : Pot
  hi : List Pot
  deriving DecidableEq, Repr

/-- The constant potential. -/
def kq (n : Nat) : QPot := ⟨⟨n, []⟩, []⟩

instance : Coe Lin QPot := ⟨fun e => ⟨⟨0, [e]⟩, []⟩⟩
instance : Coe Pot QPot := ⟨fun p => ⟨p, []⟩⟩

def QPot.subst (p : QPot) (x : Nat) (a : PExp) : QPot :=
  ⟨p.base.subst x a, p.hi.map (fun h => h.subst x a)⟩

def QPot.free (p : QPot) (x : Nat) : Bool := p.base.free x && p.hi.all (fun h => h.free x)

/-- `dᵢ · Mᵢ`, as terms of a potential. -/
def mulTerms : List Mult → List Nat → List Lin
  | M :: Ms, d :: ds => M.lin.smul d :: mulTerms Ms ds
  | _, _ => []

/-- A certificate of `w + B ≤ A`: for each multiplier, what `hiᵢ` of `A` gives to the base
    (`dᵢ`, as `dᵢ · max(0, Mᵢ)`) and what the base gives to it (`eᵢ`); the comparisons of the
    bases and of the `hiᵢ`. -/
structure QCert where
  d : List Nat
  e : List Nat
  base : PotCert
  hi : List PotCert

/-- A certificate that uses no multiplier. -/
def qc (c : PotCert) : QCert := ⟨[], [], c, []⟩

/-- `Bᵢ + dᵢ ≤ Aᵢ + eᵢ` for each multiplier, where it is at least `1`. -/
def hiLe (P : List Lin) : List Mult → List Nat → List Nat → List Pot → List Pot →
    List PotCert → Bool
  | [], _, _, _, _, _ => true
  | M :: Ms, ds, es, Bs, As, cs =>
      potLe ((Lin.const 1).add (M.lin.smul (-1)) :: P) (ds.headD 0) (Bs.headD ⟨0, []⟩)
          ⟨(As.headD ⟨0, []⟩).k + es.headD 0, (As.headD ⟨0, []⟩).es⟩ (cs.headD []) &&
        hiLe P Ms ds.tail es.tail Bs.tail As.tail cs.tail

/-- Under `P`, `w + B ≤ A` for potentials with multipliers. -/
def qLe (Ms : List Mult) (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) : Bool :=
  decide (c.d.length ≤ Ms.length) && decide (c.e.length ≤ Ms.length) &&
    hiLe P Ms c.d c.e B.hi A.hi c.hi &&
    potLe P w ⟨B.base.k, mulTerms Ms c.e ++ B.base.es⟩ ⟨A.base.k, mulTerms Ms c.d ++ A.base.es⟩
      c.base

/-- A program annotated with assertions and potentials. -/
inductive PCmd where
  /-- `skip`, the potential before paying for the one after. -/
  | skip (cert : QCert) : PCmd
  /-- `x := a` at cost `w`. -/
  | assign (w : Nat) (x : Nat) (a : PExp) (cert : QCert) : PCmd
  /-- `x := ?` at cost `w`. -/
  | havoc (w : Nat) (x : Nat) (cert : QCert) : PCmd
  /-- `c₁ ; c₂` with the intermediate assertion and potential. -/
  | seq (c₁ : PCmd) (mid : List Lin) (midPot : QPot) (c₂ : PCmd) : PCmd
  /-- `if (g ≤ 0) c₁ else c₂`, the test costing `w`, with the potential of each branch. -/
  | ite (w : Nat) (g : PExp) (A₁ A₂ : QPot) (cert₁ cert₂ : QCert) (c₁ c₂ : PCmd) : PCmd
  /-- `while (g ≤ 0) body`, the test costing `w`: the precondition is the invariant, its
      potential the invariant potential, `Ab` the potential of the body. -/
  | while (w : Nat) (g : PExp) (Ab : QPot) (certTest certExit : QCert) (body : PCmd) : PCmd
  /-- `x := ?` with the constraints `cs` holding afterwards, at cost `w`. -/
  | havocC (w : Nat) (x : Nat) (cs : List PExp) (cert : QCert) : PCmd
  /-- `assume (cs)` at cost `w`. -/
  | assume (w : Nat) (cs : List PExp) (cert : QCert) : PCmd
  /-- `while (gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body`: as `while`, after the loop only the
      invariant; the potential left is checked once per test that may have failed. -/
  | whileAnd (w : Nat) (gs : List PExp) (Ab : QPot) (certTest : QCert)
      (certsExit : List QCert) (body : PCmd) :
      PCmd
  /-- `if (g = 0) c₁ else c₂` (the two nested tests of `ACmd.iteEq`), the test costing `w`: the
      else branch written once, given the sign of `g` when it is known. -/
  | iteEq (w : Nat) (g : PExp) (sgn : Option Bool) (sgnCert : Nat × List Nat) (A₁ A₂ : QPot)
      (cert₁ cert₂ : QCert) (c₁ c₂ : PCmd) : PCmd
  /-- A call of the function `f`, at cost `w`, whose contract bounds its cost by a constant and
      leaves every variable as it is. -/
  | call (w : Nat) (f : Nat) (cert : QCert) : PCmd
  /-- Dead code: the precondition implies `1 ≤ 0`. -/
  | dead (cert : Nat × List Nat) (c : PCmd) : PCmd
  /-- Consequence: a stronger precondition with more potential, a weaker postcondition with
      less. -/
  | weaken (P' : List Lin) (A' : QPot) (Q' : List Lin) (B' : QPot)
      (certsP : List (Nat × List Nat)) (certA : QCert) (certsQ : List (Nat × List Nat))
      (certB : QCert) (c : PCmd) : PCmd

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
def exitAll (Ms : List Mult) (P : List Lin) (w : Nat) (B A : QPot) : List PExp → List QCert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, c :: cs => qLe Ms (g.negLin :: P) w B A c && exitAll Ms P w B A gs cs

/-- The checker: `checkPot Γ Ms P A c Q B`, with the multipliers `Ms` and the contracts `Γ` (for each function its assumed
    constant cost, or none), accepts the triple `{P; A} c {Q; B}`. -/
def checkPot (Γ : List (Option Nat)) (Ms : List Mult) (P : List Lin) (A : QPot) :
    PCmd → List Lin → QPot → Bool
  | .skip cert, Q, B => decide (P = Q) && qLe Ms P 0 B A cert
  | .assign w x a cert, Q, B =>
      decide (P = Q.map (fun e => e.subst x a)) && qLe Ms P w (B.subst x a) A cert
  | .havoc w x cert, Q, B =>
      decide (P = Q) && Q.all (fun e => decide (coeff e.sv x = 0)) &&
        B.free x && qLe Ms P w B A cert
  | .seq c₁ mid midPot c₂, Q, B => checkPot Γ Ms P A c₁ mid midPot && checkPot Γ Ms mid midPot c₂ Q B
  | .ite w g A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      checkPot Γ Ms (g.toLin :: P) A₁ c₁ Q B && checkPot Γ Ms (g.negLin :: P) A₂ c₂ Q B &&
        qLe Ms (g.toLin :: P) w A₁ A cert₁ && qLe Ms (g.negLin :: P) w A₂ A cert₂
  | .while w g Ab certTest certExit body, Q, B =>
      decide (Q = g.negLin :: P) && checkPot Γ Ms (g.toLin :: P) Ab body P A &&
        qLe Ms (g.toLin :: P) w Ab A certTest && qLe Ms (g.negLin :: P) w B A certExit
  | .havocC w x cs cert, Q, B =>
      decide (Q = P ++ cs.map PExp.toLin) && P.all (fun e => decide (coeff e.sv x = 0)) &&
        A.free x && qLe Ms Q w B A cert
  | .assume w cs cert, Q, B => decide (Q = P ++ cs.map PExp.toLin) && qLe Ms Q w B A cert
  | .whileAnd w gs Ab certTest certsExit body, Q, B =>
      decide (Q = P) && checkPot Γ Ms (gs.map PExp.toLin ++ P) Ab body P A &&
        qLe Ms (gs.map PExp.toLin ++ P) w Ab A certTest && exitAll Ms P w B A gs certsExit
  | .iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      eqSignOk P g sgn sgnCert && checkPot Γ Ms (nonnegLin g :: g.toLin :: P) A₁ c₁ Q B &&
        checkPot Γ Ms (eqElse g sgn ++ P) A₂ c₂ Q B &&
        qLe Ms (nonnegLin g :: g.toLin :: P) w A₁ A cert₁ && qLe Ms (eqElse g sgn ++ P) w A₂ A cert₂
  | .call w f cert, Q, B => match Γ[f]? with
      | some (some c) => decide (P = Q) && qLe Ms P (w + c) B A cert
      | _ => false
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .weaken P' A' Q' B' certsP certA certsQ certB c, Q, B =>
      entailsAll P P' certsP && qLe Ms P 0 A' A certA && checkPot Γ Ms P' A' c Q' B' &&
        entailsAll Q' Q certsQ && qLe Ms Q' 0 B B' certB

end ImperativeOptimization.Checker
