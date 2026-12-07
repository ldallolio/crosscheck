/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.CheckerCore
import ImperativeOptimization.PolyCore

/-!
# Certificates with potentials: the executable checker

The linear instance of the triples with potentials of `Language` (Paper I
`def:pot-triple`, `prop:pot-rules`): a program is annotated with assertions and with
*potentials*, affine expressions `Lin` over the program and the logical variables whose
value is `max(0, ·)`, plus a constant outside the maximum (`Pot`). Where the rule needs
`w + B ≤ A` (the command costs `w` and leaves `B` of the potential `A`), a tree of cases
with Farkas or Handelman certificates at its leaves proves it under the assertion
(`polyCheck`). A potential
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

/-- `b · p`. -/
def Pot.smul (b : Nat) (p : Pot) : Pot := ⟨b * p.k, p.es.map (fun e => e.smul b)⟩

/-- `p + q`. -/
def Pot.add (p q : Pot) : Pot := ⟨p.k + q.k, p.es ++ q.es⟩

/-- An exponential term `b ^ max(0, e) · p`, `p` a potential: a value that may be multiplied by
    `b` each time `e` decreases by one (a loop counter), the exponential potentials of Kahn and
    Hoffmann for loops. -/
structure ExpTerm where
  b : Nat
  e : Lin
  p : Pot
  deriving DecidableEq, Repr

/-- The term `0`. -/
def ExpTerm.zero : ExpTerm := ⟨1, Lin.const 0, ⟨0, []⟩⟩

def ExpTerm.subst (t : ExpTerm) (x : Nat) (a : PExp) : ExpTerm := ⟨t.b, t.e.subst x a, t.p.subst x a⟩

def ExpTerm.free (t : ExpTerm) (x : Nat) : Bool := decide (coeff t.e.sv x = 0) && t.p.free x

/-- A potential with exponential and polynomial terms:
    `base + Σ bⱼ ^ max(0, eⱼ) · pⱼ + Σ qₜ · Π max(0, f)`. -/
structure QPot where
  base : Pot
  ex : List ExpTerm
  /-- Polynomial terms `q · Π max(0, e)` (compared only by `polyCheck`). -/
  po : List (Nat × List Lin)
  deriving DecidableEq, Repr

/-- The constant potential. -/
def kq (n : Nat) : QPot := ⟨⟨n, []⟩, [], []⟩

instance : Coe Lin QPot := ⟨fun e => ⟨⟨0, [e]⟩, [], []⟩⟩
instance : Coe Pot QPot := ⟨fun p => ⟨p, [], []⟩⟩

def QPot.subst (p : QPot) (x : Nat) (a : PExp) : QPot :=
  ⟨p.base.subst x a, p.ex.map (fun t => t.subst x a), p.po.map (fun t => (t.1, t.2.map (fun e => e.subst x a)))⟩

/-- `A + B`. -/
def QPot.add (A B : QPot) : QPot := ⟨A.base.add B.base, A.ex ++ B.ex, A.po ++ B.po⟩

/-- No exponential term, and every linear form mentions no program variable outside `xs`. -/
def QPot.onlyIn (xs : List Nat) (K : QPot) : Bool :=
  K.ex.isEmpty && K.base.es.all (Checker.onlyIn xs) && K.po.all (fun t => t.2.all (Checker.onlyIn xs))

def QPot.free (p : QPot) (x : Nat) : Bool :=
  p.base.free x && p.ex.all (fun t => t.free x) && p.po.all (fun t => t.2.all (fun e => decide (coeff e.sv x = 0)))

/-- A potential without exponential terms as a polynomial potential: its base and polynomial
    terms, each `max(0, ·)` a factor; the terms of coefficient `0` left out (their factors need
    no sign). -/
def QPot.toPP (A : QPot) : PPot :=
  ⟨A.base.k, (A.base.es.map (fun e => (1, [e])) ++ A.po).filter (fun t => t.1 != 0)⟩

/-- A potential `k + Σ max(0, e)` as a polynomial potential. -/
def Pot.toPP (A : Pot) : PPot := QPot.toPP ⟨A, [], []⟩

/-- Under `P`, `w + B ≤ A` for potentials `k + Σ max(0, e)`, by a tree of cases (`polyCheck`). -/
def potLeT (P : List Lin) (w : Nat) (B A : Pot) (t : CaseTree) : Bool :=
  polyCheck P w B.toPP A.toPP [] t

/-- How the `j`-th exponential term of `B` is compared with the `j`-th of `A`.
    `cmp step ce c1 cp`: the same base `b ≥ 1`; `e_B ≤ e_A` (`step` false) or `e_B ≤ e_A - 1`
    and `e_A ≥ 1` (`step` true, certificates `ce`, `c1`); `p_B ≤ p_A`, or `p_B ≤ b · p_A` after a
    step (`cp`, a tree of cases): the term of `B` is at most that of `A`.
    `split relA relB`: `A`'s term counts as its `p` in `A`'s base (`relA`; at least that, as
    `b ≥ 1`) or not at all; `B`'s term counts as `b ^ E · p_B` in `B`'s base when `e_B ≤ E`
    (`relB = some (E, ce)`), or is `0` (`p_B = 0`). -/
inductive ExCert where
  | cmp (step : Bool) (ce c1 : Nat × List Nat) (cp : CaseTree)
  | split (relA : Bool) (relB : Option (Nat × (Nat × List Nat)))
  deriving Repr

/-- A certificate of `w + B ≤ A`: the comparison of the whole potentials as polynomials
    (`poly`, `polyCheck`), or, with exponential terms, one comparison per exponential term (`ex`)
    and the comparison of the linear parts (`base`, a tree of cases). -/
structure QCert where
  base : CaseTree
  ex : List ExCert
  poly : Option CaseTree

/-- A certificate of potentials without exponential terms: one tree of cases. -/
def qc (t : CaseTree) : QCert := ⟨t, [], some t⟩

/-- One exponential term of `B` against one of `A`. -/
def exOne (P : List Lin) (tB tA : ExpTerm) : ExCert → Bool
  | .cmp step ce c1 cp =>
      decide (tB.b = tA.b) && decide (1 ≤ tA.b) &&
        entails1 P ((tB.e.add (tA.e.smul (-1))).add (Lin.const (if step then 1 else 0))) ce &&
        (!step || entails1 P ((Lin.const 1).add (tA.e.smul (-1))) c1) &&
        potLeT P 0 tB.p (if step then tA.p.smul tA.b else tA.p) cp
  | .split relA relB =>
      (!relA || decide (1 ≤ tA.b)) &&
        match relB with
        | some (E, ce) => decide (1 ≤ tB.b) && entails1 P (tB.e.add (Lin.const (-(E : Int)))) ce
        | none => decide (tB.p = ⟨0, []⟩)

/-- The exponential terms of `B` against those of `A`, one certificate per position (a missing
    term is `0`). -/
def exLe (P : List Lin) : List ExpTerm → List ExpTerm → List ExCert → Bool
  | Bs, _, [] => decide (Bs = [])
  | Bs, As, c :: cs => exOne P (Bs.headD .zero) (As.headD .zero) c && exLe P Bs.tail As.tail cs

/-- What `A`'s term `t` gives to `A`'s base under `c`: its `p` (`split true _`), or nothing. -/
def ExCert.relA (c : ExCert) (t : ExpTerm) : Pot :=
  match c with
  | .split true _ => t.p
  | _ => ⟨0, []⟩

/-- What `B`'s term `t` adds to `B`'s base under `c`: `b ^ E · p` (`split _ (some (E, _))`), or
    nothing. -/
def ExCert.relB (c : ExCert) (t : ExpTerm) : Pot :=
  match c with
  | .split _ (some (E, _)) => t.p.smul (t.b ^ E)
  | _ => ⟨0, []⟩

/-- What the exponential terms of `A` give to `A`'s base. -/
def exRelA : List ExpTerm → List ExCert → Pot
  | _, [] => ⟨0, []⟩
  | As, c :: cs => Pot.add (c.relA (As.headD .zero)) (exRelA As.tail cs)

/-- What the exponential terms of `B` add to `B`'s base. -/
def exRelB : List ExpTerm → List ExCert → Pot
  | _, [] => ⟨0, []⟩
  | Bs, c :: cs => Pot.add (c.relB (Bs.headD .zero)) (exRelB Bs.tail cs)

/-- The exponential terms compared one by one, then the linear parts with what the exponential
    terms give to them. -/
def qLeExp (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) : Bool :=
  exLe P B.ex A.ex c.ex &&
    potLeT P w ⟨B.base.k + (exRelB B.ex c.ex).k, B.base.es ++ (exRelB B.ex c.ex).es⟩
      ⟨A.base.k + (exRelA A.ex c.ex).k, A.base.es ++ (exRelA A.ex c.ex).es⟩ c.base

/-- Under `P`, `w + B ≤ A`: the whole potentials as polynomials (`c.poly`; without exponential
    terms), or the exponential terms and the linear parts (`B` without polynomial terms; those of
    `A` are left out, as they are at least `0`). -/
def qLe (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) : Bool :=
  match c.poly with
  | some tree => B.ex.isEmpty && A.ex.isEmpty && polyCheck P w B.toPP A.toPP [] tree
  | none => B.po.isEmpty && qLeExp P w B A c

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
  /-- A call of the function `f`, at cost `w`, with the callee's summary (Lean `FunCert`):
      `inst` gives the callee's logical variables (the values of its parameters) as expressions
      of the program variables, `preCerts` prove the callee's precondition from `P`. The
      callee's bound at the arguments is paid by the potential, as polynomial terms. -/
  | call (w : Nat) (f : Nat) (inst : List PExp) (preCerts : List (Nat × List Nat)) (cert : QCert) : PCmd
  /-- `c`, then the variables `xs` put back to their values before it (a call of a function that
      may run again during the call: the caller's own locals are its own in C). `c` goes from
      the potential `A₀` to `Q₀` and `B₀`; the part `K` of the potential, over `xs` only, is
      set aside before `c` and is the same after the frame. -/
  | frame (xs : List Nat) (Q₀ : List Lin) (A₀ B₀ K : QPot) (cert : QCert) (c : PCmd) : PCmd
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
  | .call w f inst _ _ => .call w f inst [] [] []
  | .frame xs _ _ _ _ _ c => .frame xs c.erase
  | .dead _ c => c.erase
  | .weaken _ _ _ _ _ _ _ _ c => c.erase

/-- A summary with its bound multiplied by `d` (the contracts of a certificate with a divisor). -/
def FunCert.scaleB (d : Nat) (F : FunCert) : FunCert := { F with bound := F.bound.smul d }

/-- Every cost of the program multiplied by `d` (a certificate with a divisor: it proves
    `d · cost ≤ potential`; theorem `PotScale.scaled_cost_le`). -/
def PCmd.scaleW (d : Nat) : PCmd → PCmd
  | .skip c => .skip c
  | .assign w x a c => .assign (d * w) x a c
  | .havoc w x c => .havoc (d * w) x c
  | .seq c₁ m mp c₂ => .seq (c₁.scaleW d) m mp (c₂.scaleW d)
  | .ite w g A₁ A₂ k₁ k₂ c₁ c₂ => .ite (d * w) g A₁ A₂ k₁ k₂ (c₁.scaleW d) (c₂.scaleW d)
  | .while w g Ab kt ke body => .while (d * w) g Ab kt ke (body.scaleW d)
  | .havocC w x cs c => .havocC (d * w) x cs c
  | .assume w cs c => .assume (d * w) cs c
  | .whileAnd w gs Ab kt ks body => .whileAnd (d * w) gs Ab kt ks (body.scaleW d)
  | .iteEq w g sg sc A₁ A₂ k₁ k₂ c₁ c₂ => .iteEq (d * w) g sg sc A₁ A₂ k₁ k₂ (c₁.scaleW d) (c₂.scaleW d)
  | .call w f inst pc c => .call (d * w) f inst pc c
  | .frame xs Q A₀ B₀ K cert c => .frame xs Q A₀ B₀ K cert (c.scaleW d)
  | .dead k c => .dead k (c.scaleW d)
  | .weaken P A Q B kP kA kQ kB c => .weaken P A Q B kP kA kQ kB (c.scaleW d)

/-- The `j`-th argument of a call as a constraint expression (`0` past the end). -/
def argLin : List PExp → Nat → Lin
  | [], _ => Lin.const 0
  | p :: _, 0 => ⟨p.sv, [], p.c⟩
  | _ :: ps, j + 1 => argLin ps j

/-- The linear terms of a callee's bound at the arguments: `co[i] · max(0, argument i + j)`. -/
def coTerms : List Nat → List PExp → Nat → List (Nat × List Lin)
  | [], _, _ => []
  | a :: co, inst, j => (a, [argLin inst j]) :: coTerms co inst (j + 1)

/-- The quadratic terms of a callee's bound at the arguments. -/
def qTerms (q : List (Nat × Nat × Nat)) (inst : List PExp) : List (Nat × List Lin) :=
  q.map (fun t => (t.1, [argLin inst t.2.1, argLin inst t.2.2]))

/-- `B` plus a callee's bound `b` at the arguments `inst`, as polynomial terms. -/
def QPot.addCall (B : QPot) (b : SB) (inst : List PExp) : QPot :=
  ⟨⟨B.base.k + b.c, B.base.es⟩, B.ex, B.po ++ coTerms b.co inst 0 ++ qTerms b.q inst⟩

/-- `qLe` under `P` and the negation of each test. -/
def exitAll (P : List Lin) (w : Nat) (B A : QPot) : List PExp → List QCert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, c :: cs => qLe (g.negLin :: P) w B A c && exitAll P w B A gs cs

/-- `1 - rk ≤ 0`: the rank of the caller (over logical variables only) is at least `1` where it
    calls a function of its recursive group. -/
def rankPos (rk : Lin) : Lin := ⟨[], vsmul (-1) rk.lv, 1 - rk.c⟩

/-- `rk(args) - cur + 1 ≤ 0`: the rank `rk` of the callee at the arguments is below the rank
    `cur` of the caller. -/
def rankDec (rk cur : Lin) (inst : List PExp) : Lin :=
  let a := rk.inst inst
  ⟨a.sv, vsmul (-1) cur.lv, a.c - cur.c + 1⟩

/-- A recursive group: its functions with their ranks, and the rank of the function checked. -/
abbrev RecCtx := List (Nat × Lin) × Lin

/-- The goals of a call of `f` beyond its precondition: if `f` is in the recursive group of the
    function checked, the rank must fall. -/
def rankGoals : Option RecCtx → Nat → List PExp → List Lin
  | some (grp, cur), f, inst => match grp.lookup f with
    | some rk => [rankPos cur, rankDec rk cur inst]
    | none => []
  | none, _, _ => []

/-- The variables a program may modify (for a call: the callee's declared ones). -/
def PCmd.writes (Γ : List (Option FunCert)) : PCmd → List Nat
  | .skip _ => []
  | .assign _ x _ _ => [x]
  | .havoc _ x _ => [x]
  | .seq c₁ _ _ c₂ => c₁.writes Γ ++ c₂.writes Γ
  | .ite _ _ _ _ _ _ c₁ c₂ => c₁.writes Γ ++ c₂.writes Γ
  | .while _ _ _ _ _ body => body.writes Γ
  | .havocC _ x _ _ => [x]
  | .assume _ _ _ => []
  | .whileAnd _ _ _ _ _ body => body.writes Γ
  | .iteEq _ _ _ _ _ _ _ _ c₁ c₂ => c₁.writes Γ ++ c₂.writes Γ
  | .call _ f _ _ _ => match Γ[f]? with
    | some (some F) => F.mods
    | _ => []
  | .frame xs _ _ _ _ _ c => (c.writes Γ).filter (fun x => !decide (x ∈ xs))
  | .dead _ c => c.writes Γ
  | .weaken _ _ _ _ _ _ _ _ c => c.writes Γ

/-- The checker: `checkPotR self Γ P A c Q B`, with the summaries `Γ` of the functions that
    calls may refer to (none: not callable), accepts the triple `{P; A} c {Q; B}`. With
    `self = (grp, cur)`, the function checked belongs to the recursive group `grp` with the rank
    `cur`, and its calls of the group must lower the rank (theorem `recGroup_sound`). -/
def checkPotR (self : Option RecCtx) (Γ : List (Option FunCert)) (P : List Lin) (A : QPot) :
    PCmd → List Lin → QPot → Bool
  | .skip cert, Q, B => decide (P = Q) && qLe P 0 B A cert
  | .assign w x a cert, Q, B =>
      decide (P = Q.map (fun e => e.subst x a)) && qLe P w (B.subst x a) A cert
  | .havoc w x cert, Q, B =>
      decide (P = Q) && Q.all (fun e => decide (coeff e.sv x = 0)) &&
        B.free x && qLe P w B A cert
  | .seq c₁ mid midPot c₂, Q, B =>
      checkPotR self Γ P A c₁ mid midPot && checkPotR self Γ mid midPot c₂ Q B
  | .ite w g A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      checkPotR self Γ (g.toLin :: P) A₁ c₁ Q B && checkPotR self Γ (g.negLin :: P) A₂ c₂ Q B &&
        qLe (g.toLin :: P) w A₁ A cert₁ && qLe (g.negLin :: P) w A₂ A cert₂
  | .while w g Ab certTest certExit body, Q, B =>
      decide (Q = g.negLin :: P) && checkPotR self Γ (g.toLin :: P) Ab body P A &&
        qLe (g.toLin :: P) w Ab A certTest && qLe (g.negLin :: P) w B A certExit
  | .havocC w x cs cert, Q, B =>
      decide (Q = P ++ cs.map PExp.toLin) && P.all (fun e => decide (coeff e.sv x = 0)) &&
        A.free x && qLe Q w B A cert
  | .assume w cs cert, Q, B => decide (Q = P ++ cs.map PExp.toLin) && qLe Q w B A cert
  | .whileAnd w gs Ab certTest certsExit body, Q, B =>
      decide (Q = P) && checkPotR self Γ (gs.map PExp.toLin ++ P) Ab body P A &&
        qLe (gs.map PExp.toLin ++ P) w Ab A certTest && exitAll P w B A gs certsExit
  | .iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      eqSignOk P g sgn sgnCert && checkPotR self Γ (nonnegLin g :: g.toLin :: P) A₁ c₁ Q B &&
        checkPotR self Γ (eqElse g sgn ++ P) A₂ c₂ Q B &&
        qLe (nonnegLin g :: g.toLin :: P) w A₁ A cert₁ && qLe (eqElse g sgn ++ P) w A₂ A cert₂
  | .call w f inst preCerts cert, Q, B => match Γ[f]? with
      | some (some F) =>
          entailsAll P (F.pre.map (fun e => e.inst inst) ++ rankGoals self f inst) preCerts &&
          decide (Q = frameOf F.mods P) && F.mods.all (fun x => B.free x) &&
          qLe P w (B.addCall F.bound inst) A cert
      | _ => false
  -- after the frame, the facts of `c`'s postcondition that do not mention `xs`, and the facts
  -- known before over `xs` only; the potential left by `c` must not mention `xs`, and the part
  -- `K` over `xs` only is paid before and kept after
  | .frame xs Q₀ A₀ B₀ K cert c, Q, B =>
      checkPotR self Γ P A₀ c Q₀ B₀ && xs.all (fun x => B₀.free x) && K.onlyIn xs &&
        decide (Q = frameOf xs Q₀ ++ keptOf xs P) && decide (B = B₀.add K) &&
        qLe P 0 (A₀.add K) A cert
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .weaken P' A' Q' B' certsP certA certsQ certB c, Q, B =>
      entailsAll P P' certsP && qLe P 0 A' A certA && checkPotR self Γ P' A' c Q' B' &&
        entailsAll Q' Q certsQ && qLe Q' 0 B B' certB

/-- The terms `a · max(0, γⱼ)` of a symbolic bound, from `γ_j0` on. -/
def coT : List Nat → Nat → List (Nat × List Lin)
  | [], _ => []
  | a :: co, j => (a, [⟨[], unit j, 0⟩]) :: coT co (j + 1)

/-- A symbolic bound (over the logical variables) as a potential. -/
def sbPot (b : SB) : QPot :=
  ⟨⟨b.c, []⟩, [], coT b.co 0 ++ b.q.map (fun t => (t.1, [⟨[], unit t.2.1, 0⟩, ⟨[], unit t.2.2, 0⟩]))⟩

/-- The certificate of one function of a recursive group: its index, its rank, its body with its
    precondition, potentials and postcondition; `boundCert` shows the potential at the entry at
    most the summary's bound, `postCerts` the summary's postcondition from the body's. -/
structure RecCert where
  idx : Nat
  rank : Lin
  pot : QPot
  post : List Lin
  potAfter : QPot
  body : PCmd
  boundCert : QCert
  postCerts : List (Nat × List Nat)

/-- One function of a recursive group: its summary in `Γ` (its precondition the certificate's),
    its body checked with the group's ranks, the potential at most the bound, the postcondition,
    the variables written among the summary's; its rank over the logical variables only and the
    one of `grp`. -/
def recCertOk (Γ : List (Option FunCert)) (grp : List (Nat × Lin)) (rc : RecCert) : Bool :=
  match Γ[rc.idx]? with
  | some (some F) =>
      checkPotR (some (grp, rc.rank)) Γ F.pre rc.pot rc.body rc.post rc.potAfter &&
      qLe F.pre 0 rc.pot (sbPot F.bound) rc.boundCert && entailsAll rc.post F.post rc.postCerts &&
      (rc.body.writes Γ).all (fun x => decide (x ∈ F.mods)) && decide (rc.rank.sv = []) &&
      decide (grp.lookup rc.idx = some rc.rank)
  | _ => false

/-- A recursive group: every certificate accepted, every function of the group certified. -/
def recGroupOk (Γ : List (Option FunCert)) (grp : List (Nat × Lin)) (rcs : List RecCert) : Bool :=
  rcs.all (recCertOk Γ grp) && grp.all (fun g => rcs.any (fun rc => rc.idx == g.1))

/-- The checker without recursion. -/
def checkPot (Γ : List (Option FunCert)) (P : List Lin) (A : QPot) (c : PCmd) (Q : List Lin)
    (B : QPot) : Bool :=
  checkPotR none Γ P A c Q B

end ImperativeOptimization.Checker
