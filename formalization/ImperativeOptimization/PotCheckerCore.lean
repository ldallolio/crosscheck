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

/-- A product of multipliers `M_{i₁} ⋯ M_{iₙ}` (their indices; at least two) times a potential:
    `Π max(0, M_{iₖ}) · p`. -/
structure MonoPot where
  ms : List Nat
  p : Pot
  deriving DecidableEq, Repr

def MonoPot.subst (m : MonoPot) (x : Nat) (a : PExp) : MonoPot := ⟨m.ms, m.p.subst x a⟩

/-- A potential with multipliers `M₁, M₂, …`, exponential terms and products of multipliers:
    `base + Σ max(0, Mᵢ) · hiᵢ + Σ bⱼ ^ max(0, eⱼ) · pⱼ + Σ Π max(0, M) · pₜ` (a missing `hiᵢ` is
    `0`). For fixed values of the logical variables and without exponential terms it is a
    potential like `base`. -/
structure QPot where
  base : Pot
  hi : List Pot
  ex : List ExpTerm
  mo : List MonoPot
  /-- Polynomial terms `q · Π max(0, e)` (compared only by `polyCheck`). -/
  po : List (Nat × List Lin)
  deriving DecidableEq, Repr

/-- The constant potential. -/
def kq (n : Nat) : QPot := ⟨⟨n, []⟩, [], [], [], []⟩

instance : Coe Lin QPot := ⟨fun e => ⟨⟨0, [e]⟩, [], [], [], []⟩⟩
instance : Coe Pot QPot := ⟨fun p => ⟨p, [], [], [], []⟩⟩

def QPot.subst (p : QPot) (x : Nat) (a : PExp) : QPot :=
  ⟨p.base.subst x a, p.hi.map (fun h => h.subst x a), p.ex.map (fun t => t.subst x a),
    p.mo.map (fun m => m.subst x a), p.po.map (fun t => (t.1, t.2.map (fun e => e.subst x a)))⟩

def QPot.free (p : QPot) (x : Nat) : Bool :=
  p.base.free x && p.hi.all (fun h => h.free x) && p.ex.all (fun t => t.free x) &&
    p.mo.all (fun m => m.p.free x) && p.po.all (fun t => t.2.all (fun e => decide (coeff e.sv x = 0)))

/-- `dᵢ · Mᵢ`, as terms of a potential. -/
def mulTerms : List Mult → List Nat → List Lin
  | M :: Ms, d :: ds => M.lin.smul d :: mulTerms Ms ds
  | _, _ => []

/-- How the `j`-th exponential term of `B` is compared with the `j`-th of `A`.
    `cmp step ce c1 cp`: the same base `b ≥ 1`; `e_B ≤ e_A` (`step` false) or `e_B ≤ e_A - 1`
    and `e_A ≥ 1` (`step` true, certificates `ce`, `c1`); `p_B ≤ p_A`, or `p_B ≤ b · p_A` after a
    step (`cp`): the term of `B` is at most that of `A`.
    `split relA relB`: `A`'s term counts as its `p` in `A`'s base (`relA`; at least that, as
    `b ≥ 1`) or not at all; `B`'s term counts as `b ^ E · p_B` in `B`'s base when `e_B ≤ E`
    (`relB = some (E, ce)`), or is `0` (`p_B = 0`). -/
inductive ExCert where
  | cmp (step : Bool) (ce c1 : Nat × List Nat) (cp : PotCert)
  | split (relA : Bool) (relB : Option (Nat × (Nat × List Nat)))
  deriving Repr

/-- Where a product of multipliers passes part of its potential: to the multiplied part
    `hiⱼ` of `Mⱼ`, or to the product at position `t`. -/
inductive Parent where
  | hi (j : Nat)
  | mo (t : Nat)
  deriving DecidableEq, Repr

/-- The comparison of the products at one position: `B_t + d ≤ A_t + received` where all the
    product's multipliers are at least `1`; `d` goes to `up`, the product without its last
    factor, where it is received as the term `d · M_last`. -/
structure MonoCert where
  d : Nat
  up : Parent
  c : PotCert
  deriving Repr

/-- The certificate of a missing position: gives nothing. -/
def MonoCert.none : MonoCert := ⟨0, .hi 0, []⟩

/-- A product with potential `0`. -/
def MonoPot.zero (ms : List Nat) : MonoPot := ⟨ms, ⟨0, []⟩⟩

/-- A certificate of `w + B ≤ A`: for each multiplier, what `hiᵢ` of `A` gives to the base
    (`dᵢ`, as `dᵢ · max(0, Mᵢ)`) and what the base gives to it (`eᵢ`); the comparisons of the
    bases and of the `hiᵢ`; one comparison per exponential term (`ex`); one per product of
    multipliers (`mo`). -/
structure QCert where
  d : List Nat
  e : List Nat
  base : PotCert
  hi : List PotCert
  ex : List ExCert
  mo : List MonoCert
  /-- A comparison of the whole potentials as polynomials (`polyCheck`), instead of the parts. -/
  poly : Option CaseTree

/-- A certificate that uses no multiplier. -/
def qc (c : PotCert) : QCert := ⟨[], [], c, [], [], [], none⟩

/-- One exponential term of `B` against one of `A`. -/
def exOne (P : List Lin) (tB tA : ExpTerm) : ExCert → Bool
  | .cmp step ce c1 cp =>
      decide (tB.b = tA.b) && decide (1 ≤ tA.b) &&
        entails1 P ((tB.e.add (tA.e.smul (-1))).add (Lin.const (if step then 1 else 0))) ce &&
        (!step || entails1 P ((Lin.const 1).add (tA.e.smul (-1))) c1) &&
        potLe P 0 tB.p (if step then tA.p.smul tA.b else tA.p) cp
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

/-- `Bᵢ + dᵢ ≤ Aᵢ + eᵢ` for each multiplier, where it is at least `1`. -/
def hiLe (P : List Lin) (rcv : Nat → List Lin) : Nat → List Mult → List Nat → List Nat →
    List Pot → List Pot → List PotCert → Bool
  | _, [], _, _, _, _, _ => true
  | j, M :: Ms, ds, es, Bs, As, cs =>
      potLe ((Lin.const 1).add (M.lin.smul (-1)) :: P) (ds.headD 0) (Bs.headD ⟨0, []⟩)
          ⟨(As.headD ⟨0, []⟩).k + es.headD 0, (As.headD ⟨0, []⟩).es ++ rcv j⟩ (cs.headD []) &&
        hiLe P rcv (j + 1) Ms ds.tail es.tail Bs.tail As.tail cs.tail

/-- The multiplier at index `i` (`0` beyond the list). -/
def multAt (Ms : List Mult) (i : Nat) : Mult := Ms.getD i ⟨[], 0⟩

/-- The product at position `t` (none beyond the list: the empty product with potential `0`). -/
def monoAt (ts : List MonoPot) (t : Nat) : MonoPot := ts.getD t (MonoPot.zero [])

/-- What the products give to `p`: for each product at a position `t < cs.length` whose
    certificate sends its `d` to `p`, the term `d · M_last` (`M_last` its last factor). -/
def recvTerms (Ms : List Mult) (As : List MonoPot) (cs : List MonoCert) (p : Parent) : List Lin :=
  (List.range cs.length).filterMap fun t =>
    let c := cs.getD t MonoCert.none
    if c.up = p then some ((multAt Ms ((monoAt As t).ms.getLastD 0)).lin.smul c.d) else none

/-- The products of `B` against those of `A`, position by position: the same multipliers, at
    least two, the parent the product without its last factor (a part `hiⱼ` or an earlier
    product), and `B_t + d ≤ A_t + received` where all the multipliers are at least `1`. -/
def moLe (Ms : List Mult) (P : List Lin) (Bs As : List MonoPot) (cs : List MonoCert) : Bool :=
  decide (Bs.length ≤ cs.length) &&
    (List.range cs.length).all fun t =>
      let c := cs.getD t MonoCert.none
      let tA := monoAt As t
      let tB := Bs.getD t (MonoPot.zero tA.ms)
      decide (tB.ms = tA.ms) && decide (2 ≤ tA.ms.length) &&
        (match c.up with
          | .hi j => decide (tA.ms.dropLast = [j])
          | .mo u => decide (u < As.length) && decide ((monoAt As u).ms = tA.ms.dropLast)) &&
        potLe (tA.ms.map (fun i => (Lin.const 1).add ((multAt Ms i).lin.smul (-1))) ++ P) c.d tB.p
          ⟨tA.p.k, tA.p.es ++ recvTerms Ms As cs (.mo t)⟩ c.c

/-- A potential without exponential terms as a polynomial potential: its base, multiplied parts,
    products and polynomial terms, each `max(0, ·)` a factor; the terms of coefficient `0` left out
    (their factors need no sign). -/
def QPot.toPP (Ms : List Mult) (A : QPot) : PPot :=
  ⟨A.base.k,
    (A.base.es.map (fun e => (1, [e])) ++
    (Ms.zip A.hi).flatMap (fun (p : Mult × Pot) => (p.2.k, [p.1.lin]) :: p.2.es.map (fun e => (1, [p.1.lin, e]))) ++
    A.mo.flatMap (fun (m : MonoPot) =>
      let fs := m.ms.map (fun i => (multAt Ms i).lin)
      (m.p.k, fs) :: m.p.es.map (fun e => (1, fs ++ [e]))) ++
    A.po).filter (fun t => t.1 != 0)⟩

/-- The parts compared one by one. -/
def qLeParts (Ms : List Mult) (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) : Bool :=
  decide (c.d.length ≤ Ms.length) && decide (c.e.length ≤ Ms.length) &&
    hiLe P (fun j => recvTerms Ms A.mo c.mo (.hi j)) 0 Ms c.d c.e B.hi A.hi c.hi &&
    moLe Ms P B.mo A.mo c.mo && exLe P B.ex A.ex c.ex &&
    potLe P w ⟨B.base.k + (exRelB B.ex c.ex).k, mulTerms Ms c.e ++ B.base.es ++ (exRelB B.ex c.ex).es⟩
      ⟨A.base.k + (exRelA A.ex c.ex).k, mulTerms Ms c.d ++ A.base.es ++ (exRelA A.ex c.ex).es⟩
      c.base

/-- Under `P`, `w + B ≤ A` for potentials with multipliers: the parts compared one by one, or the
    whole potentials as polynomials (`c.poly`; without exponential terms). -/
def qLe (Ms : List Mult) (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) : Bool :=
  match c.poly with
  | some tree => B.ex.isEmpty && A.ex.isEmpty && polyCheck P w (B.toPP Ms) (A.toPP Ms) [] tree
  | none => B.po.isEmpty && qLeParts Ms P w B A c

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
