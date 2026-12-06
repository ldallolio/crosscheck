/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/

/-!
# The certificate checker: definitions

The executable part of `Checker`, with no dependency beyond Lean's core library, so that
the checker program (`CheckerMain.lean`) can be compiled without mathlib. The proofs about
these definitions are in `ImperativeOptimization.Checker`.

`holds` (an assertion as a proposition) is also defined here because it is the meaning
of the lists of constraints the checker manipulates; it is not used by the program.
-/

namespace ImperativeOptimization.Checker

/-- Valuations of variables. -/
abbrev Env := Nat → Int

/-! ### Dense integer vectors -/

/-- `dot l f = Σᵢ l[i] * f i`. -/
def dot : List Int → Env → Int
  | [], _ => 0
  | a :: l, f => a * f 0 + dot l (fun i => f (i + 1))

/-- Componentwise sum, the shorter vector being padded with zeros. -/
def vadd : List Int → List Int → List Int
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: vadd l m

/-- Multiplication by a scalar. -/
def vsmul (k : Int) (l : List Int) : List Int := l.map (k * ·)

/-- The `i`-th unit vector. -/
def unit : Nat → List Int
  | 0 => [1]
  | i + 1 => 0 :: unit i

/-- The `i`-th coefficient (zero beyond the end). -/
def coeff (l : List Int) (i : Nat) : Int := l.getD i 0

/-- All coefficients are zero. -/
def isZero (l : List Int) : Bool := l.all (fun a => decide (a = 0))

/-- A program expression `Σ sv[i] * xᵢ + c` over the program variables. -/
structure PExp where
  sv : List Int
  c : Int
  deriving DecidableEq, Repr

/-- An affine form over program variables (`sv`) and logical variables (`lv`). As a
    constraint it means `eval ≤ 0`. -/
structure Lin where
  sv : List Int
  lv : List Int
  c : Int
  deriving DecidableEq, Repr

def PExp.eval (a : PExp) (s : Env) : Int := dot a.sv s + a.c

def Lin.eval (e : Lin) (ρ s : Env) : Int := dot e.sv s + dot e.lv ρ + e.c

/-- The guard `a ≤ 0` as a constraint. -/
def PExp.toLin (a : PExp) : Lin := ⟨a.sv, [], a.c⟩

/-- The negation of the guard `a ≤ 0` over the integers: `1 - a ≤ 0`. -/
def PExp.negLin (a : PExp) : Lin := ⟨vsmul (-1) a.sv, [], 1 - a.c⟩

def Lin.add (e f : Lin) : Lin := ⟨vadd e.sv f.sv, vadd e.lv f.lv, e.c + f.c⟩

def Lin.smul (k : Int) (e : Lin) : Lin := ⟨vsmul k e.sv, vsmul k e.lv, k * e.c⟩

/-- Substitution of the expression `a` for the program variable `x`. -/
def Lin.subst (e : Lin) (x : Nat) (a : PExp) : Lin :=
  let k := coeff e.sv x
  ⟨vadd e.sv (vsmul k (vadd a.sv (vsmul (-1) (unit x)))), e.lv, e.c + k * a.c⟩

/-- An assertion is a conjunction of constraints. -/
def holds (A : List Lin) (ρ s : Env) : Prop := ∀ e ∈ A, e.eval ρ s ≤ 0

/-- `Σᵢ lam[i] • ps[i]` (the shorter list decides the length). -/
def comb : List Nat → List Lin → Lin
  | [], _ => ⟨[], [], 0⟩
  | _ :: _, [] => ⟨[], [], 0⟩
  | k :: lam, p :: ps => (p.smul k).add (comb lam ps)

/-- A Farkas certificate `(mu, lam)` for `ps ⊢ g`: `mu > 0` and
    `mu • g - Σ lam[i] • ps[i]` is a non-positive constant. -/
def entails1 (ps : List Lin) (g : Lin) (cert : Nat × List Nat) : Bool :=
  let r := (g.smul cert.1).add ((comb cert.2 ps).smul (-1))
  decide (0 < cert.1) && isZero r.sv && isZero r.lv && decide (r.c < cert.1)

/-- One certificate per goal. -/
def entailsAll (ps : List Lin) : List Lin → List (Nat × List Nat) → Bool
  | [], [] => true
  | g :: gs, cert :: certs => entails1 ps g cert && entailsAll ps gs certs
  | _, _ => false

/-! ### Symbolic bounds -/

/-- `dotN l f = Σᵢ l[i] * max 0 (f i)`. -/
def dotN : List Nat → Env → Nat
  | [], _ => 0
  | a :: l, f => a * (f 0).toNat + dotN l (fun i => f (i + 1))

/-- Componentwise sum of natural vectors, the shorter one padded with zeros. -/
def nadd : List Nat → List Nat → List Nat
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: nadd l m

def nsmul (k : Nat) (l : List Nat) : List Nat := l.map (k * ·)

/-- Componentwise `≤`, missing coefficients being zero. -/
def nle : List Nat → List Nat → Bool
  | [], _ => true
  | a :: l, [] => decide (a = 0) && nle l []
  | a :: l, b :: m => decide (a ≤ b) && nle l m

/-- A **symbolic bound** `c + Σⱼ co[j] * max 0 γⱼ` over the logical variables `γ`. A
    function certificate states `xᵢ = γᵢ` for its parameters in its precondition, so that
    its bound is a function of the parameters (a *summary*). The coefficients are natural
    numbers, so that bounds compose by sums and componentwise comparisons. -/
structure SB where
  c : Nat
  co : List Nat
  /-- Quadratic terms `(a, i, j)`: `a * max 0 γᵢ * max 0 γⱼ` (products of parameters). -/
  q : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- `Σ a * max 0 (f i) * max 0 (f j)` over the quadratic terms. -/
def dotQ : List (Nat × Nat × Nat) → Env → Nat
  | [], _ => 0
  | (a, i, j) :: t, f => a * (f i).toNat * (f j).toNat + dotQ t f

/-- Is `l` a subsequence of `m`? -/
def qsub : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then qsub xs ys else qsub (x :: xs) ys

/-- Do the quadratic terms avoid the logical variable `j`? -/
def qfree (q : List (Nat × Nat × Nat)) (j : Nat) : Bool :=
  q.all (fun t => decide (t.2.1 ≠ j) && decide (t.2.2 ≠ j))

def SB.eval (b : SB) (ρ : Env) : Nat := b.c + dotN b.co ρ + dotQ b.q ρ
def SB.const (w : Nat) : SB := ⟨w, [], []⟩
def SB.add (a b : SB) : SB := ⟨a.c + b.c, nadd a.co b.co, a.q ++ b.q⟩
def SB.smul (k : Nat) (a : SB) : SB := ⟨k * a.c, nsmul k a.co, a.q.map (fun t => (k * t.1, t.2))⟩
/-- `a ≤ b` for every valuation, by comparing coefficients: the quadratic terms of `a`
    must be a subsequence of those of `b` (they are non-negative). -/
def SB.le (a b : SB) : Bool := decide (a.c ≤ b.c) && nle a.co b.co && qsub a.q b.q

/-- The quadratic terms of the product of two linear forms `Σ a[i] γᵢ` and `Σ b[j] γⱼ`. -/
def crossQ (a b : List Nat) : List (Nat × Nat × Nat) :=
  (List.range a.length).foldr
    (fun i acc => (List.range b.length).map (fun j => (a.getD i 0 * b.getD j 0, i, j)) ++ acc) []

/-- The product of two linear bounds (`q = []`): a bound with quadratic terms. -/
def SB.mul (a b : SB) : SB :=
  ⟨a.c * b.c, nadd (nsmul a.c b.co) (nsmul b.c a.co), crossQ a.co b.co⟩

/-- `Σⱼ k[j] • bs[j]` (the shorter list decides the length). -/
def SB.comb : List Nat → List SB → SB
  | [], _ => SB.const 0
  | _ :: _, [] => SB.const 0
  | k :: ks, b :: bs => (b.smul k).add (SB.comb ks bs)

/-- The coefficient `j` of a natural vector (zero beyond the end). -/
def ncoeff (l : List Nat) (j : Nat) : Nat := l.getD j 0

/-- The bound a loop node requires. Either the entry bound `k + Σ kl[j] γⱼ` of the
    potential is symbolic and the body bound `Wb` is a constant, or the entry bound is a
    constant and the body bound may be symbolic; in both cases `B` must dominate
    `⌊K/d⌋ (w + Wb) + w`. -/
def loopBoundOk (w d : Nat) (k : Int) (kl : List Nat) (Wb B : SB) : Bool :=
  (kl.all (· = 0) &&
    SB.le ((SB.smul (k / d).toNat ((SB.const w).add Wb)).add (SB.const w)) B) ||
  (Wb.co.all (· = 0) && decide (Wb.q = []) && decide (w ≤ B.c) &&
    decide (((w + Wb.c : Nat) : Int) * k ≤ (d : Int) * ((B.c : Int) - w)) &&
    nle (nsmul (w + Wb.c) kl) (nsmul d B.co)) ||
  -- symbolic entry bound and symbolic (linear) body bound, decrease 1: a product
  (decide (d = 1) && decide (Wb.q = []) &&
    SB.le ((SB.mul ((SB.const w).add Wb) ⟨k.toNat, kl, []⟩).add (SB.const w)) B)

/-- **Amortised (triangular) loops**: twice the bound of a loop with a constant entry
    bound `k` of `pot`, decrease `d`, test cost `w`, whose body costs at most `a + c·pot`
    (`pot` read before the body). With `N = ⌊k/d⌋`, iteration `i` (from 0) starts with
    `pot ≤ k - i·d`, so the loop costs at most
    `N (w + a) + c (N k - d N (N - 1) / 2) + w`; doubled, so that no division is needed. -/
def triBound2 (w d a c : Nat) (k : Int) : Int :=
  2 * ((((k / d).toNat : Int) + 1) * w + ((k / d).toNat : Int) * a) +
    c * (2 * ((k / d).toNat : Int) * k - d * ((k / d).toNat : Int) * (((k / d).toNat : Int) - 1))

/-- The bound of a loop whose body bound `Wb = a + c·γⱼ` mentions the loop's own logical
    variable `j` (the potential before the body) and no other: constant entry bound. -/
def triOk (w d : Nat) (k : Int) (kl : List Nat) (j : Nat) (Wb B : SB) : Bool :=
  kl.all (· = 0) && (Wb.co.set j 0).all (· = 0) && decide (Wb.q = []) &&
    decide (triBound2 w d Wb.c (ncoeff Wb.co j) k ≤ 2 * (B.c : Int))

/-- **Amortised loops, increasing cost**: twice the bound of a loop with a constant entry
    bound `k` of `pot`, decrease `d`, test cost `w`, whose body costs at most
    `a + c·(k - pot)` (`pot` read before the body: the cost grows as the potential falls).
    With `N = ⌊k/d⌋`, the `m`-th iteration from the end starts with `pot ≥ m·d`, so the loop
    costs at most `N (w + a) + c (N k - d N (N + 1) / 2) + w`; doubled. -/
def upBound2 (w d a c : Nat) (k : Int) : Int :=
  2 * ((((k / d).toNat : Int) + 1) * w + ((k / d).toNat : Int) * a) +
    c * (2 * ((k / d).toNat : Int) * k - d * ((k / d).toNat : Int) * (((k / d).toNat : Int) + 1))

/-- The bound condition of `whileUp`: the body bound `Wb = a + c·γⱼ` mentions only the
    loop's logical variable `j` (there `k - pot` before the body). -/
def upOk (w d : Nat) (k : Int) (j : Nat) (Wb B : SB) : Bool :=
  (Wb.co.set j 0).all (· = 0) && decide (Wb.q = []) &&
    decide (upBound2 w d Wb.c (ncoeff Wb.co j) k ≤ 2 * (B.c : Int))

/-- The bound condition of the loop nodes `while` and `whileAnd`: a body bound that does
    not mention `γⱼ` (`loopBoundOk`), or the amortised bound (`triOk`). -/
def loopOk (w d : Nat) (k : Int) (kl : List Nat) (j : Nat) (Wb B : SB) : Bool :=
  (decide (ncoeff Wb.co j = 0) && qfree Wb.q j && loopBoundOk w d k kl Wb B) || triOk w d k kl j Wb B

/-- The entry constraint of a loop: `pot - k - Σ kl[j] γⱼ ≤ 0`. -/
def entryLin (pot : PExp) (k : Int) (kl : List Nat) : Lin :=
  ⟨pot.sv, vsmul (-1) (kl.map Int.ofNat), pot.c - k⟩

/-- `Σⱼ lv[j] • inst[j]`: the logical variables replaced by program expressions. -/
def instLv : List Int → List PExp → PExp
  | [], _ => ⟨[], 0⟩
  | _ :: _, [] => ⟨[], 0⟩
  | a :: l, p :: ps =>
      let r := instLv l ps
      ⟨vadd (vsmul a p.sv) r.sv, a * p.c + r.c⟩

/-- A constraint of a callee, read at the call site: its logical variables `γⱼ` become the
    program expressions `inst[j]` (the arguments), the others become `0`. -/
def Lin.inst (e : Lin) (inst : List PExp) : Lin :=
  let r := instLv e.lv inst
  ⟨vadd e.sv r.sv, [], e.c + r.c⟩

/-- `inst[j] ≤ ub.c + Σ ub.co[i] γᵢ`: an upper bound of an argument by a symbolic bound of
    the caller. -/
def ubLin (a : PExp) (ub : SB) : Lin := ⟨a.sv, vsmul (-1) (ub.co.map Int.ofNat), a.c - ub.c⟩

/-- The goals `ubLin inst[j] ubs[j]`. -/
def ubGoals : List PExp → List SB → List Lin
  | a :: as, u :: us => ubLin a u :: ubGoals as us
  | _, _ => []

/-- A **size fact** of a loop (node `whileSz`): an affine expression `f` of the program
    variables that is at most `U = Σ ul[i] γᵢ + uc` (logical variables only) on entry and
    grows by at most `h` per iteration. -/
structure Size where
  f : PExp
  h : Int
  ul : List Int
  uc : Int
  deriving DecidableEq, Repr

/-- An atom of the test of a loop with cases (`whileP`): `g ≤ 0` (`le`) or `a ≠ 0` (`ne`). -/
inductive Atom where
  | le (g : PExp)
  | ne (a : PExp)
  deriving DecidableEq, Repr

/-- The shape of the tree of tests of weight 0 that starts the body of a loop with cases and
    picks its case: a leaf is a case, numbered from the left from 0. -/
inductive Shape where
  | leaf
  | split (t f : Shape)
  deriving DecidableEq, Repr

/-- The number of cases of a shape. -/
def Shape.size : Shape → Nat
  | .leaf => 1
  | .split t f => t.size + f.size

/-- The annotations of one case of a loop with cases (`whileP`):
    - `pot`: the potential in this case;
    - `F`: what the body is given from the loop test, with `fCerts`, one list per fact, one
      certificate per linear alternative of the test (`testLins`): each fact follows from the
      alternative, the path of the case and the invariant, or the alternative cannot hold here;
    - `posCert`: `pot ≥ d` from `F`, the path and the invariant;
    - `entry`: `pot ≤ k + Σ kl[i] γᵢ` from the loop's precondition and the path (or the loop
      cannot start in this case);
    - `trans`: one certificate per case `c'`: after the body, in the case `c'`, the potential of
      `c'` is at most `γⱼ - d` (the potential before the body, lowered), or `c'` cannot follow. -/
structure PCase where
  pot : PExp
  F : List Lin
  fCerts : List (List (Nat × List Nat))
  posCert : Nat × List Nat
  entry : Nat × List Nat
  trans : List (Nat × List Nat)
  deriving DecidableEq, Repr

/-- An annotated program: the program together with everything the checker needs. -/
inductive ACmd where
  | skip : ACmd
  /-- `x := a`, at cost `w`. -/
  | assign (w : Nat) (x : Nat) (a : PExp) : ACmd
  /-- `x := ?` (an unknown value), at cost `w`. -/
  | havoc (w : Nat) (x : Nat) : ACmd
  /-- `x := ?` with the constraints `cs` (each `g ≤ 0`, over program variables) holding
      afterwards, at cost `w`: the value of a non-affine expression such as `y >> 2`,
      described by facts that are true of it (`4x ≤ y ≤ 4x + 3`). -/
  | havocC (w : Nat) (x : Nat) (cs : List PExp) : ACmd
  /-- `assume (cs)`, at cost `w`: the state is kept, and the executions in which one of the
      constraints `cs` (each `g ≤ 0`) fails are blocked (a trusted assumption of the
      source, such as the range of an input). -/
  | assume (w : Nat) (cs : List PExp) : ACmd
  /-- `c₁ ; c₂` with the intermediate assertion and the two bounds. -/
  | seq (c₁ : ACmd) (mid : List Lin) (B₁ B₂ : SB) (c₂ : ACmd) : ACmd
  /-- `if (g ≤ 0) c₁ else c₂`, the test costing `w`, with the bounds of the branches. -/
  | ite (w : Nat) (g : PExp) (B₁ B₂ : SB) (c₁ c₂ : ACmd) : ACmd
  /-- `if (g = 0) c₁ else c₂`, the test costing `w`: an **equality**, with the meaning of
      the nested tests that compilers emit for it, `if (g ≤ 0) { if (0 ≤ g) c₁ else c₂ }
      else c₂` (the inner test of weight 0), but with the else branch written and checked
      once. `c₁` is checked given `-g ≤ 0` and `g ≤ 0`; `c₂` given the precondition and,
      when `sgn` is given, what the disequality leaves of the sign of `g`: `g ≥ 1` when the
      precondition gives `g ≥ 0` (`sgn = some true`), `g ≤ -1` when it gives `g ≤ 0`
      (`some false`), by the Farkas certificate `sgnCert`. -/
  | iteEq (w : Nat) (g : PExp) (sgn : Option Bool) (sgnCert : Nat × List Nat) (B₁ B₂ : SB)
      (c₁ c₂ : ACmd) : ACmd
  /-- `while (g ≤ 0) body`, the test costing `w`, with: the invariant `inv`; the
      potential `pot / d`; an upper bound `k + Σ kl[j] γⱼ` of `pot` on entry; a logical
      variable `j` not used by `inv`; the Farkas certificate of `inv ∧ g ⊢ pot ≥ d`; the
      bound `Wb` of the body. -/
  | while (w : Nat) (g : PExp) (inv : List Lin) (pot : PExp) (d : Nat) (k : Int) (kl : List Nat)
      (j : Nat) (posCert : Nat × List Nat) (Wb : SB) (body : ACmd) : ACmd
  /-- `while (gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body`: a loop whose test is a conjunction, with the
      same annotations as `while`. After the loop only the invariant is known (the negation
      of a conjunction is not a conjunction). -/
  | whileAnd (w : Nat) (gs : List PExp) (inv : List Lin) (pot : PExp) (d : Nat) (k : Int)
      (kl : List Nat) (j : Nat) (posCert : Nat × List Nat) (Wb : SB) (body : ACmd) : ACmd
  /-- `while (gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body` with a **logarithmic** potential: the test
      implies `pot ≥ 1`, each iteration divides the potential by at least `b ≥ 2`
      (`b·pot` after the body is at most `pot` before it), and `pot ≤ k` on entry, so the
      body runs at most `⌊log_b k⌋ + 1` times. The body bound `Wb` must be constant. -/
  | whileLog (w : Nat) (gs : List PExp) (inv : List Lin) (pot : PExp) (b : Nat) (k : Int)
      (j : Nat) (posCert : Nat × List Nat) (Wb : SB) (body : ACmd) : ACmd
  /-- `while (gs) body` with a **growing** logarithmic potential: `pot ≥ 1` on entry, the
      test implies `pot ≤ K`, and each iteration multiplies the potential by at least
      `b ≥ 2` (`b·pot` before the body is at most `pot` after it), so the body runs at
      most `⌊log_b K⌋ + 1` times. The body bound `Wb` must be constant. -/
  | whileGrow (w : Nat) (gs : List PExp) (inv : List Lin) (pot : PExp) (b : Nat) (K : Int)
      (j : Nat) (capCert : Nat × List Nat) (Wb : SB) (body : ACmd) : ACmd
  /-- `while (gs) body` with an affine potential `pot / d` bounded by the constant `k` on
      entry, whose body may cost more as the potential falls: in the body the logical
      variable `j` is `k - pot` (the potential read before the body), so that a body bound
      `a + c·γⱼ` pays each iteration by what has been spent before it (an inner loop from
      `0` to the outer counter). After the loop: as for `whileLog`. -/
  | whileUp (w : Nat) (gs : List PExp) (inv : List Lin) (pot : PExp) (d : Nat) (k : Int)
      (j : Nat) (posCert : Nat × List Nat) (Wb : SB) (body : ACmd) : ACmd
  /-- `while (gs) body` with an affine potential `pot / d` bounded by the constant `k` on
      entry (at most `N = ⌊k/d⌋` iterations) and **size facts** `szs`: each `f ≤ U` on
      entry, and each iteration increases `f` by at most `h`. The body is checked with the
      logical variable `j + 1 + i` holding the value of the `i`-th `f` before the
      iteration, and with `f ≤ U + max(h, 0)·(N - 1)` (at most `N - 1` iterations came
      before); after the loop, `f ≤ U + max(h, 0)·N`. No logical variable from `j` on may
      occur in `inv`, in the `U` or in `Wb`. -/
  | whileSz (w : Nat) (gs : List PExp) (inv : List Lin) (pot : PExp) (d : Nat) (k : Int)
      (j : Nat) (posCert : Nat × List Nat) (szs : List Size) (Wb : SB) (body : ACmd) : ACmd
  /-- `while (a ≠ 0 ∧ gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) body`: a loop whose test has a
      **disequality**, with the annotations of `whileAnd` and a Farkas certificate
      `sgnCert` of `inv ⊢ a ≥ 0`. Under the invariant the test is `a ≥ 1 ∧ gs`, which the
      body is given; after the loop, if `gs` is empty, `a ≤ 0` (so `a = 0`). -/
  | whileNe (w : Nat) (a : PExp) (gs : List PExp) (inv : List Lin) (pot : PExp) (d : Nat)
      (k : Int) (kl : List Nat) (j : Nat) (sgnCert posCert : Nat × List Nat) (Wb : SB)
      (body : ACmd) : ACmd
  /-- `while (a ≠ 0 ∧ gs₁ ≤ 0 ∧ … ∧ gsₙ ≤ 0) { if (a ≥ 1) body₁ else body₂ }`, the inner
      test of weight 0: a loop whose test has a **disequality whose sign may change** from
      one iteration to the next. `body₁` is checked given `a ≥ 1`, `body₂` given `a ≤ -1`
      (the test with `a ≠ 0`), both with the bound `Wb`; the potential is shown positive
      under each sign (`posCert`, `negCert`); after the loop, the invariant. -/
  | whileNeD (w : Nat) (a : PExp) (gs : List PExp) (inv : List Lin) (pot : PExp) (d : Nat)
      (k : Int) (kl : List Nat) (j : Nat) (posCert negCert : Nat × List Nat) (Wb : SB)
      (body₁ body₂ : ACmd) : ACmd
  /-- `while (gs₁ ∨ gs₂) { if (gs₁) body₁ else body₂ }`, the inner test of weight 0, each
      `gsᵢ` a conjunction `g ≤ 0 ∧ …`: a loop whose test is a **disjunction** of two
      conjunctions (`x ≥ 0 || y ≥ 0`). `body₁` is checked given `gs₁`, `body₂` given `gs₂`
      (when the test holds and `gs₁` fails, `gs₂` holds), both with the bound `Wb`; the
      potential is shown positive under each alternative (`cert₁`, `cert₂`); after the
      loop, the invariant. `whileNeD` is the case `gs₁ = a ≥ 1 ∧ gs`, `gs₂ = a ≤ -1 ∧ gs`. -/
  | whileOr (w : Nat) (gs₁ gs₂ : List PExp) (inv : List Lin) (pot : PExp) (d : Nat)
      (k : Int) (kl : List Nat) (j : Nat) (cert₁ cert₂ : Nat × List Nat) (Wb : SB)
      (body₁ body₂ : ACmd) : ACmd
  /-- `while (a ≠ 0 ∧ gs) { if (c ≤ 0) bodyT else bodyF }`, the inner test of weight 0 (no
      disequality when `ne = none`): a loop with **a potential per case** of the constraint
      `c ≤ 0`, `potT / d` where it holds and `potF / d` where it fails (`c ≥ 1`); the case may
      change from one iteration to the next. In each case the disequality has a sign
      (`sT`, `sF`: `a ≥ 0` or `a ≤ 0`, Farkas certificates `nT`, `nF` from the case and the
      invariant), so that the body is given `a ≥ 1` or `a ≤ -1`. Each body is checked given
      its case, with the potential of its case in the logical variable `j`, against a
      postcondition of its own (`QT`, `QF`) that implies the invariant (`iT`, `iF`); each of
      the four transitions (case before, case after) is a Farkas certificate that the
      potential of the case after is below `γⱼ - d`, or that the transition cannot happen
      (`tTT`, `tTF`, `tFT`, `tFF`); each
      potential is shown at least `d` in its case (`certT`, `certF`). On entry the loop is in
      the case `startT`, whose potential is bounded by `k + Σ kl`; after the loop, the
      invariant. -/
  | whileCase (w : Nat) (ne : Option PExp) (gs : List PExp) (c : PExp) (inv : List Lin)
      (potT potF : PExp) (d : Nat) (k : Int) (kl : List Nat) (j : Nat) (startT : Bool)
      (sT sF : Bool) (nT nF : Nat × List Nat)
      (certT certF : Nat × List Nat) (QT QF : List Lin) (iT iF : List (Nat × List Nat))
      (tTT tTF tFT tFF : Nat × List Nat) (Wb : SB) (bodyT bodyF : ACmd) : ACmd
  /-- `while (test) body`, **a loop with cases**: the test is a disjunction of conjunctions of
      atoms (`g ≤ 0`, `a ≠ 0`); the body starts with a tree of tests of weight 0 of shape `sh`
      that picks a case, each case (a leaf) being a `weaken` node around its own copy of the
      body. Each case has its own potential (`PCase`); the potential of a state is that of the
      case its tests pick, so the cases need no proof that they cover the states. The
      invariant `inv` follows from the precondition (`entryInv`); the facts `E` hold after the
      loop, one list of certificates per fact, one certificate per way of failing the test
      (`failNegs`); `Wb` bounds the body, `k + Σ kl` the potential on entry, `d` its decrease;
      the logical variable `j` holds the potential before the body. -/
  | whileP (w : Nat) (test : List (List Atom)) (inv : List Lin) (cases : List PCase) (d : Nat)
      (k : Int) (kl : List Nat) (j : Nat) (entryInv : List (Nat × List Nat)) (E : List Lin)
      (exitCerts : List (List (Nat × List Nat))) (sh : Shape) (Wb : SB) (body : ACmd) : ACmd
  /-- Consequence: `c` is checked against `P'`, `B'`, `Q'`, and the surrounding triple
      follows by the given Farkas certificates. -/
  | weaken (P' : List Lin) (preCerts : List (Nat × List Nat)) (B' : SB) (Q' : List Lin)
      (postCerts : List (Nat × List Nat)) (c : ACmd) : ACmd
  /-- Dead code: the precondition is contradictory, by the given certificate. -/
  | dead (cert : Nat × List Nat) (c : ACmd) : ACmd
  /-- A call of function `f` (an earlier entry of the program certificate), the call
      costing `w`: the callee's logical variables are instantiated by the program
      expressions `inst` (its parameters' values); `preCerts` prove the callee's
      precondition; `ubs` bound the instantiated variables by symbolic bounds of the
      caller, with the certificates `ubCerts`. -/
  | call (w : Nat) (f : Nat) (inst : List PExp) (preCerts : List (Nat × List Nat))
      (ubs : List SB) (ubCerts : List (Nat × List Nat)) : ACmd
  deriving DecidableEq

/-- A function of a program certificate: its triple, the variables it may modify, and
    its body. A function without a body is an **assumed contract** (e.g. of a library
    function): it is trusted, not checked. -/
structure FunCert where
  pre : List Lin
  bound : SB
  post : List Lin
  mods : List Nat
  body : Option ACmd

/-- `⌊log_b n⌋` with at most `fuel` divisions. -/
def ilogF : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, b, n => if 1 < b ∧ b ≤ n then ilogF fuel b (n / b) + 1 else 0

/-- `⌊log_b n⌋` (0 for `n < b` or `b ≤ 1`); structural, so that `decide` evaluates it. -/
def ilog (b n : Nat) : Nat := ilogF n b n

/-- The number of iterations of a logarithmic loop whose potential is at most `k`. -/
def logIters (b : Nat) (k : Int) : Nat := if k ≤ 0 then 0 else ilog b k.toNat + 1

/-- `b·pot - γⱼ ≤ 0`: the potential after an iteration, times `b`, is at most its value
    before (the logical variable `j`). -/
def ghostMul (pot : PExp) (j : Nat) (b : Nat) : Lin :=
  ⟨vsmul b pot.sv, vsmul (-1) (unit j), b * pot.c⟩

/-- `1 - pot ≤ 0`. -/
def growEntry (pot : PExp) : Lin := ⟨vsmul (-1) pot.sv, [], 1 - pot.c⟩

/-- `γⱼ - pot ≤ 0`: the potential is at least its value before the iteration. -/
def ghostLow (pot : PExp) (j : Nat) : Lin := ⟨vsmul (-1) pot.sv, unit j, -pot.c⟩

/-- `b·γⱼ - pot ≤ 0`: after an iteration, the potential is at least `b` times its value
    before it. -/
def ghostGrow (pot : PExp) (j : Nat) (b : Nat) : Lin :=
  ⟨vsmul (-1) pot.sv, vsmul b (unit j), -pot.c⟩

/-- What is known after a logarithmic loop: the negated test if there is one test. -/
def logExit (gs : List PExp) (inv : List Lin) : List Lin :=
  match gs with
  | [g] => g.negLin :: inv
  | _ => inv

/-- `a ≥ 0`, as `-a ≤ 0` (the sign that the invariant of a `whileNe` loop must give). -/
def nonnegLin (a : PExp) : Lin := ⟨vsmul (-1) a.sv, [], -a.c⟩

/-- `a ≥ 1`, as `1 - a ≤ 0`: the disequality `a ≠ 0` of a `whileNe` test when `a ≥ 0`. -/
def neLin (a : PExp) : Lin := ⟨vsmul (-1) a.sv, [], 1 - a.c⟩

/-- `a ≤ -1`, as `a + 1 ≤ 0`: the disequality `a ≠ 0` when `a ≤ 0` (`whileNeD`). -/
def neNegLin (a : PExp) : Lin := ⟨a.sv, [], a.c + 1⟩

/-- The inner test of a `whileNeD` loop, `1 - a ≤ 0` (`a ≥ 1`). -/
def nePos (a : PExp) : PExp := ⟨vsmul (-1) a.sv, 1 - a.c⟩

/-- What is known after a `whileNe` loop: `a ≤ 0` if the test is the disequality alone. -/
def neExit (a : PExp) (gs : List PExp) (inv : List Lin) : List Lin :=
  match gs with
  | [] => a.toLin :: inv
  | _ => inv

/-- `k - pot - γⱼ ≤ 0`: the logical variable `j` is at least `k - pot`. -/
def upLo (pot : PExp) (j : Nat) (k : Int) : Lin :=
  ⟨vsmul (-1) pot.sv, vsmul (-1) (unit j), k - pot.c⟩

/-- `pot + γⱼ - k + extra ≤ 0`: with `extra = 0`, `γⱼ` is at most `k - pot`; with
    `extra = d`, the potential is at least `d` below its value before the iteration. -/
def upHi (pot : PExp) (j : Nat) (k extra : Int) : Lin :=
  ⟨pot.sv, unit j, pot.c - k + extra⟩

/-- `pot - γⱼ + extra ≤ 0`, where `γⱼ` is the logical variable `j`. -/
def ghost (pot : PExp) (j : Nat) (extra : Int) : Lin :=
  ⟨pot.sv, vsmul (-1) (unit j), pot.c + extra⟩

/-- `f - U - t ≤ 0` for the size fact `z`. -/
def szLin (z : Size) (t : Int) : Lin := ⟨z.f.sv, vsmul (-1) z.ul, z.f.c - z.uc - t⟩

/-- `fᵢ - γ_{j+1+i} ≤ 0` for the size facts `zs`: the logical variables bound their values
    before an iteration. -/
def szGhosts : Nat → List Size → List Lin
  | _, [] => []
  | j, z :: zs => ghost z.f (j + 1) 0 :: szGhosts (j + 1) zs

/-- `fᵢ - γ_{j+1+i} - hᵢ ≤ 0`: each `fᵢ` grew by at most `hᵢ` in the iteration. -/
def szSteps : Nat → List Size → List Lin
  | _, [] => []
  | j, z :: zs => ghost z.f (j + 1) (-z.h) :: szSteps (j + 1) zs

/-- The facts of `szs` after `n` iterations: `f ≤ U + max(h, 0)·n`. -/
def szAfter (szs : List Size) (n : Int) : List Lin := szs.map (fun z => szLin z (max z.h 0 * n))

/-- No coefficient from index `j` on. -/
def lvBelow (j : Nat) (l : List Int) : Bool := (l.drop j).all (· = 0)

/-- `Σ a • ubs[i] * ubs[j]` over the quadratic terms `(a, i, j)` of a callee's bound. -/
def SB.qcomb : List (Nat × Nat × Nat) → List SB → SB
  | [], _ => SB.const 0
  | (a, i, j) :: t, ubs =>
      (SB.smul a (SB.mul (ubs.getD i (SB.const 0)) (ubs.getD j (SB.const 0)))).add (SB.qcomb t ubs)

/-- The cost of a call: `w + F.c + Σⱼ F.co[j] • ubs[j] + Σ a • ubs[i] * ubs[j]`. -/
def callBound (w : Nat) (Fb : SB) (ubs : List SB) : SB :=
  ((SB.const (w + Fb.c)).add (SB.comb Fb.co ubs)).add (SB.qcomb Fb.q ubs)

/-- The variables a command may modify (for a call: the callee's declared ones). -/
def writes (fs : List FunCert) : ACmd → List Nat
  | .skip => []
  | .assign _ x _ => [x]
  | .havoc _ x => [x]
  | .havocC _ x _ => [x]
  | .assume _ _ => []
  | .seq c₁ _ _ _ c₂ => writes fs c₁ ++ writes fs c₂
  | .ite _ _ _ _ c₁ c₂ => writes fs c₁ ++ writes fs c₂
  | .iteEq _ _ _ _ _ _ c₁ c₂ => writes fs c₁ ++ writes fs c₂
  | .while _ _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileAnd _ _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileLog _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileGrow _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileUp _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileSz _ _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileNe _ _ _ _ _ _ _ _ _ _ _ _ body => writes fs body
  | .whileNeD _ _ _ _ _ _ _ _ _ _ _ _ b₁ b₂ => writes fs b₁ ++ writes fs b₂
  | .whileOr _ _ _ _ _ _ _ _ _ _ _ _ b₁ b₂ => writes fs b₁ ++ writes fs b₂
  | .whileCase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bT bF => writes fs bT ++ writes fs bF
  | .whileP _ _ _ _ _ _ _ _ _ _ _ _ _ body => writes fs body
  | .weaken _ _ _ _ _ c => writes fs c
  | .dead _ c => writes fs c
  | .call _ f _ _ _ _ => match fs[f]? with
    | some F => F.mods
    | none => []

/-- The constraints of `P` that do not mention the variables `M`. -/
def frameOf (M : List Nat) (P : List Lin) : List Lin :=
  P.filter (fun e => M.all (fun x => decide (coeff e.sv x = 0)))

/-- What a loop test `a ≠ 0 ∧ gs` gives on `a` in a case where `a` has the sign `pos`:
    `a ≥ 1` (`pos`) or `a ≤ -1`; nothing without a disequality. -/
def neFacts : Option PExp → Bool → List Lin
  | none, _ => []
  | some a, pos => [if pos then neLin a else neNegLin a]

/-- `ps ⊢ g`, or `ps` contradictory (a transition into a case that cannot follow), by the
    Farkas certificate `cert`. -/
def entailsOrNone (ps : List Lin) (g : Lin) (cert : Nat × List Nat) : Bool :=
  entails1 ps g cert || entails1 ps ⟨[], [], 1⟩ cert

/-- The sign of `a` in a case, from the constraints `C`: `a ≥ 0` (`pos`) or `a ≤ 0`, by the
    Farkas certificate `cert`; always true without a disequality. -/
def neSignOk (ne : Option PExp) (C : List Lin) (pos : Bool) (cert : Nat × List Nat) : Bool :=
  match ne with
  | none => true
  | some a => entails1 C (if pos then nonnegLin a else a.toLin) cert

/-- What the else branch of an equality test `g = 0` is given beyond the precondition:
    `g ≥ 1` (`some true`), `g ≤ -1` (`some false`), or nothing. -/
def eqElse (g : PExp) : Option Bool → List Lin
  | none => []
  | some pos => [if pos then neLin g else neNegLin g]

/-- The sign of `g` that `eqElse` uses, from the precondition `P`: `g ≥ 0` (`some true`) or
    `g ≤ 0` (`some false`), by the Farkas certificate `cert`; nothing to prove for `none`. -/
def eqSignOk (P : List Lin) (g : PExp) : Option Bool → (Nat × List Nat) → Bool
  | none, _ => true
  | some pos, cert => entails1 P (if pos then nonnegLin g else g.toLin) cert

/-! ### Loops with cases (`whileP`) -/

/-- The linear alternatives of an atom: `g ≤ 0`; `a ≥ 1` or `a ≤ -1`. -/
def Atom.lins : Atom → List (List Lin)
  | .le g => [[g.toLin]]
  | .ne a => [[neLin a], [neNegLin a]]

/-- What the failure of an atom gives: `g ≥ 1`; `a ≤ 0` and `a ≥ 0`. -/
def Atom.negs : Atom → List Lin
  | .le g => [g.negLin]
  | .ne a => [a.toLin, nonnegLin a]

/-- The linear alternatives of a conjunction of atoms (one alternative of each atom). -/
def conjLins : List Atom → List (List Lin)
  | [] => [[]]
  | a :: as => a.lins.flatMap (fun l => (conjLins as).map (l ++ ·))

/-- The linear alternatives of a test: where the test holds, one of them holds. -/
def testLins (test : List (List Atom)) : List (List Lin) := test.flatMap conjLins

/-- The ways a test can fail (one failing atom per conjunction): where the test fails, one of
    them holds. -/
def failNegs : List (List Atom) → List (List Lin)
  | [] => [[]]
  | A :: rest => A.flatMap (fun a => (failNegs rest).map (a.negs ++ ·))

/-- `g` from each premise list of `Ps` (or that list is contradictory), one certificate each. -/
def certsOk (Ps : List (List Lin)) (g : Lin) (certs : List (Nat × List Nat)) : Bool :=
  decide (certs.length = Ps.length) && (Ps.zip certs).all (fun pc => entailsOrNone pc.1 g pc.2)

/-- Each fact of `F` from each premise list of `Ps` (`certsOk`), one list of certificates per
    fact. -/
def factsOk (Ps : List (List Lin)) (F : List Lin) (certs : List (List (Nat × List Nat))) : Bool :=
  decide (certs.length = F.length) && (F.zip certs).all (fun fc => certsOk Ps fc.1 fc.2)

/-- The paths of the cases of a tree of tests of weight 0 of shape `sh` (the constraints of the
    tests on the way to each case, from the left), or nothing if the program does not start
    with such a tree. -/
def dispPaths : Shape → List Lin → ACmd → Option (List (List Lin))
  | .leaf, path, _ => some [path]
  | .split t f, path, .ite 0 g _ _ a b => do
      let l ← dispPaths t (g.toLin :: path) a
      let r ← dispPaths f (g.negLin :: path) b
      pure (l ++ r)
  | _, _, _ => none

/-- After the body of a case whose postcondition is `Q`: for each case `c'` (its path, its
    annotations), the potential of `c'` is at most `γⱼ - d`, or `c'` cannot follow. -/
def transOk (Q : List Lin) (paths : List (List Lin)) (cases : List PCase) (j d : Nat)
    (certs : List (Nat × List Nat)) : Bool :=
  decide (certs.length = paths.length) && decide (cases.length = paths.length) &&
    ((paths.zip cases).zip certs).all (fun pcc => entailsOrNone (pcc.1.1 ++ Q) (ghost pcc.1.2.pot j d) pcc.2)

/-- What the checker of a loop with cases knows while it walks the tree of tests. -/
structure PCtx where
  P : List Lin
  inv : List Lin
  cases : List PCase
  alts : List (List Lin)
  paths : List (List Lin)
  d : Nat
  k : Int
  kl : List Nat
  j : Nat
  Wb : SB

mutual
/-- **The checker.** `fs` are the functions that calls may refer to. -/
def check (fs : List FunCert) (P : List Lin) : ACmd → SB → List Lin → Bool
  | .skip, _, Q => decide (P = Q)
  | .assign w x a, B, Q => decide (P = Q.map (fun e => e.subst x a)) && SB.le (SB.const w) B
  | .havoc w x, B, Q =>
      decide (P = Q) && Q.all (fun e => decide (coeff e.sv x = 0)) && SB.le (SB.const w) B
  | .havocC w x cs, B, Q =>
      decide (Q = P ++ cs.map PExp.toLin) && P.all (fun e => decide (coeff e.sv x = 0)) &&
        SB.le (SB.const w) B
  | .assume w cs, B, Q => decide (Q = P ++ cs.map PExp.toLin) && SB.le (SB.const w) B
  | .seq c₁ mid B₁ B₂ c₂, B, Q =>
      check fs P c₁ B₁ mid && check fs mid c₂ B₂ Q && SB.le (B₁.add B₂) B
  | .ite w g B₁ B₂ c₁ c₂, B, Q =>
      check fs (g.toLin :: P) c₁ B₁ Q && check fs (g.negLin :: P) c₂ B₂ Q &&
        SB.le ((SB.const w).add B₁) B && SB.le ((SB.const w).add B₂) B
  | .iteEq w g sgn sgnCert B₁ B₂ c₁ c₂, B, Q =>
      eqSignOk P g sgn sgnCert &&
      check fs (nonnegLin g :: g.toLin :: P) c₁ B₁ Q && check fs (eqElse g sgn ++ P) c₂ B₂ Q &&
        SB.le ((SB.const w).add B₁) B && SB.le ((SB.const w).add B₂) B
  | .while w g inv pot d k kl j posCert Wb body, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k kl :: inv) &&
      decide (Q = g.negLin :: inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      entails1 (g.toLin :: inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert &&
      check fs (ghost pot j 0 :: g.toLin :: inv) body Wb (ghost pot j d :: inv) &&
      loopOk w d k kl j Wb B
  | .whileAnd w gs inv pot d k kl j posCert Wb body, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k kl :: inv) &&
      decide (Q = inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      entails1 (gs.map PExp.toLin ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert &&
      check fs (ghost pot j 0 :: (gs.map PExp.toLin ++ inv)) body Wb (ghost pot j d :: inv) &&
      loopOk w d k kl j Wb B
  | .whileLog w gs inv pot b k j posCert Wb body, B, Q =>
      decide (1 < b) &&
      decide (P = entryLin pot k [] :: inv) &&
      decide (Q = logExit gs inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) && Wb.co.all (· = 0) && decide (Wb.q = []) &&
      entails1 (gs.map PExp.toLin ++ inv) ⟨vsmul (-1) pot.sv, [], 1 - pot.c⟩ posCert &&
      check fs (ghost pot j 0 :: (gs.map PExp.toLin ++ inv)) body Wb (ghostMul pot j b :: inv) &&
      SB.le (SB.const (logIters b k * (w + Wb.c) + w)) B
  | .whileGrow w gs inv pot b K j capCert Wb body, B, Q =>
      decide (1 < b) &&
      decide (P = growEntry pot :: inv) &&
      decide (Q = logExit gs inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) && Wb.co.all (· = 0) && decide (Wb.q = []) &&
      entails1 (gs.map PExp.toLin ++ inv) ⟨pot.sv, [], pot.c - K⟩ capCert &&
      check fs (ghostLow pot j :: growEntry pot :: (gs.map PExp.toLin ++ inv)) body Wb
        (ghostGrow pot j b :: inv) &&
      SB.le (SB.const (logIters b K * (w + Wb.c) + w)) B
  | .whileUp w gs inv pot d k j posCert Wb body, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k [] :: inv) &&
      decide (Q = logExit gs inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      entails1 (gs.map PExp.toLin ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert &&
      check fs (upLo pot j k :: upHi pot j k 0 :: (gs.map PExp.toLin ++ inv)) body Wb
        (upHi pot j k d :: inv) &&
      upOk w d k j Wb B
  | .whileSz w gs inv pot d k j posCert szs Wb body, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k [] :: (szAfter szs 0 ++ inv)) &&
      decide (Q = szAfter szs ((k / d).toNat : Int) ++ logExit gs inv) &&
      inv.all (fun e => lvBelow j e.lv) && szs.all (fun z => lvBelow j z.ul) &&
      (Wb.co.drop j).all (· = 0) && Wb.q.all (fun t => decide (t.2.1 < j ∧ t.2.2 < j)) &&
      entails1 (gs.map PExp.toLin ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert &&
      check fs (ghost pot j 0 :: (szGhosts j szs ++
          (szAfter szs (((k / d).toNat : Int) - 1) ++ (gs.map PExp.toLin ++ inv)))) body Wb
        (ghost pot j d :: (szSteps j szs ++ inv)) &&
      loopBoundOk w d k [] Wb B
  | .whileNe w a gs inv pot d k kl j sgnCert posCert Wb body, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k kl :: inv) &&
      decide (Q = neExit a gs inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      entails1 inv (nonnegLin a) sgnCert &&
      entails1 ((neLin a :: gs.map PExp.toLin) ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert &&
      check fs (ghost pot j 0 :: ((neLin a :: gs.map PExp.toLin) ++ inv)) body Wb
        (ghost pot j d :: inv) &&
      decide (ncoeff Wb.co j = 0) && qfree Wb.q j && loopBoundOk w d k kl Wb B
  | .whileNeD w a gs inv pot d k kl j posCert negCert Wb b₁ b₂, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k kl :: inv) &&
      decide (Q = inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      entails1 ((neLin a :: gs.map PExp.toLin) ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert &&
      entails1 ((neNegLin a :: gs.map PExp.toLin) ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ negCert &&
      check fs (ghost pot j 0 :: ((neLin a :: gs.map PExp.toLin) ++ inv)) b₁ Wb
        (ghost pot j d :: inv) &&
      check fs (ghost pot j 0 :: ((neNegLin a :: gs.map PExp.toLin) ++ inv)) b₂ Wb
        (ghost pot j d :: inv) &&
      decide (ncoeff Wb.co j = 0) && qfree Wb.q j && loopBoundOk w d k kl Wb B
  | .whileOr w gs₁ gs₂ inv pot d k kl j cert₁ cert₂ Wb b₁ b₂, B, Q =>
      decide (0 < d) &&
      decide (P = entryLin pot k kl :: inv) &&
      decide (Q = inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      entails1 (gs₁.map PExp.toLin ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ cert₁ &&
      entails1 (gs₂.map PExp.toLin ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ cert₂ &&
      check fs (ghost pot j 0 :: (gs₁.map PExp.toLin ++ inv)) b₁ Wb (ghost pot j d :: inv) &&
      check fs (ghost pot j 0 :: (gs₂.map PExp.toLin ++ inv)) b₂ Wb (ghost pot j d :: inv) &&
      decide (ncoeff Wb.co j = 0) && qfree Wb.q j && loopBoundOk w d k kl Wb B
  | .whileCase w ne gs c inv potT potF d k kl j st sT sF nT nF certT certF QT QF iT iF
      tTT tTF tFT tFF Wb bT bF, B, Q =>
      let GT := c.toLin :: (neFacts ne sT ++ (gs.map PExp.toLin ++ inv))
      let GF := c.negLin :: (neFacts ne sF ++ (gs.map PExp.toLin ++ inv))
      decide (0 < d) &&
      decide (P = entryLin (if st then potT else potF) k kl ::
        (if st then c.toLin else c.negLin) :: inv) &&
      decide (Q = inv) &&
      inv.all (fun e => decide (coeff e.lv j = 0)) &&
      neSignOk ne (c.toLin :: inv) sT nT && neSignOk ne (c.negLin :: inv) sF nF &&
      entails1 GT ⟨vsmul (-1) potT.sv, [], d - potT.c⟩ certT &&
      entails1 GF ⟨vsmul (-1) potF.sv, [], d - potF.c⟩ certF &&
      check fs (ghost potT j 0 :: GT) bT Wb QT && check fs (ghost potF j 0 :: GF) bF Wb QF &&
      entailsAll QT inv iT && entailsAll QF inv iF &&
      entailsOrNone (c.toLin :: QT) (ghost potT j d) tTT &&
      entailsOrNone (c.negLin :: QT) (ghost potF j d) tTF &&
      entailsOrNone (c.toLin :: QF) (ghost potT j d) tFT &&
      entailsOrNone (c.negLin :: QF) (ghost potF j d) tFF &&
      decide (ncoeff Wb.co j = 0) && qfree Wb.q j && loopBoundOk w d k kl Wb B
  | .whileP w test inv cases d k kl j entryInv E exitCerts sh Wb body, B, Q =>
      match dispPaths sh [] body with
      | none => false
      | some paths =>
          decide (0 < d) && decide (paths.length = cases.length) &&
          decide (Q = E ++ inv) &&
          inv.all (fun e => decide (coeff e.lv j = 0)) &&
          entailsAll P inv entryInv &&
          factsOk ((failNegs test).map (· ++ inv)) E exitCerts &&
          decide (ncoeff Wb.co j = 0) && qfree Wb.q j && loopBoundOk w d k kl Wb B &&
          checkCases fs ⟨P, inv, cases, testLins test, paths, d, k, kl, j, Wb⟩ sh 0 [] body
  | .weaken P' preCerts B' Q' postCerts c, B, Q =>
      entailsAll P P' preCerts && check fs P' c B' Q' && SB.le B' B &&
        entailsAll Q' Q postCerts
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .call w f inst preCerts ubs ubCerts, B, Q =>
      match fs[f]? with
      | none => false
      | some F =>
          entailsAll P (F.pre.map (fun e => e.inst inst)) preCerts &&
          decide (F.bound.co.length ≤ ubs.length) && decide (ubs.length ≤ inst.length) &&
          ubs.all (fun u => decide (u.q = [])) &&
          F.bound.q.all (fun t => decide (t.2.1 < ubs.length) && decide (t.2.2 < ubs.length)) &&
          entailsAll P (ubGoals inst ubs) ubCerts &&
          SB.le (callBound w F.bound ubs) B &&
          decide (Q = frameOf F.mods P)

/-- The cases of a loop with cases: the tree of tests of shape `sh` from the case numbered
    `idx`, the tests on the way being `path`. At a case (a `weaken` node around its body): the
    facts it is given, its positivity, its entry, its body (from its precondition, with `γⱼ`
    the potential before the body, bounded by `Wb`, ending in the invariant) and its
    transitions to every case. -/
def checkCases (fs : List FunCert) (X : PCtx) : Shape → Nat → List Lin → ACmd → Bool
  | .split t f, idx, path, .ite 0 g _ _ a b =>
      checkCases fs X t idx (g.toLin :: path) a && checkCases fs X f (idx + t.size) (g.negLin :: path) b
  | .leaf, idx, path, .weaken P' preCerts B' Q' postCerts c =>
      match X.cases[idx]? with
      | none => false
      | some cs =>
          cs.F.all (fun e => decide (coeff e.lv X.j = 0)) &&
          factsOk (X.alts.map (· ++ (path ++ X.inv))) cs.F cs.fCerts &&
          entails1 (cs.F ++ (path ++ X.inv)) ⟨vsmul (-1) cs.pot.sv, [], X.d - cs.pot.c⟩ cs.posCert &&
          entailsOrNone (path ++ X.P) (entryLin cs.pot X.k X.kl) cs.entry &&
          entailsAll (ghost cs.pot X.j 0 :: (cs.F ++ (path ++ X.inv))) P' preCerts &&
          check fs P' c B' Q' && SB.le B' X.Wb && entailsAll Q' X.inv postCerts &&
          transOk Q' X.paths X.cases X.j X.d cs.trans
  | _, _, _, _ => false
end

/-- **A program certificate** is a list of functions; each body is checked against its
    triple, may call only the functions before it (so no recursion), and may modify only
    its declared variables. Functions without a body are contracts: trusted. -/
def checkFun (fs : List FunCert) (F : FunCert) : Bool :=
  match F.body with
  | none => true
  | some b => check fs F.pre b F.bound F.post && (writes fs b).all (fun x => F.mods.contains x)

def checkProgram (fs : List FunCert) : Bool :=
  (List.range fs.length).all (fun i => match fs[i]? with
    | some F => checkFun (fs.take i) F
    | none => true)

end ImperativeOptimization.Checker
