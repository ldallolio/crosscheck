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

/-- A logarithmic term `q · ⌊log_base ⌊max(0, e) / max(1, d)⌋⌋` (`0` when the quotient is `0`): the
    work of a loop or function that divides `e` by `base` (`d = 1`; base 2: halves it), or that
    multiplies `d` by it up to `e`. -/
structure LgTerm where
  q : Nat
  e : Lin
  d : Lin
  base : Nat := 2
  deriving DecidableEq, Repr

def LgTerm.subst (t : LgTerm) (x : Nat) (a : PExp) : LgTerm := ⟨t.q, t.e.subst x a, t.d.subst x a, t.base⟩

/-- The term with `f` applied to its two forms. -/
def LgTerm.mapL (f : Lin → Lin) (t : LgTerm) : LgTerm := ⟨t.q, f t.e, f t.d, t.base⟩

/-- Two forms with the same value everywhere: their difference is shown `≤ 0` both ways without
    premises (its coefficients are `0`). -/
def Lin.same (a b : Lin) : Bool :=
  entails1 [] (a.add (b.smul (-1))) (1, []) && entails1 [] (b.add (a.smul (-1))) (1, [])

/-- Both forms of the term pass `f`. -/
def LgTerm.allL (f : Lin → Bool) (t : LgTerm) : Bool := f t.e && f t.d

/-- A potential with exponential and polynomial terms:
    `base + Σ bⱼ ^ max(0, eⱼ) · pⱼ + Σ qₜ · Π max(0, f₁, …, fₙ)`. -/
structure QPot where
  base : Pot
  ex : List ExpTerm
  /-- Polynomial terms `q · Π max(0, e₁, …, eₙ)`, a factor the list of its forms (compared only by
      `polyCheck`). -/
  po : List (Nat × List (List Lin))
  /-- Logarithmic terms (`LgTerm`). -/
  lg : List LgTerm
  deriving DecidableEq, Repr

/-- The constant potential. -/
def kq (n : Nat) : QPot := ⟨⟨n, []⟩, [], [], []⟩

instance : Coe Lin QPot := ⟨fun e => ⟨⟨0, [e]⟩, [], [], []⟩⟩
instance : Coe Pot QPot := ⟨fun p => ⟨p, [], [], []⟩⟩

def QPot.subst (p : QPot) (x : Nat) (a : PExp) : QPot :=
  ⟨p.base.subst x a, p.ex.map (fun t => t.subst x a), p.po.map (fun t => (t.1, t.2.map (fun f => f.map (fun e => e.subst x a)))),
    p.lg.map (fun t => t.subst x a)⟩

/-- `A + B`. -/
def QPot.add (A B : QPot) : QPot := ⟨A.base.add B.base, A.ex ++ B.ex, A.po ++ B.po, A.lg ++ B.lg⟩

/-- No exponential term, and every linear form mentions no program variable outside `xs`. -/
def QPot.onlyIn (xs : List Nat) (K : QPot) : Bool :=
  K.ex.isEmpty && K.base.es.all (Checker.onlyIn xs) && K.po.all (fun t => t.2.all (fun f => f.all (Checker.onlyIn xs))) &&
    K.lg.all (fun t => t.allL (Checker.onlyIn xs))

def QPot.free (p : QPot) (x : Nat) : Bool :=
  p.base.free x && p.ex.all (fun t => t.free x) && p.po.all (fun t => t.2.all (fun f => f.all (fun e => decide (coeff e.sv x = 0)))) &&
    p.lg.all (fun t => t.allL (fun e => decide (coeff e.sv x = 0)))

/-- A potential without exponential terms as a polynomial potential: its base and polynomial
    terms, each `max(0, ·)` a factor; the terms of coefficient `0` left out (their factors need
    no sign). -/
def QPot.toPP (A : QPot) : PPot :=
  ⟨A.base.k, (A.base.es.map (fun e => (1, [[e]])) ++ A.po).filter (fun t => t.1 != 0)⟩

/-- A potential `k + Σ max(0, e)` as a polynomial potential. -/
def Pot.toPP (A : Pot) : PPot := QPot.toPP ⟨A, [], [], []⟩

/-- Under `P`, `w + B ≤ A` for potentials `k + Σ max(0, e)`, by a tree of cases (`polyCheck`). -/
def potLeT (P : List Lin) (w : Nat) (B A : Pot) (t : CaseTree) : Bool :=
  polyCheck P w B.toPP A.toPP [] [] t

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

/-- How a logarithmic term of the smaller potential compares with the one of the larger at the same
    position (`x` and `y` their numerators, `d` and `d'` their denominators: the smaller's `x / d`,
    the larger's `y / d'`; written for base 2, the same with the powers of the terms' base, at least 2
    and the same for both):
    - `up k c cd`: `x ≤ 2^k y` and `d' ≤ d` (`cd`; `none`: the same value, `Lin.same`), its coefficient at most the
      other's: its logarithm is at most `k` more, which costs `k` times its coefficient;
    - `down k c₁ c₂ b cd cy`: `2^(k-b) x ≤ y`, `2^k ≤ y`, `2^b d' ≤ d` and `2^b ≤ d` (`cd`; `none`:
      `b = 0` and the same value), `2^k d' ≤ y` (`cy`; `none`: `d'` is `1`), `b ≤ k`, its coefficient at
      most the other's: its logarithm is at least `k` less, which frees `k` times its coefficient;
    - `bound m`: `x ≤ 2^(m+1) - 1`: its logarithm is at most `m`, which costs `m` times its
      coefficient (`m = 0`: it is `0`). -/
inductive LgCert where
  | up (k : Nat) (c : Nat × List Nat) (cd : Option (Nat × List Nat))
  | down (k : Nat) (c₁ c₂ : Nat × List Nat) (b : Nat) (cd : Option ((Nat × List Nat) × (Nat × List Nat)))
      (cy : Option (Nat × List Nat))
  | bound (m : Nat) (c : Nat × List Nat)
  deriving Repr

/-- A certificate of `w + B ≤ A`: the comparison of the whole potentials as polynomials
    (`poly`, `polyCheck`), or, with exponential terms, one comparison per exponential term (`ex`)
    and the comparison of the linear parts (`base`, a tree of cases). -/
structure QCert where
  base : CaseTree
  ex : List ExCert
  poly : Option CaseTree
  /-- One per logarithmic term of the smaller potential. -/
  lg : List LgCert := []
  deriving Repr

/-- A certificate of potentials without exponential terms: one tree of cases. -/
def qc (t : CaseTree) : QCert := ⟨t, [], some t, []⟩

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
def qLe0 (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) (qs : List Quot := []) : Bool :=
  match c.poly with
  | some tree => B.ex.isEmpty && A.ex.isEmpty && polyCheck P w B.toPP A.toPP qs [] tree
  | none => B.po.isEmpty && qLeExp P w B A c

/-- The logarithmic term `0`. -/
def lgZero : LgTerm := ⟨0, Lin.const 0, Lin.const 1, 2⟩

/-- One logarithmic term of `B` against the one of `A` at the same position: whether it is shown,
    what it frees on `A`'s side (`down`) and what it costs on `B`'s side (`up`, `bound`). -/
def lgOne (P : List Lin) (tB tA : LgTerm) : LgCert → Bool × Nat × Nat
  | .up k c cd =>
      (decide (2 ≤ tB.base) && decide (tB.base = tA.base) &&
        decide (tB.q ≤ tA.q) && entails1 P (tB.e.add (tA.e.smul (-((tB.base ^ k : Nat) : Int)))) c &&
        (match cd with
         | none => Lin.same tB.d tA.d
         | some c' => entails1 P (tA.d.add (tB.d.smul (-1))) c'), 0, tB.q * k)
  | .down k c₁ c₂ b cd cy =>
      (decide (2 ≤ tB.base) && decide (tB.base = tA.base) &&
        decide (tB.q ≤ tA.q) && decide (b ≤ k) &&
        entails1 P ((tB.e.smul ((tB.base ^ (k - b) : Nat) : Int)).add (tA.e.smul (-1))) c₁ &&
        entails1 P ((Lin.const ((tB.base ^ k : Nat) : Int)).add (tA.e.smul (-1))) c₂ &&
        (match cd with
         | none => decide (b = 0) && Lin.same tB.d tA.d
         | some (d₁, d₂) =>
             entails1 P ((tA.d.smul ((tB.base ^ b : Nat) : Int)).add (tB.d.smul (-1))) d₁ &&
               entails1 P ((Lin.const ((tB.base ^ b : Nat) : Int)).add (tB.d.smul (-1))) d₂) &&
        (match cy with
         | none => Lin.same tA.d (Lin.const 1)
         | some c' => entails1 P ((tA.d.smul ((tB.base ^ k : Nat) : Int)).add (tA.e.smul (-1))) c'), tB.q * k, 0)
  | .bound m c =>
      (decide (2 ≤ tB.base) &&
        entails1 P (tB.e.add (Lin.const (1 - ((tB.base ^ (m + 1) : Nat) : Int)))) c, 0, tB.q * m)

/-- The logarithmic terms of `B` against those of `A`, one certificate per term of `B` (a missing term
    of `A` is `0`; the other terms of `A` are left out, being at least `0`): whether they are shown,
    what they free on `A`'s side and what they cost on `B`'s side. -/
def lgLe (P : List Lin) : List LgTerm → List LgTerm → List LgCert → Bool × Nat × Nat
  | [], _, _ => (true, 0, 0)
  | _ :: _, _, [] => (false, 0, 0)
  | tB :: Bs, As, c :: cs =>
      let r := lgOne P tB (As.headD lgZero) c
      let s := lgLe P Bs As.tail cs
      (r.1 && s.1, r.2.1 + s.2.1, r.2.2 + s.2.2)

/-- Under `P`, `w + B ≤ A`: the logarithmic terms of `B` against those of `A` (`lgLe`), what they
    free added to `A`'s constant, then the rest (`qLe0`); some variables may be the quotients `qs`. -/
def qLe (P : List Lin) (w : Nat) (B A : QPot) (c : QCert) (qs : List Quot := []) : Bool :=
  let r := lgLe P B.lg A.lg c.lg
  r.1 && qLe0 P w ⟨⟨B.base.k + r.2.2, B.base.es⟩, B.ex, B.po, []⟩ ⟨⟨A.base.k + r.2.1, A.base.es⟩, A.ex, A.po, []⟩ c qs

/-! ### Arrays

A function may read arrays that it does not write (a sparse matrix's row starts, say). A *cell* is
a variable that stands for one element of an array, `a[e]` with `e` an expression of the
program variables: its value is never stored, it is read from the array whenever the variable is
evaluated, so it follows the variables of `e`. Assertions and potentials may mention cells; after
`i := i + 1`, a cell `a[i + 1]` of the assertion after the assignment is the cell `a[i + 2]`
before it (its *partner*). Properties of the arrays for every index (`ArrPre`, assumed by the
function) are used at given indices. This is the instantiation of universally quantified array
properties at index terms. -/

/-- A cell: the variable `code` stands for the element `idx` of the array `arr`, or, with a
    denominator `den = some d`, for the quotient `⌊max(0, idx) / max(1, d)⌋` (`arr` unused): what is
    left of a loop that steps a counter by a variable amount `d`. A quotient is a value of the
    program's variables, so nothing is assumed about it; `QuotRule` gives the facts it satisfies. -/
structure Cell where
  code : Nat
  arr : Nat
  idx : PExp
  den : Option PExp := none
  deriving DecidableEq, Repr

/-- The denominator (`1` for the element of an array). -/
def Cell.denE (c : Cell) : PExp := c.den.getD ⟨[], 1⟩

/-- A property assumed of the arrays for every index `j`: if the `guards` hold, so does `fact`.
    Both are constraints whose program-variable slot `0` is `j` and slot `i + 1` the element
    `j + elems[i].2` of the array `elems[i].1`; their logical variables are the function's.
    For example `∀ j, 0 ≤ j < n → a[j] ≤ a[j + 1]`. -/
structure ArrPre where
  elems : List (Nat × Int)
  guards : List Lin
  fact : Lin
  deriving DecidableEq, Repr

/-- The arrays of a function: its cells and the properties it assumes of its arrays. -/
structure ACtx where
  cells : List Cell
  pres : List ArrPre
  deriving DecidableEq, Repr

/-- No array. -/
def ACtx.empty : ACtx := ⟨[], []⟩

/-- `v` is the variable of a cell. -/
def ACtx.isCell (ac : ACtx) (v : Nat) : Bool := ac.cells.any (fun c => c.code == v)

/-- The coefficients `l` give no weight to a cell. -/
def ACtx.noCell (ac : ACtx) (l : List Int) : Bool := ac.cells.all (fun c => coeff l c.code == 0)

/-- Distinct variables, and indices that mention no cell. -/
def ACtx.wf (ac : ACtx) : Bool :=
  decide ((ac.cells.map Cell.code).Nodup) && ac.cells.all (fun c => ac.noCell c.idx.sv && ac.noCell c.denE.sv)

/-- The cells whose index (or denominator) mentions `x`. -/
def ACtx.dep (ac : ACtx) (x : Nat) : List Cell :=
  ac.cells.filter (fun c => coeff c.idx.sv x != 0 || coeff c.denE.sv x != 0)

/-- The quotients among the cells. -/
def ACtx.quots (ac : ACtx) : List Quot :=
  ac.cells.filterMap (fun c => c.den.map (fun d => ⟨c.code, c.idx.toLin, d.toLin⟩))

/-- `e[a/x]` for expressions. -/
def PExp.subst (e : PExp) (x : Nat) (a : PExp) : PExp :=
  let k := coeff e.sv x
  ⟨vadd e.sv (vsmul k (vadd a.sv (vsmul (-1) (unit x)))), e.c + k * a.c⟩

/-- The same coefficients (trailing zeros aside) and the same constant. -/
def PExp.same (a b : PExp) : Bool := isZero (vadd a.sv (vsmul (-1) b.sv)) && a.c == b.c

/-- After `x := a`, the cell `c` holds what its partner held before: the cell of the same array
    whose index (and denominator) is `c`'s with `a` for `x`. -/
def ACtx.partner (ac : ACtx) (x : Nat) (a : PExp) (c : Cell) : Option Cell :=
  ac.cells.find? (fun p => p.arr == c.arr && (c.idx.subst x a).same p.idx &&
    p.den.isSome == c.den.isSome && (c.denE.subst x a).same p.denE)

/-- `e` with `k` added to the coefficient of `p` and taken from that of `c`. -/
def Lin.move (e : Lin) (c p : Nat) (k : Int) : Lin :=
  ⟨vadd e.sv (vsmul k (vadd (unit p) (vsmul (-1) (unit c)))), e.lv, e.c⟩

/-- One step of `Lin.substA`: the coefficient that `e` gives to the cell `c` moved to its
    partner (nothing when it is `0`, so that a form without cells keeps its shape). -/
def ACtx.moveStep (ac : ACtx) (x : Nat) (a : PExp) (e : Lin) (acc : Lin) (c : Cell) : Lin :=
  if coeff e.sv c.code = 0 then acc else
  match ac.partner x a c with
  | some p => acc.move c.code p.code (coeff e.sv c.code)
  | none => acc

/-- `e[a/x]` with cells: each cell whose index mentions `x` becomes its partner (the coefficients
    are `e`'s, read before any move). -/
def Lin.substA (ac : ACtx) (x : Nat) (a : PExp) (e : Lin) : Lin :=
  ((ac.dep x).foldl (ac.moveStep x a e) e).subst x a

/-- Every cell of `e` whose index mentions `x` has a partner. -/
def Lin.substOk (ac : ACtx) (x : Nat) (a : PExp) (e : Lin) : Bool :=
  (ac.dep x).all (fun c => coeff e.sv c.code == 0 || (ac.partner x a c).isSome)

/-- `e` depends on `x` neither directly nor through a cell. -/
def Lin.freeA (ac : ACtx) (x : Nat) (e : Lin) : Bool :=
  coeff e.sv x == 0 && (ac.dep x).all (fun c => coeff e.sv c.code == 0)

/-- The facts of `P` that depend on no variable of `M`. -/
def frameOfA (ac : ACtx) (M : List Nat) (P : List Lin) : List Lin :=
  P.filter (fun e => M.all (fun x => e.freeA ac x))

/-- A potential with `f` applied to each of its affine forms. -/
def QPot.mapL (f : Lin → Lin) (p : QPot) : QPot :=
  ⟨⟨p.base.k, p.base.es.map f⟩, p.ex.map (fun t => ⟨t.b, f t.e, ⟨t.p.k, t.p.es.map f⟩⟩),
    p.po.map (fun t => (t.1, t.2.map (fun g => g.map f))), p.lg.map (fun t => t.mapL f)⟩

/-- Every affine form of the potential passes `f`. -/
def QPot.allL (f : Lin → Bool) (p : QPot) : Bool :=
  p.base.es.all f && p.ex.all (fun t => f t.e && t.p.es.all f) && p.po.all (fun t => t.2.all (fun g => g.all f)) &&
    p.lg.all (fun t => t.allL f)

/-- The constraint `f` with the expressions `σ` for its program-variable slots. -/
def Lin.slots (f : Lin) (σ : List PExp) : Lin :=
  let r := instLv f.sv σ
  ⟨r.sv, f.lv, f.c + r.c⟩

/-- The slots of an array property at the index `t`: `t`, then the cells `cs`. -/
def slotExps (t : PExp) (cs : List Nat) : List PExp := t :: cs.map (fun k => ⟨unit k, 0⟩)

/-- The cells `cs` are the elements of the property `pr` at the index `t`. -/
def slotsOk (ac : ACtx) (pr : ArrPre) (t : PExp) (cs : List Nat) : Bool :=
  decide (cs.length = pr.elems.length) &&
    (cs.zip pr.elems).all (fun ko => ac.cells.any (fun c =>
      c.den.isNone && c.code == ko.1 && c.arr == ko.2.1 && c.idx.same ⟨t.sv, t.c + ko.2.2⟩))

/-- `e` as a constraint expression. -/
def Lin.var (v : Nat) : Lin := ⟨unit v, [], 0⟩

/-- The facts about quotients: linear ones, added to an assertion (their products with other
    values are `quotFacts` of the comparison). For a cell `c`, `x`, `d` are its numerator and its
    denominator.
    - `nonneg c`: `0 ≤ c`;
    - `le c c' a k`: `a c + k ≤ c'`, from `a d ≤ d_c`, `x_c + k d ≤ x`, `k d ≤ x` and `1 ≤ d`, with
      `x`, `d` those of `c'` (one step of the counter: `a = 1`, `k = 1`; a denominator that
      doubles: `a = 2`, `k = 0`; a constant below a quotient: `a = 0`);
    - `ub c k`: `c ≤ k`, from `x + 1 ≤ (k + 1) d`;
    - `mul c a`: `a c ≤ x`, from `a ≤ d` and `0 ≤ x`. -/
inductive QuotRule where
  | nonneg (c : Nat)
  | le (c c' a k : Nat) (c₁ c₂ c₃ c₄ : Nat × List Nat)
  | ub (c k : Nat) (c₁ : Nat × List Nat)
  | mul (c a : Nat) (c₁ c₂ : Nat × List Nat)
  deriving Repr

/-- The quotient of the variable `c`. -/
def ACtx.quot (ac : ACtx) (c : Nat) : Option Quot := ac.quots.find? (fun z => z.q == c)

/-- The fact that a rule gives under `P`, if its certificates are right. -/
def QuotRule.fact (ac : ACtx) (P : List Lin) : QuotRule → Option Lin
  | .nonneg c => (ac.quot c).map (fun z => (Lin.var z.q).smul (-1))
  | .le c c' a k c₁ c₂ c₃ c₄ =>
      match ac.quot c, ac.quot c' with
      | some z, some y =>
          if entails1 P ((y.d.smul a).add (z.d.smul (-1))) c₁ &&
              entails1 P ((z.e.add (y.d.smul k)).add (y.e.smul (-1))) c₂ &&
              entails1 P ((y.d.smul k).add (y.e.smul (-1))) c₃ &&
              entails1 P ((Lin.const 1).add (y.d.smul (-1))) c₄ then
            some ((((Lin.var z.q).smul a).add (Lin.const k)).add ((Lin.var y.q).smul (-1)))
          else none
      | _, _ => none
  | .ub c k c₁ =>
      match ac.quot c with
      | some z =>
          if entails1 P ((z.e.add (Lin.const 1)).add (z.d.smul (-(k + 1 : Int)))) c₁ then
            some ((Lin.var z.q).add (Lin.const (-(k : Int)))) else none
      | none => none
  | .mul c a c₁ c₂ =>
      match ac.quot c with
      | some z =>
          if entails1 P ((Lin.const a).add (z.d.smul (-1))) c₁ && entails1 P (z.e.smul (-1)) c₂ then
            some (((Lin.var z.q).smul a).add (z.e.smul (-1))) else none
      | none => none

/-- The facts of several rules, each under `P`. -/
def quotFactsOf (ac : ACtx) (P : List Lin) : List QuotRule → Option (List Lin)
  | [] => some []
  | r :: rs => match r.fact ac P, quotFactsOf ac P rs with
      | some f, some F => some (f :: F)
      | _, _ => none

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
  /-- `x := a[e]` at cost `w`: an element of an array the function does not write. -/
  | read (w : Nat) (x : Nat) (a : Nat) (e : PExp) (cert : QCert) : PCmd
  /-- The array property numbered `i` at the index `t`, its elements being the cells `cs`, its
      guards proved by `certs`: the fact is added to the assertion (no cost, no command); as
      `skip`, the potential after it at most the one before (`cert`). -/
  | arrFact (i : Nat) (t : PExp) (cs : List Nat) (certs : List (Nat × List Nat)) (cert : QCert) : PCmd
  /-- Facts about quotients added to the assertion (`QuotRule`; no cost, no command); as `skip`,
      the potential after them at most the one before (`cert`). -/
  | quotFact (rs : List QuotRule) (cert : QCert) : PCmd
  /-- Dead code: the precondition implies `1 ≤ 0`. -/
  | dead (cert : Nat × List Nat) (c : PCmd) : PCmd
  /-- Consequence: a stronger precondition with more potential, a weaker postcondition with
      less. -/
  | weaken (P' : List Lin) (A' : QPot) (Q' : List Lin) (B' : QPot)
      (certsP : List (Nat × List Nat)) (certA : QCert) (certsQ : List (Nat × List Nat))
      (certB : QCert) (c : PCmd) : PCmd
  deriving Repr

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
  | .read w x a e _ => .read w x a e
  | .arrFact _ _ _ _ _ => .skip
  | .quotFact _ _ => .skip
  | .dead _ c => c.erase
  | .weaken _ _ _ _ _ _ _ _ c => c.erase

/-- A summary with its bound multiplied by `d` (the contracts of a certificate with a divisor). -/
def FunCert.scaleB (d : Nat) (F : FunCert) : FunCert :=
  { F with bound := F.bound.smul d, lgb := F.lgb.map (fun t => (d * t.1, t.2)) }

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
  | .read w x a e c => .read (d * w) x a e c
  | .arrFact i t cs certs c => .arrFact i t cs certs c
  | .quotFact rs c => .quotFact rs c
  | .dead k c => .dead k (c.scaleW d)
  | .weaken P A Q B kP kA kQ kB c => .weaken P A Q B kP kA kQ kB (c.scaleW d)

/-- The `j`-th argument of a call as a constraint expression (`0` past the end). -/
def argLin : List PExp → Nat → Lin
  | [], _ => Lin.const 0
  | p :: _, 0 => ⟨p.sv, [], p.c⟩
  | _ :: ps, j + 1 => argLin ps j

/-- The linear terms of a callee's bound at the arguments: `co[i] · max(0, argument i + j)`. -/
def coTerms : List Nat → List PExp → Nat → List (Nat × List (List Lin))
  | [], _, _ => []
  | a :: co, inst, j => (a, [[argLin inst j]]) :: coTerms co inst (j + 1)

/-- The quadratic terms of a callee's bound at the arguments. -/
def qTerms (q : List (Nat × Nat × Nat)) (inst : List PExp) : List (Nat × List (List Lin)) :=
  q.map (fun t => (t.1, [[argLin inst t.2.1], [argLin inst t.2.2]]))

/-- The callee's logical variables at a call: the arguments `inst`, then each logical variable
    the callee defines from the others (`FunCert.defs`), computed from the arguments. -/
def instX (F : FunCert) (inst : List PExp) : List PExp :=
  inst ++ F.defs.map (fun d => let r := instLv d.lv inst; ⟨r.sv, r.c + d.c⟩)

/-- `B` plus a callee's bound `b` at the arguments `inst`, as polynomial terms. -/
def QPot.addCall (B : QPot) (b : SB) (inst : List PExp) : QPot :=
  ⟨⟨B.base.k + b.c, B.base.es⟩, B.ex, B.po ++ coTerms b.co inst 0 ++ qTerms b.q inst, B.lg⟩

/-- `B` plus a callee's logarithmic terms `(a, j)` at the arguments `inst`. -/
def QPot.addLg (B : QPot) (lgb : List (Nat × Nat)) (inst : List PExp) : QPot :=
  ⟨B.base, B.ex, B.po, B.lg ++ lgb.map (fun t => ⟨t.1, argLin inst t.2, Lin.const 1, 2⟩)⟩

/-- `qLe` under `P` and the negation of each test. -/
def exitAll (P : List Lin) (w : Nat) (B A : QPot) (gs : List PExp) (cs : List QCert)
    (qs : List Quot := []) : Bool :=
  match gs, cs with
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, c :: cs => qLe (g.negLin :: P) w B A c qs && exitAll P w B A gs cs qs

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
  | .read _ x _ _ _ => [x]
  | .arrFact _ _ _ _ _ => []
  | .quotFact _ _ => []
  | .dead _ c => c.writes Γ
  | .weaken _ _ _ _ _ _ _ _ c => c.writes Γ

/-- The checker: `checkPotR ac self Γ P A c Q B`, with the summaries `Γ` of the functions that
    calls may refer to (none: not callable), accepts the triple `{P; A} c {Q; B}`. With
    `self = (grp, cur)`, the function checked belongs to the recursive group `grp` with the rank
    `cur`, and its calls of the group must lower the rank (theorem `recGroup_sound`). The arrays of the
    function are `ac`: its assertions and potentials may mention cells (`x := a` then moves each
    cell whose index mentions `x` to its partner, `Lin.substA`), and the tests, assumptions and
    arguments mention none. -/
def checkPotR (ac : ACtx) (self : Option RecCtx) (Γ : List (Option FunCert)) (P : List Lin)
    (A : QPot) : PCmd → List Lin → QPot → Bool
  | .skip cert, Q, B => decide (P = Q) && qLe P 0 B A cert ac.quots
  | .assign w x a cert, Q, B =>
      decide (x < arrBase) && !ac.isCell x && ac.noCell a.sv &&
        Q.all (Lin.substOk ac x a) && B.allL (Lin.substOk ac x a) &&
        decide (P = Q.map (Lin.substA ac x a)) && qLe P w (B.mapL (Lin.substA ac x a)) A cert ac.quots
  | .havoc w x cert, Q, B =>
      decide (x < arrBase) && !ac.isCell x && decide (P = Q) && Q.all (Lin.freeA ac x) &&
        B.allL (Lin.freeA ac x) && qLe P w B A cert ac.quots
  | .seq c₁ mid midPot c₂, Q, B =>
      checkPotR ac self Γ P A c₁ mid midPot && checkPotR ac self Γ mid midPot c₂ Q B
  | .ite w g A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      ac.noCell g.sv &&
        checkPotR ac self Γ (g.toLin :: P) A₁ c₁ Q B && checkPotR ac self Γ (g.negLin :: P) A₂ c₂ Q B &&
        qLe (g.toLin :: P) w A₁ A cert₁ ac.quots && qLe (g.negLin :: P) w A₂ A cert₂ ac.quots
  | .while w g Ab certTest certExit body, Q, B =>
      ac.noCell g.sv &&
        decide (Q = g.negLin :: P) && checkPotR ac self Γ (g.toLin :: P) Ab body P A &&
        qLe (g.toLin :: P) w Ab A certTest ac.quots && qLe (g.negLin :: P) w B A certExit ac.quots
  | .havocC w x cs cert, Q, B =>
      decide (x < arrBase) && !ac.isCell x && cs.all (fun g => ac.noCell g.sv) &&
        decide (Q = P ++ cs.map PExp.toLin) && P.all (Lin.freeA ac x) &&
        A.allL (Lin.freeA ac x) && qLe Q w B A cert ac.quots
  | .assume w cs cert, Q, B =>
      cs.all (fun g => ac.noCell g.sv) && decide (Q = P ++ cs.map PExp.toLin) && qLe Q w B A cert ac.quots
  | .whileAnd w gs Ab certTest certsExit body, Q, B =>
      gs.all (fun g => ac.noCell g.sv) &&
        decide (Q = P) && checkPotR ac self Γ (gs.map PExp.toLin ++ P) Ab body P A &&
        qLe (gs.map PExp.toLin ++ P) w Ab A certTest ac.quots && exitAll P w B A gs certsExit ac.quots
  | .iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂, Q, B =>
      ac.noCell g.sv &&
        eqSignOk P g sgn sgnCert && checkPotR ac self Γ (nonnegLin g :: g.toLin :: P) A₁ c₁ Q B &&
        checkPotR ac self Γ (eqElse g sgn ++ P) A₂ c₂ Q B &&
        qLe (nonnegLin g :: g.toLin :: P) w A₁ A cert₁ ac.quots && qLe (eqElse g sgn ++ P) w A₂ A cert₂ ac.quots
  | .call w f inst preCerts cert, Q, B => match Γ[f]? with
      | some (some F) =>
          (instX F inst).all (fun a => ac.noCell a.sv) &&
          (F.pre.map (fun e => e.inst (instX F inst)) ++ rankGoals self f (instX F inst)).all
            (fun e => ac.noCell e.sv) &&
          F.mods.all (fun x => decide (x < arrBase)) &&
          entailsAll P (F.pre.map (fun e => e.inst (instX F inst)) ++ rankGoals self f (instX F inst))
            preCerts &&
          decide (Q = frameOfA ac F.mods P) && F.mods.all (fun x => B.allL (Lin.freeA ac x)) &&
          qLe P w ((B.addCall F.bound (instX F inst)).addLg F.lgb (instX F inst)) A cert ac.quots
      | _ => false
  -- after the frame, the facts of `c`'s postcondition that do not mention `xs`, and the facts
  -- known before over `xs` only; the potential left by `c` must not mention `xs`, and the part
  -- `K` over `xs` only is paid before and kept after
  | .frame xs Q₀ A₀ B₀ K cert c, Q, B =>
      xs.all (fun x => decide (x < arrBase) && !ac.isCell x) &&
        checkPotR ac self Γ P A₀ c Q₀ B₀ && xs.all (fun x => B₀.allL (Lin.freeA ac x)) &&
        K.onlyIn xs && decide (Q = frameOfA ac xs Q₀ ++ keptOf xs P) && decide (B = B₀.add K) &&
        qLe P 0 (A₀.add K) A cert ac.quots
  -- `x := a[e]`: with the cell of `a[e]`, an assignment of that cell; without, an unknown value
  | .read w x arr e cert, Q, B =>
      decide (x < arrBase) && !ac.isCell x && ac.noCell e.sv &&
        match ac.cells.find? (fun c => c.den.isNone && c.arr == arr && c.idx.same e) with
        | some k =>
            let a : PExp := ⟨unit k.code, 0⟩
            Q.all (Lin.substOk ac x a) && B.allL (Lin.substOk ac x a) &&
              decide (P = Q.map (Lin.substA ac x a)) && qLe P w (B.mapL (Lin.substA ac x a)) A cert ac.quots
        | none =>
            decide (P = Q) && Q.all (Lin.freeA ac x) && B.allL (Lin.freeA ac x) && qLe P w B A cert ac.quots
  | .arrFact i t cs certs cert, Q, B => match ac.pres[i]? with
      | some pr =>
          ac.noCell t.sv && slotsOk ac pr t cs &&
            entailsAll P (pr.guards.map (fun g => g.slots (slotExps t cs))) certs &&
            decide (Q = P ++ [pr.fact.slots (slotExps t cs)]) && qLe Q 0 B A cert ac.quots
      | none => false
  | .quotFact rs cert, Q, B => match quotFactsOf ac P rs with
      | some F => decide (Q = P ++ F) && qLe Q 0 B A cert ac.quots
      | none => false
  | .dead cert _, _, _ => entails1 P ⟨[], [], 1⟩ cert
  | .weaken P' A' Q' B' certsP certA certsQ certB c, Q, B =>
      entailsAll P P' certsP && qLe P 0 A' A certA ac.quots && checkPotR ac self Γ P' A' c Q' B' &&
        entailsAll Q' Q certsQ && qLe Q' 0 B B' certB ac.quots

/-- The terms `a · max(0, γⱼ)` of a symbolic bound, from `γ_j0` on. -/
def coT : List Nat → Nat → List (Nat × List (List Lin))
  | [], _ => []
  | a :: co, j => (a, [[⟨[], unit j, 0⟩]]) :: coT co (j + 1)

/-- A symbolic bound (over the logical variables) as a potential. -/
def sbPot (b : SB) : QPot :=
  ⟨⟨b.c, []⟩, [], coT b.co 0 ++ b.q.map (fun t => (t.1, [[⟨[], unit t.2.1, 0⟩], [⟨[], unit t.2.2, 0⟩]])), []⟩

/-- A summary's bound as a potential: its symbolic bound and its logarithmic terms. -/
def funPot (F : FunCert) : QPot :=
  let p := sbPot F.bound
  ⟨p.base, p.ex, p.po, F.lgb.map (fun t => ⟨t.1, ⟨[], unit t.2, 0⟩, Lin.const 1, 2⟩)⟩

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
      checkPotR ACtx.empty (some (grp, rc.rank)) Γ F.pre rc.pot rc.body rc.post rc.potAfter &&
      qLe F.pre 0 rc.pot (funPot F) rc.boundCert && entailsAll rc.post F.post rc.postCerts &&
      (rc.body.writes Γ).all (fun x => decide (x ∈ F.mods)) && decide (rc.rank.sv = []) &&
      decide (grp.lookup rc.idx = some rc.rank)
  | _ => false

/-- A recursive group: every certificate accepted, every function of the group certified. -/
def recGroupOk (Γ : List (Option FunCert)) (grp : List (Nat × Lin)) (rcs : List RecCert) : Bool :=
  rcs.all (recCertOk Γ grp) && grp.all (fun g => rcs.any (fun rc => rc.idx == g.1))

/-- The checker without recursion, for a function whose arrays are `ac`. -/
def checkPotA (ac : ACtx) (Γ : List (Option FunCert)) (P : List Lin) (A : QPot) (c : PCmd)
    (Q : List Lin) (B : QPot) : Bool :=
  ac.wf && checkPotR ac none Γ P A c Q B

/-- The checker without recursion and without arrays. -/
def checkPot (Γ : List (Option FunCert)) (P : List Lin) (A : QPot) (c : PCmd) (Q : List Lin)
    (B : QPot) : Bool :=
  checkPotR ACtx.empty none Γ P A c Q B

end ImperativeOptimization.Checker
