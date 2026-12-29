/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.CheckerCore

/-!
# Polynomials with integer coefficients, and certificates of their nonnegativity

The computable part (no mathlib, compiled into the checker program) of the comparison of
polynomial potentials: a polynomial is a list of terms, a monomial a list of variable codes
(repeated for powers); two polynomials are compared by merging equal monomials. A certificate
that a polynomial `f` is nonnegative under facts `g₁ ≥ 0, …, gₖ ≥ 0` gives a scale `n ≥ 1` and
terms `c · Π gᵢ` with `c ≥ 0` whose sum is `n · f` exactly (the easy direction of Handelman's
representation; Farkas certificates are the case of products of one fact). Proofs in `Poly`.
-/

namespace ImperativeOptimization.Checker

/-- A monomial: the codes of its variables, a variable repeated for its power. -/
abbrev Mono := List Nat

/-- A polynomial: monomials with integer coefficients (a monomial may appear several times). -/
abbrev Poly := List (Mono × Int)

/-- The code of program variable `i`, of logical variable `i`, and of atom `i`. -/
def progCode (i : Nat) : Nat := 3 * i
def logCode (i : Nat) : Nat := 3 * i + 1
def atomCode (i : Nat) : Nat := 3 * i + 2

def Poly.const (c : Int) : Poly := [([], c)]

def Poly.add (p q : Poly) : Poly := p ++ q

def Poly.smul (k : Int) (p : Poly) : Poly := p.map (fun t => (t.1, k * t.2))

/-- Inserts a code into a sorted monomial. -/
def monoInsert (a : Nat) : Mono → Mono
  | [] => [a]
  | b :: m => if a ≤ b then a :: b :: m else b :: monoInsert a m

/-- A monomial sorted (insertion sort, which `decide` can evaluate). -/
def monoSort : Mono → Mono
  | [] => []
  | a :: m => monoInsert a (monoSort m)

/-- The product: every pair of terms, the monomial sorted. -/
def Poly.mul (p q : Poly) : Poly :=
  p.flatMap (fun t => q.map (fun u => (monoSort (t.1 ++ u.1), t.2 * u.2)))

/-- `p - q`. -/
def Poly.sub (p q : Poly) : Poly := p.add (q.smul (-1))

/-- Adds one term to a polynomial, to the term of the same monomial if there is one. -/
def Poly.insertT (t : Mono × Int) : Poly → Poly
  | [] => [t]
  | u :: r => if u.1 = t.1 then (u.1, u.2 + t.2) :: r else u :: Poly.insertT t r

/-- The terms of equal monomials merged, the zero ones dropped. -/
def Poly.norm (p : Poly) : Poly := (p.foldr Poly.insertT []).filter (fun t => t.2 != 0)

/-- `p` is the zero polynomial (each monomial's coefficients cancel). -/
def Poly.isZero (p : Poly) : Bool := (Poly.norm p).isEmpty

/-- The affine expression `e` as a polynomial over program and logical variables, every term,
    zero coefficients included (`Lin.toPoly` leaves those out). -/
def Lin.toPolyAll (e : Lin) : Poly :=
  e.sv.zipIdx.map (fun (k, i) => ([progCode i], k)) ++ e.lv.zipIdx.map (fun (k, i) => ([logCode i], k)) ++
    [([], e.c)]

/-- The affine expression `e` as a polynomial, without its zero terms (a fact over many variables
    has few nonzero coefficients; products of facts would otherwise carry every zero term). -/
def Lin.toPoly (e : Lin) : Poly := Poly.norm e.toPolyAll

/-- The product of the facts at the indices `idx` (a missing fact is `0`), the terms of equal
    monomials merged after each factor. -/
def prodOf (facts : List Poly) (idx : List Nat) : Poly :=
  idx.foldr (fun i acc => Poly.norm (Poly.mul (facts.getD i (Poly.const 0)) acc)) (Poly.const 1)

/-- A certificate that `f ≥ 0` where every fact is `≥ 0`: a scale `n ≥ 1`, a slack `r < n` and terms
    `(c, idx)`, `c ≥ 0`, with `n · f + r = Σ c · Π facts[idx]` as polynomials. With the slack, `f`
    being an integer at integer points, this is the rounding of the checker's Farkas certificates
    (`entails1`). -/
def handelmanOk (facts : List Poly) (f : Poly) (n r : Nat) (cs : List (Nat × List Nat)) : Bool :=
  decide (0 < n) && decide (r < n) &&
    Poly.isZero (Poly.sub (Poly.add (Poly.smul n f) (Poly.const r))
      (cs.foldr (fun t acc => Poly.add (Poly.smul t.1 (prodOf facts t.2)) acc) []))

/-! ### Polynomial potentials and their comparison -/

/-- A polynomial potential: `k + Σ q · Π max(0, e₁, …, eₙ)`, coefficients `q ≥ 0`: a factor is the
    list of the affine forms of its maximum. -/
structure PPot where
  k : Nat
  ts : List (Nat × List (List Lin))
  deriving DecidableEq, Repr

/-- `Poly.const 1 · Π p`. -/
def prodPolys (ps : List Poly) : Poly := ps.foldr Poly.mul (Poly.const 1)

/-- The product of the atoms `j, j + 1, …`, one per factor. -/
def atomsProd (j : Nat) : List (List Lin) → Poly
  | [] => Poly.const 1
  | _ :: l => Poly.mul [([atomCode j], 1)] (atomsProd (j + 1) l)

/-- The polynomial of the larger potential `A`: `max(0, a₁, …)`, its `j`-th factor, is the atom `j`, numbered along
    the factors of its terms. -/
def aPolyFrom (j : Nat) : List (Nat × List (List Lin)) → Poly
  | [] => []
  | t :: ts => Poly.add (Poly.smul t.1 (atomsProd j t.2)) (aPolyFrom (j + t.2.length) ts)

def aPoly (A : PPot) : Poly := Poly.add (Poly.const A.k) (aPolyFrom 0 A.ts)

/-- The facts of the atoms: `tⱼ ≥ 0` and `tⱼ - a ≥ 0` for each form `a` of the factor `j`. A maximum is
    above every average of its forms, so a linear comparison with it is a sum of these facts, without
    a case for which form is the largest. -/
def atomFacts (A : PPot) : List Poly :=
  (A.ts.flatMap (·.2)).zipIdx.flatMap fun (a, j) =>
    [([atomCode j], 1)] :: a.map (fun e => Poly.sub [([atomCode j], 1)] e.toPoly)

/-- `e ≥ g` is decided in the case: the same form, `g ≤ 0` (for a form `e ≥ 0`), or the sign of
    their difference. -/
def decGe (dec : List (Lin × Bool)) (e g : Lin) : Bool :=
  decide (g = e) || decide (dec.lookup g = some false) ||
    decide (dec.lookup (e.add (g.smul (-1))) = some true) ||
    decide (dec.lookup (g.add (e.smul (-1))) = some false)

/-- `max(0, e₁, …, eₙ)` in a case that decides it: `0` when every form is `≤ 0`, or a form `≥ 0` that is
    at least each other one (`true`: `e ≥ 0`, `false`: `e ≤ 0`; the differences of two forms are decided
    as any form is). -/
def factorPoly (dec : List (Lin × Bool)) (f : List Lin) : Option Poly :=
  if f.all (fun e => decide (dec.lookup e = some false)) then some (Poly.const 0)
  else (f.find? (fun e => decide (dec.lookup e = some true) && f.all (decGe dec e))).map Lin.toPoly

/-- The factors of a term in a case (none if a sign is not decided). -/
def factorsPoly (dec : List (Lin × Bool)) : List (List Lin) → Option (List Poly)
  | [] => some []
  | e :: l =>
      match factorPoly dec e, factorsPoly dec l with
      | some p, some ps => some (p :: ps)
      | _, _ => none

/-- The terms of the smaller potential in a case. -/
def bPolyTs (dec : List (Lin × Bool)) : List (Nat × List (List Lin)) → Option Poly
  | [] => some []
  | t :: ts =>
      match factorsPoly dec t.2, bPolyTs dec ts with
      | some fs, some a => some (Poly.add (Poly.smul t.1 (prodPolys fs)) a)
      | _, _ => none

/-- The polynomial of the smaller potential `B` in a case: none if a factor's sign is not decided. -/
def bPoly (dec : List (Lin × Bool)) (B : PPot) : Option Poly :=
  (bPolyTs dec B.ts).map (fun a => Poly.add (Poly.const B.k) a)

/-- The fact of a decided sign: `e ≥ 0` (`true`) or `-e ≥ 0` (`false`). -/
def sgnPoly (d : Lin × Bool) : Poly := if d.2 then d.1.toPoly else (d.1.smul (-1)).toPoly

/-- The facts of a case: `e ≥ 0` or `-e ≥ 0` for each decided sign. -/
def decFacts (dec : List (Lin × Bool)) : List Poly :=
  dec.map sgnPoly

/-- How a comparison of polynomial potentials is proved: by cases on the sign of a factor
    (`split`), or with the sign of a factor proved from the facts of the case (`fix`), then in
    each case a certificate of `A - w - B ≥ 0` (`leaf`) or of `-1 ≥ 0`, the case being
    impossible (`dead`). -/
inductive CaseTree where
  | leaf (n r : Nat) (cs : List (Nat × List Nat))
  | dead (n r : Nat) (cs : List (Nat × List Nat))
  | split (e : Lin) (pos neg : CaseTree)
  | fix (e : Lin) (s : Bool) (n r : Nat) (cs : List (Nat × List Nat)) (t : CaseTree)
  deriving Repr

/-- A quotient that the comparison may use: the program variable `q` holds
    `⌊max(0, e) / max(1, d)⌋` (a quotient cell, `Cell.den`). -/
structure Quot where
  q : Nat
  e : Lin
  d : Lin
  deriving DecidableEq, Repr

/-- `e ≥ 0` is decided in the case. -/
def decPos (dec : List (Lin × Bool)) (e : Lin) : Bool := dec.any (fun d => d.2 && decide (d.1 = e))

/-- What a case says of the quotients: `q ≥ 0` for each, then, where `e ≥ 0` is decided,
    `e - q d ≥ 0`, a product of two variables, which no constraint states. -/
def quotFacts (dec : List (Lin × Bool)) (qs : List Quot) : List Poly :=
  qs.map (fun z => [([progCode z.q], 1)]) ++ qs.flatMap fun z =>
    if decPos dec z.e then [Poly.sub z.e.toPoly (Poly.mul [([progCode z.q], 1)] z.d.toPoly)] else []

/-- The facts at a case: the premises (`e ≤ 0` as `-e ≥ 0`), the decided signs, the atoms', the
    quotients'. -/
def caseFacts (P : List Lin) (A : PPot) (dec : List (Lin × Bool)) (qs : List Quot) : List Poly :=
  P.map (fun e => (e.smul (-1)).toPoly) ++ decFacts dec ++ atomFacts A ++ quotFacts dec qs

/-- Under `P`, `w + B ≤ A` for polynomial potentials, some variables being the quotients `qs`. -/
def polyCheck (P : List Lin) (w : Nat) (B A : PPot) (qs : List Quot) : List (Lin × Bool) → CaseTree → Bool
  | dec, .leaf n r cs =>
      match bPoly dec B with
      | some bp => handelmanOk (caseFacts P A dec qs) (Poly.sub (Poly.sub (aPoly A) (Poly.const w)) bp) n r cs
      | none => false
  | dec, .dead n r cs => handelmanOk (caseFacts P A dec qs) (Poly.const (-1)) n r cs
  | dec, .split e t f => polyCheck P w B A qs ((e, true) :: dec) t && polyCheck P w B A qs ((e, false) :: dec) f
  | dec, .fix e s n r cs t =>
      handelmanOk (caseFacts P A dec qs) (sgnPoly (e, s)) n r cs && polyCheck P w B A qs ((e, s) :: dec) t

end ImperativeOptimization.Checker
