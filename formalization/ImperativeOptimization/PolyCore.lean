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

/-- The affine expression `e` as a polynomial over program and logical variables. -/
def Lin.toPoly (e : Lin) : Poly :=
  e.sv.zipIdx.map (fun (k, i) => ([progCode i], k)) ++ e.lv.zipIdx.map (fun (k, i) => ([logCode i], k)) ++
    [([], e.c)]

/-- The product of the facts at the indices `idx` (a missing fact is `0`). -/
def prodOf (facts : List Poly) (idx : List Nat) : Poly :=
  idx.foldr (fun i acc => Poly.mul (facts.getD i (Poly.const 0)) acc) (Poly.const 1)

/-- A certificate that `f ≥ 0` where every fact is `≥ 0`: a scale `n ≥ 1` and terms `(c, idx)`,
    `c ≥ 0`, with `n · f = Σ c · Π facts[idx]` as polynomials. -/
def handelmanOk (facts : List Poly) (f : Poly) (n : Nat) (cs : List (Nat × List Nat)) : Bool :=
  decide (0 < n) &&
    Poly.isZero (Poly.sub (Poly.smul n f)
      (cs.foldr (fun t acc => Poly.add (Poly.smul t.1 (prodOf facts t.2)) acc) []))

/-! ### Polynomial potentials and their comparison -/

/-- A polynomial potential: `k + Σ q · Π max(0, e)`, coefficients `q ≥ 0`. -/
structure PPot where
  k : Nat
  ts : List (Nat × List Lin)
  deriving DecidableEq, Repr

/-- `Poly.const 1 · Π p`. -/
def prodPolys (ps : List Poly) : Poly := ps.foldr Poly.mul (Poly.const 1)

/-- The product of the atoms `j, j + 1, …`, one per factor. -/
def atomsProd (j : Nat) : List Lin → Poly
  | [] => Poly.const 1
  | _ :: l => Poly.mul [([atomCode j], 1)] (atomsProd (j + 1) l)

/-- The polynomial of the larger potential `A`: `max(0, aⱼ)` is the atom `j`, numbered along
    the factors of its terms. -/
def aPolyFrom (j : Nat) : List (Nat × List Lin) → Poly
  | [] => []
  | t :: ts => Poly.add (Poly.smul t.1 (atomsProd j t.2)) (aPolyFrom (j + t.2.length) ts)

def aPoly (A : PPot) : Poly := Poly.add (Poly.const A.k) (aPolyFrom 0 A.ts)

/-- The facts of the atoms: `tⱼ ≥ 0` and `tⱼ - aⱼ ≥ 0`. -/
def atomFacts (A : PPot) : List Poly :=
  (A.ts.flatMap (·.2)).zipIdx.flatMap fun (a, j) =>
    [[([atomCode j], 1)], Poly.sub [([atomCode j], 1)] a.toPoly]

/-- `max(0, e)` in a case where the sign of `e` is decided (`true`: `e ≥ 0`, `false`: `e ≤ 0`). -/
def factorPoly (dec : List (Lin × Bool)) (e : Lin) : Option Poly :=
  match dec.lookup e with
  | some true => some e.toPoly
  | some false => some (Poly.const 0)
  | none => none

/-- The factors of a term in a case (none if a sign is not decided). -/
def factorsPoly (dec : List (Lin × Bool)) : List Lin → Option (List Poly)
  | [] => some []
  | e :: l =>
      match factorPoly dec e, factorsPoly dec l with
      | some p, some ps => some (p :: ps)
      | _, _ => none

/-- The terms of the smaller potential in a case. -/
def bPolyTs (dec : List (Lin × Bool)) : List (Nat × List Lin) → Option Poly
  | [] => some []
  | t :: ts =>
      match factorsPoly dec t.2, bPolyTs dec ts with
      | some fs, some a => some (Poly.add (Poly.smul t.1 (prodPolys fs)) a)
      | _, _ => none

/-- The polynomial of the smaller potential `B` in a case: none if a factor's sign is not decided. -/
def bPoly (dec : List (Lin × Bool)) (B : PPot) : Option Poly :=
  (bPolyTs dec B.ts).map (fun a => Poly.add (Poly.const B.k) a)

/-- The facts of a case: `e ≥ 0` or `-e ≥ 0` for each decided sign. -/
def decFacts (dec : List (Lin × Bool)) : List Poly :=
  dec.map fun d => if d.2 then d.1.toPoly else (d.1.smul (-1)).toPoly

/-- How a comparison of polynomial potentials is proved: by cases on the sign of a factor
    (`split`), then in each case a certificate of `A - w - B ≥ 0` (`leaf`) or of `-1 ≥ 0`, the
    case being impossible (`dead`). -/
inductive CaseTree where
  | leaf (n : Nat) (cs : List (Nat × List Nat))
  | dead (n : Nat) (cs : List (Nat × List Nat))
  | split (e : Lin) (pos neg : CaseTree)
  deriving Repr

/-- The facts at a case: the premises (`e ≤ 0` as `-e ≥ 0`), the decided signs, the atoms'. -/
def caseFacts (P : List Lin) (A : PPot) (dec : List (Lin × Bool)) : List Poly :=
  P.map (fun e => (e.smul (-1)).toPoly) ++ decFacts dec ++ atomFacts A

/-- Under `P`, `w + B ≤ A` for polynomial potentials. -/
def polyCheck (P : List Lin) (w : Nat) (B A : PPot) : List (Lin × Bool) → CaseTree → Bool
  | dec, .leaf n cs =>
      match bPoly dec B with
      | some bp => handelmanOk (caseFacts P A dec) (Poly.sub (Poly.sub (aPoly A) (Poly.const w)) bp) n cs
      | none => false
  | dec, .dead n cs => handelmanOk (caseFacts P A dec) (Poly.const (-1)) n cs
  | dec, .split e t f => polyCheck P w B A ((e, true) :: dec) t && polyCheck P w B A ((e, false) :: dec) f

end ImperativeOptimization.Checker
