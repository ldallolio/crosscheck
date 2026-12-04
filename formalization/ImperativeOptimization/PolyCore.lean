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

end ImperativeOptimization.Checker
