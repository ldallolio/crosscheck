/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib
import ImperativeOptimization.Checker
import ImperativeOptimization.PolyCore

/-!
# Polynomials: values, and soundness of the nonnegativity certificates

The value of a polynomial of `PolyCore` under an assignment of its variables; the operations
compute what they should (`eval_add`, `eval_smul`, `eval_mul`, `eval_norm`); a polynomial that
`isZero` accepts is `0`; and **`handelman_sound`**: a certificate `n · f = Σ c · Π facts` with
`n ≥ 1`, `c ≥ 0` and nonnegative facts shows `f ≥ 0` (the easy direction of Handelman's
representation).
-/

namespace ImperativeOptimization.Checker

/-- The value of a monomial: the product of its variables' values. -/
def monoEval (v : ℕ → ℤ) (m : Mono) : ℤ := (m.map v).prod

/-- The value of a polynomial. -/
def Poly.eval (v : ℕ → ℤ) (p : Poly) : ℤ := (p.map (fun t => t.2 * monoEval v t.1)).sum

theorem Poly.eval_nil (v : ℕ → ℤ) : Poly.eval v [] = 0 := rfl

theorem Poly.eval_cons (v : ℕ → ℤ) (t : Mono × ℤ) (p : Poly) :
    Poly.eval v (t :: p) = t.2 * monoEval v t.1 + Poly.eval v p := by
  simp [Poly.eval]

theorem Poly.eval_add (v : ℕ → ℤ) (p q : Poly) : (p.add q).eval v = p.eval v + q.eval v := by
  simp [Poly.add, Poly.eval]

theorem Poly.eval_smul (v : ℕ → ℤ) (k : ℤ) (p : Poly) : (p.smul k).eval v = k * p.eval v := by
  induction p with
  | nil => simp [Poly.smul, Poly.eval]
  | cons t p ih =>
    simp only [Poly.smul, List.map_cons] at ih ⊢
    rw [Poly.eval_cons, Poly.eval_cons, ih]; ring

theorem Poly.eval_sub (v : ℕ → ℤ) (p q : Poly) : (p.sub q).eval v = p.eval v - q.eval v := by
  simp only [Poly.sub, Poly.eval_add, Poly.eval_smul]; ring

theorem Poly.eval_const (v : ℕ → ℤ) (c : ℤ) : (Poly.const c).eval v = c := by
  simp [Poly.const, Poly.eval, monoEval]

theorem monoInsert_perm (a : ℕ) : ∀ m : Mono, (monoInsert a m).Perm (a :: m)
  | [] => List.Perm.refl _
  | b :: m => by
    by_cases h : a ≤ b
    · simp only [monoInsert, h, ite_true]; exact List.Perm.refl _
    · simp only [monoInsert, h, ite_false]
      exact ((monoInsert_perm a m).cons b).trans (List.Perm.swap a b m)

theorem monoSort_perm : ∀ m : Mono, (monoSort m).Perm m
  | [] => List.Perm.refl _
  | a :: m => (monoInsert_perm a (monoSort m)).trans ((monoSort_perm m).cons a)

theorem monoEval_sort (v : ℕ → ℤ) (m m' : Mono) :
    monoEval v (monoSort (m ++ m')) = monoEval v m * monoEval v m' := by
  simp only [monoEval]
  rw [((monoSort_perm (m ++ m')).map v).prod_eq, List.map_append, List.prod_append]

/-- One term times a polynomial. -/
theorem Poly.eval_mulTerm (v : ℕ → ℤ) (t : Mono × ℤ) (q : Poly) :
    Poly.eval v (q.map (fun u => (monoSort (t.1 ++ u.1), t.2 * u.2))) = t.2 * monoEval v t.1 * Poly.eval v q := by
  induction q with
  | nil => simp [Poly.eval]
  | cons u q ihq =>
    simp only [List.map_cons]
    rw [Poly.eval_cons, Poly.eval_cons, ihq, monoEval_sort]; ring

theorem Poly.eval_append (v : ℕ → ℤ) (a b : Poly) : Poly.eval v (a ++ b) = Poly.eval v a + Poly.eval v b := by
  simp [Poly.eval]

theorem Poly.eval_mul (v : ℕ → ℤ) (p q : Poly) : (p.mul q).eval v = p.eval v * q.eval v := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval]
  | cons t p ih =>
    simp only [Poly.mul, List.flatMap_cons] at ih ⊢
    rw [Poly.eval_append, Poly.eval_mulTerm, ih, Poly.eval_cons]; ring

theorem Poly.eval_insertT (v : ℕ → ℤ) (t : Mono × ℤ) (p : Poly) :
    (Poly.insertT t p).eval v = t.2 * monoEval v t.1 + p.eval v := by
  induction p with
  | nil => simp [Poly.insertT, Poly.eval]
  | cons u p ih =>
    by_cases h : u.1 = t.1
    · simp only [Poly.insertT, h, ite_true]
      rw [Poly.eval_cons, Poly.eval_cons, h]; ring
    · simp only [Poly.insertT, h, ite_false]
      rw [Poly.eval_cons, Poly.eval_cons, ih]; ring

theorem Poly.eval_norm (v : ℕ → ℤ) (p : Poly) : (Poly.norm p).eval v = p.eval v := by
  have hf : ∀ q : Poly, Poly.eval v (q.filter (fun t => t.2 != 0)) = Poly.eval v q := by
    intro q
    induction q with
    | nil => rfl
    | cons t q ih =>
      by_cases h : t.2 = 0
      · simp only [List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true, ite_false]
        rw [ih, Poly.eval_cons, h]; ring
      · have : (t.2 != 0) = true := by simpa using h
        simp only [List.filter_cons, this, ite_true]
        rw [Poly.eval_cons, Poly.eval_cons, ih]
  have hfold : ∀ q : Poly, (q.foldr Poly.insertT []).eval v = q.eval v := by
    intro q
    induction q with
    | nil => rfl
    | cons t q ih => rw [List.foldr_cons, Poly.eval_insertT, ih, Poly.eval_cons]
  simp only [Poly.norm]
  rw [hf, hfold]

theorem Poly.eval_of_isZero (v : ℕ → ℤ) {p : Poly} (h : Poly.isZero p = true) : p.eval v = 0 := by
  rw [← Poly.eval_norm]
  simp only [Poly.isZero, List.isEmpty_iff] at h
  rw [h]; rfl

/-- Coefficients at codes `code (j + i)`: their sum is `dot`. -/
theorem eval_zipIdx (v : ℕ → ℤ) (code : ℕ → ℕ) : ∀ (l : List ℤ) (j : ℕ) (w : ℕ → ℤ),
    (∀ i, v (code (i + j)) = w i) →
      Poly.eval v ((l.zipIdx j).map (fun (p : ℤ × ℕ) => ([code p.2], p.1))) = dot l w
  | [], _, _, _ => by simp [Poly.eval, dot]
  | a :: l, j, w, hw => by
    rw [List.zipIdx_cons, List.map_cons, Poly.eval_cons,
      eval_zipIdx v code l (j + 1) (fun i => w (i + 1)) (fun i => by rw [← hw (i + 1)]; congr 2; omega)]
    have h0 := hw 0
    simp only [Nat.zero_add] at h0
    simp only [monoEval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one, h0, dot]

/-- The value of an affine expression as a polynomial, under an assignment that gives the
    program and logical variables their values. -/
theorem Lin.eval_toPoly (e : Lin) (ρ s : Env) (v : ℕ → ℤ) (hs : ∀ i, v (progCode i) = s i)
    (hl : ∀ i, v (logCode i) = ρ i) : (Lin.toPoly e).eval v = e.eval ρ s := by
  simp only [Lin.toPoly, Lin.eval]
  rw [Poly.eval_append, Poly.eval_append,
    show e.sv.zipIdx = e.sv.zipIdx 0 from rfl, show e.lv.zipIdx = e.lv.zipIdx 0 from rfl,
    eval_zipIdx v progCode e.sv 0 s (fun i => by simpa using hs i),
    eval_zipIdx v logCode e.lv 0 ρ (fun i => by simpa using hl i)]
  simp [Poly.eval, monoEval]

theorem prodOf_nonneg (v : ℕ → ℤ) (facts : List Poly) (hf : ∀ g ∈ facts, 0 ≤ g.eval v) :
    ∀ idx : List ℕ, 0 ≤ (prodOf facts idx).eval v := by
  intro idx
  induction idx with
  | nil => simp [prodOf, Poly.eval_const]
  | cons i idx ih =>
    simp only [prodOf, List.foldr_cons] at ih ⊢
    rw [Poly.eval_mul]
    refine mul_nonneg ?_ ih
    by_cases hi : i < facts.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hf _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega), Poly.eval_const]

/-- **Soundness of the certificates**: `n · f = Σ c · Π facts` with `n ≥ 1`, `c ≥ 0` and every
    fact nonnegative shows `f ≥ 0`. -/
theorem handelman_sound {facts : List Poly} {f : Poly} {n : ℕ} {cs : List (ℕ × List ℕ)}
    (h : handelmanOk facts f n cs = true) (v : ℕ → ℤ) (hf : ∀ g ∈ facts, 0 ≤ g.eval v) :
    0 ≤ f.eval v := by
  simp only [handelmanOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hz⟩ := h
  have h0 := Poly.eval_of_isZero v hz
  rw [Poly.eval_sub, Poly.eval_smul] at h0
  have hsum : ∀ cs' : List (ℕ × List ℕ),
      0 ≤ (cs'.foldr (fun t acc => Poly.add (Poly.smul t.1 (prodOf facts t.2)) acc) []).eval v := by
    intro cs'
    induction cs' with
    | nil => rfl
    | cons t cs' ih =>
      rw [List.foldr_cons, Poly.eval_add, Poly.eval_smul]
      exact add_nonneg (mul_nonneg (by positivity) (prodOf_nonneg v facts hf t.2)) ih
  have := hsum cs
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

/-! ### Example

Facts `x ≥ 0` and `y ≥ 0` (program variables `0` and `1`): `x y + x = 1 · (x y) + 1 · x` is
nonnegative; `x y - x` has no such certificate. -/

def exFacts : List Poly := [[([progCode 0], 1)], [([progCode 1], 1)]]

theorem exPoly_checks :
    handelmanOk exFacts [([progCode 0, progCode 1], 1), ([progCode 0], 1)] 1 [(1, [0, 1]), (1, [0])] = true := by
  decide

theorem exPoly_rejected :
    handelmanOk exFacts [([progCode 0, progCode 1], 1), ([progCode 0], -1)] 1 [(1, [0, 1]), (1, [0])] = false := by
  decide

end ImperativeOptimization.Checker
