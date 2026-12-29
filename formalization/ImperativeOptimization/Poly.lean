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
  rw [Lin.toPoly, Poly.eval_norm]
  simp only [Lin.toPolyAll, Lin.eval]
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
    rw [Poly.eval_norm, Poly.eval_mul]
    refine mul_nonneg ?_ ih
    by_cases hi : i < facts.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hf _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega), Poly.eval_const]

/-- **Soundness of the certificates**: `n · f = Σ c · Π facts` with `n ≥ 1`, `c ≥ 0` and every
    fact nonnegative shows `f ≥ 0`. -/
theorem handelman_sound {facts : List Poly} {f : Poly} {n r : ℕ} {cs : List (ℕ × List ℕ)}
    (h : handelmanOk facts f n r cs = true) (v : ℕ → ℤ) (hf : ∀ g ∈ facts, 0 ≤ g.eval v) :
    0 ≤ f.eval v := by
  simp only [handelmanOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hr⟩, hz⟩ := h
  have h0 := Poly.eval_of_isZero v hz
  rw [Poly.eval_sub, Poly.eval_add, Poly.eval_smul, Poly.eval_const] at h0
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
  have hr' : (r : ℤ) < n := by exact_mod_cast hr
  -- `n f + r ≥ 0` with `0 ≤ r < n`: `n f > -n`, so the integer `f` is at least `0`
  by_contra hneg
  have : f.eval v ≤ -1 := by omega
  nlinarith

/-! ### Comparison of polynomial potentials -/

/-- The value of a maximum: `max(0, e₁, …, eₙ)`. -/
def maxVal (f : List Lin) (ρ s : Env) : ℕ := (f.map (fun e => (e.eval ρ s).toNat)).foldr max 0

theorem maxVal_one (e : Lin) (ρ s : Env) : maxVal [e] ρ s = (e.eval ρ s).toNat := by simp [maxVal]

theorem le_maxVal {f : List Lin} {e : Lin} (h : e ∈ f) (ρ s : Env) : (e.eval ρ s).toNat ≤ maxVal f ρ s := by
  induction f with
  | nil => simp at h
  | cons a f ih =>
    simp only [maxVal, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxVal_le {f : List Lin} {ρ s : Env} {n : ℕ} (h : ∀ e ∈ f, (e.eval ρ s).toNat ≤ n) : maxVal f ρ s ≤ n := by
  induction f with
  | nil => simp [maxVal]
  | cons a f ih =>
    simp only [maxVal, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a (by simp)) (ih (fun e he => h e (by simp [he])))

/-- The forms of a factor replaced by forms of the same value. -/
theorem maxVal_map {f : List Lin} {g : Lin → Lin} {ρ s ρ' s' : Env}
    (h : ∀ e ∈ f, (g e).eval ρ s = e.eval ρ' s') : maxVal (f.map g) ρ s = maxVal f ρ' s' := by
  simp only [maxVal, List.map_map]
  congr 1
  exact List.map_congr_left (fun e he => by simp [h e he])

/-- The forms of a factor have the same value in two states. -/
theorem maxVal_congr {f : List Lin} {ρ s ρ' s' : Env}
    (h : ∀ e ∈ f, e.eval ρ s = e.eval ρ' s') : maxVal f ρ s = maxVal f ρ' s' := by
  simp only [maxVal]
  congr 1
  exact List.map_congr_left (fun e he => by simp [h e he])

/-- The value of a factor. -/
def facVal (f : Fac) (ρ s : Env) : ℕ :=
  match f with
  | .max es => maxVal es ρ s
  | .pow b e => b ^ (e.eval ρ s).toNat
  | .lg r e d => Nat.log r ((e.eval ρ s).toNat / max 1 (d.eval ρ s).toNat)

theorem facVal_one (e : Lin) (ρ s : Env) : facVal (.max [e]) ρ s = (e.eval ρ s).toNat := maxVal_one e ρ s

/-- A factor whose forms are each replaced by one of the same value. -/
theorem facVal_mapL {f : Fac} {g : Lin → Lin} {p : Lin → Bool} (hf : f.allL p = true) {ρ s ρ' s' : Env}
    (h : ∀ e, p e = true → (g e).eval ρ s = e.eval ρ' s') : facVal (f.mapL g) ρ s = facVal f ρ' s' := by
  cases f with
  | max es => exact maxVal_map (fun e he => h e (List.all_eq_true.mp hf e he))
  | pow b e => simp only [Fac.mapL, facVal, h e hf]
  | lg r e d =>
    simp only [Fac.allL, Bool.and_eq_true] at hf
    simp only [Fac.mapL, facVal, h e hf.1, h d hf.2]

theorem Fac.mapL_id (f : Fac) : f.mapL id = f := by cases f <;> simp [Fac.mapL]

theorem Fac.allL_true (f : Fac) : f.allL (fun _ => true) = true := by cases f <;> simp [Fac.allL]

/-- The value of a potential as a polynomial in its factors: `k + Σ q · Π f`. -/
def ppVal (A : PPot) (ρ s : Env) : ℕ :=
  A.k + (A.ts.map (fun t => t.1 * (t.2.map (fun f => facVal f ρ s)).prod)).sum

/-- An assignment of the polynomials' variables: program and logical variables, atoms. -/
def valOf (ρ s : Env) (atoms : ℕ → ℤ) (c : ℕ) : ℤ :=
  if c % 3 = 0 then s (c / 3) else if c % 3 = 1 then ρ (c / 3) else atoms (c / 3)

theorem valOf_prog (ρ s : Env) (atoms : ℕ → ℤ) (i : ℕ) : valOf ρ s atoms (progCode i) = s i := by
  have h1 : 3 * i % 3 = 0 := by omega
  have h2 : 3 * i / 3 = i := by omega
  simp [valOf, progCode, h1, h2]

theorem valOf_log (ρ s : Env) (atoms : ℕ → ℤ) (i : ℕ) : valOf ρ s atoms (logCode i) = ρ i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp [valOf, logCode, h1, h2]

theorem valOf_atom (ρ s : Env) (atoms : ℕ → ℤ) (i : ℕ) : valOf ρ s atoms (atomCode i) = atoms i := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp [valOf, atomCode, h1, h2]

theorem Lin.eval_toPoly' (e : Lin) (ρ s : Env) (atoms : ℕ → ℤ) :
    (Lin.toPoly e).eval (valOf ρ s atoms) = e.eval ρ s :=
  Lin.eval_toPoly e ρ s _ (valOf_prog ρ s atoms) (valOf_log ρ s atoms)

/-- The signs decided in a case hold in the state. -/
def Consistent (dec : List (Lin × Bool)) (ρ s : Env) : Prop :=
  ∀ d ∈ dec, (d.2 = true → 0 ≤ d.1.eval ρ s) ∧ (d.2 = false → d.1.eval ρ s ≤ 0)

theorem lookup_mem {dec : List (Lin × Bool)} {e : Lin} {b : Bool} (h : dec.lookup e = some b) :
    (e, b) ∈ dec := by
  induction dec with
  | nil => simp at h
  | cons d dec ih =>
    obtain ⟨e', b'⟩ := d
    by_cases he : e = e'
    · subst he; simp [List.lookup] at h; subst h; simp
    · have : (e == e') = false := by simpa using he
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem decGe_sound {dec : List (Lin × Bool)} {ρ s : Env} (hc : Consistent dec ρ s) {e g : Lin}
    (h0 : 0 ≤ e.eval ρ s) (h : decGe dec e g = true) : g.eval ρ s ≤ e.eval ρ s := by
  simp only [decGe, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | h) | h) | h
  · exact le_refl _
  · have := (hc _ (lookup_mem h)).2 rfl
    simp only at this; linarith
  · have := (hc _ (lookup_mem h)).1 rfl
    simp only [Lin.add_eval, Lin.smul_eval] at this; linarith
  · have := (hc _ (lookup_mem h)).2 rfl
    simp only [Lin.add_eval, Lin.smul_eval] at this; linarith

theorem factorPoly_eval {dec : List (Lin × Bool)} {ρ s : Env} (hc : Consistent dec ρ s) (atoms : ℕ → ℤ)
    {f : List Lin} {p : Poly} (h : factorPoly dec f = some p) :
    p.eval (valOf ρ s atoms) = (maxVal f ρ s : ℤ) := by
  unfold factorPoly at h
  split at h
  · rename_i h0
    simp only [Option.some.injEq] at h; subst h
    simp only [List.all_eq_true, decide_eq_true_eq] at h0
    have : maxVal f ρ s ≤ 0 := maxVal_le (fun e he => by
      have := (hc _ (lookup_mem (h0 e he))).2 rfl
      simp only at this; omega)
    rw [Poly.eval_const]; omega
  · cases hf : f.find? (fun e => decide (dec.lookup e = some true) && f.all (decGe dec e)) with
    | none => simp [hf] at h
    | some e =>
      simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
      have h0 := (hc _ (lookup_mem hp.1)).1 rfl
      simp only at h0
      have h1 := le_maxVal (List.mem_of_find?_eq_some hf) ρ s
      have h2 : maxVal f ρ s ≤ (e.eval ρ s).toNat :=
        maxVal_le (fun g hg => by have := decGe_sound hc h0 (hp.2 g hg); omega)
      rw [Lin.eval_toPoly']; omega

theorem factorsPoly_eval {val : Fac → Option Poly} {v : ℕ → ℤ} {ρ s : Env}
    (hval : ∀ f p, val f = some p → p.eval v = (facVal f ρ s : ℤ)) :
    ∀ (l : List Fac) (q : Poly), factorsPoly val l = some q →
      q.eval v = ((l.map (fun f => facVal f ρ s)).prod : ℕ)
  | [], q, h => by simp [factorsPoly] at h; subst h; simp [Poly.eval_const]
  | f :: l, q, h => by
    simp only [factorsPoly] at h
    cases h1 : val f with
    | none => simp [h1] at h
    | some p =>
      cases h2 : factorsPoly val l with
      | none => simp [h1, h2] at h
      | some r =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        rw [Poly.eval_mul, hval f p h1, factorsPoly_eval hval l r h2]
        simp

theorem termsPoly_eval {val : Fac → Option Poly} {v : ℕ → ℤ} {ρ s : Env}
    (hval : ∀ f p, val f = some p → p.eval v = (facVal f ρ s : ℤ)) :
    ∀ (ts : List (ℕ × List Fac)) (q : Poly), termsPoly val ts = some q →
      q.eval v = ((ts.map (fun t => t.1 * (t.2.map (fun f => facVal f ρ s)).prod)).sum : ℕ)
  | [], q, h => by simp [termsPoly] at h; subst h; simp [Poly.eval]
  | t :: ts, q, h => by
    simp only [termsPoly] at h
    cases h1 : factorsPoly val t.2 with
    | none => simp [h1] at h
    | some f =>
      cases h2 : termsPoly val ts with
      | none => simp [h1, h2] at h
      | some a =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        rw [Poly.eval_add, Poly.eval_smul, factorsPoly_eval hval t.2 f h1, termsPoly_eval hval ts a h2]
        simp only [List.map_cons, List.sum_cons]; push_cast; ring

/-- A potential's polynomial has its value where each factor's reading has the factor's. -/
theorem potPoly_eval {val : Fac → Option Poly} {v : ℕ → ℤ} {ρ s : Env}
    (hval : ∀ f p, val f = some p → p.eval v = (facVal f ρ s : ℤ)) {A : PPot} {q : Poly}
    (h : potPoly val A = some q) : q.eval v = (ppVal A ρ s : ℤ) := by
  unfold potPoly at h
  cases h1 : termsPoly val A.ts with
  | none => simp [h1] at h
  | some a =>
    simp only [h1, Option.map_some, Option.some.injEq] at h; subst h
    rw [Poly.eval_add, Poly.eval_const, termsPoly_eval hval A.ts a h1]
    simp [ppVal]

/-- Two forms of the same value (`Lin.same`). -/
theorem Lin.same_eval {a b : Lin} (h : Lin.same a b = true) (ρ s : Env) : a.eval ρ s = b.eval ρ s := by
  simp only [Lin.same, Bool.and_eq_true] at h
  have h0 : holds ([] : List Lin) ρ s := fun e he => by simp at he
  have h1 := entails1_sound h.1 h0
  have h2 := entails1_sound h.2 h0
  rw [Lin.add_eval, Lin.smul_eval] at h1 h2
  linarith

theorem facVal_same {f g : Fac} (h : f.same g = true) (ρ s : Env) : facVal f ρ s = facVal g ρ s := by
  cases f <;> cases g <;> simp only [Fac.same, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · rw [h]
  · obtain ⟨rfl, h1⟩ := h
    simp only [facVal, Lin.same_eval h1 ρ s]
  · obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    simp only [facVal, Lin.same_eval h1 ρ s, Lin.same_eval h2 ρ s]

theorem atomIdx_some : ∀ {l : List Fac} {f : Fac} {j : ℕ}, atomIdx l f = some j →
    ∃ g, l[j]? = some g ∧ g.same f = true
  | [], f, j, h => by simp [atomIdx] at h
  | g :: l, f, j, h => by
    simp only [atomIdx] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq] at h; subst h; exact ⟨g, by simp, hg⟩
    · cases h1 : atomIdx l f with
      | none => simp [h1] at h
      | some i =>
        simp only [h1, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨g', hg', hs⟩ := atomIdx_some h1
        exact ⟨g', by simpa using hg', hs⟩

/-- The atoms' values: those of the factors. -/
def atomVals (At : List Fac) (ρ s : Env) (j : ℕ) : ℤ := facVal (At.getD j (.max [])) ρ s

theorem atomVals_get {At : List Fac} {j : ℕ} {f : Fac} (h : At[j]? = some f) (ρ s : Env) :
    atomVals At ρ s j = facVal f ρ s := by simp [atomVals, List.getD_eq_getElem?_getD, h]

theorem atomVar_eval (ρ s : Env) (atoms : ℕ → ℤ) (j : ℕ) : (atomVar j).eval (valOf ρ s atoms) = atoms j := by
  simp [atomVar, Poly.eval_cons, Poly.eval_nil, monoEval, valOf_atom]

theorem atomPoly_eval {At : List Fac} {f : Fac} {p : Poly} (h : atomPoly At f = some p) (ρ s : Env) :
    p.eval (valOf ρ s (atomVals At ρ s)) = (facVal f ρ s : ℤ) := by
  unfold atomPoly at h
  cases h1 : atomIdx At f with
  | none => simp [h1] at h
  | some j =>
    simp only [h1, Option.map_some, Option.some.injEq] at h; subst h
    obtain ⟨g, hg, hs⟩ := atomIdx_some h1
    rw [atomVar_eval, atomVals_get hg, facVal_same hs]

theorem facPoly_eval {dec : List (Lin × Bool)} {At : List Fac} {f : Fac} {p : Poly} {ρ s : Env}
    (hc : Consistent dec ρ s) (h : facPoly dec At f = some p) :
    p.eval (valOf ρ s (atomVals At ρ s)) = (facVal f ρ s : ℤ) := by
  cases f with
  | max es => exact factorPoly_eval hc _ h
  | pow b e => exact atomPoly_eval h ρ s
  | lg r e d => exact atomPoly_eval h ρ s

theorem atomFacts_nonneg (At : List Fac) (ρ s : Env) :
    ∀ g ∈ atomFacts At, 0 ≤ g.eval (valOf ρ s (atomVals At ρ s)) := by
  intro g hg
  simp only [atomFacts, List.mem_flatMap] at hg
  obtain ⟨⟨f, j⟩, hj, hg⟩ := hg
  have hget : At[j]? = some f := by simpa using List.mem_zipIdx_iff_getElem?.mp hj
  have hv := atomVals_get hget ρ s
  cases f with
  | max es =>
    simp only [atomFact, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨e, he, rfl⟩
    · rw [atomVar_eval, hv]; positivity
    · rw [Poly.eval_sub, atomVar_eval, Lin.eval_toPoly', hv]
      have h1 := Int.self_le_toNat (e.eval ρ s)
      have h2 := le_maxVal he ρ s
      simp only [facVal]
      zify at h2; linarith
  | pow b e =>
    simp only [atomFact, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [atomVar_eval, hv]; positivity
    rw [Poly.eval_sub, atomVar_eval, Poly.eval_const, hv]
    by_cases hb : b = 0
    · simp only [hb, ite_true]; simp
    · simp only [hb, ite_false, facVal]
      have : 1 ≤ b ^ (e.eval ρ s).toNat := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hb)
      zify at this ⊢; linarith
  | lg r e d =>
    simp only [atomFact, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
    rw [atomVar_eval, hv]; positivity

/-- The variables of the quotients `qs` hold their values. -/
def QuotsOk (qs : List Quot) (ρ s : Env) : Prop :=
  ∀ z ∈ qs, s z.q = max 0 (z.e.eval ρ s) / max 1 (z.d.eval ρ s)

theorem quotsOk_nil (ρ s : Env) : QuotsOk [] ρ s := fun z hz => by simp at hz

theorem decPos_sound {dec : List (Lin × Bool)} {ρ s : Env} (hc : Consistent dec ρ s) {e : Lin}
    (h : decPos dec e = true) : 0 ≤ e.eval ρ s := by
  simp only [decPos, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, h2, rfl⟩ := h
  exact (hc d hd).1 h2

theorem quotFacts_nonneg {qs : List Quot} {dec : List (Lin × Bool)} {ρ s : Env}
    (hc : Consistent dec ρ s) (hq : QuotsOk qs ρ s) (atoms : ℕ → ℤ) :
    ∀ g ∈ quotFacts dec qs, 0 ≤ g.eval (valOf ρ s atoms) := by
  intro g hg
  rw [quotFacts, List.mem_append] at hg
  rcases hg with hg | hg
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
    have h0 : 0 ≤ s z.q := by
      rw [hq z hz]
      exact Int.ediv_nonneg (le_max_left _ _) (by have := le_max_left 1 (z.d.eval ρ s); omega)
    simpa [Poly.eval_cons, Poly.eval_nil, monoEval, valOf_prog] using h0
  simp only [List.mem_flatMap] at hg
  obtain ⟨z, hz, hg⟩ := hg
  have hv := hq z hz
  have hqv : (Poly.mul [([progCode z.q], 1)] z.d.toPoly).eval (valOf ρ s atoms) =
      s z.q * z.d.eval ρ s := by
    rw [Poly.eval_mul, Lin.eval_toPoly']
    simp [Poly.eval_cons, Poly.eval_nil, monoEval, valOf_prog]
  by_cases he : decPos dec z.e = true
  · have he0 := decPos_sound hc he
    simp only [he, ite_true] at hg
    rw [max_eq_right he0] at hv
    have hD : 1 ≤ max 1 (z.d.eval ρ s) := le_max_left _ _
    have hq0 : 0 ≤ s z.q := by rw [hv]; exact Int.ediv_nonneg he0 (by omega)
    have hle : s z.q * max 1 (z.d.eval ρ s) ≤ z.e.eval ρ s := by
      rw [hv]; exact Int.ediv_mul_le _ (by omega)
    simp only [List.mem_singleton] at hg
    subst hg
    rw [Poly.eval_sub, hqv, Lin.eval_toPoly']
    have := mul_le_mul_of_nonneg_left (le_max_right 1 (z.d.eval ρ s)) hq0
    linarith
  · simp [he] at hg

theorem caseFacts_nonneg {P : List Lin} {At : List Fac} {dec : List (Lin × Bool)} {qs : List Quot} {F : List Poly}
    {ρ s : Env} (hP : holds P ρ s) (hc : Consistent dec ρ s) (hq : QuotsOk qs ρ s)
    (hF : ∀ g ∈ F, 0 ≤ g.eval (valOf ρ s (atomVals At ρ s))) :
    ∀ g ∈ caseFacts P At dec qs F, 0 ≤ g.eval (valOf ρ s (atomVals At ρ s)) := by
  intro g hg
  simp only [caseFacts, List.mem_append, List.mem_map, decFacts, sgnPoly] at hg
  rcases hg with (((⟨e, he, rfl⟩ | ⟨d, hd, rfl⟩) | hg) | hg) | hg
  · rw [Lin.eval_toPoly', Lin.smul_eval]; have := hP e he; linarith
  · have := hc d hd
    cases hb : d.2 with
    | true => simp only [ite_true]; rw [Lin.eval_toPoly']; exact this.1 hb
    | false =>
      simp only [Bool.false_eq_true, ite_false]; rw [Lin.eval_toPoly', Lin.smul_eval]
      have := this.2 hb; linarith
  · exact atomFacts_nonneg At ρ s g hg
  · exact quotFacts_nonneg hc hq _ g hg
  · exact hF g hg

/-- **Soundness of the comparison of polynomial potentials.** -/
theorem polyCheck_sound {P : List Lin} {w : ℕ} {B A : PPot} {qs : List Quot} {F : List Poly} {ρ s : Env}
    (hP : holds P ρ s) (hq : QuotsOk qs ρ s)
    (hF : ∀ g ∈ F, 0 ≤ g.eval (valOf ρ s (atomVals (atomsOf B A) ρ s))) :
    ∀ (tree : CaseTree) (dec : List (Lin × Bool)), Consistent dec ρ s →
      polyCheck P w B A qs F dec tree = true → w + ppVal B ρ s ≤ ppVal A ρ s
  | .leaf n r cs, dec, hc, h => by
    simp only [polyCheck] at h
    cases ha : potPoly (atomPoly (atomsOf B A)) A with
    | none => simp [ha] at h
    | some ap =>
      cases hb : potPoly (facPoly dec (atomsOf B A)) B with
      | none => simp [ha, hb] at h
      | some bp =>
        rw [ha, hb] at h
        have := handelman_sound h (valOf ρ s (atomVals (atomsOf B A) ρ s)) (caseFacts_nonneg hP hc hq hF)
        rw [Poly.eval_sub, Poly.eval_sub, Poly.eval_const, potPoly_eval (fun f p hp => atomPoly_eval hp ρ s) ha,
          potPoly_eval (fun f p hp => facPoly_eval hc hp) hb] at this
        omega
  | .dead n r cs, dec, hc, h => by
    simp only [polyCheck] at h
    have := handelman_sound h (valOf ρ s (atomVals (atomsOf B A) ρ s)) (caseFacts_nonneg hP hc hq hF)
    rw [Poly.eval_const] at this; omega
  | .split e t f, dec, hc, h => by
    simp only [polyCheck, Bool.and_eq_true] at h
    by_cases he : 0 ≤ e.eval ρ s
    · refine polyCheck_sound hP hq hF t _ ?_ h.1
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨fun _ => he, fun h' => by simp at h'⟩
      · exact hc d hd
    · refine polyCheck_sound hP hq hF f _ ?_ h.2
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨fun h' => by simp at h', fun _ => by simp only; omega⟩
      · exact hc d hd
  | .fix e b n r cs t, dec, hc, h => by
    simp only [polyCheck, Bool.and_eq_true] at h
    have hs := handelman_sound h.1 (valOf ρ s (atomVals (atomsOf B A) ρ s)) (caseFacts_nonneg hP hc hq hF)
    refine polyCheck_sound hP hq hF t _ ?_ h.2
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · cases b with
      | true =>
        simp only [sgnPoly, ite_true] at hs; rw [Lin.eval_toPoly'] at hs
        exact ⟨fun _ => hs, fun h' => by simp at h'⟩
      | false =>
        simp only [sgnPoly, Bool.false_eq_true, ite_false] at hs; rw [Lin.eval_toPoly', Lin.smul_eval] at hs
        exact ⟨fun h' => by simp at h', fun _ => by simp only; linarith⟩
    · exact hc d hd

/-! ### Example

Facts `x ≥ 0` and `y ≥ 0` (program variables `0` and `1`): `x y + x = 1 · (x y) + 1 · x` is
nonnegative; `x y - x` has no such certificate. -/

def exFacts : List Poly := [[([progCode 0], 1)], [([progCode 1], 1)]]

theorem exPoly_checks :
    handelmanOk exFacts [([progCode 0, progCode 1], 1), ([progCode 0], 1)] 1 0 [(1, [0, 1]), (1, [0])] = true := by
  decide

theorem exPoly_rejected :
    handelmanOk exFacts [([progCode 0, progCode 1], 1), ([progCode 0], -1)] 1 0 [(1, [0, 1]), (1, [0])] = false := by
  decide

/-- One iteration of an outer loop under `i ≥ 1` (`i = s 0`, `m = s 1`):
    `max(0, i) max(0, m) ≥ max(0, i - 1) max(0, m) + max(0, m)`, by cases on the signs of `i - 1`
    and `m`. -/
def exI : Lin := ⟨[1], [], 0⟩
def exM : Lin := ⟨[0, 1], [], 0⟩
def exI1 : Lin := ⟨[1], [], -1⟩

def exPolyA : PPot := ⟨0, [(1, [.max [exI], .max [exM]])]⟩
def exPolyB (k : ℕ) : PPot := ⟨0, [(1, [.max [exI1], .max [exM]]), (k, [.max [exM]])]⟩

def exTree : CaseTree :=
  .split exI1
    (.split exM (.leaf 1 0 [(1, [4, 5]), (1, [0, 6]), (1, [6])]) (.leaf 1 0 [(1, [3, 5])]))
    (.split exM (.leaf 1 0 [(1, [4, 5]), (1, [0, 5]), (1, [6])]) (.leaf 1 0 [(1, [3, 5])]))

theorem exPolyCmp_checks : polyCheck [⟨[-1], [], 1⟩] 0 (exPolyB 1) exPolyA [] [] [] exTree = true := by decide

/-- Refused: passing `2 max(0, m)` for an iteration that frees only `max(0, m)`. -/
theorem exPolyCmp_rejected : polyCheck [⟨[-1], [], 1⟩] 0 (exPolyB 2) exPolyA [] [] [] exTree = false := by decide

/-! Maxima of several forms. `while (x < n || y < m) { x++; y++; }` (weights 2, 2 and 4, say): the potential
`8 max(0, n - x, m - y)` pays 8 at each iteration, here the one entered by `x < n`; no sum of terms
`max(0, e)` equals it. The case tree decides which form of the smaller maximum is the larger one. -/

def exMx1 : Lin := ⟨[-1, 0, 1], [], -1⟩
def exMx2 : Lin := ⟨[0, -1, 0, 1], [], -1⟩

def exMaxA : PPot := ⟨0, [(8, [.max [⟨[-1, 0, 1], [], 0⟩, ⟨[0, -1, 0, 1], [], 0⟩]])]⟩
def exMaxB : PPot := ⟨0, [(8, [.max [exMx1, exMx2]])]⟩

def exMaxTree : CaseTree :=
  .split (exMx1.add (exMx2.smul (-1)))
    (.fix exMx1 true 1 0 [(1, [0])] (.leaf 1 0 [(8, [4])]))
    (.fix exMx2 true 1 0 [(1, [0]), (1, [1])] (.leaf 1 0 [(8, [5])]))

theorem exMax_checks : polyCheck [⟨[1, 0, -1], [], 1⟩] 8 exMaxB exMaxA [] [] [] exMaxTree = true := by decide

/-- Nine units per iteration are not paid. -/
theorem exMax_9_rejected : polyCheck [⟨[1, 0, -1], [], 1⟩] 9 exMaxB exMaxA [] [] [] exMaxTree = false := by decide

/-- `max(0, x + y) ≤ max(0, 2 x, 2 y)`: half of each form, no case for which of the two is larger. -/
def exMean : CaseTree := .split ⟨[1, 1], [], 0⟩ (.leaf 2 0 [(1, [2]), (1, [3])]) (.leaf 1 0 [(1, [1])])

theorem exMean_checks : polyCheck [] 0 ⟨0, [(1, [.max [⟨[1, 1], [], 0⟩]])]⟩
    ⟨0, [(1, [.max [⟨[2], [], 0⟩, ⟨[0, 2], [], 0⟩]])]⟩ [] [] [] exMean = true := by decide

/-- `max(0, x + y) ≤ max(0, x, y)` is false (`x = y = 1`). -/
theorem exMean_rejected : polyCheck [] 0 ⟨0, [(1, [.max [⟨[1, 1], [], 0⟩]])]⟩
    ⟨0, [(1, [.max [⟨[1], [], 0⟩, ⟨[0, 1], [], 0⟩]])]⟩ [] [] [] exMean = false := by decide

/-- `q · d ≤ x` for `q = ⌊x / d⌋`, `x ≥ 0`, `d ≥ 1` (`x`, `d`, `q` the variables 0, 1, 2): the
    products of a quotient and its denominator (`quotFacts`). -/
def exQuotTree : CaseTree :=
  .fix ⟨[1], [], 0⟩ true 1 0 [(1, [0])] (.fix ⟨[0, 0, 1], [], 0⟩ true 1 0 [(1, [5])]
    (.fix ⟨[0, 1], [], 0⟩ true 1 0 [(1, [1]), (1, [])] (.leaf 1 0 [(1, [6]), (1, [8])])))

theorem exQuot_checks : polyCheck [⟨[-1], [], 0⟩, ⟨[0, -1], [], 1⟩] 0
    ⟨0, [(1, [.max [⟨[0, 0, 1], [], 0⟩], .max [⟨[0, 1], [], 0⟩]])]⟩ ⟨0, [(1, [.max [⟨[1], [], 0⟩]])]⟩
    [⟨2, ⟨[1], [], 0⟩, ⟨[0, 1], [], 0⟩⟩] [] [] exQuotTree = true := by decide

/-- Not when `q` is any variable. -/
theorem exQuot_rejected : polyCheck [⟨[-1], [], 0⟩, ⟨[0, -1], [], 1⟩] 0
    ⟨0, [(1, [.max [⟨[0, 0, 1], [], 0⟩], .max [⟨[0, 1], [], 0⟩]])]⟩ ⟨0, [(1, [.max [⟨[1], [], 0⟩]])]⟩
    [] [] [] exQuotTree = false := by decide

end ImperativeOptimization.Checker
