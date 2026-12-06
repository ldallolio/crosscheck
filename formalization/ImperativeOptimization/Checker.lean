/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Tactic
import ImperativeOptimization.Language
import ImperativeOptimization.CheckerCore

namespace ImperativeOptimization.Checker

/-!
# A verified checker for linear cost certificates

`Language` gives a cost logic over arbitrary states and predicates. This module fixes a
concrete, executable instance and a *checker*:

* states are valuations `ℕ → ℤ` of integer variables; expressions, guards, assertions
  and potentials are affine with integer coefficients (`PExp`, `Lin`);
* a certificate is a program annotated with assertions, bounds, loop invariants,
  potentials and Farkas multipliers (`ACmd`);
* `check P c B Q : Bool` decides, by structural recursion and integer arithmetic only,
  whether the annotations justify the triple `{P} c {Q}` with bound `B`;
* `check_sound`: if `check P c B Q = true` then the triple is valid in the sense of
  `Language.Valid`; `certified_cost_le` restates it: every execution of the program from
  a state satisfying `P`, terminated or not, costs at most `B`.

The definitions (everything the checker program runs) are in `CheckerCore`, which does
not depend on mathlib; this file proves their properties.

The checker does not search: every implication it needs is given with its Farkas
multipliers and verified by comparing coefficients (`entails1`). An analyser, however
complex and unverified, only has to *emit* such a certificate.

Assertions may mention *logical variables* (a second valuation `ρ`), which programs
cannot modify; the loop rule uses one to state that the potential decreases.
-/

theorem dot_vadd (l m : List ℤ) (f : Env) : dot (vadd l m) f = dot l f + dot m f := by
  induction l generalizing m f with
  | nil => simp [vadd, dot]
  | cons a l ih =>
    cases m with
    | nil => simp [vadd, dot]
    | cons b m => simp only [vadd, dot, ih]; ring

theorem dot_vsmul (k : ℤ) (l : List ℤ) (f : Env) : dot (vsmul k l) f = k * dot l f := by
  induction l generalizing f with
  | nil => simp [vsmul, dot]
  | cons a l ih =>
    have := ih (fun i => f (i + 1))
    simp only [vsmul, List.map_cons, dot] at this ⊢
    rw [this]; ring

theorem dot_unit (i : ℕ) (f : Env) : dot (unit i) f = f i := by
  induction i generalizing f with
  | zero => simp [unit, dot]
  | succ i ih => simp [unit, dot, ih]

theorem dot_isZero {l : List ℤ} (h : isZero l = true) (f : Env) : dot l f = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dot, h.1, ih (by simpa [isZero] using h.2)]

theorem dot_update (l : List ℤ) (f : Env) (i : ℕ) (v : ℤ) :
    dot l (Function.update f i v) = dot l f + coeff l i * (v - f i) := by
  induction l generalizing f i with
  | nil => simp [dot, coeff]
  | cons a l ih =>
    cases i with
    | zero =>
      have h : (fun j => Function.update f 0 v (j + 1)) = fun j => f (j + 1) := by
        funext j; simp [Function.update]
      simp only [dot, h, coeff, List.getD_cons_zero]
      simp; ring
    | succ i =>
      have h : (fun j => Function.update f (i + 1) v (j + 1)) =
          Function.update (fun j => f (j + 1)) i v := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update, hj]
      have h0 : Function.update f (i + 1) v 0 = f 0 := by simp [Function.update]
      simp only [dot, h, h0, ih, coeff, List.getD_cons_succ]; ring

/-! ### Affine expressions and assertions -/

@[simp] theorem holds_cons (e : Lin) (A : List Lin) (ρ s : Env) :
    holds (e :: A) ρ s ↔ e.eval ρ s ≤ 0 ∧ holds A ρ s := by
  simp [holds]

theorem nePos_eval (a : PExp) (s : Env) : (nePos a).eval s = 1 - a.eval s := by
  simp only [nePos, PExp.eval, dot_vsmul]; ring

theorem nonnegLin_eval (a : PExp) (ρ s : Env) : (nonnegLin a).eval ρ s = -a.eval s := by
  simp [nonnegLin, Lin.eval, PExp.eval, dot, dot_vsmul]; ring

theorem neLin_eval (a : PExp) (ρ s : Env) : (neLin a).eval ρ s = 1 - a.eval s := by
  simp [neLin, Lin.eval, PExp.eval, dot, dot_vsmul]; ring

theorem neNegLin_eval (a : PExp) (ρ s : Env) : (neNegLin a).eval ρ s = a.eval s + 1 := by
  simp [neNegLin, Lin.eval, PExp.eval, dot]; ring

theorem PExp.toLin_eval (a : PExp) (ρ s : Env) : a.toLin.eval ρ s = a.eval s := by
  simp [PExp.toLin, Lin.eval, PExp.eval, dot]

theorem PExp.negLin_eval (a : PExp) (ρ s : Env) : a.negLin.eval ρ s = 1 - a.eval s := by
  simp [PExp.negLin, Lin.eval, PExp.eval, dot, dot_vsmul]; ring

theorem Lin.add_eval (e f : Lin) (ρ s : Env) : (e.add f).eval ρ s = e.eval ρ s + f.eval ρ s := by
  simp [Lin.add, Lin.eval, dot_vadd]; ring

theorem Lin.smul_eval (k : ℤ) (e : Lin) (ρ s : Env) : (e.smul k).eval ρ s = k * e.eval ρ s := by
  simp [Lin.smul, Lin.eval, dot_vsmul]; ring

theorem Lin.subst_eval (e : Lin) (x : ℕ) (a : PExp) (ρ s : Env) :
    (e.subst x a).eval ρ s = e.eval ρ (Function.update s x (a.eval s)) := by
  simp only [Lin.subst, Lin.eval, PExp.eval, dot_vadd, dot_vsmul, dot_unit, dot_update]
  ring

/-- Changing a program variable changes the value by its coefficient. -/
theorem Lin.eval_update (e : Lin) (ρ s : Env) (x : ℕ) (v : ℤ) :
    e.eval ρ (Function.update s x v) = e.eval ρ s + coeff e.sv x * (v - s x) := by
  simp only [Lin.eval, dot_update]; ring

/-- Changing a logical variable changes the value by its coefficient. -/
theorem Lin.eval_update_logical (e : Lin) (ρ s : Env) (j : ℕ) (v : ℤ) :
    e.eval (Function.update ρ j v) s = e.eval ρ s + coeff e.lv j * (v - ρ j) := by
  simp only [Lin.eval, dot_update]; ring

/-! ### Farkas certificates -/

theorem comb_nonpos (lam : List ℕ) (ps : List Lin) (ρ s : Env) (h : holds ps ρ s) :
    (comb lam ps).eval ρ s ≤ 0 := by
  induction lam generalizing ps with
  | nil => simp [comb, Lin.eval, dot]
  | cons k lam ih =>
    cases ps with
    | nil => simp [comb, Lin.eval, dot]
    | cons p ps =>
      rw [holds_cons] at h
      have h1 := ih ps h.2
      have h2 : (k : ℤ) * p.eval ρ s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) h.1
      simp only [comb, Lin.add_eval, Lin.smul_eval]
      linarith

theorem entails1_sound {ps : List Lin} {g : Lin} {cert : ℕ × List ℕ}
    (h : entails1 ps g cert = true) {ρ s : Env} (hps : holds ps ρ s) : g.eval ρ s ≤ 0 := by
  simp only [entails1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmu, hsv⟩, hlv⟩, hc⟩ := h
  -- `μ g - Σ λᵢ pᵢ` is the constant `r < μ`; with `Σ λᵢ pᵢ ≤ 0`, `μ g < μ`, so the integer
  -- `g` is at most `0` (one Chvátal–Gomory rounding)
  have hr : ((g.smul cert.1).add ((comb cert.2 ps).smul (-1))).eval ρ s < cert.1 := by
    simp only [Lin.eval, dot_isZero hsv, dot_isZero hlv]
    linarith
  rw [Lin.add_eval, Lin.smul_eval, Lin.smul_eval] at hr
  have hcomb := comb_nonpos cert.2 ps ρ s hps
  have hmu' : (0 : ℤ) < cert.1 := by exact_mod_cast hmu
  by_contra hg
  push Not at hg
  have h1 : (1 : ℤ) ≤ g.eval ρ s := hg
  have := mul_le_mul_of_nonneg_left h1 (le_of_lt hmu')
  linarith

theorem entailsAll_sound {ps gs : List Lin} {certs : List (ℕ × List ℕ)}
    (h : entailsAll ps gs certs = true) {ρ s : Env} (hps : holds ps ρ s) : holds gs ρ s := by
  induction gs generalizing certs with
  | nil => intro e he; cases he
  | cons g gs ih =>
    cases certs with
    | nil => simp [entailsAll] at h
    | cons cert certs =>
      simp only [entailsAll, Bool.and_eq_true] at h
      rw [holds_cons]
      exact ⟨entails1_sound h.1 hps, ih h.2⟩

/-! ### Symbolic bounds -/

theorem dotN_nadd (l m : List ℕ) (f : Env) : dotN (nadd l m) f = dotN l f + dotN m f := by
  induction l generalizing m f with
  | nil => simp [nadd, dotN]
  | cons a l ih =>
    cases m with
    | nil => simp [nadd, dotN]
    | cons b m => simp only [nadd, dotN, ih]; ring

theorem dotN_nsmul (k : ℕ) (l : List ℕ) (f : Env) : dotN (nsmul k l) f = k * dotN l f := by
  induction l generalizing f with
  | nil => simp [nsmul, dotN]
  | cons a l ih =>
    have := ih (fun i => f (i + 1))
    simp only [nsmul, List.map_cons, dotN] at this ⊢
    rw [this]; ring

theorem dotN_nil_le (l : List ℕ) (h : nle l [] = true) (f : Env) : dotN l f = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [nle, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dotN, h.1, ih h.2]

theorem nle_dotN {l m : List ℕ} (h : nle l m = true) (f : Env) : dotN l f ≤ dotN m f := by
  induction l generalizing m f with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases m with
    | nil =>
      have := dotN_nil_le (a :: l) h f
      simp [this]
    | cons b m =>
      simp only [nle, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [dotN]
      have := ih h.2 (fun i => f (i + 1))
      have : a * (f 0).toNat ≤ b * (f 0).toNat := Nat.mul_le_mul_right _ h.1
      omega

theorem dotN_zero {l : List ℕ} (h : l.all (· = 0) = true) (f : Env) : dotN l f = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dotN, h.1, ih (by simpa using h.2)]

theorem dot_ofNat_zero {l : List ℕ} (h : l.all (· = 0) = true) (f : Env) :
    dot (l.map Int.ofNat) f = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dot, h.1, ih (by simpa using h.2)]

/-- A natural-coefficient combination of values is at most the same combination of their
    positive parts. -/
theorem dot_ofNat_le (l : List ℕ) (f : Env) : dot (l.map Int.ofNat) f ≤ (dotN l f : ℤ) := by
  induction l generalizing f with
  | nil => simp [dot, dotN]
  | cons a l ih =>
    have := ih (fun i => f (i + 1))
    simp only [List.map_cons, dot, dotN]
    push_cast
    have h1 : (a : ℤ) * f 0 ≤ (a : ℤ) * ((f 0).toNat : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.self_le_toNat (f 0)) (Int.natCast_nonneg a)
    have h2 : ((a : ℕ) : ℤ) = Int.ofNat a := rfl
    rw [← h2]
    linarith

theorem dotN_update {l : List ℕ} {j : ℕ} (h : ncoeff l j = 0) (f : Env) (v : ℤ) :
    dotN l (Function.update f j v) = dotN l f := by
  induction l generalizing f j with
  | nil => rfl
  | cons a l ih =>
    cases j with
    | zero =>
      have e : (fun i => Function.update f 0 v (i + 1)) = fun i => f (i + 1) := by
        funext i; simp [Function.update]
      simp only [ncoeff, List.getD_cons_zero] at h
      simp [dotN, h]
    | succ j =>
      have e : (fun i => Function.update f (j + 1) v (i + 1)) =
          Function.update (fun i => f (i + 1)) j v := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi]
      have h0 : Function.update f (j + 1) v 0 = f 0 := by simp [Function.update]
      simp only [ncoeff, List.getD_cons_succ] at h
      simp only [dotN, e, h0, ih h]

/-! ### Quadratic terms -/

@[simp] theorem dotQ_nil (f : Env) : dotQ [] f = 0 := rfl

theorem dotQ_append (a b : List (ℕ × ℕ × ℕ)) (f : Env) :
    dotQ (a ++ b) f = dotQ a f + dotQ b f := by
  induction a with
  | nil => simp [dotQ]
  | cons t a ih => obtain ⟨x, i, j⟩ := t; simp only [List.cons_append, dotQ, ih]; ring

theorem dotQ_smul (k : ℕ) (q : List (ℕ × ℕ × ℕ)) (f : Env) :
    dotQ (q.map (fun t => (k * t.1, t.2))) f = k * dotQ q f := by
  induction q with
  | nil => simp [dotQ]
  | cons t q ih => obtain ⟨x, i, j⟩ := t; simp only [List.map_cons, dotQ, ih]; ring

theorem qsub_le : ∀ {a b : List (ℕ × ℕ × ℕ)}, qsub a b = true → ∀ f : Env, dotQ a f ≤ dotQ b f
  | [], b, _, f => Nat.zero_le _
  | _ :: _, [], h, _ => by simp [qsub] at h
  | x :: xs, y :: ys, h, f => by
    obtain ⟨y1, y2, y3⟩ := y
    by_cases hxy : x = (y1, y2, y3)
    · subst hxy
      simp only [qsub, ite_true] at h
      have := qsub_le h f
      simp only [dotQ]; omega
    · simp only [qsub, hxy, ite_false] at h
      have := qsub_le h f
      simp only [dotQ] at this ⊢; omega

theorem dotQ_update {q : List (ℕ × ℕ × ℕ)} {j : ℕ} (h : qfree q j = true) (f : Env) (v : ℤ) :
    dotQ q (Function.update f j v) = dotQ q f := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨x, i, k⟩ := t
    simp only [qfree, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hk⟩, hq⟩ := h
    simp only [dotQ, Function.update_of_ne hi, Function.update_of_ne hk, ih hq]

theorem dotN_sum (l : List ℕ) (f : Env) :
    dotN l f = ((List.range l.length).map (fun i => l.getD i 0 * (f i).toNat)).sum := by
  induction l generalizing f with
  | nil => simp [dotN]
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [dotN, ih (fun i => f (i + 1)), List.map_cons, List.sum_cons, List.map_map]
    simp [Function.comp_def]

theorem dotQ_foldr (L : List ℕ) (g : ℕ → List (ℕ × ℕ × ℕ)) (f : Env) :
    dotQ (L.foldr (fun i acc => g i ++ acc) []) f = (L.map (fun i => dotQ (g i) f)).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.foldr_cons, dotQ_append, ih, List.map_cons, List.sum_cons]

theorem dotQ_row (L : List ℕ) (c : ℕ → ℕ) (i : ℕ) (f : Env) :
    dotQ (L.map (fun j => (c j, i, j))) f = (L.map (fun j => c j * (f i).toNat * (f j).toNat)).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp only [List.map_cons, dotQ, ih, List.sum_cons]

theorem dotQ_crossQ (a b : List ℕ) (f : Env) : dotQ (crossQ a b) f = dotN a f * dotN b f := by
  unfold crossQ
  rw [dotQ_foldr, dotN_sum a, dotN_sum b, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [dotQ_row, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro j _
  ring

theorem SB.eval_mul {a b : SB} (ha : a.q = []) (hb : b.q = []) (ρ : Env) :
    (SB.mul a b).eval ρ = a.eval ρ * b.eval ρ := by
  simp only [SB.eval, SB.mul, dotN_nadd, dotN_nsmul, dotQ_crossQ, ha, hb, dotQ_nil]
  ring

@[simp] theorem SB.eval_const (w : ℕ) (ρ : Env) : (SB.const w).eval ρ = w := by
  simp [SB.eval, SB.const, dotN]

@[simp] theorem SB.eval_add (a b : SB) (ρ : Env) : (a.add b).eval ρ = a.eval ρ + b.eval ρ := by
  simp only [SB.eval, SB.add, dotN_nadd, dotQ_append]; ring

@[simp] theorem SB.eval_smul (k : ℕ) (a : SB) (ρ : Env) : (a.smul k).eval ρ = k * a.eval ρ := by
  simp only [SB.eval, SB.smul, dotN_nsmul, dotQ_smul]; ring

theorem SB.le_eval {a b : SB} (h : SB.le a b = true) (ρ : Env) : a.eval ρ ≤ b.eval ρ := by
  simp only [SB.le, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [SB.eval]
  have := nle_dotN h.1.2 ρ
  have := qsub_le h.2 ρ
  omega

/-- A bound with no coefficient and no quadratic term is its constant. -/
theorem SB.eval_of_const {b : SB} (h : b.co.all (· = 0) = true) (hq : b.q = []) (ρ : Env) :
    b.eval ρ = b.c := by
  simp [SB.eval, dotN_zero h, hq]

/-- A combination of bounds bounds the same combination of values bounded by them. -/
theorem SB.comb_ge (ks : List ℕ) (bs : List SB) (ρ ρ' : Env) (hlen : ks.length ≤ bs.length)
    (hb : ∀ i, i < ks.length → (ρ' i).toNat ≤ (bs.getD i (SB.const 0)).eval ρ) :
    dotN ks ρ' ≤ (SB.comb ks bs).eval ρ := by
  induction ks generalizing bs ρ' with
  | nil => simp [dotN, SB.comb]
  | cons k ks ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have h0 := hb 0 (by simp)
      have hr := ih bs (fun i => ρ' (i + 1)) (by omega) (fun i hi => by
        have := hb (i + 1) (by simp; omega)
        simpa using this)
      simp only [dotN, SB.comb, SB.eval_add, SB.eval_smul]
      simp only [List.getD_cons_zero] at h0
      have : k * (ρ' 0).toNat ≤ k * b.eval ρ := Nat.mul_le_mul_left _ h0
      omega

theorem SB.getD_q_nil {ubs : List SB} (h : ubs.all (fun u => decide (u.q = [])) = true) (i : ℕ) :
    (ubs.getD i (SB.const 0)).q = [] := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ubs[i]? with
  | none => rfl
  | some u =>
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h u (List.mem_of_getElem? hi)

/-- The quadratic terms of a callee's bound, instantiated with linear bounds of its
    logical variables, bound the callee's quadratic part. -/
theorem SB.qcomb_ge (q : List (ℕ × ℕ × ℕ)) (ubs : List SB) (ρ ρ' : Env)
    (hlin : ubs.all (fun u => decide (u.q = [])) = true)
    (hb : ∀ i, i < ubs.length → (ρ' i).toNat ≤ (ubs.getD i (SB.const 0)).eval ρ)
    (hidx : q.all (fun t => decide (t.2.1 < ubs.length) && decide (t.2.2 < ubs.length)) = true) :
    dotQ q ρ' ≤ (SB.qcomb q ubs).eval ρ := by
  induction q with
  | nil => simp [dotQ, SB.qcomb]
  | cons t q ih =>
    obtain ⟨a, i, j⟩ := t
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hidx
    obtain ⟨⟨hi, hj⟩, hq⟩ := hidx
    have hr := ih hq
    simp only [dotQ, SB.qcomb, SB.eval_add, SB.eval_smul,
      SB.eval_mul (SB.getD_q_nil hlin i) (SB.getD_q_nil hlin j)]
    have h1 := hb i hi
    have h2 := hb j hj
    have : a * (ρ' i).toNat * (ρ' j).toNat ≤
        a * ((ubs.getD i (SB.const 0)).eval ρ * (ubs.getD j (SB.const 0)).eval ρ) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    omega

/-- The loop bound required by `loopBoundOk` dominates the bound of the loop rule. -/
theorem loopBoundOk_sound {w d : ℕ} {k : ℤ} {kl : List ℕ} {Wb B : SB}
    (h : loopBoundOk w d k kl Wb B = true) (hd : 0 < d) (ρ : Env) :
    ((k + dot (kl.map Int.ofNat) ρ) / (d : ℤ)).toNat * (w + Wb.eval ρ) + w ≤ B.eval ρ := by
  simp only [loopBoundOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨hkl, hle⟩ | ⟨⟨⟨⟨hW, hWq⟩, hw⟩, hk⟩, hco⟩) | ⟨⟨hd1, hWq⟩, hle⟩
  · have := SB.le_eval hle ρ
    simp only [SB.eval_add, SB.eval_smul, SB.eval_const] at this
    rw [dot_ofNat_zero hkl, add_zero]
    exact this
  rotate_left
  · -- decrease 1, symbolic entry and body bounds: the product
    subst hd1
    have h1 := SB.le_eval hle ρ
    rw [SB.eval_add, SB.eval_mul (by simp [SB.add, SB.const, hWq]) rfl, SB.eval_const,
      SB.eval_add, SB.eval_const] at h1
    have hev : (⟨k.toNat, kl, []⟩ : SB).eval ρ = k.toNat + dotN kl ρ := by simp [SB.eval, dotQ]
    rw [hev] at h1
    have hD := dot_ofNat_le kl ρ
    have hN : ((k + dot (kl.map Int.ofNat) ρ) / ((1 : ℕ) : ℤ)).toNat ≤ k.toNat + dotN kl ρ := by
      simp only [Nat.cast_one, Int.ediv_one]; omega
    have h2 : ((k + dot (kl.map Int.ofNat) ρ) / ((1 : ℕ) : ℤ)).toNat * (w + Wb.eval ρ) ≤
        (w + Wb.eval ρ) * (k.toNat + dotN kl ρ) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hN
    linarith
  · have hWb : Wb.eval ρ = Wb.c := SB.eval_of_const hW hWq ρ
    rw [hWb]
    refine le_trans ?_ (show B.c + dotN B.co ρ ≤ B.eval ρ by simp only [SB.eval]; omega)
    have hco' := nle_dotN hco ρ
    rw [dotN_nsmul, dotN_nsmul] at hco'
    have hD := dot_ofNat_le kl ρ
    set D := dot (kl.map Int.ofNat) ρ
    set N := ((k + D) / (d : ℤ)).toNat
    set W := w + Wb.c
    have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
    by_cases hK : k + D < 0
    · have : N = 0 := by
        simp only [N]
        have : (k + D) / (d : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos hK hdZ
        omega
      rw [this]; omega
    · push Not at hK
      have hq : 0 ≤ (k + D) / (d : ℤ) := Int.ediv_nonneg hK (le_of_lt hdZ)
      have hN : (N : ℤ) = (k + D) / (d : ℤ) := Int.toNat_of_nonneg hq
      have hmul : (k + D) / (d : ℤ) * d ≤ k + D := Int.ediv_mul_le _ (ne_of_gt hdZ)
      have hcoZ : ((W * dotN kl ρ : ℕ) : ℤ) ≤ ((d * dotN B.co ρ : ℕ) : ℤ) := by exact_mod_cast hco'
      push_cast at hcoZ hk
      have hWnn : (0 : ℤ) ≤ (W : ℤ) := Int.natCast_nonneg _
      -- d * (N * W) ≤ d * (B.c - w + dotN B.co ρ)
      have key : (d : ℤ) * ((N : ℤ) * W) ≤ (d : ℤ) * ((B.c : ℤ) - w + dotN B.co ρ) := by
        have e1 : (d : ℤ) * ((N : ℤ) * W) = ((N : ℤ) * d) * W := by ring
        rw [e1, hN]
        have e2 : (k + D) / (d : ℤ) * d * W ≤ (k + D) * W := mul_le_mul_of_nonneg_right hmul hWnn
        have e3 : (k + D) * (W : ℤ) ≤ (W : ℤ) * k + (W : ℤ) * dotN kl ρ := by nlinarith
        nlinarith
      have key' : (N : ℤ) * W ≤ (B.c : ℤ) - w + dotN B.co ρ := le_of_mul_le_mul_left key hdZ
      have : ((N * W : ℕ) : ℤ) + w ≤ ((B.c + dotN B.co ρ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this

/-! ### Instantiation of a callee's logical variables -/

/-- The valuation of a callee's logical variables given by the expressions `inst`. -/
def instEnv (inst : List PExp) (s : Env) : Env := fun j => (inst.getD j ⟨[], 0⟩).eval s

theorem dot_zero_env (l : List ℤ) : dot l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [dot, ih]

theorem instEnv_nil (s : Env) : instEnv [] s = fun _ => 0 := by
  funext j; simp [instEnv, PExp.eval, dot]

theorem instEnv_cons (p : PExp) (ps : List PExp) (s : Env) :
    instEnv (p :: ps) s 0 = p.eval s ∧ (fun i => instEnv (p :: ps) s (i + 1)) = instEnv ps s := by
  refine ⟨by simp [instEnv], ?_⟩
  funext i; simp [instEnv]

theorem instLv_eval (lv : List ℤ) (inst : List PExp) (s : Env) :
    (instLv lv inst).eval s = dot lv (instEnv inst s) := by
  induction lv generalizing inst with
  | nil => simp [instLv, PExp.eval, dot]
  | cons a l ih =>
    cases inst with
    | nil =>
      rw [instEnv_nil]
      simp only [instLv, PExp.eval, dot, dot_zero_env]
      simp
    | cons p ps =>
      obtain ⟨h0, e⟩ := instEnv_cons p ps s
      have ih' := ih ps
      simp only [instLv, PExp.eval] at ih' ⊢
      simp only [dot, h0, e, dot_vadd, dot_vsmul, PExp.eval]
      rw [← ih']
      ring

theorem Lin.inst_eval (e : Lin) (inst : List PExp) (ρ s : Env) :
    (e.inst inst).eval ρ s = e.eval (instEnv inst s) s := by
  have := instLv_eval e.lv inst s
  simp only [Lin.inst, Lin.eval, dot_vadd, PExp.eval] at this ⊢
  simp [dot]
  linarith

theorem ubGoals_sound {inst : List PExp} {ubs : List SB} {ρ s : Env}
    (h : holds (ubGoals inst ubs) ρ s) (j : ℕ) (hj : j < ubs.length) (hji : j < inst.length) :
    (instEnv inst s j).toNat ≤ (ubs.getD j (SB.const 0)).eval ρ := by
  induction inst generalizing ubs j with
  | nil => simp at hji
  | cons a as ih =>
    cases ubs with
    | nil => simp at hj
    | cons u us =>
      simp only [ubGoals, holds_cons] at h
      cases j with
      | zero =>
        have h1 := h.1
        simp only [ubLin, Lin.eval, dot_vsmul] at h1
        have h2 := dot_ofNat_le u.co ρ
        have : instEnv (a :: as) s 0 = a.eval s := by simp [instEnv]
        rw [this]
        simp only [List.getD_cons_zero, SB.eval]
        simp only [PExp.eval]
        omega
      | succ j =>
        have := ih h.2 j (by simpa using hj) (by simpa using hji)
        simpa [instEnv] using this

/-! ### Frames -/

theorem dot_congr (l : List ℤ) (f g : Env) (h : ∀ i, coeff l i = 0 ∨ f i = g i) :
    dot l f = dot l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    have h0 := h 0
    have hr := ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => by
      have := h (i + 1); simpa [coeff] using this)
    simp only [coeff, List.getD_cons_zero] at h0
    simp only [dot, hr]
    rcases h0 with h0 | h0 <;> simp [h0]

theorem holds_frameOf {M : List ℕ} {P : List Lin} {ρ s t : Env} (hP : holds P ρ s)
    (ht : ∀ x, x ∉ M → t x = s x) : holds (frameOf M P) ρ t := by
  intro e he
  simp only [frameOf, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at he
  have := hP e he.1
  have hd : dot e.sv t = dot e.sv s := dot_congr _ _ _ (fun i => by
    by_cases hi : i ∈ M
    · exact Or.inl (he.2 i hi)
    · exact Or.inr (ht i hi))
  simp only [Lin.eval, hd] at this ⊢
  exact this

/-- Executions of a loop whose body preserves `I` and modifies only `M` modify only `M`. -/
theorem while_frame {Φ : ℕ → Cmd ℕ Env} {I : Env → Prop} {w : ℕ} {b : Env → Bool}
    {c : Cmd ℕ Env} {M : List ℕ}
    (hbody : ∀ s, I s → b s = true → ∀ t n, Exec Φ c s t n → I t ∧ ∀ x, x ∉ M → t x = s x) :
    ∀ {s t : Env} {n : ℕ}, I s → Exec Φ (Cmd.while w b c) s t n → ∀ x, x ∉ M → t x = s x := by
  intro s t n hI he
  revert hI
  generalize hW : Cmd.while w b c = W at he
  induction he with
  | skip => cases hW
  | atom => cases hW
  | seq => cases hW
  | iteTrue => cases hW
  | iteFalse => cases hW
  | call => cases hW
  | whileFalse => intro _ x _; rfl
  | whileTrue hb e₁ _ _ ih =>
    cases hW
    intro hI
    obtain ⟨hIu, hfr⟩ := hbody _ hI hb _ _ e₁
    intro x hx
    rw [ih rfl hIu x hx, hfr x hx]

/-! ### Certificates -/

/-- The disequality of a `whileCase` test: `a ≠ 0`, or no test (`true`). -/
def neTest : Option PExp → Env → Bool
  | none, _ => true
  | some a, s => decide (a.eval s ≠ 0)

/-- The truth of an atom of a loop test in a state. -/
def Atom.holds : Atom → Env → Bool
  | .le g, s => decide (g.eval s ≤ 0)
  | .ne a, s => decide (a.eval s ≠ 0)

/-- The truth of the test of a loop with cases: one of its conjunctions holds. -/
def testHolds (test : List (List Atom)) (s : Env) : Bool :=
  test.any (fun A => A.all (fun a => a.holds s))

/-- The program of a certificate, as a command of `Language` over valuations, the
    procedures being the functions of the program certificate (by index). -/
def ACmd.toCmd : ACmd → Cmd ℕ Env
  | .skip => Cmd.skip
  | .assign w x a => Cmd.atom w (fun s t => t = Function.update s x (a.eval s))
  | .havoc w x => Cmd.atom w (fun s t => ∃ v, t = Function.update s x v)
  | .havocC w x cs => Cmd.atom w (fun s t =>
      ∃ v, t = Function.update s x v ∧ cs.all (fun g => decide (g.eval t ≤ 0)))
  | .assume w cs => Cmd.atom w (fun s t => t = s ∧ cs.all (fun g => decide (g.eval s ≤ 0)))
  | .seq c₁ _ _ _ c₂ => Cmd.seq c₁.toCmd c₂.toCmd
  | .ite w g _ _ c₁ c₂ => Cmd.ite w (fun s => decide (g.eval s ≤ 0)) c₁.toCmd c₂.toCmd
  | .iteEq w g _ _ _ _ c₁ c₂ => Cmd.ite w (fun s => decide (g.eval s ≤ 0))
      (Cmd.ite 0 (fun s => decide (0 ≤ g.eval s)) c₁.toCmd c₂.toCmd) c₂.toCmd
  | .while w g _ _ _ _ _ _ _ _ body => Cmd.while w (fun s => decide (g.eval s ≤ 0)) body.toCmd
  | .whileAnd w gs _ _ _ _ _ _ _ _ body =>
      Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd
  | .whileLog w gs _ _ _ _ _ _ _ body =>
      Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd
  | .whileGrow w gs _ _ _ _ _ _ _ body =>
      Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd
  | .whileUp w gs _ _ _ _ _ _ _ body =>
      Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd
  | .whileSz w gs _ _ _ _ _ _ _ _ body =>
      Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd
  | .whileNe w a gs _ _ _ _ _ _ _ _ _ body =>
      Cmd.while w (fun s => decide (a.eval s ≠ 0) && gs.all (fun e => decide (e.eval s ≤ 0)))
        body.toCmd
  | .whileNeD w a gs _ _ _ _ _ _ _ _ _ b₁ b₂ =>
      Cmd.while w (fun s => decide (a.eval s ≠ 0) && gs.all (fun e => decide (e.eval s ≤ 0)))
        (Cmd.ite 0 (fun s => decide ((nePos a).eval s ≤ 0)) b₁.toCmd b₂.toCmd)
  | .whileOr w gs₁ gs₂ _ _ _ _ _ _ _ _ _ b₁ b₂ =>
      Cmd.while w (fun s => gs₁.all (fun e => decide (e.eval s ≤ 0)) ||
          gs₂.all (fun e => decide (e.eval s ≤ 0)))
        (Cmd.ite 0 (fun s => gs₁.all (fun e => decide (e.eval s ≤ 0))) b₁.toCmd b₂.toCmd)
  | .whileCase w ne gs c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bT bF =>
      Cmd.while w (fun s => neTest ne s && gs.all (fun e => decide (e.eval s ≤ 0)))
        (Cmd.ite 0 (fun s => decide (c.eval s ≤ 0)) bT.toCmd bF.toCmd)
  | .whileP w test _ _ _ _ _ _ _ _ _ _ _ body => Cmd.while w (testHolds test) body.toCmd
  | .weaken _ _ _ _ _ c => c.toCmd
  | .dead _ c => c.toCmd
  | .call w f _ _ _ _ => Cmd.call w f

/-- What is required of the function `f` with the certificate `F` in the environment `Φ`
    (proved for checked bodies, assumed for contracts): its triple for every valuation of
    its logical variables, and that its executions from the precondition modify only its
    declared variables. -/
def FunSpec (Φ : ℕ → Cmd ℕ Env) (f : ℕ) (F : FunCert) : Prop :=
  (∀ ρ, Valid Φ (holds F.pre ρ) (Φ f) (F.bound.eval ρ) (holds F.post ρ)) ∧
  (∀ ρ s t n, holds F.pre ρ s → Exec Φ (Φ f) s t n → ∀ x, x ∉ F.mods → t x = s x)

theorem ghost_eval (pot : PExp) (j : ℕ) (extra : ℤ) (ρ s : Env) :
    (ghost pot j extra).eval ρ s = pot.eval s - ρ j + extra := by
  simp only [ghost, Lin.eval, PExp.eval, dot_vsmul, dot_unit]; ring

theorem holds_update_logical {A : List Lin} {j : ℕ}
    (h : A.all (fun e => decide (coeff e.lv j = 0)) = true) (ρ s : Env) (v : ℤ) :
    holds A (Function.update ρ j v) s ↔ holds A ρ s := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  constructor
  · intro H e he
    have := H e he
    rwa [Lin.eval_update_logical, h e he, zero_mul, add_zero] at this
  · intro H e he
    rw [Lin.eval_update_logical, h e he, zero_mul, add_zero]
    exact H e he

theorem floor_div (k : ℤ) (d : ℕ) : ⌊(k : ℚ) / (d : ℚ)⌋₊ = (k / (d : ℤ)).toNat := by
  rw [← Int.floor_toNat, Rat.floor_intCast_div_natCast]

theorem entryLin_eval (pot : PExp) (k : ℤ) (kl : List ℕ) (ρ s : Env) :
    (entryLin pot k kl).eval ρ s = pot.eval s - (k + dot (kl.map Int.ofNat) ρ) := by
  simp only [entryLin, Lin.eval, PExp.eval, dot_vsmul]; ring

/-- **The loop case for any integer potential** `V` (`loopT_sound` is its instance `V = pot`,
    the node `whileCase` its instance with a potential per case): from a precondition `Pre`
    that gives the invariant and `V ≤ k + Σ kl`, if `V ≥ d` where the test holds and each
    run of the body from such a state `s` ends in the invariant with `V` lowered by `d`,
    the loop costs at most the bound of `loopBoundOk`; it modifies only `M` if the body does. -/
theorem loopV_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {Pre inv Qe : List Lin}
    {V : Env → ℤ} {d : ℕ} {k : ℤ} {kl : List ℕ} {Wb B : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hd : 0 < d)
    (hentry : ∀ s, holds Pre ρ s → holds inv ρ s ∧ V s ≤ k + dot (kl.map Int.ofNat) ρ)
    (hpos : ∀ s, holds inv ρ s → test s = true → (d : ℤ) ≤ V s)
    (hbody : ∀ s, holds inv ρ s → test s = true →
      Valid Φ (fun u => u = s) body (Wb.eval ρ) (fun t => holds inv ρ t ∧ V t + d ≤ V s) ∧
      ∀ t n, Exec Φ body s t n → ∀ x, x ∉ M → t x = s x)
    (hB : loopBoundOk w d k kl Wb B = true)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds Pre ρ) (Cmd.while w test body) (B.eval ρ) (holds Qe ρ) ∧
      ∀ s t n, holds Pre ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x := by
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have key := valid_while (Φ := Φ) (I := holds inv ρ)
    (C := fun s => V s ≤ k + dot (kl.map Int.ofNat) ρ)
    (w := w) (b := test) (c := body) (Wb := Wb.eval ρ)
    (fun s => (V s : ℚ) / d) (((k + dot (kl.map Int.ofNat) ρ : ℤ) : ℚ) / d) ?_ ?_ ?_
  · refine ⟨?_, ?_⟩
    · refine valid_conseq (fun s hP => hentry s hP) key ?_ ?_
      · rw [floor_div]; exact loopBoundOk_sound hB hd ρ
      · rintro t ⟨hI, hb⟩; exact hQ t hI hb
    · intro s t n hP he
      refine while_frame (I := holds inv ρ) (fun s' hI hb t' n' e => ?_) (hentry s hP).1 he
      have H := hbody s' hI hb
      exact ⟨((H.1 s' rfl).2 t' n' e).1, H.2 t' n' e⟩
  · intro v s hs
    obtain ⟨hI, hb, hv⟩ := hs
    have H := hbody s hI hb
    refine ⟨(H.1 s rfl).1, fun t n he => ?_⟩
    have ht := (H.1 s rfl).2 t n he
    refine ⟨ht.1, ?_⟩
    have h2 : ((V t : ℚ) + d) ≤ (V s : ℚ) := by exact_mod_cast ht.2
    rw [← hv, div_le_iff₀ hd', sub_mul, div_mul_cancel₀ _ (ne_of_gt hd')]
    linarith
  · intro s hI hb
    have h2 : (d : ℚ) ≤ (V s : ℚ) := by exact_mod_cast hpos s hI hb
    rw [le_div_iff₀ hd']
    linarith
  · intro s hs
    have h2 : (V s : ℚ) ≤ ((k + dot (kl.map Int.ofNat) ρ : ℤ) : ℚ) := by exact_mod_cast hs
    exact div_le_div_of_nonneg_right h2 (le_of_lt hd')

/-- The loop case, shared by the loop nodes: `test` is the loop test, `G` the constraints it
    yields under the invariant, `Qe` the postcondition; the body may also use the truth of
    the whole test (a test that is not a conjunction of `G`, such as a disequality). The
    instance of `loopV_sound` with an affine potential. -/
theorem loopT_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {d : ℕ} {k : ℤ} {kl : List ℕ} {j : ℕ} {Wb B : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hd : 0 < d) (hinv : inv.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hWj : ncoeff Wb.co j = 0) (hWq : qfree Wb.q j = true)
    (hG : ∀ s, holds inv ρ s → test s = true → holds G ρ s)
    (hGj : G.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hpos : ∀ s, holds inv ρ s → test s = true → (d : ℤ) ≤ pot.eval s)
    (hbody : ∀ ρ', Valid Φ (fun u => holds (ghost pot j 0 :: (G ++ inv)) ρ' u ∧ test u = true)
        body (Wb.eval ρ') (holds (ghost pot j d :: inv) ρ') ∧
      ∀ s t n, holds (ghost pot j 0 :: (G ++ inv)) ρ' s → test s = true → Exec Φ body s t n →
        ∀ x, x ∉ M → t x = s x)
    (hB : loopBoundOk w d k kl Wb B = true)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (entryLin pot k kl :: inv) ρ) (Cmd.while w test body) (B.eval ρ)
        (holds Qe ρ) ∧
      ∀ s t n, holds (entryLin pot k kl :: inv) ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x := by
  have happ : ∀ s, holds G ρ s → holds inv ρ s → holds (G ++ inv) ρ s := by
    intro s hA hB e he
    rcases List.mem_append.mp he with h | h
    · exact hA e h
    · exact hB e h
  have hGinv : (G ++ inv).all (fun e => decide (coeff e.lv j = 0)) = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hGj, hinv⟩
  refine loopV_sound (V := pot.eval) ρ hd (fun s hP => ?_) hpos (fun s hI hb => ?_) hB hQ
  · rw [holds_cons, entryLin_eval] at hP
    exact ⟨hP.2, by linarith [hP.1]⟩
  -- the body, read at the outer valuation with `γⱼ` set to the potential
  have hpre : holds (ghost pot j 0 :: (G ++ inv)) (Function.update ρ j (pot.eval s)) s ∧
      test s = true := by
    refine ⟨?_, hb⟩
    rw [holds_cons, ghost_eval, holds_update_logical hGinv]
    exact ⟨by simp, happ s (hG s hI hb) hI⟩
  have hv : Valid Φ (fun u => holds (ghost pot j 0 :: (G ++ inv)) (Function.update ρ j (pot.eval s)) u ∧
      test u = true) body (Wb.eval ρ)
      (holds (ghost pot j d :: inv) (Function.update ρ j (pot.eval s))) := by
    have := (hbody (Function.update ρ j (pot.eval s))).1
    simp only [SB.eval, dotN_update hWj, dotQ_update hWq] at this ⊢; exact this
  refine ⟨fun u hu => ?_, fun t n e x hx => (hbody _).2 s t n hpre.1 hpre.2 e x hx⟩
  subst hu
  refine ⟨(hv _ hpre).1, fun t n he => ?_⟩
  have ht := (hv _ hpre).2 t n he
  rw [holds_cons, ghost_eval, holds_update_logical hinv] at ht
  refine ⟨ht.2, ?_⟩
  have := ht.1
  simp at this
  linarith

/-- The loop case whose body uses only the constraints `G` of the test. -/
theorem loop_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {d : ℕ} {k : ℤ} {kl : List ℕ} {j : ℕ} {posCert : ℕ × List ℕ} {Wb B : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hd : 0 < d) (hinv : inv.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hWj : ncoeff Wb.co j = 0) (hWq : qfree Wb.q j = true)
    (hG : ∀ s, holds inv ρ s → test s = true → holds G ρ s)
    (hGj : G.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hpos : entails1 (G ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert = true)
    (hbody : ∀ ρ', Valid Φ (holds (ghost pot j 0 :: (G ++ inv)) ρ') body (Wb.eval ρ')
        (holds (ghost pot j d :: inv) ρ') ∧
      ∀ s t n, holds (ghost pot j 0 :: (G ++ inv)) ρ' s → Exec Φ body s t n →
        ∀ x, x ∉ M → t x = s x)
    (hB : loopBoundOk w d k kl Wb B = true)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (entryLin pot k kl :: inv) ρ) (Cmd.while w test body) (B.eval ρ)
        (holds Qe ρ) ∧
      ∀ s t n, holds (entryLin pot k kl :: inv) ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x :=
  loopT_sound ρ hd hinv hWj hWq hG hGj
    (fun s hI hb => by
      have := entails1_sound hpos (ρ := ρ) (s := s) (fun e he => by
        rcases List.mem_append.mp he with h | h
        · exact hG s hI hb e h
        · exact hI e h)
      simp only [Lin.eval, dot, dot_vsmul] at this
      simp only [PExp.eval]; linarith)
    (fun ρ' => ⟨fun s hs => (hbody ρ').1 s hs.1, fun s t n hs _ he => (hbody ρ').2 s t n hs he⟩)
    hB hQ

/-! ### Amortised (triangular) loops -/

theorem dotN_set (l : List ℕ) (j : ℕ) (f : Env) :
    dotN l f = dotN (l.set j 0) f + ncoeff l j * (f j).toNat := by
  induction l generalizing j f with
  | nil => simp [dotN, ncoeff]
  | cons a l ih =>
    cases j with
    | zero => simp [dotN, ncoeff, List.set]; ring
    | succ j =>
      have := ih j (fun i => f (i + 1))
      simp only [dotN, ncoeff, List.set, List.getD_cons_succ] at this ⊢
      rw [this]; ring

/-- A body bound mentioning only `γⱼ`, read at `γⱼ = v`. -/
theorem SB.eval_only {Wb : SB} {j : ℕ} (h : (Wb.co.set j 0).all (· = 0) = true)
    (hq : Wb.q = []) (ρ : Env) :
    Wb.eval ρ = Wb.c + ncoeff Wb.co j * (ρ j).toNat := by
  simp only [SB.eval, hq, dotQ_nil, add_zero]
  rw [dotN_set Wb.co j ρ, dotN_zero h, zero_add]

/-- One iteration of the doubled amortised bound: for `k ≥ d`,
    `triBound2 k = 2 (w + a) + 2 c k + triBound2 (k - d)`. -/
theorem triBound2_step {w d a c : ℕ} (hd : 0 < d) {X : ℤ} (hX : (d : ℤ) ≤ X) :
    triBound2 w d a c X = 2 * ((w : ℤ) + a) + 2 * c * X + triBound2 w d a c (X - d) := by
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hd)
  have hq : X / (d : ℤ) = (X - d) / (d : ℤ) + 1 := by
    have : X = (X - d) + 1 * (d : ℤ) := by ring
    conv_lhs => rw [this]
    rw [Int.add_mul_ediv_right _ _ hdZ]
  have hM : 0 ≤ (X - d) / (d : ℤ) :=
    Int.ediv_nonneg (by linarith) (by exact_mod_cast Nat.zero_le d)
  have h1 : (((X / (d : ℤ)).toNat : ℕ) : ℤ) = (X - d) / (d : ℤ) + 1 := by
    rw [hq]; exact Int.toNat_of_nonneg (by linarith)
  have h2 : ((((X - d) / (d : ℤ)).toNat : ℕ) : ℤ) = (X - d) / (d : ℤ) :=
    Int.toNat_of_nonneg hM
  simp only [triBound2]
  rw [h1, h2]
  ring

/-- The doubled amortised bound is at least `2 w`. -/
theorem triBound2_ge {w d a c : ℕ} (hd : 0 < d) (X : ℤ) : 2 * (w : ℤ) ≤ triBound2 w d a c X := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  simp only [triBound2]
  set N : ℤ := (((X / (d : ℤ)).toNat : ℕ) : ℤ) with hN
  have hN0 : 0 ≤ N := Int.natCast_nonneg _
  have hNd : N * d ≤ X ∨ N = 0 := by
    by_cases hq : 0 ≤ X / (d : ℤ)
    · left
      rw [hN, Int.toNat_of_nonneg hq]
      exact Int.ediv_mul_le _ (ne_of_gt hdZ)
    · right
      rw [hN]; omega
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg _
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg _
  have hw : (0 : ℤ) ≤ w := Int.natCast_nonneg _
  have hS : 0 ≤ 2 * N * X - d * N * (N - 1) := by
    rcases hNd with h | h
    · have e : N * (N * d) ≤ N * X := mul_le_mul_of_nonneg_left h hN0
      nlinarith [e, mul_nonneg (mul_nonneg hdZ.le hN0) hN0, mul_nonneg hdZ.le hN0]
    · rw [h]; ring_nf; exact le_refl _
  nlinarith

/-- The loop case with a body bound `a + c·γⱼ` (amortised), from `valid_whileSum`. -/
theorem triloop_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {d : ℕ} {k : ℤ} {kl : List ℕ} {j : ℕ} {posCert : ℕ × List ℕ} {Wb B : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hd : 0 < d) (hinv : inv.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hG : ∀ s, test s = true → holds G ρ s)
    (hGj : G.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hpos : entails1 (G ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert = true)
    (hbody : ∀ ρ', Valid Φ (holds (ghost pot j 0 :: (G ++ inv)) ρ') body (Wb.eval ρ')
        (holds (ghost pot j d :: inv) ρ') ∧
      ∀ s t n, holds (ghost pot j 0 :: (G ++ inv)) ρ' s → Exec Φ body s t n →
        ∀ x, x ∉ M → t x = s x)
    (hB : triOk w d k kl j Wb B = true)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (entryLin pot k kl :: inv) ρ) (Cmd.while w test body) (B.eval ρ)
        (holds Qe ρ) ∧
      ∀ s t n, holds (entryLin pot k kl :: inv) ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x := by
  simp only [triOk, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨hkl, hWo⟩, hWq⟩, hT⟩ := hB
  set a := Wb.c
  set c := ncoeff Wb.co j
  have happ : ∀ s, holds G ρ s → holds inv ρ s → holds (G ++ inv) ρ s := by
    intro s hA hB e he
    rcases List.mem_append.mp he with h | h
    · exact hA e h
    · exact hB e h
  have hGinv : (G ++ inv).all (fun e => decide (coeff e.lv j = 0)) = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hGj, hinv⟩
  have body_at : ∀ s, holds inv ρ s → test s = true →
      Valid Φ (holds (ghost pot j 0 :: (G ++ inv)) (Function.update ρ j (pot.eval s))) body
        (a + c * (pot.eval s).toNat)
        (holds (ghost pot j d :: inv) (Function.update ρ j (pot.eval s))) ∧
      holds (ghost pot j 0 :: (G ++ inv)) (Function.update ρ j (pot.eval s)) s := by
    intro s hI hb
    refine ⟨?_, ?_⟩
    · have := (hbody (Function.update ρ j (pot.eval s))).1
      rwa [SB.eval_only hWo hWq, Function.update_self] at this
    · rw [holds_cons, ghost_eval, holds_update_logical hGinv]
      exact ⟨by simp, happ s (hG s hb) hI⟩
  -- the bound, halved
  let T : ℤ → ℤ := fun X => triBound2 w d a c X / 2
  have hT2 : ∀ X, triBound2 w d a c X = 2 * T X := by
    intro X
    have hev : (2 : ℤ) ∣ triBound2 w d a c X := by
      simp only [triBound2]
      set N : ℤ := (((X / (d : ℤ)).toNat : ℕ) : ℤ)
      have : (2 : ℤ) ∣ N * (N - 1) := by
        rcases Int.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (N - 1), by rw [hm]; ring⟩
        · exact ⟨N * m, by rw [hm]; ring⟩
      obtain ⟨m, hm⟩ := this
      exact ⟨(((X / (d : ℤ)).toNat : ℕ) + 1) * w + N * a + c * (N * X - d * m),
        by rw [show (d : ℤ) * N * (N - 1) = d * (N * (N - 1)) by ring, hm]; ring⟩
    simp only [T]
    exact (Int.mul_ediv_cancel' hev).symm
  have hTge : ∀ X, (w : ℤ) ≤ T X := by
    intro X
    have := triBound2_ge (w := w) (a := a) (c := c) hd X
    rw [hT2] at this; linarith
  have hTstep : ∀ X, (d : ℤ) ≤ X → T X = w + a + c * X + T (X - d) := by
    intro X hX
    have := triBound2_step (a := a) (c := c) (w := w) hd hX
    rw [hT2, hT2] at this; linarith
  have key := valid_whileSum (Φ := Φ) (I := holds inv ρ) (w := w) (b := test) (c := body)
    (fun s => pot.eval s) d (fun v => a + c * v.toNat) (fun X => (T X).toNat) k ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_⟩
    · refine valid_conseq ?_ key ?_ ?_
      · intro s hP
        rw [holds_cons, entryLin_eval, dot_ofNat_zero hkl] at hP
        exact ⟨hP.2, by linarith [hP.1]⟩
      · have h1 : T k ≤ B.c := by rw [hT2] at hT; linarith
        have h2 : B.c ≤ B.eval ρ := by simp only [SB.eval]; omega
        omega
      · rintro t ⟨hI, hb⟩; exact hQ t hI hb
    · intro s t n hP he
      rw [holds_cons] at hP
      refine while_frame (I := holds inv ρ) (fun s' hI hb t' n' e => ?_) hP.2 he
      obtain ⟨hv, hpre⟩ := body_at s' hI hb
      have ht := (hv s' hpre).2 t' n' e
      rw [holds_cons, holds_update_logical hinv] at ht
      exact ⟨ht.2, (hbody _).2 s' t' n' hpre e⟩
  · intro s hI hb
    obtain ⟨H, hpre⟩ := body_at s hI hb
    refine ⟨fun n hn => (H s hpre).1 n hn, fun t n he => ?_⟩
    have ht := (H s hpre).2 t n he
    rw [holds_cons, ghost_eval, holds_update_logical hinv] at ht
    refine ⟨ht.2, ?_⟩
    have := ht.1
    rw [Function.update_self] at this
    linarith
  · intro s hI hb
    have := entails1_sound hpos (ρ := ρ) (s := s) (happ s (hG s hb) hI)
    simp only [Lin.eval, dot, dot_vsmul] at this
    simp only [PExp.eval]; linarith
  · intro X
    have := hTge X
    show w ≤ (T X).toNat
    omega
  · intro X v hv hvX
    have hs := hTstep X (le_trans hv hvX)
    have h0 := hTge (X - d)
    have hcv : (c : ℤ) * v ≤ c * X := mul_le_mul_of_nonneg_left hvX (Int.natCast_nonneg _)
    have h1 := hTge X
    have hvn : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (by omega)
    have e1 : ((T (X - d)).toNat : ℤ) = T (X - d) := Int.toNat_of_nonneg (by omega)
    have e2 : ((T X).toNat : ℤ) = T X := Int.toNat_of_nonneg (by omega)
    have : ((w + (a + c * v.toNat) + (T (X - d)).toNat : ℕ) : ℤ) ≤ ((T X).toNat : ℤ) := by
      push_cast
      rw [hvn, e1, e2]
      linarith
    exact_mod_cast this

/-! ### Amortised loops with increasing cost -/

theorem upLo_eval (pot : PExp) (j : ℕ) (k : ℤ) (ρ s : Env) :
    (upLo pot j k).eval ρ s = k - pot.eval s - ρ j := by
  simp only [upLo, Lin.eval, PExp.eval, dot_vsmul, dot_unit]; ring

theorem upHi_eval (pot : PExp) (j : ℕ) (k extra : ℤ) (ρ s : Env) :
    (upHi pot j k extra).eval ρ s = pot.eval s + ρ j - k + extra := by
  simp only [upHi, Lin.eval, PExp.eval, dot_unit]; ring

/-- The cost of the last `N` iterations of a loop of `whileUp`, plus the final test: the
    `m`-th iteration from the end costs at most `w + a + c (k - m d)`. -/
def upSum (w d a c : ℕ) (k : ℤ) : ℕ → ℕ
  | 0 => w
  | N + 1 => upSum w d a c k N + w + a + c * (k - ((N + 1 : ℕ) : ℤ) * d).toNat

theorem upSum_ge (w d a c : ℕ) (k : ℤ) : ∀ N, w ≤ upSum w d a c k N
  | 0 => le_refl _
  | N + 1 => by have := upSum_ge w d a c k N; simp only [upSum]; omega

theorem upSum_mono (w d a c : ℕ) (k : ℤ) : Monotone (upSum w d a c k) :=
  monotone_nat_of_le_succ (fun N => by simp only [upSum]; omega)

/-- `upSum`, doubled, is `upBound2` when the last iteration still has `k - N d ≥ 0`. -/
theorem upSum_closed (w d a c : ℕ) (k : ℤ) : ∀ N : ℕ, (N : ℤ) * d ≤ k →
    2 * (upSum w d a c k N : ℤ) =
      2 * (((N : ℤ) + 1) * w + N * a) + c * (2 * N * k - d * N * (N + 1))
  | 0, _ => by simp [upSum]
  | N + 1, h => by
    have h' : (N : ℤ) * d ≤ k := by push_cast at h; nlinarith [Int.natCast_nonneg d]
    have ih := upSum_closed w d a c k N h'
    have ht : (((k - ((N + 1 : ℕ) : ℤ) * d).toNat : ℕ) : ℤ) = k - ((N + 1 : ℕ) : ℤ) * d :=
      Int.toNat_of_nonneg (by linarith)
    simp only [upSum]
    push_cast at ht ih ⊢
    rw [ht]
    linear_combination ih

/-- The loop case of `whileUp`, from `valid_whileMono` with `F X = upSum (⌊X/d⌋)`. -/
theorem uploop_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {d : ℕ} {k : ℤ} {j : ℕ} {posCert : ℕ × List ℕ} {Wb B : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hd : 0 < d) (hinv : inv.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hG : ∀ s, test s = true → holds G ρ s)
    (hGj : G.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hpos : entails1 (G ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert = true)
    (hbody : ∀ ρ', Valid Φ (holds (upLo pot j k :: upHi pot j k 0 :: (G ++ inv)) ρ') body
        (Wb.eval ρ') (holds (upHi pot j k d :: inv) ρ') ∧
      ∀ s t n, holds (upLo pot j k :: upHi pot j k 0 :: (G ++ inv)) ρ' s →
        Exec Φ body s t n → ∀ x, x ∉ M → t x = s x)
    (hB : upOk w d k j Wb B = true)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (entryLin pot k [] :: inv) ρ) (Cmd.while w test body) (B.eval ρ)
        (holds Qe ρ) ∧
      ∀ s t n, holds (entryLin pot k [] :: inv) ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x := by
  simp only [upOk, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨hWo, hWq⟩, hT⟩ := hB
  set a := Wb.c
  set c := ncoeff Wb.co j
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have happ : ∀ s, holds G ρ s → holds inv ρ s → holds (G ++ inv) ρ s := by
    intro s hA hB e he
    rcases List.mem_append.mp he with h | h
    · exact hA e h
    · exact hB e h
  have hGinv : (G ++ inv).all (fun e => decide (coeff e.lv j = 0)) = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hGj, hinv⟩
  -- the body, read at the outer valuation with `γⱼ = k - pot`
  have body_at : ∀ s, holds inv ρ s → test s = true →
      Valid Φ (holds (upLo pot j k :: upHi pot j k 0 :: (G ++ inv))
          (Function.update ρ j (k - pot.eval s))) body
        (a + c * (k - pot.eval s).toNat)
        (holds (upHi pot j k d :: inv) (Function.update ρ j (k - pot.eval s))) ∧
      holds (upLo pot j k :: upHi pot j k 0 :: (G ++ inv))
        (Function.update ρ j (k - pot.eval s)) s := by
    intro s hI hb
    refine ⟨?_, ?_⟩
    · have := (hbody (Function.update ρ j (k - pot.eval s))).1
      rwa [SB.eval_only hWo hWq, Function.update_self] at this
    · rw [holds_cons, holds_cons, upLo_eval, upHi_eval, holds_update_logical hGinv,
        Function.update_self]
      exact ⟨by linarith, by linarith, happ s (hG s hb) hI⟩
  let F : ℤ → ℕ := fun X => upSum w d a c k (X / (d : ℤ)).toNat
  have hFm : Monotone F := fun X Y h =>
    upSum_mono w d a c k (Int.toNat_le_toNat (Int.ediv_le_ediv hdZ h))
  have key := valid_whileMono (Φ := Φ) (I := holds inv ρ) (w := w) (b := test) (c := body)
    (fun s => pot.eval s) d (fun v => a + c * (k - v).toNat) F k ?_ ?_
    (fun X => upSum_ge w d a c k _) hFm ?_
  · refine ⟨?_, ?_⟩
    · refine valid_conseq ?_ key ?_ ?_
      · intro s hP
        rw [holds_cons, entryLin_eval] at hP
        simp only [List.map_nil, dot, add_zero] at hP
        exact ⟨hP.2, by linarith [hP.1]⟩
      · -- `2 F k = upBound2 ≤ 2 B.c`
        have hN : (((k / (d : ℤ)).toNat : ℕ) : ℤ) * d ≤ k ∨ (k / (d : ℤ)).toNat = 0 := by
          by_cases hq : 0 ≤ k / (d : ℤ)
          · left; rw [Int.toNat_of_nonneg hq]; exact Int.ediv_mul_le _ (ne_of_gt hdZ)
          · right; omega
        have hc : 2 * (F k : ℤ) = upBound2 w d a c k := by
          simp only [F, upBound2]
          rcases hN with h | h
          · rw [upSum_closed w d a c k _ h]
          · rw [h]; simp [upSum]
        have h2 : B.c ≤ B.eval ρ := by simp only [SB.eval]; omega
        have : (F k : ℤ) ≤ B.c := by linarith
        omega
      · rintro t ⟨hI, hb⟩; exact hQ t hI hb
    · intro s t n hP he
      rw [holds_cons] at hP
      refine while_frame (I := holds inv ρ) (fun s' hI hb t' n' e => ?_) hP.2 he
      obtain ⟨hv, hpre⟩ := body_at s' hI hb
      have ht := (hv s' hpre).2 t' n' e
      rw [holds_cons, holds_update_logical hinv] at ht
      exact ⟨ht.2, (hbody _).2 s' t' n' hpre e⟩
  · intro s hI hb
    obtain ⟨H, hpre⟩ := body_at s hI hb
    refine ⟨fun n hn => (H s hpre).1 n hn, fun t n he => ?_⟩
    have ht := (H s hpre).2 t n he
    rw [holds_cons, upHi_eval, holds_update_logical hinv, Function.update_self] at ht
    exact ⟨ht.2, by linarith [ht.1]⟩
  · intro s hI hb
    have := entails1_sound hpos (ρ := ρ) (s := s) (happ s (hG s hb) hI)
    simp only [Lin.eval, dot, dot_vsmul] at this
    simp only [PExp.eval]; linarith
  · intro v hv
    have hdne : (d : ℤ) ≠ 0 := ne_of_gt hdZ
    have hq : v / (d : ℤ) = (v - d) / (d : ℤ) + 1 := by
      have : v = (v - d) + 1 * (d : ℤ) := by ring
      conv_lhs => rw [this]
      rw [Int.add_mul_ediv_right _ _ hdne]
    have hM : 0 ≤ (v - d) / (d : ℤ) := Int.ediv_nonneg (by linarith) hdZ.le
    have hv1 : (v / (d : ℤ)).toNat = ((v - d) / (d : ℤ)).toNat + 1 := by omega
    have hle : (((((v - d) / (d : ℤ)).toNat + 1 : ℕ)) : ℤ) * d ≤ v := by
      have e : ((((v - d) / (d : ℤ)).toNat + 1 : ℕ) : ℤ) = v / (d : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hM]; omega
      rw [e]; exact Int.ediv_mul_le _ hdne
    simp only [F]
    rw [hv1]
    simp only [upSum]
    have : (k - v).toNat ≤ (k - ((((v - d) / (d : ℤ)).toNat + 1 : ℕ) : ℤ) * d).toNat :=
      Int.toNat_le_toNat (by linarith)
    have := Nat.mul_le_mul_left c this
    omega

/-! ### Logarithmic loops -/

theorem ilogF_eq (b : ℕ) : ∀ fuel n, n ≤ fuel → ilogF fuel b n = Nat.log b n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [ilogF]
  | succ f ih =>
    intro n hn
    simp only [ilogF]
    split
    · next h =>
      have hlt : n / b < n := Nat.div_lt_self (by omega) h.1
      rw [ih (n / b) (by omega), Nat.log_div_base]
      have := Nat.log_pos h.1 h.2
      omega
    · next h =>
      symm
      rw [Nat.log_eq_zero_iff]
      omega

theorem ilog_eq (b n : ℕ) : ilog b n = Nat.log b n := ilogF_eq b n n (le_refl _)

/-- The potential that a logarithmic loop decreases by one per iteration: `0` if
    `pot ≤ 0`, else `⌊log_b pot⌋ + 1`. -/
def logPot (b : ℕ) (x : ℤ) : ℕ := if x ≤ 0 then 0 else Nat.log b x.toNat + 1

theorem logPot_step {b : ℕ} (hb : 1 < b) {x y : ℤ} (hx : 1 ≤ x) (hy : (b : ℤ) * y ≤ x) :
    logPot b y + 1 ≤ logPot b x := by
  have hx0 : ¬ x ≤ 0 := by omega
  simp only [logPot, hx0, ite_false]
  split_ifs with hy0
  · omega
  · have hy1 : 1 ≤ y := by omega
    have hby : (b : ℤ) ≤ x := by
      have : (b : ℤ) * 1 ≤ (b : ℤ) * y := mul_le_mul_of_nonneg_left hy1 (by positivity)
      linarith
    have hle : y.toNat ≤ x.toNat / b := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have e1 : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
      have e2 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have : ((y.toNat * b : ℕ) : ℤ) ≤ ((x.toNat : ℕ) : ℤ) := by
        push_cast; rw [e1, e2]; linarith
      exact_mod_cast this
    have h1 := Nat.log_mono_right (b := b) hle
    rw [Nat.log_div_base] at h1
    have hbx : b ≤ x.toNat := by omega
    have := Nat.log_pos hb hbx
    omega

theorem logPot_le {b : ℕ} {x k : ℤ} (h : x ≤ k) : logPot b x ≤ logIters b k := by
  unfold logPot logIters
  split
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega), ilog_eq]
    have := Nat.log_mono_right (b := b) (show x.toNat ≤ k.toNat by omega)
    omega

theorem ghostMul_eval (pot : PExp) (j b : ℕ) (ρ s : Env) :
    (ghostMul pot j b).eval ρ s = b * pot.eval s - ρ j := by
  simp only [ghostMul, Lin.eval, PExp.eval, dot_vsmul, dot_unit]; ring

/-- The loop rule of `whileLog`, from `valid_while` with the potential `logPot b pot`. -/
theorem logloop_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {b : ℕ} {k : ℤ} {j : ℕ} {posCert : ℕ × List ℕ} {Wb : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hb : 1 < b) (hinv : inv.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hWc : Wb.co.all (· = 0) = true) (hWq : Wb.q = [])
    (hG : ∀ s, test s = true → holds G ρ s)
    (hGj : G.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hpos : entails1 (G ++ inv) ⟨vsmul (-1) pot.sv, [], 1 - pot.c⟩ posCert = true)
    (hbody : ∀ ρ', Valid Φ (holds (ghost pot j 0 :: (G ++ inv)) ρ') body (Wb.eval ρ')
        (holds (ghostMul pot j b :: inv) ρ') ∧
      ∀ s t n, holds (ghost pot j 0 :: (G ++ inv)) ρ' s → Exec Φ body s t n →
        ∀ x, x ∉ M → t x = s x)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (entryLin pot k [] :: inv) ρ) (Cmd.while w test body)
        (logIters b k * (w + Wb.c) + w) (holds Qe ρ) ∧
      ∀ s t n, holds (entryLin pot k [] :: inv) ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x := by
  have hWeval : ∀ ρ', Wb.eval ρ' = Wb.c := by
    intro ρ'
    simp only [SB.eval, dotN_zero hWc, hWq, dotQ_nil, add_zero]
  have happ : ∀ s, holds G ρ s → holds inv ρ s → holds (G ++ inv) ρ s := by
    intro s hA hB e he
    rcases List.mem_append.mp he with h | h
    · exact hA e h
    · exact hB e h
  have hGinv : (G ++ inv).all (fun e => decide (coeff e.lv j = 0)) = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hGj, hinv⟩
  have body_at : ∀ s, holds inv ρ s → test s = true →
      Valid Φ (holds (ghost pot j 0 :: (G ++ inv)) (Function.update ρ j (pot.eval s))) body
        Wb.c (holds (ghostMul pot j b :: inv) (Function.update ρ j (pot.eval s))) ∧
      holds (ghost pot j 0 :: (G ++ inv)) (Function.update ρ j (pot.eval s)) s := by
    intro s hI hbt
    refine ⟨?_, ?_⟩
    · have := (hbody (Function.update ρ j (pot.eval s))).1
      rwa [hWeval] at this
    · rw [holds_cons, ghost_eval, holds_update_logical hGinv]
      exact ⟨by simp, happ s (hG s hbt) hI⟩
  have pos : ∀ s, holds inv ρ s → test s = true → 1 ≤ pot.eval s := by
    intro s hI hbt
    have := entails1_sound hpos (ρ := ρ) (s := s) (happ s (hG s hbt) hI)
    simp only [Lin.eval, dot, dot_vsmul] at this
    simp only [PExp.eval]; linarith
  have key := valid_while (Φ := Φ) (I := holds inv ρ) (C := fun s => pot.eval s ≤ k)
    (w := w) (b := test) (c := body) (Wb := Wb.c)
    (fun s => ((logPot b (pot.eval s) : ℕ) : ℚ)) ((logIters b k : ℕ) : ℚ) ?_ ?_ ?_
  · rw [Nat.floor_natCast] at key
    refine ⟨?_, ?_⟩
    · refine valid_conseq ?_ key (le_refl _) ?_
      · intro s hP
        rw [holds_cons, entryLin_eval] at hP
        have h1 := hP.1
        simp only [List.map_nil, dot, add_zero] at h1
        exact ⟨hP.2, by linarith⟩
      · rintro t ⟨hI, hbt⟩; exact hQ t hI hbt
    · intro s t n hP he
      rw [holds_cons] at hP
      refine while_frame (I := holds inv ρ) (fun s' hI hbt t' n' e => ?_) hP.2 he
      obtain ⟨hv, hpre⟩ := body_at s' hI hbt
      have ht := (hv s' hpre).2 t' n' e
      rw [holds_cons, holds_update_logical hinv] at ht
      exact ⟨ht.2, (hbody _).2 s' t' n' hpre e⟩
  · intro v s hs
    obtain ⟨hI, hbt, hv⟩ := hs
    obtain ⟨H, hpre⟩ := body_at s hI hbt
    refine ⟨(H s hpre).1, fun t n he => ?_⟩
    have ht := (H s hpre).2 t n he
    rw [holds_cons, ghostMul_eval, holds_update_logical hinv] at ht
    refine ⟨ht.2, ?_⟩
    have h1 : (b : ℤ) * pot.eval t ≤ pot.eval s := by
      have := ht.1; rw [Function.update_self] at this; linarith
    have h2 := logPot_step hb (pos s hI hbt) h1
    rw [← hv]
    have : ((logPot b (pot.eval t) : ℕ) : ℚ) + 1 ≤ ((logPot b (pot.eval s) : ℕ) : ℚ) := by
      exact_mod_cast h2
    linarith
  · intro s hI hbt
    have h1 := pos s hI hbt
    have : 1 ≤ logPot b (pot.eval s) := by
      unfold logPot; rw [ite_eq_right (by omega)]; omega
    show (1 : ℚ) ≤ ((logPot b (pot.eval s) : ℕ) : ℚ)
    exact_mod_cast this
  · intro s hs
    show ((logPot b (pot.eval s) : ℕ) : ℚ) ≤ ((logIters b k : ℕ) : ℚ)
    exact_mod_cast logPot_le (b := b) hs

/-! ### Growing logarithmic loops -/

theorem growEntry_eval (pot : PExp) (ρ s : Env) : (growEntry pot).eval ρ s = 1 - pot.eval s := by
  simp only [growEntry, Lin.eval, PExp.eval, dot_vsmul, dot]; ring

theorem ghostLow_eval (pot : PExp) (j : ℕ) (ρ s : Env) :
    (ghostLow pot j).eval ρ s = ρ j - pot.eval s := by
  simp only [ghostLow, Lin.eval, PExp.eval, dot_vsmul, dot_unit]; ring

theorem ghostGrow_eval (pot : PExp) (j b : ℕ) (ρ s : Env) :
    (ghostGrow pot j b).eval ρ s = b * ρ j - pot.eval s := by
  simp only [ghostGrow, Lin.eval, PExp.eval, dot_vsmul, dot_unit]; ring

/-- One growth step increases `⌊log_b⌋` by at least one. -/
theorem log_grow {b : ℕ} (hb : 1 < b) {x y : ℤ} (hx : 1 ≤ x) (hy : (b : ℤ) * x ≤ y) :
    Nat.log b x.toNat + 1 ≤ Nat.log b y.toNat := by
  have hle : x.toNat ≤ y.toNat / b := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have e1 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hy0 : 0 ≤ y := by
      have : (0 : ℤ) ≤ (b : ℤ) * x := by positivity
      linarith
    have e2 : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
    have : ((x.toNat * b : ℕ) : ℤ) ≤ ((y.toNat : ℕ) : ℤ) := by
      push_cast; rw [e1, e2]; linarith
    exact_mod_cast this
  have h1 := Nat.log_mono_right (b := b) hle
  rw [Nat.log_div_base] at h1
  have hby : b ≤ y.toNat := by
    have : (b : ℤ) * 1 ≤ (b : ℤ) * x := mul_le_mul_of_nonneg_left hx (by positivity)
    omega
  have := Nat.log_pos hb hby
  omega

/-- The loop rule of `whileGrow`, from `valid_while` with the potential
    `logIters b K - ⌊log_b pot⌋`. -/
theorem growloop_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {b : ℕ} {K : ℤ} {j : ℕ} {capCert : ℕ × List ℕ} {Wb : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hb : 1 < b) (hinv : inv.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hWc : Wb.co.all (· = 0) = true) (hWq : Wb.q = [])
    (hG : ∀ s, test s = true → holds G ρ s)
    (hGj : G.all (fun e => decide (coeff e.lv j = 0)) = true)
    (hcap : entails1 (G ++ inv) ⟨pot.sv, [], pot.c - K⟩ capCert = true)
    (hbody : ∀ ρ', Valid Φ (holds (ghostLow pot j :: growEntry pot :: (G ++ inv)) ρ') body
        (Wb.eval ρ') (holds (ghostGrow pot j b :: inv) ρ') ∧
      ∀ s t n, holds (ghostLow pot j :: growEntry pot :: (G ++ inv)) ρ' s → Exec Φ body s t n →
        ∀ x, x ∉ M → t x = s x)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (growEntry pot :: inv) ρ) (Cmd.while w test body)
        (logIters b K * (w + Wb.c) + w) (holds Qe ρ) ∧
      ∀ s t n, holds (growEntry pot :: inv) ρ s → Exec Φ (Cmd.while w test body) s t n →
        ∀ x, x ∉ M → t x = s x := by
  have hWeval : ∀ ρ', Wb.eval ρ' = Wb.c := by
    intro ρ'
    simp only [SB.eval, dotN_zero hWc, hWq, dotQ_nil, add_zero]
  have happ : ∀ s, holds G ρ s → holds inv ρ s → holds (G ++ inv) ρ s := by
    intro s hA hB e he
    rcases List.mem_append.mp he with h | h
    · exact hA e h
    · exact hB e h
  have hGinv : (G ++ inv).all (fun e => decide (coeff e.lv j = 0)) = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hGj, hinv⟩
  have hEj : (growEntry pot :: (G ++ inv)).all (fun e => decide (coeff e.lv j = 0)) = true := by
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by simp [growEntry, coeff], hGinv⟩
  let I : Env → Prop := fun s => holds inv ρ s ∧ 1 ≤ pot.eval s
  have body_at : ∀ s, I s → test s = true →
      Valid Φ (holds (ghostLow pot j :: growEntry pot :: (G ++ inv)) (Function.update ρ j (pot.eval s)))
        body Wb.c (holds (ghostGrow pot j b :: inv) (Function.update ρ j (pot.eval s))) ∧
      holds (ghostLow pot j :: growEntry pot :: (G ++ inv)) (Function.update ρ j (pot.eval s)) s := by
    intro s hI hbt
    refine ⟨?_, ?_⟩
    · have := (hbody (Function.update ρ j (pot.eval s))).1
      rwa [hWeval] at this
    · rw [holds_cons, ghostLow_eval, holds_update_logical hEj, holds_cons, growEntry_eval]
      exact ⟨by simp, by linarith [hI.2], happ s (hG s hbt) hI.1⟩
  have cap : ∀ s, I s → test s = true → pot.eval s ≤ K := by
    intro s hI hbt
    have := entails1_sound hcap (ρ := ρ) (s := s) (happ s (hG s hbt) hI.1)
    simp only [Lin.eval, dot, PExp.eval] at this ⊢
    linarith
  let V : Env → ℕ := fun s => logIters b K - Nat.log b (pot.eval s).toNat
  have key := valid_while (Φ := Φ) (I := I) (C := fun _ => True)
    (w := w) (b := test) (c := body) (Wb := Wb.c)
    (fun s => ((V s : ℕ) : ℚ)) ((logIters b K : ℕ) : ℚ) ?_ ?_ ?_
  · rw [Nat.floor_natCast] at key
    refine ⟨?_, ?_⟩
    · refine valid_conseq ?_ key (le_refl _) ?_
      · intro s hP
        rw [holds_cons, growEntry_eval] at hP
        exact ⟨⟨hP.2, by linarith [hP.1]⟩, trivial⟩
      · rintro t ⟨hI, hbt⟩; exact hQ t hI.1 hbt
    · intro s t n hP he
      rw [holds_cons, growEntry_eval] at hP
      refine while_frame (I := I) (fun s' hI hbt t' n' e => ?_) ⟨hP.2, by linarith [hP.1]⟩ he
      obtain ⟨hv, hpre⟩ := body_at s' hI hbt
      have ht := (hv s' hpre).2 t' n' e
      rw [holds_cons, ghostGrow_eval, holds_update_logical hinv, Function.update_self] at ht
      have h1 := hI.2
      refine ⟨⟨ht.2, ?_⟩, (hbody _).2 s' t' n' hpre e⟩
      have : (b : ℤ) * 1 ≤ (b : ℤ) * pot.eval s' := mul_le_mul_of_nonneg_left h1 (by positivity)
      have : (1 : ℤ) ≤ b := by exact_mod_cast hb.le
      linarith [ht.1]
  · intro v s hs
    obtain ⟨hI, hbt, hv⟩ := hs
    obtain ⟨H, hpre⟩ := body_at s hI hbt
    refine ⟨(H s hpre).1, fun t n he => ?_⟩
    have ht := (H s hpre).2 t n he
    rw [holds_cons, ghostGrow_eval, holds_update_logical hinv, Function.update_self] at ht
    have hgrow : (b : ℤ) * pot.eval s ≤ pot.eval t := by linarith [ht.1]
    have h1 := hI.2
    have hpt : 1 ≤ pot.eval t := by
      have : (b : ℤ) * 1 ≤ (b : ℤ) * pot.eval s := mul_le_mul_of_nonneg_left h1 (by positivity)
      have : (1 : ℤ) ≤ b := by exact_mod_cast hb.le
      linarith
    refine ⟨⟨ht.2, hpt⟩, ?_⟩
    have hl := log_grow hb h1 hgrow
    -- V s ≥ 1 (the test holds at s)
    have hK := cap s hI hbt
    have hKpos : 1 ≤ K := le_trans h1 hK
    have hmono := Nat.log_mono_right (b := b) (show (pot.eval s).toNat ≤ K.toNat by omega)
    have hL : logIters b K = Nat.log b K.toNat + 1 := by
      simp only [logIters, ilog_eq]; rw [ite_eq_right (by omega)]
    have : V t + 1 ≤ V s := by
      simp only [V, hL]; omega
    rw [← hv]
    have : ((V t : ℕ) : ℚ) + 1 ≤ ((V s : ℕ) : ℚ) := by exact_mod_cast this
    linarith
  · intro s hI hbt
    have hK := cap s hI hbt
    have hKpos : 1 ≤ K := le_trans hI.2 hK
    have hmono := Nat.log_mono_right (b := b) (show (pot.eval s).toNat ≤ K.toNat by omega)
    have hL : logIters b K = Nat.log b K.toNat + 1 := by
      simp only [logIters, ilog_eq]; rw [ite_eq_right (by omega)]
    have : 1 ≤ V s := by simp only [V, hL]; omega
    show (1 : ℚ) ≤ ((V s : ℕ) : ℚ)
    exact_mod_cast this
  · intro s _
    show ((V s : ℕ) : ℚ) ≤ ((logIters b K : ℕ) : ℚ)
    exact_mod_cast Nat.sub_le _ _

/-! ### Loops with size facts (`whileSz`) -/

theorem coeff_of_lvBelow {j : ℕ} {l : List ℤ} (h : lvBelow j l = true) {x : ℕ} (hx : j ≤ x) :
    coeff l x = 0 := by
  simp only [lvBelow, List.all_eq_true, decide_eq_true_eq] at h
  simp only [coeff, List.getD_eq_getElem?_getD]
  have : l[x]? = (l.drop j)[x - j]? := by rw [List.getElem?_drop]; congr 1; omega
  rw [this]
  cases hg : (l.drop j)[x - j]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hg)

theorem ncoeff_of_drop {j : ℕ} {l : List ℕ} (h : (l.drop j).all (· = 0) = true) {x : ℕ}
    (hx : j ≤ x) : ncoeff l x = 0 := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  simp only [ncoeff, List.getD_eq_getElem?_getD]
  have : l[x]? = (l.drop j)[x - j]? := by rw [List.getElem?_drop]; congr 1; omega
  rw [this]
  cases hg : (l.drop j)[x - j]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hg)

theorem dotN_congr (l : List ℕ) (f g : Env) (h : ∀ i, ncoeff l i = 0 ∨ f i = g i) :
    dotN l f = dotN l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    have h0 := h 0
    have hr := ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i => by
      have := h (i + 1); simpa [ncoeff] using this)
    simp only [ncoeff, List.getD_cons_zero] at h0
    simp only [dotN, hr]
    rcases h0 with h0 | h0 <;> simp [h0]

theorem dotQ_congr (q : List (ℕ × ℕ × ℕ)) (f g : Env)
    (h : ∀ t ∈ q, f t.2.1 = g t.2.1 ∧ f t.2.2 = g t.2.2) : dotQ q f = dotQ q g := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨a, i, k⟩ := t
    obtain ⟨h1, h2⟩ := h (a, i, k) List.mem_cons_self
    simp only at h1 h2
    simp only [dotQ, h1, h2, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- Valuations that agree below `j` give the same value to a constraint with no logical
    variable from `j` on. -/
theorem Lin.eval_congr_below {j : ℕ} {e : Lin} (h : lvBelow j e.lv = true) {ρ ρ' : Env}
    (hρ : ∀ x, x < j → ρ' x = ρ x) (s : Env) : e.eval ρ' s = e.eval ρ s := by
  have : dot e.lv ρ' = dot e.lv ρ := dot_congr _ _ _ (fun i => by
    by_cases hi : i < j
    · exact Or.inr (hρ i hi)
    · exact Or.inl (coeff_of_lvBelow h (by omega)))
  simp only [Lin.eval, this]

theorem holds_congr_below {j : ℕ} {A : List Lin} (h : A.all (fun e => lvBelow j e.lv) = true)
    {ρ ρ' : Env} (hρ : ∀ x, x < j → ρ' x = ρ x) (s : Env) : holds A ρ' s ↔ holds A ρ s := by
  simp only [List.all_eq_true] at h
  constructor
  · intro H e he; rw [← Lin.eval_congr_below (h e he) hρ s]; exact H e he
  · intro H e he; rw [Lin.eval_congr_below (h e he) hρ s]; exact H e he

theorem holds_append (A C : List Lin) (ρ s : Env) :
    holds (A ++ C) ρ s ↔ holds A ρ s ∧ holds C ρ s := by
  simp only [holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

theorem szLin_eval (z : Size) (t : ℤ) (ρ s : Env) :
    (szLin z t).eval ρ s = z.f.eval s - (dot z.ul ρ + z.uc) - t := by
  simp only [szLin, Lin.eval, PExp.eval, dot_vsmul]; ring

theorem holds_szAfter (szs : List Size) (n : ℤ) (ρ s : Env) :
    holds (szAfter szs n) ρ s ↔ ∀ z ∈ szs, z.f.eval s ≤ dot z.ul ρ + z.uc + max z.h 0 * n := by
  simp only [holds, szAfter, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, szLin_eval]
  constructor
  · intro h z hz; have := h z hz; linarith
  · intro h z hz; have := h z hz; linarith

/-- The logical variables of the size facts set to their values in the state `s`:
    `γ_{j+1+i} = fᵢ(s)`. -/
def setSz (s : Env) : Env → ℕ → List Size → Env
  | r, _, [] => r
  | r, j, z :: zs => setSz s (Function.update r (j + 1) (z.f.eval s)) (j + 1) zs

theorem setSz_low (s : Env) : ∀ (zs : List Size) (r : Env) (j x : ℕ), x ≤ j →
    setSz s r j zs x = r x
  | [], _, _, _, _ => rfl
  | z :: zs, r, j, x, hx => by
    rw [setSz, setSz_low s zs _ (j + 1) x (by omega), Function.update_of_ne (by omega)]

theorem szGhosts_holds (s : Env) : ∀ (zs : List Size) (r : Env) (j : ℕ),
    holds (szGhosts j zs) (setSz s r j zs) s
  | [], _, _ => by simp [szGhosts, holds]
  | z :: zs, r, j => by
    rw [szGhosts, setSz, holds_cons, ghost_eval, setSz_low s zs _ (j + 1) (j + 1) le_rfl,
      Function.update_self]
    exact ⟨by simp, szGhosts_holds s zs _ (j + 1)⟩

theorem szSteps_sound (s t : Env) : ∀ (zs : List Size) (r : Env) (j : ℕ),
    holds (szSteps j zs) (setSz s r j zs) t → ∀ z ∈ zs, z.f.eval t ≤ z.f.eval s + z.h
  | [], _, _, _ => by simp
  | z :: zs, r, j, h => by
    rw [szSteps, setSz, holds_cons, ghost_eval, setSz_low s zs _ (j + 1) (j + 1) le_rfl,
      Function.update_self] at h
    intro z' hz'
    rcases List.mem_cons.mp hz' with rfl | hz'
    · linarith [h.1]
    · exact szSteps_sound s t zs _ (j + 1) h.2 z' hz'

theorem lt_toNat_of_mul_le {i : ℕ} {d : ℕ} {k : ℤ} (hd : 0 < d)
    (h : ((i : ℤ) + 1) * d ≤ k) : i + 1 ≤ (k / (d : ℤ)).toNat := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have h1 : (i : ℤ) + 1 ≤ k / d := (Int.le_ediv_iff_mul_le hdZ).mpr h
  generalize k / (d : ℤ) = q at h1
  omega

/-- **Loops with size facts** (node `whileSz`; Paper I `prop:size-facts`). Besides the
    triple of an ordinary loop with a constant entry bound `k` of the potential, each size
    fact `f ≤ U` on entry whose expression grows by at most `h` per iteration gives
    `f ≤ U + max(h, 0)·⌊k/d⌋` after the loop, and `f ≤ U + max(h, 0)·(⌊k/d⌋ - 1)` at the
    start of every iteration (the body is checked with it). -/
theorem sizeloop_sound {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {test : Env → Bool} {G inv Qe : List Lin}
    {pot : PExp} {d : ℕ} {k : ℤ} {j : ℕ} {posCert : ℕ × List ℕ} {szs : List Size} {Wb B : SB}
    {body : Cmd ℕ Env} {M : List ℕ} (ρ : Env)
    (hd : 0 < d) (hinv : (G ++ inv).all (fun e => lvBelow j e.lv) = true)
    (hU : szs.all (fun z => lvBelow j z.ul) = true)
    (hWco : (Wb.co.drop j).all (· = 0) = true)
    (hWq : Wb.q.all (fun t => decide (t.2.1 < j ∧ t.2.2 < j)) = true)
    (hG : ∀ s, test s = true → holds G ρ s)
    (hpos : entails1 (G ++ inv) ⟨vsmul (-1) pot.sv, [], d - pot.c⟩ posCert = true)
    (hbody : ∀ ρ', Valid Φ (holds (ghost pot j 0 :: (szGhosts j szs ++
          (szAfter szs (((k / d).toNat : ℤ) - 1) ++ (G ++ inv)))) ρ')
        body (Wb.eval ρ') (holds (ghost pot j d :: (szSteps j szs ++ inv)) ρ') ∧
      ∀ s t n, holds (ghost pot j 0 :: (szGhosts j szs ++
          (szAfter szs (((k / d).toNat : ℤ) - 1) ++ (G ++ inv)))) ρ' s →
        Exec Φ body s t n → ∀ x, x ∉ M → t x = s x)
    (hB : loopBoundOk w d k [] Wb B = true)
    (hQ : ∀ t, holds inv ρ t → test t = false → holds Qe ρ t) :
    Valid Φ (holds (entryLin pot k [] :: (szAfter szs 0 ++ inv)) ρ) (Cmd.while w test body)
        (B.eval ρ) (holds (szAfter szs ((k / d).toNat : ℤ) ++ Qe) ρ) ∧
      ∀ s t n, holds (entryLin pot k [] :: (szAfter szs 0 ++ inv)) ρ s →
        Exec Φ (Cmd.while w test body) s t n → ∀ x, x ∉ M → t x = s x := by
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  set N : ℕ := (k / (d : ℤ)).toNat with hN
  -- the valuation of the body at the state `s` before an iteration
  let ρs : Env → Env := fun s => setSz s (Function.update ρ j (pot.eval s)) j szs
  have hρs : ∀ s x, x < j → ρs s x = ρ x := fun s x hx => by
    simp only [ρs]
    rw [setSz_low s szs _ j x (by omega), Function.update_of_ne (by omega)]
  have hρsj : ∀ s, ρs s j = pot.eval s := fun s => by
    simp only [ρs]; rw [setSz_low s szs _ j j le_rfl, Function.update_self]
  have hinv' : inv.all (fun e => lvBelow j e.lv) = true := by
    simp only [List.all_append, Bool.and_eq_true] at hinv; exact hinv.2
  have hUc : ∀ s, ∀ z ∈ szs, dot z.ul (ρs s) = dot z.ul ρ := fun s z hz => by
    simp only [List.all_eq_true] at hU
    exact dot_congr _ _ _ (fun i => by
      by_cases hi : i < j
      · exact Or.inr (hρs s i hi)
      · exact Or.inl (coeff_of_lvBelow (hU z hz) (by omega)))
  have hWc : ∀ s, Wb.eval (ρs s) = Wb.eval ρ := fun s => by
    simp only [List.all_eq_true, decide_eq_true_eq] at hWq
    have h1 : dotN Wb.co (ρs s) = dotN Wb.co ρ := dotN_congr _ _ _ (fun i => by
      by_cases hi : i < j
      · exact Or.inr (hρs s i hi)
      · exact Or.inl (ncoeff_of_drop hWco (by omega)))
    have h2 : dotQ Wb.q (ρs s) = dotQ Wb.q ρ :=
      dotQ_congr _ _ _ (fun t ht => ⟨hρs s _ (hWq t ht).1, hρs s _ (hWq t ht).2⟩)
    simp only [SB.eval, h1, h2]
  -- the invariant of the rule: `i ≤ N` iterations done, the potential fell by `i·d`, and
  -- each `f` grew by at most `i·max(h, 0)`
  let I : Env → Prop := fun s => holds inv ρ s ∧ ∃ i : ℕ, i ≤ N ∧ pot.eval s ≤ k - i * d ∧
    ∀ z ∈ szs, z.f.eval s ≤ dot z.ul ρ + z.uc + max z.h 0 * i
  have step : ∀ s, I s → test s = true →
      holds (ghost pot j 0 :: (szGhosts j szs ++ (szAfter szs ((N : ℤ) - 1) ++ (G ++ inv))))
        (ρs s) s ∧
      ∀ t, holds (ghost pot j d :: (szSteps j szs ++ inv)) (ρs s) t →
        I t ∧ pot.eval t + d ≤ pot.eval s := by
    intro s ⟨hI, i, hiN, hpi, hfi⟩ hb
    have hGI : holds (G ++ inv) ρ s := (holds_append _ _ _ _).mpr ⟨hG s hb, hI⟩
    have hp := entails1_sound hpos (ρ := ρ) (s := s) hGI
    simp only [Lin.eval, dot, dot_vsmul] at hp
    have hds : (d : ℤ) ≤ pot.eval s := by simp only [PExp.eval]; linarith
    have hi1 : i + 1 ≤ N := lt_toNat_of_mul_le hd (by linarith)
    refine ⟨?_, ?_⟩
    · rw [holds_cons, ghost_eval, hρsj, holds_append, holds_append,
        holds_congr_below hinv (hρs s) s, holds_szAfter]
      refine ⟨by simp, szGhosts_holds s szs _ j, fun z hz => ?_, hGI⟩
      rw [hUc s z hz]
      have h0 : (0 : ℤ) ≤ max z.h 0 := le_max_right _ _
      have : (i : ℤ) ≤ (N : ℤ) - 1 := by omega
      have := mul_le_mul_of_nonneg_left this h0
      linarith [hfi z hz]
    · intro t ht
      rw [holds_cons, ghost_eval, hρsj, holds_append, holds_congr_below hinv' (hρs s) t] at ht
      obtain ⟨hpt, hst, hIt⟩ := ht
      have hfs := szSteps_sound s t szs _ j hst
      refine ⟨⟨hIt, i + 1, hi1, ?_, fun z hz => ?_⟩, by linarith⟩
      · push_cast; linarith
      · have := hfs z hz
        have := hfi z hz
        have := le_max_left z.h 0
        push_cast; linarith
  have key := valid_while (Φ := Φ) (I := I) (C := fun s => pot.eval s ≤ k)
    (w := w) (b := test) (c := body) (Wb := Wb.eval ρ)
    (fun s => (pot.eval s : ℚ) / d) ((k : ℚ) / d) ?_ ?_ ?_
  · have hentry : ∀ s, holds (entryLin pot k [] :: (szAfter szs 0 ++ inv)) ρ s → I s ∧ pot.eval s ≤ k := by
      intro s hP
      rw [holds_cons, entryLin_eval, holds_append, holds_szAfter] at hP
      obtain ⟨h1, h2, h3⟩ := hP
      simp only [List.map_nil, dot, add_zero] at h1
      refine ⟨⟨h3, 0, Nat.zero_le _, by simp; linarith, fun z hz => ?_⟩, by linarith⟩
      have := h2 z hz; simpa using this
    refine ⟨?_, ?_⟩
    · refine valid_conseq hentry key ?_ ?_
      · rw [floor_div]
        have := loopBoundOk_sound hB hd ρ
        simpa [dot] using this
      · rintro t ⟨⟨hIt, i, hiN, _, hfi⟩, hb⟩
        rw [holds_append, holds_szAfter]
        refine ⟨fun z hz => ?_, hQ t hIt hb⟩
        have h0 : (0 : ℤ) ≤ max z.h 0 := le_max_right _ _
        have : (i : ℤ) ≤ (N : ℤ) := by exact_mod_cast hiN
        have := mul_le_mul_of_nonneg_left this h0
        linarith [hfi z hz]
    · intro s t n hP he
      refine while_frame (I := I) (fun s' hI hb t' n' e => ?_) (hentry s hP).1 he
      obtain ⟨hpre, hpost⟩ := step s' hI hb
      exact ⟨(hpost t' ((hbody (ρs s')).1 s' hpre |>.2 t' n' e)).1,
        (hbody (ρs s')).2 s' t' n' hpre e⟩
  · intro v s ⟨hI, hb, hv⟩
    obtain ⟨hpre, hpost⟩ := step s hI hb
    have H := (hbody (ρs s)).1 s hpre
    rw [hWc] at H
    refine ⟨H.1, fun t n he => ?_⟩
    obtain ⟨hIt, h1⟩ := hpost t (H.2 t n he)
    refine ⟨hIt, ?_⟩
    have h2 : ((pot.eval t : ℚ) + d) ≤ (pot.eval s : ℚ) := by exact_mod_cast h1
    show (pot.eval t : ℚ) / d ≤ v - 1
    rw [← hv, div_le_iff₀ hd', sub_mul, div_mul_cancel₀ _ (ne_of_gt hd')]
    linarith
  · intro s ⟨hI, _⟩ hb
    have := entails1_sound hpos (ρ := ρ) (s := s) ((holds_append _ _ _ _).mpr ⟨hG s hb, hI⟩)
    simp only [Lin.eval, dot, dot_vsmul] at this
    have h1 : (d : ℤ) ≤ pot.eval s := by simp only [PExp.eval]; linarith
    have h2 : (d : ℚ) ≤ (pot.eval s : ℚ) := by exact_mod_cast h1
    show (1 : ℚ) ≤ (pot.eval s : ℚ) / d
    rw [le_div_iff₀ hd']
    linarith
  · intro s hs
    have h2 : (pot.eval s : ℚ) ≤ (k : ℚ) := by exact_mod_cast hs
    exact div_le_div_of_nonneg_right h2 (le_of_lt hd')

/-! ### Loops with cases (`whileP`): the lemmas -/

theorem orNone_sound {A : List Lin} {g : Lin} {cert : ℕ × List ℕ}
    (h : entailsOrNone A g cert = true) {ρ s : Env} (hA : holds A ρ s) : g.eval ρ s ≤ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact entails1_sound h hA
  · have := entails1_sound h hA
    simp [Lin.eval, dot] at this

theorem certsOk_sound {Ps : List (List Lin)} {g : Lin} {certs : List (ℕ × List ℕ)}
    (h : certsOk Ps g certs = true) {ρ s : Env} {A : List Lin} (hA : A ∈ Ps)
    (hs : holds A ρ s) : g.eval ρ s ≤ 0 := by
  simp only [certsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
  have hz : i < (Ps.zip certs).length := by simp [List.length_zip]; omega
  have hmem := List.getElem_mem hz
  rw [List.getElem_zip] at hmem
  exact orNone_sound (hall _ hmem) hs

theorem factsOk_sound {Ps : List (List Lin)} {F : List Lin} {certs : List (List (ℕ × List ℕ))}
    (h : factsOk Ps F certs = true) {ρ s : Env} {A : List Lin} (hA : A ∈ Ps)
    (hs : holds A ρ s) : holds F ρ s := by
  simp only [factsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hz : i < (F.zip certs).length := by simp [List.length_zip]; omega
  have hmem := List.getElem_mem hz
  rw [List.getElem_zip] at hmem
  exact certsOk_sound (hall _ hmem) hA hs

theorem transOk_sound {Q : List Lin} {paths : List (List Lin)} {cases : List PCase} {j d : ℕ}
    {certs : List (ℕ × List ℕ)} (h : transOk Q paths cases j d certs = true)
    {i : ℕ} {p : List Lin} {cs : PCase} (hp : paths[i]? = some p) (hc : cases[i]? = some cs)
    {ρ s : Env} (hs : holds (p ++ Q) ρ s) : (ghost cs.pot j d).eval ρ s ≤ 0 := by
  simp only [transOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl1, hl2⟩, hall⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hc
  have hz : i < ((paths.zip cases).zip certs).length := by simp [List.length_zip]; omega
  have hmem := List.getElem_mem hz
  rw [List.getElem_zip, List.getElem_zip] at hmem
  exact orNone_sound (hall _ hmem) hs

theorem atom_lins_sound (a : Atom) {s : Env} (h : a.holds s = true) (ρ : Env) :
    ∃ l ∈ a.lins, holds l ρ s := by
  cases a with
  | le g =>
    simp only [Atom.holds, decide_eq_true_eq] at h
    exact ⟨[g.toLin], by simp [Atom.lins], by simp [holds, PExp.toLin_eval, h]⟩
  | ne a =>
    simp only [Atom.holds, decide_eq_true_eq] at h
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨[neNegLin a], by simp [Atom.lins], by simp [holds, neNegLin_eval]; omega⟩
    · exact ⟨[neLin a], by simp [Atom.lins], by simp [holds, neLin_eval]; omega⟩

theorem conjLins_sound (A : List Atom) {s : Env} (h : ∀ a ∈ A, a.holds s = true) (ρ : Env) :
    ∃ L ∈ conjLins A, holds L ρ s := by
  induction A with
  | nil => exact ⟨[], by simp [conjLins], by simp [holds]⟩
  | cons a as ih =>
    obtain ⟨l, hl, hls⟩ := atom_lins_sound a (h a (by simp)) ρ
    obtain ⟨L, hL, hLs⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨l ++ L, ?_, (holds_append _ _ _ _).mpr ⟨hls, hLs⟩⟩
    simp only [conjLins, List.mem_flatMap, List.mem_map]
    exact ⟨l, hl, L, hL, rfl⟩

/-- Where a loop test holds, one of its linear alternatives holds. -/
theorem testLins_sound {test : List (List Atom)} {s : Env} (h : testHolds test s = true)
    (ρ : Env) : ∃ L ∈ testLins test, holds L ρ s := by
  simp only [testHolds, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨A, hA, hall⟩ := h
  obtain ⟨L, hL, hLs⟩ := conjLins_sound A hall ρ
  exact ⟨L, by simp only [testLins, List.mem_flatMap]; exact ⟨A, hA, hL⟩, hLs⟩

theorem atom_negs_sound (a : Atom) {s : Env} (h : a.holds s = false) (ρ : Env) :
    holds a.negs ρ s := by
  cases a with
  | le g =>
    simp only [Atom.holds, decide_eq_false_iff_not, not_le] at h
    simp [Atom.negs, holds, PExp.negLin_eval]; omega
  | ne a =>
    simp only [Atom.holds, decide_eq_false_iff_not, not_not] at h
    simp [Atom.negs, holds, PExp.toLin_eval, nonnegLin_eval, h]

/-- Where a loop test fails, one of its ways of failing holds. -/
theorem failNegs_sound {test : List (List Atom)} {s : Env} (h : testHolds test s = false)
    (ρ : Env) : ∃ N ∈ failNegs test, holds N ρ s := by
  induction test with
  | nil => exact ⟨[], by simp [failNegs], by simp [holds]⟩
  | cons A rest ih =>
    simp only [testHolds, List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨hA, hrest⟩ := h
    obtain ⟨N, hN, hNs⟩ := ih (by simp only [testHolds]; exact hrest)
    rw [List.all_eq_false] at hA
    obtain ⟨a, ha, hna⟩ := hA
    refine ⟨a.negs ++ N, ?_, (holds_append _ _ _ _).mpr ⟨atom_negs_sound a (by simpa using hna) ρ, hNs⟩⟩
    simp only [failNegs, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, N, hN, rfl⟩

/-- The case that a tree of tests of shape `sh` picks in the state `s`. -/
def leafOf : Shape → ACmd → Env → ℕ
  | .split t f, .ite _ g _ _ a b, s => if g.eval s ≤ 0 then leafOf t a s else t.size + leafOf f b s
  | _, _, _ => 0

/-- The paths of a tree of tests: one per case, each made of `path` and of tests (no logical
    variable); in a state where `path` holds, the path of the case picked holds, and only it. -/
theorem dispPaths_spec {sh : Shape} {path : List Lin} {c : ACmd} {ps : List (List Lin)}
    (h : dispPaths sh path c = some ps) :
    ps.length = sh.size ∧ (∀ p ∈ ps, ∀ e ∈ p, e ∈ path ∨ e.lv = []) ∧
    (∀ p ∈ ps, ∀ e ∈ path, e ∈ p) ∧
    ∀ ρ s, holds path ρ s →
      (∃ p, ps[leafOf sh c s]? = some p ∧ holds p ρ s) ∧
      ∀ i p, ps[i]? = some p → holds p ρ s → i = leafOf sh c s := by
  induction sh generalizing path c ps with
  | leaf =>
    simp only [dispPaths, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun p hp e he => ?_, by simp, fun ρ s hs => ⟨⟨path, by simp [leafOf], hs⟩, ?_⟩⟩
    · simp only [List.mem_singleton] at hp; subst hp; exact Or.inl he
    intro i p hi _
    cases i with
    | zero => simp [leafOf]
    | succ i => simp at hi
  | split t f iht ihf =>
    cases c <;> try simp [dispPaths] at h
    rename_i w g B₁ B₂ a b
    cases w with
    | succ w => simp [dispPaths] at h
    | zero =>
    simp only [dispPaths, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    obtain ⟨hll, hlv, hlp, hls⟩ := iht hl
    obtain ⟨hrl, hrv, hrp, hrs⟩ := ihf hr
    refine ⟨by simp [hll, hrl, Shape.size], ?_, ?_, ?_⟩
    · intro p hp e he
      rcases List.mem_append.mp hp with hp | hp
      · rcases hlv p hp e he with h | h
        · rcases List.mem_cons.mp h with h | h
          · right; subst h; rfl
          · left; exact h
        · right; exact h
      · rcases hrv p hp e he with h | h
        · rcases List.mem_cons.mp h with h | h
          · right; subst h; rfl
          · left; exact h
        · right; exact h
    · intro p hp e he
      rcases List.mem_append.mp hp with hp | hp
      · exact hlp p hp e (List.mem_cons_of_mem _ he)
      · exact hrp p hp e (List.mem_cons_of_mem _ he)
    · intro ρ s hs
      by_cases hg : g.eval s ≤ 0
      · have hs' : holds (g.toLin :: path) ρ s := by
          rw [holds_cons, PExp.toLin_eval]; exact ⟨hg, hs⟩
        obtain ⟨⟨p, hp, hps⟩, huniq⟩ := hls ρ s hs'
        have hlt : leafOf t a s < l.length := (List.getElem?_eq_some_iff.mp hp).1
        simp only [leafOf, hg, ↓reduceIte]
        refine ⟨⟨p, by rw [List.getElem?_append_left hlt]; exact hp, hps⟩, ?_⟩
        intro i q hi hq
        by_cases hil : i < l.length
        · rw [List.getElem?_append_left hil] at hi
          have hq' : holds (g.toLin :: path) ρ s := by
            intro e he
            exact hq e (hlp q (List.mem_of_getElem? hi) e he)
          exact huniq i q hi hq
        · rw [List.getElem?_append_right (by omega)] at hi
          have := hq _ (hrp q (List.mem_of_getElem? hi) _ List.mem_cons_self)
          rw [PExp.negLin_eval] at this
          omega
      · have hs' : holds (g.negLin :: path) ρ s := by
          rw [holds_cons, PExp.negLin_eval]; exact ⟨by omega, hs⟩
        obtain ⟨⟨p, hp, hps⟩, huniq⟩ := hrs ρ s hs'
        simp only [leafOf, hg, ↓reduceIte]
        refine ⟨⟨p, by rw [List.getElem?_append_right (by omega), hll]; simpa using hp, hps⟩, ?_⟩
        intro i q hi hq
        by_cases hil : i < l.length
        · rw [List.getElem?_append_left hil] at hi
          have := hq _ (hlp q (List.mem_of_getElem? hi) _ List.mem_cons_self)
          rw [PExp.toLin_eval] at this
          omega
        · rw [List.getElem?_append_right (by omega)] at hi
          have := huniq _ q hi hq
          omega

/-- What `checkCases` proves of a program `c` met in the tree of tests of a loop with cases
    (shape `sh`, first case `idx`, tests on the way `path`): in a state `s` where the path holds,
    the case picked has annotations `cs`; its potential is bounded on entry; where the invariant
    and the test hold, it is at least `d`, and the program run from `s` costs at most `Wb`,
    ends in the invariant with the potential of the case it reaches at most the one of `cs`
    in `s` lowered by `d`, and modifies only `writes fs c`. -/
def CasesSound (fs : List FunCert) (Φ : ℕ → Cmd ℕ Env) (c : ACmd) : Prop :=
  ∀ (X : PCtx) (sh : Shape) (idx : ℕ) (path : List Lin),
    checkCases fs X sh idx path c = true →
    X.inv.all (fun e => decide (coeff e.lv X.j = 0)) = true →
    ncoeff X.Wb.co X.j = 0 → qfree X.Wb.q X.j = true →
    path.all (fun e => decide (coeff e.lv X.j = 0)) = true →
    (∀ p ∈ X.paths, p.all (fun e => decide (coeff e.lv X.j = 0)) = true) →
    ∀ ρ s, holds path ρ s →
      ∃ cs, X.cases[idx + leafOf sh c s]? = some cs ∧
        (holds X.P ρ s → cs.pot.eval s ≤ X.k + dot (X.kl.map Int.ofNat) ρ) ∧
        (holds X.inv ρ s → (∃ A ∈ X.alts, holds A ρ s) →
          (X.d : ℤ) ≤ cs.pot.eval s ∧
          Valid Φ (fun u => u = s) c.toCmd (X.Wb.eval ρ)
            (fun t => holds X.inv ρ t ∧ ∀ (i : ℕ) (p : List Lin) (cs' : PCase), X.paths[i]? = some p →
              X.cases[i]? = some cs' →
              holds p ρ t → cs'.pot.eval t + X.d ≤ cs.pot.eval s) ∧
          ∀ t n, Exec Φ c.toCmd s t n → ∀ x, x ∉ writes fs c → t x = s x)

/-- A test of weight 0 in the tree of tests of a loop with cases: the case picked is in the
    branch the test takes. -/
theorem ite_cases_sound {fs : List FunCert} {Φ : ℕ → Cmd ℕ Env} {w : ℕ} {g : PExp} {B₁ B₂ : SB}
    {c₁ c₂ : ACmd} (h₁ : CasesSound fs Φ c₁) (h₂ : CasesSound fs Φ c₂) :
    CasesSound fs Φ (.ite w g B₁ B₂ c₁ c₂) := by
  unfold CasesSound; intro X sh idx path h hinv hWj hWq hpath hpaths ρ s hs
  cases sh with
  | leaf => simp [checkCases] at h
  | split t f =>
  cases w with
  | succ w => simp [checkCases] at h
  | zero =>
  simp only [checkCases, Bool.and_eq_true] at h
  obtain ⟨hc₁, hc₂⟩ := h
  have hp₁ : (g.toLin :: path).all (fun e => decide (coeff e.lv X.j = 0)) = true := by
    simp only [List.all_cons, Bool.and_eq_true]; exact ⟨by simp [PExp.toLin, coeff], hpath⟩
  have hp₂ : (g.negLin :: path).all (fun e => decide (coeff e.lv X.j = 0)) = true := by
    simp only [List.all_cons, Bool.and_eq_true]; exact ⟨by simp [PExp.negLin, coeff], hpath⟩
  by_cases hg : g.eval s ≤ 0
  · have hs₁ : holds (g.toLin :: path) ρ s := by rw [holds_cons, PExp.toLin_eval]; exact ⟨hg, hs⟩
    obtain ⟨cs, hcs, hen, hr⟩ := h₁ X t idx _ hc₁ hinv hWj hWq hp₁ hpaths ρ s hs₁
    refine ⟨cs, by simpa [leafOf, hg] using hcs, hen, fun hI hA => ?_⟩
    obtain ⟨hpos, hV, hfr⟩ := hr hI hA
    refine ⟨hpos, ?_, ?_⟩
    · have H := valid_ite (w := 0) (b := fun u => decide (g.eval u ≤ 0)) (c₂ := c₂.toCmd)
        (B₁ := X.Wb.eval ρ) (B₂ := X.Wb.eval ρ)
        (valid_conseq (fun u hu => hu.1) hV le_rfl (fun _ h => h))
        (by intro u hu; obtain ⟨rfl, hb⟩ := hu; simp [hg] at hb)
      exact valid_conseq (fun u hu => hu) H (by simp) (fun _ h => h)
    · intro t n he x hx
      change Exec Φ (Cmd.ite 0 _ c₁.toCmd c₂.toCmd) s t n at he
      cases he with
      | iteTrue hb e => exact hfr t _ e x (fun hm => hx (List.mem_append_left _ hm))
      | iteFalse hb e => simp [hg] at hb
  · have hs₂ : holds (g.negLin :: path) ρ s := by
      rw [holds_cons, PExp.negLin_eval]; exact ⟨by omega, hs⟩
    obtain ⟨cs, hcs, hen, hr⟩ := h₂ X f (idx + t.size) _ hc₂ hinv hWj hWq hp₂ hpaths ρ s hs₂
    refine ⟨cs, ?_, hen, fun hI hA => ?_⟩
    · simp only [leafOf, hg, ↓reduceIte]; rw [← Nat.add_assoc]; exact hcs
    obtain ⟨hpos, hV, hfr⟩ := hr hI hA
    refine ⟨hpos, ?_, ?_⟩
    · have H := valid_ite (w := 0) (b := fun u => decide (g.eval u ≤ 0)) (c₁ := c₁.toCmd)
        (B₁ := X.Wb.eval ρ) (B₂ := X.Wb.eval ρ)
        (by intro u hu; obtain ⟨rfl, hb⟩ := hu; simp [hg] at hb)
        (valid_conseq (fun u hu => hu.1) hV le_rfl (fun _ h => h))
      exact valid_conseq (fun u hu => hu) H (by simp) (fun _ h => h)
    · intro t n he x hx
      change Exec Φ (Cmd.ite 0 _ c₁.toCmd c₂.toCmd) s t n at he
      cases he with
      | iteTrue hb e => simp [hg] at hb
      | iteFalse hb e => exact hfr t _ e x (fun hm => hx (List.mem_append_right _ hm))

/-- A case of a loop with cases (a `weaken` node around its body): its facts, positivity,
    entry, body and transitions. -/
theorem weaken_cases_sound {fs : List FunCert} {Φ : ℕ → Cmd ℕ Env} {P' : List Lin}
    {preCerts : List (ℕ × List ℕ)} {B' : SB} {Q' : List Lin} {postCerts : List (ℕ × List ℕ)}
    {c : ACmd}
    (ih : ∀ (P Q : List Lin) (B : SB), check fs P c B Q = true → ∀ ρ,
      Valid Φ (holds P ρ) c.toCmd (B.eval ρ) (holds Q ρ) ∧
      ∀ s t n, holds P ρ s → Exec Φ c.toCmd s t n → ∀ x, x ∉ writes fs c → t x = s x) :
    CasesSound fs Φ (.weaken P' preCerts B' Q' postCerts c) := by
  unfold CasesSound; intro X sh idx path h hinv hWj hWq hpath hpaths ρ s hs
  cases sh with
  | split t f => simp [checkCases] at h
  | leaf =>
  simp only [checkCases] at h
  cases hc : X.cases[idx]? with
  | none => simp [hc] at h
  | some cs =>
  simp only [hc, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hFj, hF⟩, hpos⟩, hent⟩, hpre⟩, hchk⟩, hB⟩, hpost⟩, htr⟩ := h
  refine ⟨cs, by simpa [leafOf] using hc, fun hP => ?_, fun hI hA => ?_⟩
  · have := orNone_sound hent ((holds_append _ _ _ _).mpr ⟨hs, hP⟩)
    rw [entryLin_eval] at this
    linarith
  · obtain ⟨A, hA, hAs⟩ := hA
    have hpi : holds (path ++ X.inv) ρ s := (holds_append _ _ _ _).mpr ⟨hs, hI⟩
    have hFs : holds cs.F ρ s :=
      factsOk_sound hF (List.mem_map_of_mem hA) ((holds_append _ _ _ _).mpr ⟨hAs, hpi⟩)
    have hbase : holds (cs.F ++ (path ++ X.inv)) ρ s := (holds_append _ _ _ _).mpr ⟨hFs, hpi⟩
    have hd : (X.d : ℤ) ≤ cs.pot.eval s := by
      have := entails1_sound hpos hbase
      simp only [Lin.eval, dot, dot_vsmul] at this
      simp only [PExp.eval]; linarith
    have hnoj : (cs.F ++ (path ++ X.inv)).all (fun e => decide (coeff e.lv X.j = 0)) = true := by
      simp only [List.all_append, Bool.and_eq_true]; exact ⟨hFj, hpath, hinv⟩
    have hP' : holds P' (Function.update ρ X.j (cs.pot.eval s)) s := by
      refine entailsAll_sound hpre ?_
      rw [holds_cons, ghost_eval, holds_update_logical hnoj]
      exact ⟨by simp, hbase⟩
    have H := ih _ _ _ hchk (Function.update ρ X.j (cs.pot.eval s))
    have hWe : X.Wb.eval (Function.update ρ X.j (cs.pot.eval s)) = X.Wb.eval ρ := by
      simp only [SB.eval, dotN_update hWj, dotQ_update hWq]
    refine ⟨hd, ?_, fun t n he x hx => H.2 s t n hP' he x hx⟩
    refine valid_conseq (fun u hu => by subst hu; exact hP') H.1
      (by have := SB.le_eval hB (Function.update ρ X.j (cs.pot.eval s)); omega) ?_
    intro t ht
    have hinvt := entailsAll_sound hpost ht
    refine ⟨(holds_update_logical hinv ρ t _).mp hinvt, fun i p cs' hp hcs' hpt => ?_⟩
    have hpt' : holds p (Function.update ρ X.j (cs.pot.eval s)) t :=
      (holds_update_logical (hpaths p (List.mem_of_getElem? hp)) ρ t _).mpr hpt
    have := transOk_sound htr hp hcs' ((holds_append _ _ _ _).mpr ⟨hpt', ht⟩)
    rw [ghost_eval] at this
    simp only [Function.update_self] at this
    linarith

/-- Soundness of `check` and of `checkCases` (mutually recursive), by induction on the
    certificate. -/
theorem check_sound_cases (fs : List FunCert) (Φ : ℕ → Cmd ℕ Env)
    (hfs : ∀ f F, fs[f]? = some F → FunSpec Φ f F) (c : ACmd) :
    (∀ (P Q : List Lin) (B : SB), check fs P c B Q = true → ∀ ρ,
      Valid Φ (holds P ρ) c.toCmd (B.eval ρ) (holds Q ρ) ∧
      ∀ s t n, holds P ρ s → Exec Φ c.toCmd s t n → ∀ x, x ∉ writes fs c → t x = s x) ∧
    CasesSound fs Φ c := by
  induction c with
  | skip =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, decide_eq_true_eq] at h
    subst h
    refine ⟨valid_conseq (fun _ h => h) (valid_skip _) (Nat.zero_le _) (fun _ h => h), ?_⟩
    intro s t n _ he x _
    cases he; rfl
  | assign w x a =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hB⟩ := h
    refine ⟨valid_conseq (fun _ h => h) (valid_atom _ _ _ _ ?_)
      (by simpa using SB.le_eval hB ρ) (fun _ h => h), ?_⟩
    · rintro s t hP rfl e he
      have := hP (e.subst x a) (List.mem_map_of_mem he)
      rwa [Lin.subst_eval] at this
    · intro s t n _ he y hy
      cases he with
      | atom h =>
        rw [h]
        simp only [writes, List.mem_singleton] at hy
        simp [Function.update, hy]
  | havoc w x =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, hx⟩, hB⟩ := h
    refine ⟨valid_conseq (fun _ h => h) (valid_atom _ _ _ _ ?_)
      (by simpa using SB.le_eval hB ρ) (fun _ h => h), ?_⟩
    · rintro s t hP ⟨v, rfl⟩ e he
      rw [Lin.eval_update, hx e he, zero_mul, add_zero]
      exact hP e he
    · intro s t n _ he y hy
      cases he with
      | atom h =>
        obtain ⟨v, rfl⟩ := h
        simp only [writes, List.mem_singleton] at hy
        simp [Function.update, hy]
  | havocC w x cs =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, hx⟩, hB⟩ := h
    refine ⟨valid_conseq (fun _ h => h) (valid_atom _ _ _ _ ?_)
      (by simpa using SB.le_eval hB ρ) (fun _ h => h), ?_⟩
    · rintro s t hP ⟨v, rfl, hcs⟩ e he
      rcases List.mem_append.mp he with he | he
      · rw [Lin.eval_update, hx e he, zero_mul, add_zero]
        exact hP e he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hcs
        rw [PExp.toLin_eval]
        exact hcs g hg
    · intro s t n _ he y hy
      cases he with
      | atom h =>
        obtain ⟨v, rfl, _⟩ := h
        simp only [writes, List.mem_singleton] at hy
        simp [Function.update, hy]
  | assume w cs =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hB⟩ := h
    refine ⟨valid_conseq (fun _ h => h) (valid_atom _ _ _ _ ?_)
      (by simpa using SB.le_eval hB ρ) (fun _ h => h), ?_⟩
    · rintro s t hP ⟨rfl, hcs⟩ e he
      rcases List.mem_append.mp he with he | he
      · exact hP e he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hcs
        rw [PExp.toLin_eval]
        exact hcs g hg
    · intro s t n _ he y _
      cases he with
      | atom h => obtain ⟨rfl, _⟩ := h; rfl
  | seq c₁ mid B₁ B₂ c₂ ih₁' ih₂' =>
    have ih₁ := ih₁'.1
    have ih₂ := ih₂'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨h₁, h₂⟩, hB⟩ := h
    have H₁ := ih₁ _ _ _ h₁ ρ
    have H₂ := ih₂ _ _ _ h₂ ρ
    refine ⟨valid_conseq (fun _ h => h) (valid_seq H₁.1 H₂.1)
      (by simpa using SB.le_eval hB ρ) (fun _ h => h), ?_⟩
    intro s t n hP he x hx
    simp only [writes, List.mem_append, not_or] at hx
    cases he with
    | seq e₁ e₂ =>
      have hm := (H₁.1 s hP).2 _ _ e₁
      rw [H₂.2 _ _ _ hm e₂ x hx.2, H₁.2 _ _ _ hP e₁ x hx.1]
  | ite w g B₁ B₂ c₁ c₂ ih₁' ih₂' =>
    have ih₁ := ih₁'.1
    have ih₂ := ih₂'.1
    refine ⟨?_, ?_⟩
    on_goal 2 => exact ite_cases_sound ih₁'.2 ih₂'.2
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, hB₁⟩, hB₂⟩ := h
    have H₁ := ih₁ _ _ _ h₁ ρ
    have H₂ := ih₂ _ _ _ h₂ ρ
    have pre₁ : ∀ s, holds P ρ s → decide (g.eval s ≤ 0) = true → holds (g.toLin :: P) ρ s := by
      intro s hP hb
      rw [holds_cons, PExp.toLin_eval]
      exact ⟨by simpa using hb, hP⟩
    have pre₂ : ∀ s, holds P ρ s → decide (g.eval s ≤ 0) = false → holds (g.negLin :: P) ρ s := by
      intro s hP hb
      rw [holds_cons, PExp.negLin_eval]
      have : 0 < g.eval s := by simpa using hb
      exact ⟨by omega, hP⟩
    refine ⟨?_, ?_⟩
    · have e₁ := SB.le_eval hB₁ ρ
      have e₂ := SB.le_eval hB₂ ρ
      simp only [SB.eval_add, SB.eval_const] at e₁ e₂
      have hm : w + max (B₁.eval ρ) (B₂.eval ρ) ≤ B.eval ρ := by
        rcases le_total (B₁.eval ρ) (B₂.eval ρ) with h | h
        · rw [max_eq_right h]; exact e₂
        · rw [max_eq_left h]; exact e₁
      refine valid_conseq (fun _ h => h) (valid_ite ?_ ?_) hm (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₁ s hs.1 hs.2) H₁.1 (le_refl _) (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₂ s hs.1 hs.2) H₂.1 (le_refl _) (fun _ h => h)
    · intro s t n hP he x hx
      simp only [writes, List.mem_append, not_or] at hx
      cases he with
      | iteTrue hb e => exact H₁.2 _ _ _ (pre₁ s hP hb) e x hx.1
      | iteFalse hb e => exact H₂.2 _ _ _ (pre₂ s hP hb) e x hx.2
  | iteEq w g sgn sgnCert B₁ B₂ c₁ c₂ ih₁' ih₂' =>
    have ih₁ := ih₁'.1
    have ih₂ := ih₂'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hs, h₁⟩, h₂⟩, hB₁⟩, hB₂⟩ := h
    have H₁ := ih₁ _ _ _ h₁ ρ
    have H₂ := ih₂ _ _ _ h₂ ρ
    have pre₁ : ∀ s, holds P ρ s → decide (g.eval s ≤ 0) = true → decide (0 ≤ g.eval s) = true →
        holds (nonnegLin g :: g.toLin :: P) ρ s := by
      intro s hP hb hb'
      simp only [decide_eq_true_eq] at hb hb'
      rw [holds_cons, holds_cons, nonnegLin_eval, PExp.toLin_eval]
      exact ⟨by linarith, hb, hP⟩
    -- the else branch, reached when `g ≠ 0`: the precondition and the sign of `g` it gives
    have pre₂ : ∀ s, holds P ρ s → g.eval s ≠ 0 → holds (eqElse g sgn ++ P) ρ s := by
      intro s hP hne
      cases sgn with
      | none => simpa [eqElse] using hP
      | some pos =>
        simp only [eqSignOk] at hs
        have h0 := entails1_sound hs hP
        cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte, PExp.toLin_eval] at h0
          simp only [eqElse, Bool.false_eq_true, ↓reduceIte, List.cons_append, holds_cons,
            neNegLin_eval, List.nil_append]
          exact ⟨by omega, hP⟩
        · simp only [↓reduceIte, nonnegLin_eval] at h0
          simp only [eqElse, ↓reduceIte, List.cons_append, holds_cons, neLin_eval,
            List.nil_append]
          exact ⟨by omega, hP⟩
    have ne₁ : ∀ s, decide (g.eval s ≤ 0) = false → g.eval s ≠ 0 := by
      intro s hb; simp only [decide_eq_false_iff_not] at hb; omega
    have ne₂ : ∀ s, decide (0 ≤ g.eval s) = false → g.eval s ≠ 0 := by
      intro s hb; simp only [decide_eq_false_iff_not] at hb; omega
    refine ⟨?_, ?_⟩
    · have e₁ := SB.le_eval hB₁ ρ
      have e₂ := SB.le_eval hB₂ ρ
      simp only [SB.eval_add, SB.eval_const] at e₁ e₂
      have hm : w + max (0 + max (B₁.eval ρ) (B₂.eval ρ)) (B₂.eval ρ) ≤ B.eval ρ := by omega
      refine valid_conseq (fun _ h => h) (valid_ite (valid_ite ?_ ?_) ?_) hm (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₁ s hs.1.1 hs.1.2 hs.2) H₁.1 (le_refl _) (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₂ s hs.1.1 (ne₂ s hs.2)) H₂.1 (le_refl _) (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₂ s hs.1 (ne₁ s hs.2)) H₂.1 (le_refl _) (fun _ h => h)
    · intro s t n hP he x hx
      simp only [writes, List.mem_append, not_or] at hx
      cases he with
      | iteTrue hb e =>
        cases e with
        | iteTrue hb' e => exact H₁.2 _ _ _ (pre₁ s hP hb hb') e x hx.1
        | iteFalse hb' e => exact H₂.2 _ _ _ (pre₂ s hP (ne₂ s hb')) e x hx.2
      | iteFalse hb e => exact H₂.2 _ _ _ (pre₂ s hP (ne₁ s hb)) e x hx.2
  | «while» w g inv pot d k kl j posCert Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, hinv⟩, hpos⟩, hbody⟩, hB⟩ := h
    have hGj : [g.toLin].all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [PExp.toLin, coeff]
    have hG : ∀ s, decide (g.eval s ≤ 0) = true → holds [g.toLin] ρ s := fun s hb => by
      rw [holds_cons, PExp.toLin_eval]; exact ⟨by simpa using hb, fun e he => by cases he⟩
    have hQ : ∀ t, holds inv ρ t → decide (g.eval t ≤ 0) = false → holds (g.negLin :: inv) ρ t :=
      fun t hI hb => by
        rw [holds_cons, PExp.negLin_eval]
        have : 0 < g.eval t := by simpa using hb
        exact ⟨by omega, hI⟩
    simp only [loopOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hB
    rcases hB with ⟨⟨hWj, hWq⟩, hB⟩ | hB
    · exact loop_sound (G := [g.toLin]) (M := writes fs body) ρ hd hinv hWj hWq
        (fun s _ hb => hG s hb) hGj hpos (fun ρ' => ih _ _ _ hbody ρ') hB hQ
    · exact triloop_sound (G := [g.toLin]) (M := writes fs body) ρ hd hinv hG
        hGj hpos (fun ρ' => ih _ _ _ hbody ρ') hB hQ
  | whileAnd w gs inv pot d k kl j posCert Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, hinv⟩, hpos⟩, hbody⟩, hB⟩ := h
    have hGj : (gs.map PExp.toLin).all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [List.all_map, PExp.toLin, coeff]
    have hG : ∀ s, gs.all (fun e => decide (e.eval s ≤ 0)) = true →
        holds (gs.map PExp.toLin) ρ s := fun s hs e he => by
      simp only [List.all_eq_true, decide_eq_true_eq] at hs
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      rw [PExp.toLin_eval]
      exact hs g hg
    simp only [loopOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hB
    rcases hB with ⟨⟨hWj, hWq⟩, hB⟩ | hB
    · exact loop_sound (G := gs.map PExp.toLin) (M := writes fs body) ρ hd hinv hWj hWq
        (fun s _ hb => hG s hb) hGj hpos (fun ρ' => ih _ _ _ hbody ρ') hB (fun t hI _ => hI)
    · exact triloop_sound (G := gs.map PExp.toLin) (M := writes fs body) ρ hd hinv hG
        hGj hpos (fun ρ' => ih _ _ _ hbody ρ') hB (fun t hI _ => hI)
  | whileLog w gs inv pot b k j posCert Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, rfl⟩, rfl⟩, hinv⟩, hWc⟩, hWq⟩, hpos⟩, hbody⟩, hB⟩ := h
    have hGj : (gs.map PExp.toLin).all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [List.all_map, PExp.toLin, coeff]
    have H := logloop_sound (Φ := Φ) (w := w) (test := fun s => gs.all (fun e => decide (e.eval s ≤ 0)))
      (body := body.toCmd) (G := gs.map PExp.toLin) (M := writes fs body) (k := k) ρ hb hinv hWc hWq
      (fun s hs e he => by
        simp only [List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        rw [PExp.toLin_eval]
        exact hs g hg)
      hGj hpos (fun ρ' => ih _ _ _ hbody ρ')
      (Qe := logExit gs inv)
      (fun t hI hbt => by
        unfold logExit
        split
        · next g =>
          rw [holds_cons, PExp.negLin_eval]
          simp at hbt
          exact ⟨by omega, hI⟩
        · exact hI)
    exact ⟨valid_conseq (fun s hs => hs) H.1 (by
        have := SB.le_eval hB ρ
        simpa [SB.eval, SB.const, dotN] using this) (fun _ h => h), H.2⟩
  | whileGrow w gs inv pot b K j capCert Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, rfl⟩, rfl⟩, hinv⟩, hWc⟩, hWq⟩, hcap⟩, hbody⟩, hB⟩ := h
    have hGj : (gs.map PExp.toLin).all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [List.all_map, PExp.toLin, coeff]
    have H := growloop_sound (Φ := Φ) (w := w) (test := fun s => gs.all (fun e => decide (e.eval s ≤ 0)))
      (body := body.toCmd) (G := gs.map PExp.toLin) (M := writes fs body) (K := K) ρ hb hinv hWc hWq
      (fun s hs e he => by
        simp only [List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        rw [PExp.toLin_eval]
        exact hs g hg)
      hGj hcap (fun ρ' => ih _ _ _ hbody ρ')
      (Qe := logExit gs inv)
      (fun t hI hbt => by
        unfold logExit
        split
        · next g =>
          rw [holds_cons, PExp.negLin_eval]
          simp at hbt
          exact ⟨by omega, hI⟩
        · exact hI)
    exact ⟨valid_conseq (fun s hs => hs) H.1 (by
        have := SB.le_eval hB ρ
        simpa [SB.eval, SB.const, dotN] using this) (fun _ h => h), H.2⟩
  | whileUp w gs inv pot d k j posCert Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, hinv⟩, hpos⟩, hbody⟩, hB⟩ := h
    have hGj : (gs.map PExp.toLin).all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [List.all_map, PExp.toLin, coeff]
    exact uploop_sound (G := gs.map PExp.toLin) (M := writes fs body) ρ hd hinv
      (fun s hs e he => by
        simp only [List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        rw [PExp.toLin_eval]
        exact hs g hg)
      hGj hpos (fun ρ' => ih _ _ _ hbody ρ') hB
      (fun t hI hbt => by
        unfold logExit
        split
        · next g =>
          rw [holds_cons, PExp.negLin_eval]
          simp at hbt
          exact ⟨by omega, hI⟩
        · exact hI)
  | whileSz w gs inv pot d k j posCert szs Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, hinv⟩, hU⟩, hWco⟩, hWq⟩, hpos⟩, hbody⟩, hB⟩ := h
    have hGinv : (gs.map PExp.toLin ++ inv).all (fun e => lvBelow j e.lv) = true := by
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨by simp [List.all_map, PExp.toLin, lvBelow], hinv⟩
    exact sizeloop_sound (G := gs.map PExp.toLin) (M := writes fs body) ρ hd hGinv hU hWco hWq
      (fun s hs e he => by
        simp only [List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        rw [PExp.toLin_eval]
        exact hs g hg)
      hpos (fun ρ' => ih _ _ _ hbody ρ') hB
      (fun t hI hbt => by
        unfold logExit
        split
        · next g =>
          rw [holds_cons, PExp.negLin_eval]
          simp at hbt
          exact ⟨by omega, hI⟩
        · exact hI)
  | whileNe w a gs inv pot d k kl j sgnCert posCert Wb body ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, hinv⟩, hsgn⟩, hpos⟩, hbody⟩, hWj⟩, hWq⟩, hB⟩ := h
    have hGj : (neLin a :: gs.map PExp.toLin).all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [List.all_map, PExp.toLin, neLin, coeff]
    -- under the invariant, `a ≥ 0`; with `a ≠ 0` the test gives `a ≥ 1`
    have hG : ∀ s, holds inv ρ s →
        (decide (a.eval s ≠ 0) && gs.all (fun e => decide (e.eval s ≤ 0))) = true →
        holds (neLin a :: gs.map PExp.toLin) ρ s := by
      intro s hI hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      have h0 := entails1_sound hsgn (ρ := ρ) (s := s) hI
      simp only [nonnegLin, Lin.eval, dot, dot_vsmul] at h0
      rw [holds_cons]
      refine ⟨?_, fun e he => ?_⟩
      · simp only [neLin, Lin.eval, dot, dot_vsmul]
        have : a.eval s ≠ 0 := hs.1
        simp only [PExp.eval] at this ⊢
        omega
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        rw [PExp.toLin_eval]
        exact hs.2 g hg
    exact loop_sound (G := neLin a :: gs.map PExp.toLin) (M := writes fs body) ρ hd hinv hWj hWq hG
      hGj hpos (fun ρ' => ih _ _ _ hbody ρ') hB (fun t hI hbt => by
        unfold neExit
        split
        · rw [holds_cons, PExp.toLin_eval]
          simp only [List.all_nil, Bool.and_true, decide_eq_false_iff_not, not_not] at hbt
          exact ⟨le_of_eq hbt, hI⟩
        · exact hI)
  | whileNeD w a gs inv pot d k kl j posCert negCert Wb b₁ b₂ ih₁' ih₂' =>
    have ih₁ := ih₁'.1
    have ih₂ := ih₂'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, hQ⟩, hinv⟩, hposP⟩, hposN⟩, hb₁⟩, hb₂⟩, hWj⟩, hWq⟩, hB⟩ := h
    have hGj : (gs.map PExp.toLin).all (fun e => decide (coeff e.lv j = 0)) = true := by
      simp [List.all_map, PExp.toLin, coeff]
    have hG : ∀ s, holds inv ρ s →
        (decide (a.eval s ≠ 0) && gs.all (fun e => decide (e.eval s ≤ 0))) = true →
        holds (gs.map PExp.toLin) ρ s := by
      intro s _ hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      intro e he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      rw [PExp.toLin_eval]
      exact hs.2 g hg
    -- the potential is positive under each sign of `a`
    have hpos : ∀ s, holds inv ρ s →
        (decide (a.eval s ≠ 0) && gs.all (fun e => decide (e.eval s ≤ 0))) = true →
        (d : ℤ) ≤ pot.eval s := by
      intro s hI hs
      have hGs := hG s hI hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have h0 : a.eval s ≠ 0 := hs.1
      have hrest : holds (gs.map PExp.toLin ++ inv) ρ s := fun e he => by
        rcases List.mem_append.mp he with h | h
        · exact hGs e h
        · exact hI e h
      rcases lt_or_gt_of_ne h0 with hn | hp
      · have := entails1_sound hposN (ρ := ρ) (s := s) (by
          rw [List.cons_append, holds_cons]
          refine ⟨?_, hrest⟩
          simp only [neNegLin, Lin.eval, dot]
          simp only [PExp.eval] at hn
          omega)
        simp only [Lin.eval, dot, dot_vsmul] at this
        simp only [PExp.eval]; linarith
      · have := entails1_sound hposP (ρ := ρ) (s := s) (by
          rw [List.cons_append, holds_cons]
          refine ⟨?_, hrest⟩
          simp only [neLin, Lin.eval, dot, dot_vsmul]
          simp only [PExp.eval] at hp
          omega)
        simp only [Lin.eval, dot, dot_vsmul] at this
        simp only [PExp.eval]; linarith
    refine loopT_sound (G := gs.map PExp.toLin) (M := writes fs b₁ ++ writes fs b₂) ρ hd hinv
      hWj hWq hG hGj hpos (fun ρ' => ?_) hB (fun t hI _ => hQ ▸ hI)
    have H₁ := ih₁ _ _ _ hb₁ ρ'
    have H₂ := ih₂ _ _ _ hb₂ ρ'
    -- the inner test splits the disequality: `a ≥ 1` or `a ≤ -1`
    have pre₁ : ∀ s, holds (ghost pot j 0 :: (gs.map PExp.toLin ++ inv)) ρ' s →
        decide ((nePos a).eval s ≤ 0) = true →
        holds (ghost pot j 0 :: ((neLin a :: gs.map PExp.toLin) ++ inv)) ρ' s := by
      intro s hP hb
      simp only [holds_cons, List.cons_append] at hP ⊢
      refine ⟨hP.1, ?_, hP.2⟩
      simp only [decide_eq_true_eq, nePos, PExp.eval, dot_vsmul] at hb
      simp only [neLin, Lin.eval, dot, dot_vsmul]
      omega
    have pre₂ : ∀ s, holds (ghost pot j 0 :: (gs.map PExp.toLin ++ inv)) ρ' s →
        (decide (a.eval s ≠ 0) && gs.all (fun e => decide (e.eval s ≤ 0))) = true →
        decide ((nePos a).eval s ≤ 0) = false →
        holds (ghost pot j 0 :: ((neNegLin a :: gs.map PExp.toLin) ++ inv)) ρ' s := by
      intro s hP ht hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have h0 : a.eval s ≠ 0 := ht.1
      simp only [holds_cons, List.cons_append] at hP ⊢
      refine ⟨hP.1, ?_, hP.2⟩
      simp only [decide_eq_false_iff_not, not_le, nePos, PExp.eval, dot_vsmul] at hb
      simp only [PExp.eval] at h0
      simp only [neNegLin, Lin.eval, dot]
      omega
    refine ⟨?_, ?_⟩
    · have hm : 0 + max (Wb.eval ρ') (Wb.eval ρ') ≤ Wb.eval ρ' := by simp
      refine valid_conseq (fun _ h => h) (valid_ite ?_ ?_) hm (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₁ s hs.1.1 hs.2) H₁.1 (le_refl _) (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₂ s hs.1.1 hs.1.2 hs.2) H₂.1 (le_refl _)
          (fun _ h => h)
    · intro s t n hP ht he x hx
      simp only [List.mem_append, not_or] at hx
      cases he with
      | iteTrue hb e => exact H₁.2 _ _ _ (pre₁ s hP hb) e x hx.1
      | iteFalse hb e => exact H₂.2 _ _ _ (pre₂ s hP ht hb) e x hx.2
  | whileOr w gs₁ gs₂ inv pot d k kl j cert₁ cert₂ Wb b₁ b₂ ih₁' ih₂' =>
    have ih₁ := ih₁'.1
    have ih₂ := ih₂'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, hQ⟩, hinv⟩, hc₁⟩, hc₂⟩, hb₁⟩, hb₂⟩, hWj⟩, hWq⟩, hB⟩ := h
    -- an alternative that holds gives its constraints, with the invariant
    have alt : ∀ (gs : List PExp) (ρ s : Env), gs.all (fun e => decide (e.eval s ≤ 0)) = true →
        holds inv ρ s → holds (gs.map PExp.toLin ++ inv) ρ s := by
      intro gs ρ s hs hI e he
      rcases List.mem_append.mp he with h | h
      · simp only [List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        rw [PExp.toLin_eval]; exact hs g hg
      · exact hI e h
    have hpos : ∀ s, holds inv ρ s → (gs₁.all (fun e => decide (e.eval s ≤ 0)) ||
        gs₂.all (fun e => decide (e.eval s ≤ 0))) = true → (d : ℤ) ≤ pot.eval s := by
      intro s hI hs
      rcases Bool.or_eq_true_iff.mp hs with h1 | h2
      · have := entails1_sound hc₁ (ρ := ρ) (s := s) (alt gs₁ ρ s h1 hI)
        simp only [Lin.eval, dot, dot_vsmul] at this
        simp only [PExp.eval]; linarith
      · have := entails1_sound hc₂ (ρ := ρ) (s := s) (alt gs₂ ρ s h2 hI)
        simp only [Lin.eval, dot, dot_vsmul] at this
        simp only [PExp.eval]; linarith
    refine loopT_sound (G := []) (M := writes fs b₁ ++ writes fs b₂) ρ hd hinv
      hWj hWq (fun _ _ _ e he => by simp at he) (by simp) hpos (fun ρ' => ?_) hB
      (fun t hI _ => hQ ▸ hI)
    have H₁ := ih₁ _ _ _ hb₁ ρ'
    have H₂ := ih₂ _ _ _ hb₂ ρ'
    -- the inner test picks an alternative that holds
    have pre₁ : ∀ s, holds (ghost pot j 0 :: ([] ++ inv)) ρ' s →
        gs₁.all (fun e => decide (e.eval s ≤ 0)) = true →
        holds (ghost pot j 0 :: (gs₁.map PExp.toLin ++ inv)) ρ' s := by
      intro s hP hb
      rw [List.nil_append, holds_cons] at hP
      rw [holds_cons]
      exact ⟨hP.1, alt gs₁ ρ' s hb hP.2⟩
    have pre₂ : ∀ s, holds (ghost pot j 0 :: ([] ++ inv)) ρ' s →
        (gs₁.all (fun e => decide (e.eval s ≤ 0)) ||
          gs₂.all (fun e => decide (e.eval s ≤ 0))) = true →
        gs₁.all (fun e => decide (e.eval s ≤ 0)) = false →
        holds (ghost pot j 0 :: (gs₂.map PExp.toLin ++ inv)) ρ' s := by
      intro s hP ht hb
      rw [hb, Bool.false_or] at ht
      rw [List.nil_append, holds_cons] at hP
      rw [holds_cons]
      exact ⟨hP.1, alt gs₂ ρ' s ht hP.2⟩
    refine ⟨?_, ?_⟩
    · have hm : 0 + max (Wb.eval ρ') (Wb.eval ρ') ≤ Wb.eval ρ' := by simp
      refine valid_conseq (fun _ h => h) (valid_ite ?_ ?_) hm (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₁ s hs.1.1 hs.2) H₁.1 (le_refl _) (fun _ h => h)
      · exact valid_conseq (fun s hs => pre₂ s hs.1.1 hs.1.2 hs.2) H₂.1 (le_refl _)
          (fun _ h => h)
    · intro s t n hP ht he x hx
      simp only [List.mem_append, not_or] at hx
      cases he with
      | iteTrue hb e => exact H₁.2 _ _ _ (pre₁ s hP hb) e x hx.1
      | iteFalse hb e => exact H₂.2 _ _ _ (pre₂ s hP ht hb) e x hx.2
  | whileCase w ne gs c inv potT potF d k kl j st sT sF nT nF certT certF QT QF iT iF
      tTT tTF tFT tFF Wb bT bF ihT' ihF' =>
    have ihT := ihT'.1
    have ihF := ihF'.1
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, hQ⟩, hinv⟩, hnT⟩, hnF⟩, hcT⟩, hcF⟩, hbT⟩, hbF⟩, hiT⟩, hiF⟩, hTT⟩, hTF⟩, hFT⟩, hFF⟩, hWj⟩, hWq⟩, hB⟩ := h
    -- the potential of the case the state is in
    obtain ⟨V, hV⟩ : ∃ V : Env → ℤ, ∀ s, V s = if c.eval s ≤ 0 then potT.eval s else potF.eval s :=
      ⟨_, fun _ => rfl⟩
    have hG : ∀ (ρ s : Env), gs.all (fun e => decide (e.eval s ≤ 0)) = true →
        holds inv ρ s → holds (gs.map PExp.toLin ++ inv) ρ s := by
      intro ρ s hs hI e he
      rcases List.mem_append.mp he with h | h
      · simp only [List.all_eq_true, decide_eq_true_eq] at hs
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        rw [PExp.toLin_eval]; exact hs g hg
      · exact hI e h
    -- the sign of the disequality in a case
    have hN : ∀ (ρ s : Env) (C : List Lin) (pos : Bool) (cert : ℕ × List ℕ), neTest ne s = true →
        holds C ρ s → neSignOk ne C pos cert = true → holds (neFacts ne pos) ρ s := by
      intro ρ s C pos cert ht hC hs
      cases ne with
      | none => intro e he; simp [neFacts] at he
      | some a =>
        simp only [neTest, decide_eq_true_eq] at ht
        simp only [neSignOk] at hs
        have h0 := entails1_sound hs hC
        cases pos with
        | true =>
          simp only [↓reduceIte, nonnegLin, Lin.eval, dot, dot_vsmul] at h0
          simp only [neFacts, ↓reduceIte, holds_cons, neLin, Lin.eval, dot, dot_vsmul]
          refine ⟨?_, by simp [holds]⟩
          simp only [PExp.eval] at ht; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, PExp.toLin_eval] at h0
          simp only [neFacts, Bool.false_eq_true, ↓reduceIte, holds_cons, neNegLin, Lin.eval, dot]
          refine ⟨?_, by simp [holds]⟩
          simp only [PExp.eval] at ht h0; omega
    have hGj : ∀ pos, (neFacts ne pos ++ (gs.map PExp.toLin ++ inv)).all
        (fun e => decide (coeff e.lv j = 0)) = true := by
      intro pos
      simp only [List.all_append, Bool.and_eq_true]
      refine ⟨?_, ?_, hinv⟩
      · cases ne with
        | none => simp [neFacts]
        | some a => cases pos <;> simp [neFacts, neLin, neNegLin, coeff]
      · simp [PExp.toLin, coeff]
    have hT : ∀ (ρ s : Env), c.eval s ≤ 0 → holds (neFacts ne sT) ρ s →
        holds (gs.map PExp.toLin ++ inv) ρ s →
        holds (c.toLin :: (neFacts ne sT ++ (gs.map PExp.toLin ++ inv))) ρ s := by
      intro ρ s hc hn hA
      rw [holds_cons, PExp.toLin_eval, holds_append]; exact ⟨hc, hn, hA⟩
    have hF : ∀ (ρ s : Env), ¬ c.eval s ≤ 0 → holds (neFacts ne sF) ρ s →
        holds (gs.map PExp.toLin ++ inv) ρ s →
        holds (c.negLin :: (neFacts ne sF ++ (gs.map PExp.toLin ++ inv))) ρ s := by
      intro ρ s hc hn hA
      rw [holds_cons, PExp.negLin_eval, holds_append]; exact ⟨by omega, hn, hA⟩
    -- in the loop, the constraints of each case
    have inT : ∀ (ρ s : Env), holds inv ρ s →
        (neTest ne s && gs.all (fun e => decide (e.eval s ≤ 0))) = true → c.eval s ≤ 0 →
        holds (c.toLin :: (neFacts ne sT ++ (gs.map PExp.toLin ++ inv))) ρ s := by
      intro ρ s hI ht hc
      rw [Bool.and_eq_true] at ht
      refine hT ρ s hc (hN ρ s _ sT nT ht.1 ?_ hnT) (hG ρ s ht.2 hI)
      rw [holds_cons, PExp.toLin_eval]; exact ⟨hc, hI⟩
    have inF : ∀ (ρ s : Env), holds inv ρ s →
        (neTest ne s && gs.all (fun e => decide (e.eval s ≤ 0))) = true → ¬ c.eval s ≤ 0 →
        holds (c.negLin :: (neFacts ne sF ++ (gs.map PExp.toLin ++ inv))) ρ s := by
      intro ρ s hI ht hc
      rw [Bool.and_eq_true] at ht
      refine hF ρ s hc (hN ρ s _ sF nF ht.1 ?_ hnF) (hG ρ s ht.2 hI)
      rw [holds_cons, PExp.negLin_eval]; exact ⟨by omega, hI⟩
    have hpos : ∀ s, holds inv ρ s →
        (neTest ne s && gs.all (fun e => decide (e.eval s ≤ 0))) = true → (d : ℤ) ≤ V s := by
      intro s hI hs
      by_cases hc : c.eval s ≤ 0
      · have := entails1_sound hcT (ρ := ρ) (s := s) (inT ρ s hI hs hc)
        simp only [Lin.eval, dot, dot_vsmul] at this
        simp only [hV, hc, ↓reduceIte]; simp only [PExp.eval]; linarith
      · have := entails1_sound hcF (ρ := ρ) (s := s) (inF ρ s hI hs hc)
        simp only [Lin.eval, dot, dot_vsmul] at this
        simp only [hV, hc, ↓reduceIte]; simp only [PExp.eval]; linarith
    -- after a body: the invariant, and the potential of the new case below `γⱼ - d`
    have after : ∀ (Qc : List Lin) (iC : List (ℕ × List ℕ)) (t₁ t₂ : ℕ × List ℕ) (ρ' t : Env),
        entailsAll Qc inv iC = true → entailsOrNone (c.toLin :: Qc) (ghost potT j d) t₁ = true →
        entailsOrNone (c.negLin :: Qc) (ghost potF j d) t₂ = true → holds Qc ρ' t →
        holds inv ρ' t ∧ V t + d ≤ ρ' j := by
      intro Qc iC t₁ t₂ ρ' t hi h₁ h₂ hq
      refine ⟨entailsAll_sound hi hq, ?_⟩
      -- a transition is proved, or its premises are contradictory
      have orNone : ∀ {A : List Lin} {g : Lin} {cert : ℕ × List ℕ}, entailsOrNone A g cert = true →
          holds A ρ' t → g.eval ρ' t ≤ 0 := by
        intro A g cert h hA
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact entails1_sound h hA
        · have := entails1_sound h hA
          simp [Lin.eval, dot] at this
      by_cases hc : c.eval t ≤ 0
      · have := orNone h₁ (by rw [holds_cons, PExp.toLin_eval]; exact ⟨hc, hq⟩)
        rw [ghost_eval] at this
        simp only [hV, hc, ↓reduceIte]; linarith
      · have := orNone h₂ (by rw [holds_cons, PExp.negLin_eval]; exact ⟨by omega, hq⟩)
        rw [ghost_eval] at this
        simp only [hV, hc, ↓reduceIte]; linarith
    refine loopV_sound (V := V) (M := writes fs bT ++ writes fs bF) ρ hd (fun s hP => ?_) hpos
      (fun s hI hs => ?_) hB (fun t hI _ => hQ ▸ hI)
    · rw [holds_cons, holds_cons, entryLin_eval] at hP
      refine ⟨hP.2.2, ?_⟩
      cases st with
      | true =>
        have hc : c.eval s ≤ 0 := by have := hP.2.1; simpa [PExp.toLin_eval] using this
        have := hP.1; simp only [↓reduceIte] at this
        simp only [hV, hc, ↓reduceIte]; linarith
      | false =>
        have hc : ¬ c.eval s ≤ 0 := by
          have := hP.2.1; simp only [Bool.false_eq_true, ↓reduceIte, PExp.negLin_eval] at this; omega
        have := hP.1; simp only [Bool.false_eq_true, ↓reduceIte] at this
        simp only [hV, hc, ↓reduceIte]; linarith
    · by_cases hc : c.eval s ≤ 0
      · -- the case `c ≤ 0`: the body `bT`, with `γⱼ` the potential `potT`
        let ρ' := Function.update ρ j (potT.eval s)
        have H := ihT _ _ _ hbT ρ'
        have pre : holds (ghost potT j 0 ::
            c.toLin :: (neFacts ne sT ++ (gs.map PExp.toLin ++ inv))) ρ' s := by
          rw [holds_cons, ghost_eval]
          refine ⟨by simp [ρ'], ?_⟩
          rw [holds_cons, PExp.toLin_eval, holds_update_logical (hGj sT)]
          have := inT ρ s hI hs hc
          rw [holds_cons, PExp.toLin_eval] at this
          exact this
        have hWb : Wb.eval ρ' = Wb.eval ρ := by
          simp only [ρ', SB.eval, dotN_update hWj, dotQ_update hWq]
        refine ⟨fun u hu => ?_, fun t n he x hx => ?_⟩
        · subst hu
          have hm : 0 + max (Wb.eval ρ) (Wb.eval ρ) ≤ Wb.eval ρ := by simp
          refine valid_conseq (fun _ h => h) (valid_ite ?_ ?_) hm (fun _ h => h) u rfl
          · refine valid_conseq (fun v hv => ?_) H.1 (le_of_eq hWb) (fun t hq => ?_)
            · obtain ⟨rfl, -⟩ := hv; exact pre
            · obtain ⟨hI', hVt⟩ := after QT iT tTT tTF ρ' t hiT hTT hTF hq
              refine ⟨(holds_update_logical hinv ρ t _).mp hI', ?_⟩
              have : ρ' j = V u := by simp [ρ', hV, hc]
              linarith
          · intro v hv
            obtain ⟨rfl, hb⟩ := hv
            simp [hc] at hb
        · simp only [List.mem_append, not_or] at hx
          cases he with
          | iteTrue _ e => exact H.2 s t _ pre e x hx.1
          | iteFalse hb _ => simp [hc] at hb
      · -- the case `c ≥ 1`: the body `bF`, with `γⱼ` the potential `potF`
        let ρ' := Function.update ρ j (potF.eval s)
        have H := ihF _ _ _ hbF ρ'
        have pre : holds (ghost potF j 0 ::
            c.negLin :: (neFacts ne sF ++ (gs.map PExp.toLin ++ inv))) ρ' s := by
          rw [holds_cons, ghost_eval]
          refine ⟨by simp [ρ'], ?_⟩
          rw [holds_cons, PExp.negLin_eval, holds_update_logical (hGj sF)]
          have := inF ρ s hI hs hc
          rw [holds_cons, PExp.negLin_eval] at this
          exact this
        have hWb : Wb.eval ρ' = Wb.eval ρ := by
          simp only [ρ', SB.eval, dotN_update hWj, dotQ_update hWq]
        refine ⟨fun u hu => ?_, fun t n he x hx => ?_⟩
        · subst hu
          have hm : 0 + max (Wb.eval ρ) (Wb.eval ρ) ≤ Wb.eval ρ := by simp
          refine valid_conseq (fun _ h => h) (valid_ite ?_ ?_) hm (fun _ h => h) u rfl
          · intro v hv
            obtain ⟨rfl, hb⟩ := hv
            simp [hc] at hb
          · refine valid_conseq (fun v hv => ?_) H.1 (le_of_eq hWb) (fun t hq => ?_)
            · obtain ⟨rfl, -⟩ := hv; exact pre
            · obtain ⟨hI', hVt⟩ := after QF iF tFT tFF ρ' t hiF hFT hFF hq
              refine ⟨(holds_update_logical hinv ρ t _).mp hI', ?_⟩
              have : ρ' j = V u := by simp [ρ', hV, hc]
              linarith
        · simp only [List.mem_append, not_or] at hx
          cases he with
          | iteTrue hb _ => simp [hc] at hb
          | iteFalse _ e => exact H.2 s t _ pre e x hx.2
  | whileP w test inv cases d k kl j entryInv E exitCerts sh Wb body ih' =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check] at h
    cases hps : dispPaths sh [] body with
    | none => simp [hps] at h
    | some paths =>
    simp only [hps, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hlen⟩, rfl⟩, hinv⟩, hentInv⟩, hexit⟩, hWj⟩, hWq⟩, hB⟩, hcc⟩ := h
    obtain ⟨-, hpv, -, hpsel⟩ := dispPaths_spec hps
    have hpaths : ∀ p ∈ paths, p.all (fun e => decide (coeff e.lv j = 0)) = true := by
      intro p hp
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro e he
      rcases hpv p hp e he with h | h
      · simp at h
      · simp [h, coeff]
    have hT := ih'.2 ⟨P, inv, cases, testLins test, paths, d, k, kl, j, Wb⟩ sh 0 [] hcc hinv
      hWj hWq (by simp) hpaths ρ
    have hnil : ∀ s, holds ([] : List Lin) ρ s := by intro s; simp [holds]
    let V : Env → ℤ := fun s => match cases[leafOf sh body s]? with
      | some cs => cs.pot.eval s
      | none => 0
    have hV : ∀ s cs, cases[leafOf sh body s]? = some cs → V s = cs.pot.eval s := by
      intro s cs h; simp only [V, h]
    show Valid Φ (holds P ρ) (Cmd.while w (testHolds test) body.toCmd) (B.eval ρ)
        (holds (E ++ inv) ρ) ∧
      ∀ s t n, holds P ρ s → Exec Φ (Cmd.while w (testHolds test) body.toCmd) s t n →
        ∀ x, x ∉ writes fs body → t x = s x
    refine loopV_sound (V := V) (inv := inv) ρ hd ?_ ?_ ?_ hB ?_
    · intro s hP
      obtain ⟨cs, hcs, hen, -⟩ := hT s (hnil s)
      simp only [Nat.zero_add] at hcs hen
      exact ⟨entailsAll_sound hentInv hP, by rw [hV s cs hcs]; exact hen hP⟩
    · intro s hI ht
      obtain ⟨A, hA, hAs⟩ := testLins_sound ht ρ
      obtain ⟨cs, hcs, -, hr⟩ := hT s (hnil s)
      simp only [Nat.zero_add] at hcs hr
      rw [hV s cs hcs]; exact (hr hI ⟨A, hA, hAs⟩).1
    · intro s hI ht
      obtain ⟨A, hA, hAs⟩ := testLins_sound ht ρ
      obtain ⟨cs, hcs, -, hr⟩ := hT s (hnil s)
      simp only [Nat.zero_add] at hcs hr
      obtain ⟨-, hVal, hfr⟩ := hr hI ⟨A, hA, hAs⟩
      refine ⟨valid_conseq (fun u hu => hu) hVal le_rfl ?_, hfr⟩
      rintro t ⟨hIt, htr⟩
      refine ⟨hIt, ?_⟩
      obtain ⟨⟨p, hp, hpt⟩, -⟩ := hpsel ρ t (hnil t)
      have hlt : leafOf sh body t < cases.length := by
        have := (List.getElem?_eq_some_iff.mp hp).1; omega
      have hcs' : cases[leafOf sh body t]? = some cases[leafOf sh body t] :=
        List.getElem?_eq_getElem hlt
      rw [hV t _ hcs', hV s cs hcs]
      exact htr _ p _ hp hcs' hpt
    · intro t hI hf
      obtain ⟨N, hN, hNs⟩ := failNegs_sound hf ρ
      have hE := factsOk_sound hexit (List.mem_map_of_mem hN)
        ((holds_append _ _ _ _).mpr ⟨hNs, hI⟩)
      exact (holds_append _ _ _ _).mpr ⟨hE, hI⟩
  | weaken P' preCerts B' Q' postCerts c ih' =>
    have ih := ih'.1
    refine ⟨?_, ?_⟩
    on_goal 2 => exact weaken_cases_sound ih'.1
    intro P Q B h ρ
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hpre, hc⟩, hB⟩, hpost⟩ := h
    have H := ih _ _ _ hc ρ
    exact ⟨valid_conseq (fun s hs => entailsAll_sound hpre hs) H.1 (SB.le_eval hB ρ)
      (fun t ht => entailsAll_sound hpost ht),
      fun s t n hP he x hx => H.2 s t n (entailsAll_sound hpre hP) he x hx⟩
  | dead cert c _ =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check] at h
    have hF : ∀ s, holds P ρ s → False := by
      intro s hs
      have := entails1_sound h hs
      simp [Lin.eval, dot] at this
    exact ⟨valid_conseq (P := fun _ => False) hF (valid_unreachable _ _ _) (le_refl _)
      (fun _ hq => hq), fun s _ _ hs => (hF s hs).elim⟩
  | call w f inst preCerts ubs ubCerts =>
    refine ⟨?_, ?_⟩
    on_goal 2 =>
      unfold CasesSound; intro X sh idx path h
      cases sh <;> simp [checkCases] at h
    intro P Q B h ρ
    simp only [check] at h
    cases hF : fs[f]? with
    | none => simp [hF] at h
    | some F =>
      simp only [hF, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hpre, hlen⟩, hlen'⟩, hubq⟩, hqidx⟩, hub⟩, hB⟩, rfl⟩ := h
      obtain ⟨hV, hfr⟩ := hfs f F hF
      have pre_at : ∀ s, holds P ρ s → holds F.pre (instEnv inst s) s := by
        intro s hs e he
        have := entailsAll_sound hpre hs (e.inst inst) (List.mem_map_of_mem he)
        rwa [Lin.inst_eval] at this
      have bound_at : ∀ s, holds P ρ s → w + F.bound.eval (instEnv inst s) ≤ B.eval ρ := by
        intro s hs
        have hu := entailsAll_sound hub hs
        have hc := SB.comb_ge F.bound.co ubs ρ (instEnv inst s) hlen (fun i hi =>
          ubGoals_sound hu i (by omega) (by omega))
        have hq := SB.qcomb_ge F.bound.q ubs ρ (instEnv inst s) hubq
          (fun i hi => ubGoals_sound hu i hi (by omega)) hqidx
        have := SB.le_eval hB ρ
        simp only [callBound, SB.eval_add, SB.eval_const] at this
        have e : F.bound.eval (instEnv inst s) =
            F.bound.c + dotN F.bound.co (instEnv inst s) + dotQ F.bound.q (instEnv inst s) := rfl
        omega
      refine ⟨?_, ?_⟩
      · intro s hs
        have Hc := valid_call (w := w) (hV (instEnv inst s))
        refine ⟨fun n hn => le_trans ((Hc s (pre_at s hs)).1 n hn) (bound_at s hs),
          fun t n he => ?_⟩
        cases he with
        | call e => exact holds_frameOf hs (hfr _ s t _ (pre_at s hs) e)
      · intro s t n hs he x hx
        simp only [writes, hF] at hx
        cases he with
        | call e => exact hfr _ s t _ (pre_at s hs) e x hx

/-- **Soundness of the checker.** If every function that calls may refer to meets its
    specification (`hfs`), a certificate accepted by `check` proves its triple: for
    every valuation `ρ` of the logical variables, from every state satisfying `P`, every
    execution prefix of the program costs at most `B` (evaluated at `ρ`), every
    terminating execution ends in `Q`, and modifies only the variables `writes`. -/
theorem check_sound (fs : List FunCert) (Φ : ℕ → Cmd ℕ Env)
    (hfs : ∀ f F, fs[f]? = some F → FunSpec Φ f F) (c : ACmd) :
    ∀ (P Q : List Lin) (B : SB), check fs P c B Q = true → ∀ ρ,
      Valid Φ (holds P ρ) c.toCmd (B.eval ρ) (holds Q ρ) ∧
      ∀ s t n, holds P ρ s → Exec Φ c.toCmd s t n → ∀ x, x ∉ writes fs c → t x = s x :=
  (check_sound_cases fs Φ hfs c).1

/-- **What an accepted certificate guarantees.** Every execution of the program from a
    state satisfying the precondition, terminated or not, costs at most `B`. -/
theorem certified_cost_le {P Q : List Lin} {c : ACmd} {B : SB}
    (h : check [] P c B Q = true) (Φ : ℕ → Cmd ℕ Env)
    {ρ s : Env} (hP : holds P ρ s) {n : ℕ} (hp : Pre Φ c.toCmd s n) : n ≤ B.eval ρ :=
  ((check_sound [] Φ (fun f F h => by simp at h) c P Q B h ρ).1 s hP).1 n hp

/-- **Soundness of a program certificate.** Let `Φ` run each function with a body as that
    body, and let every contract (function without a body) meet its specification. If
    `checkProgram fs` holds, every function meets its specification: its cost is bounded
    by its symbolic bound, for every call that satisfies its precondition. -/
theorem program_sound (fs : List FunCert) (h : checkProgram fs = true) (Φ : ℕ → Cmd ℕ Env)
    (hbody : ∀ i F b, fs[i]? = some F → F.body = some b → Φ i = b.toCmd)
    (hcontract : ∀ i F, fs[i]? = some F → F.body = none → FunSpec Φ i F) :
    ∀ i F, fs[i]? = some F → FunSpec Φ i F := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro F hF
    cases hb : F.body with
    | none => exact hcontract i F hF hb
    | some b =>
      have hi : i < fs.length := by
        rcases Nat.lt_or_ge i fs.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hF; cases hF
      have hc : checkFun (fs.take i) F = true := by
        simp only [checkProgram, List.all_eq_true, List.mem_range] at h
        have := h i hi
        rwa [hF] at this
      simp only [checkFun, hb, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
      obtain ⟨hchk, hmods⟩ := hc
      have hfs : ∀ f G, (fs.take i)[f]? = some G → FunSpec Φ f G := by
        intro f G hG
        have hf : f < i := by
          rcases Nat.lt_or_ge f i with h' | h'
          · exact h'
          · rw [List.getElem?_take, ite_eq_right (Nat.not_lt.mpr h')] at hG; cases hG
        rw [List.getElem?_take, ite_eq_left hf] at hG
        exact ih f hf G hG
      have H := check_sound (fs.take i) Φ hfs b F.pre F.post F.bound hchk
      unfold FunSpec
      rw [hbody i F b hF hb]
      exact ⟨fun ρ => (H ρ).1, fun ρ s t n hs he x hx =>
        (H ρ).2 s t n hs he x (fun hw => hx (by simpa using hmods x hw))⟩

/-! ### An example logarithmic loop -/

/-- `while (n >= 1) n := 0` read as a logarithmic loop: `n ≤ 1000` on entry, base 2, so
    at most `⌊log₂ 1000⌋ + 1 = 10` iterations, bound `10·(1 + 1) + 1 = 21`. The body proves
    `2·n ≤ γ₀` after it from `n ≤ γ₀`, `n ≥ 1` before it. -/
def logCert : ACmd :=
  .whileLog 1 [⟨[-1], 1⟩] [] ⟨[1], 0⟩ 2 1000 0 (1, [1]) (SB.const 1)
    (.weaken [⟨[0], [-1], 1⟩, ⟨[0], [], 0⟩] [(1, [1, 1]), (1, [0, 0])] (SB.const 1)
      [⟨[], [-1], 1⟩, ⟨[1], [], 0⟩] [(1, [1, 2])]
      (.assign 1 0 ⟨[], 0⟩))

theorem logCert_checks :
    check [] [⟨[1], [], -1000⟩] logCert (SB.const 21) [⟨[1], [], 0⟩] = true := by decide

/-- With the bound 20, one less than `10·2 + 1`, the certificate is rejected. -/
theorem logCert_rejected :
    check [] [⟨[1], [], -1000⟩] logCert (SB.const 20) [⟨[1], [], 0⟩] = false := by decide

/-- A base of 1 is rejected (no division). -/
theorem logCert_base1_rejected :
    check [] [⟨[1], [], -1000⟩]
      (.whileLog 1 [⟨[-1], 1⟩] [] ⟨[1], 0⟩ 1 1000 0 (1, [1]) (SB.const 1) (.assign 1 0 ⟨[], 0⟩))
      (SB.const 100000) [⟨[1], [], 0⟩] = false := by decide

/-- What the accepted certificate gives, for every procedure environment. -/
theorem logCert_cost (Φ : ℕ → Cmd ℕ Env) {s : Env} (hs : s 0 ≤ 1000) {n : ℕ}
    (hp : Pre Φ logCert.toCmd s n) : n ≤ 21 := by
  have := certified_cost_le logCert_checks Φ (ρ := fun _ => 0) (s := s) (by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp [Lin.eval, dot]
    omega) hp
  simpa [SB.eval, SB.const, dotN] using this

/-- `while (len ≤ 100) len := 2·len` from `len ≥ 1`: a growing potential, base 2, at most
    `⌊log₂ 100⌋ + 1 = 7` iterations (from `len = 1`: 1, 2, …, 64), bound `7·2 + 1 = 15`. -/
def growCert : ACmd :=
  .whileGrow 1 [⟨[1], -100⟩] [] ⟨[1], 0⟩ 2 100 0 (1, [1]) (SB.const 1)
    (.weaken [⟨[-2], [2], 0⟩] [(1, [2, 0, 0])] (SB.const 1) [⟨[-1], [2], 0⟩] [(1, [1])]
      (.assign 1 0 ⟨[2], 0⟩))

theorem growCert_checks :
    check [] [⟨[-1], [], 1⟩] growCert (SB.const 15) [⟨[-1], [], 101⟩] = true := by decide

/-- One less than the bound is rejected. -/
theorem growCert_rejected :
    check [] [⟨[-1], [], 1⟩] growCert (SB.const 14) [⟨[-1], [], 101⟩] = false := by decide

/-- Without `len ≥ 1` on entry (`len` could be 0 and never grow), it is rejected. -/
theorem growCert_needs_entry :
    check [] [] growCert (SB.const 15) [⟨[-1], [], 101⟩] = false := by decide

theorem growCert_cost (Φ : ℕ → Cmd ℕ Env) {s : Env} (hs : 1 ≤ s 0) {n : ℕ}
    (hp : Pre Φ growCert.toCmd s n) : n ≤ 15 := by
  have := certified_cost_le growCert_checks Φ (ρ := fun _ => 0) (s := s) (by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp [Lin.eval, dot]
    omega) hp
  simpa [SB.eval, SB.const, dotN] using this

/-! ### An example certificate -/

/-- Variables: `x₀ = i`, `x₁ = n`. The program is `while (i < n) i := i + 1`, with unit
    weights; the guard `i < n` is `i - n + 1 ≤ 0`. Certificate: no invariant, potential
    `n - i` decreasing by `1`, at most `10` on entry. -/
def countCert : ACmd :=
  .weaken [⟨[-1, 1], [], -10⟩] [(1, [0, 1, 1])] (SB.const 21) [⟨[-1, 1], [], 0⟩] [(1, [1])]
    (.while 1 ⟨[1, -1], 1⟩ [] ⟨[-1, 1], 0⟩ 1 10 [] 0 (1, [1]) (SB.const 1)
      (.weaken [⟨[-1, 1], [-1], 0⟩] [(1, [1, 0])] (SB.const 1) [⟨[-1, 1], [-1], 1⟩] [(1, [1])]
        (.assign 1 0 ⟨[1], 1⟩)))

/-- Integer rounding (one Chvátal–Gomory step): from `1 - 2y ≤ 0`, the multipliers `μ = 2`,
    `λ = 1` leave the constant `1 ≤ μ - 1`, so the checker accepts `1 - y ≤ 0` (`y ≥ 1`). -/
theorem round_checks : entails1 [⟨[-2], [], 1⟩] ⟨[-1], [], 1⟩ (2, [1]) = true := by decide

/-- …but not `2 - y ≤ 0` (`y ≥ 2`), which `y = 1` falsifies: the constant would be `3 > μ - 1`. -/
theorem round_too_far_rejected : entails1 [⟨[-2], [], 1⟩] ⟨[-1], [], 2⟩ (2, [1]) = false := by decide

/-- Precondition `i ≤ 0`, `-i ≤ 0`, `n - 10 ≤ 0`; postcondition `n - i ≤ 0`. -/
theorem countCert_checks :
    check [] [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, 1], [], -10⟩] countCert (SB.const 21)
      [⟨[-1, 1], [], 0⟩] = true := by
  decide

/-- Hence the loop costs at most `21` from `i = 0`, `n ≤ 10`, by the checker alone. -/
theorem countCert_cost (s : Env) (h0 : s 0 = 0) (h1 : s 1 ≤ 10) (n : ℕ)
    (hp : Pre (fun _ => Cmd.skip) countCert.toCmd s n) : n ≤ 21 := by
  have := certified_cost_le countCert_checks (fun _ => Cmd.skip) (ρ := fun _ => 0) ?_ hp
  · simpa using this
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [Lin.eval, dot] <;> omega

/-! ### An assumption -/

/-- `x := ?; assume (x ≤ 10)`: afterwards `x ≤ 10` (on the executions that the assumption
    lets through). -/
theorem assumeCert_checks :
    check [] [] (.seq (.havoc 1 0) [] (SB.const 1) (SB.const 0) (.assume 0 [⟨[1], -10⟩]))
      (SB.const 1) [⟨[1], [], -10⟩] = true := by decide

/-- Without the assumption the same postcondition is refused. -/
theorem assumeCert_needed :
    check [] [] (.seq (.havoc 1 0) [] (SB.const 1) (SB.const 0) .skip)
      (SB.const 1) [⟨[1], [], -10⟩] = false := by decide

/-- The assumption blocks the other executions: every execution of `x := ?; assume (x ≤ 10)`
    ends with `x ≤ 10`. -/
theorem assumeCert_exec (s t : Env) (n : ℕ)
    (he : Exec (fun _ => Cmd.skip)
      (ACmd.seq (.havoc 1 0) [] (SB.const 1) (SB.const 0) (.assume 0 [⟨[1], -10⟩])).toCmd s t n) :
    t 0 ≤ 10 := by
  have := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ assumeCert_checks
    (fun _ => 0)).1 s (by simp [holds])).2 t n he
  simp [holds, Lin.eval, dot] at this
  omega

/-! ### A loop test with a disequality -/

/-- The certificate of `while (x ≠ 0) x := x - 1` (`x₀ = x`) with the invariant `inv`:
    potential `x`, at most `10` iterations from `x ≤ 10`. With `inv = [-x ≤ 0]` the test
    gives `x ≥ 1` in the body (`neLin`), where `x` decreases by `1`. -/
def neCertAt (inv : List Lin) (sgn : ℕ × List ℕ) : ACmd :=
  let pot : PExp := ⟨[1], 0⟩
  let post : List Lin := ghost pot 0 1 :: inv
  .whileNe 1 ⟨[1], 0⟩ [] inv pot 1 10 [] 0 sgn (1, [1, 0]) (SB.const 1)
    (.weaken (post.map (fun l => l.subst 0 ⟨[1], -1⟩)) [(1, [1, 0, 0]), (1, [0, 1, 0])]
      (SB.const 1) post [(1, [1, 0]), (1, [0, 1])] (.assign 1 0 ⟨[1], -1⟩))

/-- From `x ≤ 10` and `x ≥ 0`, the loop costs at most `21` and ends with `x ≤ 0`. -/
theorem neCert_checks :
    check [] [⟨[1], [], -10⟩, ⟨[-1], [], 0⟩] (neCertAt [⟨[-1], [], 0⟩] (1, [1])) (SB.const 21)
      [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩] = true := by
  decide

/-- Without `x ≥ 0` in the invariant (no sign of `x`: from `x = -1` the loop does not end)
    the same loop is refused. -/
theorem neCert_unsigned_rejected :
    check [] [⟨[1], [], -10⟩] (neCertAt [] (1, [])) (SB.const 21) [⟨[1], [], 0⟩] = false := by
  decide

/-- `x ≤ -1` after the loop is refused. -/
theorem neCert_exit_rejected :
    check [] [⟨[1], [], -10⟩, ⟨[-1], [], 0⟩] (neCertAt [⟨[-1], [], 0⟩] (1, [1])) (SB.const 21)
      [⟨[1], [], 1⟩, ⟨[-1], [], 0⟩] = false := by
  decide

/-- Every execution from `0 ≤ x ≤ 10` ends with `x = 0`. -/
theorem neCert_exec (s t : Env) (n : ℕ) (h1 : s 0 ≤ 10) (h0 : 0 ≤ s 0)
    (he : Exec (fun _ => Cmd.skip) (neCertAt [⟨[-1], [], 0⟩] (1, [1])).toCmd s t n) :
    t 0 = 0 := by
  have := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ neCert_checks
    (fun _ => 0)).1 s (by simp [holds, Lin.eval, dot]; omega)).2 t n he
  simp [holds, Lin.eval, dot] at this
  omega

/-- Every execution prefix from `0 ≤ x ≤ 10` costs at most `21`. -/
theorem neCert_cost (s : Env) (n : ℕ) (h1 : s 0 ≤ 10) (h0 : 0 ≤ s 0)
    (hp : Pre (fun _ => Cmd.skip) (neCertAt [⟨[-1], [], 0⟩] (1, [1])).toCmd s n) : n ≤ 21 := by
  have := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ neCert_checks
    (fun _ => 0)).1 s (by simp [holds, Lin.eval, dot]; omega)).1 n hp
  simpa using this

/-! ### A disequality whose sign changes: subtractive gcd -/

/-- The certificate of `while (x ≠ y) { if (x > y) x := x - y else y := y - x }`
    (variables `x₀ = x`, `x₁ = y`) under `x ≥ 1`, `y ≥ 1`: the sign of `x - y` changes from
    one iteration to the next, so the loop is a `whileNeD` whose bodies `pos`, `neg` are
    checked given `x - y ≥ 1` and `x - y ≤ -1`; potential `x + y`, entry bound `20`. -/
def gcdCertOf (pos neg : ACmd) : ACmd :=
  .whileNeD 1 ⟨[1, -1], 0⟩ [] [⟨[-1], [], 1⟩, ⟨[0, -1], [], 1⟩] ⟨[1, 1], 0⟩ 1 20 [] 0
    (1, [0, 1, 1]) (1, [0, 1, 1]) (SB.const 1) pos neg

/-- After an iteration: `x + y + 1 ≤ γ₀`, `x ≥ 1`, `y ≥ 1`. -/
def gcdPost : List Lin := ghost ⟨[1, 1], 0⟩ 0 1 :: [⟨[-1], [], 1⟩, ⟨[0, -1], [], 1⟩]

/-- `x := x - y`, given `x - y ≥ 1` (premises: ghost, `1 - x + y ≤ 0`, `x ≥ 1`, `y ≥ 1`). -/
def gcdPos : ACmd :=
  .weaken (gcdPost.map (fun l => l.subst 0 ⟨[1, -1], 0⟩))
    [(1, [1, 0, 0, 1]), (1, [0, 1, 0, 0]), (1, [0, 0, 0, 1])] (SB.const 1) gcdPost
    [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (.assign 1 0 ⟨[1, -1], 0⟩)

/-- `y := y - x`, given `x - y ≤ -1`. -/
def gcdNeg : ACmd :=
  .weaken (gcdPost.map (fun l => l.subst 1 ⟨[-1, 1], 0⟩))
    [(1, [1, 0, 1, 0]), (1, [0, 0, 1, 0]), (1, [0, 1, 0, 0])] (SB.const 1) gcdPost
    [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (.assign 1 1 ⟨[-1, 1], 0⟩)

/-- The precondition `x + y ≤ 20`, `x ≥ 1`, `y ≥ 1`. -/
def gcdPre : List Lin := entryLin ⟨[1, 1], 0⟩ 20 [] :: [⟨[-1], [], 1⟩, ⟨[0, -1], [], 1⟩]

/-- At most `20` iterations of cost `2`, and the last test: `41`. -/
theorem gcdCert_checks :
    check [] gcdPre (gcdCertOf gcdPos gcdNeg) (SB.const 41) [⟨[-1], [], 1⟩, ⟨[0, -1], [], 1⟩] = true := by
  decide

/-- The bound `40` is refused. -/
theorem gcdCert_40_rejected :
    check [] gcdPre (gcdCertOf gcdPos gcdNeg) (SB.const 40) [⟨[-1], [], 1⟩, ⟨[0, -1], [], 1⟩] = false := by
  decide

/-- The two bodies exchanged (each checked under the other sign) are refused. -/
theorem gcdCert_swapped_rejected :
    check [] gcdPre (gcdCertOf gcdNeg gcdPos) (SB.const 41) [⟨[-1], [], 1⟩, ⟨[0, -1], [], 1⟩] = false := by
  decide

/-- Every execution from `x, y ≥ 1` with `x + y ≤ 20` ends with `x, y ≥ 1`, and every
    execution prefix costs at most `41`. -/
theorem gcdCert_sound (s : Env) (h0 : 1 ≤ s 0) (h1 : 1 ≤ s 1) (h : s 0 + s 1 ≤ 20) :
    (∀ t n, Exec (fun _ => Cmd.skip) (gcdCertOf gcdPos gcdNeg).toCmd s t n → 1 ≤ t 0 ∧ 1 ≤ t 1) ∧
    (∀ n, Pre (fun _ => Cmd.skip) (gcdCertOf gcdPos gcdNeg).toCmd s n → n ≤ 41) := by
  have H := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ gcdCert_checks
    (fun _ => 0)).1 s (by simp [gcdPre, entryLin, holds, Lin.eval, dot, vsmul]; omega))
  refine ⟨fun t n he => ?_, fun n hp => by simpa using H.1 n hp⟩
  have := H.2 t n he
  simp [holds, Lin.eval, dot] at this
  omega

/-! ### A loop test with a disjunction -/

/-- The certificate of `while (x ≥ 0 ∨ y ≥ 0) { if (x ≥ 0) x := x - 1 else y := y - 1 }`
    (variables `x₀ = x`, `x₁ = y`) with the invariant `x ≥ -1`, `y ≥ -1`: a `whileOr` whose
    bodies are checked given `x ≥ 0` and given `y ≥ 0`; potential `x + y + 2`, at least `1`
    under each alternative, entry bound `22` (from `x ≤ 10`, `y ≤ 10`). -/
def orCertOf (inv : List Lin) (c₂ : ℕ × List ℕ) : ACmd :=
  let pot : PExp := ⟨[1, 1], 2⟩
  let post : List Lin := ghost pot 0 1 :: inv
  .whileOr 1 [⟨[-1], 0⟩] [⟨[0, -1], 0⟩] inv pot 1 22 [] 0 (1, [1, 0, 1]) c₂ (SB.const 1)
    (.weaken (post.map (fun l => l.subst 0 ⟨[1], -1⟩)) [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]),
        (1, [0, 0, 0, 1])] (SB.const 1) post [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])]
      (.assign 1 0 ⟨[1], -1⟩))
    (.weaken (post.map (fun l => l.subst 1 ⟨[0, 1], -1⟩)) [(1, [1, 0, 0, 0]), (1, [0, 0, 1, 0]),
        (1, [0, 1, 0, 0])] (SB.const 1) post [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])]
      (.assign 1 1 ⟨[0, 1], -1⟩))

/-- The invariant `x ≥ -1`, `y ≥ -1`. -/
def orInv : List Lin := [⟨[-1], [], -1⟩, ⟨[0, -1], [], -1⟩]

/-- From `x + y + 2 ≤ 22` and the invariant, the loop costs at most `22 (1 + 1) + 1 = 45`. -/
theorem orCert_checks :
    check [] (entryLin ⟨[1, 1], 2⟩ 22 [] :: orInv) (orCertOf orInv (1, [1, 1, 0])) (SB.const 45)
      orInv = true := by
  decide

/-- The bound `44` is refused. -/
theorem orCert_44_rejected :
    check [] (entryLin ⟨[1, 1], 2⟩ 22 [] :: orInv) (orCertOf orInv (1, [1, 1, 0])) (SB.const 44)
      orInv = false := by
  decide

/-- Without `x ≥ -1` in the invariant the potential is not positive under the second
    alternative (`y ≥ 0` alone allows `x + y + 2 ≤ 0`), and the loop is refused. -/
theorem orCert_unpositive_rejected :
    check [] (entryLin ⟨[1, 1], 2⟩ 22 [] :: [⟨[0, -1], [], -1⟩])
      (orCertOf [⟨[0, -1], [], -1⟩] (1, [1, 0])) (SB.const 45) [⟨[0, -1], [], -1⟩] = false := by
  decide

/-- Every execution from `-1 ≤ x, y ≤ 10` ends with `x ≥ -1`, `y ≥ -1`, and every execution
    prefix costs at most `45`. -/
theorem orCert_sound (s : Env) (hx : -1 ≤ s 0) (hy : -1 ≤ s 1) (h : s 0 + s 1 ≤ 20) :
    (∀ t n, Exec (fun _ => Cmd.skip) (orCertOf orInv (1, [1, 1, 0])).toCmd s t n →
      -1 ≤ t 0 ∧ -1 ≤ t 1) ∧
    (∀ n, Pre (fun _ => Cmd.skip) (orCertOf orInv (1, [1, 1, 0])).toCmd s n → n ≤ 45) := by
  have H := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ orCert_checks
    (fun _ => 0)).1 s (by simp [orInv, entryLin, holds, Lin.eval, dot, vsmul]; omega))
  refine ⟨fun t n he => ?_, fun n hp => by simpa using H.1 n hp⟩
  have := H.2 t n he
  simp [orInv, holds, Lin.eval, dot] at this
  omega

/-! ### A loop with a potential per case -/

/-- The invariant `M ≥ 1` of `caseCertOf` (variables `x₀ = x`, `x₁ = M`). -/
def caseInv : List Lin := [⟨[0, -1], [], 1⟩]

/-- The potential `M + 1` of the case `x > M`. -/
def casePotF : PExp := ⟨[0, 1], 1⟩

/-- The certificate of `while (x ≠ M) { if (x ≤ M) x := x + 1 else x := 0 }` (variables
    `x₀ = x`, `x₁ = M`; Fig. 8b of Cook, See and Zuleger, TACAS 2013) with the invariant
    `M ≥ 1`: a `whileCase` on `x - M ≤ 0`, with the potential `M - x` where `x ≤ M` and `potF`
    (`M + 1` for `casePotF`) where `x > M`. The disequality is `x - M ≤ -1` in the first
    case and `x - M ≥ 1` in the second. From the first case the loop stays in it (the
    transition to the second is impossible); from the second, `x := 0` leads to the first
    (the transition to the second again is impossible), with `M - 0 ≤ (M + 1) - 1`. On entry
    the case `st` and the bound `k` of its potential. -/
def caseCertOf (st : Bool) (k : ℤ) (potF : PExp) : ACmd :=
  let a : PExp := ⟨[1, -1], 0⟩
  let potT : PExp := ⟨[-1, 1], 0⟩
  let QT : List Lin := [ghost potT 0 1, ⟨[1, -1], [], 0⟩, ⟨[0, -1], [], 1⟩]
  let QF : List Lin := [ghost potF 0 0, ⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, -1], [], 1⟩]
  .whileCase 1 (some a) [] a caseInv potT potF 1 k [] 0 st false true (1, [1, 0]) (1, [1, 0])
    (1, [0, 1, 0]) (1, [0, 0, 1]) QT QF [(1, [0, 0, 1])] [(1, [0, 0, 0, 1])]
    (1, [0, 1, 0, 0]) (1, [1, 0, 1, 0]) (1, [0, 1, 0, 1, 0]) (1, [1, 0, 1, 0, 1]) (SB.const 1)
    (.weaken (QT.map (fun l => l.subst 0 ⟨[1], 1⟩))
      [(1, [1, 0, 0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1])] (SB.const 1) QT
      [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (.assign 1 0 ⟨[1], 1⟩))
    (.weaken (QF.map (fun l => l.subst 0 ⟨[], 0⟩))
      [(1, [1, 0, 0, 0]), (1, []), (1, []), (1, [0, 0, 0, 1])] (SB.const 1) QF
      [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1])]
      (.assign 1 0 ⟨[], 0⟩))

/-- The precondition: the potential of the case `st` at most `k`, the case, the invariant. -/
def casePre (st : Bool) (k : ℤ) (potF : PExp) : List Lin :=
  entryLin (if st then ⟨[-1, 1], 0⟩ else potF) k [] ::
    (if st then (⟨[1, -1], 0⟩ : PExp).toLin else (⟨[1, -1], 0⟩ : PExp).negLin) :: caseInv

/-- From `x ≤ M` with `M - x ≤ 20`: at most `20` iterations, `20 (1 + 1) + 1 = 41`. -/
theorem caseCert_checks :
    check [] (casePre true 20 casePotF) (caseCertOf true 20 casePotF) (SB.const 41) caseInv = true := by
  decide

/-- From `x > M` with `M + 1 ≤ 11`: one reset and at most `M` steps, `11 (1 + 1) + 1 = 23`. -/
theorem caseCert_reset_checks :
    check [] (casePre false 11 casePotF) (caseCertOf false 11 casePotF) (SB.const 23) caseInv = true := by
  decide

/-- The bound `40` is refused. -/
theorem caseCert_40_rejected :
    check [] (casePre true 20 casePotF) (caseCertOf true 20 casePotF) (SB.const 40) caseInv = false := by
  decide

/-- With the potential `M` where `x > M`, the reset does not lower the potential
    (`M - 0 > M - 1`), and the loop is refused. -/
theorem caseCert_potF_rejected :
    check [] (casePre false 11 ⟨[0, 1], 0⟩) (caseCertOf false 11 ⟨[0, 1], 0⟩) (SB.const 23)
      caseInv = false := by
  decide

/-- Every execution from `1 ≤ M ≤ 10` and `x > M` ends with `M ≥ 1`, and every execution
    prefix costs at most `23`. -/
theorem caseCert_sound (s : Env) (hM : 1 ≤ s 1) (hM' : s 1 ≤ 10) (hx : s 1 < s 0) :
    (∀ t n, Exec (fun _ => Cmd.skip) (caseCertOf false 11 casePotF).toCmd s t n → 1 ≤ t 1) ∧
    (∀ n, Pre (fun _ => Cmd.skip) (caseCertOf false 11 casePotF).toCmd s n → n ≤ 23) := by
  have H := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ caseCert_reset_checks
    (fun _ => 0)).1 s (by
      simp [casePre, caseInv, casePotF, entryLin, holds, Lin.eval, dot, vsmul, PExp.negLin]
      omega))
  refine ⟨fun t n he => ?_, fun n hp => by simpa using H.1 n hp⟩
  have := H.2 t n he
  simp [caseInv, holds, Lin.eval, dot] at this
  omega

/-! ### The same loop as a loop with cases (`whileP`) -/

/-- The certificate of `while (x ≠ M) { if (x ≤ M) x := x + 1 else x := 0 }` (variables
    `x₀ = x`, `x₁ = M`) as a loop with cases: the test `x - M ≠ 0`; the tree of tests is the
    inner test `x - M ≤ 0` of weight 0; the first case has the potential `M - x` and is given
    `x - M ≤ -1` by the test, the second the potential `potF` (`M + 1` for `casePotF`). After
    the loop, `x - M ≤ 0` (the test failed: `x = M`). From `x ≤ M` with `M - x ≤ k`. -/
def pcaseCertOf (k : ℤ) (potF : PExp) : ACmd :=
  let a : PExp := ⟨[1, -1], 0⟩
  let potT : PExp := ⟨[-1, 1], 0⟩
  let QT : List Lin := [ghost potT 0 1, a.toLin, ⟨[0, -1], [], 1⟩]
  let QF : List Lin := [ghost potF 0 0, ⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, -1], [], 1⟩]
  let cT : PCase := ⟨potT, [neNegLin a], [[(1, [1, 1, 0]), (1, [1, 0, 0])]], (1, [1, 0, 0]),
    (1, [0, 1, 0, 0]), [(1, [0, 1, 0, 0]), (1, [1, 0, 1, 0])]⟩
  let cF : PCase := ⟨potF, [], [], (1, [0, 1]), (1, [1, 0, 1, 0]),
    [(1, [0, 1, 0, 1, 0]), (1, [1, 0, 1, 0, 1])]⟩
  .whileP 1 [[.ne a]] caseInv [cT, cF] 1 k [] 0 [(1, [0, 0, 1])] [a.toLin] [[(1, [1, 0, 0])]]
    (.split .leaf .leaf) (SB.const 1)
    (.ite 0 a (SB.const 0) (SB.const 0)
      (.weaken (QT.map (fun l => l.subst 0 ⟨[1], 1⟩))
        [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [0, 0, 0, 1])] (SB.const 1) QT
        [(1, [0, 0, 1])] (.assign 1 0 ⟨[1], 1⟩))
      (.weaken (QF.map (fun l => l.subst 0 ⟨[], 0⟩))
        [(1, [1, 0, 0]), (1, []), (1, []), (1, [0, 0, 1])] (SB.const 1) QF
        [(1, [0, 0, 0, 1])] (.assign 1 0 ⟨[], 0⟩)))

/-- The precondition: `M - x ≤ k`, `x ≤ M`, `M ≥ 1`. -/
def pcasePre (k : ℤ) : List Lin :=
  entryLin ⟨[-1, 1], 0⟩ k [] :: (⟨[1, -1], 0⟩ : PExp).toLin :: caseInv

/-- From `x ≤ M` with `M - x ≤ 20`: at most `20` iterations, `20 (1 + 1) + 1 = 41`. -/
theorem pcaseCert_checks :
    check [] (pcasePre 20) (pcaseCertOf 20 casePotF) (SB.const 41)
      ((⟨[1, -1], 0⟩ : PExp).toLin :: caseInv) = true := by
  decide

/-- The bound `40` is refused. -/
theorem pcaseCert_40_rejected :
    check [] (pcasePre 20) (pcaseCertOf 20 casePotF) (SB.const 40)
      ((⟨[1, -1], 0⟩ : PExp).toLin :: caseInv) = false := by
  decide

/-- With the potential `M` in the second case, the reset does not lower the potential, and
    the loop is refused. -/
theorem pcaseCert_potF_rejected :
    check [] (pcasePre 20) (pcaseCertOf 20 ⟨[0, 1], 0⟩) (SB.const 41)
      ((⟨[1, -1], 0⟩ : PExp).toLin :: caseInv) = false := by
  decide

/-- Every execution from `1 ≤ M` and `x ≤ M ≤ x + 20` ends with `x ≤ M` and `M ≥ 1`, and every
    execution prefix costs at most `41`. -/
theorem pcaseCert_sound (s : Env) (hM : 1 ≤ s 1) (hx : s 0 ≤ s 1) (hk : s 1 ≤ s 0 + 20) :
    (∀ t n, Exec (fun _ => Cmd.skip) (pcaseCertOf 20 casePotF).toCmd s t n →
      t 0 ≤ t 1 ∧ 1 ≤ t 1) ∧
    (∀ n, Pre (fun _ => Cmd.skip) (pcaseCertOf 20 casePotF).toCmd s n → n ≤ 41) := by
  have H := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ pcaseCert_checks
    (fun _ => 0)).1 s (by
      simp [pcasePre, caseInv, entryLin, holds, Lin.eval, dot, vsmul, PExp.toLin, PExp.eval]
      omega))
  refine ⟨fun t n he => ?_, fun n hp => by simpa using H.1 n hp⟩
  have := H.2 t n he
  simp [caseInv, holds, Lin.eval, dot, PExp.toLin] at this
  omega

/-! ### A loop with a size fact -/

/-- The size fact `y ≤ 0` on entry, `y` growing by at most `h` per iteration. -/
def szY (h : ℤ) : Size := ⟨⟨[0, 1], 0⟩, h, [], 0⟩

/-- The certificate of `while (i ≤ 9) { i := i + 1; y := y + a }` (variables `x₀ = i`,
    `x₁ = y`) with the size fact `szY h`, to be checked against a postcondition `y ≤ e`:
    potential `10 - i`, at most `10` iterations, so `y ≤ 10·max(h, 0)` after the loop. -/
def szCertAt (a h : ℤ) : ACmd :=
  let pot : PExp := ⟨[-1], 10⟩
  let post : List Lin := [ghost pot 0 1, ghost ⟨[0, 1], 0⟩ 1 (-h)]
  let mid := post.map (fun l => l.subst 1 ⟨[0, 1], a⟩)
  let pre' := mid.map (fun l => l.subst 0 ⟨[1], 1⟩)
  .weaken [entryLin pot 10 [], szLin (szY h) 0] [(1, [0, 1]), (1, [0, 0, 1])] (SB.const 31)
    (szAfter [szY h] 10 ++ [PExp.negLin ⟨[1], -9⟩]) [(1, [1, 0])]
    (.whileSz 1 [⟨[1], -9⟩] [] pot 1 10 0 (1, [1]) [szY h] (SB.const 2)
      (.weaken pre' [(1, [1]), (1, [0, 1])] (SB.const 2) post [(1, [1]), (1, [0, 1])]
        (.seq (.assign 1 0 ⟨[1], 1⟩) mid (SB.const 1) (SB.const 1) (.assign 1 1 ⟨[0, 1], a⟩))))

/-- The precondition `i ≤ 0`, `-i ≤ 0`, `y ≤ 0`. -/
def szPre : List Lin := [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, 1], [], 0⟩]

/-- The postcondition `y ≤ e`. -/
def szPost (e : ℤ) : List Lin := [⟨[0, 1], [], -e⟩]

/-- Increments of `2` per iteration: `y ≤ 20` after the loop. -/
theorem szCert_checks : check [] szPre (szCertAt 2 2) (SB.const 31) (szPost 20) = true := by
  decide

/-- `y ≤ 19` is refused. -/
theorem szCert_19_rejected :
    check [] szPre (szCertAt 2 2) (SB.const 31) (szPost 19) = false := by
  decide

/-- A growth of `1` per iteration claimed for increments of `2` is refused. -/
theorem szCert_step_rejected :
    check [] szPre (szCertAt 2 1) (SB.const 31) (szPost 10) = false := by
  decide

/-- A variable that doubles (`y := 2y`) has no constant growth: refused for `h = 2`. -/
theorem szCert_double_rejected :
    check [] szPre
      (let pot : PExp := ⟨[-1], 10⟩
       let post : List Lin := [ghost pot 0 1, ghost ⟨[0, 1], 0⟩ 1 (-2)]
       let mid := post.map (fun l => l.subst 1 ⟨[0, 2], 0⟩)
       .weaken [entryLin pot 10 [], szLin (szY 2) 0] [(1, [0, 1]), (1, [0, 0, 1])] (SB.const 31)
         (szAfter [szY 2] 10 ++ [PExp.negLin ⟨[1], -9⟩]) [(1, [1, 0])]
         (.whileSz 1 [⟨[1], -9⟩] [] pot 1 10 0 (1, [1]) [szY 2] (SB.const 2)
           (.weaken (mid.map (fun l => l.subst 0 ⟨[1], 1⟩)) [(1, [1]), (1, [0, 1])]
             (SB.const 2) post [(1, [1]), (1, [0, 1])]
             (.seq (.assign 1 0 ⟨[1], 1⟩) mid (SB.const 1) (SB.const 1)
               (.assign 1 1 ⟨[0, 2], 0⟩)))))
      (SB.const 31) (szPost 20) = false := by
  decide

/-- Hence, by the checker alone, `y ≤ 20` after every terminating execution from
    `i = 0`, `y ≤ 0`. -/
theorem szCert_exit (s t : Env) (h0 : s 0 = 0) (h1 : s 1 ≤ 0) (n : ℕ)
    (he : Exec (fun _ => Cmd.skip) (szCertAt 2 2).toCmd s t n) : t 1 ≤ 20 := by
  have := ((check_sound [] (fun _ => Cmd.skip) (by simp) _ _ _ _ szCert_checks
    (fun _ => 0)).1 s ?_).2 t n he
  · simp [szPost, holds, Lin.eval, dot] at this
    omega
  intro e he
  simp only [szPre, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [Lin.eval, dot] <;> omega

/-! ### An amortised (triangular) loop nest -/

/-- The certificate the plugin emits for
    `for (i = 0; i < 4; i++) for (j = i; j < 4; j++) {}` (variables `x₂ = i`, `x₃ = j`),
    with the bound `b` claimed for the outer loop. The inner loop's entry bound is `γ₀`
    (the outer potential `4 - i`), so the outer body costs `5 + 4·γ₀` and the outer loop
    is bounded by `triOk`: `4·(2 + 5) + 4·(4·4 - 4·3/2) + 2 = 70`, where a body bound
    that ignores `i` gives `4·(2 + 5 + 4·4) + 2 = 94`. -/
def triCertAt (b : ℕ) : ACmd :=
  (.weaken [] [] (SB.const (b + 1)) [⟨[0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [],
  -4⟩] [] (.seq (.seq (.weaken [] [] (SB.const 0) [] [] (.havoc 0 2)) [] (SB.const 0) (SB.const 0)
  (.weaken [] [] (SB.const 0) [] [] (.havoc 0 3))) [] (SB.const 0) (SB.const (b + 1)) (.seq
  (.weaken [⟨[0, 0, 0], [], 0⟩, ⟨[0, 0, 0], [], 0⟩] [(1, []), (1, [])] (SB.const 1) [⟨[0, 0, 1],
  [], 0⟩, ⟨[0, 0, -1], [], 0⟩] [(1, [1, 0]), (1, [0, 1])] (.assign 1 2 ⟨[], 0⟩)) [⟨[0, 0, 1], [],
  0⟩, ⟨[0, 0, -1], [], 0⟩] (SB.const 1) (SB.const b) (.seq .skip [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, -1],
  [], 0⟩] (SB.const 0) (SB.const b) (.weaken [⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0,
  1], [], -4⟩] [(1, [0, 1]), (1, [0, 1]), (1, [1, 0])] (SB.const b) [⟨[0, 0, -1], [], 4⟩, ⟨[0, 0,
  -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩] [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (.while 2
  ⟨[0, 0, 1], -3⟩ [⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩] ⟨[0, 0, -1], 4⟩ 1 (4) [] 0 (1, [1, 0,
  0]) ⟨5, [4], []⟩ (.weaken [⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0,
  1], [], -4⟩] [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1])] ⟨5,
  [4], []⟩ [⟨[0, 0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [-1], 5⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, -1], [], 1⟩,
  ⟨[0, 0, 1], [], -5⟩, ⟨[0, 0, 1, -1], [], -1⟩, ⟨[0, 0, 0, 1], [], -4⟩] [(1, [0, 1, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0])] (.seq (.seq .skip [⟨[0, 0, -1],
  [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩] (SB.const 0) ⟨3, [4], []⟩
  (.seq (.weaken [⟨[0, 0, -1, 0], [-1], 4⟩, ⟨[0, 0, 1, 0], [], -3⟩, ⟨[0, 0, -1, 0], [], 0⟩, ⟨[0,
  0, 1, 0], [], -4⟩, ⟨[0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0], [], 0⟩] [(1, [1, 0, 0, 0]), (1, [0, 1,
  0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 0, 0]), (1, [0, 0, 0, 0])] (SB.const 1)
  [⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0,
  -1, 1], [], 0⟩, ⟨[0, 0, 1, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0]), (1,
  [0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 1])]
  (.assign 1 3 ⟨[0, 0, 1], 0⟩)) [⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩,
  ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 1, -1], [], 0⟩] (SB.const 1) ⟨2, [4], []⟩ (.seq
  .skip [⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩,
  ⟨[0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 1, -1], [], 0⟩] (SB.const 0) ⟨2, [4], []⟩ (.weaken [⟨[0, 0, 0, -1],
  [-1], 4⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩,
  ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], -4⟩] [(1, [1, 0, 0, 0, 0, 1]), (1, [1, 0, 0, 0, 0,
  0]), (1, [0, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0,
  0, 1]), (1, [0, 0, 0, 1, 1, 0])] ⟨2, [4], []⟩ [⟨[0, 0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0,
  0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1],
  [], -4⟩] [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]),
  (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0,
  0, 0, 0, 0, 1])] (.while 2 ⟨[0, 0, 0, 1], -3⟩ [⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0,
  0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], -4⟩] ⟨[0, 0, 0,
  -1], 4⟩ 1 (0) [1] 1 (1, [1, 0, 0, 0, 0, 0, 0]) (SB.const 2) (.weaken [⟨[0, 0, 0, -1], [0, -1],
  4⟩, ⟨[0, 0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩,
  ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], -4⟩] [(1, [1, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (SB.const 2) [⟨[0, 0, 0, -1], [0, -1], 5⟩, ⟨[0, 0, 0, 1],
  [], -4⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩,
  ⟨[0, 0, 1, -1], [], 1⟩, ⟨[0, 0, 0, 1], [], -5⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0])] (.seq (.seq .skip [⟨[0,
  0, 0, -1], [0, -1], 4⟩, ⟨[0, 0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0,
  0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], -4⟩] (SB.const
  0) (SB.const 0) .skip) [⟨[0, 0, 0, -1], [0, -1], 4⟩, ⟨[0, 0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [-1],
  4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0,
  0, 0, 1], [], -4⟩] (SB.const 0) (SB.const 2) (.weaken [⟨[0, 0, 0, -1], [0, -1], 4⟩, ⟨[0, 0, 0,
  1], [], -3⟩, ⟨[0, 0, -1, 0], [-1], 4⟩, ⟨[0, 0, 1, 0], [], -3⟩, ⟨[0, 0, -1, 0], [], 0⟩, ⟨[0, 0,
  1, 0], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], -4⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0,
  0, 0, 0, 0, 0, 0, 1])] (SB.const 2) [⟨[0, 0, 0, -1], [0, -1], 5⟩, ⟨[0, 0, 0, 1], [], -4⟩, ⟨[0,
  0, -1], [-1], 4⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1],
  [], 1⟩, ⟨[0, 0, 0, 1], [], -5⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1,
  [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])]
  (.assign 2 3 ⟨[0, 0, 0, 1], 1⟩))))))))) [⟨[0, 0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0,
  1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1],
  [], -4⟩] ⟨3, [4], []⟩ (SB.const 2) (.weaken [⟨[0, 0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [-1], 4⟩, ⟨[0, 0,
  1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 0, 1],
  [], -4⟩] [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]),
  (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0,
  0, 0, 0, 0, 1])] (SB.const 2) [⟨[0, 0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [-1], 5⟩, ⟨[0, 0, 1], [],
  -4⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [], -5⟩, ⟨[0, 0, 1, -1], [], -1⟩, ⟨[0, 0, 0, 1], [], -4⟩]
  [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0,
  0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0,
  1])] (.assign 2 2 ⟨[0, 0, 1], 1⟩))))))))))

set_option maxRecDepth 100000 in
theorem triCert_checks : check [] [] (triCertAt 70) (SB.const 71) [] = true := by decide

set_option maxRecDepth 100000 in
/-- The amortised bound is the least the checker accepts for this nest. -/
theorem triCert_69_rejected : check [] [] (triCertAt 69) (SB.const 70) [] = false := by decide

/-- Hence the nest costs at most `71` from any state, by the checker alone. -/
theorem triCert_cost (s : Env) (n : ℕ)
    (hp : Pre (fun _ => Cmd.skip) (triCertAt 70).toCmd s n) : n ≤ 71 := by
  have := certified_cost_le triCert_checks (fun _ => Cmd.skip) (ρ := fun _ => 0) (by simp [holds]) hp
  simpa using this

/-! ### An amortised loop nest with increasing cost (`whileUp`) -/

/-- The certificate the plugin emits for
    `for (i = 0; i < 4; i++) for (j = 0; j < i; j++) {}` (variables `x₂ = i`, `x₃ = j`),
    with the bound `b` claimed for the outer loop. In the outer body `γ₀ = 4 - (4 - i) = i`
    (what the outer potential has lost), the inner loop's entry bound; the outer body costs
    `5 + 4·γ₀` and the outer loop is bounded by `upOk`:
    `5·2 + 4·5 + 4·(4·4 - 4·5/2) = 54`, where the product bound is `4·(2 + 5 + 4·4) + 2 = 94`. -/
def upCertAt (b : ℕ) : ACmd :=
  (.weaken [] [] (SB.const (b + 1)) [⟨[0, 0, -1], [], 4⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [],
  -4⟩] [] (.seq (.weaken [⟨[0, 0, 0], [], 0⟩, ⟨[0, 0, 0], [], 0⟩] [(1, []), (1, [])] (SB.const 1)
  [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, -1], [], 0⟩] [(1, [1, 0]), (1, [0, 1])] (.assign 1 2 ⟨[], 0⟩))
  [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, -1], [], 0⟩] (SB.const 1) (SB.const b) (.seq .skip [⟨[0, 0, 1], [],
  0⟩, ⟨[0, 0, -1], [], 0⟩] (SB.const 0) (SB.const b) (.weaken [⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, -1],
  [], 0⟩, ⟨[0, 0, 1], [], -4⟩] [(1, [0, 1]), (1, [0, 1]), (1, [1, 0])] (SB.const b) [⟨[0, 0, -1],
  [], 4⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩] [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0,
  1])] (.whileUp 2 [⟨[0, 0, 1], -3⟩] [⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩] ⟨[0, 0, -1], 4⟩ 1
  (4) 0 (1, [1, 0, 0]) ⟨5, [4], []⟩ (.weaken [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1],
  [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩] [(1, [1, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0]),
  (1, [0, 0, 1, 0, 0]), (1, [0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 1])] ⟨5, [4], []⟩ [⟨[0, 0, 1, -1], [],
  -1⟩, ⟨[0, 0, 1], [-1], -1⟩, ⟨[0, 0, -1], [1], 1⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0,
  0, 1], [], -5⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 1⟩] [(1, [0, 0, 1, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0])] (.seq (.seq .skip [⟨[0, 0, 1],
  [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩]
  (SB.const 0) ⟨3, [4], []⟩ (.seq (.weaken [⟨[0, 0, 1, 0], [-1], 0⟩, ⟨[0, 0, -1, 0], [1], 0⟩, ⟨[0, 0,
  1, 0], [], -3⟩, ⟨[0, 0, -1, 0], [], 0⟩, ⟨[0, 0, 1, 0], [], -4⟩, ⟨[0, 0, 0, 0], [], 0⟩, ⟨[0, 0,
  0, 0], [], 0⟩] [(1, [1, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0]), (1, [0, 0, 1, 0, 0]), (1, [0, 0, 0,
  1, 0]), (1, [0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0])] (SB.const 1) [⟨[0, 0,
  1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [],
  -4⟩, ⟨[0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0,
  0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0,
  0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 1])] (.assign 1 3 ⟨[], 0⟩)) [⟨[0, 0, 1],
  [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩,
  ⟨[0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, -1], [], 0⟩] (SB.const 1) ⟨2, [4], []⟩ (.seq .skip [⟨[0, 0, 1],
  [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩,
  ⟨[0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, -1], [], 0⟩] (SB.const 0) ⟨2, [4], []⟩ (.weaken [⟨[0, 0, 1, -1],
  [-1], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩,
  ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0,
  1]), (1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0,
  0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 1, 0,
  1, 0])] ⟨2, [4], []⟩ [⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0,
  1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1],
  [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (.while 2 ⟨[0, 0, -1, 1], 1⟩
  [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0,
  1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩] ⟨[0, 0, 1, -1], 0⟩ 1 (0) [1] 1 (1,
  [1, 0, 0, 0, 0, 0, 0, 0]) (SB.const 2) (.weaken [⟨[0, 0, 1, -1], [0, -1], 0⟩, ⟨[0, 0, -1, 1],
  [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩,
  ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0,
  0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0,
  0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1])]
  (SB.const 2) [⟨[0, 0, 1, -1], [0, -1], 1⟩, ⟨[0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0,
  -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [],
  1⟩, ⟨[0, 0, -1, 1], [], -1⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 1, 0, 0,
  0, 0, 0, 0, 0])] (.seq (.seq .skip [⟨[0, 0, 1, -1], [0, -1], 0⟩, ⟨[0, 0, -1, 1], [], 1⟩, ⟨[0, 0,
  1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [],
  -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩] (SB.const 0) (SB.const 0) .skip) [⟨[0, 0,
  1, -1], [0, -1], 0⟩, ⟨[0, 0, -1, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0,
  1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1],
  [], 0⟩] (SB.const 0) (SB.const 2) (.weaken [⟨[0, 0, 1, -1], [0, -1], 0⟩, ⟨[0, 0, -1, 1], [], 1⟩,
  ⟨[0, 0, 1, 0], [-1], 0⟩, ⟨[0, 0, -1, 0], [1], 0⟩, ⟨[0, 0, 1, 0], [], -3⟩, ⟨[0, 0, -1, 0], [],
  0⟩, ⟨[0, 0, 1, 0], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩] [(1, [1, 0, 0, 0, 0,
  0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0,
  1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0,
  0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1])]
  (SB.const 2) [⟨[0, 0, 1, -1], [0, -1], 1⟩, ⟨[0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0,
  -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [],
  1⟩, ⟨[0, 0, -1, 1], [], -1⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0,
  0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1])] (.assign 2 3 ⟨[0, 0, 0, 1], 1⟩))))))))) [⟨[0,
  0, 1, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [], -3⟩, ⟨[0, 0, -1],
  [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩] ⟨3, [4], []⟩ (SB.const
  2) (.weaken [⟨[0, 0, 1, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 1], [],
  -3⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 0⟩]
  [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (SB.const 2) [⟨[0, 0, 1, -1], [], -1⟩,
  ⟨[0, 0, 1], [-1], -1⟩, ⟨[0, 0, -1], [1], 1⟩, ⟨[0, 0, 1], [], -4⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0,
  1], [], -5⟩, ⟨[0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1, 1], [], 1⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0,
  0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 1])] (.assign 2 2 ⟨[0, 0, 1], 1⟩)))))))))

set_option maxRecDepth 100000 in
theorem upCert_checks : check [] [] (upCertAt 54) (SB.const 55) [] = true := by decide

set_option maxRecDepth 100000 in
/-- The amortised bound is the least the checker accepts for this nest. -/
theorem upCert_53_rejected : check [] [] (upCertAt 53) (SB.const 54) [] = false := by decide

/-- Hence the nest costs at most `55` from any state, by the checker alone. -/
theorem upCert_cost (s : Env) (n : ℕ)
    (hp : Pre (fun _ => Cmd.skip) (upCertAt 54).toCmd s n) : n ≤ 55 := by
  have := certified_cost_le upCert_checks (fun _ => Cmd.skip) (ρ := fun _ => 0) (by simp [holds]) hp
  simpa using this

/-! ### A bound that is a product of parameters -/

/-- The precondition the plugin emits for `rect (n, m)`: `n = γ₀`, `m = γ₁` (and the
    logical variables for `-n`, `-m`, `n - m`, ...). -/
def prodPre : List Lin :=
  [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1],
  0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩,
  ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0,
  0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩]

/-- The plugin's certificate for `for (i = 0; i < n; i++) for (j = 0; j < m; j++) s++`,
    with the quadratic coefficient `a` claimed in the bound of the outer loop: the inner
    loop costs `2 + 6·max(0, γ₁)`, so the outer one, with the symbolic entry bound `γ₀`,
    costs `(w + Wb)·max(0, γ₀) + w` (`loopBoundOk`, third form). -/
def prodCertAt (a : ℕ) : ACmd :=
  (.weaken [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0,
  -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0,
  0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1,
  1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0,
  0, 1], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] ⟨5, [7], [(0, 0, 0), (a, 1, 0)]⟩ [⟨[0, 0,
  1, 0, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0,
  0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1],
  [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0,
  0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0,
  0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] [] (.seq (.havoc 1 1) [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0,
  -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1],
  0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1],
  0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1],
  [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩] (SB.const 1) ⟨4, [7], [(0, 0,
  0), (a, 1, 0)]⟩ (.seq (.seq (.weaken [⟨[0, 0, 1, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0], [1], 0⟩,
  ⟨[0, 0, 0, 1, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 0], [0, 0, -1], 0⟩,
  ⟨[0, 0, 1, 0, 0], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1, 0], [0, 0,
  0, 1], 0⟩, ⟨[0, 0, 1, -1, 0], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1, 0], [0, 0, 0, 0, 1], 0⟩, ⟨[0,
  0, -1, 1, 0], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0,
  0], [], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])] (SB.const 1) [⟨[0, 0, 1],
  [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0,
  -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0,
  1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩,
  ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0,
  1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (.assign 1 4 ⟨[], 0⟩)) [⟨[0, 0,
  1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0,
  0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0,
  1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩,
  ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0,
  1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] (SB.const 1) ⟨2, [7], [(0, 0, 0), (a, 1, 0)]⟩ (.seq .skip
  [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1],
  0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩,
  ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0,
  0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0,
  0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] (SB.const 0) ⟨2, [7], [(0, 0, 0), (a, 1, 0)]⟩
  (.weaken [⟨[0, 0, 1, 0, -1], [-1], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0,
  1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1],
  0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0,
  0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩,
  ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1]), (1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] ⟨2, [7],
  [(0, 0, 0), (a, 1, 0)]⟩ [⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩,
  ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1],
  [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1,
  -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0,
  -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1])] (.while 2 ⟨[0, 0, -1, 0, 1], 1⟩ [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1],
  [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩,
  ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0,
  -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0,
  1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨[0, 0, 1, 0, -1], 0⟩ 1 (0) [1] 6 (1,
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) ⟨5, [0, 6], []⟩ (.weaken [⟨[0, 0, 1, 0, -1], [0, 0,
  0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0,
  0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0,
  0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1],
  [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1],
  0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] ⟨5,
  [0, 6], []⟩ [⟨[0, 0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 1⟩, ⟨[0,
  0, -1, 0, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩,
  ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0,
  -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩,
  ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1],
  [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 1⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] [(1, [0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] (.seq (.seq .skip [⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1],
  0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0,
  -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩,
  ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0,
  -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0,
  1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] (SB.const 0) ⟨3, [0, 6], []⟩ (.seq
  (.weaken [⟨[0, 0, 1, 0, -1, 0], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1, 0], [], 1⟩, ⟨[0,
  0, 1, 0, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0, 0], [0, -1], 0⟩, ⟨[0,
  0, 0, -1, 0, 0], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 0, 0], [0, 0, -1], 0⟩, ⟨[0, 0, 1, 0, 0, 0], [0, 0,
  1], 0⟩, ⟨[0, 0, 0, -1, 0, 0], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1, 0, 0], [0, 0, 0, 1], 0⟩, ⟨[0, 0,
  1, -1, 0, 0], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1, 0,
  0], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1, 0],
  [], 0⟩, ⟨[0, 0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0, 0, 0], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
  (SB.const 1) [⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0,
  1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0,
  0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0,
  1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩,
  ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0,
  -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1])] (.assign 1 5 ⟨[], 0⟩)) [⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0,
  1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0,
  -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0,
  0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1,
  1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0,
  0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩]
  (SB.const 1) ⟨2, [0, 6], []⟩ (.seq .skip [⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0,
  -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0,
  0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1],
  [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0,
  0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0,
  0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1],
  [], 0⟩] (SB.const 0) ⟨2, [0, 6], []⟩ (.weaken [⟨[0, 0, 0, 1, 0, -1], [0, -1], 0⟩, ⟨[0, 0, 1, 0,
  -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1],
  [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩,
  ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩,
  ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0,
  0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0,
  0, 0, 0, -1], [], 0⟩] [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (1, [1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] ⟨2, [0, 6], []⟩ [⟨[0, 0, 0, 1, 0, -1], [],
  0⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1],
  0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1],
  [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0,
  0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0,
  -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [],
  0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (.while 2 ⟨[0, 0, 0, -1, 0,
  1], 1⟩ [⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1],
  [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0,
  -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0,
  1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩,
  ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0,
  -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] ⟨[0, 0, 0, 1, 0, -1], 0⟩ 1 (0) [0, 1] 7 (1, [1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (SB.const 4) (.weaken [⟨[0, 0, 0, 1, 0, -1], [0, 0,
  0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1],
  0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0,
  -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩,
  ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0,
  -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0,
  1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] [(1,
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (SB.const 4) [⟨[0, 0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0,
  0, -1], 1⟩, ⟨[0, 0, 0, -1, 0, 1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0,
  -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0,
  0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1],
  [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0,
  0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0,
  0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 1⟩] [(1, [1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (.seq (.seq .skip [⟨[0, 0, 0, 1, 0,
  -1], [0, 0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0,
  0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0,
  0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0,
  1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0,
  0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩,
  ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩]
  (SB.const 0) (SB.const 2) (.havoc 2 1)) [⟨[0, 0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, 0, -1], 0⟩,
  ⟨[0, 0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1],
  [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1],
  [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0,
  -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1],
  [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0,
  1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] (SB.const 2) (SB.const 2)
  (.weaken [⟨[0, 0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, -1, 0, 1], [], 1⟩,
  ⟨[0, 0, 1, 0, -1, 0], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1, 0], [], 1⟩, ⟨[0, 0, 1, 0, 0,
  0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0,
  0], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 0, 0], [0, 0, -1], 0⟩, ⟨[0, 0, 1, 0, 0, 0], [0, 0, 1], 0⟩, ⟨[0,
  0, 0, -1, 0, 0], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1, 0, 0], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1, 0, 0], [0, 0, 0,
  0, 0, -1], 0⟩, ⟨[0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1, 0], [], 0⟩, ⟨[0,
  0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (SB.const 2) [⟨[0, 0, 0, 1,
  0, -1], [0, 0, 0, 0, 0, 0, 0, -1], 1⟩, ⟨[0, 0, 0, -1, 0, 1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [0, 0,
  0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0,
  0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0,
  0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1],
  [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1],
  0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [],
  1⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]), (1,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (.assign 2 5 ⟨[0, 0, 0, 0, 0, 1], 1⟩)))))))))
  [⟨[0, 0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 0, 1],
  [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1],
  [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0,
  -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1],
  [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0,
  1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] ⟨3, [0, 6], []⟩ (SB.const 2)
  (.weaken [⟨[0, 0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0,
  -1, 0, 1], [], 1⟩, ⟨[0, 0, 1, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0], [0,
  -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 0], [0, 0, -1], 0⟩, ⟨[0, 0, 1, 0, 0], [0,
  0, 1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1, 0], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1,
  -1, 0], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1, 0], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1, 0], [0, 0,
  0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0,
  0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]), (1, [0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]), (1,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (SB.const 2) [⟨[0, 0, 0, 1, 0, -1], [],
  0⟩, ⟨[0, 0, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1], 1⟩, ⟨[0, 0, -1, 0, 1], [], 0⟩, ⟨[0, 0, 1], [-1],
  0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1],
  [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1], 0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0,
  0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0,
  -1, 1], [0, 0, 0, 0, 0, -1], 0⟩, ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [],
  1⟩, ⟨[0, 0, 0, 0, 0, -1], [], 0⟩] [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1,
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] (.assign 2 4 ⟨[0, 0, 0, 0, 1],
  1⟩)))))))) [⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0,
  1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [0, 0, -1], 0⟩, ⟨[0, 0, 1], [0, 0, 1],
  0⟩, ⟨[0, 0, 0, -1], [0, 0, 0, -1], 0⟩, ⟨[0, 0, 0, 1], [0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -1], [0, 0,
  0, 0, -1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, -1, 1], [0, 0, 0, 0, 0, -1], 0⟩,
  ⟨[0, 0, 1, -1], [0, 0, 0, 0, 0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨3, [7], [(0, 0, 0), (a, 1,
  0)]⟩ (SB.const 1) (.havoc 1 1))))

set_option maxRecDepth 100000 in
theorem prodCert_checks :
    check [] prodPre (prodCertAt 6) ⟨5, [7], [(0, 0, 0), (6, 1, 0)]⟩ [] = true := by decide

set_option maxRecDepth 100000 in
/-- A smaller product coefficient is rejected. -/
theorem prodCert_5_rejected :
    check [] prodPre (prodCertAt 5) ⟨5, [7], [(0, 0, 0), (5, 1, 0)]⟩ [] = false := by decide

/-- Hence `rect` costs at most `5 + 7 max(0,n) + 6 max(0,m) max(0,n)` for all `n, m`. -/
theorem prodCert_cost (ρ s : Env) (hs : holds prodPre ρ s) (n : ℕ)
    (hp : Pre (fun _ => Cmd.skip) (prodCertAt 6).toCmd s n) :
    n ≤ 5 + 7 * (ρ 0).toNat + 6 * (ρ 1).toNat * (ρ 0).toNat := by
  have := certified_cost_le prodCert_checks (fun _ => Cmd.skip) hs hp
  simpa [SB.eval, dotN, dotQ] using this

/-! ### A constrained unknown value -/

/-- `x₁ := x₀ >> 2` for `x₀ ≥ 0`, modelled as an unknown value with `4 x₁ ≤ x₀ ≤ 4 x₁ + 3`. -/
theorem shiftCert_checks :
    check [] [⟨[-1], [], 0⟩] (.havocC 1 1 [⟨[-1, 4], 0⟩, ⟨[1, -4], -3⟩]) (SB.const 1)
      [⟨[-1], [], 0⟩, ⟨[-1, 4], [], 0⟩, ⟨[1, -4], [], -3⟩] = true := by decide

/-- A precondition that mentions the assigned variable is not carried over. -/
theorem shiftCert_rejected :
    check [] [⟨[0, 1], [], 0⟩] (.havocC 1 1 [⟨[-1, 4], 0⟩]) (SB.const 1)
      [⟨[0, 1], [], 0⟩, ⟨[-1, 4], [], 0⟩] = false := by decide

/-! ### A symbolic bound and a call -/

/-- The loop `while (i < n) i := i + 1` again, with a **symbolic** bound: the precondition
    `i = 0`, `n ≤ γ₀` (γ₀ is the value of the parameter `n`), the entry bound of the
    potential `n - i` is `0 + 1·γ₀`, and the bound is `1 + 2·max 0 γ₀`. -/
def countSym : ACmd :=
  .weaken [⟨[-1, 1], [-1], 0⟩] [(1, [0, 1, 1])] ⟨1, [2], []⟩ [⟨[-1, 1], [], 0⟩] []
    (.while 1 ⟨[1, -1], 1⟩ [] ⟨[-1, 1], 0⟩ 1 0 [1] 1 (1, [1]) (SB.const 1)
      (.weaken [⟨[-1, 1], [0, -1], 0⟩] [(1, [1, 0])] (SB.const 1) [⟨[-1, 1], [0, -1], 1⟩] [(1, [1])]
        (.assign 1 0 ⟨[1], 1⟩)))

def countPre : List Lin := [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, 1], [-1], 0⟩]

theorem countSym_checks : check [] countPre countSym ⟨1, [2], []⟩ [] = true := by decide

/-- From `i = 0`, the loop costs at most `1 + 2·max 0 n`, for every `n`. -/
theorem countSym_cost (s : Env) (h0 : s 0 = 0) (n : ℕ)
    (hp : Pre (fun _ => Cmd.skip) countSym.toCmd s n) : n ≤ 1 + 2 * (s 1).toNat := by
  have := certified_cost_le countSym_checks (fun _ => Cmd.skip) (ρ := fun _ => s 1) ?_ hp
  · simpa [SB.eval, dotN] using this
  intro e he
  simp only [countPre, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [Lin.eval, dot] <;> omega

/-- The function `count` (variables `x₀ = i`, `x₁ = n`): it may modify `i`. -/
def countF : FunCert := ⟨countPre, ⟨1, [2], []⟩, [], [0], some countSym⟩

/-- `main`: `n := 7; i := 0; count()`. The call instantiates `γ₀` by `n` and bounds it by
    `7`; the call costs `1 + (1 + 2·7) = 16` and `main` `18`, without inlining `count`. -/
def mainBody : ACmd :=
  .seq (.weaken [⟨[0, 0], [], 0⟩, ⟨[0, 0], [], 0⟩] [(1, []), (1, [])] (SB.const 1)
          [⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩] [(1, [1, 0]), (1, [0, 1])]
          (.assign 1 1 ⟨[], 7⟩))
    [⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩] (SB.const 1) ⟨17, [], []⟩
    (.seq (.weaken [⟨[0], [], 0⟩, ⟨[0], [], 0⟩, ⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩]
            [(1, []), (1, []), (1, [1, 0]), (1, [0, 1])] (SB.const 1)
            [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩]
            [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1])]
            (.assign 1 0 ⟨[], 0⟩))
      [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩] (SB.const 1) ⟨16, [], []⟩
      (.weaken [⟨[1], [], 0⟩, ⟨[-1], [], 0⟩, ⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩]
          [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1])]
          ⟨16, [], []⟩ [⟨[0, 1], [], -7⟩, ⟨[0, -1], [], 7⟩] []
        (.call 1 0 [⟨[0, 1], 0⟩] [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [])] [⟨7, [], []⟩]
          [(1, [0, 0, 1, 0])])))

def mainF : FunCert := ⟨[], ⟨18, [], []⟩, [], [0, 1], some mainBody⟩

theorem exProgram_checks : checkProgram [countF, mainF] = true := by decide

/-- The same program with the bound `17` for `main` is rejected. -/
theorem exProgram_17_rejected :
    checkProgram [countF, ⟨[], ⟨17, [], []⟩, [], [0, 1], some mainBody⟩] = false := by decide

/-- The procedures of the example: function `0` is `count`, function `1` is `main`. -/
def exΦ : ℕ → Cmd ℕ Env := fun i => if i = 0 then countSym.toCmd else mainBody.toCmd

/-- Hence, by `program_sound`, every execution of `main` costs at most `18`. -/
theorem exMain_cost (s : Env) (n : ℕ) (hp : Pre exΦ (exΦ 1) s n) : n ≤ 18 := by
  have H := program_sound [countF, mainF] exProgram_checks exΦ ?_ ?_ 1 mainF rfl
  · have := ((H.1 (fun _ => 0)) s (fun e he => by simp [mainF] at he)).1 n hp
    simpa [mainF, SB.eval, dotN] using this
  · intro i F b hF hb
    match i, hF with
    | 0, hF => simp at hF; subst hF; simp [countF] at hb; subst hb; rfl
    | 1, hF => simp at hF; subst hF; simp [mainF] at hb; subst hb; rfl
  · intro i F hF hb
    match i, hF with
    | 0, hF => simp at hF; subst hF; simp [countF] at hb
    | 1, hF => simp at hF; subst hF; simp [mainF] at hb

/-! ### Example: an equality test whose else branch is written once (`iteEq`) -/

/-- `if (x₀ == 0) skip else x₀ = x₀ - 1`, from `x₀ ≥ 0`: the else branch needs `x₀ ≥ 1`,
    which the disequality gives with the sign `x₀ ≥ 0` of the precondition (`sgn`). -/
def eqCert (sgn : Option Bool) : ACmd :=
  .iteEq 1 ⟨[1], 0⟩ sgn (1, [1]) (SB.const 0) (SB.const 1)
    (.weaken [⟨[-1], [], 0⟩] [(1, [1, 0, 0])] (SB.const 0) [⟨[-1], [], 0⟩] [(1, [1])] .skip)
    (.weaken [⟨[-1], [], 1⟩] [(1, [1, 0])] (SB.const 1) [⟨[-1], [], 0⟩] [(1, [1])]
      (.assign 1 0 ⟨[1], -1⟩))

theorem eqCert_checks :
    check [] [⟨[-1], [], 0⟩] (eqCert (some true)) (SB.const 2) [⟨[-1], [], 0⟩] = true := by
  decide

/-- Without the sign the else branch is given only `x₀ ≥ 0`: rejected. -/
theorem eqCert_unsigned_rejected :
    check [] [⟨[-1], [], 0⟩] (eqCert none) (SB.const 2) [⟨[-1], [], 0⟩] = false := by
  decide

/-- The sign `x₀ ≤ 0` does not follow from the precondition: rejected. -/
theorem eqCert_wrong_sign_rejected :
    check [] [⟨[-1], [], 0⟩] (eqCert (some false)) (SB.const 2) [⟨[-1], [], 0⟩] = false := by
  decide

/-- The else branch costs `1 + 1`: the bound `1` is rejected. -/
theorem eqCert_1_rejected :
    check [] [⟨[-1], [], 0⟩] (eqCert (some true)) (SB.const 1) [⟨[-1], [], 0⟩] = false := by
  decide

end ImperativeOptimization.Checker
