/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Tactic
import ImperativeOptimization.Checker
import ImperativeOptimization.PotCheckerCore
import ImperativeOptimization.Poly

/-!
# Certificates with potentials: soundness

`checkPot_sound`: an accepted certificate `{P; A} c {Q; B}` is a valid triple with
potentials (`ValidPot`) for its program, the potentials read as `max(0, ·)`; in particular
every execution of the program from `P`, terminated or not, costs at most `max(0, A)`.
Each case is a rule of `Language` (`validPot_skip`, `validPot_atom`, `validPot_seq`,
`validPot_ite`, `validPot_while`, `validPot_conseq`), its side conditions proved by Farkas
certificates. Example: the amortised nest of `Language` (`nest_cost_le`) as a certificate,
`nestCert_checks`, accepted with the potential `5a + 2b + 1`.
-/

namespace ImperativeOptimization.Checker

/-- The program of a certificate. -/
def PCmd.toCmd : PCmd → Cmd ℕ Env
  | .skip _ => Cmd.skip
  | .assign w x a _ => Cmd.atom w (fun s t => t = Function.update s x (a.eval s))
  | .havoc w x _ => Cmd.atom w (fun s t => ∃ v, t = Function.update s x v)
  | .seq c₁ _ _ c₂ => Cmd.seq c₁.toCmd c₂.toCmd
  | .ite w g _ _ _ _ c₁ c₂ => Cmd.ite w (fun s => decide (g.eval s ≤ 0)) c₁.toCmd c₂.toCmd
  | .while w g _ _ _ body => Cmd.while w (fun s => decide (g.eval s ≤ 0)) body.toCmd
  | .havocC w x cs _ => Cmd.atom w (fun s t =>
      ∃ v, t = Function.update s x v ∧ cs.all (fun g => decide (g.eval t ≤ 0)))
  | .assume w cs _ => Cmd.atom w (fun s t => t = s ∧ cs.all (fun g => decide (g.eval s ≤ 0)))
  | .whileAnd w gs _ _ _ body =>
      Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd
  | .iteEq w g _ _ _ _ _ _ c₁ c₂ => Cmd.ite w (fun s => decide (g.eval s ≤ 0))
      (Cmd.ite 0 (fun s => decide (0 ≤ g.eval s)) c₁.toCmd c₂.toCmd) c₂.toCmd
  | .call w f _ => Cmd.call w f
  | .dead _ c => c.toCmd
  | .weaken _ _ _ _ _ _ _ _ c => c.toCmd

/-- The sum of the positive parts. -/
def posSum (es : List Lin) (ρ s : Env) : ℕ := (es.map (fun e => (e.eval ρ s).toNat)).sum

/-- The value of a potential: `k + Σ max(0, e)`. -/
def potVal (A : Pot) (ρ s : Env) : ℕ := A.k + posSum A.es ρ s

theorem Lin.const_eval (w : ℤ) (ρ s : Env) : (Lin.const w).eval ρ s = w := by
  simp [Lin.const, Lin.eval, dot]

/-- The sum of the positive parts is the sum of a sublist. -/
theorem posSum_mem (es : List Lin) (ρ s : Env) :
    ∃ S ∈ subs es, (linSum S).eval ρ s = (posSum es ρ s : ℤ) := by
  induction es with
  | nil => exact ⟨[], by simp [subs], by simp [linSum, Lin.const_eval, posSum]⟩
  | cons e l ih =>
    obtain ⟨S, hS, hv⟩ := ih
    have hc : posSum (e :: l) ρ s = (e.eval ρ s).toNat + posSum l ρ s := by simp [posSum]
    rcases le_total 0 (e.eval ρ s) with h | h
    · refine ⟨e :: S, by simp [subs, hS], ?_⟩
      rw [linSum, Lin.add_eval, hv, hc]; omega
    · refine ⟨S, by simp [subs, hS], ?_⟩
      rw [hv, hc]; omega

/-- A weighted sum with weights at most `n` is at most `n` times the sum of the positive parts. -/
theorem wSum_le {n : ℕ} : ∀ (ms : List ℕ) (es : List Lin), (∀ m ∈ ms, m ≤ n) → ∀ ρ s : Env,
    (wSum ms es).eval ρ s ≤ n * (posSum es ρ s : ℤ)
  | [], es, _, ρ, s => by
    simp only [wSum, Lin.const_eval]; positivity
  | _ :: _, [], _, ρ, s => by simp [wSum, Lin.const_eval, posSum]
  | m :: ms, e :: es, h, ρ, s => by
    have ih := wSum_le ms es (fun k hk => h k (List.mem_cons_of_mem _ hk)) ρ s
    have hm : (m : ℤ) ≤ n := by exact_mod_cast h m List.mem_cons_self
    have hc : (posSum (e :: es) ρ s : ℤ) = (e.eval ρ s).toNat + posSum es ρ s := by
      simp [posSum]
    have h1 : (m : ℤ) * e.eval ρ s ≤ m * ((e.eval ρ s).toNat : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (by positivity)
    have h2 : (m : ℤ) * ((e.eval ρ s).toNat : ℤ) ≤ n * ((e.eval ρ s).toNat : ℤ) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    rw [wSum, Lin.add_eval, Lin.smul_eval, hc, mul_add]
    linarith

theorem potLeAll_sound {P : List Lin} {w kB : ℕ} {A : Pot} {ρ s : Env} (hP : holds P ρ s) :
    ∀ (Ss : List (List Lin)) (cs : PotCert), potLeAll P w kB A Ss cs = true → ∀ S ∈ Ss,
      (linSum S).eval ρ s + w + kB ≤ (potVal A ρ s : ℤ)
  | [], _, _, S, hS => by simp at hS
  | _ :: _, [], h, _, _ => by simp [potLeAll] at h
  | S :: Ss, (n, ms, f) :: cs, h, T, hT => by
    simp only [potLeAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hn, hm⟩, hf⟩, hr⟩ := h
    rcases List.mem_cons.mp hT with rfl | hT
    · have h1 := entails1_sound hf hP
      simp only [potGoal, Lin.add_eval, Lin.smul_eval, Lin.const_eval] at h1
      have h2 := wSum_le ms A.es hm ρ s
      have h3 : (n : ℤ) * ((linSum T).eval ρ s + (w + kB - A.k)) ≤
          n * (posSum A.es ρ s : ℤ) := by linarith
      have h4 := le_of_mul_le_mul_left h3 (by exact_mod_cast hn)
      simp only [potVal]; push_cast; linarith
    · exact potLeAll_sound hP Ss cs hr T hT

theorem potLe_sound {P : List Lin} {w : ℕ} {B A : Pot} {cert : PotCert}
    (h : potLe P w B A cert = true) {ρ s : Env} (hP : holds P ρ s) :
    w + potVal B ρ s ≤ potVal A ρ s := by
  obtain ⟨S, hS, hv⟩ := posSum_mem B.es ρ s
  have := potLeAll_sound hP _ _ h S hS
  rw [hv] at this
  simp only [potVal] at this ⊢
  push_cast at this
  omega

theorem potVal_subst (B : Pot) (x : ℕ) (a : PExp) (ρ s : Env) :
    potVal (B.subst x a) ρ s = potVal B ρ (Function.update s x (a.eval s)) := by
  simp [potVal, posSum, Pot.subst, Lin.subst_eval, Function.comp_def]

theorem potVal_update {B : Pot} {x : ℕ} (h : B.free x = true) (v : ℤ) (ρ s : Env) :
    potVal B ρ (Function.update s x v) = potVal B ρ s := by
  simp only [Pot.free, List.all_eq_true, decide_eq_true_eq] at h
  simp only [potVal, posSum]
  congr 2
  refine List.map_congr_left (fun e he => ?_)
  rw [Lin.eval_update, h e he]; simp

/-- The value of a multiplier: `max(0, M)`; it does not depend on the state. -/
def Mult.val (M : Mult) (ρ : Env) : ℕ := (M.lin.eval ρ (fun _ => 0)).toNat

theorem Mult.eval (M : Mult) (ρ s : Env) : M.lin.eval ρ s = M.lin.eval ρ (fun _ => 0) := by
  simp [Mult.lin, Lin.eval, dot]

def hiVal (ρ s : Env) : List Mult → List Pot → ℕ
  | [], _ => 0
  | M :: Ms, hs => M.val ρ * potVal (hs.headD ⟨0, []⟩) ρ s + hiVal ρ s Ms hs.tail

/-- The value of polynomial terms: `Σ q · Π max(0, e)`. -/
def tsVal (ts : List (ℕ × List Lin)) (ρ s : Env) : ℕ :=
  (ts.map (fun t => t.1 * (t.2.map (fun e => (e.eval ρ s).toNat)).prod)).sum

/-- The value of a product of multipliers: `Π max(0, M_i)`. -/
def prodVal (Ms : List Mult) (ρ : Env) (ms : List ℕ) : ℕ := (ms.map (fun i => (multAt Ms i).val ρ)).prod

/-- The value of a product of multipliers times its potential. -/
def monoVal (Ms : List Mult) (ρ s : Env) (m : MonoPot) : ℕ := prodVal Ms ρ m.ms * potVal m.p ρ s

/-- The value of a list of products of multipliers. -/
def moVal (Ms : List Mult) (ρ s : Env) (ts : List MonoPot) : ℕ := (ts.map (monoVal Ms ρ s)).sum

/-- The value of an exponential term: `b ^ max(0, e) · p`. -/
def termVal (t : ExpTerm) (ρ s : Env) : ℕ := t.b ^ (t.e.eval ρ s).toNat * potVal t.p ρ s

/-- The value of a list of exponential terms. -/
def exVal (ρ s : Env) (ts : List ExpTerm) : ℕ := (ts.map (fun t => termVal t ρ s)).sum

/-- The value of a potential with multipliers. -/
def qVal (Ms : List Mult) (A : QPot) (ρ s : Env) : ℕ :=
  potVal A.base ρ s + hiVal ρ s Ms A.hi + exVal ρ s A.ex + moVal Ms ρ s A.mo + tsVal A.po ρ s

/-- `Σ dᵢ · max(0, Mᵢ)`. -/
def mulVal (ρ : Env) : List Mult → List ℕ → ℕ
  | M :: Ms, d :: ds => d * M.val ρ + mulVal ρ Ms ds
  | _, _ => 0

theorem posSum_append (a b : List Lin) (ρ s : Env) :
    posSum (a ++ b) ρ s = posSum a ρ s + posSum b ρ s := by simp [posSum]

theorem posSum_mulTerms (ρ s : Env) : ∀ (Ms : List Mult) (ds : List ℕ),
    posSum (mulTerms Ms ds) ρ s = mulVal ρ Ms ds
  | [], _ => by simp [mulTerms, mulVal, posSum]
  | _ :: _, [] => by simp [mulTerms, mulVal, posSum]
  | M :: Ms, d :: ds => by
    have ih := posSum_mulTerms ρ s Ms ds
    have h : ((M.lin.smul d).eval ρ s).toNat = d * M.val ρ := by
      rw [Lin.smul_eval, M.eval, Mult.val]
      rcases le_total 0 (M.lin.eval ρ (fun _ => 0)) with h0 | h0
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        rw [hn]; norm_cast
      · rw [Int.toNat_of_nonpos h0, Nat.mul_zero]
        exact Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
    simp only [posSum, mulTerms, mulVal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, h]

/-- What the parts `hiⱼ` receive from the products, weighted by their multipliers:
    `Σ max(0, Mⱼ) · (received by hiⱼ)`, from index `j`. -/
def hiRcv (ρ s : Env) (rcv : ℕ → List Lin) : ℕ → List Mult → ℕ
  | _, [] => 0
  | j, M :: Ms => M.val ρ * posSum (rcv j) ρ s + hiRcv ρ s rcv (j + 1) Ms

theorem hiLe_sound {P : List Lin} {rcv : ℕ → List Lin} {ρ s : Env} (hP : holds P ρ s) :
    ∀ (j : ℕ) (Ms : List Mult) (ds es : List ℕ) (Bs As : List Pot) (cs : List PotCert),
      ds.length ≤ Ms.length → es.length ≤ Ms.length → hiLe P rcv j Ms ds es Bs As cs = true →
      hiVal ρ s Ms Bs + mulVal ρ Ms ds ≤ hiVal ρ s Ms As + mulVal ρ Ms es + hiRcv ρ s rcv j Ms
  | _, [], ds, es, _, _, _, _, _, _ => by simp [hiVal, mulVal, hiRcv]
  | j, M :: Ms, ds, es, Bs, As, cs, hd, he, h => by
    simp only [hiLe, Bool.and_eq_true] at h
    have ih := hiLe_sound hP (j + 1) Ms ds.tail es.tail Bs.tail As.tail cs.tail
      (by simp at hd ⊢; omega) (by simp at he ⊢; omega) h.2
    have hmul : ∀ xs : List ℕ, mulVal ρ (M :: Ms) xs = xs.headD 0 * M.val ρ + mulVal ρ Ms xs.tail := by
      intro xs; cases xs with
      | nil => cases Ms <;> simp [mulVal]
      | cons x xs => simp [mulVal]
    have hm : M.val ρ * (ds.headD 0 + potVal (Bs.headD ⟨0, []⟩) ρ s) ≤
        M.val ρ * (potVal (As.headD ⟨0, []⟩) ρ s + es.headD 0 + posSum (rcv j) ρ s) := by
      rcases Nat.eq_zero_or_pos (M.val ρ) with h0 | h0
      · simp [h0]
      · refine Nat.mul_le_mul_left _ ?_
        have hP' : holds ((Lin.const 1).add (M.lin.smul (-1)) :: P) ρ s := by
          intro e he'
          rcases List.mem_cons.mp he' with rfl | he'
          · rw [Lin.add_eval, Lin.const_eval, Lin.smul_eval, M.eval]
            simp only [Mult.val] at h0; omega
          · exact hP e he'
        have := potLe_sound h.1 hP'
        simp only [potVal, posSum_append] at this ⊢
        omega
    rw [hmul, hmul]
    simp only [hiVal, hiRcv]
    nlinarith [hm, ih]

/-! ### Products of multipliers -/

theorem list_range_sum (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- `max(0, d · M)` is `d · max(0, M)`. -/
theorem smul_mult_toNat (M : Mult) (d : ℕ) (ρ s : Env) :
    ((M.lin.smul d).eval ρ s).toNat = d * M.val ρ := by
  rw [Lin.smul_eval, M.eval, Mult.val]
  rcases le_total 0 (M.lin.eval ρ (fun _ => 0)) with h0 | h0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hn]; norm_cast
  · rw [Int.toNat_of_nonpos h0, Nat.mul_zero]
    exact Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)

/-- What the product at position `u` gives to its parent: `d · max(0, M_last)`. -/
def giftVal (Ms : List Mult) (As : List MonoPot) (cs : List MonoCert) (ρ : Env) (u : ℕ) : ℕ :=
  (cs.getD u MonoCert.none).d * (multAt Ms ((monoAt As u).ms.getLastD 0)).val ρ

theorem posSum_recvTerms (Ms : List Mult) (As : List MonoPot) (cs : List MonoCert) (p : Parent)
    (ρ s : Env) :
    posSum (recvTerms Ms As cs p) ρ s =
      ∑ u ∈ Finset.range cs.length,
        if (cs.getD u MonoCert.none).up = p then giftVal Ms As cs ρ u else 0 := by
  rw [← list_range_sum]
  unfold recvTerms
  generalize List.range cs.length = L
  induction L with
  | nil => simp [posSum]
  | cons u L ih =>
    by_cases hc : (cs.getD u MonoCert.none).up = p
    · simp only [List.filterMap_cons, hc, ite_true, List.map_cons, List.sum_cons] at ih ⊢
      simp only [posSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, smul_mult_toNat]; rfl
    · simp only [List.filterMap_cons, hc, ite_false, List.map_cons, List.sum_cons, Nat.zero_add] at ih ⊢
      exact ih

/-- `hiRcv` as a sum over the indices of the multipliers. -/
theorem hiRcv_eq (ρ s : Env) (rcv : ℕ → List Lin) : ∀ (j : ℕ) (Ms : List Mult),
    hiRcv ρ s rcv j Ms = ∑ i ∈ Finset.range Ms.length, (multAt Ms i).val ρ * posSum (rcv (j + i)) ρ s
  | _, [] => by simp [hiRcv]
  | j, M :: Ms => by
    rw [hiRcv, hiRcv_eq ρ s rcv (j + 1) Ms, List.length_cons, Finset.sum_range_succ']
    simp only [multAt, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- A list's sum over its positions, up to any bound beyond its length. -/
theorem sum_getD_range {α : Type} (ts : List α) (d : α) (f : α → ℕ) (hd : f d = 0) :
    ∀ L, ts.length ≤ L → (ts.map f).sum = ∑ t ∈ Finset.range L, f (ts.getD t d) := by
  induction ts with
  | nil =>
    intro L _
    simp [hd]
  | cons a ts ih =>
    intro L hL
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hL; omega⟩
    rw [Finset.sum_range_succ', List.map_cons, List.sum_cons, ih L (by simp at hL; omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [Nat.add_comm]

theorem prodVal_dropLast (Ms : List Mult) (ρ : Env) (ms : List ℕ) (h : ms ≠ []) :
    prodVal Ms ρ ms = prodVal Ms ρ ms.dropLast * (multAt Ms (ms.getLastD 0)).val ρ := by
  conv_lhs => rw [← List.dropLast_append_getLast h]
  simp [prodVal, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]

/-- One product: `Π (B + d) ≤ Π (A + received)`. -/
theorem moOne_sound {Ms : List Mult} {P : List Lin} {Bs As : List MonoPot} {cs : List MonoCert}
    (h : moLe Ms P Bs As cs = true) {ρ s : Env} (hP : holds P ρ s) {t : ℕ} (ht : t < cs.length) :
    prodVal Ms ρ (monoAt As t).ms *
        (potVal (Bs.getD t (MonoPot.zero (monoAt As t).ms)).p ρ s + (cs.getD t MonoCert.none).d) ≤
      prodVal Ms ρ (monoAt As t).ms *
        (potVal (monoAt As t).p ρ s + posSum (recvTerms Ms As cs (.mo t)) ρ s) := by
  simp only [moLe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨_, _⟩, _⟩, hle⟩ := h.2 t ht
  rcases Nat.eq_zero_or_pos (prodVal Ms ρ (monoAt As t).ms) with h0 | h0
  · simp [h0]
  · refine Nat.mul_le_mul_left _ ?_
    have hP' : holds ((monoAt As t).ms.map (fun i => (Lin.const 1).add ((multAt Ms i).lin.smul (-1))) ++ P) ρ s := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        have hpos : (multAt Ms i).val ρ ≠ 0 := by
          intro hz
          have : prodVal Ms ρ (monoAt As t).ms = 0 :=
            List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, hz⟩)
          omega
        rw [Lin.add_eval, Lin.const_eval, Lin.smul_eval, (multAt Ms i).eval]
        simp only [Mult.val] at hpos; omega
      · exact hP e he
    have := potLe_sound hle hP'
    simp only [potVal, posSum_append] at this ⊢
    omega

/-- What the checker verifies of each product: the same multipliers, at least two, and a parent
    that is the product without its last factor. -/
theorem moOne_shape {Ms : List Mult} {P : List Lin} {Bs As : List MonoPot} {cs : List MonoCert}
    (h : moLe Ms P Bs As cs = true) {t : ℕ} (ht : t < cs.length) :
    (Bs.getD t (MonoPot.zero (monoAt As t).ms)).ms = (monoAt As t).ms ∧ 2 ≤ (monoAt As t).ms.length ∧
      (∀ j, (cs.getD t MonoCert.none).up = .hi j → (monoAt As t).ms.dropLast = [j]) ∧
      (∀ u, (cs.getD t MonoCert.none).up = .mo u → (monoAt As u).ms = (monoAt As t).ms.dropLast) := by
  simp only [moLe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hms, h2⟩, hup⟩, _⟩ := h.2 t ht
  refine ⟨hms, h2, ?_, ?_⟩
  · intro j hj; rw [hj] at hup; simpa using hup
  · intro u hu; rw [hu] at hup; simp only [Bool.and_eq_true, decide_eq_true_eq] at hup; exact hup.2


theorem moVal_B {Ms : List Mult} {P : List Lin} {Bs As : List MonoPot} {cs : List MonoCert}
    (h : moLe Ms P Bs As cs = true) (ρ s : Env) :
    moVal Ms ρ s Bs = ∑ t ∈ Finset.range cs.length,
      prodVal Ms ρ (monoAt As t).ms * potVal (Bs.getD t (MonoPot.zero (monoAt As t).ms)).p ρ s := by
  have hlen : Bs.length ≤ cs.length := by
    simp only [moLe, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  unfold moVal
  rw [sum_getD_range Bs (MonoPot.zero []) (monoVal Ms ρ s) (by simp [monoVal, MonoPot.zero, potVal, posSum])
    cs.length hlen]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hms := (moOne_shape h (Finset.mem_range.mp ht)).1
  by_cases hb : t < Bs.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hms ⊢
    simp only [monoVal, hms]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : Bs.length ≤ t), monoVal,
      MonoPot.zero, potVal, posSum]

theorem moVal_A (Ms : List Mult) (As : List MonoPot) (L : ℕ) (ρ s : Env) :
    ∑ t ∈ Finset.range L, prodVal Ms ρ (monoAt As t).ms * potVal (monoAt As t).p ρ s ≤ moVal Ms ρ s As := by
  unfold moVal
  rw [sum_getD_range As (MonoPot.zero []) (monoVal Ms ρ s) (by simp [monoVal, MonoPot.zero, potVal, posSum])
    (max L As.length) (le_max_right _ _)]
  exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hx) (le_max_left _ _)))


theorem mo_gift {Ms : List Mult} {P : List Lin} {Bs As : List MonoPot} {cs : List MonoCert}
    (h : moLe Ms P Bs As cs = true) (ρ s : Env) :
    hiRcv ρ s (fun j => recvTerms Ms As cs (.hi j)) 0 Ms +
        ∑ t ∈ Finset.range cs.length,
          prodVal Ms ρ (monoAt As t).ms * posSum (recvTerms Ms As cs (.mo t)) ρ s ≤
      ∑ u ∈ Finset.range cs.length, prodVal Ms ρ (monoAt As u).ms * (cs.getD u MonoCert.none).d := by
  rw [hiRcv_eq]
  simp only [Nat.zero_add, posSum_recvTerms, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range cs.length) (t := Finset.range cs.length),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u hu => ?_)
  obtain ⟨_, h2, hhi, hmo⟩ := moOne_shape h (Finset.mem_range.mp hu)
  have hne : (monoAt As u).ms ≠ [] := by intro he; rw [he] at h2; simp at h2
  have hsplit := prodVal_dropLast Ms ρ (monoAt As u).ms hne
  cases hc : (cs.getD u MonoCert.none).up with
  | hi j0 =>
    have hd := hhi j0 hc
    simp only [Parent.hi.injEq, reduceCtorEq, mul_ite, mul_zero, ite_false,
      Finset.sum_const_zero, Nat.add_zero, Finset.sum_ite_eq]
    rw [hsplit, hd]
    split_ifs
    · simp only [giftVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
      apply le_of_eq; ring
    · exact Nat.zero_le _
  | mo t0 =>
    have hd := hmo t0 hc
    simp only [Parent.mo.injEq, reduceCtorEq, mul_ite, mul_zero, ite_false,
      Finset.sum_const_zero, Nat.zero_add, Finset.sum_ite_eq]
    rw [hsplit, ← hd]
    split_ifs
    · simp only [giftVal]
      apply le_of_eq; ring
    · exact Nat.zero_le _

/-- The products' comparisons, with what they give and receive (`moLe`): what the parts `hiⱼ`
    receive is paid by the products, each of which gives to one parent only. -/
theorem moLe_sound {Ms : List Mult} {P : List Lin} {Bs As : List MonoPot} {cs : List MonoCert}
    (h : moLe Ms P Bs As cs = true) {ρ s : Env} (hP : holds P ρ s) :
    moVal Ms ρ s Bs + hiRcv ρ s (fun j => recvTerms Ms As cs (.hi j)) 0 Ms ≤ moVal Ms ρ s As := by
  have hsum := Finset.sum_le_sum (fun t (ht : t ∈ Finset.range cs.length) =>
    moOne_sound h hP (Finset.mem_range.mp ht))
  simp only [Nat.mul_add, Finset.sum_add_distrib] at hsum
  have hg := mo_gift h ρ s
  have hA := moVal_A Ms As cs.length ρ s
  rw [moVal_B h ρ s]
  omega

theorem potVal_add (p q : Pot) (ρ s : Env) : potVal (p.add q) ρ s = potVal p ρ s + potVal q ρ s := by
  simp only [potVal, Pot.add, posSum_append]; omega

theorem potVal_smul (b : ℕ) (p : Pot) (ρ s : Env) : potVal (p.smul b) ρ s = b * potVal p ρ s := by
  simp only [potVal, Pot.smul, posSum, List.map_map, Nat.mul_add]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left (fun e _ => ?_)
  simp only [Function.comp_apply, Lin.smul_eval]
  rcases le_total 0 (e.eval ρ s) with h0 | h0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hn]; norm_cast
  · rw [Int.toNat_of_nonpos h0, Nat.mul_zero]
    exact Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)

theorem exVal_head (ρ s : Env) (ts : List ExpTerm) :
    exVal ρ s ts = termVal (ts.headD .zero) ρ s + exVal ρ s ts.tail := by
  cases ts with
  | nil => simp [exVal, termVal, ExpTerm.zero, potVal, posSum]
  | cons t ts => simp [exVal]

/-- One comparison of exponential terms: the term of `B` and what `A`'s term gives to `A`'s base
    are at most the term of `A` and what `B`'s term adds to `B`'s base. -/
theorem exOne_sound {P : List Lin} {tB tA : ExpTerm} {c : ExCert} (h : exOne P tB tA c = true)
    {ρ s : Env} (hP : holds P ρ s) :
    termVal tB ρ s + potVal (c.relA tA) ρ s ≤ termVal tA ρ s + potVal (c.relB tB) ρ s := by
  have hz : potVal ⟨0, []⟩ ρ s = 0 := by simp [potVal, posSum]
  cases c with
  | cmp step ce c1 cp =>
    simp only [exOne, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hb, hb1⟩, he⟩, h1⟩, hp⟩ := h
    have he' := entails1_sound he hP
    have hpv := potLe_sound hp hP
    simp only [ExCert.relA, ExCert.relB, hz, Nat.add_zero, termVal]
    rw [Lin.add_eval, Lin.add_eval, Lin.smul_eval, Lin.const_eval] at he'
    rw [hb]
    cases step with
    | false =>
      simp only [Nat.zero_add] at hpv he'
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hb1 (by simp at he'; omega)) hpv
    | true =>
      simp only [ite_true] at hpv he'
      rw [potVal_smul, Nat.zero_add] at hpv
      have h1' := entails1_sound (h1.resolve_left (by simp)) hP
      rw [Lin.add_eval, Lin.const_eval, Lin.smul_eval] at h1'
      have hk : (tB.e.eval ρ s).toNat + 1 ≤ (tA.e.eval ρ s).toNat := by omega
      calc tA.b ^ (tB.e.eval ρ s).toNat * potVal tB.p ρ s
          ≤ tA.b ^ (tB.e.eval ρ s).toNat * (tA.b * potVal tA.p ρ s) := Nat.mul_le_mul_left _ hpv
        _ = tA.b ^ ((tB.e.eval ρ s).toNat + 1) * potVal tA.p ρ s := by rw [Nat.pow_succ]; ring
        _ ≤ tA.b ^ (tA.e.eval ρ s).toNat * potVal tA.p ρ s :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb1 hk)
  | split relA relB =>
    simp only [exOne, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨hA, hB⟩ := h
    have hAle : potVal ((ExCert.split relA relB).relA tA) ρ s ≤ termVal tA ρ s := by
      cases relA with
      | false => simp [ExCert.relA, hz]
      | true =>
        simp only [ExCert.relA, termVal]
        have hb1 : 1 ≤ tA.b := hA.resolve_left (by simp)
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hb1)
    have hBle : termVal tB ρ s ≤ potVal ((ExCert.split relA relB).relB tB) ρ s := by
      cases relB with
      | none =>
        simp only [decide_eq_true_eq] at hB
        simp [ExCert.relB, termVal, hB, potVal, posSum]
      | some Ec =>
        obtain ⟨E, ce⟩ := Ec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        obtain ⟨hb1, hce⟩ := hB
        have he := entails1_sound hce hP
        rw [Lin.add_eval, Lin.const_eval] at he
        simp only [ExCert.relB, potVal_smul, termVal]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb1 (by omega))
    omega

/-- The comparison of all exponential terms (`exLe`). -/
theorem exLe_sound {P : List Lin} {ρ s : Env} (hP : holds P ρ s) :
    ∀ (Bs As : List ExpTerm) (cs : List ExCert), exLe P Bs As cs = true →
      exVal ρ s Bs + potVal (exRelA As cs) ρ s ≤ exVal ρ s As + potVal (exRelB Bs cs) ρ s
  | Bs, As, [], h => by
    simp only [exLe, decide_eq_true_eq] at h
    subst h
    simp [exVal, exRelA, exRelB, potVal, posSum]
  | Bs, As, c :: cs, h => by
    simp only [exLe, Bool.and_eq_true] at h
    have h1 := exOne_sound h.1 hP
    have ih := exLe_sound hP Bs.tail As.tail cs h.2
    rw [exVal_head ρ s Bs, exVal_head ρ s As]
    simp only [exRelA, exRelB, potVal_add]
    omega

theorem tsVal_append (a b : List (ℕ × List Lin)) (ρ s : Env) : tsVal (a ++ b) ρ s = tsVal a ρ s + tsVal b ρ s := by
  simp [tsVal]

theorem tsVal_flatMap {α : Type} (l : List α) (f : α → List (ℕ × List Lin)) (ρ s : Env) :
    tsVal (l.flatMap f) ρ s = (l.map (fun a => tsVal (f a) ρ s)).sum := by
  induction l with
  | nil => simp [tsVal]
  | cons a l ih => rw [List.flatMap_cons, tsVal_append, ih]; simp

theorem tsVal_cons (t : ℕ × List Lin) (ts : List (ℕ × List Lin)) (ρ s : Env) :
    tsVal (t :: ts) ρ s = t.1 * (t.2.map (fun e => (e.eval ρ s).toNat)).prod + tsVal ts ρ s := by
  simp [tsVal]

theorem Mult.lin_toNat (M : Mult) (ρ s : Env) : (M.lin.eval ρ s).toNat = M.val ρ := by
  rw [Mult.val, M.eval]

/-- A potential's parts, one term of `toPP` each: the base. -/
theorem tsVal_base (es : List Lin) (ρ s : Env) : tsVal (es.map (fun e => (1, [e]))) ρ s = posSum es ρ s := by
  induction es with
  | nil => simp [tsVal, posSum]
  | cons e es ih =>
    rw [List.map_cons, tsVal_cons, ih]; simp [posSum]

/-- A multiplied part `max(0, M) · h`. -/
theorem tsVal_hi (fs : List Lin) (h : Pot) (ρ s : Env) :
    tsVal ((h.k, fs) :: h.es.map (fun e => (1, fs ++ [e]))) ρ s =
      (fs.map (fun e => (e.eval ρ s).toNat)).prod * potVal h ρ s := by
  rw [tsVal_cons]
  have : tsVal (h.es.map (fun e => (1, fs ++ [e]))) ρ s =
      (fs.map (fun e => (e.eval ρ s).toNat)).prod * posSum h.es ρ s := by
    generalize h.es = es
    induction es with
    | nil => simp [tsVal, posSum]
    | cons e es ih =>
      rw [List.map_cons, tsVal_cons, ih]; simp [posSum, List.map_append, List.prod_append]; ring
  rw [this, potVal]; ring

theorem hiVal_zip (ρ s : Env) : ∀ (Ms : List Mult) (hs : List Pot),
    hiVal ρ s Ms hs = ((Ms.zip hs).map (fun p => p.1.val ρ * potVal p.2 ρ s)).sum
  | [], _ => by simp [hiVal]
  | M :: Ms, [] => by
    have := hiVal_zip ρ s Ms []
    simp [hiVal, potVal, posSum] at this ⊢; exact this
  | M :: Ms, h :: hs => by
    simp only [hiVal, List.headD_cons, List.tail_cons]
    rw [hiVal_zip ρ s Ms hs]; simp

theorem ppVal_eq (A : PPot) (ρ s : Env) : ppVal A ρ s = A.k + tsVal A.ts ρ s := rfl

theorem tsVal_filter (ts : List (ℕ × List Lin)) (ρ s : Env) :
    tsVal (ts.filter (fun t => t.1 != 0)) ρ s = tsVal ts ρ s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1 = 0
    · simp only [List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [ih, tsVal_cons, h]; simp
    · have : (t.1 != 0) = true := by simpa using h
      simp only [List.filter_cons, this, ite_true]
      rw [tsVal_cons, tsVal_cons, ih]

/-- The value of a potential as a polynomial potential (`toPP`), without exponential terms. -/
theorem ppVal_toPP (Ms : List Mult) (A : QPot) (hA : A.ex = []) (ρ s : Env) :
    ppVal (A.toPP Ms) ρ s = qVal Ms A ρ s := by
  rw [ppVal_eq]
  simp only [QPot.toPP]
  rw [tsVal_filter, tsVal_append, tsVal_append, tsVal_append, tsVal_base, tsVal_flatMap, tsVal_flatMap]
  have hhi : ((Ms.zip A.hi).map (fun p => tsVal ((p.2.k, [p.1.lin]) :: p.2.es.map (fun e => (1, [p.1.lin, e]))) ρ s)).sum =
      ((Ms.zip A.hi).map (fun p => p.1.val ρ * potVal p.2 ρ s)).sum := by
    congr 1
    refine List.map_congr_left (fun p _ => ?_)
    have := tsVal_hi [p.1.lin] p.2 ρ s
    simp only [List.singleton_append] at this
    rw [this]; simp [Mult.lin_toNat]
  have hmo : (A.mo.map (fun m => tsVal (
      (m.p.k, m.ms.map (fun i => (multAt Ms i).lin)) ::
        m.p.es.map (fun e => (1, m.ms.map (fun i => (multAt Ms i).lin) ++ [e]))) ρ s)).sum = moVal Ms ρ s A.mo := by
    simp only [moVal]
    congr 1
    refine List.map_congr_left (fun m _ => ?_)
    rw [tsVal_hi, monoVal, prodVal, List.map_map]
    congr 1
  rw [hhi, hmo]
  simp only [qVal, hA, hiVal_zip]
  simp [exVal, potVal]
  ring

/-- The parts compared one by one (`qLeParts`). -/
theorem qLeParts_sound {Ms : List Mult} {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert}
    (h : qLeParts Ms P w B A c = true) {ρ s : Env} (hP : holds P ρ s) :
    w + (qVal Ms B ρ s - tsVal B.po ρ s) ≤ qVal Ms A ρ s - tsVal A.po ρ s := by
  simp only [qLeParts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, he⟩, hh⟩, hm⟩, hx⟩, hb⟩ := h
  have h1 := hiLe_sound hP _ _ _ _ _ _ _ hd he hh
  have h4 := moLe_sound hm hP
  have h2 := potLe_sound hb hP
  have h3 := exLe_sound hP _ _ _ hx
  simp only [potVal, posSum_append, posSum_mulTerms] at h2 h3
  simp only [qVal, potVal]
  omega

theorem qLe_sound {Ms : List Mult} {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert}
    (h : qLe Ms P w B A c = true) {ρ s : Env} (hP : holds P ρ s) :
    w + qVal Ms B ρ s ≤ qVal Ms A ρ s := by
  unfold qLe at h
  cases hc : c.poly with
  | some tree =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hB, hA⟩, ht⟩ := h
    have := polyCheck_sound hP tree [] (fun d hd => by simp at hd) ht
    rwa [ppVal_toPP Ms B hB, ppVal_toPP Ms A hA] at this
  | none =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hB, hp⟩ := h
    have := qLeParts_sound hp hP
    have hB0 : tsVal B.po ρ s = 0 := by simp [hB, tsVal]
    have hle : tsVal A.po ρ s ≤ qVal Ms A ρ s := by simp only [qVal]; omega
    have hle' : tsVal B.po ρ s ≤ qVal Ms B ρ s := by simp only [qVal]; omega
    omega

theorem hiVal_subst (x : ℕ) (a : PExp) (ρ s : Env) : ∀ (Ms : List Mult) (hs : List Pot),
    hiVal ρ s Ms (hs.map (fun h => h.subst x a)) =
      hiVal ρ (Function.update s x (a.eval s)) Ms hs
  | [], _ => rfl
  | M :: Ms, [] => by
    have := hiVal_subst x a ρ s Ms []
    simp only [List.map_nil] at this
    simp [hiVal, potVal, posSum, this]
  | M :: Ms, h :: hs => by
    have := hiVal_subst x a ρ s Ms hs
    simp [hiVal, potVal_subst, this]

theorem exVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List ExpTerm) :
    exVal ρ s (ts.map (fun t => t.subst x a)) = exVal ρ (Function.update s x (a.eval s)) ts := by
  simp [exVal, termVal, ExpTerm.subst, potVal_subst, Lin.subst_eval, Function.comp_def]

theorem moVal_subst (Ms : List Mult) (x : ℕ) (a : PExp) (ρ s : Env) (ts : List MonoPot) :
    moVal Ms ρ s (ts.map (fun m => m.subst x a)) = moVal Ms ρ (Function.update s x (a.eval s)) ts := by
  simp only [moVal, List.map_map]
  congr 1
  refine List.map_congr_left (fun m _ => ?_)
  simp [monoVal, MonoPot.subst, potVal_subst]

theorem tsVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List (ℕ × List Lin)) :
    tsVal (ts.map (fun t => (t.1, t.2.map (fun e => e.subst x a)))) ρ s =
      tsVal ts ρ (Function.update s x (a.eval s)) := by
  simp [tsVal, Lin.subst_eval, Function.comp_def]

theorem qVal_subst (Ms : List Mult) (B : QPot) (x : ℕ) (a : PExp) (ρ s : Env) :
    qVal Ms (B.subst x a) ρ s = qVal Ms B ρ (Function.update s x (a.eval s)) := by
  simp [qVal, QPot.subst, potVal_subst, hiVal_subst, exVal_subst, moVal_subst, tsVal_subst]

theorem hiVal_update {x : ℕ} (v : ℤ) (ρ s : Env) : ∀ (Ms : List Mult) (hs : List Pot),
    hs.all (fun h => h.free x) = true →
      hiVal ρ (Function.update s x v) Ms hs = hiVal ρ s Ms hs
  | [], _, _ => rfl
  | M :: Ms, [], _ => by
    have := hiVal_update (x := x) v ρ s Ms [] rfl
    simp [hiVal, potVal, posSum, this]
  | M :: Ms, h :: hs, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    have := hiVal_update (x := x) v ρ s Ms hs hf.2
    simp [hiVal, potVal_update hf.1, this]

theorem exVal_update {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List ExpTerm)
    (h : ts.all (fun t => t.free x) = true) : exVal ρ (Function.update s x v) ts = exVal ρ s ts := by
  simp only [List.all_eq_true] at h
  simp only [exVal]
  congr 1
  refine List.map_congr_left (fun t ht => ?_)
  have ht' := h t ht
  simp only [ExpTerm.free, Bool.and_eq_true, decide_eq_true_eq] at ht'
  simp only [termVal, potVal_update ht'.2, Lin.eval_update, ht'.1, zero_mul, add_zero]

theorem moVal_update {Ms : List Mult} {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List MonoPot)
    (h : ts.all (fun m => m.p.free x) = true) : moVal Ms ρ (Function.update s x v) ts = moVal Ms ρ s ts := by
  simp only [List.all_eq_true] at h
  simp only [moVal]
  congr 1
  refine List.map_congr_left (fun m hm => ?_)
  simp only [monoVal, potVal_update (h m hm)]

theorem tsVal_update {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List (ℕ × List Lin))
    (h : ts.all (fun t => t.2.all (fun e => decide (coeff e.sv x = 0))) = true) :
    tsVal ts ρ (Function.update s x v) = tsVal ts ρ s := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  simp only [tsVal]
  congr 1
  refine List.map_congr_left (fun t ht => ?_)
  congr 1
  refine congrArg List.prod (List.map_congr_left (fun e he => ?_))
  rw [Lin.eval_update, h t ht e he]; simp

theorem qVal_update {Ms : List Mult} {B : QPot} {x : ℕ} (h : B.free x = true) (v : ℤ)
    (ρ s : Env) : qVal Ms B ρ (Function.update s x v) = qVal Ms B ρ s := by
  simp only [QPot.free, Bool.and_eq_true] at h
  simp [qVal, potVal_update h.1.1.1.1, hiVal_update v ρ s Ms B.hi h.1.1.1.2, exVal_update v ρ s B.ex h.1.1.2,
    moVal_update v ρ s B.mo h.1.2, tsVal_update v ρ s B.po h.2]

theorem holds_cons_iff (e : Lin) (A : List Lin) (ρ s : Env) :
    holds (e :: A) ρ s ↔ e.eval ρ s ≤ 0 ∧ holds A ρ s := by
  constructor
  · intro h; exact ⟨h e (List.mem_cons_self), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem exitAll_sound {Ms : List Mult} {P : List Lin} {w : ℕ} {B A : QPot} {ρ s : Env} (hP : holds P ρ s) :
    ∀ (gs : List PExp) (cs : List QCert), exitAll Ms P w B A gs cs = true →
      gs.all (fun e => decide (e.eval s ≤ 0)) = false → w + qVal Ms B ρ s ≤ qVal Ms A ρ s
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp [exitAll] at h
  | g :: gs, c :: cs, h, hg => by
    simp only [exitAll, Bool.and_eq_true] at h
    by_cases h0 : g.eval s ≤ 0
    · refine exitAll_sound hP gs cs h.2 ?_
      simpa [h0] using hg
    · exact qLe_sound h.1 ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hP⟩)

/-- The else branch of an equality test: the precondition and the sign of `g` it gives. -/
theorem holds_eqElse {P : List Lin} {g : PExp} {sgn : Option Bool} {cert : ℕ × List ℕ}
    (hs : eqSignOk P g sgn cert = true) {ρ s : Env} (hP : holds P ρ s) (hne : g.eval s ≠ 0) :
    holds (eqElse g sgn ++ P) ρ s := by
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
      simp only [eqElse, ↓reduceIte, List.cons_append, holds_cons, neLin_eval, List.nil_append]
      exact ⟨by omega, hP⟩

/-- What is assumed of the functions with a contract: every execution costs at most the
    constant, and one that ends leaves the state as it is. -/
def ContractsOk (Φ : ℕ → Cmd ℕ Env) (Γ : List (Option ℕ)) : Prop :=
  ∀ f c, Γ[f]? = some (some c) → ∀ s,
    (∀ n, Pre Φ (Φ f) s n → n ≤ c) ∧ ∀ t n, Exec Φ (Φ f) s t n → t = s ∧ n ≤ c

theorem contractsOk_nil (Φ : ℕ → Cmd ℕ Env) : ContractsOk Φ [] := by
  intro f c h; simp at h

/-- **Soundness of certificates with potentials.** -/
theorem checkPot_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option ℕ)} {Ms : List Mult} (hΓ : ContractsOk Φ Γ)
    (c : PCmd) :
    ∀ (P : List Lin) (A : QPot) (Q : List Lin) (B : QPot), checkPot Γ Ms P A c Q B = true → ∀ ρ,
      ValidPot Φ (holds P ρ) (qVal Ms A ρ) c.toCmd (holds Q ρ) (qVal Ms B ρ) := by
  induction c with
  | skip cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    exact validPot_conseq (fun s hs => ⟨hs, by have := qLe_sound hle hs; omega⟩)
      (validPot_skip _ _) (fun t ht => ⟨ht, le_refl _⟩)
  | assign w x a cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    subst ht
    refine ⟨fun e he => ?_, ?_⟩
    · have := hs (e.subst x a) (List.mem_map.mpr ⟨e, he, rfl⟩)
      rwa [Lin.subst_eval] at this
    · have := qLe_sound hle hs
      rwa [qVal_subst] at this
  | havoc w x cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hQx⟩, hBx⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨v, rfl⟩ := ht
    refine ⟨fun e he => ?_, ?_⟩
    · rw [Lin.eval_update, hQx e he]; simpa using hs e he
    · have := qLe_sound hle hs
      rwa [qVal_update hBx]
  | seq c₁ mid midPot c₂ ih₁ ih₂ =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true] at h
    exact validPot_seq (ih₁ _ _ _ _ h.1 ρ) (ih₂ _ _ _ _ h.2 ρ)
  | ite w g A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, hl₁⟩, hl₂⟩ := h
    refine validPot_ite (A₁ := qVal Ms A₁ ρ) (A₂ := qVal Ms A₂ ρ)
      (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih₁ _ _ _ _ h₁ ρ) (fun t ht => ⟨ht, le_refl _⟩))
      (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ) (fun t ht => ⟨ht, le_refl _⟩))
      (fun s hs => ⟨fun hb => ?_, fun hb => ?_⟩)
    · rw [holds_cons_iff, PExp.toLin_eval]
      exact ⟨by simpa using hs.2, hs.1⟩
    · rw [holds_cons_iff, PExp.negLin_eval]
      have := hs.2
      simp only [decide_eq_false_iff_not, not_le] at this
      exact ⟨by omega, hs.1⟩
    · simp only [decide_eq_true_eq] at hb
      exact qLe_sound hl₁ ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval]; exact hb, hs⟩)
    · simp only [decide_eq_false_iff_not, not_le] at hb
      exact qLe_sound hl₂
        ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hs⟩)
  | «while» w g Ab certTest certExit body ih =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hb⟩, ht⟩, he⟩ := h
    refine validPot_conseq (fun s hs => ⟨hs, le_refl _⟩)
      (validPot_while (Ab := qVal Ms Ab ρ)
        (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih _ _ _ _ hb ρ)
          (fun t h => ⟨h, le_refl _⟩)) ?_ ?_) (fun t h => ⟨?_, le_refl _⟩)
    · rw [holds_cons_iff, PExp.toLin_eval]
      exact ⟨by simpa using hs.2, hs.1⟩
    · intro s hs hg
      simp only [decide_eq_true_eq] at hg
      exact qLe_sound ht ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval]; exact hg, hs⟩)
    · intro s hs hg
      simp only [decide_eq_false_iff_not, not_le] at hg
      exact qLe_sound he ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hs⟩)
    · obtain ⟨hI, hg⟩ := h
      simp only [decide_eq_false_iff_not, not_le] at hg
      exact (holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hI⟩
  | havocC w x cs cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hPx⟩, hAx⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨v, rfl, hcs⟩ := ht
    have hQ : holds (P ++ cs.map PExp.toLin) ρ (Function.update s x v) := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rw [Lin.eval_update, hPx e he]; simpa using hs e he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hcs
        rw [PExp.toLin_eval]; exact hcs g hg
    refine ⟨hQ, ?_⟩
    have := qLe_sound hle hQ
    rwa [qVal_update hAx] at this
  | assume w cs cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨rfl, hcs⟩ := ht
    have hQ : holds (P ++ cs.map PExp.toLin) ρ t := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hs e he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hcs
        rw [PExp.toLin_eval]; exact hcs g hg
    exact ⟨hQ, qLe_sound hle hQ⟩
  | whileAnd w gs Ab certTest certsExit body ih =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hb⟩, ht⟩, he⟩ := h
    have hG : ∀ s, holds Q ρ s → gs.all (fun e => decide (e.eval s ≤ 0)) = true →
        holds (gs.map PExp.toLin ++ Q) ρ s := by
      intro s hs hg e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hg
        rw [PExp.toLin_eval]; exact hg g hg'
      · exact hs e he
    refine validPot_conseq (fun s hs => ⟨hs, le_refl _⟩)
      (validPot_while (Ab := qVal Ms Ab ρ)
        (validPot_conseq (fun s hs => ⟨hG s hs.1 hs.2, le_refl _⟩) (ih _ _ _ _ hb ρ)
          (fun t h => ⟨h, le_refl _⟩))
        (fun s hs hg => qLe_sound ht (hG s hs hg))
        (fun s hs hg => exitAll_sound hs gs certsExit he hg)) (fun t h => ⟨h.1, le_refl _⟩)
  | iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hs, h₁⟩, h₂⟩, hl₁⟩, hl₂⟩ := h
    have pre₁ : ∀ s, holds P ρ s → g.eval s ≤ 0 → 0 ≤ g.eval s →
        holds (nonnegLin g :: g.toLin :: P) ρ s := by
      intro s hP hb hb'
      rw [holds_cons, holds_cons, nonnegLin_eval, PExp.toLin_eval]
      exact ⟨by linarith, hb, hP⟩
    refine validPot_ite
      (A₁ := fun s => if 0 ≤ g.eval s then qVal Ms A₁ ρ s else qVal Ms A₂ ρ s)
      (A₂ := qVal Ms A₂ ρ)
      (validPot_ite (A₁ := qVal Ms A₁ ρ) (A₂ := qVal Ms A₂ ρ)
        (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₁ _ _ _ _ h₁ ρ)
          (fun t ht => ⟨ht, le_refl _⟩))
        (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ)
          (fun t ht => ⟨ht, le_refl _⟩))
        (fun s _ => ⟨fun hb => ?_, fun hb => ?_⟩))
      (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ)
        (fun t ht => ⟨ht, le_refl _⟩))
      (fun s hP => ⟨fun hb => ?_, fun hb => ?_⟩)
    · obtain ⟨⟨hP, hb⟩, hb'⟩ := hs'
      simp only [decide_eq_true_eq] at hb hb'
      exact pre₁ s hP hb hb'
    · obtain ⟨⟨hP, _⟩, hb'⟩ := hs'
      simp only [decide_eq_false_iff_not] at hb'
      exact holds_eqElse hs hP (by omega)
    · simp only [decide_eq_true_eq] at hb
      simp [hb]
    · simp only [decide_eq_false_iff_not] at hb
      simp [hb]
    · obtain ⟨hP, hb⟩ := hs'
      simp only [decide_eq_false_iff_not] at hb
      exact holds_eqElse hs hP (by omega)
    · simp only [decide_eq_true_eq] at hb
      by_cases h0 : 0 ≤ g.eval s
      · simp only [h0, ↓reduceIte]
        exact qLe_sound hl₁ (pre₁ s hP hb h0)
      · simp only [h0, ↓reduceIte]
        exact qLe_sound hl₂ (holds_eqElse hs hP (by omega))
    · simp only [decide_eq_false_iff_not] at hb
      exact qLe_sound hl₂ (holds_eqElse hs hP (by omega))
  | call w f cert =>
    intro P A Q B h ρ s hs
    simp only [checkPot] at h
    split at h
    · next c hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hle⟩ := h
      have hA := qLe_sound hle hs
      obtain ⟨hpre, hexec⟩ := hΓ f c hc s
      refine ⟨fun n hn => ?_, fun t n he => ?_⟩
      · cases hn with
        | stop => exact Nat.zero_le _
        | done he =>
          cases he with
          | call he => have := (hexec _ _ he).2; omega
        | call hp => have := hpre _ hp; omega
      · cases he with
        | call he =>
          obtain ⟨rfl, hn⟩ := hexec _ _ he
          exact ⟨hs, by omega⟩
    · simp at h
  | dead cert c _ =>
    intro P A Q B h ρ s hs
    simp only [checkPot] at h
    have := entails1_sound h hs
    simp [Lin.eval, dot] at this
  | weaken P' A' Q' B' certsP certA certsQ certB c ih =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hP, hA⟩, hc⟩, hQ⟩, hB⟩ := h
    exact validPot_conseq
      (fun s hs => ⟨entailsAll_sound hP hs, by have := qLe_sound hA hs; omega⟩)
      (ih _ _ _ _ hc ρ)
      (fun t ht => ⟨entailsAll_sound hQ ht, by have := qLe_sound hB ht; omega⟩)

/-- Every execution, terminated or not, costs at most the potential at the start. -/
theorem checkPot_cost_le {Φ : ℕ → Cmd ℕ Env} {Γ : List (Option ℕ)} {Ms : List Mult} (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPot Γ Ms P A c Q B = true) {ρ s : Env} (hP : holds P ρ s) {n : ℕ}
    (hn : Pre Φ c.toCmd s n) : n ≤ qVal Ms A ρ s :=
  (checkPot_sound Φ hΓ c P A Q B h ρ s hP).1 n hn

theorem hiVal_nil (ρ s : Env) : ∀ Ms : List Mult, hiVal ρ s Ms [] = 0
  | [] => rfl
  | _ :: Ms => by simp [hiVal, potVal, posSum, hiVal_nil ρ s Ms]

theorem qVal_kq (Ms : List Mult) (N : ℕ) (ρ s : Env) : qVal Ms (kq N) ρ s = N := by
  simp [qVal, kq, potVal, posSum, hiVal_nil, exVal, moVal, tsVal]

/-- A number from a certificate with potentials: when the precondition also shows that the
    potential at the entry is at most `N` (`qLe Ms P 0 A (kq N)`, Farkas certificates, for
    example from ranges of the inputs), every execution from the precondition costs at most
    `N`. -/
theorem checkPot_num_le {Φ : ℕ → Cmd ℕ Env} {Γ : List (Option ℕ)} {Ms : List Mult} (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPot Γ Ms P A c Q B = true) {N : ℕ} {cN : QCert} (hN : qLe Ms P 0 A (kq N) cN = true)
    {ρ s : Env} (hP : holds P ρ s) {n : ℕ} (hn : Pre Φ c.toCmd s n) : n ≤ N := by
  have h1 := checkPot_cost_le hΓ h hP hn
  have h2 := qLe_sound hN hP
  rw [qVal_kq] at h2
  omega

/-! ### Example: the amortised nest as a certificate

`while (a > 0) { a := a - 1; b := b + 1; while (b > 0) b := b - 1; }` from `a, b ≥ 0`
(`a = x₀`, `b = x₁`), unit weights except `b := b + 1` (weight `0`, so that the outer body costs
what the atom of `nest_cost` costs). The potential is `5a + 2b + 1` at the outer head,
`5a + 2b + 2` at the inner head, and the inner loop leaves `5a + 2b + 1` to the outer one;
`nestCert_checks` by `decide`, `nestCert_cost`: every execution costs at most `5a + 2b + 1`.
-/

/-- `a ≥ 0`, `b ≥ 0`. -/
def nestInv : List Lin := [⟨[-1, 0], [], 0⟩, ⟨[0, -1], [], 0⟩]

/-- `5a + 2b + c`. -/
def nestP (c : Int) : Lin := ⟨[5, 2], [], c⟩

/-- The inner loop: `while (b ≥ 1) b := b - 1`, invariant potential `5a + 2b + 2`. -/
def nestInnerCert : PCmd :=
  .while 1 ⟨[0, -1], 1⟩ (nestP 1)
    (qc [(1, [1], (1, [0, 5, 2])), (1, [1], (1, [0, 0, 0]))])
    (qc [(1, [1], (1, [0, 5, 2])), (1, [1], (1, [0, 0, 0]))])
    (.weaken [⟨[-1, 0], [], 0⟩, ⟨[0, -1], [], 1⟩] (nestP 1) nestInv (nestP 2)
      [(1, [0, 1, 0]), (1, [1, 0, 0])] (qc [(1, [1], (1, [0, 5, 2])), (1, [1], (1, [0, 0, 0]))])
      [(1, [1, 0]), (1, [0, 1])] (qc [(1, [1], (1, [5, 2])), (1, [1], (1, [0, 0]))])
      (.assign 1 1 ⟨[0, 1], -1⟩ (qc [(1, [1], (1, [5, 2])), (1, [1], (1, [0, 0]))])))

/-- The nest. -/
def nestCert : PCmd :=
  .while 1 ⟨[-1, 0], 1⟩ (nestP 0)
    (qc [(1, [1], (1, [0, 5, 2])), (1, [1], (1, [0, 0, 0]))])
    (qc [(1, [1], (1, [0, 5, 2])), (1, [1], (1, [0, 5, 2]))])
    (.seq (.assign 1 0 ⟨[1], -1⟩ (qc [(1, [1], (1, [5, 0, 2])), (1, [1], (1, [0, 0, 0]))]))
      [⟨[-1, 0], [], 0⟩, ⟨[-1, 0], [], -1⟩, ⟨[0, -1], [], 0⟩] (nestP 4)
      (.seq (.assign 0 1 ⟨[0, 1], 1⟩ (qc [(1, [1], (1, [5, 0, 2])), (1, [1], (1, [0, 0, 0]))]))
        [⟨[-1, 0], [], 0⟩, ⟨[-1, 0], [], -1⟩, ⟨[0, -1], [], 1⟩] (nestP 2)
        (.weaken nestInv (nestP 2) (PExp.negLin ⟨[0, -1], 1⟩ :: nestInv) (nestP 1)
          [(1, [1, 0, 0]), (1, [0, 0, 1])] (qc [(1, [1], (1, [5, 0, 2])), (1, [1], (1, [0, 0, 0]))])
          [(1, [0, 1, 0]), (1, [0, 0, 1])] (qc [(1, [1], (1, [0, 5, 2])), (1, [1], (1, [0, 0, 0]))])
          nestInnerCert)))

theorem nestCert_checks :
    checkPot [] [] nestInv (nestP 1) nestCert (PExp.negLin ⟨[-1, 0], 1⟩ :: nestInv)
      (⟨[], [], 0⟩ : Lin) = true := by decide

/-- A smaller potential, `4a + 2b + 1`, is refused: each outer iteration costs `5` besides
    the inner loop. -/
theorem nestCert_4_rejected :
    checkPot [] [] nestInv (⟨[4, 2], [], 1⟩ : Lin) nestCert (PExp.negLin ⟨[-1, 0], 1⟩ :: nestInv)
      (⟨[], [], 0⟩ : Lin) = false := by decide

/-- Every execution of the nest from `a, b ≥ 0` costs at most `5a + 2b + 1`. -/
theorem nestCert_cost (Φ : ℕ → Cmd ℕ Env) {ρ s : Env} (ha : 0 ≤ s 0) (hb : 0 ≤ s 1) {n : ℕ}
    (hn : Pre Φ nestCert.toCmd s n) : (n : ℤ) ≤ 5 * s 0 + 2 * s 1 + 1 := by
  have hP : holds nestInv ρ s := by
    intro e he
    simp only [nestInv, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [Lin.eval, dot] <;> omega
  have := checkPot_cost_le (contractsOk_nil Φ) nestCert_checks hP hn
  simp [qVal, hiVal, exVal, moVal, tsVal, potVal, posSum, nestP, Lin.eval, dot] at this
  omega

/-- `0 ≤ a, b ≤ 10`. -/
def nestRange : List Lin := [⟨[1, 0], [], -10⟩, ⟨[0, 1], [], -10⟩, ⟨[-1, 0], [], 0⟩, ⟨[0, -1], [], 0⟩]

/-- With `a, b ≤ 10`, the potential `5a + 2b + 1` is at most `71`. -/
theorem nestNum_checks :
    qLe [] nestRange 0 (nestP 1 : QPot) (kq 71) (qc [(1, [], (1, [0, 0, 0, 0])), (1, [], (1, [5, 2, 0, 0]))]) = true := by
  decide

/-- `70` is refused. -/
theorem nestNum_70_rejected :
    qLe [] nestRange 0 (nestP 1 : QPot) (kq 70) (qc [(1, [], (1, [0, 0, 0, 0])), (1, [], (1, [5, 2, 0, 0]))]) = false := by
  decide

/-! ### Several terms, and the exit of a conjunctive loop -/

/-- `max(0, x) + max(0, -y)`. -/
def twoPot : Pot := ⟨0, [⟨[1, 0], [], 0⟩, ⟨[0, -1], [], 0⟩]⟩

/-- `x := x - 1` at cost 1 under `x ≥ 1` pays from the first term, whatever the sign of `y`. -/
theorem two_terms_checks :
    potLe [⟨[-1, 0], [], 1⟩] 1 (twoPot.subst 0 ⟨[1], -1⟩) twoPot
      [(1, [1, 0], (1, [1])), (1, [1, 1], (1, [1])), (1, [1, 0], (1, [0])),
        (1, [1, 1], (1, [0]))] = true := by decide

/-- A cost of 2 is refused, and so is a certificate without its last sublist. -/
theorem two_terms_rejected :
    potLe [⟨[-1, 0], [], 1⟩] 2 (twoPot.subst 0 ⟨[1], -1⟩) twoPot
      [(1, [1, 0], (1, [1])), (1, [1, 1], (1, [1])), (1, [1, 0], (1, [0])),
        (1, [1, 1], (1, [0]))] = false ∧
    potLe [⟨[-1, 0], [], 1⟩] 1 (twoPot.subst 0 ⟨[1], -1⟩) twoPot
      [(1, [1, 0], (1, [1])), (1, [1, 1], (1, [1])), (1, [1, 0], (1, [0]))] = false := by decide

/-- A conjunctive loop needs an exit certificate for every test. -/
theorem exitAll_rejected :
    exitAll [] [] 1 (kq 0) (kq 0) [⟨[1], 0⟩] [] = false ∧
    exitAll [] [] 1 (kq 0) (kq 0) [⟨[1], 0⟩] [(qc [(1, [], (1, [0]))])] = false := by decide

/-! ### Multipliers -/

/-- An iteration of an outer loop, `i := i - 1` under `i ≥ 1` (`i = x₀`), where each remaining
    iteration owns `n = γ₀`: the part multiplied by `n` goes from `max(0, i)` to
    `max(0, i - 1)`, and gives one `n` to the base, where an inner loop uses it. -/
theorem mult_checks :
    qLe [⟨[1], 0⟩] [⟨[-1], [], 1⟩] 0 ⟨⟨0, [⟨[], [1], 0⟩]⟩, [⟨0, [⟨[1], [], -1⟩]⟩], [], [], []⟩
      ⟨⟨0, []⟩, [⟨0, [⟨[1], [], 0⟩]⟩], [], [], []⟩
      ⟨[1], [], [(1, [0], (1, [0])), (1, [1], (1, [0]))],
        [[(1, [1], (1, [0, 1])), (1, [1], (1, [0, 0]))]], [], [], none⟩ = true := by decide

/-- Refused: giving `n` twice. -/
theorem mult_rejected :
    qLe [⟨[1], 0⟩] [⟨[-1], [], 1⟩] 0 ⟨⟨0, [⟨[], [1], 0⟩]⟩, [⟨0, [⟨[1], [], -1⟩]⟩], [], [], []⟩
      ⟨⟨0, []⟩, [⟨0, [⟨[1], [], 0⟩]⟩], [], [], []⟩
      ⟨[2], [], [(1, [0], (1, [0])), (1, [1], (1, [0]))],
        [[(1, [1], (1, [0, 1])), (1, [1], (1, [0, 0]))]], [], [], none⟩ = false := by decide

/-! ### An exponential term

`i := i - 1; x := 2 * x` under `i ≥ 1` (variables `i = s 0`, `x = s 1`): the term
`2 ^ max(0, i) · max(0, x)` does not grow. Written before the assignments, what is left is
`2 ^ max(0, i - 1) · max(0, 2x)`: a step (`i - 1 ≤ i - 1`, `i ≥ 1`) with `max(0, 2x) ≤ 2 · max(0, x)`. -/

/-- `2 ^ max(0, i) · max(0, x)`. -/
def dblA : QPot := ⟨⟨0, []⟩, [], [⟨2, ⟨[1, 0], [], 0⟩, ⟨0, [⟨[0, 1], [], 0⟩]⟩⟩], [], []⟩

/-- `2 ^ max(0, i - 1) · max(0, k · x)`. -/
def dblB (k : Int) : QPot := ⟨⟨0, []⟩, [], [⟨2, ⟨[1, 0], [], -1⟩, ⟨0, [⟨[0, k], [], 0⟩]⟩⟩], [], []⟩

def dblCert : QCert :=
  ⟨[], [], [(1, [], (1, [0]))], [], [.cmp true (1, [0]) (1, [1]) [(1, [0], (1, [0])), (1, [1], (1, [0]))]], [], none⟩

theorem dbl_checks : qLe [] [⟨[-1, 0], [], 1⟩] 0 (dblB 2) dblA dblCert = true := by decide

/-- Refused: tripling `x` while `i` decreases by one. -/
theorem dbl_triple_rejected : qLe [] [⟨[-1, 0], [], 1⟩] 0 (dblB 3) dblA dblCert = false := by decide

/-- Refused: the same step without `i ≥ 1` (at `i ≤ 0` the term is `max(0, x)`, and `2x` exceeds it). -/
theorem dbl_unguarded_rejected : qLe [] [] 0 (dblB 2) dblA dblCert = false := by decide

/-- The value: the two potentials of `dbl_checks` at `i = 3`, `x = 5`. -/
example : qVal [] dblA (fun _ => 0) (fun j => if j = 0 then 3 else 5) = 40 := by decide

/-! ### A product of two multipliers

An iteration of an outer loop, `i := i - 1` under `i ≥ 1` (`i = s 0`), multipliers `γ₀`, `γ₁`:
the product `max(0, γ₀) · max(0, γ₁) · max(0, i)` loses one step and passes `γ₁` to the part
multiplied by `γ₀` (its parent, the product without its last factor), where it is received as the
term `max(0, γ₁)`. -/

def prodMs : List Mult := [⟨[1, 0], 0⟩, ⟨[0, 1], 0⟩]

/-- Before the step: `γ₀ γ₁ max(0, i)`. -/
def prodA : QPot := ⟨⟨0, []⟩, [⟨0, []⟩], [], [⟨[0, 1], ⟨0, [⟨[1], [], 0⟩]⟩⟩], []⟩

/-- After it, written before the assignment: `γ₀ γ₁ max(0, i - 1) + γ₀ max(0, γ₁)`. -/
def prodB : QPot := ⟨⟨0, []⟩, [⟨0, [⟨[], [0, 1], 0⟩]⟩], [], [⟨[0, 1], ⟨0, [⟨[1], [], -1⟩]⟩⟩], []⟩

def prodCert (d : Nat) : QCert :=
  ⟨[], [], [(1, [], (1, [0]))], [[(1, [0], (1, [0, 0])), (1, [1], (1, [0, 0]))], [(1, [], (1, [0, 0]))]], [],
    [⟨d, .hi 0, [(1, [1], (1, [0, 0, 1])), (1, [1], (1, [0, 0, 0]))]⟩], none⟩

theorem prod_checks : qLe prodMs [⟨[-1], [], 1⟩] 0 prodB prodA (prodCert 1) = true := by decide

/-- Refused: passing `2 γ₁` for a step that frees only `γ₁`. -/
theorem prod_twice_rejected : qLe prodMs [⟨[-1], [], 1⟩] 0 prodB prodA (prodCert 2) = false := by decide

/-! ### An equality test -/

/-- `if (x = 0) y := 0 else skip`, the test costing 1. -/
def eqPot : PCmd :=
  .iteEq 1 ⟨[1], 0⟩ none (1, []) (kq 0) (kq 0) (qc [(1, [], (1, []))]) (qc [(1, [], (1, []))])
    (.weaken [] (kq 0) [] (kq 0) [] (qc [(1, [], (1, []))]) [] (qc [(1, [], (1, []))])
      (.assign 0 1 ⟨[], 0⟩ (qc [(1, [], (1, []))])))
    (.skip (qc [(1, [], (1, []))]))

theorem eqPot_checks : checkPot [] [] [] (kq 1) eqPot [] (kq 0) = true := by decide

/-- Refused: without the cost of the test, and claiming `x ≥ 1` in the else branch, which the
    precondition does not give. -/
theorem eqPot_rejected :
    checkPot [] [] [] (kq 0) eqPot [] (kq 0) = false ∧
    checkPot [] [] [] (kq 1) (.iteEq 1 ⟨[1], 0⟩ (some true) (1, []) (kq 0) (kq 0) (qc [(1, [], (1, []))])
      (qc [(1, [], (1, []))]) (.skip (qc [(1, [], (1, []))])) (.skip (qc [(1, [], (1, []))]))) [] (kq 0) = false := by
  decide

/-! ### A call of a function with a contract -/

/-- `f₀(); f₀()`, each call costing at most 3. -/
def callPot : PCmd :=
  .seq (.call 0 0 (qc [(1, [], (1, []))])) [] (kq 3) (.call 0 0 (qc [(1, [], (1, []))]))

theorem callPot_checks : checkPot [some 3] [] [] (kq 6) callPot [] (kq 0) = true := by decide

/-- Refused: one unit too little, and without the contract. -/
theorem callPot_rejected :
    checkPot [some 3] [] [] (kq 5) callPot [] (kq 0) = false ∧
    checkPot [none] [] [] (kq 6) callPot [] (kq 0) = false ∧
    checkPot [] [] [] (kq 6) callPot [] (kq 0) = false := by decide

/-- The contract can be met: a body of cost 3 that leaves the state as it is. -/
theorem callPot_contract : ContractsOk (fun _ => Cmd.atom 3 (fun s t => t = s)) [some 3] := by
  intro f c h s
  have hc : c = 3 := by
    cases f with
    | zero => simp at h; omega
    | succ f => simp at h
  subst hc
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => omega
    | done he => cases he; omega
  · cases he with
    | atom hr => exact ⟨hr, le_refl _⟩

end ImperativeOptimization.Checker
