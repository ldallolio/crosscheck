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
  | .call w f _ _ _ => Cmd.call w f
  | .frame xs _ _ _ _ _ c => Cmd.frame (restore xs) c.toCmd
  | .read w x a e _ => Cmd.atom w (fun s t => t = Function.update s x (s (arrCode a (e.eval s))))
  | .arrFact _ _ _ _ _ => Cmd.skip
  | .quotFact _ _ => Cmd.skip
  | .dead _ c => c.toCmd
  | .weaken _ _ _ _ _ _ _ _ c => c.toCmd

/-- The sum of the positive parts. -/
def posSum (es : List Lin) (ρ s : Env) : ℕ := (es.map (fun e => (e.eval ρ s).toNat)).sum

/-- The value of a potential: `k + Σ max(0, e)`. -/
def potVal (A : Pot) (ρ s : Env) : ℕ := A.k + posSum A.es ρ s

theorem Lin.const_eval (w : ℤ) (ρ s : Env) : (Lin.const w).eval ρ s = w := by
  simp [Lin.const, Lin.eval, dot]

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

/-- The value of polynomial terms: `Σ q · Π max(0, e₁, …, eₙ)`. -/
def tsVal (ts : List (ℕ × List (List Lin))) (ρ s : Env) : ℕ :=
  (ts.map (fun t => t.1 * (t.2.map (fun f => facVal f ρ s)).prod)).sum

/-- The value of an exponential term: `b ^ max(0, e) · p`. -/
def termVal (t : ExpTerm) (ρ s : Env) : ℕ := t.b ^ (t.e.eval ρ s).toNat * potVal t.p ρ s

/-- The value of a list of exponential terms. -/
def exVal (ρ s : Env) (ts : List ExpTerm) : ℕ := (ts.map (fun t => termVal t ρ s)).sum

/-- The logarithm of a term's quotient, rounded down (`0` at most `1`). -/
abbrev lgOf (t : LgTerm) (ρ s : Env) : ℕ :=
  Nat.log t.base ((t.e.eval ρ s).toNat / max 1 (t.d.eval ρ s).toNat)

/-- The value of logarithmic terms: `Σ q · ⌊log_base ⌊max(0, e) / max(1, d)⌋⌋`. -/
def lgVal (ts : List LgTerm) (ρ s : Env) : ℕ :=
  (ts.map (fun t => t.q * lgOf t ρ s)).sum

/-- The value of a potential with exponential, polynomial and logarithmic terms. -/
def qVal (A : QPot) (ρ s : Env) : ℕ :=
  potVal A.base ρ s + exVal ρ s A.ex + tsVal A.po ρ s + lgVal A.lg ρ s

theorem posSum_append (a b : List Lin) (ρ s : Env) :
    posSum (a ++ b) ρ s = posSum a ρ s + posSum b ρ s := by simp [posSum]

theorem potVal_add (p q : Pot) (ρ s : Env) : potVal (p.add q) ρ s = potVal p ρ s + potVal q ρ s := by
  simp only [potVal, Pot.add, posSum_append]; omega

theorem qVal_add (A B : QPot) (ρ s : Env) : qVal (A.add B) ρ s = qVal A ρ s + qVal B ρ s := by
  simp only [qVal, QPot.add, potVal_add, exVal, List.map_append, List.sum_append]
  simp only [tsVal, lgVal, List.map_append, List.sum_append]
  omega

/-- A form over `xs` only has the same value in states that agree on `xs`. -/
theorem eval_onlyIn {xs : List ℕ} {e : Lin} (h : onlyIn xs e = true) {ρ s t : Env}
    (ht : ∀ x, x ∈ xs → t x = s x) : e.eval ρ t = e.eval ρ s := by
  have hd : dot e.sv t = dot e.sv s := dot_congr _ _ _ (fun i => by
    by_cases hi : i ∈ xs
    · exact Or.inr (ht i hi)
    · left
      by_cases hl : i < e.sv.length
      · simp only [onlyIn, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          decide_eq_true_eq] at h
        rcases h i hl with h | h
        · exact h
        · exact absurd h hi
      · have hle : e.sv.length ≤ i := by omega
        simp [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle])
  simp only [Lin.eval, hd]

/-- A potential over `xs` only has the same value in states that agree on `xs`. -/
theorem qVal_onlyIn {xs : List ℕ} {K : QPot} (h : K.onlyIn xs = true) {ρ s t : Env}
    (ht : ∀ x, x ∈ xs → t x = s x) : qVal K ρ t = qVal K ρ s := by
  simp only [QPot.onlyIn, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨hex, hb⟩, hpo⟩, hlg⟩ := h
  have hlg' : lgVal K.lg ρ t = lgVal K.lg ρ s := by
    unfold lgVal; congr 1
    refine List.map_congr_left (fun p hp => ?_)
    have h2 := hlg p hp
    simp only [LgTerm.allL, Bool.and_eq_true] at h2
    simp only [lgOf, eval_onlyIn h2.1 ht, eval_onlyIn h2.2 ht]
  have hb' : posSum K.base.es ρ t = posSum K.base.es ρ s := by
    unfold posSum; congr 1
    exact List.map_congr_left (fun e he => by rw [eval_onlyIn (hb e he) ht])
  have hpo' : tsVal K.po ρ t = tsVal K.po ρ s := by
    unfold tsVal; congr 1
    refine List.map_congr_left (fun p hp => ?_)
    congr 2
    exact List.map_congr_left (fun f hf => facVal_congr (fun e he => eval_onlyIn (hpo p hp f hf e he) ht))
  simp only [qVal, potVal, exVal, hex, hb', hpo', hlg', List.map_nil]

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

theorem tsVal_append (a b : List (ℕ × List (List Lin))) (ρ s : Env) : tsVal (a ++ b) ρ s = tsVal a ρ s + tsVal b ρ s := by
  simp [tsVal]

theorem tsVal_flatMap {α : Type} (l : List α) (f : α → List (ℕ × List (List Lin))) (ρ s : Env) :
    tsVal (l.flatMap f) ρ s = (l.map (fun a => tsVal (f a) ρ s)).sum := by
  induction l with
  | nil => simp [tsVal]
  | cons a l ih => rw [List.flatMap_cons, tsVal_append, ih]; simp

theorem tsVal_cons (t : ℕ × List (List Lin)) (ts : List (ℕ × List (List Lin))) (ρ s : Env) :
    tsVal (t :: ts) ρ s = t.1 * (t.2.map (fun f => facVal f ρ s)).prod + tsVal ts ρ s := by
  simp [tsVal]

/-- The linear part of a potential as polynomial terms. -/
theorem tsVal_base (es : List Lin) (ρ s : Env) : tsVal (es.map (fun e => (1, [[e]]))) ρ s = posSum es ρ s := by
  induction es with
  | nil => simp [tsVal, posSum]
  | cons e es ih =>
    rw [List.map_cons, tsVal_cons, ih]; simp [posSum, facVal_one]

theorem ppVal_eq (A : PPot) (ρ s : Env) : ppVal A ρ s = A.k + tsVal A.ts ρ s := rfl

theorem tsVal_filter (ts : List (ℕ × List (List Lin))) (ρ s : Env) :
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
theorem ppVal_toPP (A : QPot) (hA : A.ex = []) (hL : A.lg = []) (ρ s : Env) :
    ppVal A.toPP ρ s = qVal A ρ s := by
  rw [ppVal_eq]
  simp only [QPot.toPP]
  rw [tsVal_filter, tsVal_append, tsVal_base]
  simp [qVal, hA, hL, exVal, potVal, lgVal]
  ring

/-- The tree check of potentials `k + Σ max(0, e)` (`potLeT`) proves `w + B ≤ A`. -/
theorem potLeT_sound {P : List Lin} {w : ℕ} {B A : Pot} {t : CaseTree}
    (h : potLeT P w B A t = true) {ρ s : Env} (hP : holds P ρ s) :
    w + potVal B ρ s ≤ potVal A ρ s := by
  have := polyCheck_sound hP (quotsOk_nil ρ s) t [] (fun d hd => by simp at hd) h
  simp only [Pot.toPP] at this
  rw [ppVal_toPP _ rfl rfl, ppVal_toPP _ rfl rfl] at this
  simpa [qVal, exVal, tsVal, lgVal] using this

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
    have hpv := potLeT_sound hp hP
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

/-- The exponential terms and the linear parts (`qLeExp`). -/
theorem qLeExp_sound {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert}
    (h : qLeExp P w B A c = true) {ρ s : Env} (hP : holds P ρ s) :
    w + (qVal B ρ s - tsVal B.po ρ s - lgVal B.lg ρ s) ≤ qVal A ρ s - tsVal A.po ρ s - lgVal A.lg ρ s := by
  simp only [qLeExp, Bool.and_eq_true] at h
  obtain ⟨hx, hb⟩ := h
  have h2 := potLeT_sound hb hP
  have h3 := exLe_sound hP _ _ _ hx
  simp only [potVal, posSum_append] at h2 h3
  simp only [qVal, potVal]
  omega

theorem qLe0_sound {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert} {qs : List Quot}
    (h : qLe0 P w B A c qs = true) (hBl : B.lg = []) (hAl : A.lg = []) {ρ s : Env} (hP : holds P ρ s)
    (hq : QuotsOk qs ρ s) : w + qVal B ρ s ≤ qVal A ρ s := by
  unfold qLe0 at h
  cases hc : c.poly with
  | some tree =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hB, hA⟩, ht⟩ := h
    have := polyCheck_sound hP hq tree [] (fun d hd => by simp at hd) ht
    rwa [ppVal_toPP B hB hBl, ppVal_toPP A hA hAl] at this
  | none =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hB, hp⟩ := h
    have := qLeExp_sound hp hP
    have hB0 : tsVal B.po ρ s = 0 := by simp [hB, tsVal]
    have hle : tsVal A.po ρ s ≤ qVal A ρ s := by simp only [qVal]; omega
    have hle' : tsVal B.po ρ s ≤ qVal B ρ s := by simp only [qVal]; omega
    have hlB : lgVal B.lg ρ s = 0 := by simp [hBl, lgVal]
    have hlA : lgVal A.lg ρ s = 0 := by simp [hAl, lgVal]
    simp only [qVal] at this hle hle' ⊢
    omega

/-- `⌊log_r (n · r^k)⌋ = ⌊log_r n⌋ + k` for `n ≠ 0`, `r ≥ 2`. -/
theorem logb_mul_pow {r n : ℕ} (hr : 1 < r) (hn : n ≠ 0) (k : ℕ) : Nat.log r (n * r ^ k) = Nat.log r n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : n * r ^ k ≠ 0 := Nat.mul_ne_zero hn (pow_ne_zero _ (by omega))
    rw [pow_succ, ← Nat.mul_assoc, Nat.log_mul_base hr h0, ih]
    omega

/-- `⌊log₂ (n · 2^k)⌋ = ⌊log₂ n⌋ + k` for `n ≠ 0`. -/
theorem log2_mul_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) : Nat.log 2 (n * 2 ^ k) = Nat.log 2 n + k :=
  logb_mul_pow (by norm_num) hn k

/-- Two forms of the same value (`Lin.same`). -/
theorem Lin.same_eval {a b : Lin} (h : Lin.same a b = true) (ρ s : Env) : a.eval ρ s = b.eval ρ s := by
  simp only [Lin.same, Bool.and_eq_true] at h
  have h0 : holds ([] : List Lin) ρ s := fun e he => by simp at he
  have h1 := entails1_sound h.1 h0
  have h2 := entails1_sound h.2 h0
  rw [Lin.add_eval, Lin.smul_eval] at h1 h2
  linarith

/-- `x < (y + 1) r^k` gives `⌊log_r x⌋ ≤ ⌊log_r y⌋ + k`, for `r ≥ 2`. -/
theorem logb_le_of_lt_succ_mul {r x y : ℕ} (hr : 1 < r) (k : ℕ) (h : x < (y + 1) * r ^ k) :
    Nat.log r x ≤ Nat.log r y + k := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · simp [hx]
  have hy : y + 1 ≤ r ^ (Nat.log r y + 1) := Nat.lt_pow_succ_log_self hr y
  have : x < r ^ (Nat.log r y + 1 + k) := by
    rw [pow_add]
    exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ hy)
  have := Nat.log_lt_of_lt_pow hx.ne' this
  omega

/-- `x < (y + 1) 2^k` gives `⌊log₂ x⌋ ≤ ⌊log₂ y⌋ + k`. -/
theorem log2_le_of_lt_succ_mul {x y : ℕ} (k : ℕ) (h : x < (y + 1) * 2 ^ k) :
    Nat.log 2 x ≤ Nat.log 2 y + k :=
  logb_le_of_lt_succ_mul (by norm_num) k h

/-- A form's value as a natural number: `x ≤ c y` between integers gives it between their
    `toNat`s, for `c ≥ 0`. -/
theorem toNat_le_mul {b a : ℤ} {c : ℕ} (h : b ≤ c * a) : b.toNat ≤ c * a.toNat := by
  rcases le_or_gt a 0 with ha | ha
  · have : b ≤ 0 := le_trans h (by nlinarith)
    simp [Int.toNat_eq_zero.mpr this]
  · have : ((c * a.toNat : ℕ) : ℤ) = c * a := by push_cast; rw [Int.toNat_of_nonneg ha.le]
    omega

/-- One comparison of logarithmic terms (Paper I `prop:pot-log`, there for base 2). -/
theorem lgOne_sound {P : List Lin} {tB tA : LgTerm} {c : LgCert}
    (h : (lgOne P tB tA c).1 = true) {ρ s : Env} (hP : holds P ρ s) :
    tB.q * lgOf tB ρ s + (lgOne P tB tA c).2.1 ≤ tA.q * lgOf tA ρ s + (lgOne P tB tA c).2.2 := by
  cases c with
  | up k c cd =>
    simp only [lgOne, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨hr, hbase⟩, hq⟩, h₁⟩, hd⟩ := h
    have hr0 : 0 < tB.base := by omega
    have he := entails1_sound h₁ hP
    rw [Lin.add_eval, Lin.smul_eval] at he
    -- the denominators: the smaller's at least the larger's
    have hD : max 1 (tA.d.eval ρ s).toNat ≤ max 1 (tB.d.eval ρ s).toNat := by
      cases cd with
      | none => rw [Lin.same_eval hd ρ s]
      | some c' =>
        have := entails1_sound hd hP
        rw [Lin.add_eval, Lin.smul_eval] at this
        omega
    -- the logarithm of `x / d` is at most `k` above that of `y / d'`
    have hmono : lgOf tB ρ s ≤ lgOf tA ρ s + k := by
      simp only [lgOf, ← hbase]
      set a := (tA.e.eval ρ s).toNat
      set b := (tB.e.eval ρ s).toNat
      set DA := max 1 (tA.d.eval ρ s).toNat
      set DB := max 1 (tB.d.eval ρ s).toNat
      have hDA : 0 < DA := by omega
      have hb : b ≤ tB.base ^ k * a := by
        have : tB.e.eval ρ s ≤ ((tB.base ^ k : ℕ) : ℤ) * tA.e.eval ρ s := by linarith
        exact toNat_le_mul this
      have hx : b / DB * DA ≤ b := le_trans (Nat.mul_le_mul_left _ hD) (Nat.div_mul_le_self b DB)
      have hy : a < (a / DA + 1) * DA := by
        have := Nat.lt_div_mul_add (a := a) hDA
        rw [Nat.add_mul, Nat.one_mul]; exact this
      have hlt : b / DB < (a / DA + 1) * tB.base ^ k := by
        have : b / DB * DA < (a / DA + 1) * tB.base ^ k * DA := by
          calc b / DB * DA ≤ tB.base ^ k * a := le_trans hx hb
            _ < tB.base ^ k * ((a / DA + 1) * DA) := Nat.mul_lt_mul_of_pos_left hy (by positivity)
            _ = (a / DA + 1) * tB.base ^ k * DA := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      exact logb_le_of_lt_succ_mul hr k hlt
    have := Nat.mul_le_mul hq hmono
    nlinarith
  | down k c₁ c₂ b cd cy =>
    simp only [lgOne, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨hr, hbase⟩, hq⟩, hbk⟩, h₁⟩, h₂⟩, hd⟩, hy⟩ := h
    have hr0 : 0 < tB.base := by omega
    have e₁ := entails1_sound h₁ hP
    have e₂ := entails1_sound h₂ hP
    rw [Lin.add_eval, Lin.smul_eval, Lin.smul_eval] at e₁
    rw [Lin.add_eval, Lin.smul_eval, Lin.const_eval] at e₂
    push_cast at e₁ e₂
    have hpk : (0 : ℤ) < (tB.base : ℤ) ^ k := by positivity
    have hpb : (1 : ℤ) ≤ (tB.base : ℤ) ^ b := one_le_pow₀ (by exact_mod_cast hr0)
    -- the denominators: the smaller's at least `2^b` times the larger's
    have hD : tB.base ^ b * max 1 (tA.d.eval ρ s).toNat ≤ max 1 (tB.d.eval ρ s).toNat := by
      cases cd with
      | none =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        rw [hd.1, Lin.same_eval hd.2 ρ s]; simp
      | some dd =>
        obtain ⟨d₁, d₂⟩ := dd
        simp only [Bool.and_eq_true] at hd
        have f₁ := entails1_sound hd.1 hP
        have f₂ := entails1_sound hd.2 hP
        rw [Lin.add_eval, Lin.smul_eval, Lin.smul_eval] at f₁
        rw [Lin.add_eval, Lin.smul_eval, Lin.const_eval] at f₂
        push_cast at f₁ f₂
        have : (tB.base : ℤ) ^ b * max 1 (tA.d.eval ρ s) ≤ max 1 (tB.d.eval ρ s) := by
          rcases le_total (tA.d.eval ρ s) 1 with h1 | h1
          · rw [max_eq_left h1]; linarith [le_max_right 1 (tB.d.eval ρ s)]
          · rw [max_eq_right h1]; linarith [le_max_right 1 (tB.d.eval ρ s)]
        have hc : (((tB.base ^ b * max 1 (tA.d.eval ρ s).toNat : ℕ)) : ℤ) = (tB.base : ℤ) ^ b * max 1 (tA.d.eval ρ s) := by
          push_cast; congr 1; omega
        omega
    -- the larger's numerator: at least `2^k` times its denominator
    have hyk : tB.base ^ k * max 1 (tA.d.eval ρ s).toNat ≤ (tA.e.eval ρ s).toNat := by
      have : (tB.base : ℤ) ^ k * max 1 (tA.d.eval ρ s) ≤ tA.e.eval ρ s := by
        cases cy with
        | none =>
          rw [Lin.same_eval hy ρ s, Lin.const_eval]; simp; linarith
        | some c' =>
          have f := entails1_sound hy hP
          rw [Lin.add_eval, Lin.smul_eval, Lin.smul_eval] at f
          push_cast at f
          rcases le_total (tA.d.eval ρ s) 1 with h1 | h1
          · rw [max_eq_left h1]; linarith
          · rw [max_eq_right h1]; linarith
      have hc : (((tB.base ^ k * max 1 (tA.d.eval ρ s).toNat : ℕ)) : ℤ) = (tB.base : ℤ) ^ k * max 1 (tA.d.eval ρ s) := by
        push_cast; congr 1; omega
      omega
    -- the smaller's numerator times `2^(k-b)` at most the larger's
    have hx : tB.base ^ (k - b) * (tB.e.eval ρ s).toNat ≤ (tA.e.eval ρ s).toNat := by
      rcases le_or_gt (tB.e.eval ρ s) 0 with h0 | h0
      · simp [Int.toNat_eq_zero.mpr h0]
      · have hc : ((tB.base ^ (k - b) * (tB.e.eval ρ s).toNat : ℕ) : ℤ) = (tB.base : ℤ) ^ (k - b) * tB.e.eval ρ s := by
          push_cast; rw [Int.toNat_of_nonneg h0.le]
        have : (0 : ℤ) < (tB.base : ℤ) ^ (k - b) * tB.e.eval ρ s := by positivity
        omega
    set a := (tA.e.eval ρ s).toNat
    set x := (tB.e.eval ρ s).toNat
    set DA := max 1 (tA.d.eval ρ s).toNat
    set DB := max 1 (tB.d.eval ρ s).toNat
    have hDA : 0 < DA := by omega
    have hsplit : tB.base ^ k = tB.base ^ b * tB.base ^ (k - b) := by rw [← pow_add]; congr 1; omega
    -- the smaller's quotient times `2^k` is at most the larger's
    have hq2 : x / DB * tB.base ^ k ≤ a / DA := by
      rw [Nat.le_div_iff_mul_le hDA]
      have h1 : x / DB * DB ≤ x := Nat.div_mul_le_self x DB
      calc x / DB * tB.base ^ k * DA = x / DB * (tB.base ^ b * DA) * tB.base ^ (k - b) := by rw [hsplit]; ring
        _ ≤ x / DB * DB * tB.base ^ (k - b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
        _ ≤ x * tB.base ^ (k - b) := Nat.mul_le_mul_right _ h1
        _ ≤ a := by rw [Nat.mul_comm]; exact hx
    have hyk' : tB.base ^ k ≤ a / DA := (Nat.le_div_iff_mul_le hDA).mpr hyk
    -- so its logarithm is at least `k` less
    have hmono : lgOf tB ρ s + k ≤ lgOf tA ρ s := by
      show Nat.log tB.base (x / DB) + k ≤ Nat.log tA.base (a / DA)
      rw [← hbase]
      by_cases hx0 : x / DB = 0
      · rw [hx0, Nat.log_zero_right, Nat.zero_add]
        exact Nat.le_log_of_pow_le hr hyk'
      · have := Nat.log_mono_right (b := tB.base) hq2
        rw [logb_mul_pow hr hx0] at this
        exact this
    have := Nat.mul_le_mul_left tB.q hmono
    have := Nat.mul_le_mul_right (lgOf tA ρ s) hq
    nlinarith
  | bound m c =>
    simp only [lgOne, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have hr0 : 0 < tB.base := by omega
    have he := entails1_sound h.2 hP
    rw [Lin.add_eval, Lin.const_eval] at he
    -- the logarithm of `x / d` is at most `m`
    have hm : lgOf tB ρ s ≤ m := by
      have hlt : (tB.e.eval ρ s).toNat < tB.base ^ (m + 1) := by
        rw [← Int.ofNat_lt]
        rcases le_or_gt 0 (tB.e.eval ρ s) with h0 | h0
        · rw [Int.toNat_of_nonneg h0]; linarith
        · rw [Int.toNat_eq_zero.mpr h0.le]; exact_mod_cast Nat.pow_pos hr0
      have hlt' := lt_of_le_of_lt (Nat.div_le_self _ (max 1 (tB.d.eval ρ s).toNat)) hlt
      by_cases h0 : (tB.e.eval ρ s).toNat / max 1 (tB.d.eval ρ s).toNat = 0
      · simp [lgOf, h0]
      · have := Nat.log_lt_of_lt_pow h0 hlt'
        simp only [lgOf]; omega
    have := Nat.mul_le_mul_left tB.q hm
    omega

theorem lgVal_head (ρ s : Env) (ts : List LgTerm) :
    lgVal ts ρ s = (ts.headD lgZero).q * lgOf (ts.headD lgZero) ρ s + lgVal ts.tail ρ s := by
  cases ts with
  | nil => simp [lgVal, lgZero]
  | cons t ts => simp [lgVal, lgOf]

/-- The logarithmic terms of `B` and what they free are at most those of `A`. -/
theorem lgLe_sound {P : List Lin} {ρ s : Env} (hP : holds P ρ s) :
    ∀ (Bs As : List LgTerm) (cs : List LgCert), (lgLe P Bs As cs).1 = true →
      lgVal Bs ρ s + (lgLe P Bs As cs).2.1 ≤ lgVal As ρ s + (lgLe P Bs As cs).2.2
  | [], As, _, _ => by simp [lgLe, lgVal]
  | _ :: _, _, [], h => by simp [lgLe] at h
  | tB :: Bs, As, c :: cs, h => by
    simp only [lgLe, Bool.and_eq_true] at h ⊢
    have h1 := lgOne_sound h.1 hP
    have h2 := lgLe_sound hP Bs As.tail cs h.2
    have hA := lgVal_head ρ s As
    have hB : lgVal (tB :: Bs) ρ s = tB.q * lgOf tB ρ s + lgVal Bs ρ s := by simp [lgVal]
    rw [hB]
    omega

/-- **Comparison of potentials** (Paper I `prop:pot-poly`, `prop:pot-exp`, with logarithmic terms):
    the logarithmic terms (`lgLe`), then the rest (`qLe0`). -/
theorem qLeQ_sound {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert} {qs : List Quot}
    (h : qLe P w B A c qs = true) {ρ s : Env} (hP : holds P ρ s)
    (hq : QuotsOk qs ρ s) :
    w + qVal B ρ s ≤ qVal A ρ s := by
  unfold qLe at h
  simp only [Bool.and_eq_true] at h
  have hl := lgLe_sound hP B.lg A.lg c.lg h.1
  have h0 := qLe0_sound h.2 rfl rfl hP hq
  have hn : lgVal ([] : List LgTerm) ρ s = 0 := by simp [lgVal]
  simp only [qVal, potVal, hn] at h0
  simp only [qVal, potVal]
  omega

theorem exVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List ExpTerm) :
    exVal ρ s (ts.map (fun t => t.subst x a)) = exVal ρ (Function.update s x (a.eval s)) ts := by
  simp [exVal, termVal, ExpTerm.subst, potVal_subst, Lin.subst_eval, Function.comp_def]

theorem tsVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List (ℕ × List (List Lin))) :
    tsVal (ts.map (fun t => (t.1, t.2.map (fun f => f.map (fun e => e.subst x a))))) ρ s =
      tsVal ts ρ (Function.update s x (a.eval s)) := by
  simp only [tsVal, List.map_map]
  congr 1
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, List.map_map]
  congr 2
  exact List.map_congr_left (fun f _ => facVal_map (fun e _ => Lin.subst_eval e x a ρ s))

theorem lgVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List LgTerm) :
    lgVal (ts.map (fun t => t.subst x a)) ρ s = lgVal ts ρ (Function.update s x (a.eval s)) := by
  simp [lgVal, lgOf, LgTerm.subst, Lin.subst_eval, Function.comp_def]

theorem qVal_subst (B : QPot) (x : ℕ) (a : PExp) (ρ s : Env) :
    qVal (B.subst x a) ρ s = qVal B ρ (Function.update s x (a.eval s)) := by
  simp [qVal, QPot.subst, potVal_subst, exVal_subst, tsVal_subst, lgVal_subst]

theorem exVal_update {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List ExpTerm)
    (h : ts.all (fun t => t.free x) = true) : exVal ρ (Function.update s x v) ts = exVal ρ s ts := by
  simp only [List.all_eq_true] at h
  simp only [exVal]
  congr 1
  refine List.map_congr_left (fun t ht => ?_)
  have ht' := h t ht
  simp only [ExpTerm.free, Bool.and_eq_true, decide_eq_true_eq] at ht'
  simp only [termVal, potVal_update ht'.2, Lin.eval_update, ht'.1, zero_mul, add_zero]

theorem tsVal_update {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List (ℕ × List (List Lin)))
    (h : ts.all (fun t => t.2.all (fun f => f.all (fun e => decide (coeff e.sv x = 0)))) = true) :
    tsVal ts ρ (Function.update s x v) = tsVal ts ρ s := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  simp only [tsVal]
  congr 1
  refine List.map_congr_left (fun t ht => ?_)
  congr 1
  refine congrArg List.prod (List.map_congr_left (fun f hf => facVal_congr (fun e he => ?_)))
  rw [Lin.eval_update, h t ht f hf e he]; simp

theorem lgVal_update {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List LgTerm)
    (h : ts.all (fun t => t.allL (fun e => decide (coeff e.sv x = 0))) = true) :
    lgVal ts ρ (Function.update s x v) = lgVal ts ρ s := by
  simp only [List.all_eq_true, LgTerm.allL, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [lgVal]
  congr 1
  refine List.map_congr_left (fun t ht => ?_)
  simp only [lgOf, Lin.eval_update, (h t ht).1, (h t ht).2]; simp

theorem qVal_update {B : QPot} {x : ℕ} (h : B.free x = true) (v : ℤ)
    (ρ s : Env) : qVal B ρ (Function.update s x v) = qVal B ρ s := by
  simp only [QPot.free, Bool.and_eq_true] at h
  simp [qVal, potVal_update h.1.1.1, exVal_update v ρ s B.ex h.1.1.2, tsVal_update v ρ s B.po h.1.2,
    lgVal_update v ρ s B.lg h.2]

theorem holds_cons_iff (e : Lin) (A : List Lin) (ρ s : Env) :
    holds (e :: A) ρ s ↔ e.eval ρ s ≤ 0 ∧ holds A ρ s := by
  constructor
  · intro h; exact ⟨h e (List.mem_cons_self), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem exitAll_sound {P : List Lin} {w : ℕ} {B A : QPot} {qs : List Quot} {ρ s : Env}
    (hP : holds P ρ s) (hq : QuotsOk qs ρ s) :
    ∀ (gs : List PExp) (cs : List QCert), exitAll P w B A gs cs qs = true →
      gs.all (fun e => decide (e.eval s ≤ 0)) = false → w + qVal B ρ s ≤ qVal A ρ s
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp [exitAll] at h
  | g :: gs, c :: cs, h, hg => by
    simp only [exitAll, Bool.and_eq_true] at h
    by_cases h0 : g.eval s ≤ 0
    · refine exitAll_sound hP hq gs cs h.2 ?_
      simpa [h0] using hg
    · exact qLeQ_sound h.1 ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hP⟩) hq

/-- `qLeQ_sound` without quotients. -/
theorem qLe_sound {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert}
    (h : qLe P w B A c = true) {ρ s : Env} (hP : holds P ρ s) :
    w + qVal B ρ s ≤ qVal A ρ s := qLeQ_sound h hP (quotsOk_nil ρ s)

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

/-- What is assumed of the functions that calls may refer to: each meets its summary
    (`FunSpec`, the assumption of the checker `check` too). -/
def ContractsOk (Φ : ℕ → Cmd ℕ Env) (Γ : List (Option FunCert)) : Prop :=
  ∀ f F, Γ[f]? = some (some F) → FunSpec Φ f F

theorem contractsOk_nil (Φ : ℕ → Cmd ℕ Env) : ContractsOk Φ [] := by
  intro f F h; simp at h

/-- The summary of `f` at one valuation `ρ'` of its logical variables. -/
def FunSpecAt (Φ : ℕ → Cmd ℕ Env) (f : ℕ) (F : FunCert) (ρ' : Env) : Prop :=
  Valid Φ (holds F.pre ρ') (Φ f) (F.cost ρ') (holds F.post ρ') ∧
    (∀ s t n, holds F.pre ρ' s → Exec Φ (Φ f) s t n → ∀ x, x ∉ F.mods → t x = s x)

/-- The value of a rank: its part over the logical variables. -/
def rankVal (rk : Lin) (ρ : Env) : ℤ := dot rk.lv ρ + rk.c

/-- The callees meet their summaries for the caller at the valuation `ρ`: at every valuation,
    except the functions of the caller's recursive group, only where their rank is below the
    caller's rank at `ρ`. -/
def CallsOk (Φ : ℕ → Cmd ℕ Env) (Γ : List (Option FunCert)) (self : Option RecCtx)
    (ρ : Env) : Prop :=
  ∀ f F, Γ[f]? = some (some F) → ∀ ρ' s,
    (∀ grp cur rk, self = some (grp, cur) → grp.lookup f = some rk →
      1 ≤ rankVal cur ρ ∧ dot rk.sv s + rankVal rk ρ' + 1 ≤ rankVal cur ρ) →
    FunSpecAt Φ f F ρ'

theorem rankPos_eval (rk : Lin) (ρ s : Env) : (rankPos rk).eval ρ s = 1 - rankVal rk ρ := by
  simp only [rankPos, Lin.eval, rankVal, dot_vsmul]; simp [dot]; ring

theorem rankDec_eval (rk cur : Lin) (inst : List PExp) (ρ s : Env) :
    (rankDec rk cur inst).eval ρ s =
      dot rk.sv s + rankVal rk (instEnv inst s) - rankVal cur ρ + 1 := by
  have h := Lin.inst_eval rk inst ρ s
  simp only [Lin.eval] at h
  simp only [rankDec, Lin.eval, rankVal, dot_vsmul]
  have : (rk.inst inst).lv = [] := rfl
  rw [this] at h; simp [dot] at h
  linarith

theorem argLin_eval : ∀ (inst : List PExp) (j : ℕ) (ρ s : Env),
    (argLin inst j).eval ρ s = instEnv inst s j
  | [], j, ρ, s => by simp [argLin, Lin.const_eval, instEnv, PExp.eval, dot]
  | p :: ps, 0, ρ, s => by simp [argLin, Lin.eval, instEnv, PExp.eval, dot]
  | p :: ps, j + 1, ρ, s => by
      rw [argLin, argLin_eval ps j ρ s]
      simp [instEnv]

theorem coTerms_val : ∀ (co : List ℕ) (inst : List PExp) (j : ℕ) (ρ s : Env),
    tsVal (coTerms co inst j) ρ s = dotN co (fun i => instEnv inst s (i + j))
  | [], _, _, _, _ => by simp [coTerms, tsVal, dotN]
  | a :: co, inst, j, ρ, s => by
      rw [coTerms, tsVal_cons, coTerms_val co inst (j + 1) ρ s, dotN]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one,
        facVal_one, argLin_eval, Nat.zero_add]
      congr 2
      funext i
      congr 1
      omega

theorem qTerms_val (q : List (ℕ × ℕ × ℕ)) (inst : List PExp) (ρ s : Env) :
    tsVal (qTerms q inst) ρ s = dotQ q (instEnv inst s) := by
  induction q with
  | nil => simp [qTerms, tsVal, dotQ]
  | cons t q ih =>
    obtain ⟨a, i, k⟩ := t
    have := ih
    simp only [qTerms, List.map_cons] at this ⊢
    rw [tsVal_cons, this]
    simp [dotQ, facVal_one, argLin_eval, Nat.mul_assoc]

/-- The value of `B` plus a callee's bound at the arguments. -/
theorem qVal_addCall (B : QPot) (b : SB) (inst : List PExp) (ρ s : Env) :
    qVal (B.addCall b inst) ρ s = qVal B ρ s + b.eval (instEnv inst s) := by
  have h1 : tsVal (coTerms b.co inst 0) ρ s = dotN b.co (instEnv inst s) := by
    rw [coTerms_val]
    rfl
  simp only [qVal, QPot.addCall, potVal, tsVal_append, h1, qTerms_val, SB.eval]
  omega

/-- The value of `B` plus a callee's logarithmic terms at the arguments. -/
theorem qVal_addLg (B : QPot) (lgb : List (ℕ × ℕ)) (inst : List PExp) (ρ s : Env) :
    qVal (B.addLg lgb inst) ρ s =
      qVal B ρ s + (lgb.map (fun t => t.1 * Nat.log 2 (instEnv inst s t.2).toNat)).sum := by
  simp only [qVal, QPot.addLg, lgVal, List.map_append, List.sum_append, List.map_map]
  have : (lgb.map ((fun t => t.q * lgOf t ρ s) ∘ fun t => (⟨t.1, argLin inst t.2, Lin.const 1, 2⟩ : LgTerm))) =
      lgb.map (fun t => t.1 * Nat.log 2 (instEnv inst s t.2).toNat) :=
    List.map_congr_left (fun t _ => by simp [lgOf, argLin_eval, Lin.const_eval])
  rw [this]
  omega

/-- A potential that does not mention the variables of `M` has the same value in two states
    that agree outside `M`. -/
theorem qVal_frame {B : QPot} {ρ t : Env} :
    ∀ {M : List ℕ} {s : Env}, M.all (fun x => B.free x) = true → (∀ x, x ∉ M → t x = s x) →
      qVal B ρ t = qVal B ρ s
  | [], s, _, ht => by
      have : t = s := funext fun x => ht x (by simp)
      rw [this]
  | x :: M, s, hM, ht => by
      simp only [List.all_cons, Bool.and_eq_true] at hM
      have h1 : qVal B ρ (Function.update s x (t x)) = qVal B ρ s := qVal_update hM.1 _ ρ s
      rw [← h1]
      refine qVal_frame hM.2 (fun y hy => ?_)
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx]
        exact ht y (by simp [hyx, hy])

/-! ### Arrays: what assertions see

The arrays are part of the valuation (`arrCode`); `M` names their contents, which the program
never changes (`ArrAgree`). Assertions and potentials are read in `view M cells s`, where the
variable of a cell holds its element of `M` at its index in `s`. -/

/-- The valuation holds the arrays `M`. -/
def ArrAgree (M : ℕ → ℤ → ℤ) (s : Env) : Prop := ∀ a j, s (arrCode a j) = M a j

/-- The value of a cell: its element of `M`, or its quotient. -/
def Cell.val (M : ℕ → ℤ → ℤ) (c : Cell) (s : Env) : ℤ :=
  if c.den.isSome then max 0 (c.idx.eval s) / max 1 (c.denE.eval s) else M c.arr (c.idx.eval s)

/-- The valuation seen by assertions: the variable of a cell holds its element of `M` or its
    quotient. -/
def view (M : ℕ → ℤ → ℤ) (cs : List Cell) (s : Env) : Env := fun v =>
  match cs.find? (fun c => c.code == v) with
  | some c => c.val M s
  | none => s v

/-- The slots of an array property at the index `j`: `j`, then its elements. -/
def ArrPre.env (pr : ArrPre) (M : ℕ → ℤ → ℤ) (j : ℤ) : Env := fun i =>
  match i with
  | 0 => j
  | i + 1 => match pr.elems[i]? with
    | some ao => M ao.1 (j + ao.2)
    | none => 0

/-- The arrays `M` have the property `pr` at every index. -/
def ArrPre.Holds (pr : ArrPre) (ρ : Env) (M : ℕ → ℤ → ℤ) : Prop :=
  ∀ j : ℤ, holds pr.guards ρ (pr.env M j) → pr.fact.eval ρ (pr.env M j) ≤ 0

theorem view_nil (M : ℕ → ℤ → ℤ) (s : Env) : view M [] s = s := by
  funext v; simp [view]

theorem arrBase_le_arrCode (a : ℕ) (j : ℤ) : arrBase ≤ arrCode a j := by
  unfold arrCode; omega

theorem ArrAgree.update {M : ℕ → ℤ → ℤ} {s : Env} (h : ArrAgree M s) {x : ℕ} (hx : x < arrBase)
    (v : ℤ) : ArrAgree M (Function.update s x v) := by
  intro a j
  have : arrCode a j ≠ x := by have := arrBase_le_arrCode a j; omega
  rw [Function.update_of_ne this]; exact h a j

/-- A valuation that agrees with `s` outside variables below `arrBase` holds the same arrays. -/
theorem ArrAgree.frame {M : ℕ → ℤ → ℤ} {s t : Env} (h : ArrAgree M s) {xs : List ℕ}
    (hm : ∀ x ∈ xs, x < arrBase) (ht : ∀ x, x ∉ xs → t x = s x) : ArrAgree M t := by
  intro a j
  rw [ht _ (fun hx => by have := hm _ hx; have := arrBase_le_arrCode a j; omega)]
  exact h a j

theorem find_code {cs : List Cell} (hnd : (cs.map Cell.code).Nodup) {c : Cell} (hc : c ∈ cs) :
    cs.find? (fun c' => c'.code == c.code) = some c := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    by_cases hd : d.code = c.code
    · have : d = c := by
        rcases List.mem_cons.mp hc with h | h
        · exact h.symm
        · exact absurd ⟨c, h, hd.symm⟩ hnd.1
      subst this; simp
    · have hc' : c ∈ cs := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd (by rw [h]) hd
        · exact h
      simp [hd, ih hnd.2 hc']

theorem view_cell (M : ℕ → ℤ → ℤ) {cs : List Cell} (hnd : (cs.map Cell.code).Nodup) {c : Cell}
    (hc : c ∈ cs) (s : Env) : view M cs s c.code = c.val M s := by
  simp only [view, find_code hnd hc]

theorem view_none {M : ℕ → ℤ → ℤ} {cs : List Cell} {s : Env} {v : ℕ}
    (h : cs.find? (fun c => c.code == v) = none) : view M cs s v = s v := by
  simp only [view, h]

theorem find_none {ac : ACtx} {x : ℕ} (h : ac.isCell x = false) :
    ac.cells.find? (fun c => c.code == x) = none := by
  rw [List.find?_eq_none]
  intro c hc
  simp only [ACtx.isCell, List.any_eq_false] at h
  exact h c hc

/-- Coefficients that give no weight to a cell see the same values in the view. -/
theorem dot_noCell {ac : ACtx} {l : List ℤ} (h : ac.noCell l = true) {f g : Env}
    (hfg : ∀ i, ac.cells.find? (fun c => c.code == i) = none → f i = g i) : dot l f = dot l g := by
  apply dot_congr
  intro i
  cases hf : ac.cells.find? (fun c => c.code == i) with
  | none => exact Or.inr (hfg i hf)
  | some c =>
    left
    have hc := List.mem_of_find?_eq_some hf
    have hi : c.code = i := by simpa using List.find?_some hf
    simp only [ACtx.noCell, List.all_eq_true, beq_iff_eq] at h
    rw [← hi]; exact h c hc

theorem dot_view_noCell {ac : ACtx} {l : List ℤ} (h : ac.noCell l = true) (M : ℕ → ℤ → ℤ)
    (s : Env) : dot l (view M ac.cells s) = dot l s :=
  dot_noCell h (fun _ hi => view_none hi)

theorem Lin.eval_view {ac : ACtx} {e : Lin} (h : ac.noCell e.sv = true) (M : ℕ → ℤ → ℤ)
    (ρ s : Env) : e.eval ρ (view M ac.cells s) = e.eval ρ s := by
  simp only [Lin.eval, dot_view_noCell h]

theorem PExp.eval_view {ac : ACtx} {a : PExp} (h : ac.noCell a.sv = true) (M : ℕ → ℤ → ℤ)
    (s : Env) : a.eval (view M ac.cells s) = a.eval s := by
  simp only [PExp.eval, dot_view_noCell h]

theorem PExp.eval_update (a : PExp) (s : Env) (x : ℕ) (v : ℤ) :
    a.eval (Function.update s x v) = a.eval s + coeff a.sv x * (v - s x) := by
  simp only [PExp.eval, dot_update]; ring

theorem PExp.subst_eval (e : PExp) (x : ℕ) (a : PExp) (s : Env) :
    (e.subst x a).eval s = e.eval (Function.update s x (a.eval s)) := by
  simp only [PExp.subst, PExp.eval, dot_vadd, dot_vsmul, dot_unit, dot_update]
  ring

theorem PExp.same_eval {a b : PExp} (h : a.same b = true) (s : Env) : a.eval s = b.eval s := by
  simp only [PExp.same, Bool.and_eq_true, beq_iff_eq] at h
  have := dot_isZero h.1 s
  simp only [dot_vadd, dot_vsmul] at this
  simp only [PExp.eval]
  linarith [h.2]

theorem mem_dep {ac : ACtx} {x : ℕ} {c : Cell} :
    c ∈ ac.dep x ↔ c ∈ ac.cells ∧ (coeff c.idx.sv x ≠ 0 ∨ coeff c.denE.sv x ≠ 0) := by
  simp [ACtx.dep, List.mem_filter]

/-- A form that depends on `x` neither directly nor through a cell keeps its value in the view
    when `x` changes. -/
theorem eval_view_update_free {ac : ACtx} {x : ℕ} {e : Lin} (h : e.freeA ac x = true)
    (M : ℕ → ℤ → ℤ) (ρ s : Env) (v : ℤ) :
    e.eval ρ (view M ac.cells (Function.update s x v)) = e.eval ρ (view M ac.cells s) := by
  simp only [Lin.freeA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hd : dot e.sv (view M ac.cells (Function.update s x v)) = dot e.sv (view M ac.cells s) := by
    apply dot_congr
    intro i
    by_cases hi : coeff e.sv i = 0
    · exact Or.inl hi
    right
    cases hf : ac.cells.find? (fun c => c.code == i) with
    | none =>
      rw [view_none hf, view_none hf]
      have : i ≠ x := by rintro rfl; exact hi h.1
      exact Function.update_of_ne this _ _
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      have hci : c.code = i := by simpa using List.find?_some hf
      simp only [view, hf]
      have hnd : coeff c.idx.sv x = 0 := by
        by_contra hne
        exact hi (by rw [← hci]; exact h.2 c (mem_dep.mpr ⟨hc, Or.inl hne⟩))
      have hnd' : coeff c.denE.sv x = 0 := by
        by_contra hne
        exact hi (by rw [← hci]; exact h.2 c (mem_dep.mpr ⟨hc, Or.inr hne⟩))
      simp only [Cell.val, PExp.eval_update, hnd, hnd', zero_mul, add_zero]
  simp only [Lin.eval, hd]

/-- Valuations that agree outside the distinct points `D`: the value differs by the
    coefficients at `D`. -/
theorem eval_patch (e : Lin) (ρ : Env) : ∀ (D : List ℕ), D.Nodup → ∀ (f g : Env),
    (∀ i, i ∉ D → f i = g i) →
      e.eval ρ f = e.eval ρ g + (D.map (fun d => coeff e.sv d * (f d - g d))).sum
  | [], _, f, g, h => by
      have : f = g := funext fun i => h i (by simp)
      simp [this]
  | d :: D, hnd, f, g, h => by
      rw [List.nodup_cons] at hnd
      have ih := eval_patch e ρ D hnd.2 f (Function.update g d (f d)) (fun i hi => by
        by_cases hid : i = d
        · subst hid; simp
        · rw [Function.update_of_ne hid]; exact h i (by simp [hid, hi]))
      rw [ih, Lin.eval_update]
      have hm : D.map (fun d' => coeff e.sv d' * (f d' - Function.update g d (f d) d')) =
          D.map (fun d' => coeff e.sv d' * (f d' - g d')) :=
        List.map_congr_left (fun d' hd' => by
          have : d' ≠ d := fun h' => hnd.1 (h' ▸ hd')
          rw [Function.update_of_ne this])
      rw [hm]; simp; ring

theorem Lin.move_eval (e : Lin) (c p : ℕ) (k : ℤ) (ρ s : Env) :
    (e.move c p k).eval ρ s = e.eval ρ s + k * (s p - s c) := by
  simp only [Lin.move, Lin.eval, dot_vadd, dot_vsmul, dot_unit]; ring

/-- What moving the coefficient of a cell to its partner adds. -/
def pTerm (ac : ACtx) (x : ℕ) (a : PExp) (e : Lin) (σ : Env) (c : Cell) : ℤ :=
  match ac.partner x a c with
  | some p => coeff e.sv c.code * (σ p.code - σ c.code)
  | none => 0

theorem fold_move_eval (ac : ACtx) (x : ℕ) (a : PExp) (e : Lin) (ρ σ : Env) :
    ∀ (L : List Cell) (acc : Lin),
      (L.foldl (ac.moveStep x a e) acc).eval ρ σ = acc.eval ρ σ + (L.map (pTerm ac x a e σ)).sum
  | [], acc => by simp
  | c :: L, acc => by
      rw [List.foldl_cons, fold_move_eval ac x a e ρ σ L]
      by_cases h0 : coeff e.sv c.code = 0
      · cases hp : ac.partner x a c <;> simp [ACtx.moveStep, pTerm, hp, h0]
      cases hp : ac.partner x a c with
      | none => simp [ACtx.moveStep, pTerm, hp]
      | some p => simp [ACtx.moveStep, pTerm, hp, h0, Lin.move_eval]; ring

/-- **Assignment with cells.** After `x := v` with `v` the value of `a` in the view, a form
    `e` (each cell whose index mentions `x` having a partner) has the value its substitution
    `e.substA` had before. -/
theorem eval_substA {ac : ACtx} (hwf : ac.wf = true) {x : ℕ} (hx : ac.isCell x = false)
    (a : PExp) {e : Lin} (hok : e.substOk ac x a = true) (M : ℕ → ℤ → ℤ) (ρ s : Env) {v : ℤ}
    (hv : v = a.eval (view M ac.cells s)) :
    (e.substA ac x a).eval ρ (view M ac.cells s) =
      e.eval ρ (view M ac.cells (Function.update s x v)) := by
  simp only [ACtx.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨hnd, hidx⟩ := hwf
  simp only [Lin.substOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isSome_iff_exists] at hok
  set σ := view M ac.cells s with hσ
  set τ := view M ac.cells (Function.update s x v) with hτ
  have hxσ : ∀ c ∈ ac.cells, c.code ≠ x := by
    intro c hc hcx
    simp only [ACtx.isCell, List.any_eq_false] at hx
    exact hx c hc (by simp [hcx])
  -- the left side
  rw [Lin.substA, Lin.subst_eval, fold_move_eval, ← hv]
  -- the right side, by the points where the view changes
  have hDnd : ((ac.dep x).map Cell.code).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd
  have hagree : ∀ i, i ∉ (ac.dep x).map Cell.code → τ i = Function.update σ x v i := by
    intro i hi
    cases hf : ac.cells.find? (fun c => c.code == i) with
    | none =>
      rw [hτ, view_none hf]
      by_cases hix : i = x
      · subst hix; simp
      · rw [Function.update_of_ne hix, Function.update_of_ne hix, hσ, view_none hf]
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      have hci : c.code = i := by simpa using List.find?_some hf
      have hix : i ≠ x := by rw [← hci]; exact hxσ c hc
      rw [Function.update_of_ne hix, hτ, hσ]
      simp only [view, hf]
      have h0 : coeff c.idx.sv x = 0 := by
        by_contra hne
        exact hi (List.mem_map.mpr ⟨c, mem_dep.mpr ⟨hc, Or.inl hne⟩, hci⟩)
      have h0' : coeff c.denE.sv x = 0 := by
        by_contra hne
        exact hi (List.mem_map.mpr ⟨c, mem_dep.mpr ⟨hc, Or.inr hne⟩, hci⟩)
      simp only [Cell.val, PExp.eval_update, h0, h0', zero_mul, add_zero]
  rw [eval_patch e ρ _ hDnd τ (Function.update σ x v) hagree, List.map_map]
  congr 2
  refine List.map_congr_left (fun c hc => ?_)
  obtain ⟨hcm, hcx⟩ := mem_dep.mp hc
  simp only [Function.comp, pTerm]
  rcases hok c hc with h0 | ⟨p, hp⟩
  · rw [h0]; cases ac.partner x a c <;> simp
  simp only [hp]
  have hpm := List.mem_of_find?_eq_some hp
  have hpp := List.find?_some hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hpp
  have e1 : Function.update σ x v c.code = σ c.code := Function.update_of_ne (hxσ c hcm) _ _
  have e2 : Function.update σ x v p.code = σ p.code := Function.update_of_ne (hxσ p hpm) _ _
  have e3 : τ c.code = σ p.code := by
    rw [hτ, view_cell M hnd hcm, hσ, view_cell M hnd hpm]
    -- a form without cells after the assignment is its substitution before it
    have hsub : ∀ (f : PExp), ac.noCell f.sv = true → ∀ (g : PExp), ac.noCell g.sv = true →
        (f.subst x a).same g = true → f.eval (Function.update s x v) = g.eval s := by
      intro f hf g hg hfg
      have i1 : f.eval (Function.update s x v) = f.eval (Function.update σ x v) := by
        simp only [PExp.eval]
        congr 1
        refine dot_noCell hf (fun i hi => ?_)
        by_cases hix : i = x
        · subst hix; simp
        · rw [Function.update_of_ne hix, Function.update_of_ne hix, hσ, view_none hi]
      rw [i1, hv, ← PExp.subst_eval, PExp.same_eval hfg, PExp.eval_view hg]
    have n1 := hidx c hcm
    have n2 := hidx p hpm
    simp only [Cell.val, hsub _ n1.1 _ n2.1 hpp.1.1.2, hsub _ n1.2 _ n2.2 hpp.2, hpp.1.2, hpp.1.1.1]
  rw [e1, e2, e3]

theorem posSum_mapL {f : Lin → Lin} {p : Lin → Bool} {es : List Lin} (h : es.all p = true)
    {ρ σ τ : Env} (hf : ∀ e, p e = true → (f e).eval ρ σ = e.eval ρ τ) :
    posSum (es.map f) ρ σ = posSum es ρ τ := by
  simp only [List.all_eq_true] at h
  simp only [posSum, List.map_map]
  congr 1
  exact List.map_congr_left (fun e he => by simp [hf e (h e he)])

/-- A potential whose forms are each replaced by one of the same value. -/
theorem qVal_mapL {f : Lin → Lin} {p : Lin → Bool} {A : QPot} (hA : A.allL p = true)
    {ρ σ τ : Env} (hf : ∀ e, p e = true → (f e).eval ρ σ = e.eval ρ τ) :
    qVal (A.mapL f) ρ σ = qVal A ρ τ := by
  simp only [QPot.allL, Bool.and_eq_true, List.all_eq_true] at hA
  obtain ⟨⟨⟨hb, hx⟩, hp⟩, hl⟩ := hA
  have h4 : lgVal (A.lg.map (fun t => t.mapL f)) ρ σ = lgVal A.lg ρ τ := by
    simp only [lgVal, List.map_map]
    congr 1
    refine List.map_congr_left (fun t ht => ?_)
    have h2 := hl t ht
    simp only [LgTerm.allL, Bool.and_eq_true] at h2
    simp [Function.comp, lgOf, LgTerm.mapL, hf _ h2.1, hf _ h2.2]
  have h1 : potVal ⟨A.base.k, A.base.es.map f⟩ ρ σ = potVal A.base ρ τ := by
    simp only [potVal]
    rw [posSum_mapL (List.all_eq_true.mpr hb) hf]
  have h2 : exVal ρ σ (A.ex.map (fun t => (⟨t.b, f t.e, ⟨t.p.k, t.p.es.map f⟩⟩ : ExpTerm))) =
      exVal ρ τ A.ex := by
    simp only [exVal, List.map_map]
    congr 1
    refine List.map_congr_left (fun t ht => ?_)
    obtain ⟨he, hpe⟩ := hx t ht
    simp only [Function.comp, termVal, potVal]
    rw [hf _ he, posSum_mapL (List.all_eq_true.mpr hpe) hf]
  have h3 : tsVal (A.po.map (fun t => (t.1, t.2.map (fun g => g.map f)))) ρ σ = tsVal A.po ρ τ := by
    simp only [tsVal, List.map_map]
    congr 1
    refine List.map_congr_left (fun t ht => ?_)
    have : ∀ g ∈ t.2, facVal (g.map f) ρ σ = facVal g ρ τ :=
      fun g hg => facVal_map (fun e he => hf e (hp t ht g hg e he))
    simp only [Function.comp, List.map_map]
    congr 2
    exact List.map_congr_left this
  simp only [qVal, QPot.mapL, h1, h2, h3, h4]

/-- A potential whose forms each have the same value in two valuations. -/
theorem qVal_congrL {p : Lin → Bool} {A : QPot} (hA : A.allL p = true) {ρ σ τ : Env}
    (hf : ∀ e, p e = true → e.eval ρ σ = e.eval ρ τ) : qVal A ρ σ = qVal A ρ τ := by
  have := qVal_mapL (f := id) hA hf
  rw [← this]
  rcases A with ⟨⟨k, es⟩, ex, po, lg⟩
  simp [QPot.mapL, LgTerm.mapL]

/-- Forms free of every variable of `xs`, valuations that agree outside `xs`. -/
theorem eval_view_frame {ac : ACtx} {xs : List ℕ} {e : Lin}
    (he : ∀ x ∈ xs, e.freeA ac x = true) (M : ℕ → ℤ → ℤ) (ρ : Env) {s t : Env}
    (ht : ∀ x, x ∉ xs → t x = s x) :
    e.eval ρ (view M ac.cells t) = e.eval ρ (view M ac.cells s) := by
  have hfree : ∀ x ∈ xs, coeff e.sv x = 0 ∧ ∀ c ∈ ac.dep x, coeff e.sv c.code = 0 := by
    intro x hx
    have := he x hx
    simp only [Lin.freeA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact this
  have hd : dot e.sv (view M ac.cells t) = dot e.sv (view M ac.cells s) := by
    apply dot_congr
    intro i
    by_cases hi : coeff e.sv i = 0
    · exact Or.inl hi
    right
    cases hf : ac.cells.find? (fun c => c.code == i) with
    | none =>
      rw [view_none hf, view_none hf]
      exact ht i (fun hx => hi (hfree i hx).1)
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      have hci : c.code = i := by simpa using List.find?_some hf
      simp only [view, hf]
      have h1 : c.idx.eval t = c.idx.eval s := by
        simp only [PExp.eval]
        congr 1
        apply dot_congr
        intro k
        by_cases hk : coeff c.idx.sv k = 0
        · exact Or.inl hk
        right
        exact ht k (fun hx => hi (by rw [← hci]; exact (hfree k hx).2 c (mem_dep.mpr ⟨hc, Or.inl hk⟩)))
      have h2 : c.denE.eval t = c.denE.eval s := by
        simp only [PExp.eval]
        congr 1
        apply dot_congr
        intro k
        by_cases hk : coeff c.denE.sv k = 0
        · exact Or.inl hk
        right
        exact ht k (fun hx => hi (by rw [← hci]; exact (hfree k hx).2 c (mem_dep.mpr ⟨hc, Or.inr hk⟩)))
      simp only [Cell.val, h1, h2]
  simp only [Lin.eval, hd]

theorem holds_frameOfA {ac : ACtx} {xs : List ℕ} {P : List Lin} {M : ℕ → ℤ → ℤ} {ρ s t : Env}
    (hP : holds P ρ (view M ac.cells s)) (ht : ∀ x, x ∉ xs → t x = s x) :
    holds (frameOfA ac xs P) ρ (view M ac.cells t) := by
  intro e he
  simp only [frameOfA, List.mem_filter, List.all_eq_true] at he
  rw [eval_view_frame he.2 M ρ ht]
  exact hP e he.1

theorem qVal_frameA {ac : ACtx} {xs : List ℕ} {B : QPot} {M : ℕ → ℤ → ℤ} {ρ s t : Env}
    (hB : ∀ x ∈ xs, B.allL (Lin.freeA ac x) = true) (ht : ∀ x, x ∉ xs → t x = s x) :
    qVal B ρ (view M ac.cells t) = qVal B ρ (view M ac.cells s) := by
  have hall : B.allL (fun e => xs.all (fun x => e.freeA ac x)) = true := by
    have h' : ∀ x ∈ xs, _ := hB
    simp only [QPot.allL, LgTerm.allL, Bool.and_eq_true, List.all_eq_true] at h' ⊢
    exact ⟨⟨⟨fun e he x hx => (h' x hx).1.1.1 e he,
      fun u hu => ⟨fun x hx => ((h' x hx).1.1.2 u hu).1, fun e he x hx => ((h' x hx).1.1.2 u hu).2 e he⟩⟩,
      fun u hu g hg e he x hx => (h' x hx).1.2 u hu g hg e he⟩,
      fun u hu => ⟨fun x hx => ((h' x hx).2 u hu).1, fun x hx => ((h' x hx).2 u hu).2⟩⟩
  exact qVal_congrL hall (fun e he => eval_view_frame (by simpa [List.all_eq_true] using he) M ρ ht)

theorem instEnv_view {ac : ACtx} {inst : List PExp} (h : ∀ a ∈ inst, ac.noCell a.sv = true)
    (M : ℕ → ℤ → ℤ) (s : Env) : instEnv inst (view M ac.cells s) = instEnv inst s := by
  funext j
  simp only [instEnv, List.getD_eq_getElem?_getD]
  cases hj : inst[j]? with
  | none => simp [PExp.eval, dot]
  | some a => simp only [Option.getD_some]; exact PExp.eval_view (h a (List.mem_of_getElem? hj)) M s

theorem Lin.slots_eval (f : Lin) (σl : List PExp) (ρ s : Env) :
    (f.slots σl).eval ρ s = f.eval ρ (instEnv σl s) := by
  have := instLv_eval f.sv σl s
  simp only [Lin.slots, Lin.eval, PExp.eval] at this ⊢
  linarith

/-- The slots of an accepted instance of an array property are its index and its elements. -/
theorem slots_env {ac : ACtx} (hnd : (ac.cells.map Cell.code).Nodup) {pr : ArrPre} {t : PExp}
    {cs : List ℕ} (ht : ac.noCell t.sv = true) (hsl : slotsOk ac pr t cs = true)
    (M : ℕ → ℤ → ℤ) (s : Env) :
    instEnv (slotExps t cs) (view M ac.cells s) = pr.env M (t.eval s) := by
  simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsl
  obtain ⟨hlen, hall⟩ := hsl
  funext i
  cases i with
  | zero => simp [instEnv, slotExps, ArrPre.env, PExp.eval_view ht]
  | succ m =>
    simp only [ArrPre.env]
    cases hm : pr.elems[m]? with
    | none =>
      have hge : cs.length ≤ m := by rw [hlen]; exact List.getElem?_eq_none_iff.mp hm
      simp [instEnv, slotExps, List.getElem?_eq_none hge, PExp.eval, dot]
    | some ao =>
      have hlt : m < pr.elems.length := (List.getElem?_eq_some_iff.mp hm).1
      have hao : pr.elems[m] = ao := (List.getElem?_eq_some_iff.mp hm).2
      have hm' : m < cs.length := by rw [hlen]; exact hlt
      have hz : (cs[m], ao) ∈ cs.zip pr.elems := by
        have := List.getElem_mem (l := cs.zip pr.elems) (n := m) (by simp [hlen]; omega)
        rwa [List.getElem_zip, hao] at this
      obtain ⟨c, hc, hcond⟩ := List.any_eq_true.mp (hall _ hz)
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨hden, hcode⟩, harr⟩, hsame⟩ := hcond
      have : instEnv (slotExps t cs) (view M ac.cells s) (m + 1) = view M ac.cells s cs[m] := by
        simp [instEnv, slotExps, List.getElem?_eq_getElem hm', PExp.eval, dot_unit]
      rw [this, ← hcode, view_cell M hnd hc, Cell.val, ite_eq_right (by simpa using hden), harr, PExp.same_eval hsame]
      simp only [PExp.eval]
      ring_nf

/-- In the view, the variables of the quotient cells hold their quotients. -/
theorem quots_view {ac : ACtx} (hwf : ac.wf = true) (ρ : Env) (M : ℕ → ℤ → ℤ) (s : Env) :
    QuotsOk ac.quots ρ (view M ac.cells s) := by
  intro z hz
  simp only [ACtx.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨hnd, hidx⟩ := hwf
  simp only [ACtx.quots, List.mem_filterMap, Option.map_eq_some_iff] at hz
  obtain ⟨c, hc, d, hd, rfl⟩ := hz
  have hn := hidx c hc
  have hdE : c.denE = d := by simp [Cell.denE, hd]
  rw [hdE] at hn
  simp only [PExp.toLin_eval]
  rw [view_cell M hnd hc, PExp.eval_view hn.1, PExp.eval_view hn.2]
  simp [Cell.val, hd, Cell.denE]

theorem Lin.var_eval (v : ℕ) (ρ s : Env) : (Lin.var v).eval ρ s = s v := by
  simp [Lin.var, Lin.eval, dot_unit, dot]

theorem ACtx.quot_mem {ac : ACtx} {c : ℕ} {z : Quot} (h : ac.quot c = some z) : z ∈ ac.quots :=
  List.mem_of_find?_eq_some h

/-- **Soundness of the facts about quotients.** -/
theorem QuotRule.fact_sound {ac : ACtx} {P : List Lin} {r : QuotRule} {f : Lin}
    (h : r.fact ac P = some f) {ρ s : Env} (hP : holds P ρ s) (hq : QuotsOk ac.quots ρ s) :
    f.eval ρ s ≤ 0 := by
  cases r with
  | nonneg c =>
    simp only [QuotRule.fact, Option.map_eq_some_iff] at h
    obtain ⟨z, hz, rfl⟩ := h
    rw [Lin.smul_eval, Lin.var_eval, hq z (ACtx.quot_mem hz)]
    have : 0 ≤ max 0 (z.e.eval ρ s) / max 1 (z.d.eval ρ s) :=
      Int.ediv_nonneg (le_max_left _ _) (by have := le_max_left 1 (z.d.eval ρ s); omega)
    linarith
  | le c c' a k c₁ c₂ c₃ c₄ =>
    simp only [QuotRule.fact] at h
    split at h
    · next z y hz hy =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
        have h1 := entails1_sound h1 hP
        have h2 := entails1_sound h2 hP
        have h3 := entails1_sound h3 hP
        have h4 := entails1_sound h4 hP
        have hvz := hq z (ACtx.quot_mem hz)
        have hvy := hq y (ACtx.quot_mem hy)
        simp only [Option.some.injEq] at h
        subst h
        simp only [Lin.add_eval, Lin.smul_eval, Lin.var_eval, Lin.const_eval] at h1 h2 h3 h4 ⊢
        set X := max 0 (z.e.eval ρ s) with hX
        set D := max 1 (z.d.eval ρ s) with hD
        have hD1 : 1 ≤ D := le_max_left _ _
        have hDd : z.d.eval ρ s ≤ D := le_max_right _ _
        have hX0 : 0 ≤ X := le_max_left _ _
        have hqz : s z.q * D ≤ X := by rw [hvz]; exact Int.ediv_mul_le _ (by omega)
        have hz0 : 0 ≤ s z.q := by rw [hvz]; exact Int.ediv_nonneg hX0 (by omega)
        have hd1 : 1 ≤ y.d.eval ρ s := by linarith
        have hXy : X + (k : ℤ) * y.d.eval ρ s ≤ y.e.eval ρ s := by
          rcases max_choice 0 (z.e.eval ρ s) with hm | hm <;> rw [hX, hm] <;> linarith
        have hy0 : 0 ≤ y.e.eval ρ s := by
          have : 0 ≤ (k : ℤ) * y.d.eval ρ s := by positivity
          linarith
        have key : ((a : ℤ) * s z.q + k) * y.d.eval ρ s ≤ y.e.eval ρ s := by
          have : s z.q * ((a : ℤ) * y.d.eval ρ s) ≤ s z.q * D :=
            mul_le_mul_of_nonneg_left (by linarith) hz0
          nlinarith
        have : (a : ℤ) * s z.q + k ≤ s y.q := by
          rw [hvy, max_eq_right hy0, max_eq_right hd1]
          exact (Int.le_ediv_iff_mul_le (by omega)).mpr key
        linarith
      · simp at h
    · simp at h
  | ub c k c₁ =>
    simp only [QuotRule.fact] at h
    split at h
    · next z hz =>
      split at h
      · next h1 =>
        have h1 := entails1_sound h1 hP
        have hvz := hq z (ACtx.quot_mem hz)
        simp only [Option.some.injEq] at h
        subst h
        simp only [Lin.add_eval, Lin.smul_eval, Lin.var_eval, Lin.const_eval] at h1 ⊢
        have hlt : max 0 (z.e.eval ρ s) < ((k : ℤ) + 1) * max 1 (z.d.eval ρ s) := by
          have a1 := le_max_left 1 (z.d.eval ρ s)
          have a2 := le_max_right 1 (z.d.eval ρ s)
          have hk : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
          have a3 := mul_le_mul_of_nonneg_left a2 hk
          have a4 := mul_le_mul_of_nonneg_left a1 hk
          have hk' : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
          exact max_lt (by linarith) (by linarith)
        have : s z.q < (k : ℤ) + 1 := by
          rw [hvz]
          exact Int.ediv_lt_of_lt_mul (by have := le_max_left 1 (z.d.eval ρ s); omega) hlt
        linarith
      · simp at h
    · simp at h
  | mul c a c₁ c₂ =>
    simp only [QuotRule.fact] at h
    split at h
    · next z hz =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        have h1 := entails1_sound hc.1 hP
        have h2 := entails1_sound hc.2 hP
        have hvz := hq z (ACtx.quot_mem hz)
        simp only [Option.some.injEq] at h
        subst h
        simp only [Lin.add_eval, Lin.smul_eval, Lin.var_eval, Lin.const_eval] at h1 h2 ⊢
        rw [max_eq_right (by linarith)] at hvz
        have a1 := le_max_left 1 (z.d.eval ρ s)
        have a2 := le_max_right 1 (z.d.eval ρ s)
        have hz0 : 0 ≤ s z.q := by rw [hvz]; exact Int.ediv_nonneg (by linarith) (by omega)
        have hqz : s z.q * max 1 (z.d.eval ρ s) ≤ z.e.eval ρ s := by
          rw [hvz]; exact Int.ediv_mul_le _ (by omega)
        have := mul_le_mul_of_nonneg_left (show (a : ℤ) ≤ max 1 (z.d.eval ρ s) by linarith) hz0
        linarith
      · simp at h
    · simp at h

theorem quotFactsOf_sound {ac : ACtx} {P : List Lin} {ρ s : Env} (hP : holds P ρ s)
    (hq : QuotsOk ac.quots ρ s) :
    ∀ (rs : List QuotRule) (F : List Lin), quotFactsOf ac P rs = some F → holds F ρ s
  | [], F, h => by
    simp only [quotFactsOf, Option.some.injEq] at h
    subst h
    intro e he; simp at he
  | r :: rs, F, h => by
    simp only [quotFactsOf] at h
    split at h
    · next f G hf hG =>
      simp only [Option.some.injEq] at h
      subst h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact QuotRule.fact_sound hf hP hq
      · exact quotFactsOf_sound hP hq rs G hG e he
    · simp at h

/-- **Soundness of certificates with potentials and arrays**, with a function that may call
    itself (`self`): the callees' summaries are needed only at the valuations where the checker
    shows the rank falls (`CallsOk`). The arrays are `M` and have the properties the function
    assumes; assertions and potentials are read in the view of the cells. -/
theorem checkPotA_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} {ac : ACtx}
    (hwf : ac.wf = true) (self : Option RecCtx) (c : PCmd) :
    ∀ (P : List Lin) (A : QPot) (Q : List Lin) (B : QPot), checkPotR ac self Γ P A c Q B = true →
      ∀ ρ (M : ℕ → ℤ → ℤ), CallsOk Φ Γ self ρ → (∀ pr ∈ ac.pres, pr.Holds ρ M) →
      ValidPot Φ (fun s => ArrAgree M s ∧ holds P ρ (view M ac.cells s))
        (fun s => qVal A ρ (view M ac.cells s)) c.toCmd
        (fun t => ArrAgree M t ∧ holds Q ρ (view M ac.cells t))
        (fun t => qVal B ρ (view M ac.cells t)) := by
  have hwf' := hwf
  simp only [ACtx.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf'
  obtain ⟨hnd, _⟩ := hwf'
  induction c with
  | skip cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    exact validPot_conseq (fun s hs => ⟨hs, by have := qLeQ_sound hle hs.2 (quots_view hwf ρ M _); omega⟩)
      (validPot_skip _ _) (fun t ht => ⟨ht, le_refl _⟩)
  | assign w x a cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hx, hxc⟩, ha⟩, hQok⟩, hBok⟩, rfl⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    subst ht
    have hv : a.eval s = a.eval (view M ac.cells s) := (PExp.eval_view ha M s).symm
    refine ⟨⟨hs.1.update hx _, fun e he => ?_⟩, ?_⟩
    · have := hs.2 (e.substA ac x a) (List.mem_map.mpr ⟨e, he, rfl⟩)
      rwa [eval_substA hwf hxc a (hQok e he) M ρ s hv] at this
    · have := qLeQ_sound hle hs.2 (quots_view hwf ρ M _)
      rwa [qVal_mapL hBok (fun e he => eval_substA hwf hxc a he M ρ s hv)] at this
  | havoc w x cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hx, _⟩, rfl⟩, hQx⟩, hBx⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨v, rfl⟩ := ht
    refine ⟨⟨hs.1.update hx _, fun e he => ?_⟩, ?_⟩
    · rw [eval_view_update_free (hQx e he)]; exact hs.2 e he
    · have := qLeQ_sound hle hs.2 (quots_view hwf ρ M _)
      rwa [qVal_congrL hBx (fun e he => eval_view_update_free he M ρ s v)]
  | seq c₁ mid midPot c₂ ih₁ ih₂ =>
    intro P A Q B h ρ M hΓ hpre
    simp only [checkPotR, Bool.and_eq_true] at h
    exact validPot_seq (ih₁ _ _ _ _ h.1 ρ M hΓ hpre) (ih₂ _ _ _ _ h.2 ρ M hΓ hpre)
  | ite w g A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ M hΓ hpre
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hg, h₁⟩, h₂⟩, hl₁⟩, hl₂⟩ := h
    have gv : ∀ s, g.eval (view M ac.cells s) = g.eval s := fun s => PExp.eval_view hg M s
    refine validPot_ite (A₁ := fun s => qVal A₁ ρ (view M ac.cells s))
      (A₂ := fun s => qVal A₂ ρ (view M ac.cells s))
      (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih₁ _ _ _ _ h₁ ρ M hΓ hpre)
        (fun t ht => ⟨ht, le_refl _⟩))
      (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ M hΓ hpre)
        (fun t ht => ⟨ht, le_refl _⟩))
      (fun s hs => ⟨fun hb => ?_, fun hb => ?_⟩)
    · refine ⟨hs.1.1, ?_⟩
      rw [holds_cons_iff, PExp.toLin_eval, gv]
      exact ⟨by simpa using hs.2, hs.1.2⟩
    · refine ⟨hs.1.1, ?_⟩
      rw [holds_cons_iff, PExp.negLin_eval, gv]
      have := hs.2
      simp only [decide_eq_false_iff_not, not_le] at this
      exact ⟨by omega, hs.1.2⟩
    · simp only [decide_eq_true_eq] at hb
      exact qLeQ_sound hl₁ ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval, gv]; exact hb, hs.2⟩) (quots_view hwf ρ M _)
    · simp only [decide_eq_false_iff_not, not_le] at hb
      exact qLeQ_sound hl₂
        ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval, gv]; omega, hs.2⟩) (quots_view hwf ρ M _)
  | «while» w g Ab certTest certExit body ih =>
    intro P A Q B h ρ M hΓ hpre
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hg, rfl⟩, hb⟩, ht⟩, he⟩ := h
    have gv : ∀ s, g.eval (view M ac.cells s) = g.eval s := fun s => PExp.eval_view hg M s
    refine validPot_conseq (fun s hs => ⟨hs, le_refl _⟩)
      (validPot_while (Ab := fun s => qVal Ab ρ (view M ac.cells s))
        (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih _ _ _ _ hb ρ M hΓ hpre)
          (fun t h => ⟨h, le_refl _⟩)) ?_ ?_) (fun t h => ⟨?_, le_refl _⟩)
    · refine ⟨hs.1.1, ?_⟩
      rw [holds_cons_iff, PExp.toLin_eval, gv]
      exact ⟨by simpa using hs.2, hs.1.2⟩
    · intro s hs hg'
      simp only [decide_eq_true_eq] at hg'
      exact qLeQ_sound ht ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval, gv]; exact hg', hs.2⟩) (quots_view hwf ρ M _)
    · intro s hs hg'
      simp only [decide_eq_false_iff_not, not_le] at hg'
      exact qLeQ_sound he ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval, gv]; omega, hs.2⟩) (quots_view hwf ρ M _)
    · obtain ⟨hI, hg'⟩ := h
      simp only [decide_eq_false_iff_not, not_le] at hg'
      exact ⟨hI.1, (holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval, gv]; omega, hI.2⟩⟩
  | havocC w x cs cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hx, _⟩, hcs⟩, rfl⟩, hPx⟩, hAx⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨v, rfl, hcs'⟩ := ht
    have hQ : holds (P ++ cs.map PExp.toLin) ρ (view M ac.cells (Function.update s x v)) := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rw [eval_view_update_free (hPx e he)]; exact hs.2 e he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hcs'
        rw [PExp.toLin_eval, PExp.eval_view (hcs g hg)]; exact hcs' g hg
    refine ⟨⟨hs.1.update hx _, hQ⟩, ?_⟩
    have := qLeQ_sound hle hQ (quots_view hwf ρ M _)
    rwa [qVal_congrL hAx (fun e he => eval_view_update_free he M ρ s v)] at this
  | assume w cs cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hcs, rfl⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨rfl, hcs'⟩ := ht
    have hQ : holds (P ++ cs.map PExp.toLin) ρ (view M ac.cells t) := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hs.2 e he
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hcs'
        rw [PExp.toLin_eval, PExp.eval_view (hcs g hg)]; exact hcs' g hg
    exact ⟨⟨hs.1, hQ⟩, qLeQ_sound hle hQ (quots_view hwf ρ M _)⟩
  | whileAnd w gs Ab certTest certsExit body ih =>
    intro P A Q B h ρ M hΓ hpre
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hgs, rfl⟩, hb⟩, ht⟩, he⟩ := h
    simp only [List.all_eq_true] at hgs
    have gv : ∀ s, ∀ g ∈ gs, g.eval (view M ac.cells s) = g.eval s :=
      fun s g hg => PExp.eval_view (hgs g hg) M s
    have hE : ∀ s, gs.all (fun e => decide (e.eval (view M ac.cells s) ≤ 0)) =
        gs.all (fun e => decide (e.eval s ≤ 0)) := by
      intro s
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun h g hg => by rw [← gv s g hg]; exact h g hg,
        fun h g hg => by rw [gv s g hg]; exact h g hg⟩
    have hG : ∀ s, holds Q ρ (view M ac.cells s) → gs.all (fun e => decide (e.eval s ≤ 0)) = true →
        holds (gs.map PExp.toLin ++ Q) ρ (view M ac.cells s) := by
      intro s hs hg e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp he
        simp only [List.all_eq_true, decide_eq_true_eq] at hg
        rw [PExp.toLin_eval, gv s g hg']; exact hg g hg'
      · exact hs e he
    refine validPot_conseq (fun s hs => ⟨hs, le_refl _⟩)
      (validPot_while (Ab := fun s => qVal Ab ρ (view M ac.cells s))
        (validPot_conseq (fun s hs => ⟨⟨hs.1.1, hG s hs.1.2 hs.2⟩, le_refl _⟩)
          (ih _ _ _ _ hb ρ M hΓ hpre) (fun t h => ⟨h, le_refl _⟩))
        (fun s hs hg => qLeQ_sound ht (hG s hs.2 hg) (quots_view hwf ρ M _))
        (fun s hs hg => exitAll_sound hs.2 (quots_view hwf ρ M s) gs certsExit he (by rw [hE]; exact hg)))
      (fun t h => ⟨h.1, le_refl _⟩)
  | iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ M hΓ hpre
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hg, hs⟩, h₁⟩, h₂⟩, hl₁⟩, hl₂⟩ := h
    have gv : ∀ s, g.eval (view M ac.cells s) = g.eval s := fun s => PExp.eval_view hg M s
    have pre₁ : ∀ s, holds P ρ (view M ac.cells s) → g.eval s ≤ 0 → 0 ≤ g.eval s →
        holds (nonnegLin g :: g.toLin :: P) ρ (view M ac.cells s) := by
      intro s hP hb hb'
      rw [holds_cons, holds_cons, nonnegLin_eval, PExp.toLin_eval, gv]
      exact ⟨by linarith, hb, hP⟩
    have pre₂ : ∀ s, holds P ρ (view M ac.cells s) → g.eval s ≠ 0 →
        holds (eqElse g sgn ++ P) ρ (view M ac.cells s) :=
      fun s hP hne => holds_eqElse hs hP (by rw [gv]; exact hne)
    refine validPot_ite
      (A₁ := fun s => if 0 ≤ g.eval s then qVal A₁ ρ (view M ac.cells s)
        else qVal A₂ ρ (view M ac.cells s))
      (A₂ := fun s => qVal A₂ ρ (view M ac.cells s))
      (validPot_ite (A₁ := fun s => qVal A₁ ρ (view M ac.cells s))
        (A₂ := fun s => qVal A₂ ρ (view M ac.cells s))
        (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₁ _ _ _ _ h₁ ρ M hΓ hpre)
          (fun t ht => ⟨ht, le_refl _⟩))
        (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ M hΓ hpre)
          (fun t ht => ⟨ht, le_refl _⟩))
        (fun s _ => ⟨fun hb => ?_, fun hb => ?_⟩))
      (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ M hΓ hpre)
        (fun t ht => ⟨ht, le_refl _⟩))
      (fun s hP => ⟨fun hb => ?_, fun hb => ?_⟩)
    · obtain ⟨⟨hP, hb⟩, hb'⟩ := hs'
      simp only [decide_eq_true_eq] at hb hb'
      exact ⟨hP.1, pre₁ s hP.2 hb hb'⟩
    · obtain ⟨⟨hP, _⟩, hb'⟩ := hs'
      simp only [decide_eq_false_iff_not] at hb'
      exact ⟨hP.1, pre₂ s hP.2 (by omega)⟩
    · simp only [decide_eq_true_eq] at hb
      simp [hb]
    · simp only [decide_eq_false_iff_not] at hb
      simp [hb]
    · obtain ⟨hP, hb⟩ := hs'
      simp only [decide_eq_false_iff_not] at hb
      exact ⟨hP.1, pre₂ s hP.2 (by omega)⟩
    · simp only [decide_eq_true_eq] at hb
      by_cases h0 : 0 ≤ g.eval s
      · simp only [h0, ↓reduceIte]
        exact qLeQ_sound hl₁ (pre₁ s hP.2 hb h0) (quots_view hwf ρ M _)
      · simp only [h0, ↓reduceIte]
        exact qLeQ_sound hl₂ (pre₂ s hP.2 (by omega)) (quots_view hwf ρ M _)
    · simp only [decide_eq_false_iff_not] at hb
      exact qLeQ_sound hl₂ (pre₂ s hP.2 (by omega)) (quots_view hwf ρ M _)
  | call w f inst preCerts cert =>
    intro P A Q B h ρ M hΓ _ s hs
    simp only [checkPotR] at h
    split at h
    · next F hF =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨hinst, hgc⟩, hmods⟩, hpreC⟩, rfl⟩, hfree⟩, hle⟩ := h
      -- the goals mention no cell: they hold of the valuation itself
      have hgoals : holds (F.pre.map (fun e => e.inst (instX F inst)) ++ rankGoals self f (instX F inst)) ρ s := by
        intro e he
        have := entailsAll_sound hpreC hs.2 e he
        rwa [Lin.eval_view (hgc e he)] at this
      have hA := qLeQ_sound hle hs.2 (quots_view hwf ρ M _)
      rw [qVal_addLg, qVal_addCall, instEnv_view hinst] at hA
      have hcost : F.cost (instEnv (instX F inst) s) = F.bound.eval (instEnv (instX F inst) s) +
          (F.lgb.map (fun t => t.1 * Nat.log 2 (instEnv (instX F inst) s t.2).toNat)).sum := rfl
      have hrank : ∀ grp cur rk, self = some (grp, cur) → grp.lookup f = some rk →
          1 ≤ rankVal cur ρ ∧ dot rk.sv s + rankVal rk (instEnv (instX F inst) s) + 1 ≤ rankVal cur ρ := by
        intro grp cur rk hself hlook
        have hg : rankGoals self f (instX F inst) = [rankPos cur, rankDec rk cur (instX F inst)] := by
          subst hself; simp [rankGoals, hlook]
        have h1 := hgoals (rankPos cur) (List.mem_append_right _ (by rw [hg]; simp))
        have h2 := hgoals (rankDec rk cur (instX F inst)) (List.mem_append_right _ (by rw [hg]; simp))
        rw [rankPos_eval] at h1
        rw [rankDec_eval] at h2
        constructor <;> omega
      obtain ⟨hV, hfr⟩ := hΓ f F hF (instEnv (instX F inst) s) s hrank
      have pre_at : holds F.pre (instEnv (instX F inst) s) s := by
        intro e he
        have := hgoals (e.inst (instX F inst)) (List.mem_append_left _ (List.mem_map_of_mem he))
        rwa [Lin.inst_eval] at this
      have Hc := valid_call (w := w) hV
      refine ⟨fun n hn => ?_, fun t n he => ?_⟩
      · beta_reduce
        have := (Hc s pre_at).1 n hn
        omega
      · beta_reduce
        have hn := (Hc s pre_at).1 n (Pre.done he)
        cases he with
        | call e =>
          have hfr' := hfr s _ _ pre_at e
          refine ⟨⟨hs.1.frame hmods hfr', holds_frameOfA hs.2 hfr'⟩, ?_⟩
          rw [qVal_frameA hfree hfr']
          omega
    · simp at h
  | frame xs Q₀ A₀ B₀ K cert c ih =>
    intro P A Q B h ρ M hΓ hpre s hs
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hxs, hc⟩, hfree⟩, hK⟩, rfl⟩, rfl⟩, hle⟩ := h
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hxs
    have Hc := ih P A₀ Q₀ B₀ hc ρ M hΓ hpre s hs
    beta_reduce at Hc
    have hA := qLeQ_sound hle hs.2 (quots_view hwf ρ M _)
    rw [qVal_add] at hA
    -- on the variables `xs`, which are no cells, the view is the valuation
    have hxv : ∀ (u : Env), ∀ x ∈ xs, view M ac.cells u x = u x :=
      fun u x hx => view_none (find_none (hxs x hx).2)
    refine ⟨fun n hn => ?_, fun t n he => ?_⟩
    · beta_reduce
      cases hn with
      | stop => exact Nat.zero_le _
      | done he =>
        cases he with
        | frame e => have := (Hc.2 _ _ e).2; omega
      | frame p => have := Hc.1 _ p; omega
    · beta_reduce
      cases he with
      | @frame _ _ _ t₀ _ e =>
        obtain ⟨hQ, hn⟩ := Hc.2 _ _ e
        have hr : ∀ x, x ∉ xs → restore xs s t₀ x = t₀ x := fun x hx => restore_not_mem _ _ hx
        have hm : ∀ x ∈ xs, view M ac.cells (restore xs s t₀) x = view M ac.cells s x := by
          intro x hx
          rw [hxv _ x hx, hxv _ x hx, restore_mem _ _ hx]
        refine ⟨⟨hQ.1.frame (fun x hx => (hxs x hx).1) hr, fun e' he' => ?_⟩, ?_⟩
        · rcases List.mem_append.1 he' with h1 | h2
          · exact holds_frameOfA hQ.2 hr e' h1
          · exact holds_keptOf hs.2 hm e' h2
        · have e1 : qVal B₀ ρ (view M ac.cells (restore xs s t₀)) =
              qVal B₀ ρ (view M ac.cells t₀) :=
            qVal_frameA (List.all_eq_true.mp hfree) hr
          have e2 : qVal K ρ (view M ac.cells (restore xs s t₀)) = qVal K ρ (view M ac.cells s) :=
            qVal_onlyIn hK hm
          rw [qVal_add, e1, e2]
          omega
  | read w x arr e cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hx, hxc⟩, _⟩, h⟩ := h
    split at h
    · next k hk =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hQok, hBok⟩, rfl⟩, hle⟩ := h
      have hkm := List.mem_of_find?_eq_some hk
      have hkp := List.find?_some hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hkp
      refine validPot_atom w _ (fun s t hs ht => ?_)
      subst ht
      have hu : PExp.eval ⟨unit k.code, 0⟩ (view M ac.cells s) = view M ac.cells s k.code := by
        simp [PExp.eval, dot_unit]
      have hv : s (arrCode arr (e.eval s)) = PExp.eval ⟨unit k.code, 0⟩ (view M ac.cells s) := by
        rw [hs.1 arr (e.eval s), hu, view_cell M hnd hkm, Cell.val, ite_eq_right (by simpa using hkp.1.1), hkp.1.2,
          PExp.same_eval hkp.2]
      refine ⟨⟨hs.1.update hx _, fun e' he' => ?_⟩, ?_⟩
      · have := hs.2 (e'.substA ac x _) (List.mem_map.mpr ⟨e', he', rfl⟩)
        rwa [eval_substA hwf hxc _ (hQok e' he') M ρ s hv] at this
      · have := qLeQ_sound hle hs.2 (quots_view hwf ρ M _)
        rwa [qVal_mapL hBok (fun e' he' => eval_substA hwf hxc _ he' M ρ s hv)] at this
    · next hk =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨rfl, hQx⟩, hBx⟩, hle⟩ := h
      refine validPot_atom w _ (fun s t hs ht => ?_)
      subst ht
      refine ⟨⟨hs.1.update hx _, fun e' he' => ?_⟩, ?_⟩
      · rw [eval_view_update_free (hQx e' he')]; exact hs.2 e' he'
      · have := qLeQ_sound hle hs.2 (quots_view hwf ρ M _)
        rwa [qVal_congrL hBx (fun e' he' => eval_view_update_free he' M ρ s _)]
  | arrFact i t cs certs cert =>
    intro P A Q B h ρ M _ hpre
    simp only [checkPotR] at h
    split at h
    · next pr hpr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ht, hsl⟩, hg⟩, rfl⟩, hle⟩ := h
      have hpr' : pr ∈ ac.pres := List.mem_of_getElem? hpr
      -- the assertion with the fact holds, so the potential after is at most the one before
      have hQ : ∀ s, ArrAgree M s → holds P ρ (view M ac.cells s) →
          holds (P ++ [pr.fact.slots (slotExps t cs)]) ρ (view M ac.cells s) := by
        intro s _ hP e he
        have henv := slots_env hnd ht hsl M s
        have hguards := entailsAll_sound hg hP
        rcases List.mem_append.mp he with he | he
        · exact hP e he
        · simp only [List.mem_singleton] at he
          subst he
          rw [Lin.slots_eval, henv]
          refine hpre pr hpr' (t.eval s) (fun g hg' => ?_)
          have := hguards _ (List.mem_map.mpr ⟨g, hg', rfl⟩)
          rwa [Lin.slots_eval, henv] at this
      refine validPot_conseq (fun s hs => ⟨⟨hs.1, hQ s hs.1 hs.2⟩, ?_⟩) (validPot_skip _ _)
        (fun t ht => ⟨ht, le_refl _⟩)
      have := qLeQ_sound hle (hQ s hs.1 hs.2) (quots_view hwf ρ M _)
      omega
    · simp at h
  | quotFact rs cert =>
    intro P A Q B h ρ M _ _
    simp only [checkPotR] at h
    split at h
    · next F hF =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hle⟩ := h
      have hQ : ∀ s, holds P ρ (view M ac.cells s) → holds (P ++ F) ρ (view M ac.cells s) := by
        intro s hP e he
        rcases List.mem_append.mp he with he | he
        · exact hP e he
        · exact quotFactsOf_sound hP (quots_view hwf ρ M s) rs F hF e he
      refine validPot_conseq (fun s hs => ⟨⟨hs.1, hQ s hs.2⟩, ?_⟩) (validPot_skip _ _)
        (fun t ht => ⟨ht, le_refl _⟩)
      have := qLeQ_sound hle (hQ s hs.2) (quots_view hwf ρ M _)
      omega
    · simp at h
  | dead cert c _ =>
    intro P A Q B h ρ M _ _ s hs
    simp only [checkPotR] at h
    have := entails1_sound h hs.2
    simp [Lin.eval, dot] at this
  | weaken P' A' Q' B' certsP certA certsQ certB c ih =>
    intro P A Q B h ρ M hΓ hpre
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hP, hA⟩, hc⟩, hQ⟩, hB⟩ := h
    exact validPot_conseq
      (fun s hs => ⟨⟨hs.1, entailsAll_sound hP hs.2⟩, by have := qLeQ_sound hA hs.2 (quots_view hwf ρ M _); omega⟩)
      (ih _ _ _ _ hc ρ M hΓ hpre)
      (fun t ht => ⟨⟨ht.1, entailsAll_sound hQ ht.2⟩, by have := qLeQ_sound hB ht.2 (quots_view hwf ρ M _); omega⟩)

/-- **Soundness of certificates with potentials**, with a function that may call itself
    (`self`), without arrays. -/
theorem checkPotR_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    (self : Option RecCtx) (c : PCmd) :
    ∀ (P : List Lin) (A : QPot) (Q : List Lin) (B : QPot),
      checkPotR ACtx.empty self Γ P A c Q B = true → ∀ ρ, CallsOk Φ Γ self ρ →
      ValidPot Φ (holds P ρ) (qVal A ρ) c.toCmd (holds Q ρ) (qVal B ρ) := by
  intro P A Q B h ρ hΓ s hs
  have H := checkPotA_sound Φ (ac := ACtx.empty) (by decide) self c P A Q B h ρ
    (fun a j => s (arrCode a j)) hΓ (by simp [ACtx.empty])
  simp only [ACtx.empty, view_nil] at H
  obtain ⟨h1, h2⟩ := H s ⟨fun _ _ => rfl, hs⟩
  exact ⟨h1, fun t n he => ⟨(h2 t n he).1.2, (h2 t n he).2⟩⟩

/-- **Soundness of certificates with potentials.** -/
theorem checkPot_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ)
    (c : PCmd) :
    ∀ (P : List Lin) (A : QPot) (Q : List Lin) (B : QPot), checkPot Γ P A c Q B = true → ∀ ρ,
      ValidPot Φ (holds P ρ) (qVal A ρ) c.toCmd (holds Q ρ) (qVal B ρ) :=
  fun P A Q B h ρ => checkPotR_sound Φ none c P A Q B h ρ
    (fun f F hF ρ' _ _ => ⟨(hΓ f F hF).1 ρ', fun s t n hs he => (hΓ f F hF).2 ρ' s t n hs he⟩)

/-- Every execution, terminated or not, costs at most the potential at the start. -/
theorem checkPot_cost_le {Φ : ℕ → Cmd ℕ Env} {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPot Γ P A c Q B = true) {ρ s : Env} (hP : holds P ρ s) {n : ℕ}
    (hn : Pre Φ c.toCmd s n) : n ≤ qVal A ρ s :=
  (checkPot_sound Φ hΓ c P A Q B h ρ s hP).1 n hn

theorem qVal_kq (N : ℕ) (ρ s : Env) : qVal (kq N) ρ s = N := by
  simp [qVal, kq, potVal, posSum, exVal, tsVal, lgVal]

/-- A number from a certificate with potentials: when the precondition also shows that the
    potential at the entry is at most `N` (`qLe P 0 A (kq N)`, Farkas certificates, for
    example from ranges of the inputs), every execution from the precondition costs at most
    `N`. -/
theorem checkPot_num_le {Φ : ℕ → Cmd ℕ Env} {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPot Γ P A c Q B = true) {N : ℕ} {cN : QCert} (hN : qLe P 0 A (kq N) cN = true)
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
    (qc (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(2, [0]), (5, [1]), (3, [])] (.fix ⟨[5, 2], [], 2⟩ true 1 0 [(1, [3]), (1, [])] (.leaf 1 0 [(1, [6])]))))
    (qc (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(5, [1]), (2, [2]), (1, [])] (.fix ⟨[5, 2], [], 2⟩ true 1 0 [(1, [3]), (1, [])] (.leaf 1 0 [(1, [6])]))))
    (.weaken [⟨[-1, 0], [], 0⟩, ⟨[0, -1], [], 1⟩] (nestP 1) nestInv (nestP 2)
      [(1, [0, 1, 0]), (1, [1, 0, 0])] (qc (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(2, [0]), (5, [1]), (3, [])] (.leaf 1 0 [(1, [5])])))
      [(1, [1, 0]), (1, [0, 1])] (qc (.fix ⟨[5, 2], [], 2⟩ true 1 0 [(5, [0]), (2, [1]), (2, [])] (.leaf 1 0 [(1, [4])])))
      (.assign 1 1 ⟨[0, 1], -1⟩ (qc (.fix ⟨[5, 2], [], 0⟩ true 1 0 [(5, [0]), (2, [1]), (2, [])] (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(1, [2]), (1, [])] (.leaf 1 0 [(1, [5])]))))))

/-- The nest. -/
def nestCert : PCmd :=
  .while 1 ⟨[-1, 0], 1⟩ (nestP 0)
    (qc (.fix ⟨[5, 2], [], 0⟩ true 1 0 [(5, [0]), (2, [2]), (5, [])] (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(1, [3]), (1, [])] (.leaf 1 0 [(1, [6])]))))
    (qc (.fix ⟨[], [], 0⟩ true 1 0 [] (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(5, [1]), (2, [2]), (1, [])] (.leaf 1 0 [(1, [6]), (5, [1]), (2, [2])]))))
    (.seq (.assign 1 0 ⟨[1], -1⟩ (qc (.fix ⟨[5, 2], [], -1⟩ true 1 0 [(5, [0]), (2, [2]), (4, [])] (.fix ⟨[5, 2], [], 0⟩ true 1 0 [(1, [3]), (1, [])] (.leaf 1 0 [(1, [6])])))))
      [⟨[-1, 0], [], 0⟩, ⟨[-1, 0], [], -1⟩, ⟨[0, -1], [], 0⟩] (nestP 4)
      (.seq (.assign 0 1 ⟨[0, 1], 1⟩ (qc (.fix ⟨[5, 2], [], 4⟩ true 1 0 [(5, [0]), (2, [2]), (4, [])] (.leaf 1 0 [(1, [5])]))))
        [⟨[-1, 0], [], 0⟩, ⟨[-1, 0], [], -1⟩, ⟨[0, -1], [], 1⟩] (nestP 2)
        (.weaken nestInv (nestP 2) (PExp.negLin ⟨[0, -1], 1⟩ :: nestInv) (nestP 1)
          [(1, [1, 0, 0]), (1, [0, 0, 1])] (qc (.fix ⟨[5, 2], [], 2⟩ true 1 0 [(5, [0]), (2, [2]), (4, [])] (.leaf 1 0 [(1, [5])])))
          [(1, [0, 1, 0]), (1, [0, 0, 1])] (qc (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(5, [1]), (2, [2]), (1, [])] (.leaf 1 0 [(1, [5])])))
          nestInnerCert)))

theorem nestCert_checks :
    checkPot [] nestInv (nestP 1) nestCert (PExp.negLin ⟨[-1, 0], 1⟩ :: nestInv)
      (⟨[], [], 0⟩ : Lin) = true := by decide

/-- A smaller potential, `4a + 2b + 1`, is refused: each outer iteration costs `5` besides
    the inner loop. -/
theorem nestCert_4_rejected :
    checkPot [] nestInv (⟨[4, 2], [], 1⟩ : Lin) nestCert (PExp.negLin ⟨[-1, 0], 1⟩ :: nestInv)
      (⟨[], [], 0⟩ : Lin) = false := by decide

/-- Every execution of the nest from `a, b ≥ 0` costs at most `5a + 2b + 1`. -/
theorem nestCert_cost (Φ : ℕ → Cmd ℕ Env) {ρ s : Env} (ha : 0 ≤ s 0) (hb : 0 ≤ s 1) {n : ℕ}
    (hn : Pre Φ nestCert.toCmd s n) : (n : ℤ) ≤ 5 * s 0 + 2 * s 1 + 1 := by
  have hP : holds nestInv ρ s := by
    intro e he
    simp only [nestInv, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [Lin.eval, dot] <;> omega
  have := checkPot_cost_le (contractsOk_nil Φ) nestCert_checks hP hn
  simp [qVal, exVal, tsVal, lgVal, potVal, posSum, nestP, Lin.eval, dot] at this
  omega

/-- `0 ≤ a, b ≤ 10`. -/
def nestRange : List Lin := [⟨[1, 0], [], -10⟩, ⟨[0, 1], [], -10⟩, ⟨[-1, 0], [], 0⟩, ⟨[0, -1], [], 0⟩]

/-- With `a, b ≤ 10`, the potential `5a + 2b + 1` is at most `71`. -/
theorem nestNum_checks :
    qLe nestRange 0 (nestP 1 : QPot) (kq 71) (qc (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(5, [2]), (2, [3]), (1, [])] (.leaf 1 0 [(5, [0]), (2, [1])]))) = true := by
  decide

/-- `70` is refused. -/
theorem nestNum_70_rejected :
    qLe nestRange 0 (nestP 1 : QPot) (kq 70) (qc (.fix ⟨[5, 2], [], 1⟩ true 1 0 [(5, [2]), (2, [3]), (1, [])] (.leaf 1 0 [(5, [0]), (2, [1])]))) = false := by
  decide

/-! ### Several terms, and the exit of a conjunctive loop -/

/-- `max(0, x) + max(0, -y)`. -/
def twoPot : Pot := ⟨0, [⟨[1, 0], [], 0⟩, ⟨[0, -1], [], 0⟩]⟩

/-- `x := x - 1` at cost 1 under `x ≥ 1` pays from the first term, whatever the sign of `y`. -/
theorem two_terms_checks :
    potLeT [⟨[-1, 0], [], 1⟩] 1 (twoPot.subst 0 ⟨[1], -1⟩) twoPot
      (.fix ⟨[1, 0], [], -1⟩ true 1 0 [(1, [0])] (.split ⟨[0, -1], [], 0⟩ (.fix ⟨[1, 0], [], 0⟩ true 1 0 [(1, [0]), (1, [])] (.leaf 1 0 [(1, [5]), (1, [7])])) (.fix ⟨[1, 0], [], 0⟩ true 1 0 [(1, [0]), (1, [])] (.leaf 1 0 [(1, [5]), (1, [6])])))) = true := by decide

/-- A cost of 2 is refused, and so is a tree that does not split on the sign of `-y`. -/
theorem two_terms_rejected :
    potLeT [⟨[-1, 0], [], 1⟩] 2 (twoPot.subst 0 ⟨[1], -1⟩) twoPot
      (.fix ⟨[1, 0], [], -1⟩ true 1 0 [(1, [0])] (.split ⟨[0, -1], [], 0⟩ (.fix ⟨[1, 0], [], 0⟩ true 1 0 [(1, [0]), (1, [])] (.leaf 1 0 [(1, [5]), (1, [7])])) (.fix ⟨[1, 0], [], 0⟩ true 1 0 [(1, [0]), (1, [])] (.leaf 1 0 [(1, [5]), (1, [6])])))) = false ∧
    potLeT [⟨[-1, 0], [], 1⟩] 1 (twoPot.subst 0 ⟨[1], -1⟩) twoPot (.leaf 1 0 [(1, [0])]) = false := by
  decide

/-- A conjunctive loop needs an exit certificate for every test. -/
theorem exitAll_rejected :
    exitAll [] 1 (kq 0) (kq 0) [⟨[1], 0⟩] [] = false ∧
    exitAll [] 1 (kq 0) (kq 0) [⟨[1], 0⟩] [(qc (.leaf 1 0 []))] = false := by decide

/-! ### An exponential term

`i := i - 1; x := 2 * x` under `i ≥ 1` (variables `i = s 0`, `x = s 1`): the term
`2 ^ max(0, i) · max(0, x)` does not grow. Written before the assignments, what is left is
`2 ^ max(0, i - 1) · max(0, 2x)`: a step (`i - 1 ≤ i - 1`, `i ≥ 1`) with `max(0, 2x) ≤ 2 · max(0, x)`. -/

/-- `2 ^ max(0, i) · max(0, x)`. -/
def dblA : QPot := ⟨⟨0, []⟩, [⟨2, ⟨[1, 0], [], 0⟩, ⟨0, [⟨[0, 1], [], 0⟩]⟩⟩], [], []⟩

/-- `2 ^ max(0, i - 1) · max(0, k · x)`. -/
def dblB (k : Int) : QPot := ⟨⟨0, []⟩, [⟨2, ⟨[1, 0], [], -1⟩, ⟨0, [⟨[0, k], [], 0⟩]⟩⟩], [], []⟩

def dblCert : QCert :=
  ⟨(.leaf 1 0 []), [.cmp true (1, [0]) (1, [1]) (.split ⟨[0, 2], [], 0⟩ (.leaf 1 0 [(1, [3])]) (.leaf 1 0 [(1, [2])]))], none, []⟩

theorem dbl_checks : qLe [⟨[-1, 0], [], 1⟩] 0 (dblB 2) dblA dblCert = true := by decide

/-- Refused: tripling `x` while `i` decreases by one. -/
theorem dbl_triple_rejected : qLe [⟨[-1, 0], [], 1⟩] 0 (dblB 3) dblA dblCert = false := by decide

/-- Refused: the same step without `i ≥ 1` (at `i ≤ 0` the term is `max(0, x)`, and `2x` exceeds it). -/
theorem dbl_unguarded_rejected : qLe [] 0 (dblB 2) dblA dblCert = false := by decide

/-- The value: the two potentials of `dbl_checks` at `i = 3`, `x = 5`. -/
example : qVal dblA (fun _ => 0) (fun j => if j = 0 then 3 else 5) = 40 := by decide

/-! ### The logarithm of a quotient

`len := 2 * len` under `1 ≤ len ≤ n - 1` (variables `n = s 0`, `len = s 1`): the term
`⌊log₂ ⌊(2n - 2) / len⌋⌋` is one less after the step. Written before the assignment, the term after
it is `⌊log₂ ⌊(2n - 2) / (2 len)⌋⌋`: a `down` by `1` on the denominator (`2 len ≥ 2 · len`,
`2 len ≥ 2`), with `2n - 2 ≥ 2` and `2n - 2 ≥ 2 · len`. -/

/-- `1 ≤ len ≤ n - 1`. -/
def dblP : List Lin := [⟨[0, -1], [], 1⟩, ⟨[-1, 1], [], 1⟩]

/-- `⌊log₂ ⌊(2n - 2) / (m · len)⌋⌋`. -/
def dblT (m : Int) : LgTerm := ⟨1, ⟨[2, 0], [], -2⟩, ⟨[0, m], [], 0⟩, 2⟩

def dblLg (k : Nat) : LgCert := .down k (1, [0, 0]) (1, [2, 2]) 1 (some ((1, [0, 0]), (1, [2, 0]))) (some (1, [0, 2]))

theorem dblLg_checks : lgOne dblP (dblT 2) (dblT 1) (dblLg 1) = (true, 1, 0) := by decide

/-- Refused: two less after one doubling. -/
theorem dblLg_two_rejected : (lgOne dblP (dblT 2) (dblT 1) (dblLg 2)).1 = false := by decide

/-- Refused: the same rule when `len` is not doubled. -/
theorem dblLg_same_rejected : (lgOne dblP (dblT 1) (dblT 1) (dblLg 1)).1 = false := by decide

/-- The value at `n = 1000`, `len = 1`: `⌊log₂ 1998⌋ = 10`, the number of doublings. -/
example : lgOf (dblT 1) (fun _ => 0) (fun j => if j = 0 then 1000 else 1) = 10 := by decide

/-- `10 x ≤ y`, `y ≥ 10`: a division by ten. -/
def tenP : List Lin := [⟨[10, -1], [], 0⟩, ⟨[0, -1], [], 10⟩]

/-- `⌊log_r x⌋` (`y = false`) or `⌊log_r y⌋`. -/
def tenT (r : Nat) (y : Bool) : LgTerm := ⟨1, ⟨if y then [0, 1] else [1, 0], [], 0⟩, Lin.const 1, r⟩

/-- A division by ten takes one from the logarithm of base ten. -/
theorem ten_checks :
    lgOne tenP (tenT 10 false) (tenT 10 true) (.down 1 (1, [1, 0]) (1, [0, 1]) 0 none none) = (true, 1, 0) := by
  decide

/-- Refused: logarithms of different bases. -/
theorem ten_bases_rejected :
    (lgOne tenP (tenT 10 false) (tenT 2 true) (.down 1 (1, [1, 0]) (1, [0, 1]) 0 none none)).1 = false := by decide

/-- Refused: one from the logarithm of base eleven, by the same certificate. -/
theorem ten_eleven_rejected :
    (lgOne tenP (tenT 11 false) (tenT 11 true) (.down 1 (1, [1, 0]) (1, [0, 1]) 0 none none)).1 = false := by decide

/-- Refused: a base below 2. -/
theorem ten_base_one_rejected :
    (lgOne tenP (tenT 1 false) (tenT 1 true) (.down 1 (1, [1, 0]) (1, [0, 1]) 0 none none)).1 = false := by decide

/-! ### An equality test -/

/-- `if (x = 0) y := 0 else skip`, the test costing 1. -/
def eqPot : PCmd :=
  .iteEq 1 ⟨[1], 0⟩ none (1, []) (kq 0) (kq 0) (qc (.leaf 1 0 [])) (qc (.leaf 1 0 []))
    (.weaken [] (kq 0) [] (kq 0) [] (qc (.leaf 1 0 [])) [] (qc (.leaf 1 0 []))
      (.assign 0 1 ⟨[], 0⟩ (qc (.leaf 1 0 []))))
    (.skip (qc (.leaf 1 0 [])))

theorem eqPot_checks : checkPot [] [] (kq 1) eqPot [] (kq 0) = true := by decide

/-- Refused: without the cost of the test, and claiming `x ≥ 1` in the else branch, which the
    precondition does not give. -/
theorem eqPot_rejected :
    checkPot [] [] (kq 0) eqPot [] (kq 0) = false ∧
    checkPot [] [] (kq 1) (.iteEq 1 ⟨[1], 0⟩ (some true) (1, []) (kq 0) (kq 0) (qc (.leaf 1 0 []))
      (qc (.leaf 1 0 [])) (.skip (qc (.leaf 1 0 []))) (.skip (qc (.leaf 1 0 [])))) [] (kq 0) = false := by
  decide

/-! ### Calls of functions with a summary -/

/-- A contract of constant cost 3 that changes nothing. -/
def three : FunCert := ⟨[], SB.const 3, [], [], none, [], []⟩

/-- `f₀(); f₀()`, each call costing at most 3. -/
def callPot : PCmd :=
  .seq (.call 0 0 [] [] (qc (.leaf 1 0 []))) [] (kq 3) (.call 0 0 [] [] (qc (.leaf 1 0 [])))

theorem callPot_checks : checkPot [some three] [] (kq 6) callPot [] (kq 0) = true := by decide

/-- Refused: one unit too little, and without the summary. -/
theorem callPot_rejected :
    checkPot [some three] [] (kq 5) callPot [] (kq 0) = false ∧
    checkPot [none] [] (kq 6) callPot [] (kq 0) = false ∧
    checkPot [] [] (kq 6) callPot [] (kq 0) = false := by decide

/-- The contract can be met: a body of cost 3 that leaves the state as it is. -/
theorem callPot_contract : ContractsOk (fun _ => Cmd.atom 3 (fun s t => t = s)) [some three] := by
  intro f F h
  have hF : F = three := by
    cases f with
    | zero => simp at h; exact h.symm
    | succ f => simp at h
  subst hF
  refine ⟨fun ρ s _ => ⟨fun n hn => ?_, fun t n he => ?_⟩, fun ρ s t n _ he x _ => ?_⟩
  · cases hn with
    | stop => simp
    | done he => cases he; simp [three, FunCert.cost, SB.eval, SB.const, dotN]
  · cases he; intro e he; simp [three] at he
  · cases he with
    | atom hr => rw [hr]

/-- A callee whose bound is in its argument: `1 + 2·max(0, γ₀)`, it changes `x₁`. -/
def lin2 : FunCert := ⟨[], ⟨1, [2], []⟩, [], [1], none, [], []⟩

/-- The comparison by the sign of `x₀`: where `x₀ ≥ 0`, `A − B = 2·(max(0, x₀) − x₀)` (twice the
    third fact); where `x₀ ≤ 0`, `A − B = 2·max(0, x₀)` (twice the second fact). -/
def argTree (k : Nat) : CaseTree := .split ⟨[1], [], 0⟩ (.leaf 1 0 [(k, [2])]) (.leaf 1 0 [(k, [1])])

/-- `f₀(x₀)` from the potential `1 + 2·max(0, x₀)`: the bound at the argument, paid exactly. -/
def callArg : PCmd := .call 0 0 [⟨[1], 0⟩] [] (qc (argTree 2))

/-- The potential `1 + 2·max(0, x₀)`. -/
def argPot : QPot := ⟨⟨1, []⟩, [], [(2, [[⟨[1], [], 0⟩]])], []⟩

theorem callArg_checks : checkPot [some lin2] [] argPot callArg [] (kq 0) = true := by decide

/-- Refused: the argument's term paid once instead of twice, and a potential left that mentions
    `x₁`, which the callee may change. -/
theorem callArg_rejected :
    checkPot [some lin2] [] ⟨⟨1, []⟩, [], [(1, [[⟨[1], [], 0⟩]])], []⟩ callArg [] (kq 0) = false ∧
    checkPot [some lin2] [] ⟨⟨1, []⟩, [], [(1, [[⟨[1], [], 0⟩]])], []⟩ (.call 0 0 [⟨[1], 0⟩] [] (qc (argTree 1)))
      [] (kq 0) = false ∧
    checkPot [some lin2] [] ⟨⟨1, [⟨[0, 1], [], 0⟩]⟩, [], [(2, [[⟨[1], [], 0⟩]])], []⟩ callArg []
      ⟨⟨0, [⟨[0, 1], [], 0⟩]⟩, [], [], []⟩ = false := by decide

end ImperativeOptimization.Checker
