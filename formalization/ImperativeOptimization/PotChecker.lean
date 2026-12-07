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

/-- The value of polynomial terms: `Σ q · Π max(0, e)`. -/
def tsVal (ts : List (ℕ × List Lin)) (ρ s : Env) : ℕ :=
  (ts.map (fun t => t.1 * (t.2.map (fun e => (e.eval ρ s).toNat)).prod)).sum

/-- The value of an exponential term: `b ^ max(0, e) · p`. -/
def termVal (t : ExpTerm) (ρ s : Env) : ℕ := t.b ^ (t.e.eval ρ s).toNat * potVal t.p ρ s

/-- The value of a list of exponential terms. -/
def exVal (ρ s : Env) (ts : List ExpTerm) : ℕ := (ts.map (fun t => termVal t ρ s)).sum

/-- The value of a potential with exponential and polynomial terms. -/
def qVal (A : QPot) (ρ s : Env) : ℕ :=
  potVal A.base ρ s + exVal ρ s A.ex + tsVal A.po ρ s

theorem posSum_append (a b : List Lin) (ρ s : Env) :
    posSum (a ++ b) ρ s = posSum a ρ s + posSum b ρ s := by simp [posSum]

theorem potVal_add (p q : Pot) (ρ s : Env) : potVal (p.add q) ρ s = potVal p ρ s + potVal q ρ s := by
  simp only [potVal, Pot.add, posSum_append]; omega

theorem qVal_add (A B : QPot) (ρ s : Env) : qVal (A.add B) ρ s = qVal A ρ s + qVal B ρ s := by
  simp only [qVal, QPot.add, potVal_add, exVal, List.map_append, List.sum_append]
  simp only [tsVal, List.map_append, List.sum_append]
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
  obtain ⟨⟨hex, hb⟩, hpo⟩ := h
  have hb' : posSum K.base.es ρ t = posSum K.base.es ρ s := by
    unfold posSum; congr 1
    exact List.map_congr_left (fun e he => by rw [eval_onlyIn (hb e he) ht])
  have hpo' : tsVal K.po ρ t = tsVal K.po ρ s := by
    unfold tsVal; congr 1
    refine List.map_congr_left (fun p hp => ?_)
    congr 2
    exact List.map_congr_left (fun e he => by rw [eval_onlyIn (hpo p hp e he) ht])
  simp only [qVal, potVal, exVal, hex, hb', hpo', List.map_nil]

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

/-- The linear part of a potential as polynomial terms. -/
theorem tsVal_base (es : List Lin) (ρ s : Env) : tsVal (es.map (fun e => (1, [e]))) ρ s = posSum es ρ s := by
  induction es with
  | nil => simp [tsVal, posSum]
  | cons e es ih =>
    rw [List.map_cons, tsVal_cons, ih]; simp [posSum]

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
theorem ppVal_toPP (A : QPot) (hA : A.ex = []) (ρ s : Env) : ppVal A.toPP ρ s = qVal A ρ s := by
  rw [ppVal_eq]
  simp only [QPot.toPP]
  rw [tsVal_filter, tsVal_append, tsVal_base]
  simp [qVal, hA, exVal, potVal]
  ring

/-- The tree check of potentials `k + Σ max(0, e)` (`potLeT`) proves `w + B ≤ A`. -/
theorem potLeT_sound {P : List Lin} {w : ℕ} {B A : Pot} {t : CaseTree}
    (h : potLeT P w B A t = true) {ρ s : Env} (hP : holds P ρ s) :
    w + potVal B ρ s ≤ potVal A ρ s := by
  have := polyCheck_sound hP t [] (fun d hd => by simp at hd) h
  simp only [Pot.toPP] at this
  rw [ppVal_toPP _ rfl, ppVal_toPP _ rfl] at this
  simpa [qVal, exVal, tsVal] using this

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
    w + (qVal B ρ s - tsVal B.po ρ s) ≤ qVal A ρ s - tsVal A.po ρ s := by
  simp only [qLeExp, Bool.and_eq_true] at h
  obtain ⟨hx, hb⟩ := h
  have h2 := potLeT_sound hb hP
  have h3 := exLe_sound hP _ _ _ hx
  simp only [potVal, posSum_append] at h2 h3
  simp only [qVal, potVal]
  omega

theorem qLe_sound {P : List Lin} {w : ℕ} {B A : QPot} {c : QCert}
    (h : qLe P w B A c = true) {ρ s : Env} (hP : holds P ρ s) :
    w + qVal B ρ s ≤ qVal A ρ s := by
  unfold qLe at h
  cases hc : c.poly with
  | some tree =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hB, hA⟩, ht⟩ := h
    have := polyCheck_sound hP tree [] (fun d hd => by simp at hd) ht
    rwa [ppVal_toPP B hB, ppVal_toPP A hA] at this
  | none =>
    simp only [hc, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hB, hp⟩ := h
    have := qLeExp_sound hp hP
    have hB0 : tsVal B.po ρ s = 0 := by simp [hB, tsVal]
    have hle : tsVal A.po ρ s ≤ qVal A ρ s := by simp only [qVal]; omega
    have hle' : tsVal B.po ρ s ≤ qVal B ρ s := by simp only [qVal]; omega
    omega

theorem exVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List ExpTerm) :
    exVal ρ s (ts.map (fun t => t.subst x a)) = exVal ρ (Function.update s x (a.eval s)) ts := by
  simp [exVal, termVal, ExpTerm.subst, potVal_subst, Lin.subst_eval, Function.comp_def]

theorem tsVal_subst (x : ℕ) (a : PExp) (ρ s : Env) (ts : List (ℕ × List Lin)) :
    tsVal (ts.map (fun t => (t.1, t.2.map (fun e => e.subst x a)))) ρ s =
      tsVal ts ρ (Function.update s x (a.eval s)) := by
  simp [tsVal, Lin.subst_eval, Function.comp_def]

theorem qVal_subst (B : QPot) (x : ℕ) (a : PExp) (ρ s : Env) :
    qVal (B.subst x a) ρ s = qVal B ρ (Function.update s x (a.eval s)) := by
  simp [qVal, QPot.subst, potVal_subst, exVal_subst, tsVal_subst]

theorem exVal_update {x : ℕ} (v : ℤ) (ρ s : Env) (ts : List ExpTerm)
    (h : ts.all (fun t => t.free x) = true) : exVal ρ (Function.update s x v) ts = exVal ρ s ts := by
  simp only [List.all_eq_true] at h
  simp only [exVal]
  congr 1
  refine List.map_congr_left (fun t ht => ?_)
  have ht' := h t ht
  simp only [ExpTerm.free, Bool.and_eq_true, decide_eq_true_eq] at ht'
  simp only [termVal, potVal_update ht'.2, Lin.eval_update, ht'.1, zero_mul, add_zero]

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

theorem qVal_update {B : QPot} {x : ℕ} (h : B.free x = true) (v : ℤ)
    (ρ s : Env) : qVal B ρ (Function.update s x v) = qVal B ρ s := by
  simp only [QPot.free, Bool.and_eq_true] at h
  simp [qVal, potVal_update h.1.1, exVal_update v ρ s B.ex h.1.2, tsVal_update v ρ s B.po h.2]

theorem holds_cons_iff (e : Lin) (A : List Lin) (ρ s : Env) :
    holds (e :: A) ρ s ↔ e.eval ρ s ≤ 0 ∧ holds A ρ s := by
  constructor
  · intro h; exact ⟨h e (List.mem_cons_self), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem exitAll_sound {P : List Lin} {w : ℕ} {B A : QPot} {ρ s : Env} (hP : holds P ρ s) :
    ∀ (gs : List PExp) (cs : List QCert), exitAll P w B A gs cs = true →
      gs.all (fun e => decide (e.eval s ≤ 0)) = false → w + qVal B ρ s ≤ qVal A ρ s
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

/-- What is assumed of the functions that calls may refer to: each meets its summary
    (`FunSpec`, the assumption of the checker `check` too). -/
def ContractsOk (Φ : ℕ → Cmd ℕ Env) (Γ : List (Option FunCert)) : Prop :=
  ∀ f F, Γ[f]? = some (some F) → FunSpec Φ f F

theorem contractsOk_nil (Φ : ℕ → Cmd ℕ Env) : ContractsOk Φ [] := by
  intro f F h; simp at h

/-- The summary of `f` at one valuation `ρ'` of its logical variables. -/
def FunSpecAt (Φ : ℕ → Cmd ℕ Env) (f : ℕ) (F : FunCert) (ρ' : Env) : Prop :=
  Valid Φ (holds F.pre ρ') (Φ f) (F.bound.eval ρ') (holds F.post ρ') ∧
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
        argLin_eval, Nat.zero_add]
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
    simp [dotQ, argLin_eval, Nat.mul_assoc]

/-- The value of `B` plus a callee's bound at the arguments. -/
theorem qVal_addCall (B : QPot) (b : SB) (inst : List PExp) (ρ s : Env) :
    qVal (B.addCall b inst) ρ s = qVal B ρ s + b.eval (instEnv inst s) := by
  have h1 : tsVal (coTerms b.co inst 0) ρ s = dotN b.co (instEnv inst s) := by
    rw [coTerms_val]
    rfl
  simp only [qVal, QPot.addCall, potVal, tsVal_append, h1, qTerms_val, SB.eval]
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

/-- **Soundness of certificates with potentials**, with a function that may call itself
    (`self`): the callees' summaries are needed only at the valuations where the checker shows the
    rank falls (`CallsOk`). -/
theorem checkPotR_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    (self : Option RecCtx) (c : PCmd) :
    ∀ (P : List Lin) (A : QPot) (Q : List Lin) (B : QPot), checkPotR self Γ P A c Q B = true →
      ∀ ρ, CallsOk Φ Γ self ρ →
      ValidPot Φ (holds P ρ) (qVal A ρ) c.toCmd (holds Q ρ) (qVal B ρ) := by
  induction c with
  | skip cert =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    exact validPot_conseq (fun s hs => ⟨hs, by have := qLe_sound hle hs; omega⟩)
      (validPot_skip _ _) (fun t ht => ⟨ht, le_refl _⟩)
  | assign w x a cert =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    subst ht
    refine ⟨fun e he => ?_, ?_⟩
    · have := hs (e.subst x a) (List.mem_map.mpr ⟨e, he, rfl⟩)
      rwa [Lin.subst_eval] at this
    · have := qLe_sound hle hs
      rwa [qVal_subst] at this
  | havoc w x cert =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hQx⟩, hBx⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨v, rfl⟩ := ht
    refine ⟨fun e he => ?_, ?_⟩
    · rw [Lin.eval_update, hQx e he]; simpa using hs e he
    · have := qLe_sound hle hs
      rwa [qVal_update hBx]
  | seq c₁ mid midPot c₂ ih₁ ih₂ =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true] at h
    exact validPot_seq (ih₁ _ _ _ _ h.1 ρ hΓ) (ih₂ _ _ _ _ h.2 ρ hΓ)
  | ite w g A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, hl₁⟩, hl₂⟩ := h
    refine validPot_ite (A₁ := qVal A₁ ρ) (A₂ := qVal A₂ ρ)
      (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih₁ _ _ _ _ h₁ ρ hΓ) (fun t ht => ⟨ht, le_refl _⟩))
      (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ hΓ) (fun t ht => ⟨ht, le_refl _⟩))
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
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hb⟩, ht⟩, he⟩ := h
    refine validPot_conseq (fun s hs => ⟨hs, le_refl _⟩)
      (validPot_while (Ab := qVal Ab ρ)
        (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih _ _ _ _ hb ρ hΓ)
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
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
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
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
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
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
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
      (validPot_while (Ab := qVal Ab ρ)
        (validPot_conseq (fun s hs => ⟨hG s hs.1 hs.2, le_refl _⟩) (ih _ _ _ _ hb ρ hΓ)
          (fun t h => ⟨h, le_refl _⟩))
        (fun s hs hg => qLe_sound ht (hG s hs hg))
        (fun s hs hg => exitAll_sound hs gs certsExit he hg)) (fun t h => ⟨h.1, le_refl _⟩)
  | iteEq w g sgn sgnCert A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hs, h₁⟩, h₂⟩, hl₁⟩, hl₂⟩ := h
    have pre₁ : ∀ s, holds P ρ s → g.eval s ≤ 0 → 0 ≤ g.eval s →
        holds (nonnegLin g :: g.toLin :: P) ρ s := by
      intro s hP hb hb'
      rw [holds_cons, holds_cons, nonnegLin_eval, PExp.toLin_eval]
      exact ⟨by linarith, hb, hP⟩
    refine validPot_ite
      (A₁ := fun s => if 0 ≤ g.eval s then qVal A₁ ρ s else qVal A₂ ρ s)
      (A₂ := qVal A₂ ρ)
      (validPot_ite (A₁ := qVal A₁ ρ) (A₂ := qVal A₂ ρ)
        (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₁ _ _ _ _ h₁ ρ hΓ)
          (fun t ht => ⟨ht, le_refl _⟩))
        (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ hΓ)
          (fun t ht => ⟨ht, le_refl _⟩))
        (fun s _ => ⟨fun hb => ?_, fun hb => ?_⟩))
      (validPot_conseq (fun s hs' => ⟨?_, le_refl _⟩) (ih₂ _ _ _ _ h₂ ρ hΓ)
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
  | call w f inst preCerts cert =>
    intro P A Q B h ρ hΓ s hs
    simp only [checkPotR] at h
    split at h
    · next F hF =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hpre, rfl⟩, hfree⟩, hle⟩ := h
      have hA := qLe_sound hle hs
      rw [qVal_addCall] at hA
      have hgoals := entailsAll_sound hpre hs
      -- a call of the caller's recursive group: the callee's rank at the arguments is below the
      -- caller's rank at `ρ`
      have hrank : ∀ grp cur rk, self = some (grp, cur) → grp.lookup f = some rk →
          1 ≤ rankVal cur ρ ∧ dot rk.sv s + rankVal rk (instEnv inst s) + 1 ≤ rankVal cur ρ := by
        intro grp cur rk hself hlook
        have hg : rankGoals self f inst = [rankPos cur, rankDec rk cur inst] := by
          subst hself; simp [rankGoals, hlook]
        have h1 := hgoals (rankPos cur) (List.mem_append_right _ (by rw [hg]; simp))
        have h2 := hgoals (rankDec rk cur inst) (List.mem_append_right _ (by rw [hg]; simp))
        rw [rankPos_eval] at h1
        rw [rankDec_eval] at h2
        constructor <;> omega
      obtain ⟨hV, hfr⟩ := hΓ f F hF (instEnv inst s) s hrank
      have pre_at : holds F.pre (instEnv inst s) s := by
        intro e he
        have := hgoals (e.inst inst) (List.mem_append_left _ (List.mem_map_of_mem he))
        rwa [Lin.inst_eval] at this
      have Hc := valid_call (w := w) hV
      refine ⟨fun n hn => ?_, fun t n he => ?_⟩
      · have := (Hc s pre_at).1 n hn
        omega
      · have hn := (Hc s pre_at).1 n (Pre.done he)
        cases he with
        | call e =>
          have hfr' := hfr s _ _ pre_at e
          refine ⟨holds_frameOf hs hfr', ?_⟩
          rw [qVal_frame hfree hfr']
          omega
    · simp at h
  | frame xs Q₀ A₀ B₀ K cert c ih =>
    intro P A Q B h ρ hΓ s hs
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hc, hfree⟩, hK⟩, rfl⟩, rfl⟩, hle⟩ := h
    have Hc := ih P A₀ Q₀ B₀ hc ρ hΓ s hs
    have hA := qLe_sound hle hs
    rw [qVal_add] at hA
    refine ⟨fun n hn => ?_, fun t n he => ?_⟩
    · cases hn with
      | stop => exact Nat.zero_le _
      | done he =>
        cases he with
        | frame e => have := (Hc.2 _ _ e).2; omega
      | frame p => have := Hc.1 _ p; omega
    · cases he with
      | @frame _ _ _ t₀ _ e =>
        obtain ⟨hQ, hn⟩ := Hc.2 _ _ e
        refine ⟨fun e' he' => ?_, ?_⟩
        · rcases List.mem_append.1 he' with h1 | h2
          · exact holds_frameOf hQ (fun x hx => restore_not_mem _ _ hx) e' h1
          · exact holds_keptOf hs (fun x hx => restore_mem _ _ hx) e' h2
        · -- the leftover of the call, over the other variables, is the same once `xs` is put
          -- back; the kept part, over `xs` only, has its value from before the call
          have e1 : qVal B₀ ρ (restore xs s t₀) = qVal B₀ ρ t₀ :=
            qVal_frame hfree (fun x hx => restore_not_mem s t₀ hx)
          have e2 : qVal K ρ (restore xs s t₀) = qVal K ρ s :=
            qVal_onlyIn hK (fun x hx => restore_mem s t₀ hx)
          rw [qVal_add, e1, e2]
          omega
  | dead cert c _ =>
    intro P A Q B h ρ _ s hs
    simp only [checkPotR] at h
    have := entails1_sound h hs
    simp [Lin.eval, dot] at this
  | weaken P' A' Q' B' certsP certA certsQ certB c ih =>
    intro P A Q B h ρ hΓ
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hP, hA⟩, hc⟩, hQ⟩, hB⟩ := h
    exact validPot_conseq
      (fun s hs => ⟨entailsAll_sound hP hs, by have := qLe_sound hA hs; omega⟩)
      (ih _ _ _ _ hc ρ hΓ)
      (fun t ht => ⟨entailsAll_sound hQ ht, by have := qLe_sound hB ht; omega⟩)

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
  simp [qVal, kq, potVal, posSum, exVal, tsVal]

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
  simp [qVal, exVal, tsVal, potVal, posSum, nestP, Lin.eval, dot] at this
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
def dblA : QPot := ⟨⟨0, []⟩, [⟨2, ⟨[1, 0], [], 0⟩, ⟨0, [⟨[0, 1], [], 0⟩]⟩⟩], []⟩

/-- `2 ^ max(0, i - 1) · max(0, k · x)`. -/
def dblB (k : Int) : QPot := ⟨⟨0, []⟩, [⟨2, ⟨[1, 0], [], -1⟩, ⟨0, [⟨[0, k], [], 0⟩]⟩⟩], []⟩

def dblCert : QCert :=
  ⟨(.leaf 1 0 []), [.cmp true (1, [0]) (1, [1]) (.split ⟨[0, 2], [], 0⟩ (.leaf 1 0 [(1, [3])]) (.leaf 1 0 [(1, [2])]))], none⟩

theorem dbl_checks : qLe [⟨[-1, 0], [], 1⟩] 0 (dblB 2) dblA dblCert = true := by decide

/-- Refused: tripling `x` while `i` decreases by one. -/
theorem dbl_triple_rejected : qLe [⟨[-1, 0], [], 1⟩] 0 (dblB 3) dblA dblCert = false := by decide

/-- Refused: the same step without `i ≥ 1` (at `i ≤ 0` the term is `max(0, x)`, and `2x` exceeds it). -/
theorem dbl_unguarded_rejected : qLe [] 0 (dblB 2) dblA dblCert = false := by decide

/-- The value: the two potentials of `dbl_checks` at `i = 3`, `x = 5`. -/
example : qVal dblA (fun _ => 0) (fun j => if j = 0 then 3 else 5) = 40 := by decide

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
def three : FunCert := ⟨[], SB.const 3, [], [], none⟩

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
    | stop => simp [three, SB.eval, SB.const, dotN]
    | done he => cases he; simp [three, SB.eval, SB.const, dotN]
  · cases he; intro e he; simp [three] at he
  · cases he with
    | atom hr => rw [hr]

/-- A callee whose bound is in its argument: `1 + 2·max(0, γ₀)`, it changes `x₁`. -/
def lin2 : FunCert := ⟨[], ⟨1, [2], []⟩, [], [1], none⟩

/-- The comparison by the sign of `x₀`: where `x₀ ≥ 0`, `A − B = 2·(max(0, x₀) − x₀)` (twice the
    third fact); where `x₀ ≤ 0`, `A − B = 2·max(0, x₀)` (twice the second fact). -/
def argTree (k : Nat) : CaseTree := .split ⟨[1], [], 0⟩ (.leaf 1 0 [(k, [2])]) (.leaf 1 0 [(k, [1])])

/-- `f₀(x₀)` from the potential `1 + 2·max(0, x₀)`: the bound at the argument, paid exactly. -/
def callArg : PCmd := .call 0 0 [⟨[1], 0⟩] [] (qc (argTree 2))

/-- The potential `1 + 2·max(0, x₀)`. -/
def argPot : QPot := ⟨⟨1, []⟩, [], [(2, [⟨[1], [], 0⟩])]⟩

theorem callArg_checks : checkPot [some lin2] [] argPot callArg [] (kq 0) = true := by decide

/-- Refused: the argument's term paid once instead of twice, and a potential left that mentions
    `x₁`, which the callee may change. -/
theorem callArg_rejected :
    checkPot [some lin2] [] ⟨⟨1, []⟩, [], [(1, [⟨[1], [], 0⟩])]⟩ callArg [] (kq 0) = false ∧
    checkPot [some lin2] [] ⟨⟨1, []⟩, [], [(1, [⟨[1], [], 0⟩])]⟩ (.call 0 0 [⟨[1], 0⟩] [] (qc (argTree 1)))
      [] (kq 0) = false ∧
    checkPot [some lin2] [] ⟨⟨1, [⟨[0, 1], [], 0⟩]⟩, [], [(2, [⟨[1], [], 0⟩])]⟩ callArg []
      ⟨⟨0, [⟨[0, 1], [], 0⟩]⟩, [], []⟩ = false := by decide

end ImperativeOptimization.Checker
