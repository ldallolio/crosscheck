/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Tactic
import ImperativeOptimization.Checker
import ImperativeOptimization.PotCheckerCore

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
  | .dead _ c => c.toCmd
  | .weaken _ _ _ _ _ _ _ _ c => c.toCmd

/-- The value of a potential: `k + max(0, e)`. -/
def potVal (A : Pot) (ρ s : Env) : ℕ := A.k + (A.e.eval ρ s).toNat


theorem Lin.const_eval (w : ℤ) (ρ s : Env) : (Lin.const w).eval ρ s = w := by
  simp [Lin.const, Lin.eval, dot]

theorem potLe_sound {P : List Lin} {w : ℕ} {B A : Pot} {cert : PotCert}
    (h : potLe P w B A cert = true) {ρ s : Env} (hP : holds P ρ s) :
    w + potVal B ρ s ≤ potVal A ρ s := by
  simp only [potLe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [potVal]
  have h2' : w + B.k ≤ A.k ∨ (w : ℤ) + B.k - A.k - A.e.eval ρ s ≤ 0 := by
    rcases h2 with hw | h2
    · exact Or.inl hw
    · have := entails1_sound h2 hP
      simp only [potFloor, Lin.add_eval, Lin.smul_eval, Lin.const_eval] at this
      right; linarith
  rcases h1 with h1 | h1
  · have := entails1_sound h1 hP
    simp only [potGoal, Lin.add_eval, Lin.smul_eval, Lin.const_eval] at this
    omega
  · have := entails1_sound h1 hP
    omega

theorem holds_cons_iff (e : Lin) (A : List Lin) (ρ s : Env) :
    holds (e :: A) ρ s ↔ e.eval ρ s ≤ 0 ∧ holds A ρ s := by
  constructor
  · intro h; exact ⟨h e (List.mem_cons_self), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- **Soundness of certificates with potentials.** -/
theorem checkPot_sound (Φ : ℕ → Cmd ℕ Env) (c : PCmd) :
    ∀ (P : List Lin) (A : Pot) (Q : List Lin) (B : Pot), checkPot P A c Q B = true → ∀ ρ,
      ValidPot Φ (holds P ρ) (potVal A ρ) c.toCmd (holds Q ρ) (potVal B ρ) := by
  induction c with
  | skip cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hle⟩ := h
    exact validPot_conseq (fun s hs => ⟨hs, by have := potLe_sound hle hs; omega⟩)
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
    · have := potLe_sound hle hs
      simpa only [Pot.subst, potVal, Lin.subst_eval] using this
  | havoc w x cert =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, hQx⟩, hBx⟩, hle⟩ := h
    refine validPot_atom w _ (fun s t hs ht => ?_)
    obtain ⟨v, rfl⟩ := ht
    refine ⟨fun e he => ?_, ?_⟩
    · rw [Lin.eval_update, hQx e he]; simpa using hs e he
    · have := potLe_sound hle hs
      simp only [potVal, Lin.eval_update, hBx] at this ⊢
      simpa using this
  | seq c₁ mid midPot c₂ ih₁ ih₂ =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true] at h
    exact validPot_seq (ih₁ _ _ _ _ h.1 ρ) (ih₂ _ _ _ _ h.2 ρ)
  | ite w g A₁ A₂ cert₁ cert₂ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, hl₁⟩, hl₂⟩ := h
    refine validPot_ite (A₁ := potVal A₁ ρ) (A₂ := potVal A₂ ρ)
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
      exact potLe_sound hl₁ ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval]; exact hb, hs⟩)
    · simp only [decide_eq_false_iff_not, not_le] at hb
      exact potLe_sound hl₂
        ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hs⟩)
  | «while» w g Ab certTest certExit body ih =>
    intro P A Q B h ρ
    simp only [checkPot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hb⟩, ht⟩, he⟩ := h
    refine validPot_conseq (fun s hs => ⟨hs, le_refl _⟩)
      (validPot_while (Ab := potVal Ab ρ)
        (validPot_conseq (fun s hs => ⟨?_, le_refl _⟩) (ih _ _ _ _ hb ρ)
          (fun t h => ⟨h, le_refl _⟩)) ?_ ?_) (fun t h => ⟨?_, le_refl _⟩)
    · rw [holds_cons_iff, PExp.toLin_eval]
      exact ⟨by simpa using hs.2, hs.1⟩
    · intro s hs hg
      simp only [decide_eq_true_eq] at hg
      exact potLe_sound ht ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval]; exact hg, hs⟩)
    · intro s hs hg
      simp only [decide_eq_false_iff_not, not_le] at hg
      exact potLe_sound he ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hs⟩)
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
    have := potLe_sound hle hQ
    simp only [potVal, Lin.eval_update, hAx] at this ⊢
    simpa using this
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
    exact ⟨hQ, potLe_sound hle hQ⟩
  | whileAnd w gs Ab certTest certExit body ih =>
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
      (validPot_while (Ab := potVal Ab ρ)
        (validPot_conseq (fun s hs => ⟨hG s hs.1 hs.2, le_refl _⟩) (ih _ _ _ _ hb ρ)
          (fun t h => ⟨h, le_refl _⟩))
        (fun s hs hg => potLe_sound ht (hG s hs hg))
        (fun s hs _ => potLe_sound he hs)) (fun t h => ⟨h.1, le_refl _⟩)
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
      (fun s hs => ⟨entailsAll_sound hP hs, by have := potLe_sound hA hs; omega⟩)
      (ih _ _ _ _ hc ρ)
      (fun t ht => ⟨entailsAll_sound hQ ht, by have := potLe_sound hB ht; omega⟩)

/-- Every execution, terminated or not, costs at most the potential at the start. -/
theorem checkPot_cost_le {Φ : ℕ → Cmd ℕ Env} {P Q : List Lin} {A B : Pot} {c : PCmd}
    (h : checkPot P A c Q B = true) {ρ s : Env} (hP : holds P ρ s) {n : ℕ}
    (hn : Pre Φ c.toCmd s n) : n ≤ potVal A ρ s :=
  (checkPot_sound Φ c P A Q B h ρ s hP).1 n hn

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
    ((1, [0, 0, 0]), (1, [0, 5, 2]))
    ((1, [0, 0, 0]), (1, [0, 5, 2]))
    (.weaken [⟨[-1, 0], [], 0⟩, ⟨[0, -1], [], 1⟩] (nestP 1) nestInv (nestP 2)
      [(1, [0, 1, 0]), (1, [1, 0, 0])] ((1, [0, 0, 0]), (1, [0, 5, 2]))
      [(1, [1, 0]), (1, [0, 1])] ((1, [0, 0]), (1, [5, 2]))
      (.assign 1 1 ⟨[0, 1], -1⟩ ((1, [0, 0]), (1, [5, 2]))))

/-- The nest. -/
def nestCert : PCmd :=
  .while 1 ⟨[-1, 0], 1⟩ (nestP 0)
    ((1, [0, 0, 0]), (1, [0, 5, 2]))
    ((1, [0, 5, 2]), (1, [0, 5, 2]))
    (.seq (.assign 1 0 ⟨[1], -1⟩ ((1, [0, 0, 0]), (1, [5, 0, 2])))
      [⟨[-1, 0], [], 0⟩, ⟨[-1, 0], [], -1⟩, ⟨[0, -1], [], 0⟩] (nestP 4)
      (.seq (.assign 0 1 ⟨[0, 1], 1⟩ ((1, [0, 0, 0]), (1, [5, 0, 2])))
        [⟨[-1, 0], [], 0⟩, ⟨[-1, 0], [], -1⟩, ⟨[0, -1], [], 1⟩] (nestP 2)
        (.weaken nestInv (nestP 2) (PExp.negLin ⟨[0, -1], 1⟩ :: nestInv) (nestP 1)
          [(1, [1, 0, 0]), (1, [0, 0, 1])] ((1, [0, 0, 0]), (1, [5, 0, 2]))
          [(1, [0, 1, 0]), (1, [0, 0, 1])] ((1, [0, 0, 0]), (1, [0, 5, 2]))
          nestInnerCert)))

theorem nestCert_checks :
    checkPot nestInv (nestP 1) nestCert (PExp.negLin ⟨[-1, 0], 1⟩ :: nestInv)
      (⟨[], [], 0⟩ : Lin) = true := by decide

/-- A smaller potential, `4a + 2b + 1`, is refused: each outer iteration costs `5` besides
    the inner loop. -/
theorem nestCert_4_rejected :
    checkPot nestInv (⟨[4, 2], [], 1⟩ : Lin) nestCert (PExp.negLin ⟨[-1, 0], 1⟩ :: nestInv)
      (⟨[], [], 0⟩ : Lin) = false := by decide

/-- Every execution of the nest from `a, b ≥ 0` costs at most `5a + 2b + 1`. -/
theorem nestCert_cost (Φ : ℕ → Cmd ℕ Env) {ρ s : Env} (ha : 0 ≤ s 0) (hb : 0 ≤ s 1) {n : ℕ}
    (hn : Pre Φ nestCert.toCmd s n) : (n : ℤ) ≤ 5 * s 0 + 2 * s 1 + 1 := by
  have hP : holds nestInv ρ s := by
    intro e he
    simp only [nestInv, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [Lin.eval, dot] <;> omega
  have := checkPot_cost_le nestCert_checks hP hn
  simp [potVal, nestP, Lin.eval, dot] at this
  omega

end ImperativeOptimization.Checker
