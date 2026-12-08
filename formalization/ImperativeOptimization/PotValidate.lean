/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.PotChecker
import ImperativeOptimization.MiniCJump

/-!
# Certificates with potentials, validated against the source

`PCmd.erase` forgets the assertions and potentials of a certificate; what is left is compared
with the function's mini-C source by the checker's `validateJ`. `potValidated_sound`: every
execution of the source from the precondition, terminated or not, costs at most the
certificate's potential, given that the functions it calls meet their contracts (`ContractsOk`)
and do not touch the source's ghost variables (`Quiet`).
-/

namespace ImperativeOptimization.MiniC
open Checker

theorem erase_toCmd (c : PCmd) : c.erase.toCmd = c.toCmd := by
  induction c <;> simp_all [PCmd.erase, PCmd.toCmd, ACmd.toCmd]

/-- **Soundness of validated certificates with potentials.** -/
theorem potValidated_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPot Γ P A c Q B = true) {r : ℕ} {j : JStmt}
    (hv : validateJ [] Γ.length c.erase r j = true)
    (hΦ : ∀ p, p < Γ.length → Quiet Γ.length (costVar :: ghostSet r j) (ghostSet r j) (Φ p))
    (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ qVal A ρ σ) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds Q ρ τ') := by
  refine validateJ_transfer (Φ := Φ) (by simp) hv hΦ (I := holds P ρ) (O := holds Q ρ)
    (K := qVal A ρ) (fun s hs => ?_) σ hσ
  rw [erase_toCmd]
  have := checkPot_sound Φ hΓ c P A Q B h ρ s hs
  exact ⟨this.1, fun t n ht => (this.2 t n ht).1⟩

/-- **Soundness of validated certificates with arrays.** The arrays hold `M` in the starting
    state and have the properties the certificate assumes (shown by the checker program); the
    precondition and the potential are read with each cell holding its element of `M`. Then every
    execution of the source costs at most the potential at the start. -/
theorem potValidatedA_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    (hΓ : ContractsOk Φ Γ) {ac : ACtx}
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPotA ac Γ P A c Q B = true) {r : ℕ} {j : JStmt}
    (hv : validateJ [] Γ.length c.erase r j = true)
    (hΦ : ∀ p, p < Γ.length → Quiet Γ.length (costVar :: ghostSet r j) (ghostSet r j) (Φ p))
    (ρ : Env) (M : ℕ → ℤ → ℤ) (hpre : ∀ pr ∈ ac.pres, pr.Holds ρ M) (σ : Env)
    (hM : ArrAgree M σ) (hσ : holds P ρ (view M ac.cells σ)) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ qVal A ρ (view M ac.cells σ)) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds Q ρ (view M ac.cells τ')) := by
  simp only [checkPotA, Bool.and_eq_true] at h
  have hok := checkPotA_sound Φ h.1 none c P A Q B h.2 ρ M
    (fun f F hF ρ' _ _ => ⟨(hΓ f F hF).1 ρ', fun s t n hs he => (hΓ f F hF).2 ρ' s t n hs he⟩) hpre
  have := validateJ_transfer (Φ := Φ) (by simp) hv hΦ
    (I := fun s => ArrAgree M s ∧ holds P ρ (view M ac.cells s))
    (O := fun t => ArrAgree M t ∧ holds Q ρ (view M ac.cells t))
    (K := fun s => qVal A ρ (view M ac.cells s)) (fun s hs => ?_) σ ⟨hM, hσ⟩
  · exact ⟨this.1, fun τ o n he ho => by
      obtain ⟨τ', ha, hq⟩ := this.2 τ o n he ho
      exact ⟨τ', ha, hq.2⟩⟩
  · rw [erase_toCmd]
    have := hok s hs
    exact ⟨this.1, fun t n ht => (this.2 t n ht).1⟩

end ImperativeOptimization.MiniC
