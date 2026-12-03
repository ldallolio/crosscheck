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
theorem potValidated_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option ℕ)} {Ms : List Mult}
    (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd}
    (h : checkPot Γ Ms P A c Q B = true) {r : ℕ} {j : JStmt}
    (hv : validateJ [] Γ.length c.erase r j = true)
    (hΦ : ∀ p, p < Γ.length → Quiet Γ.length (costVar :: ghostSet r j) (ghostSet r j) (Φ p))
    (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ qVal Ms A ρ σ) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds Q ρ τ') := by
  refine validateJ_transfer (Φ := Φ) (by simp) hv hΦ (I := holds P ρ) (O := holds Q ρ)
    (K := qVal Ms A ρ) (fun s hs => ?_) σ hσ
  rw [erase_toCmd]
  have := checkPot_sound Φ hΓ c P A Q B h ρ s hs
  exact ⟨this.1, fun t n ht => (this.2 t n ht).1⟩

end ImperativeOptimization.MiniC
