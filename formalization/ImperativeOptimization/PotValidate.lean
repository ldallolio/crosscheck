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
certificate's potential. Functions with calls are refused (`validateJ` with no callee).
-/

namespace ImperativeOptimization.MiniC
open Checker

theorem erase_toCmd (c : PCmd) : c.erase.toCmd = c.toCmd := by
  induction c <;> simp_all [PCmd.erase, PCmd.toCmd, ACmd.toCmd]

/-- **Soundness of validated certificates with potentials.** -/
theorem potValidated_sound (Φ : ℕ → Cmd ℕ Env) {P Q : List Lin} {A B : Pot} {c : PCmd}
    (h : checkPot P A c Q B = true) {r : ℕ} {j : JStmt}
    (hv : validateJ [] 0 c.erase r j = true) (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ potVal A ρ σ) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds Q ρ τ') := by
  refine validateJ_transfer (Φ := Φ) (by simp) hv (by simp) (I := holds P ρ) (O := holds Q ρ)
    (K := potVal A ρ) (fun s hs => ?_) σ hσ
  rw [erase_toCmd]
  have := checkPot_sound Φ c P A Q B h ρ s hs
  exact ⟨this.1, fun t n ht => (this.2 t n ht).1⟩

end ImperativeOptimization.MiniC
