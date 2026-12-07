/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.PotValidate

/-!
# Certificates with potentials and a divisor

A potential has whole-number coefficients, but the tight bound of a triangular loop nest has
halves: `x (x + 1) / 2` rounds. A certificate with a divisor `d` is checked on the program with
every cost multiplied by `d` (`PCmd.scaleW`); it then proves `d · cost ≤ potential`, so every
execution costs at most `potential / d`.

`Cmd.scale d` multiplies every weight of a command; an execution (`Exec`) or an execution prefix
(`Pre`) of a command costing `n` is one of the scaled command costing `d · n`, the procedures'
bodies being scaled too (`exec_scale`, `pre_scale`). The certificate is checked without
contracts (no calls), so the bodies of the procedures do not matter.
-/

namespace ImperativeOptimization

variable {ι S : Type}

/-- Every weight multiplied by `d`. -/
def Cmd.scale (d : ℕ) : Cmd ι S → Cmd ι S
  | .skip => .skip
  | .atom w r => .atom (d * w) r
  | .seq c₁ c₂ => .seq (c₁.scale d) (c₂.scale d)
  | .ite w b c₁ c₂ => .ite (d * w) b (c₁.scale d) (c₂.scale d)
  | .while w b c => .while (d * w) b (c.scale d)
  | .call w p => .call (d * w) p

theorem exec_scale {Φ : ι → Cmd ι S} (d : ℕ) {c : Cmd ι S} {s t : S} {n : ℕ}
    (h : Exec Φ c s t n) : Exec (fun p => (Φ p).scale d) (c.scale d) s t (d * n) := by
  induction h with
  | skip s => simpa [Cmd.scale] using Exec.skip (Φ := fun p => (Φ p).scale d) s
  | atom h => exact Exec.atom h
  | seq _ _ ih₁ ih₂ => rw [Nat.mul_add]; exact Exec.seq ih₁ ih₂
  | iteTrue hb _ ih => rw [Nat.mul_add]; exact Exec.iteTrue hb ih
  | iteFalse hb _ ih => rw [Nat.mul_add]; exact Exec.iteFalse hb ih
  | whileFalse hb => exact Exec.whileFalse hb
  | whileTrue hb _ _ ih₁ ih₂ => rw [Nat.mul_add, Nat.mul_add]; exact Exec.whileTrue hb ih₁ ih₂
  | call _ ih => rw [Nat.mul_add]; exact Exec.call ih

theorem pre_scale {Φ : ι → Cmd ι S} (d : ℕ) {c : Cmd ι S} {s : S} {n : ℕ}
    (h : Pre Φ c s n) : Pre (fun p => (Φ p).scale d) (c.scale d) s (d * n) := by
  induction h with
  | stop c s => simpa using Pre.stop (Φ := fun p => (Φ p).scale d) (c.scale d) s
  | done h => exact Pre.done (exec_scale d h)
  | seqLeft _ ih => exact Pre.seqLeft ih
  | seqRight h₁ _ ih => rw [Nat.mul_add]; exact Pre.seqRight (exec_scale d h₁) ih
  | iteTrue hb _ ih => rw [Nat.mul_add]; exact Pre.iteTrue hb ih
  | iteFalse hb _ ih => rw [Nat.mul_add]; exact Pre.iteFalse hb ih
  | whileBody hb _ ih => rw [Nat.mul_add]; exact Pre.whileBody hb ih
  | whileNext hb h₁ _ ih => rw [Nat.mul_add, Nat.mul_add]; exact Pre.whileNext hb (exec_scale d h₁) ih
  | call _ ih => rw [Nat.mul_add]; exact Pre.call ih

namespace Checker

theorem scaleW_toCmd (d : ℕ) (c : PCmd) : (c.scaleW d).toCmd = c.toCmd.scale d := by
  induction c <;> simp_all [PCmd.scaleW, PCmd.toCmd, Cmd.scale]

/-- **A certificate with a divisor.** If the program with every cost multiplied by `d` is
    accepted with the potential `A` (no contracts), every execution prefix of the program from
    the precondition costs at most `A / d`, and every terminating one ends in `Q`. -/
theorem scaled_sound (Φ : ℕ → Cmd ℕ Env) {P Q : List Lin} {A B : QPot} {c : PCmd} {d : ℕ}
    (hd : 0 < d) (h : checkPot [] P A (c.scaleW d) Q B = true) (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ n, Pre Φ c.toCmd σ n → n ≤ qVal A ρ σ / d) ∧
      (∀ t n, Exec Φ c.toCmd σ t n → holds Q ρ t) := by
  have hs := checkPot_sound (fun p => (Φ p).scale d) (contractsOk_nil _) (c.scaleW d) P A Q B h ρ σ hσ
  rw [scaleW_toCmd] at hs
  refine ⟨fun n hn => ?_, fun t n hn => (hs.2 t (d * n) (exec_scale d hn)).1⟩
  have := hs.1 (d * n) (pre_scale d hn)
  exact (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact this)

/-- A number from a certificate with a divisor: the potential at most `d · N` under the
    precondition (`qLe P 0 A (kq (d * N))`), so every execution costs at most `N`. -/
theorem scaled_num_le (Φ : ℕ → Cmd ℕ Env) {P Q : List Lin} {A B : QPot} {c : PCmd} {d N : ℕ}
    (hd : 0 < d) (h : checkPot [] P A (c.scaleW d) Q B = true) {cN : QCert}
    (hN : qLe P 0 A (kq (d * N)) cN = true) {ρ σ : Env} (hσ : holds P ρ σ) {n : ℕ}
    (hn : Pre Φ c.toCmd σ n) : n ≤ N := by
  have h1 := (scaled_sound Φ hd h ρ σ hσ).1 n hn
  have h2 := qLe_sound hN hσ
  rw [qVal_kq] at h2
  calc n ≤ qVal A ρ σ / d := h1
    _ ≤ d * N / d := Nat.div_le_div_right (by omega)
    _ = N := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel N hd

end Checker

namespace MiniC
open Checker

/-- **A validated certificate with a divisor**: the program of the certificate (without the
    divisor) is the lowering of the mini-C source, and the program with every cost multiplied
    by `d` is accepted with the potential `A`; then every execution of the source costs at most
    `A / d`. -/
theorem scaledValidated_sound (Φ : ℕ → Cmd ℕ Env) {P Q : List Lin} {A B : QPot} {c : PCmd}
    {d : ℕ} (hd : 0 < d) (h : checkPot [] P A (c.scaleW d) Q B = true) {r : ℕ} {j : JStmt}
    (hv : validateJ [] 0 c.erase r j = true)
    (hΦ : ∀ p, p < 0 → Quiet 0 (costVar :: ghostSet r j) (ghostSet r j) (Φ p))
    (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ qVal A ρ σ / d) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds Q ρ τ') := by
  refine validateJ_transfer (Φ := Φ) (by simp) hv hΦ (I := holds P ρ) (O := holds Q ρ)
    (K := fun σ => qVal A ρ σ / d) (fun s hs => ?_) σ hσ
  rw [erase_toCmd]
  exact scaled_sound Φ hd h ρ s hs

end MiniC

end ImperativeOptimization
