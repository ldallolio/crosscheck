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
bodies being scaled too (`exec_scale`, `pre_scale`), and conversely (`exec_unscale`,
`pre_unscale`). So a callee that meets its summary meets, once scaled, the summary with its bound
multiplied by `d` (`funSpec_scale`, `contractsOk_scale`): the checker multiplies the bounds of the
contracts by `d` too.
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
  | .frame k c => .frame k (c.scale d)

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
  | frame _ ih => exact Exec.frame ih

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
  | frame _ ih => exact Pre.frame ih

/-- Conversely, every execution of a scaled command is one of the command, `d` times
    cheaper. -/
theorem exec_unscale {Φ : ι → Cmd ι S} (d : ℕ) {c' : Cmd ι S} {s t : S} {m : ℕ}
    (h : Exec (fun p => (Φ p).scale d) c' s t m) :
    ∀ c : Cmd ι S, c' = c.scale d → ∃ n, m = d * n ∧ Exec Φ c s t n := by
  induction h with
  | skip s =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    exact ⟨0, by simp, Exec.skip s⟩
  | atom hr =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, rfl, Exec.atom hr⟩
  | seq _ _ ih₁ ih₂ =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n₁, rfl, h₁⟩ := ih₁ _ rfl
    obtain ⟨n₂, rfl, h₂⟩ := ih₂ _ rfl
    exact ⟨n₁ + n₂, by ring, Exec.seq h₁ h₂⟩
  | iteTrue hb _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Exec.iteTrue hb h⟩
  | iteFalse hb _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Exec.iteFalse hb h⟩
  | whileFalse hb =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨_, rfl, Exec.whileFalse hb⟩
  | whileTrue hb _ _ ih₁ ih₂ =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨n₁, rfl, h₁⟩ := ih₁ _ rfl
    obtain ⟨n₂, hn₂, h₂⟩ := ih₂ (.while _ _ _) rfl
    subst hn₂
    exact ⟨_ + n₁ + n₂, by ring, Exec.whileTrue hb h₁ h₂⟩
  | call _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Exec.call h⟩
  | frame _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨n, rfl, Exec.frame h⟩

/-- Every execution prefix of a scaled command is one of the command, `d` times cheaper. -/
theorem pre_unscale {Φ : ι → Cmd ι S} (d : ℕ) {c' : Cmd ι S} {s : S} {m : ℕ}
    (h : Pre (fun p => (Φ p).scale d) c' s m) :
    ∀ c : Cmd ι S, c' = c.scale d → ∃ n, m = d * n ∧ Pre Φ c s n := by
  induction h with
  | stop c s => intro c₀ _; exact ⟨0, by simp, Pre.stop c₀ s⟩
  | done he =>
    intro c hc; subst hc
    obtain ⟨n, rfl, he'⟩ := exec_unscale d he c rfl
    exact ⟨n, rfl, Pre.done he'⟩
  | seqLeft _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨n, rfl, Pre.seqLeft h⟩
  | seqRight he _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n₁, rfl, he'⟩ := exec_unscale d he _ rfl
    obtain ⟨n₂, rfl, h₂⟩ := ih _ rfl
    exact ⟨n₁ + n₂, by ring, Pre.seqRight he' h₂⟩
  | iteTrue hb _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Pre.iteTrue hb h⟩
  | iteFalse hb _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Pre.iteFalse hb h⟩
  | whileBody hb _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Pre.whileBody hb h⟩
  | whileNext hb he _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨n₁, rfl, he'⟩ := exec_unscale d he _ rfl
    obtain ⟨n₂, hn₂, h₂⟩ := ih (.while _ _ _) rfl
    subst hn₂
    exact ⟨_ + n₁ + n₂, by ring, Pre.whileNext hb he' h₂⟩
  | call _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨_ + n, by ring, Pre.call h⟩
  | frame _ ih =>
    intro c hc; cases c <;> simp [Cmd.scale] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨n, rfl, h⟩ := ih _ rfl
    exact ⟨n, rfl, Pre.frame h⟩

namespace Checker

/-- A callee that meets its summary meets, once scaled, the summary with its bound multiplied by
    `d`. -/
theorem funSpec_scale {Φ : ℕ → Cmd ℕ Env} (d : ℕ) {f : ℕ} {F : FunCert} (h : FunSpec Φ f F) :
    FunSpec (fun p => (Φ p).scale d) f (F.scaleB d) := by
  refine ⟨fun ρ s hs => ⟨fun m hm => ?_, fun t m hm => ?_⟩, fun ρ s t m hs hm x hx => ?_⟩
  · obtain ⟨n, rfl, hn⟩ := pre_unscale d hm (Φ f) rfl
    have hc : (F.scaleB d).cost ρ = d * F.cost ρ := by
      simp only [FunCert.cost, FunCert.scaleB, SB.eval_smul, List.map_map, Function.comp_def,
        Nat.mul_add, ← List.sum_map_mul_left, Nat.mul_assoc]
    rw [hc]
    exact Nat.mul_le_mul_left d ((h.1 ρ s hs).1 n hn)
  · obtain ⟨n, rfl, hn⟩ := exec_unscale d hm (Φ f) rfl
    exact (h.1 ρ s hs).2 t n hn
  · obtain ⟨n, rfl, hn⟩ := exec_unscale d hm (Φ f) rfl
    exact h.2 ρ s t n hs hn x hx

theorem contractsOk_scale {Φ : ℕ → Cmd ℕ Env} (d : ℕ) {Γ : List (Option FunCert)}
    (h : ContractsOk Φ Γ) :
    ContractsOk (fun p => (Φ p).scale d) (Γ.map (Option.map (FunCert.scaleB d))) := by
  intro f F hF
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hF
  obtain ⟨o, ho, G, rfl, rfl⟩ := hF
  exact funSpec_scale d (h f G ho)

theorem scaleW_toCmd (d : ℕ) (c : PCmd) : (c.scaleW d).toCmd = c.toCmd.scale d := by
  induction c <;> simp_all [PCmd.scaleW, PCmd.toCmd, Cmd.scale]

/-- **A certificate with a divisor.** If the program with every cost multiplied by `d` is
    accepted with the potential `A`, the callees' bounds multiplied by `d` too, every execution
    prefix of the program from the precondition costs at most `A / d`, and every terminating one
    ends in `Q`. -/
theorem scaled_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd} {d : ℕ} (hd : 0 < d)
    (h : checkPot (Γ.map (Option.map (FunCert.scaleB d))) P A (c.scaleW d) Q B = true)
    (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ n, Pre Φ c.toCmd σ n → n ≤ qVal A ρ σ / d) ∧
      (∀ t n, Exec Φ c.toCmd σ t n → holds Q ρ t) := by
  have hs := checkPot_sound (fun p => (Φ p).scale d) (contractsOk_scale d hΓ) (c.scaleW d) P A Q B h ρ σ hσ
  rw [scaleW_toCmd] at hs
  refine ⟨fun n hn => ?_, fun t n hn => (hs.2 t (d * n) (exec_scale d hn)).1⟩
  have := hs.1 (d * n) (pre_scale d hn)
  exact (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact this)

/-- A number from a certificate with a divisor: the potential at most `d · N` under the
    precondition (`qLe P 0 A (kq (d * N))`), so every execution costs at most `N`. -/
theorem scaled_num_le (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ)
    {P Q : List Lin} {A B : QPot} {c : PCmd} {d N : ℕ} (hd : 0 < d)
    (h : checkPot (Γ.map (Option.map (FunCert.scaleB d))) P A (c.scaleW d) Q B = true) {cN : QCert}
    (hN : qLe P 0 A (kq (d * N)) cN = true) {ρ σ : Env} (hσ : holds P ρ σ) {n : ℕ}
    (hn : Pre Φ c.toCmd σ n) : n ≤ N := by
  have h1 := (scaled_sound Φ hΓ hd h ρ σ hσ).1 n hn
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
theorem scaledValidated_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    (hΓ : ContractsOk Φ Γ) {P Q : List Lin} {A B : QPot} {c : PCmd} {d : ℕ} (hd : 0 < d)
    (h : checkPot (Γ.map (Option.map (FunCert.scaleB d))) P A (c.scaleW d) Q B = true)
    {r : ℕ} {j : JStmt} (hv : validateJ [] Γ.length c.erase r j = true)
    (hΦ : ∀ p, p < Γ.length → Quiet Γ.length (costVar :: ghostSet r j) (ghostSet r j) (Φ p))
    (ρ σ : Env) (hσ : holds P ρ σ) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ qVal A ρ σ / d) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds Q ρ τ') := by
  refine validateJ_transfer (Φ := Φ) (by simp) hv hΦ (I := holds P ρ) (O := holds Q ρ)
    (K := fun σ => qVal A ρ σ / d) (fun s hs => ?_) σ hσ
  rw [erase_toCmd]
  exact scaled_sound Φ hΓ hd h ρ s hs

end MiniC

end ImperativeOptimization
