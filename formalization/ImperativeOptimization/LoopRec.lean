/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.Language

/-!
# Loops as tail recursion

A loop `while b do c` runs as a call of a procedure whose body is
`if b then (c; call itself) else skip`: the same final states at the same costs
(`exec_while_call`, `pre_while_call`, McCarthy's reading of iteration as recursion). The rule
for recursive procedures with potentials (`validPot_rec`, by induction on a rank that falls at
each call, as the rule `call` of `Derivable`) then gives the loop rule: with the invariant
potential as the rank, which falls by at least the cost of the test at each iteration,
`validPot_while_of_rec` is `validPot_while` for tests of positive cost. A loop whose body calls
other procedures is handled by adding the loop's procedure to the program (`Cmd.map`,
`exec_map`, `pre_map`: the program's procedures renamed).
-/

namespace ImperativeOptimization

variable {ι κ S : Type}

/-- The command with its procedures renamed by `f`. -/
def Cmd.map (f : ι → κ) : Cmd ι S → Cmd κ S
  | .skip => .skip
  | .atom w r => .atom w r
  | .seq c₁ c₂ => .seq (c₁.map f) (c₂.map f)
  | .ite w b c₁ c₂ => .ite w b (c₁.map f) (c₂.map f)
  | .while w b c => .while w b (c.map f)
  | .call w p => .call w (f p)
  | .frame k c => .frame k (c.map f)

section Map

variable {Φ : ι → Cmd ι S} {Ψ : κ → Cmd κ S} {f : ι → κ}

/-- Executions of a program are those of the program with its procedures renamed. -/
theorem exec_map (hΨ : ∀ p, Ψ (f p) = (Φ p).map f) {c : Cmd ι S} {s t : S} {n : ℕ}
    (h : Exec Φ c s t n) : Exec Ψ (c.map f) s t n := by
  induction h with
  | skip s => exact Exec.skip s
  | atom h => exact Exec.atom h
  | seq _ _ ih₁ ih₂ => exact Exec.seq ih₁ ih₂
  | iteTrue hb _ ih => exact Exec.iteTrue hb ih
  | iteFalse hb _ ih => exact Exec.iteFalse hb ih
  | whileFalse hb => exact Exec.whileFalse hb
  | whileTrue hb _ _ ih₁ ih₂ => exact Exec.whileTrue hb ih₁ ih₂
  | @call w p _ _ _ _ ih => exact Exec.call (by rw [hΨ p]; exact ih)
  | frame _ ih => exact Exec.frame ih

theorem exec_unmap (hΨ : ∀ p, Ψ (f p) = (Φ p).map f) :
    ∀ {c : Cmd ι S} {s t : S} {n : ℕ}, Exec Ψ (c.map f) s t n → Exec Φ c s t n := by
  intro c s t n h
  generalize hc : c.map f = d at h
  induction h generalizing c with
  | skip s => cases c <;> simp [Cmd.map] at hc; exact Exec.skip s
  | atom h =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Exec.atom h
  | seq _ _ ih₁ ih₂ =>
    cases c <;> simp [Cmd.map] at hc
    exact Exec.seq (ih₁ hc.1) (ih₂ hc.2)
  | iteTrue hb _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, h₁, _⟩ := hc
    exact Exec.iteTrue hb (ih h₁)
  | iteFalse hb _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, _, h₂⟩ := hc
    exact Exec.iteFalse hb (ih h₂)
  | whileFalse hb =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, _⟩ := hc
    exact Exec.whileFalse hb
  | whileTrue hb _ _ ih₁ ih₂ =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, h₁⟩ := hc
    exact Exec.whileTrue hb (ih₁ h₁) (ih₂ (by simp [Cmd.map, h₁]))
  | call _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Exec.call (ih (hΨ _).symm)
  | frame _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, h₁⟩ := hc
    exact Exec.frame (ih h₁)

theorem pre_map (hΨ : ∀ p, Ψ (f p) = (Φ p).map f) {c : Cmd ι S} {s : S} {n : ℕ}
    (h : Pre Φ c s n) : Pre Ψ (c.map f) s n := by
  induction h with
  | stop c s => exact Pre.stop _ s
  | done h => exact Pre.done (exec_map hΨ h)
  | seqLeft _ ih => exact Pre.seqLeft ih
  | seqRight h₁ _ ih => exact Pre.seqRight (exec_map hΨ h₁) ih
  | iteTrue hb _ ih => exact Pre.iteTrue hb ih
  | iteFalse hb _ ih => exact Pre.iteFalse hb ih
  | whileBody hb _ ih => exact Pre.whileBody hb ih
  | whileNext hb h₁ _ ih => exact Pre.whileNext hb (exec_map hΨ h₁) ih
  | @call w p _ _ _ ih => exact Pre.call (by rw [hΨ p]; exact ih)
  | frame _ ih => exact Pre.frame ih

theorem pre_unmap (hΨ : ∀ p, Ψ (f p) = (Φ p).map f) :
    ∀ {c : Cmd ι S} {s : S} {n : ℕ}, Pre Ψ (c.map f) s n → Pre Φ c s n := by
  intro c s n h
  generalize hc : c.map f = d at h
  induction h generalizing c with
  | stop _ s => exact Pre.stop c s
  | done h => subst hc; exact Pre.done (exec_unmap hΨ h)
  | seqLeft _ ih =>
    cases c <;> simp [Cmd.map] at hc
    exact Pre.seqLeft (ih hc.1)
  | seqRight h₁ _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Pre.seqRight (exec_unmap hΨ h₁) (ih rfl)
  | iteTrue hb _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, h₁, _⟩ := hc
    exact Pre.iteTrue hb (ih h₁)
  | iteFalse hb _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, _, h₂⟩ := hc
    exact Pre.iteFalse hb (ih h₂)
  | whileBody hb _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, h₁⟩ := hc
    exact Pre.whileBody hb (ih h₁)
  | whileNext hb h₁ _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl, hb₁⟩ := hc
    subst hb₁
    exact Pre.whileNext hb (exec_unmap hΨ h₁) (ih (by simp [Cmd.map]))
  | call _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Pre.call (ih (hΨ _).symm)
  | frame _ ih =>
    cases c <;> simp [Cmd.map] at hc
    obtain ⟨rfl, h₁⟩ := hc
    exact Pre.frame (ih h₁)

/-- A triple with potentials holds of a command exactly when it holds of the command with its
    procedures renamed. -/
theorem validPot_map_iff (hΨ : ∀ p, Ψ (f p) = (Φ p).map f) {P Q : S → Prop} {A B : S → ℕ}
    {c : Cmd ι S} : ValidPot Ψ P A (c.map f) Q B ↔ ValidPot Φ P A c Q B := by
  constructor
  · intro h s hs
    exact ⟨fun n hn => (h s hs).1 n (pre_map hΨ hn), fun t n he => (h s hs).2 t n (exec_map hΨ he)⟩
  · intro h s hs
    exact ⟨fun n hn => (h s hs).1 n (pre_unmap hΨ hn),
      fun t n he => (h s hs).2 t n (exec_unmap hΨ he)⟩

end Map

section Tail

variable {Φ : ι → Cmd ι S}

/-- **A loop is a tail call.** In a program whose procedure `p` is `if b then (c; call p) else
    skip` (the test costing `w`, the call nothing), the loop and a call of `p` end in the same
    states at the same costs. -/
theorem exec_while_call {p : ι} {w : ℕ} {b : S → Bool} {c : Cmd ι S}
    (hp : Φ p = Cmd.ite w b (Cmd.seq c (Cmd.call 0 p)) Cmd.skip) {s t : S} {n : ℕ}
    (h : Exec Φ (Cmd.while w b c) s t n) : Exec Φ (Cmd.call 0 p) s t n := by
  generalize hW : Cmd.while w b c = W at h
  induction h with
  | whileFalse hb =>
    cases hW
    have := Exec.call (w := 0) (p := p) (Φ := Φ) (by rw [hp]; exact Exec.iteFalse hb (Exec.skip _))
    simpa using this
  | whileTrue hb e₁ _ _ ih₂ =>
    cases hW
    have := Exec.call (w := 0) (p := p) (Φ := Φ)
      (by rw [hp]; exact Exec.iteTrue hb (Exec.seq e₁ (ih₂ rfl)))
    simpa [Nat.add_assoc] using this
  | _ => cases hW

/-- The same for execution prefixes. -/
theorem pre_while_call {p : ι} {w : ℕ} {b : S → Bool} {c : Cmd ι S}
    (hp : Φ p = Cmd.ite w b (Cmd.seq c (Cmd.call 0 p)) Cmd.skip) {s : S} {n : ℕ}
    (h : Pre Φ (Cmd.while w b c) s n) : Pre Φ (Cmd.call 0 p) s n := by
  generalize hW : Cmd.while w b c = W at h
  induction h with
  | stop => exact Pre.stop _ _
  | done e => subst hW; exact Pre.done (exec_while_call hp e)
  | whileBody hb h₁ _ =>
    cases hW
    have := Pre.call (w := 0) (p := p) (Φ := Φ) (by rw [hp]; exact Pre.iteTrue hb (Pre.seqLeft h₁))
    simpa using this
  | whileNext hb e₁ _ ih =>
    cases hW
    have := Pre.call (w := 0) (p := p) (Φ := Φ)
      (by rw [hp]; exact Pre.iteTrue hb (Pre.seqRight e₁ (ih rfl)))
    simpa [Nat.add_assoc] using this
  | _ => cases hW

end Tail

section Rec

variable {Φ : ι → Cmd ι S}

/-- A call costs its weight, then the body. -/
theorem validPot_call {P Q : S → Prop} {A B : S → ℕ} {w : ℕ} {p : ι}
    (h : ValidPot Φ P A (Φ p) Q B) : ValidPot Φ P (fun s => w + A s) (Cmd.call w p) Q B := by
  intro s hP
  beta_reduce
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => exact Nat.zero_le _
    | done he =>
      cases he with
      | call e => have := ((h s hP).2 _ _ e).2; omega
    | call hb => have := (h s hP).1 _ hb; omega
  · cases he with
    | call e =>
      obtain ⟨hq, hn⟩ := (h s hP).2 _ _ e
      exact ⟨hq, by omega⟩

/-- What a command leaves is below `v` when its potential at the start is. -/
theorem validPot_post_lt {P Q : S → Prop} {A B : S → ℕ} {c : Cmd ι S} {v : ℕ}
    (h : ValidPot Φ P A c Q B) (hv : ∀ s, P s → A s < v) :
    ValidPot Φ P A c (fun t => Q t ∧ B t < v) B := by
  intro s hs
  refine ⟨(h s hs).1, fun t n he => ?_⟩
  obtain ⟨hq, hn⟩ := (h s hs).2 t n he
  have := hv s hs
  exact ⟨⟨hq, by omega⟩, hn⟩

/-- **Recursive procedures with potentials.** Procedures `pk j`, each called with weight `w j`,
    with a precondition, a potential at least `w j`, a postcondition and a potential left; if the
    body of each, from its precondition where its rank is `v`, meets its triple (with the call's
    weight taken off the potential) whenever the calls at a rank below `v` meet theirs, then every
    call meets its triple. The rule `call` of `Derivable`, with potentials. -/
theorem validPot_rec {K : Type} (pk : K → ι) (w : K → ℕ) (P Q : K → S → Prop) (A B : K → S → ℕ)
    (rank : K → S → ℕ)
    (h : ∀ k v, (∀ j, ValidPot Φ (fun s => P j s ∧ rank j s < v) (A j) (Cmd.call (w j) (pk j))
        (Q j) (B j)) →
      ValidPot Φ (fun s => P k s ∧ rank k s = v) (fun s => A k s - w k) (Φ (pk k)) (Q k) (B k))
    (hw : ∀ k s, P k s → w k ≤ A k s) :
    ∀ k, ValidPot Φ (P k) (A k) (Cmd.call (w k) (pk k)) (Q k) (B k) := by
  have key : ∀ v k, ValidPot Φ (fun s => P k s ∧ rank k s < v) (A k) (Cmd.call (w k) (pk k))
      (Q k) (B k) := by
    intro v
    induction v with
    | zero => intro k s hs; exact absurd hs.2 (Nat.not_lt_zero _)
    | succ v ih =>
      intro k s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs.2 with hlt | heq
      · exact ih k s ⟨hs.1, hlt⟩
      · have hb := validPot_call (w := w k) (h k v ih)
        have hA : w k + (A k s - w k) = A k s := by have := hw k s hs.1; omega
        have := hb s ⟨hs.1, heq⟩
        beta_reduce at this
        rw [hA] at this
        exact this
  intro k s hs
  exact key (rank k s + 1) k s ⟨hs, Nat.lt_succ_self _⟩

end Rec

section LoopOfRec

variable {Φ : ι → Cmd ι S}

/-- **The loop rule from the recursion rule.** For a test of positive cost, `validPot_while`
    follows from `validPot_rec`: the loop is a call of the procedure `if b then (c; call) else
    skip`, added to the program (`Option ι`), and its rank is the invariant potential, which falls
    by at least the cost of the test at each iteration. -/
theorem validPot_while_of_rec {I : S → Prop} {A Ab B : S → ℕ} {w : ℕ} (hw : 1 ≤ w)
    {b : S → Bool} {c : Cmd ι S}
    (h_body : ValidPot Φ (fun s => I s ∧ b s = true) Ab c I A)
    (h_test : ∀ s, I s → b s = true → w + Ab s ≤ A s)
    (h_exit : ∀ s, I s → b s = false → w + B s ≤ A s) :
    ValidPot Φ I A (Cmd.while w b c) (fun t => I t ∧ b t = false) B := by
  -- the program with the loop's procedure, `none`
  let Ψ : Option ι → Cmd (Option ι) S := fun
    | none => Cmd.ite w b (Cmd.seq (c.map some) (Cmd.call 0 none)) Cmd.skip
    | some q => (Φ q).map some
  have hΨ : ∀ q, Ψ (some q) = (Φ q).map some := fun _ => rfl
  have hp : Ψ none = Cmd.ite w b (Cmd.seq (c.map some) (Cmd.call 0 none)) Cmd.skip := rfl
  have hb' : ValidPot Ψ (fun s => I s ∧ b s = true) Ab (c.map some) I A :=
    (validPot_map_iff hΨ).mpr h_body
  -- the call of the loop's procedure, by the recursion rule with the invariant potential as rank
  have hcall := validPot_rec (Φ := Ψ) (K := Unit) (fun _ => none) (fun _ => 0) (fun _ => I)
    (fun _ s => I s ∧ b s = false) (fun _ => A) (fun _ => B) (fun _ => A) (fun _ v ih => by
      rw [hp]
      refine validPot_ite (A₁ := Ab) (A₂ := B) ?_ ?_ ?_
      · refine validPot_seq (R := fun u => I u ∧ A u < v) (A₁ := A) ?_ (ih ())
        refine validPot_post_lt
          (validPot_conseq (fun s hs => ⟨⟨hs.1.1, hs.2⟩, le_refl _⟩) hb' (fun t ht => ⟨ht, le_refl _⟩))
          (fun s hs => ?_)
        have := h_test s hs.1.1 hs.2
        omega
      · exact validPot_conseq (fun s hs => ⟨⟨hs.1.1, hs.2⟩, le_refl _⟩) (validPot_skip _ B)
          (fun t ht => ⟨ht, le_refl _⟩)
      · intro s hs
        exact ⟨fun hb₁ => by have := h_test s hs.1 hb₁; omega,
          fun hb₁ => by have := h_exit s hs.1 hb₁; omega⟩) (fun _ _ _ => Nat.zero_le _) ()
  -- the loop runs as that call
  have hwhile : ValidPot Ψ I A (Cmd.while w b (c.map some)) (fun t => I t ∧ b t = false) B := by
    intro s hs
    exact ⟨fun n hn => (hcall s hs).1 n (pre_while_call hp hn),
      fun t n he => (hcall s hs).2 t n (exec_while_call hp he)⟩
  exact (validPot_map_iff (c := Cmd.while w b c) hΨ).mp hwhile

end LoopOfRec

end ImperativeOptimization
