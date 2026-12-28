/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Tactic

namespace ImperativeOptimization

/-!
# A small imperative language with costs, and a sound cost logic

The other modules prove bounds for one loop or one recursion scheme at a time. This
module defines a *language* and proves that the rules by which a cost analysis composes
bounds are sound for every program of it.

* `Cmd ι S`: commands over a state type `S`: `skip`, atomic actions with a weight and a
  (possibly nondeterministic or partial) transition relation, sequence, conditional,
  `while` (the tests having a weight too) and calls of procedures named by `ι`, whose
  bodies are given by an environment `Φ : ι → Cmd ι S`. Procedures may be recursive.
* `Exec Φ c s t n`: `c` started in `s` terminates in `t` with cost `n` (big-step).
* `Pre Φ c s n`: some execution of `c` from `s`, **not necessarily terminated**, has
  accumulated cost `n`. Bounding `Pre` bounds diverging executions as well.
* `Valid Φ P c B Q`: from every state satisfying `P`, every execution prefix of `c` costs
  at most `B`, and every terminating execution ends in a state satisfying `Q`.
* `valid_skip`, `valid_atom`, `valid_seq`, `valid_ite`, `valid_while`, `valid_call`,
  `valid_conseq`: the rules. `valid_while` is the ranking certificate under an invariant
  and a context (`Certificate.ranking_bound_of_context`) combined with the loop cost
  formula.
* `Derivable Φ Γ`: the same rules as an inductive proof system, relative to a set `Γ` of
  *assumed* triples (contracts of code that is not analysed, such as library functions),
  with a rule for calls of possibly recursive procedures. `soundness` shows that
  everything derivable is valid provided the assumed triples are.
* `ValidSym`: bounds that are functions of the initial state (*symbolic* bounds), with
  the rule `validSym_call` that instantiates such a summary at a call site.
-/

/-- Commands. `atom w r` performs a step of the relation `r` at cost `w`; the tests of
    `ite` and `while` cost `w`; `call w p` runs the body of procedure `p` after paying
    `w`. -/
inductive Cmd (ι S : Type) where
  | skip : Cmd ι S
  | atom (w : ℕ) (r : S → S → Prop) : Cmd ι S
  | seq (c₁ c₂ : Cmd ι S) : Cmd ι S
  | ite (w : ℕ) (b : S → Bool) (c₁ c₂ : Cmd ι S) : Cmd ι S
  | while (w : ℕ) (b : S → Bool) (c : Cmd ι S) : Cmd ι S
  | call (w : ℕ) (p : ι) : Cmd ι S
  /-- `c`, then the state `k s t` from the state `s` before it and the state `t` after it: for
      a call of a function that may run again during the call, the caller's own variables put
      back (each activation of a C function has its own locals), `k s t` taking them from `s`
      and the rest from `t`. -/
  | frame (k : S → S → S) (c : Cmd ι S) : Cmd ι S

variable {ι S : Type}

/-- Big-step semantics with cost: `Exec Φ c s t n` means that `c`, started in `s`, can
    terminate in `t` after spending `n`, the procedure bodies being given by `Φ`. -/
inductive Exec (Φ : ι → Cmd ι S) : Cmd ι S → S → S → ℕ → Prop where
  | skip (s : S) : Exec Φ Cmd.skip s s 0
  | atom {w : ℕ} {r : S → S → Prop} {s t : S} (h : r s t) : Exec Φ (Cmd.atom w r) s t w
  | seq {c₁ c₂ : Cmd ι S} {s u t : S} {n₁ n₂ : ℕ}
      (h₁ : Exec Φ c₁ s u n₁) (h₂ : Exec Φ c₂ u t n₂) : Exec Φ (Cmd.seq c₁ c₂) s t (n₁ + n₂)
  | iteTrue {w : ℕ} {b : S → Bool} {c₁ c₂ : Cmd ι S} {s t : S} {n : ℕ}
      (hb : b s = true) (h : Exec Φ c₁ s t n) : Exec Φ (Cmd.ite w b c₁ c₂) s t (w + n)
  | iteFalse {w : ℕ} {b : S → Bool} {c₁ c₂ : Cmd ι S} {s t : S} {n : ℕ}
      (hb : b s = false) (h : Exec Φ c₂ s t n) : Exec Φ (Cmd.ite w b c₁ c₂) s t (w + n)
  | whileFalse {w : ℕ} {b : S → Bool} {c : Cmd ι S} {s : S} (hb : b s = false) :
      Exec Φ (Cmd.while w b c) s s w
  | whileTrue {w : ℕ} {b : S → Bool} {c : Cmd ι S} {s u t : S} {n₁ n₂ : ℕ}
      (hb : b s = true) (h₁ : Exec Φ c s u n₁) (h₂ : Exec Φ (Cmd.while w b c) u t n₂) :
      Exec Φ (Cmd.while w b c) s t (w + n₁ + n₂)
  | call {w : ℕ} {p : ι} {s t : S} {n : ℕ} (h : Exec Φ (Φ p) s t n) :
      Exec Φ (Cmd.call w p) s t (w + n)
  | frame {k : S → S → S} {c : Cmd ι S} {s t : S} {n : ℕ} (h : Exec Φ c s t n) :
      Exec Φ (Cmd.frame k c) s (k s t) n

/-- Cost of execution prefixes: `Pre Φ c s n` means that an execution of `c` from `s`,
    possibly interrupted or still running, has spent `n`. -/
inductive Pre (Φ : ι → Cmd ι S) : Cmd ι S → S → ℕ → Prop where
  | stop (c : Cmd ι S) (s : S) : Pre Φ c s 0
  | done {c : Cmd ι S} {s t : S} {n : ℕ} (h : Exec Φ c s t n) : Pre Φ c s n
  | seqLeft {c₁ c₂ : Cmd ι S} {s : S} {n : ℕ} (h : Pre Φ c₁ s n) : Pre Φ (Cmd.seq c₁ c₂) s n
  | seqRight {c₁ c₂ : Cmd ι S} {s u : S} {n₁ n₂ : ℕ}
      (h₁ : Exec Φ c₁ s u n₁) (h₂ : Pre Φ c₂ u n₂) : Pre Φ (Cmd.seq c₁ c₂) s (n₁ + n₂)
  | iteTrue {w : ℕ} {b : S → Bool} {c₁ c₂ : Cmd ι S} {s : S} {n : ℕ}
      (hb : b s = true) (h : Pre Φ c₁ s n) : Pre Φ (Cmd.ite w b c₁ c₂) s (w + n)
  | iteFalse {w : ℕ} {b : S → Bool} {c₁ c₂ : Cmd ι S} {s : S} {n : ℕ}
      (hb : b s = false) (h : Pre Φ c₂ s n) : Pre Φ (Cmd.ite w b c₁ c₂) s (w + n)
  | whileBody {w : ℕ} {b : S → Bool} {c : Cmd ι S} {s : S} {n : ℕ}
      (hb : b s = true) (h : Pre Φ c s n) : Pre Φ (Cmd.while w b c) s (w + n)
  | whileNext {w : ℕ} {b : S → Bool} {c : Cmd ι S} {s u : S} {n₁ n₂ : ℕ}
      (hb : b s = true) (h₁ : Exec Φ c s u n₁) (h₂ : Pre Φ (Cmd.while w b c) u n₂) :
      Pre Φ (Cmd.while w b c) s (w + n₁ + n₂)
  | call {w : ℕ} {p : ι} {s : S} {n : ℕ} (h : Pre Φ (Φ p) s n) : Pre Φ (Cmd.call w p) s (w + n)
  | frame {k : S → S → S} {c : Cmd ι S} {s : S} {n : ℕ} (h : Pre Φ c s n) : Pre Φ (Cmd.frame k c) s n

/-- **Validity of a cost triple.** From every state satisfying `P`: every execution
    prefix of `c` costs at most `B`, and every terminating execution ends in `Q`. -/
def Valid (Φ : ι → Cmd ι S) (P : S → Prop) (c : Cmd ι S) (B : ℕ) (Q : S → Prop) : Prop :=
  ∀ s, P s → (∀ n, Pre Φ c s n → n ≤ B) ∧ (∀ t n, Exec Φ c s t n → Q t)

variable {Φ : ι → Cmd ι S}

/-- Under a valid triple, terminating executions cost at most `B` too. -/
theorem Valid.exec_le {P Q : S → Prop} {c : Cmd ι S} {B : ℕ} (h : Valid Φ P c B Q)
    {s t : S} {n : ℕ} (hP : P s) (he : Exec Φ c s t n) : n ≤ B :=
  (h s hP).1 n (Pre.done he)

theorem valid_skip (P : S → Prop) : Valid Φ P Cmd.skip 0 P := by
  intro s hP
  refine ⟨fun n h => ?_, fun t n h => ?_⟩
  · cases h with
    | stop => exact le_refl _
    | done h => cases h; exact le_refl _
  · cases h; exact hP

theorem valid_atom (P Q : S → Prop) (w : ℕ) (r : S → S → Prop)
    (h : ∀ s t, P s → r s t → Q t) : Valid Φ P (Cmd.atom w r) w Q := by
  intro s hP
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => exact Nat.zero_le _
    | done he => cases he; exact le_refl _
  · cases he with
    | atom hr => exact h s t hP hr

/-- A triple whose precondition is unsatisfiable is valid (dead code). -/
theorem valid_unreachable (c : Cmd ι S) (B : ℕ) (Q : S → Prop) :
    Valid Φ (fun _ => False) c B Q :=
  fun _ h => h.elim

/-- **Sequence: costs add.** -/
theorem valid_seq {P R Q : S → Prop} {c₁ c₂ : Cmd ι S} {B₁ B₂ : ℕ}
    (h₁ : Valid Φ P c₁ B₁ R) (h₂ : Valid Φ R c₂ B₂ Q) :
    Valid Φ P (Cmd.seq c₁ c₂) (B₁ + B₂) Q := by
  intro s hP
  have exec_bound : ∀ t n, Exec Φ (Cmd.seq c₁ c₂) s t n → n ≤ B₁ + B₂ ∧ Q t := by
    intro t n he
    cases he with
    | seq e₁ e₂ =>
      have hR := (h₁ s hP).2 _ _ e₁
      have a := h₁.exec_le hP e₁
      have b := h₂.exec_le hR e₂
      exact ⟨by omega, (h₂ _ hR).2 _ _ e₂⟩
  refine ⟨fun n hn => ?_, fun t n he => (exec_bound t n he).2⟩
  cases hn with
  | stop => exact Nat.zero_le _
  | done he => exact (exec_bound _ _ he).1
  | seqLeft hp =>
    have := (h₁ s hP).1 _ hp
    omega
  | seqRight e₁ p₂ =>
    have hR := (h₁ s hP).2 _ _ e₁
    have a := h₁.exec_le hP e₁
    have b := (h₂ _ hR).1 _ p₂
    omega

/-- **Conditional: the test, then the maximum of the branches.** -/
theorem valid_ite {P Q : S → Prop} {w : ℕ} {b : S → Bool} {c₁ c₂ : Cmd ι S} {B₁ B₂ : ℕ}
    (h₁ : Valid Φ (fun s => P s ∧ b s = true) c₁ B₁ Q)
    (h₂ : Valid Φ (fun s => P s ∧ b s = false) c₂ B₂ Q) :
    Valid Φ P (Cmd.ite w b c₁ c₂) (w + max B₁ B₂) Q := by
  intro s hP
  have exec_bound : ∀ t n, Exec Φ (Cmd.ite w b c₁ c₂) s t n → n ≤ w + max B₁ B₂ ∧ Q t := by
    intro t n he
    cases he with
    | iteTrue hb e =>
      have a := h₁.exec_le (P := fun s => P s ∧ b s = true) ⟨hP, hb⟩ e
      exact ⟨by have := le_max_left B₁ B₂; omega, (h₁ s ⟨hP, hb⟩).2 _ _ e⟩
    | iteFalse hb e =>
      have a := h₂.exec_le (P := fun s => P s ∧ b s = false) ⟨hP, hb⟩ e
      exact ⟨by have := le_max_right B₁ B₂; omega, (h₂ s ⟨hP, hb⟩).2 _ _ e⟩
  refine ⟨fun n hn => ?_, fun t n he => (exec_bound t n he).2⟩
  cases hn with
  | stop => exact Nat.zero_le _
  | done he => exact (exec_bound _ _ he).1
  | iteTrue hb p =>
    have a := (h₁ s ⟨hP, hb⟩).1 _ p
    have := le_max_left B₁ B₂
    omega
  | iteFalse hb p =>
    have a := (h₂ s ⟨hP, hb⟩).1 _ p
    have := le_max_right B₁ B₂
    omega

/-- **Call: the call weight, then the body.** -/
theorem valid_call {P Q : S → Prop} {w : ℕ} {p : ι} {B : ℕ}
    (h : Valid Φ P (Φ p) B Q) : Valid Φ P (Cmd.call w p) (w + B) Q := by
  intro s hP
  have exec_bound : ∀ t n, Exec Φ (Cmd.call w p) s t n → n ≤ w + B ∧ Q t := by
    intro t n he
    cases he with
    | call e =>
      have a := h.exec_le hP e
      exact ⟨by omega, (h s hP).2 _ _ e⟩
  refine ⟨fun n hn => ?_, fun t n he => (exec_bound t n he).2⟩
  cases hn with
  | stop => exact Nat.zero_le _
  | done he => exact (exec_bound _ _ he).1
  | call hp =>
    have := (h s hP).1 _ hp
    omega

/-- **Consequence (context rule).** A triple can be used under a stronger precondition,
    with a larger bound and a weaker postcondition. In particular a bound derived for a
    command under a context `P` holds wherever the state satisfies `P`. -/
theorem valid_conseq {P P' Q Q' : S → Prop} {c : Cmd ι S} {B B' : ℕ}
    (hP : ∀ s, P' s → P s) (h : Valid Φ P c B Q) (hB : B ≤ B') (hQ : ∀ t, Q t → Q' t) :
    Valid Φ P' c B' Q' := by
  intro s hs
  exact ⟨fun n hn => le_trans ((h s (hP s hs)).1 n hn) hB,
    fun t n he => hQ t ((h s (hP s hs)).2 t n he)⟩

/-! ### The potential method for loops

One induction on executions serves every loop rule: a potential `P : S → ℕ` that pays,
from each state where the test holds, for the test, the body and the potential of the
state the body ends in (Tarjan's physicist view of amortisation; the invariant potential
of the rule Q:Loop of Carbonneaux, Hoffmann and Shao). The measured loop rule
`valid_whileMono` is the instance with the potential `F ∘ V`, and every other loop rule
(`valid_while`, `valid_whileSum`, `valid_whileSize`) an instance of that. -/

section Potential

/-- **Triple with potentials** (amortised cost). From every state `s` satisfying `P`,
    every execution prefix of `c` costs at most `A s`, and every terminating execution
    ends in a state `t` satisfying `Q` with its cost plus `B t` at most `A s`: the command
    leaves the potential `B` to what follows. `Valid` is the case of a constant `A` and
    `B = 0` (`validPot_iff_valid`). -/
def ValidPot (Φ : ι → Cmd ι S) (P : S → Prop) (A : S → ℕ) (c : Cmd ι S) (Q : S → Prop)
    (B : S → ℕ) : Prop :=
  ∀ s, P s → (∀ n, Pre Φ c s n → n ≤ A s) ∧ ∀ t n, Exec Φ c s t n → Q t ∧ n + B t ≤ A s

theorem validPot_iff_valid {P Q : S → Prop} {c : Cmd ι S} {B : ℕ} :
    ValidPot Φ P (fun _ => B) c Q (fun _ => 0) ↔ Valid Φ P c B Q := by
  constructor
  · intro h s hP
    exact ⟨(h s hP).1, fun t n he => ((h s hP).2 t n he).1⟩
  · intro h s hP
    refine ⟨(h s hP).1, fun t n he => ⟨(h s hP).2 t n he, ?_⟩⟩
    simpa using (h s hP).1 n (Pre.done he)

theorem validPot_conseq {P P' Q Q' : S → Prop} {A A' B B' : S → ℕ} {c : Cmd ι S}
    (hP : ∀ s, P' s → P s ∧ A s ≤ A' s) (h : ValidPot Φ P A c Q B)
    (hQ : ∀ t, Q t → Q' t ∧ B' t ≤ B t) : ValidPot Φ P' A' c Q' B' := by
  intro s hs
  obtain ⟨hPs, hA⟩ := hP s hs
  refine ⟨fun n hn => le_trans ((h s hPs).1 n hn) hA, fun t n he => ?_⟩
  obtain ⟨hq, hn⟩ := (h s hPs).2 t n he
  obtain ⟨hq', hB⟩ := hQ t hq
  exact ⟨hq', by omega⟩

theorem validPot_skip (P : S → Prop) (A : S → ℕ) : ValidPot Φ P A Cmd.skip P A := by
  intro s hP
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => exact Nat.zero_le _
    | done he => cases he; exact Nat.zero_le _
  · cases he; exact ⟨hP, by omega⟩

theorem validPot_atom {P Q : S → Prop} {A B : S → ℕ} (w : ℕ) (r : S → S → Prop)
    (h : ∀ s t, P s → r s t → Q t ∧ w + B t ≤ A s) : ValidPot Φ P A (Cmd.atom w r) Q B := by
  intro s hP
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => exact Nat.zero_le _
    | done he =>
      cases he with
      | atom hr => have := (h s _ hP hr).2; omega
  · cases he with
    | atom hr => exact h s t hP hr

theorem validPot_seq {P R Q : S → Prop} {A A₁ B : S → ℕ} {c₁ c₂ : Cmd ι S}
    (h₁ : ValidPot Φ P A c₁ R A₁) (h₂ : ValidPot Φ R A₁ c₂ Q B) :
    ValidPot Φ P A (Cmd.seq c₁ c₂) Q B := by
  intro s hP
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => exact Nat.zero_le _
    | done he =>
      cases he with
      | seq e₁ e₂ =>
        obtain ⟨hR, hn₁⟩ := (h₁ s hP).2 _ _ e₁
        obtain ⟨_, hn₂⟩ := (h₂ _ hR).2 _ _ e₂
        omega
    | seqLeft p => exact (h₁ s hP).1 _ p
    | seqRight e₁ p =>
      obtain ⟨hR, hn₁⟩ := (h₁ s hP).2 _ _ e₁
      have := (h₂ _ hR).1 _ p
      omega
  · cases he with
    | seq e₁ e₂ =>
      obtain ⟨hR, hn₁⟩ := (h₁ s hP).2 _ _ e₁
      obtain ⟨hQ, hn₂⟩ := (h₂ _ hR).2 _ _ e₂
      exact ⟨hQ, by omega⟩

theorem validPot_ite {P Q : S → Prop} {A A₁ A₂ B : S → ℕ} {w : ℕ} {b : S → Bool}
    {c₁ c₂ : Cmd ι S}
    (h₁ : ValidPot Φ (fun s => P s ∧ b s = true) A₁ c₁ Q B)
    (h₂ : ValidPot Φ (fun s => P s ∧ b s = false) A₂ c₂ Q B)
    (hA : ∀ s, P s → (b s = true → w + A₁ s ≤ A s) ∧ (b s = false → w + A₂ s ≤ A s)) :
    ValidPot Φ P A (Cmd.ite w b c₁ c₂) Q B := by
  intro s hP
  have H := hA s hP
  refine ⟨fun n hn => ?_, fun t n he => ?_⟩
  · cases hn with
    | stop => exact Nat.zero_le _
    | done he =>
      cases he with
      | iteTrue hb e => have := ((h₁ s ⟨hP, hb⟩).2 _ _ e).2; have := H.1 hb; omega
      | iteFalse hb e => have := ((h₂ s ⟨hP, hb⟩).2 _ _ e).2; have := H.2 hb; omega
    | iteTrue hb p => have := (h₁ s ⟨hP, hb⟩).1 _ p; have := H.1 hb; omega
    | iteFalse hb p => have := (h₂ s ⟨hP, hb⟩).1 _ p; have := H.2 hb; omega
  · cases he with
    | iteTrue hb e =>
      obtain ⟨hQ, hn⟩ := (h₁ s ⟨hP, hb⟩).2 _ _ e
      exact ⟨hQ, by have := H.1 hb; omega⟩
    | iteFalse hb e =>
      obtain ⟨hQ, hn⟩ := (h₂ s ⟨hP, hb⟩).2 _ _ e
      exact ⟨hQ, by have := H.2 hb; omega⟩

/-- Terminating executions of a loop whose body is a triple with potentials. -/
theorem validPot_while_exec {I : S → Prop} {A Ab B : S → ℕ} {w : ℕ} {b : S → Bool}
    {c : Cmd ι S} (h_body : ValidPot Φ (fun s => I s ∧ b s = true) Ab c I A)
    (h_test : ∀ s, I s → b s = true → w + Ab s ≤ A s)
    (h_exit : ∀ s, I s → b s = false → w + B s ≤ A s)
    {s t : S} {n : ℕ} (he : Exec Φ (Cmd.while w b c) s t n) :
    I s → (I t ∧ b t = false) ∧ n + B t ≤ A s := by
  generalize hW : Cmd.while w b c = Wc at he
  induction he with
  | skip => cases hW
  | atom => cases hW
  | seq => cases hW
  | iteTrue => cases hW
  | iteFalse => cases hW
  | call => cases hW
  | frame => cases hW
  | whileFalse hb =>
    cases hW
    intro hI
    exact ⟨⟨hI, hb⟩, h_exit _ hI hb⟩
  | @whileTrue _ _ _ s' u' _ _ _ hb e₁ _ _ ih =>
    cases hW
    intro hI
    obtain ⟨hIu, h1⟩ := (h_body s' ⟨hI, hb⟩).2 _ _ e₁
    obtain ⟨hend, h2⟩ := ih rfl hIu
    have := h_test s' hI hb
    exact ⟨hend, by omega⟩

/-- **Loop rule with potentials.** If the body, from the invariant `I` and the test,
    leaves at most `A` of the invariant potential after costing at most `Ab`, and the test
    costs `w` with `w + Ab ≤ A` where it holds and `w + B ≤ A` where it fails, the loop
    costs at most `A` and leaves `B`. The potential rule of loops (`valid_whilePot`) is
    the case `B = 0`; the potential may carry over to the commands that follow, which is
    what an amortised bound across loops needs. -/
theorem validPot_while {I : S → Prop} {A Ab B : S → ℕ} {w : ℕ} {b : S → Bool} {c : Cmd ι S}
    (h_body : ValidPot Φ (fun s => I s ∧ b s = true) Ab c I A)
    (h_test : ∀ s, I s → b s = true → w + Ab s ≤ A s)
    (h_exit : ∀ s, I s → b s = false → w + B s ≤ A s) :
    ValidPot Φ I A (Cmd.while w b c) (fun t => I t ∧ b t = false) B := by
  intro s hI
  refine ⟨fun n hp => ?_, fun t n he => validPot_while_exec h_body h_test h_exit he hI⟩
  revert hI
  generalize hW : Cmd.while w b c = Wc at hp
  induction hp with
  | stop => intro _; exact Nat.zero_le _
  | done he =>
    cases hW
    intro hI
    have := (validPot_while_exec h_body h_test h_exit he hI).2
    omega
  | seqLeft => cases hW
  | seqRight => cases hW
  | iteTrue => cases hW
  | iteFalse => cases hW
  | call => cases hW
  | frame => cases hW
  | @whileBody _ _ _ s' _ hb p =>
    cases hW
    intro hI
    have := (h_body s' ⟨hI, hb⟩).1 _ p
    have := h_test s' hI hb
    omega
  | @whileNext _ _ _ s' u' _ _ hb e₁ _ ih =>
    cases hW
    intro hI
    obtain ⟨hIu, h1⟩ := (h_body s' ⟨hI, hb⟩).2 _ _ e₁
    have h2 := ih rfl hIu
    have := h_test s' hI hb
    omega

/-- **Potential rule of loops.** Let `I` be an invariant and `P : S → ℕ` a potential such
    that, from every state `s` of `I` where the test holds, an iteration (the test of
    weight `w` and the body) costs, with the potential of the state it ends in, at most
    `P s`, and a prefix of an iteration at most `P s`; and that `P s ≥ w` where the test
    fails. Then from `I ∧ P ≤ B` the loop costs at most `B` (also if it is interrupted),
    and it ends in `I` with the test false. The case of `validPot_while` with no potential
    left after the loop. -/
theorem valid_whilePot {I : S → Prop} {w : ℕ} {b : S → Bool} {c : Cmd ι S} (P : S → ℕ)
    (B : ℕ)
    (h_body : ∀ s, I s → b s = true → ∀ t n, Exec Φ c s t n → I t ∧ w + n + P t ≤ P s)
    (h_pay : ∀ s, I s → b s = true → ∀ n, Pre Φ c s n → w + n ≤ P s)
    (h_exit : ∀ s, I s → b s = false → w ≤ P s) :
    Valid Φ (fun s => I s ∧ P s ≤ B) (Cmd.while w b c) B (fun t => I t ∧ b t = false) := by
  have hw : ∀ s, I s → b s = true → w ≤ P s := fun s hI hb => by
    have := h_pay s hI hb 0 (Pre.stop _ _); omega
  have key := validPot_while (Φ := Φ) (I := I) (A := P) (Ab := fun s => P s - w)
    (B := fun _ => 0) (w := w) (b := b) (c := c)
    (fun s hs => ⟨fun n hn => by have := h_pay s hs.1 hs.2 n hn; dsimp only; omega,
      fun t n he => by have := h_body s hs.1 hs.2 t n he; exact ⟨this.1, by dsimp only; omega⟩⟩)
    (fun s hI hb => by have := hw s hI hb; omega)
    (fun s hI hb => by have := h_exit s hI hb; omega)
  intro s hs
  obtain ⟨hpre, hexec⟩ := key s hs.1
  exact ⟨fun n hn => le_trans (hpre n hn) hs.2, fun t n he => (hexec t n he).1⟩

end Potential

/-! ### The measured loop rule

Every loop rule below is an instance of one statement: an integer *measure* `V` that each
iteration decreases by at least `d`, a body cost `W` that may depend on the measure, and a
monotone *accounting function* `F` with `F X ≥ w` and `w + W v + F (v - d) ≤ F v`; the loop
then costs at most `F K` from `V ≤ K`. The ranking rule (`F` linear in `⌊V/d⌋`), the
amortised rules (`F` a sum over the iterations), the logarithmic loops (`V` a logarithm)
and the size facts (`V` under a stronger invariant) choose `V` and `F`. -/

section WhileMono

/-- **Measured loop rule.** The bound is a monotone function `F` of the measure: `F X ≥ w`
    and `w + W v + F (v - d) ≤ F v` for `v ≥ d`. For `W v = a + c (K - v)` (an iteration
    costs more when more has been spent before it) the bound is
    `Σ_{m=1}^{N} (w + a + c (K - m d)) + w` with `N = ⌊K/d⌋`. The instance of
    `valid_whilePot` with the potential `F ∘ V`. -/
theorem valid_whileMono {I : S → Prop} {w : ℕ} {b : S → Bool} {c : Cmd ι S}
    (V : S → ℤ) (d : ℕ) (W : ℤ → ℕ) (F : ℤ → ℕ) (K : ℤ)
    (h_body : ∀ s, I s → b s = true →
      (∀ n, Pre Φ c s n → n ≤ W (V s)) ∧ ∀ t n, Exec Φ c s t n → I t ∧ V t + d ≤ V s)
    (h_pos : ∀ s, I s → b s = true → (d : ℤ) ≤ V s)
    (hF0 : ∀ X, w ≤ F X) (hmono : Monotone F)
    (hF : ∀ v, (d : ℤ) ≤ v → w + W v + F (v - d) ≤ F v) :
    Valid Φ (fun s => I s ∧ V s ≤ K) (Cmd.while w b c) (F K)
      (fun t => I t ∧ b t = false) := by
  refine valid_conseq (fun s hs => ⟨hs.1, hmono hs.2⟩)
    (valid_whilePot (fun s => F (V s)) _ ?_ ?_ ?_) le_rfl (fun _ h => h)
  · intro s hI hb t n he
    have hpost := (h_body s hI hb).2 t n he
    have hcost := (h_body s hI hb).1 n (Pre.done he)
    have hstep := hF (V s) (h_pos s hI hb)
    have hm := hmono (show V t ≤ V s - d by linarith [hpost.2])
    exact ⟨hpost.1, by omega⟩
  · intro s hI hb n hp
    have hcost := (h_body s hI hb).1 n hp
    have hstep := hF (V s) (h_pos s hI hb)
    omega
  · intro s _ _
    exact hF0 _

/-- The least value of `F` above `v`: the greatest monotone function below `F`. -/
noncomputable def infAbove (F : ℤ → ℕ) (v : ℤ) : ℕ := sInf (F '' Set.Ici v)

theorem infAbove_le (F : ℤ → ℕ) {v X : ℤ} (h : v ≤ X) : infAbove F v ≤ F X :=
  Nat.sInf_le ⟨X, h, rfl⟩

theorem infAbove_spec (F : ℤ → ℕ) (v : ℤ) : ∃ X, v ≤ X ∧ F X = infAbove F v :=
  Nat.sInf_mem (s := F '' Set.Ici v) ⟨F v, v, le_refl v, rfl⟩

theorem infAbove_mono (F : ℤ → ℕ) : Monotone (infAbove F) := by
  intro v v' h
  obtain ⟨X, hX, hFX⟩ := infAbove_spec F v'
  rw [← hFX]
  exact infAbove_le F (le_trans h hX)

/-- **Amortised loop rule.** As `valid_whileMono`, for an `F` that need not be monotone
    but pays for an iteration from any larger bound: `F X ≥ w` and
    `w + W v + F (X - d) ≤ F X` for `d ≤ v ≤ X`. For `W v = a + c v` the bound is the sum
    `Σᵢ (w + a + c (K - i d)) + w` over the iterations instead of their number times the
    largest body cost. The instance of `valid_whileMono` with the greatest monotone
    function below `F`, `infAbove F`. -/
theorem valid_whileSum {I : S → Prop} {w : ℕ} {b : S → Bool} {c : Cmd ι S}
    (V : S → ℤ) (d : ℕ) (W : ℤ → ℕ) (F : ℤ → ℕ) (K : ℤ)
    (h_body : ∀ s, I s → b s = true →
      (∀ n, Pre Φ c s n → n ≤ W (V s)) ∧ ∀ t n, Exec Φ c s t n → I t ∧ V t + d ≤ V s)
    (h_pos : ∀ s, I s → b s = true → (d : ℤ) ≤ V s)
    (hF0 : ∀ X, w ≤ F X)
    (hF : ∀ X v, (d : ℤ) ≤ v → v ≤ X → w + W v + F (X - d) ≤ F X) :
    Valid Φ (fun s => I s ∧ V s ≤ K) (Cmd.while w b c) (F K)
      (fun t => I t ∧ b t = false) := by
  refine valid_conseq (fun _ h => h)
    (valid_whileMono V d W (infAbove F) K h_body h_pos ?_ (infAbove_mono F) ?_)
    (infAbove_le F le_rfl) (fun _ h => h)
  · intro X
    obtain ⟨Y, _, hFY⟩ := infAbove_spec F X
    rw [← hFY]; exact hF0 Y
  · intro v hv
    obtain ⟨X, hX, hFX⟩ := infAbove_spec F v
    have h1 := hF X v hv hX
    have h2 := infAbove_le F (show v - d ≤ X - d by linarith)
    omega

/-- The cost of the last `N` iterations of a loop whose iterations cost more as the potential falls,
    plus the final test: the `m`-th iteration from the end costs at most `w + a + c (k - m d)`. -/
def upSum (w d a c : ℕ) (k : ℤ) : ℕ → ℕ
  | 0 => w
  | N + 1 => upSum w d a c k N + w + a + c * (k - ((N + 1 : ℕ) : ℤ) * d).toNat

theorem upSum_ge (w d a c : ℕ) (k : ℤ) : ∀ N, w ≤ upSum w d a c k N
  | 0 => le_refl _
  | N + 1 => by have := upSum_ge w d a c k N; simp only [upSum]; omega

theorem upSum_mono (w d a c : ℕ) (k : ℤ) : Monotone (upSum w d a c k) :=
  monotone_nat_of_le_succ (fun N => by simp only [upSum]; omega)

/-- `upSum`, doubled, in closed form when the last iteration still has `k - N d ≥ 0`:
    `2 ((N + 1) w + N a) + c (2 N k - d N (N + 1))`. -/
theorem upSum_closed (w d a c : ℕ) (k : ℤ) : ∀ N : ℕ, (N : ℤ) * d ≤ k →
    2 * (upSum w d a c k N : ℤ) =
      2 * (((N : ℤ) + 1) * w + N * a) + c * (2 * N * k - d * N * (N + 1))
  | 0, _ => by simp [upSum]
  | N + 1, h => by
    have h' : (N : ℤ) * d ≤ k := by push_cast at h; nlinarith [Int.natCast_nonneg d]
    have ih := upSum_closed w d a c k N h'
    have ht : (((k - ((N + 1 : ℕ) : ℤ) * d).toNat : ℕ) : ℤ) = k - ((N + 1 : ℕ) : ℤ) * d :=
      Int.toNat_of_nonneg (by linarith)
    simp only [upSum]
    push_cast at ht ih ⊢
    rw [ht]
    linear_combination ih

/-- **Amortised loop rule, increasing cost** (Paper I `prop:amortised-loop`(2)): an iteration that
    starts with the potential `v` costs at most `a + c (K - v)`, more as the potential falls; the loop
    costs at most the sum over its at most `⌊K/d⌋` iterations. The instance of `valid_whileMono` with
    `F X = upSum ⌊X/d⌋`. -/
theorem valid_whileUp {I : S → Prop} {w : ℕ} {b : S → Bool} {body : Cmd ι S}
    (V : S → ℤ) (d a c : ℕ) (K : ℤ) (hd : 0 < d)
    (h_body : ∀ s, I s → b s = true →
      (∀ n, Pre Φ body s n → n ≤ a + c * (K - V s).toNat) ∧
        ∀ t n, Exec Φ body s t n → I t ∧ V t + d ≤ V s)
    (h_pos : ∀ s, I s → b s = true → (d : ℤ) ≤ V s) :
    Valid Φ (fun s => I s ∧ V s ≤ K) (Cmd.while w b body) (upSum w d a c K (K / (d : ℤ)).toNat)
      (fun t => I t ∧ b t = false) := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hdne : (d : ℤ) ≠ 0 := ne_of_gt hdZ
  refine valid_whileMono V d (fun v => a + c * (K - v).toNat) (fun X => upSum w d a c K (X / (d : ℤ)).toNat) K
    h_body h_pos (fun X => upSum_ge w d a c K _)
    (fun X Y h => upSum_mono w d a c K (Int.toNat_le_toNat (Int.ediv_le_ediv hdZ h))) ?_
  intro v hv
  have hq : v / (d : ℤ) = (v - d) / (d : ℤ) + 1 := by
    have : v = (v - d) + 1 * (d : ℤ) := by ring
    conv_lhs => rw [this]
    rw [Int.add_mul_ediv_right _ _ hdne]
  have hM : 0 ≤ (v - d) / (d : ℤ) := Int.ediv_nonneg (by linarith) hdZ.le
  have hv1 : (v / (d : ℤ)).toNat = ((v - d) / (d : ℤ)).toNat + 1 := by omega
  have hle : (((((v - d) / (d : ℤ)).toNat + 1 : ℕ)) : ℤ) * d ≤ v := by
    have e : ((((v - d) / (d : ℤ)).toNat + 1 : ℕ) : ℤ) = v / (d : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hM]; omega
    rw [e]; exact Int.ediv_mul_le _ hdne
  show w + (a + c * (K - v).toNat) + upSum w d a c K ((v - d) / (d : ℤ)).toNat ≤
    upSum w d a c K (v / (d : ℤ)).toNat
  rw [hv1]
  simp only [upSum]
  have : (K - v).toNat ≤ (K - ((((v - d) / (d : ℤ)).toNat + 1 : ℕ) : ℤ) * d).toNat :=
    Int.toNat_le_toNat (by linarith)
  have := Nat.mul_le_mul_left c this
  omega

end WhileMono


section While

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorSemiring α]

/-- **Loop rule.** Let `I` be an invariant of the body, `V` a potential that the body
    decreases by at least `1` and that is at least `1` when the guard holds, and `K` a
    bound of `V` under the context `C`. Then, from `I ∧ C`, the loop costs at most
    `⌊K⌋ · (w + Wb) + w` (also if it is interrupted), and it ends in `I` with the guard
    false. The instance of `valid_whileMono` with the measure `⌊V⌋` and the accounting
    function `X ↦ X · (w + Wb) + w`. -/
theorem valid_while {I C : S → Prop} {w : ℕ} {b : S → Bool} {c : Cmd ι S} {Wb : ℕ}
    (V : S → α) (K : α)
    (h_body : ∀ v, Valid Φ (fun s => I s ∧ b s = true ∧ V s = v) c Wb
      (fun t => I t ∧ V t ≤ v - 1))
    (h_pos : ∀ s, I s → b s = true → 1 ≤ V s)
    (hK : ∀ s, C s → V s ≤ K) :
    Valid Φ (fun s => I s ∧ C s) (Cmd.while w b c) (⌊K⌋₊ * (w + Wb) + w)
      (fun t => I t ∧ b t = false) := by
  -- the floor of the potential is at least `1` where the guard holds
  have hfl : ∀ s, I s → b s = true → ∃ m, ⌊V s⌋₊ = m + 1 := fun s hI hb =>
    ⟨⌊V s⌋₊ - 1, by have := Nat.one_le_floor_iff (V s) |>.mpr (h_pos s hI hb); omega⟩
  have key := valid_whileMono (Φ := Φ) (I := I) (b := b) (c := c) (w := w)
    (fun s => (⌊V s⌋₊ : ℤ)) 1 (fun _ => Wb) (fun X => X.toNat * (w + Wb) + w) (⌊K⌋₊ : ℤ)
    ?_ ?_ (fun _ => Nat.le_add_left _ _) ?_ ?_
  · refine valid_conseq (fun s hs => ⟨hs.1, ?_⟩) key (by simp) (fun _ h => h)
    exact_mod_cast Nat.floor_le_floor (hK s hs.2)
  · intro s hI hb
    have H := h_body (V s) s ⟨hI, hb, rfl⟩
    refine ⟨fun n hp => H.1 n hp, fun t n he => ⟨(H.2 t n he).1, ?_⟩⟩
    obtain ⟨m, hm⟩ := hfl s hI hb
    have h1 : ⌊V t⌋₊ ≤ m := by
      have := Nat.floor_le_floor (H.2 t n he).2
      rw [Nat.floor_sub_one, hm] at this
      omega
    simp only [hm]; push_cast; omega
  · intro s hI hb
    obtain ⟨m, hm⟩ := hfl s hI hb
    simp only [hm]; push_cast; omega
  · intro x y hxy
    have := Nat.mul_le_mul_right (w + Wb) (Int.toNat_le_toNat hxy)
    simp only; omega
  · intro v hv
    have e : v.toNat = (v - ((1 : ℕ) : ℤ)).toNat + 1 := by omega
    simp only [e, Nat.succ_mul]
    omega

end While

/-! ### Size facts of a loop -/

section WhileSize

/-- **Size facts of a loop** (Paper I `prop:size-facts`). A loop with an integer potential
    `V ≥ d` under its test, bounded by `K` on entry and falling by at least `d` per
    iteration, makes at most `N = ⌊K/d⌋` iterations; if every iteration increases each
    `f l` by at most `h l`, then `f l ≤ U l + max(h l, 0)·N` after the loop when
    `f l ≤ U l` on entry. The body need only be correct from the states where
    `f l ≤ U l + max(h l, 0)·(N - 1)` (at most `N - 1` iterations came before), which an
    inner loop may use. The cost is the bound of rule (5). -/
theorem valid_whileSize {τ : Type} {I : S → Prop} {w : ℕ} {b : S → Bool} {c : Cmd ι S}
    {Wb : ℕ} (V : S → ℤ) {d : ℕ} (hd : 0 < d) (K : ℤ) (f : τ → S → ℤ) (U h : τ → ℤ)
    (h_pos : ∀ s, I s → b s = true → (d : ℤ) ≤ V s)
    (h_body : ∀ s, I s → b s = true →
      (∀ l, f l s ≤ U l + max (h l) 0 * (((K / d).toNat : ℤ) - 1)) →
      (∀ n, Pre Φ c s n → n ≤ Wb) ∧
        ∀ t n, Exec Φ c s t n → I t ∧ V t + d ≤ V s ∧ ∀ l, f l t ≤ f l s + h l) :
    Valid Φ (fun s => I s ∧ V s ≤ K ∧ ∀ l, f l s ≤ U l) (Cmd.while w b c)
      ((K / d).toNat * (w + Wb) + w)
      (fun t => I t ∧ b t = false ∧ ∀ l, f l t ≤ U l + max (h l) 0 * ((K / d).toNat : ℤ)) := by
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  set N : ℕ := (K / (d : ℤ)).toNat with hN
  -- `i ≤ N` iterations done: the potential fell by `i·d`, each `f l` grew by at most
  -- `i·max(h l, 0)`
  let J : S → Prop := fun s => I s ∧ ∃ i : ℕ, i ≤ N ∧ V s ≤ K - i * d ∧
    ∀ l, f l s ≤ U l + max (h l) 0 * i
  have step : ∀ s, J s → b s = true →
      (∀ l, f l s ≤ U l + max (h l) 0 * ((N : ℤ) - 1)) ∧
      ∀ t, I t → V t + d ≤ V s → (∀ l, f l t ≤ f l s + h l) → J t := by
    intro s ⟨hI, i, _, hVi, hfi⟩ hb
    have hds := h_pos s hI hb
    have h1 : (i : ℤ) + 1 ≤ K / d := (Int.le_ediv_iff_mul_le hdZ).mpr (by linarith)
    have hi1 : i + 1 ≤ N := by
      simp only [hN]; generalize K / (d : ℤ) = q at h1; omega
    refine ⟨fun l => ?_, fun t hIt hVt hft => ⟨hIt, i + 1, hi1, ?_, fun l => ?_⟩⟩
    · have h0 : (0 : ℤ) ≤ max (h l) 0 := le_max_right _ _
      have : (i : ℤ) ≤ (N : ℤ) - 1 := by omega
      have := mul_le_mul_of_nonneg_left this h0
      linarith [hfi l]
    · push_cast; linarith
    · have := hft l; have := hfi l; have := le_max_left (h l) 0
      push_cast; linarith
  have key := valid_while (Φ := Φ) (I := J) (C := fun s => V s ≤ K) (w := w) (b := b) (c := c)
    (Wb := Wb) (fun s => (V s : ℚ) / d) ((K : ℚ) / d) ?_ ?_ ?_
  · refine valid_conseq ?_ key ?_ ?_
    · rintro s ⟨hI, hV, hf⟩
      exact ⟨⟨hI, 0, Nat.zero_le _, by simpa using hV, fun l => by simpa using hf l⟩, hV⟩
    · have : ⌊(K : ℚ) / (d : ℚ)⌋₊ = N := by
        rw [hN, ← Int.floor_toNat, Rat.floor_intCast_div_natCast]
      rw [this]
    · rintro t ⟨⟨hIt, i, hiN, _, hfi⟩, hb⟩
      refine ⟨hIt, hb, fun l => ?_⟩
      have h0 : (0 : ℤ) ≤ max (h l) 0 := le_max_right _ _
      have : (i : ℤ) ≤ (N : ℤ) := by exact_mod_cast hiN
      have := mul_le_mul_of_nonneg_left this h0
      linarith [hfi l]
  · intro v s ⟨hJ, hb, hv⟩
    obtain ⟨hhead, hnext⟩ := step s hJ hb
    obtain ⟨hcost, hpost⟩ := h_body s hJ.1 hb hhead
    refine ⟨hcost, fun t n he => ?_⟩
    obtain ⟨hIt, hVt, hft⟩ := hpost t n he
    refine ⟨hnext t hIt hVt hft, ?_⟩
    have h2 : ((V t : ℚ) + d) ≤ (V s : ℚ) := by exact_mod_cast hVt
    show (V t : ℚ) / d ≤ v - 1
    rw [← hv, div_le_iff₀ hd', sub_mul, div_mul_cancel₀ _ (ne_of_gt hd')]
    linarith
  · intro s hJ hb
    have h2 : (d : ℚ) ≤ (V s : ℚ) := by exact_mod_cast h_pos s hJ.1 hb
    show (1 : ℚ) ≤ (V s : ℚ) / d
    rw [le_div_iff₀ hd']
    linarith
  · intro s hs
    have h2 : (V s : ℚ) ≤ (K : ℚ) := by exact_mod_cast hs
    exact div_le_div_of_nonneg_right h2 (le_of_lt hd')

/-- The hypotheses of `valid_whileSize` can be met: `while (i < 10) { i++; y += 2 }` from
    `0 ≤ i`, `y ≤ 0` (states `(i, y)`, potential `10 - i`) ends with `y ≤ 20`. -/
example : Valid (fun _ : Unit => (Cmd.skip : Cmd Unit (ℤ × ℤ)))
    (fun s : ℤ × ℤ => 0 ≤ s.1 ∧ 10 - s.1 ≤ 10 ∧ ∀ _ : Unit, s.2 ≤ 0)
    (Cmd.while 1 (fun s : ℤ × ℤ => decide (s.1 < 10))
      (Cmd.atom 1 (fun s t : ℤ × ℤ => t = (s.1 + 1, s.2 + 2))))
    (((10 : ℤ) / ((1 : ℕ) : ℤ)).toNat * (1 + 1) + 1)
    (fun t : ℤ × ℤ => 0 ≤ t.1 ∧ decide (t.1 < 10) = false ∧
      ∀ _ : Unit, t.2 ≤ 0 + max 2 0 * ((((10 : ℤ) / ((1 : ℕ) : ℤ)).toNat : ℕ) : ℤ)) :=
  valid_whileSize (I := fun s : ℤ × ℤ => 0 ≤ s.1) (fun s => 10 - s.1) Nat.one_pos 10
    (fun _ s => s.2) (fun _ => 0) (fun _ => 2)
    (fun s _ hb => by simp at hb; push_cast; omega)
    (fun s hI _ _ => ⟨fun n hn => valid_atom (Φ := fun _ : Unit => Cmd.skip)
        (fun _ => True) (fun _ => True) 1 _ (fun _ _ _ _ => trivial) s trivial |>.1 n hn,
      fun t n he => by cases he; next h => subst h; simp; omega⟩)

end WhileSize

/-! ### The cost logic -/

/-- A set of cost triples, as a predicate. -/
abbrev Specs (ι S : Type) := (S → Prop) → Cmd ι S → ℕ → (S → Prop) → Prop

/-- **The cost logic.** `Derivable Φ Γ P c B Q`: the triple is derivable from the assumed
    triples `Γ`, the procedure bodies being `Φ`. Potentials are rational, as in the
    analyser.

    The rule `call` covers recursive (also mutually recursive) procedures: for a family
    of triples about calls, indexed by `κ` and ranked by natural numbers, the triple of
    index `k` is proved for the *body* of its procedure, assuming the triples of smaller
    rank for the calls it performs. -/
inductive Derivable (Φ : ι → Cmd ι S) :
    Specs ι S → (S → Prop) → Cmd ι S → ℕ → (S → Prop) → Prop where
  | skip (Γ : Specs ι S) (P : S → Prop) : Derivable Φ Γ P Cmd.skip 0 P
  | atom (Γ : Specs ι S) (P Q : S → Prop) (w : ℕ) (r : S → S → Prop)
      (h : ∀ s t, P s → r s t → Q t) : Derivable Φ Γ P (Cmd.atom w r) w Q
  | unreachable (Γ : Specs ι S) (c : Cmd ι S) (Q : S → Prop) :
      Derivable Φ Γ (fun _ => False) c 0 Q
  | seq {Γ : Specs ι S} {P R Q : S → Prop} {c₁ c₂ : Cmd ι S} {B₁ B₂ : ℕ}
      (h₁ : Derivable Φ Γ P c₁ B₁ R) (h₂ : Derivable Φ Γ R c₂ B₂ Q) :
      Derivable Φ Γ P (Cmd.seq c₁ c₂) (B₁ + B₂) Q
  | ite {Γ : Specs ι S} {P Q : S → Prop} {w : ℕ} {b : S → Bool} {c₁ c₂ : Cmd ι S} {B₁ B₂ : ℕ}
      (h₁ : Derivable Φ Γ (fun s => P s ∧ b s = true) c₁ B₁ Q)
      (h₂ : Derivable Φ Γ (fun s => P s ∧ b s = false) c₂ B₂ Q) :
      Derivable Φ Γ P (Cmd.ite w b c₁ c₂) (w + max B₁ B₂) Q
  | while {Γ : Specs ι S} {I C : S → Prop} {w : ℕ} {b : S → Bool} {c : Cmd ι S} {Wb : ℕ}
      (V : S → ℚ) (K : ℚ)
      (h_body : ∀ v, Derivable Φ Γ (fun s => I s ∧ b s = true ∧ V s = v) c Wb
        (fun t => I t ∧ V t ≤ v - 1))
      (h_pos : ∀ s, I s → b s = true → 1 ≤ V s)
      (hK : ∀ s, C s → V s ≤ K) :
      Derivable Φ Γ (fun s => I s ∧ C s) (Cmd.while w b c) (⌊K⌋₊ * (w + Wb) + w)
        (fun t => I t ∧ b t = false)
  | conseq {Γ : Specs ι S} {P P' Q Q' : S → Prop} {c : Cmd ι S} {B B' : ℕ}
      (hP : ∀ s, P' s → P s) (h : Derivable Φ Γ P c B Q) (hB : B ≤ B')
      (hQ : ∀ t, Q t → Q' t) : Derivable Φ Γ P' c B' Q'
  | assume {Γ : Specs ι S} {P Q : S → Prop} {c : Cmd ι S} {B : ℕ} (h : Γ P c B Q) :
      Derivable Φ Γ P c B Q
  | call {Γ : Specs ι S} {κ : Type} (Pk Qk : κ → S → Prop) (pk : κ → ι) (Bk : κ → ℕ)
      (rank : κ → ℕ) (w : ℕ)
      (h : ∀ k, Derivable Φ
        (fun P c B Q => Γ P c B Q ∨
          ∃ j, rank j < rank k ∧ P = Pk j ∧ c = Cmd.call w (pk j) ∧ B = w + Bk j ∧ Q = Qk j)
        (Pk k) (Φ (pk k)) (Bk k) (Qk k))
      (k : κ) : Derivable Φ Γ (Pk k) (Cmd.call w (pk k)) (w + Bk k) (Qk k)

/-- **Soundness of the cost logic.** If the assumed triples are valid, every derivable
    triple is valid: the derived number bounds the cost of every execution of the program
    from the precondition, terminated or not. -/
theorem soundness {Γ : Specs ι S} {P Q : S → Prop} {c : Cmd ι S} {B : ℕ}
    (h : Derivable Φ Γ P c B Q) :
    (∀ P c B Q, Γ P c B Q → Valid Φ P c B Q) → Valid Φ P c B Q := by
  induction h with
  | skip Γ P => intro _; exact valid_skip P
  | atom Γ P Q w r h => intro _; exact valid_atom P Q w r h
  | unreachable Γ c Q => intro _; exact valid_unreachable c 0 Q
  | seq _ _ ih₁ ih₂ => intro hΓ; exact valid_seq (ih₁ hΓ) (ih₂ hΓ)
  | ite _ _ ih₁ ih₂ => intro hΓ; exact valid_ite (ih₁ hΓ) (ih₂ hΓ)
  | «while» V K _ h_pos hK ih => intro hΓ; exact valid_while V K (fun v => ih v hΓ) h_pos hK
  | conseq hP _ hB hQ ih => intro hΓ; exact valid_conseq hP (ih hΓ) hB hQ
  | assume h => intro hΓ; exact hΓ _ _ _ _ h
  | call Pk Qk pk Bk rank w _ k ih =>
    intro hΓ
    have key : ∀ n, ∀ k, rank k = n →
        Valid Φ (Pk k) (Cmd.call w (pk k)) (w + Bk k) (Qk k) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n IH =>
        intro k hk
        apply valid_call
        apply ih k
        intro P c B Q hspec
        rcases hspec with hg | ⟨j, hj, rfl, rfl, rfl, rfl⟩
        · exact hΓ _ _ _ _ hg
        · exact IH (rank j) (hk ▸ hj) j rfl
    exact key _ k rfl

/-- The triples assumed when nothing is assumed. -/
def noSpecs : Specs ι S := fun _ _ _ _ => False

/-- Without assumptions: a program with a derivable bound has no execution of unbounded
    cost; in particular, if every loop test and every call has a positive weight, it has
    no infinite execution. -/
theorem derivable_cost_le {P Q : S → Prop} {c : Cmd ι S} {B : ℕ}
    (h : Derivable Φ noSpecs P c B Q) {s : S} (hP : P s) {n : ℕ} (hp : Pre Φ c s n) : n ≤ B :=
  ((soundness h (fun _ _ _ _ hf => hf.elim)) s hP).1 n hp

/-! ### Symbolic bounds and function summaries -/

/-- A **symbolic bound**: the bound `B s` is a function of the initial state (for a
    function body: of its parameters). It is expressed with numeric triples by
    quantifying over a budget `k`. -/
def ValidSym (Φ : ι → Cmd ι S) (P : S → Prop) (c : Cmd ι S) (B : S → ℕ) (Q : S → Prop) : Prop :=
  ∀ k, Valid Φ (fun s => P s ∧ B s ≤ k) c k Q

/-- A symbolic bound bounds, state by state, the cost of every execution prefix. -/
theorem validSym_iff {P Q : S → Prop} {c : Cmd ι S} {B : S → ℕ} :
    ValidSym Φ P c B Q ↔
      ∀ s, P s → (∀ n, Pre Φ c s n → n ≤ B s) ∧ (∀ t n, Exec Φ c s t n → Q t) := by
  constructor
  · intro h s hP
    exact h (B s) s ⟨hP, le_refl _⟩
  · intro h k s hs
    exact ⟨fun n hn => le_trans ((h s hs.1).1 n hn) hs.2, (h s hs.1).2⟩

/-- **Call rule for summaries.** If the body `c` of a function has the symbolic bound
    `B` under the precondition `P`, then at a call site where the state satisfies `P`
    and `B` is at most `k`, the call costs at most `k`. With `B` constant on a context
    this is the rule used for calling contexts. -/
theorem validSym_call {P P' Q : S → Prop} {c : Cmd ι S} {B : S → ℕ} {k : ℕ}
    (h : ValidSym Φ P c B Q) (hsite : ∀ s, P' s → P s ∧ B s ≤ k) : Valid Φ P' c k Q :=
  valid_conseq hsite (h k) (le_refl _) (fun _ hq => hq)

/-- Symbolic bounds compose in sequence when the bound of the second command, read in
    the intermediate state, is dominated by an expression `B₂'` of the initial state. -/
theorem validSym_seq {P R Q : S → Prop} {c₁ c₂ : Cmd ι S} {B₁ B₂ B₂' : S → ℕ}
    (h₁ : ValidSym Φ P c₁ B₁ R) (h₂ : ValidSym Φ R c₂ B₂ Q)
    (hdom : ∀ s u n, P s → Exec Φ c₁ s u n → B₂ u ≤ B₂' s) :
    ValidSym Φ P (Cmd.seq c₁ c₂) (fun s => B₁ s + B₂' s) Q := by
  rw [validSym_iff] at h₁ h₂ ⊢
  intro s hP
  have exec_bound : ∀ t n, Exec Φ (Cmd.seq c₁ c₂) s t n → n ≤ B₁ s + B₂' s ∧ Q t := by
    intro t n he
    cases he with
    | seq e₁ e₂ =>
      have hR := (h₁ s hP).2 _ _ e₁
      have a := (h₁ s hP).1 _ (Pre.done e₁)
      have b := (h₂ _ hR).1 _ (Pre.done e₂)
      have d := hdom _ _ _ hP e₁
      exact ⟨by omega, (h₂ _ hR).2 _ _ e₂⟩
  refine ⟨fun n hn => ?_, fun t n he => (exec_bound t n he).2⟩
  cases hn with
  | stop => exact Nat.zero_le _
  | done he => exact (exec_bound _ _ he).1
  | seqLeft hp =>
    have := (h₁ s hP).1 _ hp
    omega
  | seqRight e₁ p₂ =>
    have hR := (h₁ s hP).2 _ _ e₁
    have a := (h₁ s hP).1 _ (Pre.done e₁)
    have b := (h₂ _ hR).1 _ p₂
    have d := hdom _ _ _ hP e₁
    omega

/-! ### Examples: the hypotheses of the rules can be met -/

/-- The environment of a program without procedures. -/
def noProcs : Empty → Cmd Empty S := fun e => nomatch e

/-- `while (i < n) i := i + 1` on states `(i, n)`, with unit weights. -/
def countLoop : Cmd Empty (ℤ × ℤ) :=
  Cmd.while 1 (fun s => decide (s.1 < s.2)) (Cmd.atom 1 (fun s t => t = (s.1 + 1, s.2)))

/-- From `i = 0` and `n ≤ 10` the loop has the derivable bound `21 = 10 · (1 + 1) + 1`,
    with the potential `V = n - i`. -/
theorem countLoop_derivable :
    Derivable noProcs noSpecs (fun s : ℤ × ℤ => s.1 = 0 ∧ s.2 ≤ 10) countLoop 21
      (fun t => ¬ t.1 < t.2) := by
  have h := Derivable.while (Φ := noProcs) (Γ := noSpecs) (I := fun _ : ℤ × ℤ => True)
    (C := fun s => ((s.2 - s.1 : ℤ) : ℚ) ≤ 10) (w := 1)
    (b := fun s => decide (s.1 < s.2)) (c := Cmd.atom 1 (fun s t => t = (s.1 + 1, s.2)))
    (Wb := 1) (fun s => ((s.2 - s.1 : ℤ) : ℚ)) 10
    (fun v => Derivable.atom _ _ _ 1 _ (by
      rintro s t ⟨-, -, hv⟩ rfl
      refine ⟨trivial, ?_⟩
      push_cast at hv ⊢
      linarith))
    (by
      intro s _ hb
      have hlt : s.1 < s.2 := by simpa using hb
      have : (1 : ℤ) ≤ s.2 - s.1 := by omega
      show (1 : ℚ) ≤ ((s.2 - s.1 : ℤ) : ℚ)
      exact_mod_cast this)
    (fun s hs => hs)
  refine Derivable.conseq ?_ h ?_ ?_
  · rintro s ⟨h1, h2⟩
    refine ⟨trivial, ?_⟩
    have : s.2 - s.1 ≤ 10 := by omega
    exact_mod_cast this
  · have : ⌊(10 : ℚ)⌋₊ = 10 := by
      rw [show (10 : ℚ) = ((10 : ℕ) : ℚ) by norm_num, Nat.floor_natCast]
    rw [this]
  · rintro t ⟨-, hb⟩
    simpa using hb

/-- Hence every execution of the loop from such a state, terminated or not, costs at
    most `21`. -/
theorem countLoop_cost (s : ℤ × ℤ) (h1 : s.1 = 0) (h2 : s.2 ≤ 10) (n : ℕ)
    (hp : Pre noProcs countLoop s n) : n ≤ 21 :=
  derivable_cost_le countLoop_derivable ⟨h1, h2⟩ hp

/-- A recursive procedure on an integer `x`:
    `down() { if (x > 0) { x := x - 1; down() } }`, with unit weights. -/
def downBody : Unit → Cmd Unit ℤ := fun _ =>
  Cmd.ite 1 (fun x => decide (0 < x))
    (Cmd.seq (Cmd.atom 1 (fun x y => y = x - 1)) (Cmd.call 1 ())) Cmd.skip

/-- A call of `down` from `x ≤ n` costs at most `1 + (3n + 1)`: one unit for the call and
    three per level of recursion. The family of triples is indexed by `n`, which is also
    its rank. -/
theorem down_derivable (n : ℕ) :
    Derivable downBody noSpecs (fun x : ℤ => x ≤ n) (Cmd.call 1 ()) (1 + (3 * n + 1))
      (fun _ => True) := by
  refine Derivable.call (Φ := downBody) (Γ := noSpecs) (κ := ℕ)
    (fun k (x : ℤ) => x ≤ k) (fun _ _ => True) (fun _ => ()) (fun k => 3 * k + 1) id 1 ?_ n
  intro k
  show Derivable downBody _ (fun x : ℤ => x ≤ k)
    (Cmd.ite 1 (fun x => decide (0 < x))
      (Cmd.seq (Cmd.atom 1 (fun x y => y = x - 1)) (Cmd.call 1 ())) Cmd.skip) (3 * k + 1)
    (fun _ => True)
  cases k with
  | zero =>
    -- x ≤ 0: the test fails and the recursive branch is dead code.
    refine Derivable.conseq (P := fun x : ℤ => x ≤ (0 : ℕ)) (Q := fun _ => True)
      (B := 1 + max 0 0) (fun _ h => h) ?_ (by simp) (fun _ h => h)
    refine Derivable.ite ?_ ?_
    · refine Derivable.conseq (P := fun _ : ℤ => False) (Q := fun _ => True) (B := 0)
        ?_ (Derivable.unreachable _ _ _) (le_refl _) (fun _ h => h)
      rintro x ⟨h1, h2⟩
      have : 0 < x := by simpa using h2
      push_cast at h1
      omega
    · exact Derivable.conseq (fun _ _ => trivial) (Derivable.skip _ (fun _ => True)) (le_refl _)
        (fun _ h => h)
  | succ m =>
    refine Derivable.conseq (P := fun x : ℤ => x ≤ (m + 1 : ℕ)) (Q := fun _ => True)
      (B := 1 + max (1 + (1 + (3 * m + 1))) 0) (fun _ h => h) ?_ (by simp; omega) (fun _ h => h)
    refine Derivable.ite ?_ ?_
    · refine Derivable.seq (R := fun x : ℤ => x ≤ m) ?_ ?_
      · exact Derivable.atom _ _ _ 1 _ (by
          rintro x y ⟨h, -⟩ rfl
          push_cast at h
          omega)
      · exact Derivable.assume (Or.inr ⟨m, by simp, rfl, rfl, rfl, rfl⟩)
    · exact Derivable.conseq (fun _ _ => trivial) (Derivable.skip _ (fun _ => True)) (le_refl _)
        (fun _ h => h)

/-- Hence every execution of `down` from `x ≤ n`, terminated or not, costs at most
    `3n + 2`. -/
theorem down_cost (n : ℕ) (x : ℤ) (hx : x ≤ n) (c : ℕ)
    (hp : Pre downBody (Cmd.call 1 ()) x c) : c ≤ 3 * n + 2 := by
  have := derivable_cost_le (down_derivable n) hx hp
  omega

/-! ### Example: an amortised nest

`while (a > 0) { a--; b++; while (b > 0) b--; }` from `a, b ≥ 0`: the inner loop runs `b + 1`
times in the first outer iteration and once in each other, so the whole nest costs at most
`5a + 2b + 1`, where a bound per outer iteration multiplied by the number of iterations is
quadratic. The potential `5a + 2b + 1` at the outer head becomes `5a + 2b + 2` at the inner
head and is handed back, `5a + 1`, when the inner loop ends (`validPot_while` with a potential
after the loop). States are pairs `(a, b)`. -/

/-- The inner loop. -/
def nestInner : Cmd Unit (ℤ × ℤ) :=
  Cmd.while 1 (fun s => decide (0 < s.2)) (Cmd.atom 1 (fun s t => t = (s.1, s.2 - 1)))

/-- The nest. -/
def nestOuter : Cmd Unit (ℤ × ℤ) :=
  Cmd.while 1 (fun s => decide (0 < s.1))
    (Cmd.seq (Cmd.atom 1 (fun s t => t = (s.1 - 1, s.2 + 1))) nestInner)

/-- The invariant potential of the outer loop. -/
def nestPot (s : ℤ × ℤ) : ℕ := (5 * s.1 + 2 * s.2 + 1).toNat

theorem nest_inner (Φ : Unit → Cmd Unit (ℤ × ℤ)) :
    ValidPot Φ (fun s => 0 ≤ s.1 ∧ 0 ≤ s.2) (fun s => (5 * s.1 + 2 * s.2 + 2).toNat) nestInner
      (fun t => (0 ≤ t.1 ∧ 0 ≤ t.2) ∧ decide (0 < t.2) = false) nestPot := by
  refine validPot_while (Ab := fun s => (5 * s.1 + 2 * s.2 + 1).toNat) ?_ ?_ ?_
  · refine validPot_atom 1 _ (fun s t hs ht => ?_)
    subst ht
    simp only [decide_eq_true_eq] at hs
    exact ⟨⟨hs.1.1, by omega⟩, by dsimp only; omega⟩
  · intro s hs hb
    simp only [decide_eq_true_eq] at hb
    omega
  · intro s hs hb
    simp only [decide_eq_false_iff_not, not_lt] at hb
    simp only [nestPot]; omega

theorem nest_cost (Φ : Unit → Cmd Unit (ℤ × ℤ)) :
    ValidPot Φ (fun s => 0 ≤ s.1 ∧ 0 ≤ s.2) nestPot nestOuter
      (fun t => (0 ≤ t.1 ∧ 0 ≤ t.2) ∧ decide (0 < t.1) = false) (fun _ => 0) := by
  refine validPot_while (Ab := fun s => (5 * s.1 + 2 * s.2).toNat) ?_ ?_ ?_
  · refine validPot_seq (A₁ := fun s => (5 * s.1 + 2 * s.2 + 2).toNat)
      (R := fun s => 0 ≤ s.1 ∧ 0 ≤ s.2) ?_ ?_
    · refine validPot_atom 1 _ (fun s t hs ht => ?_)
      subst ht
      simp only [decide_eq_true_eq] at hs
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
    · exact validPot_conseq (fun s hs => ⟨hs, le_refl _⟩) (nest_inner Φ)
        (fun t ht => ⟨ht.1, le_refl _⟩)
  · intro s hs hb
    simp only [decide_eq_true_eq] at hb
    simp only [nestPot]; omega
  · intro s _ _
    simp only [nestPot]; omega

/-- The nest costs at most `5a + 2b + 1`: linear, where the product of the iteration counts is
    quadratic. -/
theorem nest_cost_le (Φ : Unit → Cmd Unit (ℤ × ℤ)) {s : ℤ × ℤ} (ha : 0 ≤ s.1) (hb : 0 ≤ s.2)
    {n : ℕ} (hp : Pre Φ nestOuter s n) : (n : ℤ) ≤ 5 * s.1 + 2 * s.2 + 1 := by
  have := (nest_cost Φ s ⟨ha, hb⟩).1 n hp
  simp only [nestPot] at this
  omega

end ImperativeOptimization
