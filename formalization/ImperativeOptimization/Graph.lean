/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.Language

/-!
# Potentials on control-flow graphs

A control-flow graph whose edges are commands of `Language` (`E u c v`: from the node `u`, the
command `c` leads to the node `v`) runs by following edges; a run prefix ends at a node or
inside the command of an edge (`Pre`). A certificate annotates the nodes of a *refinement* of
the graph: nodes `u'` with a source node `h u'`, an invariant `I u'` and a potential `A u'`
(natural numbers), such that from a state of the invariant every edge leaving `h u'` costs, if
stopped, at most the potential, and, if completed, reaches some copy `v'` of its target whose
invariant holds and whose potential, plus the edge's cost, is at most the potential before
(`Annotated`). Several copies of one node are control-flow refinement (Gulwani, Jain and
Koskinen, PLDI 2009; Domenech, Gallagher and Genaim, TPLP 2019): the certificate chooses the
copy from the state after the edge, so the refined graph need not be trusted.

`graph_sound`: from the entry of an annotated copy, every run reaches a copy of its last node
with the invariant and the potential paid (telescoping), and every run prefix, completed or
stopped inside an edge, costs at most the potential at the start. Loops with several paths,
peeled iterations, loops left by jumps and cases of the entry are all instances: the graph is
the source's, the cases are copies.
-/

namespace ImperativeOptimization

variable {ι N N' S : Type}

/-- Runs of the graph `E`: `GRun Φ E u s v t n` goes from the node `u` in the state `s` to the
    node `v` in the state `t` at cost `n`, by completed edges. -/
inductive GRun (Φ : ι → Cmd ι S) (E : N → Cmd ι S → N → Prop) : N → S → N → S → ℕ → Prop where
  | nil (u : N) (s : S) : GRun Φ E u s u s 0
  | cons {u v x : N} {c : Cmd ι S} {s t r : S} {n m : ℕ} (he : E u c v) (hc : Exec Φ c s t n)
      (hr : GRun Φ E v t x r m) : GRun Φ E u s x r (n + m)

/-- Run prefixes: a run, possibly followed by an execution prefix of one more edge. -/
inductive GPre (Φ : ι → Cmd ι S) (E : N → Cmd ι S → N → Prop) : N → S → ℕ → Prop where
  | run {u v : N} {s t : S} {n : ℕ} (h : GRun Φ E u s v t n) : GPre Φ E u s n
  | edge {u v w : N} {c : Cmd ι S} {s t : S} {n m : ℕ} (h : GRun Φ E u s v t n) (he : E v c w)
      (hc : Pre Φ c t m) : GPre Φ E u s (n + m)

section Runs
variable {Φ : ι → Cmd ι S} {E : N → Cmd ι S → N → Prop}

/-- One edge is a run. -/
theorem GRun.single {u v : N} {c : Cmd ι S} {s t : S} {n : ℕ} (he : E u c v) (h : Exec Φ c s t n) :
    GRun Φ E u s v t n := by
  simpa using GRun.cons he h (GRun.nil (Φ := Φ) (E := E) v t)

/-- Runs compose. -/
theorem GRun.append {u v x : N} {s t r : S} {n m : ℕ} (h₁ : GRun Φ E u s v t n)
    (h₂ : GRun Φ E v t x r m) : GRun Φ E u s x r (n + m) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons he hc _ ih => simpa [Nat.add_assoc] using GRun.cons he hc (ih h₂)

/-- A run prefix after a run is a run prefix. -/
theorem GPre.after {u v : N} {s t : S} {n m : ℕ} (h₁ : GRun Φ E u s v t n) (h₂ : GPre Φ E v t m) :
    GPre Φ E u s (n + m) := by
  cases h₂ with
  | run h => exact GPre.run (h₁.append h)
  | edge h he hc => simpa [Nat.add_assoc] using GPre.edge (h₁.append h) he hc

end Runs

/-- **An annotated refinement** of the graph `E`: copies `u'` of the nodes (`h u'`), each with
    an invariant `I u'` and a potential `A u'`. From a state of `I u'`, each edge leaving
    `h u'` costs at most `A u'` when stopped, and when completed reaches a copy of its target
    whose invariant holds, its potential plus the edge's cost at most `A u'`. -/
def Annotated (Φ : ι → Cmd ι S) (E : N → Cmd ι S → N → Prop) (h : N' → N) (I : N' → S → Prop)
    (A : N' → S → ℕ) : Prop :=
  ∀ u' s, I u' s → ∀ c v, E (h u') c v →
    (∀ m, Pre Φ c s m → m ≤ A u' s) ∧
    ∀ t n, Exec Φ c s t n → ∃ v', h v' = v ∧ I v' t ∧ n + A v' t ≤ A u' s

variable {Φ : ι → Cmd ι S} {E : N → Cmd ι S → N → Prop} {h : N' → N} {I : N' → S → Prop}
  {A : N' → S → ℕ}

/-- Telescoping: a run from a copy `u'` with its invariant reaches a copy of its last node with
    the invariant, the cost of the run plus the potential there at most the potential at the
    start. -/
theorem grun_annotated (hA : Annotated Φ E h I A) {u x : N} {s r : S} {n : ℕ}
    (hr : GRun Φ E u s x r n) : ∀ u', h u' = u → I u' s →
      ∃ x', h x' = x ∧ I x' r ∧ n + A x' r ≤ A u' s := by
  induction hr with
  | nil u s => exact fun u' hu hI => ⟨u', hu, hI, by omega⟩
  | cons he hc _ ih =>
    intro u' hu hI
    subst hu
    obtain ⟨v', hv, hIv, hle⟩ := (hA u' _ hI _ _ he).2 _ _ hc
    obtain ⟨x', hx, hIx, hle'⟩ := ih v' hv hIv
    exact ⟨x', hx, hIx, by omega⟩

/-- **Soundness of annotated refinements.** From a copy `u'` of the node `u` whose invariant
    holds in `s`: every run prefix costs at most `A u' s`, and every completed run ends in a
    copy of its last node whose invariant holds. -/
theorem graph_sound (hA : Annotated Φ E h I A) {u' : N'} {s : S} (hI : I u' s) :
    (∀ n, GPre Φ E (h u') s n → n ≤ A u' s) ∧
    (∀ x r n, GRun Φ E (h u') s x r n → ∃ x', h x' = x ∧ I x' r) := by
  refine ⟨fun n hp => ?_, fun x r n hr => ?_⟩
  · cases hp with
    | run hr =>
      obtain ⟨_, _, _, hle⟩ := grun_annotated hA hr u' rfl hI
      omega
    | edge hr he hc =>
      obtain ⟨v', hv, hIv, hle⟩ := grun_annotated hA hr u' rfl hI
      subst hv
      have := (hA v' _ hIv _ _ he).1 _ hc
      omega
  · obtain ⟨x', hx, hIx, _⟩ := grun_annotated hA hr u' rfl hI
    exact ⟨x', hx, hIx⟩

/-- A completed run to an exit node costs at most the potential at the start, and ends in the
    exit assertion `Q` when every copy of the exit implies it. -/
theorem graph_exit (hA : Annotated Φ E h I A) {Q : S → Prop} {x : N}
    (hQ : ∀ x' r, h x' = x → I x' r → Q r) {u' : N'} {s r : S} {n : ℕ} (hI : I u' s)
    (hr : GRun Φ E (h u') s x r n) : n ≤ A u' s ∧ Q r := by
  obtain ⟨x', hx, hIx, hle⟩ := grun_annotated hA hr u' rfl hI
  exact ⟨by omega, hQ x' r hx hIx⟩

/-! ### The annotation of an edge from triples with potentials

An edge's condition is a triple with potentials (`ValidPot`) of its command when it has one
copy of its target; with several copies, the certificate chooses the copy by the state after
the edge: copies `v'ₖ` with conditions `Lₖ` that cover every state (a case tree in the
checker), each with a triple whose postcondition is `Lₖ ∧ I v'ₖ`. -/

/-- One edge with copies chosen by the state after it: from the triples per copy, the edge's
    part of `Annotated`. -/
theorem edge_of_cases {P : S → Prop} {a : S → ℕ} {c : Cmd ι S} {v : N}
    (cs : List (N' × (S → Prop))) (hcov : ∀ t, ∃ k ∈ cs, k.2 t)
    (hh : ∀ k ∈ cs, h k.1 = v)
    (htr : ∀ k ∈ cs, ValidPot Φ P a c (fun t => k.2 t → I k.1 t) (A k.1)) :
    ∀ s, P s → (∀ m, Pre Φ c s m → m ≤ a s) ∧
      ∀ t n, Exec Φ c s t n → ∃ v', h v' = v ∧ I v' t ∧ n + A v' t ≤ a s := by
  intro s hs
  obtain ⟨k₀, hk₀, -⟩ := hcov s
  refine ⟨fun m hm => ((htr k₀ hk₀) s hs).1 m hm, fun t n he => ?_⟩
  obtain ⟨k, hk, hkt⟩ := hcov t
  obtain ⟨hQ, hle⟩ := ((htr k hk) s hs).2 t n he
  exact ⟨k.1, hh k hk, hQ hkt, hle⟩

/-! ### Example: a loop with two paths and a direction fixed at the entry

`while (0 < i < n) { if (d = 1) i++ else i-- }` (Gulwani et al., Fig. 4, Example 5; TPDB
`speed_pldi09_fig4_5`): one node, two edges; two copies of the node, one per direction, with
the potentials `n - i` and `i`. No single affine potential decreases on both paths. -/

/-- States `(i, n, d)`. -/
abbrev DirS := ℤ × ℤ × ℤ

/-- The edges: `i++` when `d = 1`, `i--` otherwise, inside `0 < i < n`, cost 1. -/
def dirE : Unit → Cmd Unit DirS → Unit → Prop := fun _ c _ =>
  c = Cmd.atom 1 (fun s t => 0 < s.1 ∧ s.1 < s.2.1 ∧ s.2.2 = 1 ∧ t = (s.1 + 1, s.2.1, s.2.2)) ∨
  c = Cmd.atom 1 (fun s t => 0 < s.1 ∧ s.1 < s.2.1 ∧ s.2.2 ≠ 1 ∧ t = (s.1 - 1, s.2.1, s.2.2))

/-- Copies: `true` for `d = 1` (potential `n - i`), `false` otherwise (potential `i`). -/
def dirI : Bool → DirS → Prop := fun b s => (b = true ↔ s.2.2 = 1)

def dirA : Bool → DirS → ℕ := fun b s => if b then (s.2.1 - s.1).toNat else s.1.toNat

theorem dir_annotated : Annotated (Φ := fun _ : Unit => Cmd.skip) dirE (fun _ => ()) dirI dirA := by
  intro u' s hI c v he
  rcases he with rfl | rfl
  · refine ⟨fun m hm => ?_, fun t n hx => ?_⟩
    · cases hm with
      | stop => omega
      | done hx => cases hx with
        | atom hr =>
          obtain ⟨h0, h1, hd, -⟩ := hr
          have hu : u' = true := by cases u' <;> simp_all [dirI]
          subst hu; simp [dirA]; omega
    · cases hx with
      | atom hr =>
        obtain ⟨h0, h1, hd, rfl⟩ := hr
        have hu : u' = true := by cases u' <;> simp_all [dirI]
        subst hu
        exact ⟨true, rfl, by simp [dirI, hd], by simp [dirA]; omega⟩
  · refine ⟨fun m hm => ?_, fun t n hx => ?_⟩
    · cases hm with
      | stop => omega
      | done hx => cases hx with
        | atom hr =>
          obtain ⟨h0, h1, hd, -⟩ := hr
          have hu : u' = false := by cases u' <;> simp_all [dirI]
          subst hu; simp [dirA]; omega
    · cases hx with
      | atom hr =>
        obtain ⟨h0, h1, hd, rfl⟩ := hr
        have hu : u' = false := by cases u' <;> simp_all [dirI]
        subst hu
        exact ⟨false, rfl, by simp [dirI, hd], by simp [dirA]; omega⟩

/-- Every run of the direction loop from `(i, n, d)` costs at most `max(n - i, i)`. -/
theorem dir_cost_le (i n d : ℤ) (k : ℕ) (hp : GPre (fun _ : Unit => Cmd.skip) dirE () (i, n, d) k) :
    k ≤ max (n - i).toNat i.toNat := by
  by_cases hd : d = 1
  · have := (graph_sound dir_annotated (u' := true) (s := (i, n, d)) (by simp [dirI, hd])).1 k hp
    simp [dirA] at this; omega
  · have := (graph_sound dir_annotated (u' := false) (s := (i, n, d)) (by simp [dirI, hd])).1 k hp
    simp [dirA] at this; omega

end ImperativeOptimization
