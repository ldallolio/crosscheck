/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.MiniCJump
import ImperativeOptimization.Graph
import ImperativeOptimization.GraphCore

/-!
# The graph of mini-C simulates its source

`buildG_sim`: every execution of a mini-C statement with jumps and `do` loops (`JExecD`) is a
run of its graph (`buildG`) with the same cost: a completed one goes from the entry to the node
of its outcome (normal end, `break`, `continue`, `return`), a stopped one is a run prefix from
the entry. `toGraph_sim` states it for a function's body.
-/

namespace ImperativeOptimization.MiniC
open Checker

variable {Φ : ℕ → Cmd ℕ Env}

/-- The edges of a list, as a graph of commands. -/
def GE (F : List GEdge) : ℕ → Cmd ℕ Env → ℕ → Prop :=
  fun u c v => ∃ e ∈ F, e.src = u ∧ e.dst = v ∧ e.cmd.toCmd = c

/-- The edges of `b` are among `F`. -/
def Sub (b : GB) (F : List GEdge) : Prop := ∀ e ∈ b.2, e ∈ F

theorem Sub.edge {u v : ℕ} {c : ACmd} {b : GB} {F : List GEdge} (h : Sub (GB.edge u c v b) F) :
    GE F u c.toCmd v ∧ Sub b F :=
  ⟨⟨⟨u, c, v⟩, h _ (by simp [GB.edge]), rfl, rfl, rfl⟩,
    fun e he => h e (by simp [GB.edge, he])⟩

theorem Sub.of_le {b b' : GB} {F : List GEdge} (hle : ∀ e ∈ b.2, e ∈ b'.2) (h : Sub b' F) : Sub b F :=
  fun e he => h e (hle e he)

/-! ### Building only adds edges -/

theorem condG_mono (c : MCond) : ∀ (w s t f : ℕ) (b : GB), ∀ e ∈ b.2, e ∈ (condG w c s t f b).2 := by
  induction c with
  | and a c iha ihc =>
    intro w s t f b e he
    exact ihc _ _ _ _ _ e (iha _ _ _ _ _ e he)
  | or a c iha ihc =>
    intro w s t f b e he
    exact ihc _ _ _ _ _ e (iha _ _ _ _ _ e he)
  | not c ih =>
    intro w s t f b e he
    simp only [condG]
    split
    · simp [GB.edge, he]
    · exact ih _ _ _ _ _ e he
  | cmp op x y =>
    intro w s t f b e he
    simp only [condG]
    split <;> simp [GB.edge, he]
  | other =>
    intro w s t f b e he
    simp [condG, GB.edge, he]

theorem testG_mono (gs : List PExp) : ∀ (w s t f : ℕ) (b : GB), ∀ e ∈ b.2, e ∈ (testG w gs s t f b).2 := by
  induction gs with
  | nil => intro w s t f b e he; simp [testG, GB.edge, he]
  | cons g gs ih =>
    intro w s t f b e he
    exact ih _ _ _ _ _ e (by simp [GB.edge, he])

mutual
theorem buildG_mono : ∀ (j : JStmt) (en ex bk ct rt : ℕ) (b b' : GB),
    buildG j en ex bk ct rt b = some b' → ∀ e ∈ b.2, e ∈ b'.2
  | .basic s, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.map_eq_some_iff] at h
    obtain ⟨c, -, rfl⟩ := h
    intro e he; simp [GB.edge, he]
  | .seq a c, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b₁, h₁, h₂⟩ := h
    intro e he
    exact buildG_mono c _ _ _ _ _ _ _ h₂ e (buildG_mono a _ _ _ _ _ _ _ h₁ e he)
  | .ite w c a d, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b₁, h₁, h₂⟩ := h
    intro e he
    exact buildG_mono d _ _ _ _ _ _ _ h₂ e (buildG_mono a _ _ _ _ _ _ _ h₁ e
      (condG_mono c _ _ _ _ _ e he))
  | .loop w cs body inc fb fc, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨gs, -, ci, -, h₂⟩ := h
    intro e he
    exact buildG_mono body _ _ _ _ _ _ _ h₂ e (testG_mono gs _ _ _ _ _ e (by simp [GB.edge, he]))
  | .doLoop w cs body fb fc, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨gs, -, h₂⟩ := h
    intro e he
    exact buildG_mono body _ _ _ _ _ _ _ h₂ e (testG_mono gs _ _ _ _ _ e he)
  | .brk w, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.some.injEq] at h
    subst h; intro e he; simp [GB.edge, he]
  | .cont w, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.some.injEq] at h
    subst h; intro e he; simp [GB.edge, he]
  | .ret s, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG, Option.map_eq_some_iff] at h
    obtain ⟨c, -, rfl⟩ := h
    intro e he; simp [GB.edge, he]
  | .switch w sc gs, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG] at h
    intro e he
    exact buildCases_mono gs _ _ _ _ _ _ _ _ h e (by simp [GB.edge, he])
  | .fall gs, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildG] at h
    exact buildFall_mono gs _ _ _ _ _ _ _ h

theorem buildFall_mono : ∀ (gs : List JStmt) (en ex bk ct rt : ℕ) (b b' : GB),
    buildFall gs en ex bk ct rt b = some b' → ∀ e ∈ b.2, e ∈ b'.2
  | [], en, ex, bk, ct, rt, b, b', h => by
    simp only [buildFall, Option.some.injEq] at h
    subst h; intro e he; simp [GB.edge, he]
  | g :: gs, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildFall, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b₁, h₁, h₂⟩ := h
    intro e he
    exact buildFall_mono gs _ _ _ _ _ _ _ h₂ e (buildG_mono g _ _ _ _ _ _ _ h₁ e he)

theorem buildCases_mono : ∀ (gs : List JStmt) (m en ex bk ct rt : ℕ) (b b' : GB),
    buildCases gs m en ex bk ct rt b = some b' → ∀ e ∈ b.2, e ∈ b'.2
  | [], m, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildCases, Option.some.injEq] at h
    subst h; intro e he; simp [GB.edge, he]
  | g :: gs, m, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildCases, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b₁, h₁, h₂⟩ := h
    intro e he
    exact buildCases_mono gs _ _ _ _ _ _ _ _ h₂ e (buildG_mono g _ _ _ _ _ _ _ h₁ e
      (by simp [GB.edge, he]))
end

/-! ### Edges and tests -/

theorem assume_exec {w : ℕ} {cs : List PExp} {σ : Env} (h : ∀ g ∈ cs, g.eval σ ≤ 0) :
    Exec Φ (ACmd.assume w cs).toCmd σ σ w :=
  Exec.atom ⟨rfl, by simpa using h⟩

theorem costA_exec (w : ℕ) (σ : Env) : Exec Φ (costA w).toCmd σ σ w :=
  Exec.atom ⟨σ costVar, by simp⟩

theorem negG_eval (g : PExp) (σ : Env) : (negG g).eval σ = 1 - g.eval σ := by
  have := PExp.eval_pscale (-1) g σ
  simp only [negG, PExp.eval, pscale] at this ⊢
  linarith

theorem leaf_run {F : List GEdge} {w s t f : ℕ} {g : PExp} {σ : Env} {b : GB}
    (h : Sub (GB.edge s (assumeF w g) f (GB.edge s (assumeT w g) t b)) F) :
    GRun Φ (GE F) s σ (if decide (g.eval σ ≤ 0) then t else f) σ w := by
  obtain ⟨hf, h'⟩ := h.edge
  obtain ⟨ht, -⟩ := h'.edge
  by_cases hg : g.eval σ ≤ 0
  · simpa [hg] using GRun.single ht (assume_exec (Φ := Φ) (w := w) (cs := [g]) (by simpa using hg))
  · simp only [hg, decide_false]
    exact GRun.single hf (assume_exec (cs := [negG g]) (by simp [negG_eval]; omega))

theorem choose_run {F : List GEdge} {w s t f : ℕ} {σ : Env} {b : GB} (v : ℤ)
    (h : Sub (GB.edge s (chooseF w) f (GB.edge s (chooseT w) t b)) F) :
    GRun Φ (GE F) s σ (if decide (v ≤ 0) then t else f) (Function.update σ choiceVar v) w := by
  obtain ⟨hf, h'⟩ := h.edge
  obtain ⟨ht, -⟩ := h'.edge
  have hh : Exec Φ (ACmd.havoc 0 choiceVar).toCmd σ (Function.update σ choiceVar v) 0 :=
    Exec.atom ⟨v, rfl⟩
  by_cases hv : v ≤ 0
  · have := Exec.seq hh (assume_exec (Φ := Φ) (w := w) (cs := [⟨unit choiceVar, 0⟩])
      (σ := Function.update σ choiceVar v) (by simp [eval_unit, hv]))
    simpa [hv, chooseT, seqOf, ACmd.toCmd] using GRun.single ht this
  · have := Exec.seq hh (assume_exec (Φ := Φ) (w := w) (cs := [negG ⟨unit choiceVar, 0⟩])
      (σ := Function.update σ choiceVar v) (by simp [negG_eval, eval_unit]; omega))
    simpa [hv, chooseF, seqOf, ACmd.toCmd] using GRun.single hf this

/-- **Tests**: the evaluation of a test (`CondStep`) is a run of its edges, at the cost of the
    test, to the node of its value. -/
theorem condG_sim {F : List GEdge} {c : MCond} {σ σ₁ : Env} {v : Bool} (h : CondStep c σ σ₁ v) :
    ∀ {w s t f : ℕ} {b : GB}, Sub (condG w c s t f b) F →
      GRun Φ (GE F) s σ (if v then t else f) σ₁ w := by
  induction h with
  | cmpG hg =>
    intro w s t f b hs
    simp only [condG, hg] at hs
    exact leaf_run hs
  | cmpU hg v =>
    intro w s t f b hs
    simp only [condG, hg] at hs
    exact choose_run v hs
  | other v =>
    intro w s t f b hs
    simp only [condG] at hs
    exact choose_run v hs
  | notG hg =>
    intro w s t f b hs
    simp only [condG, hg] at hs
    exact leaf_run hs
  | notS hg _ ih =>
    intro w s t f b hs
    simp only [condG, hg] at hs
    have := ih hs
    cases ‹Bool› <;> simpa using this
  | andF _ ih =>
    intro w s t f b hs
    simp only [condG] at hs
    simpa using ih (Sub.of_le (condG_mono _ _ _ _ _ _) hs)
  | andT _ _ iha ihb =>
    intro w s t f b hs
    simp only [condG] at hs
    have h1 := iha (Sub.of_le (condG_mono _ _ _ _ _ _) hs)
    have h2 := ihb hs
    simpa using h1.append h2
  | orT _ ih =>
    intro w s t f b hs
    simp only [condG] at hs
    simpa using ih (Sub.of_le (condG_mono _ _ _ _ _ _) hs)
  | orF _ _ iha ihb =>
    intro w s t f b hs
    simp only [condG] at hs
    have h1 := iha (Sub.of_le (condG_mono _ _ _ _ _ _) hs)
    have h2 := ihb hs
    simpa using h1.append h2

/-- **Loop tests**: a run to `t` where every guard holds, to `f` where one fails. -/
theorem testG_sim {F : List GEdge} {σ : Env} (gs : List PExp) :
    ∀ {w s t f : ℕ} {b : GB}, Sub (testG w gs s t f b) F →
      GRun Φ (GE F) s σ (if gs.all (fun g => decide (g.eval σ ≤ 0)) then t else f) σ w := by
  induction gs with
  | nil =>
    intro w s t f b hs
    obtain ⟨he, -⟩ := (show Sub (GB.edge s (.assume w []) t b) F from hs).edge
    simpa using GRun.single he (assume_exec (Φ := Φ) (w := w) (cs := []) (σ := σ) (by simp))
  | cons g gs ih =>
    intro w s t f b hs
    simp only [testG] at hs
    have hr := ih (w := 0) hs
    have hin := Sub.of_le (testG_mono _ _ _ _ _ _) hs
    obtain ⟨hf, h'⟩ := hin.edge
    obtain ⟨ht, -⟩ := h'.edge
    by_cases hg : g.eval σ ≤ 0
    · have h1 := GRun.single ht (assume_exec (Φ := Φ) (w := w) (cs := [g]) (σ := σ) (by simpa using hg))
      simpa [hg] using h1.append hr
    · have h1 := GRun.single hf (assume_exec (Φ := Φ) (w := w) (cs := [negG g]) (σ := σ)
        (by simp [negG_eval]; omega))
      simpa [hg] using h1

theorem loopTest_sim {F : List GEdge} {cs : List MCond} {gs : List PExp} {σ : Env} {v : Bool}
    (hg : cs.mapM MCond.test = some gs) (ht : LoopTest cs σ v) {w s t f : ℕ} {b : GB}
    (hs : Sub (testG w gs s t f b) F) : GRun Φ (GE F) s σ (if v then t else f) σ w := by
  obtain ⟨gs', hgs', rfl⟩ := ht
  rw [hg] at hgs'
  cases hgs'
  exact testG_sim gs hs

/-! ### Statements -/

/-- The node where an outcome other than `stop` leaves a statement. -/
def tgt (o : Outcome) (ex bk ct rt : ℕ) : ℕ :=
  match o with
  | .normal => ex
  | .brk => bk
  | .cont => ct
  | .ret => rt
  | .stop => ex

/-- What a run of a statement's graph gives: a run prefix from the entry if stopped, else a
    run from the entry to the node of the outcome. -/
def SimR (Φ : ℕ → Cmd ℕ Env) (F : List GEdge) (en ex bk ct rt : ℕ) (σ τ : Env) (o : Outcome) (n : ℕ) :
    Prop :=
  (o = .stop → GPre Φ (GE F) en σ n) ∧ (o ≠ .stop → GRun Φ (GE F) en σ (tgt o ex bk ct rt) τ n)

theorem SimR.stop {F : List GEdge} {en ex bk ct rt : ℕ} {σ : Env} :
    SimR Φ F en ex bk ct rt σ σ .stop 0 :=
  ⟨fun _ => GPre.run (GRun.nil _ _), fun h => absurd rfl h⟩

theorem SimR.ofRun {F : List GEdge} {en ex bk ct rt : ℕ} {σ τ : Env} {o : Outcome} {n : ℕ}
    (ho : o ≠ .stop) (h : GRun Φ (GE F) en σ (tgt o ex bk ct rt) τ n) :
    SimR Φ F en ex bk ct rt σ τ o n :=
  ⟨fun h' => absurd h' ho, fun _ => h⟩

/-- A run, then a statement. -/
theorem SimR.after {F : List GEdge} {u en ex bk ct rt : ℕ} {σ υ τ : Env} {o : Outcome} {n m : ℕ}
    (h₁ : GRun Φ (GE F) u σ en υ n) (h₂ : SimR Φ F en ex bk ct rt υ τ o m) :
    SimR Φ F u ex bk ct rt σ τ o (n + m) :=
  ⟨fun ho => GPre.after h₁ (h₂.1 ho), fun ho => h₁.append (h₂.2 ho)⟩

/-- An edge stopped inside: a run prefix. -/
theorem edge_pre {F : List GEdge} {u v : ℕ} {c : ACmd} {σ : Env} {n : ℕ} (he : GE F u c.toCmd v)
    (h : Pre Φ c.toCmd σ n) : GPre Φ (GE F) u σ n := by
  simpa using GPre.edge (GRun.nil (Φ := Φ) (E := GE F) u σ) he h

/-- `switch`: the cases from the `i`-th one are a chain of `buildCases` inside the graph, with
    an edge from the choice node `m` to its start. -/
theorem buildCases_drop : ∀ (gs : List JStmt) (i : ℕ), i ≤ gs.length →
    ∀ (m en ex bk ct rt : ℕ) (b b' : GB), buildCases gs m en ex bk ct rt b = some b' →
      ∃ en' b₁ b₁', buildCases (gs.drop i) m en' ex bk ct rt b₁ = some b₁' ∧
        (∀ e ∈ b₁'.2, e ∈ b'.2) ∧ ⟨m, .skip, en'⟩ ∈ b'.2
  | [], i, hi, m, en, ex, bk, ct, rt, b, b', h => by
    have : i = 0 := by simpa using hi
    subst this
    refine ⟨en, b, b', by simpa using h, fun e he => he, ?_⟩
    simp only [buildCases, Option.some.injEq] at h
    subst h; simp [GB.edge]
  | g :: gs, 0, _, m, en, ex, bk, ct, rt, b, b', h => by
    refine ⟨en, b, b', by simpa using h, fun e he => he, ?_⟩
    have h' := h
    simp only [buildCases, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
    obtain ⟨b₁, h₁, h₂⟩ := h'
    exact buildCases_mono gs _ _ _ _ _ _ _ _ h₂ _ (buildG_mono g _ _ _ _ _ _ _ h₁ _ (by simp [GB.edge]))
  | g :: gs, i + 1, hi, m, en, ex, bk, ct, rt, b, b', h => by
    simp only [buildCases, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b₁, -, h₂⟩ := h
    obtain ⟨en', c₁, c₁', hc, hsub, hm⟩ :=
      buildCases_drop gs i (by simpa using hi) _ _ _ _ _ _ _ _ h₂
    exact ⟨en', c₁, c₁', by simpa using hc, hsub, hm⟩

/-- **Simulation.** Every execution of a statement (`JExecD`) is, in any graph that holds the
    statement's edges, a run of the same cost from its entry (a prefix if stopped, else to the
    node of its outcome); for `fall gs`, also when the statements are built as the cases of a
    `switch`. -/
theorem buildG_sim {F : List GEdge} {j : JStmt} {σ τ : Env} {o : Outcome} {n : ℕ}
    (h : JExecD Φ j σ τ o n) :
    (∀ en ex bk ct rt b b', buildG j en ex bk ct rt b = some b' → Sub b' F →
      SimR Φ F en ex bk ct rt σ τ o n) ∧
    (∀ gs, j = .fall gs → ∀ m en ex bk ct rt b b', buildCases gs m en ex bk ct rt b = some b' →
      Sub b' F → SimR Φ F en ex bk ct rt σ τ o n) := by
  induction h with
  | stop => exact ⟨fun _ _ _ _ _ _ _ _ _ => SimR.stop, fun _ _ _ _ _ _ _ _ _ _ _ _ => SimR.stop⟩
  | basic hm =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    obtain ⟨c, hc, he⟩ := hm
    simp only [buildG, hc, Option.map_some, Option.some.injEq] at hb
    subst hb
    exact SimR.ofRun (by simp) (GRun.single hs.edge.1 he)
  | basicS hm =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    obtain ⟨c, hc, hp⟩ := hm
    simp only [buildG, hc, Option.map_some, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ => edge_pre hs.edge.1 hp, fun h => absurd rfl h⟩
  | seqN _ _ ih₁ ih₂ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨b₁, h₁, h₂⟩ := hb
    have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₁ (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs)).2 (by simp)
    exact SimR.after r₁ (ih₂.1 _ _ _ _ _ _ _ h₂ hs)
  | @seqJ a b σ τ o n _ ho ih =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨b₁, h₁, h₂⟩ := hb
    have r := ih.1 _ _ _ _ _ _ _ h₁ (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs)
    refine ⟨r.1, fun hs' => ?_⟩
    have := r.2 hs'
    cases o <;> simp_all [tgt]
  | iteT hc _ ih =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨b₁, h₁, h₂⟩ := hb
    have hs₁ := Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs
    have r₀ := condG_sim (Φ := Φ) hc (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₁) hs₁)
    simp only [ite_true] at r₀
    exact SimR.after r₀ (ih.1 _ _ _ _ _ _ _ h₁ hs₁)
  | iteF hc _ ih =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨b₁, h₁, h₂⟩ := hb
    have hs₁ := Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs
    have r₀ := condG_sim (Φ := Φ) hc (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₁) hs₁)
    simp only [Bool.false_eq_true, ite_false] at r₀
    exact SimR.after r₀ (ih.1 _ _ _ _ _ _ _ h₂ hs)
  | loopF ht =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨gs, hgs, ci, hci, h₂⟩ := hb
    have r := loopTest_sim (Φ := Φ) hgs ht (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs)
    exact SimR.ofRun (by simp) (by simpa [tgt] using r)
  | @loopN w cs body inc fb fc σ υ υ' τ o o₁ n₁ n₂ n₃ ht _ ho hinc _ ih₁ ih₃ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    have hb' := hb
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb'
    obtain ⟨gs, hgs, ci, hci, h₂⟩ := hb'
    have hsT := Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs
    have r₀ := loopTest_sim (Φ := Φ) hgs ht hsT
    simp only [ite_true] at r₀
    have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₂ hs).2 (by rcases ho with rfl | rfl <;> simp)
    have htgt : tgt o₁ (b.1 + 1) ex (b.1 + 1) rt = b.1 + 1 := by rcases ho with rfl | rfl <;> rfl
    rw [htgt] at r₁
    obtain ⟨c, hc, hex⟩ := hinc
    rw [hc] at hci; cases hci
    have hie := (Sub.of_le (testG_mono _ _ _ _ _ _) hsT).edge.1
    have r₂ := GRun.single hie hex
    have r₃ := ih₃.1 _ _ _ _ _ _ _ hb hs
    have := SimR.after (r₀.append (r₁.append r₂)) r₃
    simpa [Nat.add_assoc] using this
  | @loopIS w cs body inc fb fc σ υ o₁ n₁ n₂ ht _ ho hinc ih₁ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨gs, hgs, ci, hci, h₂⟩ := hb
    have hsT := Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs
    have r₀ := loopTest_sim (Φ := Φ) hgs ht hsT
    simp only [ite_true] at r₀
    have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₂ hs).2 (by rcases ho with rfl | rfl <;> simp)
    have htgt : tgt o₁ (b.1 + 1) ex (b.1 + 1) rt = b.1 + 1 := by rcases ho with rfl | rfl <;> rfl
    rw [htgt] at r₁
    obtain ⟨c, hc, hp⟩ := hinc
    rw [hc] at hci; cases hci
    have hie := (Sub.of_le (testG_mono _ _ _ _ _ _) hsT).edge.1
    have := GPre.after (r₀.append r₁) (edge_pre hie hp)
    exact ⟨fun _ => by simpa [Nat.add_assoc] using this, fun h => absurd rfl h⟩
  | loopX ht _ ho ih₁ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨gs, hgs, ci, hci, h₂⟩ := hb
    have hsT := Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs
    have r₀ := loopTest_sim (Φ := Φ) hgs ht hsT
    simp only [ite_true] at r₀
    have r₁ := ih₁.1 _ _ _ _ _ _ _ h₂ hs
    have := SimR.after r₀ r₁
    rcases ho with rfl | rfl | rfl
    · exact SimR.ofRun (by simp [Outcome.catchBrk]) (by simpa [tgt, Outcome.catchBrk] using this.2 (by simp))
    · exact SimR.ofRun (by simp [Outcome.catchBrk]) (by simpa [tgt, Outcome.catchBrk] using this.2 (by simp))
    · exact ⟨fun _ => this.1 rfl, fun h => absurd rfl h⟩
  | brk =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.some.injEq] at hb
    subst hb
    exact SimR.ofRun (by simp) (GRun.single hs.edge.1 (costA_exec _ _))
  | cont =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.some.injEq] at hb
    subst hb
    exact SimR.ofRun (by simp) (GRun.single hs.edge.1 (costA_exec _ _))
  | ret hm =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    obtain ⟨c, hc, he⟩ := hm
    simp only [buildG, hc, Option.map_some, Option.some.injEq] at hb
    subst hb
    exact SimR.ofRun (by simp) (GRun.single hs.edge.1 he)
  | retS hm =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    obtain ⟨c, hc, hp⟩ := hm
    simp only [buildG, hc, Option.map_some, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ => edge_pre hs.edge.1 hp, fun h => absurd rfl h⟩
  | switchS hm =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    obtain ⟨c, hc, hp⟩ := hm
    simp only [lower, Option.some.injEq] at hc
    subst hc
    simp only [buildG] at hb
    have he := (Sub.of_le (buildCases_mono _ _ _ _ _ _ _ _ _ hb) hs).edge.1
    exact ⟨fun _ => edge_pre he hp, fun h => absurd rfl h⟩
  | @switch w sc gs σ σ₁ τ o n i h₀ hi _ ih =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    obtain ⟨c, hc, he⟩ := h₀
    simp only [lower, Option.some.injEq] at hc
    subst hc
    simp only [buildG] at hb
    have hw := (Sub.of_le (buildCases_mono _ _ _ _ _ _ _ _ _ hb) hs).edge.1
    obtain ⟨en', b₁, b₁', hc', hsub, hm⟩ := buildCases_drop _ _ hi _ _ _ _ _ _ _ _ hb
    have r := ih.2 _ rfl _ _ _ _ _ _ _ _ hc' (Sub.of_le hsub hs)
    have hskip : GE F b.1 Cmd.skip en' := ⟨_, hs _ hm, rfl, rfl, rfl⟩
    have r₀ := (GRun.single hw he).append (GRun.single hskip (Exec.skip _))
    have key := SimR.after r₀ r
    refine ⟨fun ho => ?_, fun ho => ?_⟩
    · cases o
      all_goals simp only [Outcome.catchBrk, reduceCtorEq] at ho
      exact key.1 rfl
    · cases o
      all_goals simp only [Outcome.catchBrk] at ho ⊢
      all_goals first | exact absurd rfl ho | simpa [tgt] using key.2 (by simp)
  | fallNil =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun gs hgs m en ex bk ct rt b b' hb hs => ?_⟩
    · simp only [buildG, buildFall, Option.some.injEq] at hb
      subst hb
      exact SimR.ofRun (by simp) (GRun.single hs.edge.1 (Exec.skip _))
    · cases hgs
      simp only [buildCases, Option.some.injEq] at hb
      subst hb
      exact SimR.ofRun (by simp) (GRun.single hs.edge.2.edge.1 (Exec.skip _))
  | fallN _ _ ih₁ ih₂ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun gs hgs m en ex bk ct rt b b' hb hs => ?_⟩
    · simp only [buildG, buildFall, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨b₁, h₁, h₂⟩ := hb
      have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₁ (Sub.of_le (buildFall_mono _ _ _ _ _ _ _ _ h₂) hs)).2 (by simp)
      exact SimR.after r₁ (ih₂.1 _ _ _ _ _ _ _ (by simp only [buildG]; exact h₂) hs)
    · cases hgs
      simp only [buildCases, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨b₁, h₁, h₂⟩ := hb
      have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₁ (Sub.of_le (buildCases_mono _ _ _ _ _ _ _ _ _ h₂) hs)).2 (by simp)
      exact SimR.after r₁ (ih₂.2 _ rfl _ _ _ _ _ _ _ _ h₂ hs)
  | @fallJ g gs σ τ o n _ ho ih =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun gs hgs m en ex bk ct rt b b' hb hs => ?_⟩
    · simp only [buildG, buildFall, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨b₁, h₁, h₂⟩ := hb
      have r := ih.1 _ _ _ _ _ _ _ h₁ (Sub.of_le (buildFall_mono _ _ _ _ _ _ _ _ h₂) hs)
      refine ⟨r.1, fun hs' => ?_⟩
      have := r.2 hs'
      cases o <;> simp_all [tgt]
    · cases hgs
      simp only [buildCases, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨b₁, h₁, h₂⟩ := hb
      have r := ih.1 _ _ _ _ _ _ _ h₁ (Sub.of_le (buildCases_mono _ _ _ _ _ _ _ _ _ h₂) hs)
      refine ⟨r.1, fun hs' => ?_⟩
      have := r.2 hs'
      cases o <;> simp_all [tgt]
  | @doN w cs body fb fc σ υ τ o o₁ n₁ n₂ _ ho ht _ ih₁ ih₂ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    have hb' := hb
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb'
    obtain ⟨gs, hgs, h₂⟩ := hb'
    have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₂ hs).2 (by rcases ho with rfl | rfl <;> simp)
    have htgt : tgt o₁ b.1 ex b.1 rt = b.1 := by rcases ho with rfl | rfl <;> rfl
    rw [htgt] at r₁
    have r₀ := loopTest_sim (Φ := Φ) hgs ht (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs)
    simp only [ite_true] at r₀
    have := SimR.after (r₁.append r₀) (ih₂.1 _ _ _ _ _ _ _ hb hs)
    simpa [Nat.add_assoc] using this
  | @doF w cs body fb fc σ υ o₁ n₁ _ ho ht ih₁ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨gs, hgs, h₂⟩ := hb
    have r₁ := (ih₁.1 _ _ _ _ _ _ _ h₂ hs).2 (by rcases ho with rfl | rfl <;> simp)
    have htgt : tgt o₁ b.1 ex b.1 rt = b.1 := by rcases ho with rfl | rfl <;> rfl
    rw [htgt] at r₁
    have r₀ := loopTest_sim (Φ := Φ) hgs ht (Sub.of_le (buildG_mono _ _ _ _ _ _ _ _ h₂) hs)
    simp only [Bool.false_eq_true, ite_false] at r₀
    exact SimR.ofRun (by simp) (by simpa [tgt] using r₁.append r₀)
  | doX _ ho ih₁ =>
    refine ⟨fun en ex bk ct rt b b' hb hs => ?_, fun _ h => by cases h⟩
    simp only [buildG, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨gs, hgs, h₂⟩ := hb
    have r₁ := ih₁.1 _ _ _ _ _ _ _ h₂ hs
    rcases ho with rfl | rfl | rfl
    · exact SimR.ofRun (by simp [Outcome.catchBrk]) (by simpa [tgt, Outcome.catchBrk] using r₁.2 (by simp))
    · exact SimR.ofRun (by simp [Outcome.catchBrk]) (by simpa [tgt, Outcome.catchBrk] using r₁.2 (by simp))
    · exact ⟨fun _ => r₁.1 rfl, fun h => absurd rfl h⟩

/-- **The graph of a function's body simulates it**: every execution is a run prefix from
    node `0`; one that ends normally is a run to node `1`, one that ends by `return` a run to
    node `2`. -/
theorem toGraph_sim {j : JStmt} {F : List GEdge} (hg : toGraph j = some F) {σ τ : Env} {o : Outcome}
    {n : ℕ} (h : JExecD Φ j σ τ o n) :
    GPre Φ (GE F) 0 σ n ∧ (o = .normal → GRun Φ (GE F) 0 σ 1 τ n) ∧
      (o = .ret → GRun Φ (GE F) 0 σ 2 τ n) := by
  simp only [toGraph, Option.map_eq_some_iff] at hg
  obtain ⟨b', hb, rfl⟩ := hg
  have r := (buildG_sim h).1 _ _ _ _ _ _ _ hb (fun e he => he)
  refine ⟨?_, fun ho => ?_, fun ho => ?_⟩
  · by_cases hs : o = .stop
    · exact r.1 hs
    · exact GPre.run (r.2 hs)
  · subst ho; simpa [tgt] using r.2 (by simp)
  · subst ho; simpa [tgt] using r.2 (by simp)

end ImperativeOptimization.MiniC
