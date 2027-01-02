/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Tactic
import ImperativeOptimization.Checker
import ImperativeOptimization.MiniCCore

/-!
# Mini-C: validation of certificates against the source program

`MiniCCore` defines the fragment `MStmt`, its semantics `lower` (into the programs of the
checker, hence into `Language`), the normal form `nf` of a certificate's program and the
test `validate`. Here:

* `nf_equiv`: a program and its normal form have the same executions and execution
  prefixes, with the same costs (annotations, `weaken`, `dead`, `skip` and the nesting of
  sequences do not change the cost semantics);
* `validated_sound`: if the program certificate is accepted (`checkProgram`) and the body
  of function `i` is validated against the mini-C statement `s`, then every execution
  prefix of `s` (from a state satisfying the precondition) costs at most the function's
  bound, and every terminating execution ends in the postcondition. The generator of
  certificates is not trusted; what remains trusted is the export of the C program as
  `MStmt` (and the cost model, which is data of `MStmt`).
-/

namespace ImperativeOptimization.MiniC
open Checker

section Equiv
variable {ι S : Type} {Φ : ι → Cmd ι S}

/-- Every execution and execution prefix of `c` is one of `d`, with the same cost. -/
def CImp (Φ : ι → Cmd ι S) (c d : Cmd ι S) : Prop :=
  (∀ s t n, Exec Φ c s t n → Exec Φ d s t n) ∧ (∀ s n, Pre Φ c s n → Pre Φ d s n)

/-- Same executions and execution prefixes, with the same costs. -/
def CEquiv (Φ : ι → Cmd ι S) (c d : Cmd ι S) : Prop := CImp Φ c d ∧ CImp Φ d c

theorem CEquiv.refl (c : Cmd ι S) : CEquiv Φ c c :=
  ⟨⟨fun _ _ _ h => h, fun _ _ h => h⟩, ⟨fun _ _ _ h => h, fun _ _ h => h⟩⟩

theorem CEquiv.symm {c d : Cmd ι S} (h : CEquiv Φ c d) : CEquiv Φ d c := ⟨h.2, h.1⟩

theorem CImp.trans {c d e : Cmd ι S} (h₁ : CImp Φ c d) (h₂ : CImp Φ d e) : CImp Φ c e :=
  ⟨fun s t n h => h₂.1 s t n (h₁.1 s t n h), fun s n h => h₂.2 s n (h₁.2 s n h)⟩

theorem CEquiv.trans {c d e : Cmd ι S} (h₁ : CEquiv Φ c d) (h₂ : CEquiv Φ d e) :
    CEquiv Φ c e := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem pre_skip {s : S} {n : ℕ} (h : Pre Φ Cmd.skip s n) : n = 0 := by
  cases h with
  | stop => rfl
  | done h => cases h; rfl

theorem CImp.seq {a a' b b' : Cmd ι S} (ha : CImp Φ a a') (hb : CImp Φ b b') :
    CImp Φ (Cmd.seq a b) (Cmd.seq a' b') := by
  have he : ∀ s t n, Exec Φ (Cmd.seq a b) s t n → Exec Φ (Cmd.seq a' b') s t n := by
    intro s t n h
    cases h with
    | seq h₁ h₂ => exact Exec.seq (ha.1 _ _ _ h₁) (hb.1 _ _ _ h₂)
  refine ⟨he, fun s n h => ?_⟩
  cases h with
  | stop => exact Pre.stop _ _
  | done h => exact Pre.done (he _ _ _ h)
  | seqLeft h => exact Pre.seqLeft (ha.2 _ _ h)
  | seqRight h₁ h₂ => exact Pre.seqRight (ha.1 _ _ _ h₁) (hb.2 _ _ h₂)

theorem CImp.ite {w : ℕ} {b : S → Bool} {c₁ c₁' c₂ c₂' : Cmd ι S}
    (h₁ : CImp Φ c₁ c₁') (h₂ : CImp Φ c₂ c₂') :
    CImp Φ (Cmd.ite w b c₁ c₂) (Cmd.ite w b c₁' c₂') := by
  have he : ∀ s t n, Exec Φ (Cmd.ite w b c₁ c₂) s t n → Exec Φ (Cmd.ite w b c₁' c₂') s t n := by
    intro s t n h
    cases h with
    | iteTrue hb h => exact Exec.iteTrue hb (h₁.1 _ _ _ h)
    | iteFalse hb h => exact Exec.iteFalse hb (h₂.1 _ _ _ h)
  refine ⟨he, fun s n h => ?_⟩
  cases h with
  | stop => exact Pre.stop _ _
  | done h => exact Pre.done (he _ _ _ h)
  | iteTrue hb h => exact Pre.iteTrue hb (h₁.2 _ _ h)
  | iteFalse hb h => exact Pre.iteFalse hb (h₂.2 _ _ h)

theorem CImp.while {w : ℕ} {b : S → Bool} {c c' : Cmd ι S} (hc : CImp Φ c c') :
    CImp Φ (Cmd.while w b c) (Cmd.while w b c') := by
  have he : ∀ s t n, Exec Φ (Cmd.while w b c) s t n → Exec Φ (Cmd.while w b c') s t n := by
    intro s t n h
    generalize hx : Cmd.while w b c = x at h
    induction h with
    | whileFalse hb => cases hx; exact Exec.whileFalse hb
    | whileTrue hb h₁ _ _ ih₂ =>
      cases hx; exact Exec.whileTrue hb (hc.1 _ _ _ h₁) (ih₂ rfl)
    | _ => cases hx
  refine ⟨he, fun s n h => ?_⟩
  generalize hx : Cmd.while w b c = x at h
  induction h with
  | stop => exact Pre.stop _ _
  | done h => subst hx; exact Pre.done (he _ _ _ h)
  | whileBody hb h => cases hx; exact Pre.whileBody hb (hc.2 _ _ h)
  | whileNext hb h₁ _ ih₂ => cases hx; exact Pre.whileNext hb (hc.1 _ _ _ h₁) (ih₂ rfl)
  | _ => cases hx

theorem CEquiv.seq {a a' b b' : Cmd ι S} (ha : CEquiv Φ a a') (hb : CEquiv Φ b b') :
    CEquiv Φ (Cmd.seq a b) (Cmd.seq a' b') := ⟨ha.1.seq hb.1, ha.2.seq hb.2⟩

theorem CEquiv.ite {w : ℕ} {b : S → Bool} {c₁ c₁' c₂ c₂' : Cmd ι S}
    (h₁ : CEquiv Φ c₁ c₁') (h₂ : CEquiv Φ c₂ c₂') :
    CEquiv Φ (Cmd.ite w b c₁ c₂) (Cmd.ite w b c₁' c₂') := ⟨h₁.1.ite h₂.1, h₁.2.ite h₂.2⟩

theorem CEquiv.while {w : ℕ} {b : S → Bool} {c c' : Cmd ι S} (hc : CEquiv Φ c c') :
    CEquiv Φ (Cmd.while w b c) (Cmd.while w b c') := ⟨hc.1.while, hc.2.while⟩

theorem CImp.frame {k : S → S → S} {c c' : Cmd ι S} (h : CImp Φ c c') :
    CImp Φ (Cmd.frame k c) (Cmd.frame k c') := by
  refine ⟨fun s t n he => ?_, fun s n hp => ?_⟩
  · cases he with
    | frame e => exact Exec.frame (h.1 _ _ _ e)
  · cases hp with
    | stop => exact Pre.stop _ _
    | done he =>
      cases he with
      | frame e => exact Pre.done (Exec.frame (h.1 _ _ _ e))
    | frame p => exact Pre.frame (h.2 _ _ p)

theorem CEquiv.frame {k : S → S → S} {c c' : Cmd ι S} (hc : CEquiv Φ c c') :
    CEquiv Φ (Cmd.frame k c) (Cmd.frame k c') := ⟨hc.1.frame, hc.2.frame⟩

/-- A test of weight 0 between two programs equivalent to `a` is no test. -/
theorem ite_same {b : S → Bool} {a c₁ c₂ : Cmd ι S} (h₁ : CEquiv Φ a c₁) (h₂ : CEquiv Φ a c₂) :
    CEquiv Φ a (Cmd.ite 0 b c₁ c₂) := by
  refine ⟨⟨fun s t n h => ?_, fun s n h => ?_⟩, ⟨fun s t n h => ?_, fun s n h => ?_⟩⟩
  · cases hb : b s
    · simpa using Exec.iteFalse (w := 0) (c₁ := c₁) hb (h₂.1.1 _ _ _ h)
    · simpa using Exec.iteTrue (w := 0) (c₂ := c₂) hb (h₁.1.1 _ _ _ h)
  · cases hb : b s
    · simpa using Pre.iteFalse (w := 0) (c₁ := c₁) hb (h₂.1.2 _ _ h)
    · simpa using Pre.iteTrue (w := 0) (c₂ := c₂) hb (h₁.1.2 _ _ h)
  · cases h with
    | iteTrue _ h => simpa using h₁.2.1 _ _ _ h
    | iteFalse _ h => simpa using h₂.2.1 _ _ _ h
  · cases h with
    | stop => exact Pre.stop _ _
    | done h =>
      cases h with
      | iteTrue _ h => simpa using Pre.done (h₁.2.1 _ _ _ h)
      | iteFalse _ h => simpa using Pre.done (h₂.2.1 _ _ _ h)
    | iteTrue _ h => simpa using h₁.2.2 _ _ h
    | iteFalse _ h => simpa using h₂.2.2 _ _ h

theorem seq_skip_left (b : Cmd ι S) : CEquiv Φ (Cmd.seq Cmd.skip b) b := by
  refine ⟨⟨fun s t n h => ?_, fun s n h => ?_⟩, ⟨fun s t n h => ?_, fun s n h => ?_⟩⟩
  · cases h with
    | seq h₁ h₂ => cases h₁; simpa using h₂
  · cases h with
    | stop => exact Pre.stop _ _
    | done h => cases h with | seq h₁ h₂ => cases h₁; simpa using Pre.done h₂
    | seqLeft h => rw [pre_skip h]; exact Pre.stop _ _
    | seqRight h₁ h₂ => cases h₁; simpa using h₂
  · simpa using Exec.seq (Exec.skip s) h
  · simpa using Pre.seqRight (c₂ := b) (Exec.skip (Φ := Φ) s) h

theorem seq_skip_right (a : Cmd ι S) : CEquiv Φ (Cmd.seq a Cmd.skip) a := by
  refine ⟨⟨fun s t n h => ?_, fun s n h => ?_⟩, ⟨fun s t n h => ?_, fun s n h => ?_⟩⟩
  · cases h with
    | seq h₁ h₂ => cases h₂; simpa using h₁
  · cases h with
    | stop => exact Pre.stop _ _
    | done h => cases h with | seq h₁ h₂ => cases h₂; simpa using Pre.done h₁
    | seqLeft h => exact h
    | seqRight h₁ h₂ => rw [pre_skip h₂]; simpa using Pre.done h₁
  · simpa using Exec.seq h (Exec.skip t)
  · exact Pre.seqLeft h

theorem seq_assoc (a b c : Cmd ι S) :
    CEquiv Φ (Cmd.seq (Cmd.seq a b) c) (Cmd.seq a (Cmd.seq b c)) := by
  have e1 : ∀ s t n, Exec Φ (Cmd.seq (Cmd.seq a b) c) s t n →
      Exec Φ (Cmd.seq a (Cmd.seq b c)) s t n := by
    intro s t n h
    cases h with
    | seq h h₃ => cases h with
      | seq h₁ h₂ => rw [Nat.add_assoc]; exact Exec.seq h₁ (Exec.seq h₂ h₃)
  have e2 : ∀ s t n, Exec Φ (Cmd.seq a (Cmd.seq b c)) s t n →
      Exec Φ (Cmd.seq (Cmd.seq a b) c) s t n := by
    intro s t n h
    cases h with
    | seq h₁ h => cases h with
      | seq h₂ h₃ => rw [← Nat.add_assoc]; exact Exec.seq (Exec.seq h₁ h₂) h₃
  refine ⟨⟨e1, fun s n h => ?_⟩, ⟨e2, fun s n h => ?_⟩⟩
  · cases h with
    | stop => exact Pre.stop _ _
    | done h => exact Pre.done (e1 _ _ _ h)
    | seqLeft h =>
      cases h with
      | stop => exact Pre.stop _ _
      | done h => cases h with
        | seq h₁ h₂ => exact Pre.seqRight h₁ (Pre.seqLeft (Pre.done h₂))
      | seqLeft h => exact Pre.seqLeft h
      | seqRight h₁ h₂ => exact Pre.seqRight h₁ (Pre.seqLeft h₂)
    | seqRight h h₃ => cases h with
      | seq h₁ h₂ => rw [Nat.add_assoc]; exact Pre.seqRight h₁ (Pre.seqRight h₂ h₃)
  · cases h with
    | stop => exact Pre.stop _ _
    | done h => exact Pre.done (e2 _ _ _ h)
    | seqLeft h => exact Pre.seqLeft (Pre.seqLeft h)
    | seqRight h₁ h =>
      cases h with
      | stop => exact Pre.seqLeft (Pre.seqRight h₁ (Pre.stop _ _))
      | done h => exact Pre.done (e2 _ _ _ (Exec.seq h₁ h))
      | seqLeft h => exact Pre.seqLeft (Pre.seqRight h₁ h)
      | seqRight h₂ h₃ => rw [← Nat.add_assoc]; exact Pre.seqRight (Exec.seq h₁ h₂) h₃

end Equiv

/-! ### The normal form keeps the cost semantics -/

theorem dot_trim (l : List ℤ) (f : Env) : dot (trim l) f = dot l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have h := ih (fun i => f (i + 1))
    simp only [trim]
    split
    · next hr =>
      rw [hr] at h
      simp only [dot] at h
      split_ifs with ha
      · simp [dot, ha, ← h]
      · simp [dot, ← h]
    · next r hr =>
      simp only [dot]
      rw [h]

theorem canon_eval (p : PExp) (s : Env) : (canon p).eval s = p.eval s := by
  simp [canon, PExp.eval, dot_trim]

theorem all_canon (cs : List PExp) (s : Env) :
    (cs.map canon).all (fun g => decide (g.eval s ≤ 0)) = cs.all (fun g => decide (g.eval s ≤ 0)) := by
  induction cs with
  | nil => rfl
  | cons g cs ih => simp only [List.map_cons, List.all_cons, canon_eval, ih]

theorem padd_eval (p q : PExp) (s : Env) : (padd p q).eval s = p.eval s + q.eval s := by
  simp [padd, PExp.eval, dot_vadd]; ring

theorem pscale_eval (k : ℤ) (p : PExp) (s : Env) : (pscale k p).eval s = k * p.eval s := by
  simp [pscale, PExp.eval, dot_vsmul]; ring

/-- An equality written as the conjunction `x ≤ y ∧ x ≥ y` (`eqTest`): the guard of the
    second comparison is the opposite of that of the first. -/
theorem eqTest_spec {a b : MCond} {g : PExp} (h : MCond.eqTest a b = some g) :
    ∃ x y g', a = .cmp .le x y ∧ b = .cmp .ge x y ∧ (MCond.cmp .le x y).test = some g ∧
      (MCond.cmp .ge x y).test = some g' ∧ ∀ s, g'.eval s = -g.eval s := by
  match a, b, h with
  | .cmp .le x y, .cmp .ge x' y', h =>
    simp only [MCond.eqTest] at h
    split at h
    · next hxy =>
      obtain ⟨rfl, rfl⟩ := hxy
      cases hp : x.affine with
      | none => simp [MCond.test, hp] at h
      | some p =>
        cases hq : y.affine with
        | none => simp [MCond.test, hp, hq] at h
        | some q =>
          simp only [MCond.test, hp, hq, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          subst h
          refine ⟨x, y, padd q (pscale (-1) p), rfl, rfl, ?_, ?_, fun s => ?_⟩
          · simp [MCond.test, hp, hq]
          · simp [MCond.test, hp, hq]
          · simp only [padd_eval, pscale_eval]; ring
    · simp at h

/-- **An equality is its two nested tests**: the node `iteEq` that `lowerCond` emits for
    `x ≤ y ∧ x ≥ y` has the meaning of the jumping code of the conjunction. -/
theorem lowerCond_and_toCmd (w : ℕ) (a b : MCond) (la lb : ACmd) :
    (lowerCond w (.and a b) la lb).toCmd = (lowerCond w a (lowerCond 0 b la lb) lb).toCmd := by
  simp only [lowerCond]
  split
  · next g hg =>
    obtain ⟨x, y, g', rfl, rfl, h1, h2, he⟩ := eqTest_spec hg
    simp only [lowerCond, condLeaf, h1, h2, ACmd.toCmd]
    congr 2
    funext s
    rw [he]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> linarith)
  · rfl

variable {Φ : ℕ → Cmd ℕ Env}

theorem app_equiv (a b : ACmd) : CEquiv Φ (app a b).toCmd (Cmd.seq a.toCmd b.toCmd) := by
  induction a with
  | skip => simp only [app, ACmd.toCmd]; exact (seq_skip_left _).symm
  | seq x _ _ _ rest _ ih =>
    simp only [app, ACmd.toCmd]
    exact ((CEquiv.refl x.toCmd).seq ih).trans (seq_assoc _ _ _).symm
  | _ =>
    cases b <;> first
      | exact CEquiv.refl _
      | exact (seq_skip_right _).symm

theorem leGs_spec : ∀ {A : List Atom} {gs : List PExp}, leGs A = some gs → A = gs.map Atom.le
  | [], gs, h => by simp only [leGs, Option.some.injEq] at h; subst h; rfl
  | .le g :: as, gs, h => by
      simp only [leGs, Option.map_eq_some_iff] at h
      obtain ⟨gs', h', rfl⟩ := h
      rw [leGs_spec h']; rfl
  | .ne _ :: _, _, h => by simp [leGs] at h

theorem canonAtom_holds (a : Atom) (s : Env) : (canonAtom a).holds s = a.holds s := by
  cases a <;> simp [canonAtom, Atom.holds, canon_eval]

theorem testHolds_canon (T : List (List Atom)) :
    testHolds (T.map (·.map canonAtom)) = testHolds T := by
  funext s; simp [testHolds, List.any_map, List.all_map, Function.comp_def, canonAtom_holds]

theorem loopOf_canon_toCmd (w : ℕ) (gs : List PExp) (c : ACmd) :
    (loopOf w (gs.map canon) c).toCmd = Cmd.while w (testHolds [gs.map Atom.le]) c.toCmd := by
  rcases gs with _ | ⟨g, _ | ⟨g', gs⟩⟩
  · simp only [loopOf, List.map_nil, ACmd.toCmd]; congr 1
  · simp only [loopOf, List.map_cons, List.map_nil, ACmd.toCmd]; congr 1; funext s
    simp [testHolds, Atom.holds, canon_eval]
  · simp only [loopOf, List.map_cons, ACmd.toCmd]; congr 1; funext s
    simp [testHolds, Atom.holds, canon_eval, List.all_map, Function.comp_def]

theorem nf_equiv (c : ACmd) : CEquiv Φ (nf c).toCmd c.toCmd := by
  induction c with
  | skip => exact CEquiv.refl _
  | assign w x a =>
    simp only [nf, ACmd.toCmd, canon_eval]; exact CEquiv.refl _
  | read w x a e =>
    simp only [nf, ACmd.toCmd, canon_eval]; exact CEquiv.refl _
  | havoc w x => exact CEquiv.refl _
  | havocC w x cs =>
    simp only [nf, ACmd.toCmd, all_canon]; exact CEquiv.refl _
  | assume w cs =>
    simp only [nf, ACmd.toCmd, all_canon]; exact CEquiv.refl _
  | seq a _ _ _ b iha ihb => exact (app_equiv _ _).trans (iha.seq ihb)
  | ite w g _ _ a b iha ihb =>
    simp only [nf, ACmd.toCmd]
    split
    · next h =>
      obtain ⟨rfl, hab⟩ := h
      exact ite_same iha (hab ▸ ihb)
    · simp only [ACmd.toCmd, canon_eval]; exact iha.ite ihb
  | iteEq w g _ _ _ _ a b iha ihb =>
    simp only [nf, ACmd.toCmd, canon_eval]; exact (iha.ite ihb).ite ihb
  | «while» w g _ _ _ _ _ _ _ _ b ih =>
    simp only [nf, ACmd.toCmd, canon_eval]; exact ih.while
  | whileAnd w gs _ _ _ _ _ _ _ _ b ih =>
    simp only [nf, ACmd.toCmd, all_canon]; exact ih.while
  | whileP w test _ _ _ _ _ _ _ _ _ _ _ b ih =>
    have hgen : ∀ T : List (List Atom), testHolds T = testHolds test →
        CEquiv Φ (Cmd.while w (testHolds T) (nf b).toCmd) (Cmd.while w (testHolds test) b.toCmd) := by
      intro T hT; rw [hT]; exact ih.while
    show CEquiv Φ (nf (ACmd.whileP w test _ _ _ _ _ _ _ _ _ _ _ b)).toCmd
      (Cmd.while w (testHolds test) b.toCmd)
    rcases test with _ | ⟨A, _ | ⟨A', T⟩⟩
    · exact hgen _ (testHolds_canon [])
    · simp only [nf]
      cases hgs : leGs A with
      | some gs =>
        simp only [loopOf_canon_toCmd]
        rw [← leGs_spec hgs]
        exact ih.while
      | none =>
        exact hgen _ (by simpa using testHolds_canon [A])
    · exact hgen _ (testHolds_canon _)
  | weaken _ _ _ _ _ c ih => exact ih
  | dead _ c ih => exact ih
  | call w f inst _ _ _ => exact CEquiv.refl _
  | frame xs c ih => exact ih.frame

/-- Two programs with the same normal form have the same cost semantics. -/
theorem equiv_of_nf_eq {c d : ACmd} (h : nf c = nf d) : CEquiv Φ c.toCmd d.toCmd :=
  (nf_equiv c).symm.trans (h ▸ nf_equiv d)

/-! ### Inlined calls -/

/-- A call of weight 0 is its procedure. -/
theorem call_zero_equiv (p : ℕ) : CEquiv Φ (Cmd.call 0 p) (Φ p) := by
  refine ⟨⟨fun s t n h => ?_, fun s n h => ?_⟩, ⟨fun s t n h => ?_, fun s n h => ?_⟩⟩
  · cases h with | call h => simpa using h
  · cases h with
    | stop => exact Pre.stop _ _
    | done h => cases h with | call h => exact Pre.done (by simpa using h)
    | call h => simpa using h
  · simpa using Exec.call (w := 0) h
  · simpa using Pre.call (w := 0) h

/-- What `dropPrefix p c` leaves, after `p`, is `c`. -/
theorem dropPrefix_equiv (p : ACmd) :
    ∀ {c c' : ACmd}, dropPrefix p c = some c' → CEquiv Φ c.toCmd (Cmd.seq p.toCmd c'.toCmd) := by
  induction p with
  | skip =>
    intro c c' h
    simp only [dropPrefix, Option.some.injEq] at h
    subst h
    exact (seq_skip_left _).symm
  | seq h _ _ _ p _ ih =>
    intro c c' hd
    cases c with
    | seq h' _ _ _ c₀ =>
      simp only [dropPrefix] at hd
      split at hd
      · next he =>
        subst he
        simp only [ACmd.toCmd]
        exact ((CEquiv.refl h.toCmd).seq (ih hd)).trans (seq_assoc _ _ _).symm
      · cases hd
    | _ => simp [dropPrefix] at hd
  | _ =>
    intro c c' hd
    cases c with
    | seq h' _ _ _ c₀ =>
      simp only [dropPrefix] at hd
      split at hd
      · next he =>
        cases hd
        subst he
        exact CEquiv.refl _
      · cases hd
    | _ => simp [dropPrefix] at hd

/-- **A certificate that matches the source up to inlined calls has its meaning**: when the
    bodies `bs` are those of the procedures, `vmatch bs c d` gives the same executions and
    execution prefixes, with the same costs. -/
theorem vmatch_equiv {bs : List (Option ACmd)}
    (hbs : ∀ f bf, bs[f]? = some (some bf) → Φ f = bf.toCmd) :
    ∀ (d c : ACmd), vmatch bs c d = true → CEquiv Φ c.toCmd d.toCmd := by
  have inl : ∀ f bf, bs[f]? = some (some bf) → CEquiv Φ (nf bf).toCmd (Cmd.call 0 f) :=
    fun f bf hf => (nf_equiv bf).trans ((hbs f bf hf) ▸ (call_zero_equiv f).symm)
  intro d
  induction d with
  | seq x m B₁ B₂ rest ihx ihr =>
    intro c h
    simp only [vmatch, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · split at h
      · next y _ _ _ c' =>
        simp only [Bool.and_eq_true] at h
        exact (ihx y h.1).seq (ihr c' h.2)
      · cases h
    · split at h
      · next f _ _ _ _ =>
        split at h
        · next bf hf =>
          split at h
          · next c' hc =>
            exact (dropPrefix_equiv _ hc).trans ((inl f bf hf).seq (ihr c' h))
          · cases h
        · cases h
      · cases h
    · subst h; exact CEquiv.refl _
  | call w f i p u uc =>
    intro c h
    simp only [vmatch, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨rfl, h⟩
    · subst h; exact CEquiv.refl _
    · split at h
      · next bf hf =>
        simp only [decide_eq_true_eq] at h
        subst h
        exact inl f bf hf
      · cases h
  | ite w g B₁ B₂ a b iha ihb =>
    intro c h
    simp only [vmatch] at h
    split at h
    · next w' g' _ _ a' b' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := h
      exact (iha a' ha).ite (ihb b' hb)
    · cases h
  | iteEq w g sg sc B₁ B₂ a b iha ihb =>
    intro c h
    simp only [vmatch] at h
    split at h
    · next w' g' _ _ _ _ a' b' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := h
      exact ((iha a' ha).ite (ihb b' hb)).ite (ihb b' hb)
    · simp only [decide_eq_true_eq] at h; subst h; exact CEquiv.refl _
  | «while» w g inv pot dd k kl j pc Wb body ih =>
    intro c h
    simp only [vmatch] at h
    split at h
    · next w' g' _ _ _ _ _ _ _ _ body' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hb⟩ := h
      exact (ih body' hb).while
    · simp only [decide_eq_true_eq] at h; subst h; exact CEquiv.refl _
  | whileAnd w gs inv pot dd k kl j pc Wb body ih =>
    intro c h
    simp only [vmatch] at h
    split at h
    · next w' gs' _ _ _ _ _ _ _ _ body' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hb⟩ := h
      exact (ih body' hb).while
    · simp only [decide_eq_true_eq] at h; subst h; exact CEquiv.refl _
  | _ =>
    intro c h
    simp only [vmatch, decide_eq_true_eq] at h
    subst h; exact CEquiv.refl _

theorem validate_lower {bs : List (Option ACmd)}
    (hbs : ∀ f bf, bs[f]? = some (some bf) → Φ f = bf.toCmd) {c : ACmd} {s : MStmt}
    (h : validate bs c s = true) :
    ∃ d, lower s = some d ∧ CEquiv Φ c.toCmd d.toCmd := by
  unfold validate at h
  split at h
  · next d hd =>
    exact ⟨d, hd, (nf_equiv c).symm.trans ((vmatch_equiv hbs _ _ h).trans (nf_equiv d))⟩
  · cases h

/-- The bodies of a program certificate are those of the procedures. -/
theorem bodies_of (fs : List FunCert)
    (hbody : ∀ i F b, fs[i]? = some F → F.body = some b → Φ i = b.toCmd) :
    ∀ f bf, (fs.map FunCert.body)[f]? = some (some bf) → Φ f = bf.toCmd := by
  intro f bf h
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨F, hF, hb⟩ := h
  exact hbody f F bf hF hb

/-- **Validated certificates.** If the program certificate `fs` is accepted, the bodies of
    its functions are the procedures of `Φ` and its contracts hold, and the body of function
    `i` is validated against the mini-C statement `s`, then `s` lowers to a program `d`
    such that, from every state satisfying the function's precondition, every execution
    prefix of `d` costs at most the function's bound and every terminating execution
    satisfies its postcondition. -/
theorem validated_sound (fs : List FunCert) (h : checkProgram fs = true)
    (hbody : ∀ i F b, fs[i]? = some F → F.body = some b → Φ i = b.toCmd)
    (hcontract : ∀ i F, fs[i]? = some F → F.body = none → FunSpec Φ i F)
    {i : ℕ} {F : FunCert} {b : ACmd} (hF : fs[i]? = some F) (hb : F.body = some b)
    {s : MStmt} (hv : validate (fs.map FunCert.body) b s = true) :
    ∃ d, lower s = some d ∧ ∀ ρ σ, holds F.pre ρ σ →
      (∀ n, Pre Φ d.toCmd σ n → n ≤ F.cost ρ) ∧
      (∀ t n, Exec Φ d.toCmd σ t n → holds F.post ρ t) := by
  obtain ⟨d, hd, heq⟩ := validate_lower (bodies_of fs hbody) hv
  refine ⟨d, hd, fun ρ σ hσ => ?_⟩
  have hspec := (program_sound fs h Φ hbody hcontract i F hF).1 ρ
  rw [hbody i F b hF hb] at hspec
  obtain ⟨hpre, hexec⟩ := hspec σ hσ
  exact ⟨fun n hn => hpre n (heq.2.2 σ n hn),
    fun t n hn => hexec t n (heq.2.1 σ t n hn)⟩

/-! ### Example: the loop of `countCert` -/

/-- `while (i < n) i = i + 1;` with `i = x₀`, `n = x₁`, unit weights. -/
def countSrc : MStmt :=
  .while 1 [.cmp .lt (.var 0) (.var 1)] (.assign 1 0 (.add (.var 0) (.lit 1)))

theorem countCert_validated : validate [] countCert countSrc = true := by decide

/-- `i = i + 2` is not the program of the certificate. -/
def countSrcWrong : MStmt :=
  .while 1 [.cmp .lt (.var 0) (.var 1)] (.assign 1 0 (.add (.var 0) (.lit 2)))

theorem countCert_not_validated : validate [] countCert countSrcWrong = false := by decide

/-- `if (x₂ > 0 && x₃ == x₂) x₂ = 0;`: a conjunction of three guards (`x₃ == x₂` as
    `x₃ ≤ x₂ ∧ x₃ ≥ x₂`), lowered to nested tests. -/
def andSrc : MStmt :=
  .ite 1 (.and (.cmp .gt (.var 2) (.lit 0)) (.and (.cmp .le (.var 3) (.var 2)) (.cmp .ge (.var 3) (.var 2))))
    (.assign 1 2 (.lit 0)) .skip

/-- The program of a certificate for `andSrc`: the else branch at each level, the equality
    as one node `iteEq` (its else branch once). -/
def andCmd : ACmd :=
  .ite 1 ⟨[0, 0, -1], 1⟩ noSB noSB
    (.iteEq 0 ⟨[0, 0, -1, 1], 0⟩ none (1, []) noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip) .skip

theorem andCmd_validated : validate [] andCmd andSrc = true := by decide

/-- The equality as two nested tests, its else branch copied: the same meaning
    (`lowerCond_and_toCmd`), but not the program that `lowerCond` emits. -/
def andCmdCopied : ACmd :=
  .ite 1 ⟨[0, 0, -1], 1⟩ noSB noSB
    (.ite 0 ⟨[0, 0, -1, 1], 0⟩ noSB noSB
      (.ite 0 ⟨[0, 0, 1, -1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip) .skip) .skip

theorem andCmdCopied_not_validated : validate [] andCmdCopied andSrc = false := by decide

/-- Without the test `x₃ ≥ x₂` (the program of `x₂ > 0 && x₃ <= x₂`): not validated. -/
def andCmdWrong : ACmd :=
  .ite 1 ⟨[0, 0, -1], 1⟩ noSB noSB
    (.ite 0 ⟨[0, 0, -1, 1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip) .skip

theorem andCmd_not_validated : validate [] andCmdWrong andSrc = false := by decide

/-- `if (x₂ < 1 || x₂ >= x₃) x₂ = 0;`: a disjunction of two guards, lowered to nested tests
    with the then branch at each level. -/
def orSrc : MStmt :=
  .ite 1 (.or (.cmp .lt (.var 2) (.lit 1)) (.cmp .ge (.var 2) (.var 3))) (.assign 1 2 (.lit 0)) .skip

/-- The program of a certificate for `orSrc`. -/
def orCmd : ACmd :=
  .ite 1 ⟨[0, 0, 1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩)
    (.ite 0 ⟨[0, 0, -1, 1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip)

theorem orCmd_validated : validate [] orCmd orSrc = true := by decide

/-- The nesting of a conjunction (`x₂ < 1 && x₂ >= x₃`): not validated. -/
def orCmdWrong : ACmd :=
  .ite 1 ⟨[0, 0, 1], 0⟩ noSB noSB
    (.ite 0 ⟨[0, 0, -1, 1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip) .skip

theorem orCmd_not_validated : validate [] orCmdWrong orSrc = false := by decide

/-- `if (x₂ > 0 && ⊤) x₂ = 0;`: a conjunction of which one part has no guard (a test the
    fragment does not model, such as `a != b`): the guard of the first part, then, if it
    holds, a choice of `choiceVar` and the test `choiceVar ≤ 0` (`lowerCond`). -/
def partSrc : MStmt :=
  .ite 1 (.and (.cmp .gt (.var 2) (.lit 0)) .other) (.assign 1 2 (.lit 0)) .skip

/-- The program of a certificate for `partSrc`. -/
def partCmd : ACmd :=
  .ite 1 ⟨[0, 0, -1], 1⟩ noSB noSB
    (.seq (.havoc 0 choiceVar) [] noSB noSB (.ite 0 ⟨[1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip))
    .skip

theorem partCmd_validated : validate [] partCmd partSrc = true := by decide

/-- The choice made before the first test: not validated (another program, although it has
    the same executions). -/
def partCmdWrong : ACmd :=
  .seq (.havoc 0 choiceVar) [] noSB noSB
    (.ite 1 ⟨[0, 0, -1], 1⟩ noSB noSB
      (.ite 0 ⟨[1], 0⟩ noSB noSB (.assign 1 2 ⟨[], 0⟩) .skip) .skip)

theorem partCmd_not_validated : validate [] partCmdWrong partSrc = false := by decide

/-! ### Example: a loop certified once per case of its entry -/

/-- `countCert` once per case of the entry, `x₂ ≤ 0` or not: a test of weight 0 between two
    copies of the loop with different annotations (here a consequence node around the
    second copy). Its normal form is that of the loop, so it is validated against
    `countSrc`. -/
def caseCmd : ACmd :=
  .ite 0 ⟨[0, 0, 1], 0⟩ noSB noSB countCert (.weaken [] [] noSB [] [] countCert)

theorem caseCmd_validated : validate [] caseCmd countSrc = true := by decide

/-- The same test with weight 1 is part of the program: not validated. -/
def caseCmdCostly : ACmd :=
  .ite 1 ⟨[0, 0, 1], 0⟩ noSB noSB countCert countCert

theorem caseCmd_costly_not_validated : validate [] caseCmdCostly countSrc = false := by decide

/-- The loop of `countSrc` certified as a loop with cases picked by `x₂ ≤ 0` (`whileP`): its
    body is a test of weight 0 between two copies of the body of `countSrc`, so it validates
    against it. Only the program matters here (annotations are not checked by `validate`). -/
def caseLoopOf (bF : ACmd) : ACmd :=
  .whileP 1 [[.le ⟨[1, -1], 1⟩]] [] [] 1 0 [] 0 [] [] [] (.split .leaf .leaf) noSB
    (.ite 0 ⟨[0, 0, 1], 0⟩ noSB noSB (.assign 1 0 ⟨[1], 1⟩) bF)

theorem caseLoop_validated :
    validate [] (caseLoopOf (.weaken [] [] noSB [] [] (.assign 1 0 ⟨[1], 1⟩))) countSrc = true := by
  decide

/-- A second body that is not the body of the source: not validated. -/
theorem caseLoop_not_validated : validate [] (caseLoopOf (.assign 1 0 ⟨[1], 2⟩)) countSrc = false := by
  decide

/-! ### Example: a call inlined in the certificate -/

/-- `CROSSCHECK_ASSUME(x₂ <= 10); x₃ = x₂;` (a trusted assumption, `MStmt.assume`). -/
def assumeSrc : MStmt := .seq (.assume [.cmp .le (.var 2) (.lit 10)]) (.assign 1 3 (.var 2))

/-- The program of a certificate that assumes `x₂ ≤ k`. -/
def assumeCmd (k : ℤ) : ACmd :=
  .seq (.assume 0 [⟨[0, 0, 1], -k⟩]) [] noSB noSB (.assign 1 3 ⟨[0, 0, 1], 0⟩)

theorem assumeCmd_validated : validate [] (assumeCmd 10) assumeSrc = true := by decide

/-- A certificate that assumes more than its source, or where the source assumes nothing: not
    validated. -/
theorem assumeCmd_stronger : validate [] (assumeCmd 9) assumeSrc = false := by decide
theorem assumeCmd_unstated : validate [] (assumeCmd 10) (.assign 1 3 (.var 2)) = false := by decide

/-- An assumption that is not a conjunction of affine comparisons has no meaning in mini-C. -/
theorem assume_other : lower (.assume [.other]) = none := by decide

/-- The facts of `divFacts` for `sdiv` are true of the quotient that C computes in a signed type,
    which rounds towards zero (`Int.tdiv`). -/
theorem tdiv_facts {y c : ℤ} (hc : 1 ≤ c) :
    (0 ≤ y → c * y.tdiv c ≤ y ∧ y ≤ c * y.tdiv c + (c - 1)) ∧
    (y < 0 → y.tdiv c ≤ 0 ∧ y ≤ c * y.tdiv c ∧ c * y.tdiv c ≤ y + (c - 1)) := by
  constructor
  · intro hy
    rw [Int.tdiv_eq_ediv_of_nonneg hy]
    have h1 := Int.emod_nonneg y (show c ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos y (show 0 < c by omega)
    have h3 := Int.emod_add_mul_ediv y c
    constructor <;> linarith
  · intro hy
    have h0 : y.tdiv c = -((-y) / c) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -y by omega), Int.neg_tdiv, neg_neg]
    have h1 := Int.emod_nonneg (-y) (show c ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (-y) (show 0 < c by omega)
    have h3 := Int.emod_add_mul_ediv (-y) c
    have h4 := Int.ediv_nonneg (show 0 ≤ -y by omega) (show 0 ≤ c by omega)
    rw [h0, mul_neg]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- The same for `srem` and the remainder (`Int.tmod`), whose sign is that of `y`. -/
theorem tmod_facts {y c : ℤ} (hc : 1 ≤ c) :
    (0 ≤ y → 0 ≤ y.tmod c ∧ y.tmod c ≤ c - 1 ∧ y.tmod c ≤ y) ∧
    (y < 0 → y.tmod c ≤ 0 ∧ 1 - c ≤ y.tmod c ∧ y ≤ y.tmod c) := by
  have h := Int.tmod_add_mul_tdiv y c
  obtain ⟨hp, hn⟩ := tdiv_facts (y := y) hc
  constructor
  · intro hy
    obtain ⟨h1, h2⟩ := hp hy
    have h3 : 0 ≤ y.tdiv c := by
      rw [Int.tdiv_eq_ediv_of_nonneg hy]; exact Int.ediv_nonneg hy (by omega)
    have h4 : 0 ≤ c * y.tdiv c := mul_nonneg (by omega) h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro hy
    obtain ⟨h1, h2, h3⟩ := hn hy
    have h4 : c * y.tdiv c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h1
    refine ⟨by linarith, by linarith, by linarith⟩

/-- `x₃ = x₂ / 2` for a negative `x₂` is at most 0, and not below `x₂`; the operation `div`, of an
    unsigned computation or a shift, says nothing there. -/
theorem sdiv_facts_used :
    (divFacts .sdiv 3 ⟨unit 2, 0⟩ 2).2 = [⟨[0, 0, 0, 1], 0⟩, ⟨[0, 0, 1, -2], 0⟩, ⟨[0, 0, -1, 2], -1⟩] ∧
    (divFacts .div 3 ⟨unit 2, 0⟩ 2).2 = [] := by decide

/-- The body of function 0 of a certificate file: `x₂ = 0`, then a statement that costs. -/
def calleeBody : ACmd := .seq (.assign 1 2 ⟨[], 0⟩) [] noSB noSB (.havoc 1 costVar)

/-- `f(); x₃ = 1;` with `f` the function 0. -/
def callSrc : MStmt := .seq (.call 0 []) (.assign 1 3 (.lit 1))

/-- A certificate of `callSrc` that certifies the callee again in its calling context: its
    body, then `x₃ = 1`. -/
def inlinedCmd : ACmd :=
  .seq (.weaken [] [] noSB [] [] calleeBody) [] noSB noSB (.assign 1 3 ⟨[], 1⟩)

theorem inlinedCmd_validated : validate [some calleeBody] inlinedCmd callSrc = true := by decide

/-- Without the body of the callee (a contract, or no such function): not validated. -/
theorem inlinedCmd_needs_body : validate [none] inlinedCmd callSrc = false := by decide

/-- A body inlined that is not the callee's: not validated. -/
theorem inlinedCmd_other_body :
    validate [some (.seq (.assign 1 2 ⟨[], 1⟩) [] noSB noSB (.havoc 1 costVar))] inlinedCmd
      callSrc = false := by decide

end ImperativeOptimization.MiniC
