/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.PotChecker

/-!
# Recursive functions in certificates with potentials

A function `f` may call itself. Its certificate is checked by `checkPotR (some (f, rk))`: at a
call of `f`, the checker proves that the rank `rk` (an affine expression of the logical variables,
the values of the parameters) is at least `1` and falls by at least `1` at the arguments. The
function then meets its own summary, by induction on the rank (`recPot_sound`).

The summary also says which variables the function may modify. `pcmd_frame`: an execution of a
certificate's program modifies only `PCmd.writes`, given the callees' frames for executions that
cost less; with every call of `f` costing at least `1` (`PCmd.recOk`), `recFrame` proves the frame
of `f` by induction on the cost.
-/

namespace ImperativeOptimization.Checker

/-- An execution of a certificate's program, costing at most `N`, modifies only the variables of
    `writes`, given the frames of the callees for executions that cost less than `N` (for `f`) or
    any (for the others). -/
theorem pcmd_frame {Φ : ℕ → Cmd ℕ Env} {Γ : List (Option FunCert)} {f N : ℕ}
    (hcall : ∀ g G, Γ[g]? = some (some G) → ∀ s t m, (g = f → m < N) → Exec Φ (Φ g) s t m →
      ∀ x, x ∉ G.mods → t x = s x) :
    ∀ (c : PCmd), c.recOk Γ f = true → ∀ s t k, k ≤ N → Exec Φ c.toCmd s t k →
      ∀ x, x ∉ c.writes Γ → t x = s x := by
  intro c
  induction c with
  | skip _ =>
    intro _ s t k _ he x _
    cases he; rfl
  | assign w y a _ =>
    intro _ s t k _ he x hx
    cases he with
    | atom h =>
      subst h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | havoc w y _ =>
    intro _ s t k _ he x hx
    cases he with
    | atom h =>
      obtain ⟨v, rfl⟩ := h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | havocC w y cs _ =>
    intro _ s t k _ he x hx
    cases he with
    | atom h =>
      obtain ⟨v, rfl, _⟩ := h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | assume w cs _ =>
    intro _ s t k _ he x _
    cases he with
    | atom h => rw [h.1]
  | seq c₁ _ _ c₂ ih₁ ih₂ =>
    intro hok s t k hk he x hx
    simp only [PCmd.recOk, Bool.and_eq_true] at hok
    simp only [PCmd.writes, List.mem_append, not_or] at hx
    cases he with
    | seq e₁ e₂ =>
      rw [ih₂ hok.2 _ _ _ (by omega) e₂ x hx.2, ih₁ hok.1 _ _ _ (by omega) e₁ x hx.1]
  | ite w g _ _ _ _ c₁ c₂ ih₁ ih₂ =>
    intro hok s t k hk he x hx
    simp only [PCmd.recOk, Bool.and_eq_true] at hok
    simp only [PCmd.writes, List.mem_append, not_or] at hx
    cases he with
    | iteTrue _ e => exact ih₁ hok.1 _ _ _ (by omega) e x hx.1
    | iteFalse _ e => exact ih₂ hok.2 _ _ _ (by omega) e x hx.2
  | «while» w g _ _ _ body ih =>
    intro hok s t k hk he x hx
    simp only [PCmd.recOk] at hok
    simp only [PCmd.writes] at hx
    simp only [PCmd.toCmd] at he
    generalize hcw : Cmd.while w (fun s => decide (g.eval s ≤ 0)) body.toCmd = cw at he
    induction he with
    | whileFalse _ => rfl
    | whileTrue _ e₁ _ _ ih₂ =>
      cases hcw
      rw [ih₂ (by omega) rfl, ih hok _ _ _ (by omega) e₁ x hx]
    | _ => cases hcw
  | whileAnd w gs _ _ _ body ih =>
    intro hok s t k hk he x hx
    simp only [PCmd.recOk] at hok
    simp only [PCmd.writes] at hx
    simp only [PCmd.toCmd] at he
    generalize hcw : Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd = cw at he
    induction he with
    | whileFalse _ => rfl
    | whileTrue _ e₁ _ _ ih₂ =>
      cases hcw
      rw [ih₂ (by omega) rfl, ih hok _ _ _ (by omega) e₁ x hx]
    | _ => cases hcw
  | iteEq w g _ _ _ _ _ _ c₁ c₂ ih₁ ih₂ =>
    intro hok s t k hk he x hx
    simp only [PCmd.recOk, Bool.and_eq_true] at hok
    simp only [PCmd.writes, List.mem_append, not_or] at hx
    cases he with
    | iteTrue _ e =>
      cases e with
      | iteTrue _ e' => exact ih₁ hok.1 _ _ _ (by omega) e' x hx.1
      | iteFalse _ e' => exact ih₂ hok.2 _ _ _ (by omega) e' x hx.2
    | iteFalse _ e => exact ih₂ hok.2 _ _ _ (by omega) e x hx.2
  | call w g _ _ _ =>
    intro hok s t k hk he x hx
    simp only [PCmd.recOk, Bool.and_eq_true] at hok
    obtain ⟨hl, hw⟩ := hok
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hw
    split at hl
    · next G hG =>
      simp only [PCmd.writes, hG] at hx
      cases he with
      | call e =>
        refine hcall g G hG _ _ _ (fun hgf => ?_) e x hx
        rcases hw with hw | hw
        · exact absurd hgf hw
        · omega
    · simp at hl
  | dead _ c ih =>
    intro hok s t k hk he x hx
    exact ih hok s t k hk he x hx
  | weaken _ _ _ _ _ _ _ _ c ih =>
    intro hok s t k hk he x hx
    exact ih hok s t k hk he x hx

/-- **The frame of a recursive function.** If every call of `f` in its body costs at least `1`,
    the body writes only variables of `F.mods`, and the other callees keep their frames, then
    every execution of `f` modifies only `F.mods` (by induction on the cost). -/
theorem recFrame {Φ : ℕ → Cmd ℕ Env} {Γ : List (Option FunCert)} {f : ℕ} {F : FunCert}
    (hF : Γ[f]? = some (some F)) {c : PCmd} (hΦ : Φ f = c.toCmd) (hok : c.recOk Γ f = true)
    (hw : ∀ x ∈ c.writes Γ, x ∈ F.mods)
    (hother : ∀ g G, g ≠ f → Γ[g]? = some (some G) → ∀ s t m, Exec Φ (Φ g) s t m →
      ∀ x, x ∉ G.mods → t x = s x) :
    ∀ n s t, Exec Φ (Φ f) s t n → ∀ x, x ∉ F.mods → t x = s x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t he x hx
    rw [hΦ] at he
    refine pcmd_frame (N := n) (fun g G hG s' t' m hm e y hy => ?_) c hok s t n le_rfl he x
      (fun h => hx (hw x h))
    by_cases hgf : g = f
    · subst hgf
      rw [hF] at hG
      cases hG
      exact ih m (hm rfl) s' t' e y hy
    · exact hother g G hgf hG s' t' m e y hy

/-- **Soundness of a recursive function's certificate.** The certificate of `f`'s body is
    checked with its own summary `F` for its calls of `f`, each lowering the rank `rk` (over the
    logical variables only); the potential at the entry is at most `F`'s bound, the postcondition
    gives `F`'s, the body writes only `F`'s variables and its calls of `f` cost at least `1`; the
    other callees meet their summaries and keep their frames. Then `f` meets its summary. -/
theorem recPot_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} {f : ℕ} {F : FunCert}
    (hF : Γ[f]? = some (some F)) {c : PCmd} (hΦ : Φ f = c.toCmd) {rk : Lin} (hsv : rk.sv = [])
    (hother : ∀ g G, g ≠ f → Γ[g]? = some (some G) → FunSpec Φ g G ∧
      ∀ s t m, Exec Φ (Φ g) s t m → ∀ x, x ∉ G.mods → t x = s x)
    (hok : c.recOk Γ f = true) (hw : ∀ x ∈ c.writes Γ, x ∈ F.mods)
    {A B : QPot} {Q : List Lin} (hc : checkPotR (some (f, rk)) Γ F.pre A c Q B = true)
    (hbound : ∀ ρ s, holds F.pre ρ s → qVal A ρ s ≤ F.bound.eval ρ)
    (hpost : ∀ ρ t, holds Q ρ t → holds F.post ρ t) :
    FunSpec Φ f F := by
  have hfr := recFrame hF hΦ hok hw (fun g G hgf hG => (hother g G hgf hG).2)
  refine ⟨?_, fun ρ s t n _ he x hx => hfr n s t he x hx⟩
  -- the valid triple at every valuation, by induction on the rank
  suffices H : ∀ n ρ, (rankVal rk ρ).toNat = n →
      Valid Φ (holds F.pre ρ) (Φ f) (F.bound.eval ρ) (holds F.post ρ) from
    fun ρ => H _ ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ hn
    have hcalls : CallsOk Φ Γ (some (f, rk)) ρ := by
      intro g G hG ρ' s hr
      by_cases hgf : g = f
      · subst hgf
        rw [hF] at hG
        cases hG
        obtain ⟨h1, h2⟩ := hr rk rfl
        rw [hsv] at h2
        simp only [dot, zero_add] at h2
        exact ⟨ih _ (by omega) ρ' rfl, fun s t m _ he x hx => hfr m s t he x hx⟩
      · obtain ⟨hV, hG'⟩ := (hother g G hgf hG).1
        exact ⟨hV ρ', fun s t m hs he x hx => hG' ρ' s t m hs he x hx⟩
    have hv := checkPotR_sound Φ (some (f, rk)) c F.pre A Q B hc ρ hcalls
    rw [← hΦ] at hv
    intro s hs
    refine ⟨fun m hm => le_trans ((hv s hs).1 m hm) (hbound ρ s hs), fun t m he => ?_⟩
    exact hpost ρ t ((hv s hs).2 t m he).1

end ImperativeOptimization.Checker
