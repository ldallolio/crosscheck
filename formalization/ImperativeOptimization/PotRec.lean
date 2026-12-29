/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.PotValidate

/-!
# Recursive functions in certificates with potentials

Functions may call themselves and each other. A recursive group is a list of functions, each
with a rank: an affine expression of its logical variables (the values of its parameters). The
certificate of each function of the group is checked by `checkPotR (some (grp, rk))`, `rk` its
own rank: at a call of a function of the group, the checker proves that the caller's rank is at
least `1` and that the callee's rank at the arguments is below it. Every function of the group
then meets its summary, by induction on the rank (`recGroup_sound`). The functions outside the
group are assumed to meet their summaries, as in `checkPot_sound`.

The summary also says which variables a function may modify. `checkPotR_frame`: an execution of
a certificate's program from its precondition modifies only `PCmd.writes`, given the callees'
summaries where the checker has proved their preconditions.
-/

namespace ImperativeOptimization.Checker

/-- The summary of a callee at the call: its precondition holds at the arguments, and, when the
    callee is in the caller's recursive group, its rank there is below the caller's. -/
theorem call_at {self : Option RecCtx}
    {P : List Lin} {f : ℕ} {F : FunCert} {inst : List PExp} {preCerts : List (ℕ × List ℕ)}
    (hpre : entailsAll P (F.pre.map (fun e => e.inst inst) ++ rankGoals self f inst) preCerts = true)
    {ρ s : Env} (hs : holds P ρ s) :
    holds F.pre (instEnv inst s) s ∧
      ∀ grp cur rk, self = some (grp, cur) → grp.lookup f = some rk →
        1 ≤ rankVal cur ρ ∧ dot rk.sv s + rankVal rk (instEnv inst s) + 1 ≤ rankVal cur ρ := by
  have hgoals := entailsAll_sound hpre hs
  refine ⟨fun e he => ?_, fun grp cur rk hself hlook => ?_⟩
  · have := hgoals (e.inst inst) (List.mem_append_left _ (List.mem_map_of_mem he))
    rwa [Lin.inst_eval] at this
  · have hg : rankGoals self f inst = [rankPos cur, rankDec rk cur inst] := by
      subst hself; simp [rankGoals, hlook]
    have h1 := hgoals (rankPos cur) (List.mem_append_right _ (by rw [hg]; simp))
    have h2 := hgoals (rankDec rk cur inst) (List.mem_append_right _ (by rw [hg]; simp))
    rw [rankPos_eval] at h1
    rw [rankDec_eval] at h2
    constructor <;> omega

/-- **The frame of a checked program.** An execution from the precondition modifies only the
    variables of `writes` (for a call: the callee's declared ones). -/
theorem checkPotR_frame (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    (self : Option RecCtx) (c : PCmd) :
    ∀ (P : List Lin) (A : QPot) (Q : List Lin) (B : QPot),
      checkPotR ACtx.empty self Γ P A c Q B = true →
      ∀ ρ, CallsOk Φ Γ self ρ → ∀ s t n, holds P ρ s → Exec Φ c.toCmd s t n →
        ∀ x, x ∉ c.writes Γ → t x = s x := by
  induction c with
  | skip _ =>
    intro _ _ _ _ _ _ _ s t n _ he x _
    cases he; rfl
  | frame xs Q₀ A₀ B₀ K cert c ih =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨_, hc⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    cases he with
    | frame e =>
      by_cases hm : x ∈ xs
      · exact restore_mem _ _ hm
      · rw [restore_not_mem _ _ hm]
        exact ih P A₀ Q₀ B₀ hc ρ hΓ s _ n hs e x
          (fun hw => hx (List.mem_filter.2 ⟨hw, by simp [hm]⟩))
  | assign w y a _ =>
    intro _ _ _ _ _ _ _ s t n _ he x hx
    cases he with
    | atom h =>
      subst h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | havoc w y _ =>
    intro _ _ _ _ _ _ _ s t n _ he x hx
    cases he with
    | atom h =>
      obtain ⟨v, rfl⟩ := h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | havocC w y cs _ =>
    intro _ _ _ _ _ _ _ s t n _ he x hx
    cases he with
    | atom h =>
      obtain ⟨v, rfl, _⟩ := h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | assume w cs _ =>
    intro _ _ _ _ _ _ _ s t n _ he x _
    cases he with
    | atom h => rw [h.1]
  | read w y arr e _ =>
    intro _ _ _ _ _ _ _ s t n _ he x hx
    cases he with
    | atom h =>
      subst h
      simp only [PCmd.writes, List.mem_singleton] at hx
      exact Function.update_of_ne hx _ _
  | arrFact _ _ _ _ _ =>
    intro _ _ _ _ _ _ _ s t n _ he x _
    cases he; rfl
  | quotFact _ _ =>
    intro _ _ _ _ _ _ _ s t n _ he x _
    cases he; rfl
  | seq c₁ mid midPot c₂ ih₁ ih₂ =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true] at h
    simp only [PCmd.writes, List.mem_append, not_or] at hx
    cases he with
    | seq e₁ e₂ =>
      have hmid := ((checkPotR_sound Φ self c₁ P A mid midPot h.1 ρ hΓ) s hs).2 _ _ e₁
      rw [ih₂ _ _ _ _ h.2 ρ hΓ _ _ _ hmid.1 e₂ x hx.2, ih₁ _ _ _ _ h.1 ρ hΓ _ _ _ hs e₁ x hx.1]
  | ite w g A₁ A₂ _ _ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_, h₁⟩, h₂⟩, _⟩, _⟩ := h
    simp only [PCmd.writes, List.mem_append, not_or] at hx
    cases he with
    | iteTrue hb e =>
      simp only [decide_eq_true_eq] at hb
      exact ih₁ _ _ _ _ h₁ ρ hΓ _ _ _
        ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval]; exact hb, hs⟩) e x hx.1
    | iteFalse hb e =>
      simp only [decide_eq_false_iff_not, not_le] at hb
      exact ih₂ _ _ _ _ h₂ ρ hΓ _ _ _
        ((holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.negLin_eval]; omega, hs⟩) e x hx.2
  | «while» w g Ab _ _ body ih =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, _⟩, hb⟩, _⟩, _⟩ := h
    simp only [PCmd.writes] at hx
    simp only [PCmd.toCmd] at he
    generalize hcw : Cmd.while w (fun s => decide (g.eval s ≤ 0)) body.toCmd = cw at he
    induction he with
    | whileFalse _ => rfl
    | whileTrue hg e₁ _ _ ih₂ =>
      cases hcw
      simp only [decide_eq_true_eq] at hg
      have hpre : holds (g.toLin :: P) ρ _ :=
        (holds_cons_iff _ _ _ _).mpr ⟨by rw [PExp.toLin_eval]; exact hg, hs⟩
      have hinv := ((checkPotR_sound Φ self body _ _ P A hb ρ hΓ) _ hpre).2 _ _ e₁
      rw [ih₂ hinv.1 rfl, ih _ _ _ _ hb ρ hΓ _ _ _ hpre e₁ x hx]
    | _ => cases hcw
  | whileAnd w gs Ab _ _ body ih =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, _⟩, hb⟩, _⟩, _⟩ := h
    simp only [PCmd.writes] at hx
    simp only [PCmd.toCmd] at he
    generalize hcw : Cmd.while w (fun s => gs.all (fun e => decide (e.eval s ≤ 0))) body.toCmd = cw at he
    induction he with
    | whileFalse _ => rfl
    | @whileTrue _ _ _ s₀ _ _ _ _ hg e₁ _ _ ih₂ =>
      cases hcw
      have hpre : holds (gs.map PExp.toLin ++ P) ρ s₀ := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp he
          simp only [List.all_eq_true, decide_eq_true_eq] at hg
          rw [PExp.toLin_eval]; exact hg g hg'
        · exact hs e he
      have hinv := ((checkPotR_sound Φ self body _ _ P A hb ρ hΓ) _ hpre).2 _ _ e₁
      rw [ih₂ hinv.1 rfl, ih _ _ _ _ hb ρ hΓ _ _ _ hpre e₁ x hx]
    | _ => cases hcw
  | iteEq w g sgn sgnCert A₁ A₂ _ _ c₁ c₂ ih₁ ih₂ =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨_, hsg⟩, h₁⟩, h₂⟩, _⟩, _⟩ := h
    simp only [PCmd.writes, List.mem_append, not_or] at hx
    cases he with
    | iteTrue hb e =>
      simp only [decide_eq_true_eq] at hb
      cases e with
      | iteTrue hb' e' =>
        simp only [decide_eq_true_eq] at hb'
        refine ih₁ _ _ _ _ h₁ ρ hΓ _ _ _ ?_ e' x hx.1
        rw [holds_cons, holds_cons, nonnegLin_eval, PExp.toLin_eval]
        exact ⟨by linarith, hb, hs⟩
      | iteFalse hb' e' =>
        simp only [decide_eq_false_iff_not] at hb'
        exact ih₂ _ _ _ _ h₂ ρ hΓ _ _ _ (holds_eqElse hsg hs (by omega)) e' x hx.2
    | iteFalse hb e =>
      simp only [decide_eq_false_iff_not] at hb
      exact ih₂ _ _ _ _ h₂ ρ hΓ _ _ _ (holds_eqElse hsg hs (by omega)) e x hx.2
  | call w f inst preCerts cert =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR] at h
    split at h
    · next F hF =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpre⟩, _⟩, _⟩, _⟩ := h
      obtain ⟨pre_at, hrank⟩ := call_at hpre hs
      simp only [PCmd.writes, hF] at hx
      cases he with
      | call e => exact (hΓ f F hF (instEnv (instX F inst) s) s hrank).2 s t _ pre_at e x hx
    · simp at h
  | dead cert c _ =>
    intro P A Q B h ρ _ s t n hs _ x _
    simp only [checkPotR] at h
    have := entails1_sound h hs
    simp [Lin.eval, dot] at this
  | weaken P' A' Q' B' certsP certA certsQ certB c ih =>
    intro P A Q B h ρ hΓ s t n hs he x hx
    simp only [checkPotR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hP, _⟩, hc⟩, _⟩, _⟩ := h
    exact ih _ _ _ _ hc ρ hΓ s t n (entailsAll_sound hP hs) he x hx

/-- One function of a recursive group with its certificate: its summary `F`, its body `c`
    checked with the group's ranks from the potential `A` to the postcondition `Q`, the potential
    at most `F`'s bound, `Q` giving `F`'s postcondition, the body writing only `F`'s variables. -/
structure RecMember (Φ : ℕ → Cmd ℕ Env) (Γ : List (Option FunCert)) (grp : List (ℕ × Lin))
    (f : ℕ) (rk : Lin) : Prop where
  cert : ∃ F c A Q B, Γ[f]? = some (some F) ∧ Φ f = c.toCmd ∧
    checkPotR ACtx.empty (some (grp, rk)) Γ F.pre A c Q B = true ∧
    (∀ ρ s, holds F.pre ρ s → qVal A ρ s ≤ F.cost ρ) ∧
    (∀ ρ t, holds Q ρ t → holds F.post ρ t) ∧ (∀ x ∈ c.writes Γ, x ∈ F.mods)

/-- **Soundness of a recursive group.** Every function of the group (each with a rank over its
    logical variables only) has a certificate checked with the group's ranks; the functions of
    `Γ` outside the group meet their summaries. Then every function of the group meets its
    summary. -/
theorem recGroup_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} {grp : List (ℕ × Lin)}
    (hsv : ∀ f rk, grp.lookup f = some rk → rk.sv = [])
    (hmem : ∀ f rk, grp.lookup f = some rk → RecMember Φ Γ grp f rk)
    (hother : ∀ g G, grp.lookup g = none → Γ[g]? = some (some G) → FunSpec Φ g G) :
    ∀ f rk F, grp.lookup f = some rk → Γ[f]? = some (some F) → FunSpec Φ f F := by
  -- every function of the group at every valuation, by induction on its rank
  suffices H : ∀ n f rk F ρ, grp.lookup f = some rk → Γ[f]? = some (some F) →
      (rankVal rk ρ).toNat = n → FunSpecAt Φ f F ρ by
    intro f rk F hl hF
    exact ⟨fun ρ => (H _ f rk F ρ hl hF rfl).1,
      fun ρ s t n hs he x hx => (H _ f rk F ρ hl hF rfl).2 s t n hs he x hx⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f rk F ρ hl hF hn
    obtain ⟨F', c, A, Q, B, hF', hΦ, hc, hbound, hpost, hw⟩ := (hmem f rk hl).cert
    rw [hF] at hF'
    cases hF'
    have hcalls : CallsOk Φ Γ (some (grp, rk)) ρ := by
      intro g G hG ρ' s hr
      cases hg : grp.lookup g with
      | none =>
        obtain ⟨hV, hfr⟩ := hother g G hg hG
        exact ⟨hV ρ', fun s t m hs he x hx => hfr ρ' s t m hs he x hx⟩
      | some rkg =>
        obtain ⟨h1, h2⟩ := hr grp rk rkg rfl hg
        rw [hsv g rkg hg] at h2
        simp only [dot, zero_add] at h2
        exact ih _ (by omega) g rkg G ρ' hg hG rfl
    have hv := checkPotR_sound Φ (some (grp, rk)) c F.pre A Q B hc ρ hcalls
    have hfr := checkPotR_frame Φ (some (grp, rk)) c F.pre A Q B hc ρ hcalls
    rw [← hΦ] at hv hfr
    refine ⟨fun s hs => ⟨fun m hm => le_trans ((hv s hs).1 m hm) (hbound ρ s hs),
      fun t m he => hpost ρ t ((hv s hs).2 t m he).1⟩, fun s t m hs he x hx => ?_⟩
    exact hfr s t m hs he x (fun h => hx (hw x h))

theorem lvUnit_eval (j : ℕ) (ρ s : Env) : (⟨[], unit j, 0⟩ : Lin).eval ρ s = ρ j := by
  simp [Lin.eval, dot_unit, dot]

theorem tsVal_coT (co : List ℕ) (j : ℕ) (ρ s : Env) :
    tsVal (coT co j) ρ s = dotN co (fun i => ρ (i + j)) := by
  induction co generalizing j with
  | nil => simp [coT, tsVal, dotN]
  | cons a co ih =>
    rw [coT, tsVal_cons, ih (j + 1)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, facVal_one, lvUnit_eval,
      dotN, Nat.zero_add]
    congr 2
    funext i
    congr 1
    omega

theorem tsVal_q (q : List (ℕ × ℕ × ℕ)) (ρ s : Env) :
    tsVal (q.map (fun t => (t.1, [[⟨[], unit t.2.1, 0⟩], [⟨[], unit t.2.2, 0⟩]]))) ρ s = dotQ q ρ := by
  induction q with
  | nil => simp [tsVal, dotQ]
  | cons t q ih =>
    obtain ⟨a, i, j⟩ := t
    rw [List.map_cons, tsVal_cons, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, facVal_one, lvUnit_eval,
      dotQ, Nat.mul_assoc]

/-- The potential of a symbolic bound has the bound's value. -/
theorem qVal_sbPot (b : SB) (ρ s : Env) : qVal (sbPot b) ρ s = b.eval ρ := by
  have h1 := tsVal_coT b.co 0 ρ s
  simp only [Nat.add_zero] at h1
  have hn : lgVal ([] : List LgTerm) ρ s = 0 := by simp [lgVal]
  simp only [qVal, sbPot, potVal, posSum, exVal, SB.eval, tsVal_append, h1, tsVal_q, hn]
  simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.add_assoc]

/-- The potential of a summary's bound has the summary's cost. -/
theorem qVal_funPot (F : FunCert) (ρ s : Env) : qVal (funPot F) ρ s = F.cost ρ := by
  have h := qVal_sbPot F.bound ρ s
  have hl : lgVal (F.lgb.map (fun t => (⟨t.1, ⟨[], unit t.2, 0⟩, Lin.const 1, 2⟩ : LgTerm))) ρ s =
      (F.lgb.map (fun t => t.1 * Nat.log 2 (ρ t.2).toNat)).sum := by
    simp [lgVal, lgOf, Lin.eval, Lin.const, dot, dot_unit, Function.comp_def]
  simp only [qVal, funPot] at h ⊢
  have hn : lgVal (sbPot F.bound).lg ρ s = 0 := by simp [sbPot, lgVal]
  rw [hl, FunCert.cost]
  omega

theorem grp_lookup_mem {l : List (ℕ × Lin)} {a : ℕ} {b : Lin} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : a = k
    · subst hk; simp [List.lookup] at h; subst h; simp
    · have : (a == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **Soundness of the check of a recursive group** (`recGroupOk`): every function of the
    group meets its summary, given that its body (`Φ`) is the program of its certificate and that
    the functions outside the group meet theirs. -/
theorem recGroupOk_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)} {grp : List (ℕ × Lin)}
    {rcs : List RecCert} (h : recGroupOk Γ grp rcs = true)
    (hΦ : ∀ rc ∈ rcs, Φ rc.idx = rc.body.toCmd)
    (hother : ∀ g G, grp.lookup g = none → Γ[g]? = some (some G) → FunSpec Φ g G) :
    ∀ f rk F, grp.lookup f = some rk → Γ[f]? = some (some F) → FunSpec Φ f F := by
  simp only [recGroupOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hok, hall⟩ := h
  -- the certificate of each function of the group
  have hrc : ∀ f rk, grp.lookup f = some rk → ∃ rc ∈ rcs, rc.idx = f ∧ rc.rank = rk := by
    intro f rk hl
    obtain ⟨rc, hrc, hidx⟩ := hall (f, rk) (grp_lookup_mem hl)
    have := hok rc hrc
    simp only [recCertOk] at this
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      refine ⟨rc, hrc, hidx, ?_⟩
      have h3 := this.2
      rw [hidx, hl] at h3
      exact (Option.some.inj h3).symm
    · simp at this
  refine recGroup_sound Φ (fun f rk hl => ?_) (fun f rk hl => ?_) hother
  · obtain ⟨rc, hrcm, rfl, rfl⟩ := hrc f rk hl
    have := hok rc hrcm
    simp only [recCertOk] at this
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.2
    · simp at this
  · obtain ⟨rc, hrcm, rfl, rfl⟩ := hrc f rk hl
    have := hok rc hrcm
    simp only [recCertOk] at this
    split at this
    · next F hF =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      obtain ⟨⟨⟨⟨⟨hc, hb⟩, hp⟩, hw⟩, _⟩, _⟩ := this
      refine ⟨⟨F, rc.body, rc.pot, rc.post, rc.potAfter, hF, hΦ rc hrcm, hc,
        fun ρ s hs => ?_, fun ρ t ht => entailsAll_sound hp ht, fun x hx => hw x hx⟩⟩
      have := qLe_sound hb hs
      rw [qVal_funPot] at this
      omega
    · simp at this


/-! ### Example: a function that calls itself

`void down(int n) { if (n <= 0) return; down(n - 1); }`, its certificate written by the
generator (`clang-plugin`, options `symbolic`, `minic`, `pot-certificates`): variable 2 is `n`,
the rank is `n` (logical variable 0, its value at the entry), the bound `3 + 4·max(0, n)`. -/

/-- The program of `down`, as the generator writes it. -/
def recDownBody : PCmd :=
  (.weaken [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨3, [⟨[0, 0, 4], [], 0⟩]⟩, [], [], []⟩ [] ⟨⟨0, []⟩, [], [], []⟩
    [(1, [1, 0]), (1, [0, 1])] (qc (.split ⟨[0, 0, 4], [], 0⟩ (.leaf 1 0 [(1, [4])]) (.leaf 1 0 [(1, [3])])))
    [] (qc (.leaf 1 0 []))
    (.ite 2 ⟨[0, 0, 1], 0⟩ ⟨⟨1, []⟩, [], [], []⟩ ⟨⟨5, [⟨[0, 0, 4], [], -4⟩]⟩, [], [], []⟩
      (qc (.fix ⟨[0, 0, 4], [], 0⟩ false 1 0 [(4, [0])] (.leaf 1 0 [(1, [4])]))) (qc (.fix ⟨[0, 0, 4], [], -4⟩ true 1 0 [(4, [0])] (.fix ⟨[0, 0, 4], [], 0⟩ true 1 0 [(1, [3]), (4, [])] (.leaf 1 0 [(1, [6])]))))
      (.weaken [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨1, []⟩, [], [], []⟩ [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨0, []⟩, [], [], []⟩
        [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (qc (.leaf 1 0 []))
        [] (qc (.leaf 1 0 []))
        (.havoc 1 1 (qc (.leaf 1 0 []))))
      (.weaken [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨5, [⟨[0, 0, 4], [], -4⟩]⟩, [], [], []⟩ [] ⟨⟨0, []⟩, [], [], []⟩
        [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (qc (.fix ⟨[0, 0, 4], [], -4⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [5])])))
        [] (qc (.leaf 1 0 []))
        (.seq
          (.seq
            (.skip (qc (.fix ⟨[0, 0, 4], [], -4⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [5])]))))
            [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨5, [⟨[0, 0, 4], [], -4⟩]⟩, [], [], []⟩
            (.seq
              (.seq
                (.seq
                  (.skip (qc (.fix ⟨[0, 0, 4], [], -4⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [5])]))))
                  [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨5, [⟨[0, 0, 4], [], -4⟩]⟩, [], [], []⟩
                  (.weaken [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩] ⟨⟨5, [⟨[0, 0, 4], [], -4⟩]⟩, [], [], []⟩ [⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 1⟩, ⟨[0, 0, -1], [1], -1⟩] ⟨⟨5, [⟨[0, 0, 4], [], 0⟩]⟩, [], [], []⟩
                    [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (qc (.fix ⟨[0, 0, 4], [], -4⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [5])])))
                    [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] (qc (.fix ⟨[0, 0, 4], [], 0⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [5])])))
                    (.assign 0 2 ⟨[0, 0, 1], -1⟩ (qc (.fix ⟨[0, 0, 4], [], -4⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [5])]))))))
                [⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 1], [-1], 1⟩, ⟨[0, 0, -1], [1], -1⟩] ⟨⟨5, [⟨[0, 0, 4], [], 0⟩]⟩, [], [], []⟩
                (.call 0 0 [⟨[0, 0, 1], 0⟩] [(1, [0, 0, 0]), (1, [0, 0, 0]), (1, [1, 1, 0]), (1, [0, 1, 0])] (qc (.fix ⟨[0, 0, 1], [], 0⟩ true 1 0 [(1, [0])] (.fix ⟨[0, 0, 4], [], 0⟩ true 1 0 [(4, [0])] (.leaf 1 0 [(1, [6])]))))))
              [] ⟨⟨2, []⟩, [], [], []⟩
              (.weaken [] ⟨⟨2, []⟩, [], [], []⟩ [] ⟨⟨2, []⟩, [], [], []⟩
                [] (qc (.leaf 1 0 []))
                [] (qc (.leaf 1 0 []))
                (.havoc 0 2 (qc (.leaf 1 0 []))))))
          [] ⟨⟨2, []⟩, [], [], []⟩
          (.havoc 2 1 (qc (.leaf 1 0 [])))))))

/-- Its summary: precondition, bound, the variables it may change. -/
def recDownF : FunCert := ⟨[⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩], ⟨3, [4], []⟩, [], [1, 2], none, [], []⟩

/-- Its certificate in the group: rank, potentials, program, the comparison with the bound. -/
def recDownRC : RecCert := ⟨0, ⟨[], [1], 0⟩, ⟨⟨3, [⟨[0, 0, 4], [], 0⟩]⟩, [], [], []⟩, [], ⟨⟨0, []⟩, [], [], []⟩, recDownBody,
  (qc (.split ⟨[0, 0, 4], [], 0⟩ (.fix ⟨[], [1], 0⟩ true 4 0 [(4, [0]), (1, [2])] (.leaf 1 0 [(4, [5]), (4, [0])])) (.fix ⟨[], [1], 0⟩ false 4 0 [(4, [1]), (1, [2])] (.leaf 1 0 [(4, [4])])))), []⟩

/-- The group: `down` alone, ranked by its parameter. -/
def recDownGrp : List (Nat × Lin) := [(0, ⟨[], [1], 0⟩)]

theorem recDown_checks : recGroupOk [some recDownF] recDownGrp [recDownRC] = true := by decide

/-- Refused: a bound one unit smaller, and a constant rank (which does not fall). -/
theorem recDown_rejected :
    recGroupOk [some ⟨recDownF.pre, ⟨2, [4], []⟩, [], recDownF.mods, none, [], []⟩] recDownGrp [recDownRC] = false ∧
    recGroupOk [some recDownF] [(0, ⟨[], [], 1⟩)] [{ recDownRC with rank := ⟨[], [], 1⟩ }] = false := by
  decide

/-- The hypotheses of `recGroupOk_sound` hold: `down` meets its summary in the program whose
    function 0 is its certificate's program. -/
theorem recDown_spec : FunSpec (fun _ => recDownBody.toCmd) 0 recDownF :=
  recGroupOk_sound (fun _ => recDownBody.toCmd) recDown_checks (by simp [recDownRC])
    (fun g G hg hG => by
      cases g with
      | zero => simp [recDownGrp] at hg
      | succ g => simp at hG) 0 ⟨[], [1], 0⟩ recDownF rfl rfl


/-! ### Example: a function that uses its variables after a call of itself

`int split(int n, int k)`: `p` is `k` clamped to `[0, n - 1]`, then `split(p, k)` and
`split(n - 1 - p, k)`. Its certificate, written by the generator, puts `n`, `k` and `p` back
after the first call (`PCmd.frame`), so the second call's argument `n - 1 - p` is known; the
bound is `6 + 40·max(0, n)`, the rank `n`. -/

/-- The program of `split`, as the generator writes it. -/
def recSplitBody : PCmd :=
  (.weaken [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩] ⟨⟨6, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩] ⟨⟨0, []⟩, [], [], []⟩
    [(1, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (1, [0, 0, 1, 0]), (1, [0, 0, 0, 1])] (qc (.split ⟨[0, 0, 40], [], 0⟩ (.leaf 1 0 [(1, [6])]) (.leaf 1 0 [(1, [5])])))
    [] (qc (.leaf 1 0 []))
    (.ite 2 ⟨[0, 0, 1], 0⟩ ⟨⟨1, []⟩, [], [], []⟩ ⟨⟨4, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
      (qc (.fix ⟨[0, 0, 40], [], 0⟩ false 1 0 [(40, [0])] (.leaf 1 0 [(1, [6]), (3, [])]))) (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.leaf 1 0 [(1, [7])])))
      (.weaken [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩] ⟨⟨1, []⟩, [], [], []⟩ [⟨[0, 0, 1], [], 0⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩] ⟨⟨0, []⟩, [], [], []⟩
        [(1, [1, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0]), (1, [0, 0, 1, 0, 0]), (1, [0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 1])] (qc (.leaf 1 0 []))
        [(1, [0, 1, 0, 0, 0]), (1, [0, 0, 1, 0, 0]), (1, [0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 1])] (qc (.leaf 1 0 []))
        (.havoc 1 1 (qc (.leaf 1 0 []))))
      (.weaken [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩] ⟨⟨4, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ [⟨[], [-1], 1⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨0, []⟩, [], [], []⟩
        [(1, [1, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0]), (1, [0, 0, 1, 0, 0]), (1, [0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.leaf 1 0 [(1, [7])])))
        [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0, 0])] (qc (.leaf 1 0 []))
        (.seq
          (.weaken [⟨[0, 0, -1, 0, 0], [], 1⟩, ⟨[0, 0, 1, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩] ⟨⟨4, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨3, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
            [(1, [1, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0]), (1, [0, 0, 1, 0, 0]), (1, [0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.leaf 1 0 [(1, [7])])))
            [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.leaf 1 0 [(1, [9])])))
            (.assign 1 4 ⟨[0, 0, 0, 1], 0⟩ (qc (.fix ⟨[0, 0, 40, 0, 0], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(1, [7])] (.leaf 1 0 [(1, [10])]))))))
          [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨3, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
          (.seq
            (.ite 2 ⟨[0, 0, 0, 0, 1], 1⟩ ⟨⟨1, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ ⟨⟨0, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
              (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10])]))) (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10]), (1, [])])))
              (.weaken [⟨[0, 0, 0, 0, 1], [], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨1, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
                [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10])])))
                [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.leaf 1 0 [(1, [10])])))
                (.weaken [⟨[0, 0, -1, 0, 0], [], 1⟩, ⟨[0, 0, 1, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 1, 0], [], 1⟩] ⟨⟨1, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 1], [], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
                  [(1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10])])))
                  [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.leaf 1 0 [(1, [10])])))
                  (.assign 1 4 ⟨[], 0⟩ (qc (.fix ⟨[0, 0, 40, 0, 0], [], 0⟩ true 1 0 [(40, [0]), (40, [])] (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(1, [8])] (.leaf 1 0 [(1, [11])])))))))
              (.weaken [⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, -1, 1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
                [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10])])))
                [(1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10])])))
                (.skip (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [1]), (40, [])] (.leaf 1 0 [(1, [10])]))))))
            [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩
            (.seq
              (.ite 3 ⟨[0, 0, 1, 0, -1], 0⟩ ⟨⟨2, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 5], [], -5⟩, ⟨[], [], 0⟩]⟩, [], [], []⟩ ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
                (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 5], [], -5⟩ true 1 0 [(5, [1])] (.fix ⟨[], [], 0⟩ true 1 0 [] (.fix ⟨[0, 0, 40], [], 0⟩ true 7 0 [(8, [10])] (.leaf 1 0 [(1, [13])])))))) (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [0])] (.fix ⟨[0, 0, 40], [], 0⟩ true 7 0 [(8, [10])] (.leaf 1 0 [(1, [13]), (2, [])]))))))
                (.weaken [⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨2, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 5], [], -5⟩, ⟨[], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1, 0, -1], [], -1⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
                  [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [1, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 5], [], -5⟩ true 1 0 [(5, [1])] (.fix ⟨[], [], 0⟩ true 1 0 [] (.leaf 1 0 [(1, [12]), (1, [14]), (1, [16])])))))
                  [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [1, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [0]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [0]), (5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [5])] (.leaf 1 0 [(1, [11]), (1, [13]), (1, [15])])))))
                  (.weaken [⟨[0, 0, -1, 0, 0], [], 1⟩, ⟨[0, 0, 1, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩] ⟨⟨2, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 5], [], -5⟩, ⟨[], [], 0⟩]⟩, [], [], []⟩ [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 1, 0, -1], [], -1⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
                    [(1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0])] (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 5], [], -5⟩ true 1 0 [(5, [1])] (.fix ⟨[], [], 0⟩ true 1 0 [] (.leaf 1 0 [(1, [12]), (1, [14]), (1, [16])])))))
                    [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [0]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [0]), (5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [5])] (.leaf 1 0 [(1, [11]), (1, [13]), (1, [15])])))))
                    (.assign 2 4 ⟨[0, 0, 1], -1⟩ (qc (.fix ⟨[0, 0, 35, 0, 0], [], 0⟩ true 1 0 [(35, [0]), (35, [])] (.fix ⟨[0, 0, 5, 0, 0], [], -5⟩ true 1 0 [(5, [0])] (.fix ⟨[0, 0, 0, 0, 0], [], 0⟩ true 1 0 [] (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(1, [9])] (.fix ⟨[0, 0, 5], [], -5⟩ true 1 0 [(1, [9])] (.fix ⟨[], [], 0⟩ true 1 0 [] (.leaf 1 0 [(1, [14]), (1, [16]), (1, [18])])))))))))))
                (.weaken [⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩ [⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 1, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
                  [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [0])] (.leaf 1 0 [(1, [12]), (1, [14]), (1, [16])])))))
                  [(1, [0, 1, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0])] (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [0])] (.leaf 1 0 [(1, [12]), (1, [14]), (1, [16])])))))
                  (.skip (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [1]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [0])] (.leaf 1 0 [(1, [12]), (1, [14]), (1, [16])]))))))))
              [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
              (.seq
                (.seq
                  (.seq
                    (.skip (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [0]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [5])] (.leaf 1 0 [(1, [11]), (1, [13]), (1, [15])]))))))
                    [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
                    (.seq
                      (.skip (qc (.fix ⟨[0, 0, 35], [], 0⟩ true 1 0 [(35, [0]), (35, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 1 0 [(5, [6])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 1 0 [(5, [5])] (.leaf 1 0 [(1, [11]), (1, [13]), (1, [15])]))))))
                      [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 35], [], 0⟩, ⟨[0, 0, 0, 0, 5], [], 0⟩, ⟨[0, 0, 5, 0, -5], [], -5⟩]⟩, [], [], []⟩
                      (.frame [2, 3, 4] [⟨[], [-1], 1⟩]
                        ⟨⟨0, [⟨[0, 0, 0, 0, 40], [], 0⟩, ⟨[], [], 6⟩]⟩, [], [], []⟩ ⟨⟨0, []⟩, [], [], []⟩ ⟨⟨29, [⟨[0, 0, 40, 0, -40], [], -40⟩]⟩, [], [], []⟩
                        (qc (.fix ⟨[0, 0, 0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.fix ⟨[], [], 6⟩ true 1 0 [(6, [])] (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [5])] (.fix ⟨[0, 0, 35], [], 0⟩ true 8 0 [(7, [7]), (7, [9]), (280, [])] (.fix ⟨[0, 0, 0, 0, 5], [], 0⟩ true 8 0 [(1, [10])] (.fix ⟨[0, 0, 5, 0, -5], [], -5⟩ true 8 0 [(1, [9])] (.leaf 1 0 [(1, [14]), (1, [16]), (1, [18])]))))))))
                        (.seq
                          (.seq
                            (.seq
                              (.skip (qc (.fix ⟨[0, 0, 0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.fix ⟨[], [], 6⟩ true 1 0 [(6, [])] (.leaf 1 0 [(1, [10]), (1, [12])])))))
                              [⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨0, [⟨[0, 0, 0, 0, 40], [], 0⟩, ⟨[], [], 6⟩]⟩, [], [], []⟩
                              (.weaken [⟨[0, 0, 0, 1, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0, 0], [], 0⟩, ⟨[0, 0, 0, 0, 0], [-1], 1⟩, ⟨[0, 0, 0, 0, 1], [-1], 1⟩] ⟨⟨0, [⟨[0, 0, 0, 0, 40], [], 0⟩, ⟨[], [], 6⟩]⟩, [], [], []⟩ [⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, -1, 0, 1], [], 0⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, 0, 0, 1], [-1], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -6, 0, 6], [], 6⟩]⟩, [], [], []⟩
                                [(1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0]), (1, [1, 1, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 1, 0])] (qc (.fix ⟨[0, 0, 0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.fix ⟨[], [], 6⟩ true 1 0 [(6, [])] (.leaf 1 0 [(1, [10]), (1, [12])]))))
                                [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [2]), (40, [4])] (.fix ⟨[0, 0, -6, 0, 6], [], 6⟩ true 1 0 [(6, [3]), (6, [])] (.leaf 1 0 [(1, [10]), (1, [12])]))))
                                (.assign 0 2 ⟨[0, 0, 0, 0, 1], 0⟩ (qc (.fix ⟨[0, 0, 0, 0, 40], [], 0⟩ true 1 0 [(40, [2])] (.fix ⟨[0, 0, 0, 0, 0], [], 6⟩ true 1 0 [(6, [])] (.fix ⟨[], [], 6⟩ true 1 0 [(6, [])] (.leaf 1 0 [(1, [11]), (1, [13])]))))))))
                            [⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, -1, 0, 1], [], 0⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, 0, 0, 1], [-1], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -6, 0, 6], [], 6⟩]⟩, [], [], []⟩
                            (.weaken [⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, -1, 0, 1], [], 0⟩, ⟨[0, 0, 0, 0], [-1], 1⟩, ⟨[0, 0, 0, 0, 1], [-1], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -6, 0, 6], [], 6⟩]⟩, [], [], []⟩ [⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, -1, 0, 1], [], 0⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, 0, 0, 1], [-1], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -6, 0, 6], [], 6⟩]⟩, [], [], []⟩
                              [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [2]), (40, [4])] (.fix ⟨[0, 0, -6, 0, 6], [], 6⟩ true 1 0 [(6, [3]), (6, [])] (.leaf 1 0 [(1, [10]), (1, [12])]))))
                              [(1, [1, 0, 0, 0, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [2]), (40, [4])] (.fix ⟨[0, 0, -6, 0, 6], [], 6⟩ true 1 0 [(6, [3]), (6, [])] (.leaf 1 0 [(1, [10]), (1, [12])]))))
                              (.assign 0 3 ⟨[0, 0, 0, 1], 0⟩ (qc (.fix ⟨[0, 0, 40, 0], [], 0⟩ true 1 0 [(40, [2]), (40, [4])] (.fix ⟨[0, 0, -6, 0, 6], [], 6⟩ true 1 0 [(6, [3]), (6, [])] (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(1, [8])] (.leaf 1 0 [(1, [11]), (1, [13])]))))))))
                          [⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, -1], [], 0⟩, ⟨[0, 0, -1, 0, 1], [], 0⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, 0, 0, 1], [-1], 1⟩] ⟨⟨0, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -6, 0, 6], [], 6⟩]⟩, [], [], []⟩
                          (.call 0 0 [⟨[0, 0, 1], 0⟩, ⟨[0, 0, 0, 1], 0⟩] [(1, [0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 1]), (1, [0, 0, 0, 1, 0, 0, 1])] (qc (.fix ⟨[0, 0, 1], [], 0⟩ true 1 0 [(1, [2]), (1, [4])] (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [2]), (40, [4])] (.fix ⟨[0, 0, -6, 0, 6], [], 6⟩ true 1 0 [(6, [3]), (6, [])] (.leaf 1 0 [(1, [11]), (1, [13]), (6, [3])]))))))))))
                  [⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨29, [⟨[0, 0, 40, 0, -40], [], -40⟩]⟩, [], [], []⟩
                  (.havoc 2 1 (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.leaf 1 0 [(1, [10])])))))
                [⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨27, [⟨[0, 0, 40, 0, -40], [], -40⟩]⟩, [], [], []⟩
                (.seq
                  (.seq
                    (.seq
                      (.skip (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.leaf 1 0 [(1, [10])]))))
                      [⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨27, [⟨[0, 0, 40, 0, -40], [], -40⟩]⟩, [], [], []⟩
                      (.seq
                        (.skip (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.leaf 1 0 [(1, [10])]))))
                        [⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨27, [⟨[0, 0, 40, 0, -40], [], -40⟩]⟩, [], [], []⟩
                        (.frame [2, 3, 4] [⟨[], [-1], 1⟩]
                          ⟨⟨6, [⟨[0, 0, 40, 0, -40], [], -40⟩, ⟨[0, 0, -14, 0, 14], [], 28⟩]⟩, [], [], []⟩ ⟨⟨0, []⟩, [], [], []⟩ ⟨⟨7, []⟩, [], [], []⟩
                          (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14, 0, 14], [], 28⟩ (.leaf 20 0 [(20, [11]), (7, [9])]) (.leaf 1 0 [(1, [11]), (14, [])]))))
                          (.seq
                            (.seq
                              (.seq
                                (.skip (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14, 0, 14], [], 28⟩ (.leaf 1 0 [(1, [11]), (1, [13])]) (.leaf 1 0 [(1, [11]), (1, [12])])))))
                                [⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40, 0, -40], [], -40⟩, ⟨[0, 0, -14, 0, 14], [], 28⟩]⟩, [], [], []⟩
                                (.weaken [⟨[0, 0, 0, 0, 0], [-1], 1⟩, ⟨[0, 0, -1, 0, 0], [], 1⟩, ⟨[0, 0, 1, 0, 0], [-1], 0⟩, ⟨[0, 0, -1, 0, 0], [1], 0⟩, ⟨[0, 0, 0, 1, 0], [0, -1], 0⟩, ⟨[0, 0, 0, -1, 0], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40, 0, -40], [], -40⟩, ⟨[0, 0, -14, 0, 14], [], 28⟩]⟩, [], [], []⟩ [⟨[], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, 1], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [1], -1⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -14], [], 14⟩]⟩, [], [], []⟩
                                  [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14, 0, 14], [], 28⟩ (.leaf 1 0 [(1, [11]), (1, [13])]) (.leaf 1 0 [(1, [11]), (1, [12])]))))
                                  [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14], [], 14⟩ (.leaf 1 0 [(1, [11]), (1, [13])]) (.leaf 1 0 [(1, [11]), (1, [12])]))))
                                  (.assign 0 2 ⟨[0, 0, 1, 0, -1], -1⟩ (qc (.fix ⟨[0, 0, 40, 0, -40], [], -40⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14, 0, 14], [], 28⟩ (.leaf 1 0 [(1, [11]), (1, [13])]) (.leaf 1 0 [(1, [11]), (1, [12])])))))))
                              [⟨[], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, 1], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [1], -1⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -14], [], 14⟩]⟩, [], [], []⟩
                              (.weaken [⟨[0, 0, 0, 0], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, 1], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [1], -1⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -14], [], 14⟩]⟩, [], [], []⟩ [⟨[], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, 1], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [1], -1⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -14], [], 14⟩]⟩, [], [], []⟩
                                [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14], [], 14⟩ (.leaf 1 0 [(1, [11]), (1, [13])]) (.leaf 1 0 [(1, [11]), (1, [12])]))))
                                [(1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14], [], 14⟩ (.leaf 1 0 [(1, [11]), (1, [13])]) (.leaf 1 0 [(1, [11]), (1, [12])]))))
                                (.assign 0 3 ⟨[0, 0, 0, 1], 0⟩ (qc (.fix ⟨[0, 0, 40, 0], [], 0⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14, 0], [], 14⟩ (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(1, [9])] (.fix ⟨[0, 0, -14], [], 14⟩ true 1 0 [(1, [9])] (.leaf 1 0 [(1, [13]), (1, [15])]))) (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(1, [9])] (.fix ⟨[0, 0, -14], [], 14⟩ false 1 0 [(1, [9])] (.leaf 1 0 [(1, [13]), (1, [14])])))))))))
                            [⟨[], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [], 0⟩, ⟨[0, 0, 1, 0, 1], [-1], 1⟩, ⟨[0, 0, -1, 0, -1], [1], -1⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1], [], 0⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨6, [⟨[0, 0, 40], [], 0⟩, ⟨[0, 0, -14], [], 14⟩]⟩, [], [], []⟩
                            (.call 0 0 [⟨[0, 0, 1], 0⟩, ⟨[0, 0, 0, 1], 0⟩] [(1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 0, 0, 0, 0, 0]), (1, [0, 0, 1, 0, 0, 0, 0, 1])] (qc (.fix ⟨[0, 0, 1], [], 0⟩ true 1 0 [(1, [6])] (.fix ⟨[0, 0, 40], [], 0⟩ true 1 0 [(40, [6])] (.split ⟨[0, 0, -14], [], 14⟩ (.leaf 1 0 [(1, [12]), (1, [14]), (1, [8])]) (.leaf 1 0 [(1, [12]), (1, [13])]))))))))))
                    [⟨[], [-1], 1⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨7, []⟩, [], [], []⟩
                    (.havoc 4 1 (qc (.leaf 1 0 []))))
                  [⟨[], [-1], 1⟩, ⟨[], [-1], 1⟩, ⟨[0, 0, -1], [], 1⟩, ⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩, ⟨[0, 0, -1, 0, 1], [], 1⟩, ⟨[0, 0, 0, 0, -1], [], 0⟩] ⟨⟨3, []⟩, [], [], []⟩
                  (.havoc 3 1 (qc (.leaf 1 0 [])))))))))))

/-- Its summary: precondition, bound, the variables it may change. -/
def recSplitF : FunCert := ⟨[⟨[0, 0, 1], [-1], 0⟩, ⟨[0, 0, -1], [1], 0⟩, ⟨[0, 0, 0, 1], [0, -1], 0⟩, ⟨[0, 0, 0, -1], [0, 1], 0⟩], ⟨6, [40], []⟩, [], [1, 2, 3, 4], none, [], []⟩

/-- Its certificate in the group: rank, potentials, program, the comparison with the bound. -/
def recSplitRC : RecCert := ⟨0, ⟨[], [1], 0⟩, ⟨⟨6, [⟨[0, 0, 40], [], 0⟩]⟩, [], [], []⟩, [], ⟨⟨0, []⟩, [], [], []⟩, recSplitBody,
  (qc (.split ⟨[0, 0, 40], [], 0⟩ (.fix ⟨[], [1], 0⟩ true 40 0 [(40, [0]), (1, [4])] (.leaf 1 0 [(40, [7]), (40, [0])])) (.fix ⟨[], [1], 0⟩ false 40 0 [(40, [1]), (1, [4])] (.leaf 1 0 [(40, [6])])))), []⟩

/-- The group: `split` alone, ranked by its first parameter. -/
def recSplitGrp : List (Nat × Lin) := [(0, ⟨[], [1], 0⟩)]

theorem recSplit_checks : recGroupOk [some recSplitF] recSplitGrp [recSplitRC] = true := by decide

/-- The hypotheses of `recGroupOk_sound` hold: `split` meets its summary in the program whose
    function 0 is its certificate's program. -/
theorem recSplit_spec : FunSpec (fun _ => recSplitBody.toCmd) 0 recSplitF :=
  recGroupOk_sound (fun _ => recSplitBody.toCmd) recSplit_checks (by simp [recSplitRC])
    (fun g G hg hG => by
      cases g with
      | zero => simp [recSplitGrp] at hg
      | succ g => simp at hG) 0 ⟨[], [1], 0⟩ recSplitF rfl rfl

end ImperativeOptimization.Checker

namespace ImperativeOptimization.MiniC
open Checker

/-- **A validated function of a recursive group**: the group's check passes, every function of
    the group is (in `Φ`) the program of its certificate, the functions outside the group meet
    their summaries, and the certificate's program of `rc` is the lowering of its mini-C source
    `j`. Then every execution of the source from the summary's precondition costs at most the
    summary's bound. -/
theorem recValidated_sound (Φ : ℕ → Cmd ℕ Env) {Γ : List (Option FunCert)}
    {grp : List (ℕ × Lin)} {rcs : List RecCert} (h : recGroupOk Γ grp rcs = true)
    (hΦ : ∀ rc ∈ rcs, Φ rc.idx = rc.body.toCmd)
    (hother : ∀ g G, grp.lookup g = none → Γ[g]? = some (some G) → FunSpec Φ g G)
    {rc : RecCert} (hrc : rc ∈ rcs) {F : FunCert} (hF : Γ[rc.idx]? = some (some F))
    {r : ℕ} {j : JStmt} (hv : validateJ [] Γ.length rc.body.erase r j = true)
    (hq : ∀ p, p < Γ.length → Quiet Γ.length (costVar :: ghostSet r j) (ghostSet r j) (Φ p))
    (ρ σ : Env) (hσ : holds F.pre ρ σ) :
    (∀ τ n, JExecD Φ j σ τ .stop n → n ≤ F.cost ρ) ∧
      (∀ τ o n, JExecD Φ j σ τ o n → o ≠ .stop →
        ∃ τ', Agree (costVar :: ghostSet r j) τ τ' ∧ holds F.post ρ τ') := by
  have hok := h
  simp only [recGroupOk, Bool.and_eq_true, List.all_eq_true] at hok
  have hc := hok.1 rc hrc
  simp only [recCertOk, hF, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hspec := recGroupOk_sound Φ h hΦ hother rc.idx rc.rank F hc.2 hF
  refine validateJ_transfer (Φ := Φ) (by simp) hv hq (I := holds F.pre ρ) (O := holds F.post ρ)
    (K := fun _ => F.cost ρ) (fun s hs => ?_) σ hσ
  rw [erase_toCmd, ← hΦ rc hrc]
  exact hspec.1 ρ s hs

end ImperativeOptimization.MiniC
