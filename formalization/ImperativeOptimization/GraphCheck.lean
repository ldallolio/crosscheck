/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.GraphSim
import ImperativeOptimization.PotValidate
import ImperativeOptimization.PotScale
import ImperativeOptimization.PotRec

/-!
# Soundness of graph certificates

`checkTree_sound`: a checked case tree gives the part of `Annotated` of one edge (the edge's
cost bounded by the potential, and a copy of its target reached with the potential paid).
`checkGraph_annotated`: a checked certificate is an annotated refinement of the source's graph.
**`graphValidated_sound`**: with `toGraph_sim`, every execution of the mini-C source from the
precondition, terminated or stopped, costs at most the bound, and a terminated one ends in the
postcondition. Assertions and potentials are read with each cell of the arrays the function
reads holding its element (`view`), the arrays holding `M` (`ArrAgree`), as in
`potValidatedA_sound`; `graphValidated_sound_plain`: without arrays.
-/

namespace ImperativeOptimization.MiniC
open Checker

variable {Φ : ℕ → Cmd ℕ Env}

theorem leafOk_sound {c : ACmd} {L : List PExp} :
    ∀ {p : PCmd}, leafOk c L p = true →
      (∀ s m, Pre Φ c.toCmd s m → Pre Φ p.toCmd s m) ∧
      (∀ s τ n, Exec Φ c.toCmd s τ n → (∀ g ∈ L, g.eval τ ≤ 0) → Exec Φ p.toCmd s τ n)
  | .seq p₁ mid mp (.assume 0 L' cert), h => by
    simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hv⟩ := h
    have e := vmatch_equiv (Φ := Φ) (bs := []) (by simp) _ _ hv
    have he : CEquiv Φ p₁.toCmd c.toCmd := by
      rw [← erase_toCmd]
      exact ((nf_equiv _).symm.trans e).trans (nf_equiv _)
    refine ⟨fun s m hm => Pre.seqLeft (he.2.2 _ _ hm), fun s τ n hx hL => ?_⟩
    have ha : Exec Φ (PCmd.assume 0 L' cert).toCmd τ τ 0 := Exec.atom ⟨rfl, by simpa using hL⟩
    simpa [PCmd.toCmd] using Exec.seq (he.2.1 _ _ _ hx) ha
  | .weaken _ _ _ _ _ _ _ _ p, h => by
    simp only [leafOk] at h
    simpa [PCmd.toCmd] using leafOk_sound (p := p) h
  | .skip _, h | .assign _ _ _ _, h | .havoc _ _ _, h | .ite _ _ _ _ _ _ _ _, h
  | .while _ _ _ _ _ _, h | .havocC _ _ _ _, h | .assume _ _ _, h | .whileAnd _ _ _ _ _ _, h
  | .iteEq _ _ _ _ _ _ _ _ _ _, h | .call _ _ _ _ _, h | .frame _ _ _ _ _ _ _, h
  | .read _ _ _ _ _, h | .arrFact _ _ _ _ _, h | .quotFact _ _, h | .dead _ _, h => by simp [leafOk] at h
  | .seq _ _ _ (.skip _), h | .seq _ _ _ (.assign _ _ _ _), h | .seq _ _ _ (.havoc _ _ _), h
  | .seq _ _ _ (.seq _ _ _ _), h | .seq _ _ _ (.ite _ _ _ _ _ _ _ _), h
  | .seq _ _ _ (.while _ _ _ _ _ _), h | .seq _ _ _ (.havocC _ _ _ _), h
  | .seq _ _ _ (.whileAnd _ _ _ _ _ _), h | .seq _ _ _ (.iteEq _ _ _ _ _ _ _ _ _ _), h
  | .seq _ _ _ (.call _ _ _ _ _), h | .seq _ _ _ (.frame _ _ _ _ _ _ _), h
  | .seq _ _ _ (.read _ _ _ _ _), h | .seq _ _ _ (.arrFact _ _ _ _ _), h | .seq _ _ _ (.quotFact _ _), h
  | .seq _ _ _ (.dead _ _), h | .seq _ _ _ (.weaken _ _ _ _ _ _ _ _ _), h => by simp [leafOk] at h
  | .seq _ _ _ (.assume (w + 1) _ _), h => by simp [leafOk] at h

/-- The contracts, for the checker with arrays (`CallsOk` without a recursive group). -/
theorem callsOk_of {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ) (ρ : Env) :
    CallsOk Φ Γ none ρ :=
  fun f F hF ρ' _ _ => ⟨(hΓ f F hF).1 ρ', fun s t n hs he => (hΓ f F hF).2 ρ' s t n hs he⟩

/-- A callee that meets its summary at `ρ'` meets, once scaled, the summary with its bound
    multiplied by `d` (`funSpec_scale` at one valuation). -/
theorem funSpecAt_scale (d : ℕ) {f : ℕ} {F : FunCert} {ρ' : Env} (h : FunSpecAt Φ f F ρ') :
    FunSpecAt (fun p => (Φ p).scale d) f (F.scaleB d) ρ' := by
  refine ⟨fun s hs => ⟨fun m hm => ?_, fun t m hm => ?_⟩, fun s t m hs hm x hx => ?_⟩
  · obtain ⟨n, rfl, hn⟩ := pre_unscale d hm (Φ f) rfl
    have hc : (F.scaleB d).cost ρ' = d * F.cost ρ' := by
      simp only [FunCert.cost, FunCert.scaleB, SB.eval_smul, List.map_map, Function.comp_def,
        Nat.mul_add, ← List.sum_map_mul_left, Nat.mul_assoc]
    rw [hc]
    exact Nat.mul_le_mul_left d ((h.1 s hs).1 n hn)
  · obtain ⟨n, rfl, hn⟩ := exec_unscale d hm (Φ f) rfl
    exact (h.1 s hs).2 t n hn
  · obtain ⟨n, rfl, hn⟩ := exec_unscale d hm (Φ f) rfl
    exact h.2 s t n hs hn x hx

/-- The callees, scaled: the same ranks, the bounds multiplied by `d`. -/
theorem callsOk_scale (d : ℕ) {Γ : List (Option FunCert)} {self : Option RecCtx} {ρ : Env}
    (h : CallsOk Φ Γ self ρ) :
    CallsOk (fun p => (Φ p).scale d) (Γ.map (Option.map (FunCert.scaleB d))) self ρ := by
  intro f F hF ρ' s hr
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hF
  obtain ⟨o, ho, G, rfl, rfl⟩ := hF
  exact funSpecAt_scale d (h f G ho ρ' s hr)

/-- The checker with the arrays `ac` (and the recursion context `self`) gives a triple whose
    assertions say that the arrays hold `M` and read each cell as its element. -/
theorem potA_valid {Γ : List (Option FunCert)} {self : Option RecCtx} {ac : ACtx} {ρ : Env}
    (hC : CallsOk Φ Γ self ρ) (hwf : ac.wf = true) {M : ℕ → ℤ → ℤ}
    (hpres : ∀ pr ∈ ac.pres, pr.Holds ρ M)
    {P Q : List Lin} {A B : QPot} {p : PCmd} (h : checkPotR ac self Γ P A p Q B = true) :
    ValidPot Φ (fun s => ArrAgree M s ∧ holds P ρ (view M ac.cells s))
      (fun s => qVal A ρ (view M ac.cells s)) p.toCmd
      (fun t => ArrAgree M t ∧ holds Q ρ (view M ac.cells t))
      (fun t => qVal B ρ (view M ac.cells t)) :=
  checkPotA_sound Φ hwf self p P A Q B h ρ M hC hpres

theorem view_empty (M : ℕ → ℤ → ℤ) (s : Env) : view M ACtx.empty.cells s = s := view_nil M s

/-- **A checked case tree**: from the assertion `I`, the edge's program costs at most `A` when
    stopped, and when completed in a state where the path's atoms `L` hold, the tree's leaves
    give a copy of the target whose invariant holds, with the potential paid; without arrays,
    the edge changes only the variables its leaves write. -/
theorem checkTree_sound {Γ : List (Option FunCert)} {self : Option RecCtx} {ac : ACtx}
    (hwf : ac.wf = true) {d : ℕ}
    {ns : List GNode} {c : ACmd} {dst : ℕ} {I : List Lin} {A : QPot} (ρ : Env) (M : ℕ → ℤ → ℤ)
    (hC : CallsOk (fun p => (Φ p).scale d) (Γ.map (Option.map (FunCert.scaleB d))) self ρ)
    (hpres : ∀ pr ∈ ac.pres, pr.Holds ρ M) :
    ∀ (t : GTree) (L : List PExp), checkTree ac self Γ d ns c dst I A L t = true → ∀ s,
      ArrAgree M s → holds I ρ (view M ac.cells s) →
      (∀ m, Pre Φ c.toCmd s m → d * m ≤ qVal A ρ (view M ac.cells s)) ∧
      (∀ τ n, Exec Φ c.toCmd s τ n → (∀ g ∈ L, g.eval τ ≤ 0) →
        ∃ v : ℕ, ∃ nd : GNode, ns[v]? = some nd ∧ nd.src = dst ∧ ArrAgree M τ ∧
          holds nd.inv ρ (view M ac.cells τ) ∧
          d * n + qVal nd.pot ρ (view M ac.cells τ) ≤ qVal A ρ (view M ac.cells s) ∧
          (ac = ACtx.empty → ∀ x, x ∉ t.writesW Γ d → τ x = s x)) := by
  intro t
  induction t with
  | leaf v p =>
    intro L h s hM hs
    simp only [checkTree] at h
    split at h
    · rename_i nd hnd
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hsrc, hl⟩, hc⟩ := h
      have hl' := leafOk_sound (Φ := Φ) hl
      have hv := potA_valid hC hwf hpres hc s ⟨hM, hs⟩
      rw [scaleW_toCmd] at hv
      refine ⟨fun m hm => hv.1 _ (pre_scale d (hl'.1 s m hm)), fun τ n hx hL => ?_⟩
      have hx' := exec_scale d (hl'.2 s τ n hx hL)
      obtain ⟨⟨hM', hQ⟩, hle⟩ := hv.2 τ _ hx'
      refine ⟨v, nd, hnd, hsrc, hM', hQ, hle, fun hac x hxw => ?_⟩
      subst hac
      rw [← scaleW_toCmd] at hx'
      exact checkPotR_frame _ self _ _ _ _ _ hc ρ hC s τ _ (by simpa [view_empty] using hs) hx' x hxw
    · simp at h
  | dead p =>
    intro L h s hM hs
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨hl, hc⟩ := h
    have hl' := leafOk_sound (Φ := Φ) hl
    have hv := potA_valid hC hwf hpres hc s ⟨hM, hs⟩
    rw [scaleW_toCmd] at hv
    refine ⟨fun m hm => hv.1 _ (pre_scale d (hl'.1 s m hm)), fun τ n hx hL => ?_⟩
    have := (hv.2 τ _ (exec_scale d (hl'.2 s τ n hx hL))).1.2 (Lin.const 1) (by simp)
    simp [Lin.const, Lin.eval, dot] at this
  | split g t f iht ihf =>
    intro L h s hM hs
    simp only [checkTree, Bool.and_eq_true] at h
    have rt := iht _ h.1 s hM hs
    have rf := ihf _ h.2 s hM hs
    refine ⟨rt.1, fun τ n hx hL => ?_⟩
    by_cases hg : g.eval τ ≤ 0
    · obtain ⟨v, nd, a1, a2, a3, a4, a5, a6⟩ :=
        rt.2 τ n hx (by simp only [List.mem_append, List.mem_singleton]; rintro e (he | rfl) <;> [exact hL e he; exact hg])
      exact ⟨v, nd, a1, a2, a3, a4, a5, fun hac x hxw =>
        a6 hac x (fun hm => hxw (by simp only [GTree.writesW, List.mem_append]; exact Or.inl hm))⟩
    · obtain ⟨v, nd, a1, a2, a3, a4, a5, a6⟩ := rf.2 τ n hx (by
        simp only [List.mem_append, List.mem_singleton]
        rintro e (he | rfl)
        · exact hL e he
        · rw [negG_eval]; omega)
      exact ⟨v, nd, a1, a2, a3, a4, a5, fun hac x hxw =>
        a6 hac x (fun hm => hxw (by simp only [GTree.writesW, List.mem_append]; exact Or.inr hm))⟩

theorem allIdx_get {α : Type} {f : ℕ → α → Bool} :
    ∀ (as : List α) (k₀ : ℕ), allIdx f as k₀ = true → ∀ i a, as[i]? = some a → f (k₀ + i) a = true
  | [], _, _, i, a, h => by simp at h
  | b :: bs, k₀, h, i, a, ha => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases i with
    | zero => simp at ha; subst ha; simpa using h.1
    | succ i =>
      have := allIdx_get bs (k₀ + 1) h.2 i a (by simpa using ha)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The copies of a certificate: their source node, invariant and potential (the arrays holding
    `M`, each cell read as its element); without arrays, the variables outside `W` as in `σ₀`. -/
def cSrc (ns : List GNode) (u : ℕ) : ℕ := ((ns[u]?).map GNode.src).getD 0
def cInv (ac : ACtx) (M : ℕ → ℤ → ℤ) (ns : List GNode) (ρ : Env) (W : List ℕ) (σ₀ : Env) (u : ℕ)
    (s : Env) : Prop :=
  ∃ nd, ns[u]? = some nd ∧ ArrAgree M s ∧ holds nd.inv ρ (view M ac.cells s) ∧
    (ac = ACtx.empty → ∀ x, x ∉ W → s x = σ₀ x)
def cPot (ac : ACtx) (M : ℕ → ℤ → ℤ) (ns : List GNode) (d : ℕ) (ρ : Env) (u : ℕ) (s : Env) : ℕ :=
  match ns[u]? with
  | some nd => qVal nd.pot ρ (view M ac.cells s) / d
  | none => 0

/-- `d n + b ≤ a` gives `n + b / d ≤ a / d` (the potentials of a certificate with a divisor). -/
theorem div_step {d n a b : ℕ} (hd : 0 < d) (h : d * n + b ≤ a) : n + b / d ≤ a / d := by
  have : (d * n + b) / d = n + b / d := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.add_comm]
  rw [← this]
  exact Nat.div_le_div_right h

theorem copyOf_mem {cs : List GCopy} {u k : ℕ} {t : GTree} (h : copyOf cs u k = some t) :
    ∃ c ∈ cs, c.tree = t := by
  simp only [copyOf, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, List.mem_of_find?_eq_some hc, rfl⟩

/-- **A checked certificate is an annotated refinement** of the graph of its source, with the
    potentials divided by the certificate's divisor; the invariants also keep the variables that
    no edge writes (`W`) at their values in `σ₀`. -/
theorem checkGraph_annotated {Γ : List (Option FunCert)} {self : Option RecCtx} {ac : ACtx}
    (hwf : ac.wf = true) {d : ℕ} (hd : 0 < d)
    {ns : List GNode} {es : List GEdge} {cs : List GCopy}
    (h : allIdx (nodeOk ac self Γ d ns es cs) ns 0 = true) (ρ : Env) (M : ℕ → ℤ → ℤ)
    (hC : CallsOk (fun p => (Φ p).scale d) (Γ.map (Option.map (FunCert.scaleB d))) self ρ)
    (hpres : ∀ pr ∈ ac.pres, pr.Holds ρ M) {W : List ℕ}
    (hW : ∀ k ∈ cs, ∀ x ∈ k.tree.writesW Γ d, x ∈ W) (σ₀ : Env) :
    Annotated Φ (GE es) (cSrc ns) (cInv ac M ns ρ W σ₀) (cPot ac M ns d ρ) := by
  intro u s hI c v he
  obtain ⟨nd, hnd, hM, hinv, hfr⟩ := hI
  obtain ⟨e, hemem, hsrc, hdst, rfl⟩ := he
  have hsrc' : e.src = nd.src := by simpa [cSrc, hnd] using hsrc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hemem
  have hn := allIdx_get ns 0 h u nd hnd
  simp only [Nat.zero_add, nodeOk] at hn
  have he' := allIdx_get es 0 hn k e hk
  simp only [Nat.zero_add, Bool.or_eq_true, bne_iff_ne, ne_eq, hsrc', not_true_eq_false,
    false_or] at he'
  split at he'
  · rename_i t ht
    obtain ⟨cp, hcp, hcpt⟩ := copyOf_mem ht
    have r := checkTree_sound hwf ρ M hC hpres t [] he' s hM hinv
    refine ⟨fun m hm => ?_, fun τ n hx => ?_⟩
    · have := r.1 m hm
      simp only [cPot, hnd]
      exact (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact this)
    obtain ⟨v', nd', hv', hs', hM', hI', hle, hfr'⟩ := r.2 τ n hx (by simp)
    refine ⟨v', by simp [cSrc, hv', hs', hdst], ⟨nd', hv', hM', hI', fun hac x hxW => ?_⟩,
      by simpa [cPot, hnd, hv'] using div_step hd hle⟩
    rw [hfr' hac x (fun hm => hxW (hW cp hcp x (by rw [hcpt]; exact hm)))]
    exact hfr hac x hxW
  · simp at he'

/-- **Soundness of graph certificates, with a recursion context.** If the checker accepts the
    certificate `C` for the mini-C source `j` with the context `self`, and the callees meet their
    summaries as `self` asks, then from every state in which the arrays hold `M`, which has the
    properties the certificate assumes, and that satisfies the precondition (each cell read as
    its element), every execution, terminated or stopped, costs at most the bound divided by the
    certificate's divisor, and an execution that ends normally or by `return` ends in the
    postcondition, having changed (without arrays) only variables that the edges write. -/
theorem graphValidatedR_sound {Γ : List (Option FunCert)} {self : Option RecCtx} {C : GraphCert}
    {j : JStmt} (h : checkGraphR self Γ C j = true) (ρ : Env)
    (hC1 : CallsOk Φ Γ self ρ)
    (hC : CallsOk (fun p => (Φ p).scale C.scale) (Γ.map (Option.map (FunCert.scaleB C.scale))) self ρ)
    (M : ℕ → ℤ → ℤ)
    (hpres : ∀ pr ∈ C.arrays.pres, pr.Holds ρ M) (σ : Env) (hM : ArrAgree M σ)
    (hpre : holds C.pre ρ (view M C.arrays.cells σ)) :
    (∀ τ o n, JExecD Φ j σ τ o n → n ≤ qVal C.bound ρ (view M C.arrays.cells σ) / C.scale) ∧
    (∀ τ o n, JExecD Φ j σ τ o n → (o = .normal ∨ o = .ret) →
      holds C.post ρ (view M C.arrays.cells τ) ∧
      (C.arrays = ACtx.empty → ∀ x, x ∉ C.writesW Γ → τ x = σ x)) := by
  simp only [checkGraphR] at h
  split at h
  · simp at h
  rename_i es hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hwf⟩, hn⟩, hx⟩, he⟩ := h
  have hW : ∀ k ∈ C.copies, ∀ x ∈ k.tree.writesW Γ C.scale, x ∈ C.writesW Γ :=
    fun k hk x hxk => List.mem_flatMap.2 ⟨k, hk, hxk⟩
  have hA := checkGraph_annotated hwf hd hn ρ M hC hpres hW σ
  -- the entry: a copy of node 0 with its invariant, its potential at most the bound
  have r := checkTree_sound hwf ρ M hC hpres _ [] he σ hM hpre
  obtain ⟨v, nd, hv, hsrc, hMv, hinv, hle, _⟩ := r.2 σ 0 (Exec.skip σ) (by simp)
  have hIv : cInv C.arrays M C.nodes ρ (C.writesW Γ) σ v σ := ⟨nd, hv, hMv, hinv, fun _ _ _ => rfl⟩
  have hhv : cSrc C.nodes v = 0 := by simp [cSrc, hv, hsrc]
  have hpot : cPot C.arrays M C.nodes C.scale ρ v σ ≤
      qVal C.bound ρ (view M C.arrays.cells σ) / C.scale := by
    simp only [cPot, hv]
    exact Nat.div_le_div_right (by omega)
  have sound := graph_sound hA hIv
  rw [hhv] at sound
  -- an exit: the copy reached proves the postcondition
  have exitPost : ∀ x τ n, (x = 1 ∨ x = 2) → GRun Φ (GE es) 0 σ x τ n →
      holds C.post ρ (view M C.arrays.cells τ) ∧
        (C.arrays = ACtx.empty → ∀ y, y ∉ C.writesW Γ → τ y = σ y) := by
    intro x τ n hxe hr
    have := grun_annotated hA hr v hhv hIv
    obtain ⟨x', hx', ⟨nd', hnd', hM', hinv', hfr'⟩, hle'⟩ := this
    refine ⟨?_, hfr'⟩
    have hsx : nd'.src = x := by simpa [cSrc, hnd'] using hx'
    have hxo := allIdx_get C.nodes 0 hx x' nd' hnd'
    simp only [Nat.zero_add, exitOk, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hxo
    rcases hxo with ⟨h1, h2⟩ | hxo
    · rcases hxe with rfl | rfl <;> simp_all
    split at hxo
    · rename_i p _
      simp only [Bool.and_eq_true] at hxo
      obtain ⟨hvm, hc⟩ := hxo
      have e := vmatch_equiv (Φ := Φ) (bs := []) (by simp) _ _ hvm
      have e' : CEquiv Φ p.toCmd ACmd.skip.toCmd := by
        rw [← erase_toCmd]; exact (nf_equiv _).symm.trans e
      have hexec : Exec Φ p.toCmd τ τ 0 := e'.2.1 _ _ _ (Exec.skip τ)
      exact ((potA_valid hC1 hwf hpres hc τ ⟨hM', hinv'⟩).2 τ 0 hexec).1.2
    · simp at hxo
  refine ⟨fun τ o n hj => ?_, fun τ o n hj ho => ?_⟩
  · have := sound.1 n (toGraph_sim hg hj).1
    omega
  · have hs := toGraph_sim hg hj
    rcases ho with rfl | rfl
    · exact exitPost 1 τ n (by simp) (hs.2.1 rfl)
    · exact exitPost 2 τ n (by simp) (hs.2.2 rfl)

/-- **Soundness of graph certificates.** If the checker accepts the certificate `C` for the
    mini-C source `j`, then from every state in which the arrays hold `M`, which has the
    properties the certificate assumes, and that satisfies the precondition (each cell read as
    its element), every execution, terminated or stopped, costs at most the bound divided by the
    certificate's divisor, and an execution that ends normally or by `return` ends in the
    postcondition. -/
theorem graphValidated_sound {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ) {C : GraphCert}
    {j : JStmt} (h : checkGraph Γ C j = true) (ρ : Env) (M : ℕ → ℤ → ℤ)
    (hpres : ∀ pr ∈ C.arrays.pres, pr.Holds ρ M) (σ : Env) (hM : ArrAgree M σ)
    (hpre : holds C.pre ρ (view M C.arrays.cells σ)) :
    (∀ τ o n, JExecD Φ j σ τ o n → n ≤ qVal C.bound ρ (view M C.arrays.cells σ) / C.scale) ∧
    (∀ τ o n, JExecD Φ j σ τ o n → (o = .normal ∨ o = .ret) →
      holds C.post ρ (view M C.arrays.cells τ)) := by
  have r := graphValidatedR_sound h ρ (callsOk_of hΓ ρ) (callsOk_of (contractsOk_scale C.scale hΓ) ρ)
    M hpres σ hM hpre
  exact ⟨r.1, fun τ o n hj ho => (r.2 τ o n hj ho).1⟩

/-- **Graph certificates without arrays**: the precondition, the bound and the postcondition
    read on the state itself. -/
theorem graphValidated_sound_plain {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ)
    {C : GraphCert} {j : JStmt} (h : checkGraph Γ C j = true) (hC : C.arrays = ACtx.empty)
    (ρ σ : Env) (hpre : holds C.pre ρ σ) :
    (∀ τ o n, JExecD Φ j σ τ o n → n ≤ qVal C.bound ρ σ / C.scale) ∧
    (∀ τ o n, JExecD Φ j σ τ o n → (o = .normal ∨ o = .ret) → holds C.post ρ τ) := by
  have r := graphValidated_sound hΓ h ρ (fun a i => σ (arrCode a i)) (by simp [hC, ACtx.empty])
    σ (fun _ _ => rfl) (by simpa [hC, ACtx.empty, view_nil] using hpre)
  simpa [hC, ACtx.empty, view_nil] using r

/-- The bound of a summary scaled by `d` is `d` times its bound. -/
theorem FunCert.cost_scaleB (d : ℕ) (F : FunCert) (ρ : Env) :
    (F.scaleB d).cost ρ = d * F.cost ρ := by
  simp only [FunCert.cost, FunCert.scaleB, SB.eval_smul, List.map_map, Function.comp_def,
    Nat.mul_add, ← List.sum_map_mul_left, Nat.mul_assoc]

/-- **Soundness of a recursive group of graph certificates** (`recGraphGroupOk`). Each function
    of the group runs as its mini-C source: an execution of its body (`Φ f`), stopped or
    completed, is one of the source, completed normally or by `return`. Given that the functions
    outside the group meet their summaries, every function of the group meets its summary, by
    induction on the ranks (as `recGroup_sound`). -/
theorem recGraph_sound {Γ : List (Option FunCert)} {grp : List (ℕ × Lin)} {rgs : List RecGraph}
    (h : recGraphGroupOk Γ grp rgs = true)
    (hpre : ∀ rg ∈ rgs, ∀ s n, Pre Φ (Φ rg.idx) s n → ∃ τ, JExecD Φ rg.source s τ .stop n)
    (hexec : ∀ rg ∈ rgs, ∀ s t n, Exec Φ (Φ rg.idx) s t n →
      ∃ o, (o = .normal ∨ o = .ret) ∧ JExecD Φ rg.source s t o n)
    (hother : ∀ g G, grp.lookup g = none → Γ[g]? = some (some G) → FunSpec Φ g G) :
    ∀ f rk F, grp.lookup f = some rk → Γ[f]? = some (some F) → FunSpec Φ f F := by
  simp only [recGraphGroupOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hok, hall⟩ := h
  -- the certificate of each function of the group
  have hrc : ∀ f rk, grp.lookup f = some rk → ∃ rg ∈ rgs, rg.idx = f ∧ rg.rank = rk := by
    intro f rk hl
    obtain ⟨rg, hrg, hidx⟩ := hall (f, rk) (grp_lookup_mem hl)
    have := hok rg hrg
    simp only [recGraphOk] at this
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      refine ⟨rg, hrg, hidx, ?_⟩
      have h3 := this.2
      rw [hidx, hl] at h3
      exact (Option.some.inj h3).symm
    · simp at this
  have hsv : ∀ f rk, grp.lookup f = some rk → rk.sv = [] := by
    intro f rk hl
    obtain ⟨rg, hrgm, rfl, rfl⟩ := hrc f rk hl
    have := hok rg hrgm
    simp only [recGraphOk] at this
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.2
    · simp at this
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
    obtain ⟨rg, hrgm, rfl, rfl⟩ := hrc f rk hl
    have hc := hok rg hrgm
    simp only [recGraphOk, hF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨harr, hpreEq⟩, hg⟩, hb⟩, hp⟩, hw⟩, _⟩, _⟩ := hc
    have hcalls : CallsOk Φ Γ (some (grp, rg.rank)) ρ := by
      intro g G hG ρ' s hr
      cases hgl : grp.lookup g with
      | none =>
        obtain ⟨hV, hfr⟩ := hother g G hgl hG
        exact ⟨hV ρ', fun s t m hs he x hx => hfr ρ' s t m hs he x hx⟩
      | some rkg =>
        obtain ⟨h1, h2⟩ := hr grp rg.rank rkg rfl hgl
        rw [hsv g rkg hgl] at h2
        simp only [dot, zero_add] at h2
        exact ih _ (by omega) g rkg G ρ' hgl hG rfl
    have hC : CallsOk (fun p => (Φ p).scale rg.cert.scale)
        (Γ.map (Option.map (FunCert.scaleB rg.cert.scale))) (some (grp, rg.rank)) ρ :=
      callsOk_scale _ hcalls
    -- the certificate from a state of the precondition
    have key : ∀ s, holds F.pre ρ s → _ := fun s hs =>
      graphValidatedR_sound hg ρ hcalls hC (fun a i => s (arrCode a i))
        (by simp [harr, ACtx.empty]) s (fun _ _ => rfl)
        (by simpa [harr, hpreEq, view_empty] using hs)
    refine ⟨fun s hs => ⟨fun m hm => ?_, fun t m hm => ?_⟩, fun s t m hs hm x hx => ?_⟩
    · obtain ⟨τ, hj⟩ := hpre rg hrgm s m hm
      have h1 := (key s hs).1 τ _ m hj
      have hq := qLe_sound hb hs
      rw [qVal_funPot, FunCert.cost_scaleB] at hq
      simp only [harr, view_empty] at h1
      -- the bound divided by the divisor `d`, at most `d` times the summary's divided by `d`
      have := Nat.div_le_of_le_mul
        (show qVal rg.cert.bound ρ s ≤ rg.cert.scale * F.cost ρ by omega)
      omega
    · obtain ⟨o, ho, hj⟩ := hexec rg hrgm s t m hm
      have h2 := ((key s hs).2 t o m hj ho).1
      simp only [harr, view_empty] at h2
      exact entailsAll_sound hp h2
    · obtain ⟨o, ho, hj⟩ := hexec rg hrgm s t m hm
      exact ((key s hs).2 t o m hj ho).2 harr x (fun hxw => hx (hw x hxw))

end ImperativeOptimization.MiniC
