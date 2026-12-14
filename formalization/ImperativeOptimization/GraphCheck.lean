/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import ImperativeOptimization.GraphSim
import ImperativeOptimization.PotValidate
import ImperativeOptimization.PotScale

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
  | .read _ _ _ _ _, h | .arrFact _ _ _ _ _, h | .dead _ _, h => by simp [leafOk] at h
  | .seq _ _ _ (.skip _), h | .seq _ _ _ (.assign _ _ _ _), h | .seq _ _ _ (.havoc _ _ _), h
  | .seq _ _ _ (.seq _ _ _ _), h | .seq _ _ _ (.ite _ _ _ _ _ _ _ _), h
  | .seq _ _ _ (.while _ _ _ _ _ _), h | .seq _ _ _ (.havocC _ _ _ _), h
  | .seq _ _ _ (.whileAnd _ _ _ _ _ _), h | .seq _ _ _ (.iteEq _ _ _ _ _ _ _ _ _ _), h
  | .seq _ _ _ (.call _ _ _ _ _), h | .seq _ _ _ (.frame _ _ _ _ _ _ _), h
  | .seq _ _ _ (.read _ _ _ _ _), h | .seq _ _ _ (.arrFact _ _ _ _ _), h
  | .seq _ _ _ (.dead _ _), h | .seq _ _ _ (.weaken _ _ _ _ _ _ _ _ _), h => by simp [leafOk] at h
  | .seq _ _ _ (.assume (w + 1) _ _), h => by simp [leafOk] at h

/-- The contracts, for the checker with arrays (`CallsOk` without a recursive group). -/
theorem callsOk_of {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ) (ρ : Env) :
    CallsOk Φ Γ none ρ :=
  fun f F hF ρ' _ _ => ⟨(hΓ f F hF).1 ρ', fun s t n hs he => (hΓ f F hF).2 ρ' s t n hs he⟩

/-- The checker with the arrays `ac` gives a triple whose assertions say that the arrays hold
    `M` and read each cell as its element. -/
theorem potA_valid {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ) {ac : ACtx}
    (hwf : ac.wf = true) {ρ : Env} {M : ℕ → ℤ → ℤ} (hpres : ∀ pr ∈ ac.pres, pr.Holds ρ M)
    {P Q : List Lin} {A B : QPot} {p : PCmd} (h : checkPotR ac none Γ P A p Q B = true) :
    ValidPot Φ (fun s => ArrAgree M s ∧ holds P ρ (view M ac.cells s))
      (fun s => qVal A ρ (view M ac.cells s)) p.toCmd
      (fun t => ArrAgree M t ∧ holds Q ρ (view M ac.cells t))
      (fun t => qVal B ρ (view M ac.cells t)) :=
  checkPotA_sound Φ hwf none p P A Q B h ρ M (callsOk_of hΓ ρ) hpres

/-- **A checked case tree**: from the assertion `I`, the edge's program costs at most `A` when
    stopped, and when completed in a state where the path's atoms `L` hold, the tree's leaves
    give a copy of the target whose invariant holds, with the potential paid. -/
theorem checkTree_sound {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ) {ac : ACtx}
    (hwf : ac.wf = true) {d : ℕ}
    {ns : List GNode} {c : ACmd} {dst : ℕ} {I : List Lin} {A : QPot} (ρ : Env) (M : ℕ → ℤ → ℤ)
    (hpres : ∀ pr ∈ ac.pres, pr.Holds ρ M) :
    ∀ (t : GTree) (L : List PExp), checkTree ac Γ d ns c dst I A L t = true → ∀ s,
      ArrAgree M s → holds I ρ (view M ac.cells s) →
      (∀ m, Pre Φ c.toCmd s m → d * m ≤ qVal A ρ (view M ac.cells s)) ∧
      (∀ τ n, Exec Φ c.toCmd s τ n → (∀ g ∈ L, g.eval τ ≤ 0) →
        ∃ v : ℕ, ∃ nd : GNode, ns[v]? = some nd ∧ nd.src = dst ∧ ArrAgree M τ ∧
          holds nd.inv ρ (view M ac.cells τ) ∧
          d * n + qVal nd.pot ρ (view M ac.cells τ) ≤ qVal A ρ (view M ac.cells s)) := by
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
      have hv := potA_valid (Φ := fun p => (Φ p).scale d) (contractsOk_scale d hΓ) hwf hpres hc s ⟨hM, hs⟩
      rw [scaleW_toCmd] at hv
      refine ⟨fun m hm => hv.1 _ (pre_scale d (hl'.1 s m hm)), fun τ n hx hL => ?_⟩
      obtain ⟨⟨hM', hQ⟩, hle⟩ := hv.2 τ _ (exec_scale d (hl'.2 s τ n hx hL))
      exact ⟨v, nd, hnd, hsrc, hM', hQ, hle⟩
    · simp at h
  | dead p =>
    intro L h s hM hs
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨hl, hc⟩ := h
    have hl' := leafOk_sound (Φ := Φ) hl
    have hv := potA_valid (Φ := fun p => (Φ p).scale d) (contractsOk_scale d hΓ) hwf hpres hc s ⟨hM, hs⟩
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
    · exact rt.2 τ n hx (by simp only [List.mem_append, List.mem_singleton]; rintro e (he | rfl) <;> [exact hL e he; exact hg])
    · refine rf.2 τ n hx ?_
      simp only [List.mem_append, List.mem_singleton]
      rintro e (he | rfl)
      · exact hL e he
      · rw [negG_eval]; omega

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
    `M`, each cell read as its element). -/
def cSrc (ns : List GNode) (u : ℕ) : ℕ := ((ns[u]?).map GNode.src).getD 0
def cInv (ac : ACtx) (M : ℕ → ℤ → ℤ) (ns : List GNode) (ρ : Env) (u : ℕ) (s : Env) : Prop :=
  ∃ nd, ns[u]? = some nd ∧ ArrAgree M s ∧ holds nd.inv ρ (view M ac.cells s)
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

/-- **A checked certificate is an annotated refinement** of the graph of its source, with the
    potentials divided by the certificate's divisor. -/
theorem checkGraph_annotated {Γ : List (Option FunCert)} (hΓ : ContractsOk Φ Γ) {ac : ACtx}
    (hwf : ac.wf = true) {d : ℕ} (hd : 0 < d)
    {ns : List GNode} {es : List GEdge} {cs : List GCopy}
    (h : allIdx (nodeOk ac Γ d ns es cs) ns 0 = true) (ρ : Env) (M : ℕ → ℤ → ℤ)
    (hpres : ∀ pr ∈ ac.pres, pr.Holds ρ M) :
    Annotated Φ (GE es) (cSrc ns) (cInv ac M ns ρ) (cPot ac M ns d ρ) := by
  intro u s hI c v he
  obtain ⟨nd, hnd, hM, hinv⟩ := hI
  obtain ⟨e, hemem, hsrc, hdst, rfl⟩ := he
  have hsrc' : e.src = nd.src := by simpa [cSrc, hnd] using hsrc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hemem
  have hn := allIdx_get ns 0 h u nd hnd
  simp only [Nat.zero_add, nodeOk] at hn
  have he' := allIdx_get es 0 hn k e hk
  simp only [Nat.zero_add, Bool.or_eq_true, bne_iff_ne, ne_eq, hsrc', not_true_eq_false,
    false_or] at he'
  split at he'
  · rename_i t _
    have r := checkTree_sound hΓ hwf ρ M hpres t [] he' s hM hinv
    refine ⟨fun m hm => ?_, fun τ n hx => ?_⟩
    · have := r.1 m hm
      simp only [cPot, hnd]
      exact (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact this)
    obtain ⟨v', nd', hv', hs', hM', hI', hle⟩ := r.2 τ n hx (by simp)
    exact ⟨v', by simp [cSrc, hv', hs', hdst], ⟨nd', hv', hM', hI'⟩, by simpa [cPot, hnd, hv'] using div_step hd hle⟩
  · simp at he'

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
  simp only [checkGraph] at h
  split at h
  · simp at h
  rename_i es hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hwf⟩, hn⟩, hx⟩, he⟩ := h
  have hA := checkGraph_annotated hΓ hwf hd hn ρ M hpres
  -- the entry: a copy of node 0 with its invariant, its potential at most the bound
  have r := checkTree_sound hΓ hwf ρ M hpres _ [] he σ hM hpre
  obtain ⟨v, nd, hv, hsrc, hMv, hinv, hle⟩ := r.2 σ 0 (Exec.skip σ) (by simp)
  have hIv : cInv C.arrays M C.nodes ρ v σ := ⟨nd, hv, hMv, hinv⟩
  have hhv : cSrc C.nodes v = 0 := by simp [cSrc, hv, hsrc]
  have hpot : cPot C.arrays M C.nodes C.scale ρ v σ ≤
      qVal C.bound ρ (view M C.arrays.cells σ) / C.scale := by
    simp only [cPot, hv]
    exact Nat.div_le_div_right (by omega)
  have sound := graph_sound hA hIv
  rw [hhv] at sound
  -- an exit: the copy reached proves the postcondition
  have exitPost : ∀ x τ n, (x = 1 ∨ x = 2) → GRun Φ (GE es) 0 σ x τ n →
      holds C.post ρ (view M C.arrays.cells τ) := by
    intro x τ n hxe hr
    have := grun_annotated hA hr v hhv hIv
    obtain ⟨x', hx', ⟨nd', hnd', hM', hinv'⟩, hle'⟩ := this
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
      exact ((potA_valid hΓ hwf hpres hc τ ⟨hM', hinv'⟩).2 τ 0 hexec).1.2
    · simp at hxo
  refine ⟨fun τ o n hj => ?_, fun τ o n hj ho => ?_⟩
  · have := sound.1 n (toGraph_sim hg hj).1
    omega
  · have hs := toGraph_sim hg hj
    rcases ho with rfl | rfl
    · exact exitPost 1 τ n (by simp) (hs.2.1 rfl)
    · exact exitPost 2 τ n (by simp) (hs.2.2 rfl)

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

end ImperativeOptimization.MiniC
