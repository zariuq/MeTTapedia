module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold

/-!
# Part 4b/4c & Part 5 Specification-Independent Soundness for `LeanKernel.tcalc`

Proves exact, specification-independent soundness for:

* **Store & family accessors:** `store_head_sound` (any declared `store-map` predicate with no
  `infer` rules must reside in `store`), `tmp_sig_sound`, `cur_safety_sound`.
* **Part 4b (`19` rules, `lpRulesPart4` `0..18`):**
  - `inst-lvls` (`0..10`): cofinite `InstLvlsRel` preserving expression structure and substituting
    levels up to `Level.SemEq` (with empty-param identity shortcut).
  - `expr-lvl-eq` (`11..18`): cofinite `ExprLvlEq` (structural alpha-equality modulo `Level.SemEq`).
* **Part 4c (`7` rules, `lpRulesPart4` `19..25`):** `var-type`, `const-sig`, `safety-ok`.
* **Part 5 (`61/61` `infer` rules, `lpRulesPart5` `0..60`):**
  - Policy gates: `bool-to-safety`, `policy-unsafe-ok`, `policy-saf-ok`, `policy-ax-wl`,
    `nm-not-reserved-quot`, `nms-not-reserved-quot`.
  - Context-level-parameter installation: `check-type-in`, `check-def-in`.
  - Exact syntactic equality `term-eq` (`e₁ = e₂`, NO level normalization) and arrow/relation
    recognizers `is-arr-to`, `is-rel-ty`.
  - Canonical prerequisites: `quot-prereq-ok` (`Eq` + `Eq.refl`, safe, non-recursive, non-reflexive),
    `iff-prereq-ok` (`Iff` + `Iff.intro`), `nonempty-prereq-ok` (`Nonempty` + `Nonempty.intro`).
  - Canonical standard axioms: `std-ax-schema-ok` (`propext`, `Classical.choice`, `Quot.sound`,
    and non-standard names).
  - Canonical quotient declarations: `quot-schema-ok` (`Quot` with non-shadowing `absent` guards,
    `Quot.mk`, `Quot.lift`, `Quot.ind`).
* **Negative controls:** syntactic level refusal (`imax 1 0` vs `0` in `is-eq-ty`), unsafe `Eq`
  refusal in `quot-prereq-ok`, forged `propext` / `Classical.choice` / `Quot.sound` refusal,
  reserved `Quot.lift` shadowing refusal, `safety-ok` ordering refusals, and `expr-lvl-eq`
  refusal for `Sort (imax 1 u)` vs `Sort 0`.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

private theorem sprem_to_holds {R : ScopedInst String TTerm → Prop} {Γ : TCtx}
    {ps : List (ScopedPrem String TTerm)}
    (hp : ∀ q ∈ ps, SPremDerivable R Γ q) :
    ∀ q ∈ ps, PremHoldsCtx (SDerivable R) Γ q :=
  fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
    (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)

private theorem cofinite_of_above (bound : Nat) (L : List Nat) {P : Nat → Prop}
    (h : ∀ k, bound ≤ k → k ∉ L → P k) :
    ∃ L' : List Nat, ∀ k, k ∉ L' → P k := by
  refine ⟨L ++ List.range bound, fun k hk => h k ?_ (fun hm => hk (List.mem_append_left _ hm))⟩
  exact Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))

/-- A ground, normal, text-free `Term`. Every store fact installed by kernel `admit` rules
    satisfies this predicate. -/
def GroundNormal (t : TTerm) : Prop :=
  noMeta t = true ∧ hoIsNormal t = true ∧ hoHasText t = false

theorem solWf_hoSW_loc_groundNormal {n bound : Nat} {τ : HOSolution}
    (hwf : solWf n bound τ) {i : Nat} (hi : i < n) :
    GroundNormal (hoSW τ 0 (.loc i)) := by
  obtain ⟨v, hv, _, hnm, _, hnorm, htxt⟩ := hwf i hi
  simp [GroundNormal, hoSW, hoSWKey, hv, hoLift, hnm, hnorm, htxt]

/-- Soundness of `(absent (head nm _))` against any `GroundNormal` second argument,
    derived directly from Law 6 (`hoDiffers_symm_ground_right`). -/
theorem absent_bin_wild_sound {maxNat store} {head : String} {nm pat : TTerm} {i : Nat}
    (hApp : head ≠ "@apply") (hTxt : head ≠ "@text")
    (hnm : GroundNormal nm)
    (hpat : pat = .app head [nm, .loc i])
    (hno : ∀ a, withNatHostRels maxNat store a → hoDiffers 0 plainHOState [] pat a = true) :
    ∀ t, GroundNormal t → ¬ store (.app head [nm, t]) := by
  intro t ht hst
  have hdif := hno _ (Or.inl hst)
  rw [hpat] at hdif
  let σ : HOSolution := fun k => if k == .vLocal i then some t else none
  have hw : σ.Written := by
    intro k w hk; simp only [σ] at hk; split at hk
    · cases Option.some.inj hk; exact ht.2.1
    · cases hk
  have h1 : (head == "@apply") = false := by
    cases h : (head == "@apply")
    · rfl
    · exact (hApp (beq_iff_eq.mp h)).elim
  have h2 : (head == "@text") = false := by
    cases h : (head == "@text")
    · rfl
    · exact (hTxt (beq_iff_eq.mp h)).elim
  have hnp : hoIsNormal (.app head [nm, .loc i]) = true := by
    simp [hoIsNormal, hoIsNormalList, h1, h2, hnm.2.1]
  have hna : hoIsNormal (.app head [nm, t]) = true := by
    simp [hoIsNormal, hoIsNormalList, h1, h2, hnm.2.1, ht.2.1]
  have htp : hoHasText (.app head [nm, .loc i]) = false := by
    simp [hoHasText, hoHasTextList, h2, hnm.2.2]
  have hta : hoHasText (.app head [nm, t]) = false := by
    simp [hoHasText, hoHasTextList, h2, hnm.2.2, ht.2.2]
  have hlp : HOEtaLong σ (.app head [nm, .loc i]) := by
    intro p hp
    simp only [hoHeads, hoHeadOf, hApp, ↓reduceIte, hoHeadsList,
      hoHeads_eq_nil_of_noMeta _ hnm.1, List.append_nil] at hp
    cases hp
  have hma : noMeta (.app head [nm, t]) = true := by
    simp [noMeta, noMetaList, hnm.1, ht.1]
  have hne := hoDiffers_symm_ground_right hdif hw hnp hna htp hta hlp hma
  apply hne
  simp only [hoSW, hoSWAppFrom, hoSWList, hApp, ↓reduceIte, Term.app.injEq, List.cons.injEq,
    true_and, and_true]
  exact ⟨hoSW_eq_self_of_noUnknown σ 0 nm (hoHasUnknown_false_of_noMeta _ hnm.1), by
    simp [hoSWKey, σ, hoLift]⟩

/-! ## 1. Reusable Store, Family, Part 4 & Part 5 Inversion Helpers -/

/-- Any declared `store-map` predicate with no `infer` rules can only derive from `store`. -/
theorem store_head_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm}
    (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    store (.app head args) := by
  generalize hj : Term.app head args = j at hd
  cases hd with
  | assumption hm => subst hj; exact (not_mem_ctx_of_head hΓ hnf hm).elim
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          dsimp only at hj; subst hj
          rcases hs with h | h
          · exact h
          · exact (not_natHostRel_of_head hnn h).elim
      | inferRule hmem hi =>
          have hc := hj.symm
          rcases mem_lpRules_elim hmem with h | h | h | h | h | h | h | h | h
          · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem fam_head_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ : TCtx} {head : String} {args : List TTerm}
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ f, (f, .app head args) ∈ Γ := by
  generalize hj : Term.app head args = j at hd
  cases hd with
  | assumption hm => subst hj; exact ⟨_, hm⟩
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          dsimp only at hj; rw [← hj] at hs
          rcases hs with h | h
          · exact (not_store_of_head hS hns h).elim
          · exact (not_natHostRel_of_head hnn h).elim
      | inferRule hmem hi =>
          have hc := hj.symm
          rcases mem_lpRules_elim hmem with h | h | h | h | h | h | h | h | h
          · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem env_sig_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {c s}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-sig" [c, s])) :
    store (.app "env-sig" [c, s]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem env_ind_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm e}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-ind" [nm, e])) :
    store (.app "env-ind" [nm, e]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem env_ctor_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm e}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-ctor" [nm, e])) :
    store (.app "env-ctor" [nm, e]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem env_quot_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm qk}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-quot" [nm, qk])) :
    store (.app "env-quot" [nm, qk]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem cfg_allowed_axiom_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm u}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "cfg-allowed-axiom" [nm, u])) :
    store (.app "cfg-allowed-axiom" [nm, u]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem tmp_sig_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ c s}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "tmp-sig" [c, s])) :
    ∃ f, (f, .app "tmp-sig" [c, s]) ∈ Γ :=
  fam_head_sound hS (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem cur_safety_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ u s}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "cur-safety" [u, s])) :
    ∃ f, (f, .app "cur-safety" [u, s]) ∈ Γ :=
  fam_head_sound hS (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem inv_part4 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart4 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart4), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part4 h2 h3 h5 h6 h7 h8a h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

theorem step_part4 {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart4 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart4),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part4 h2 h3 h5 h6 h7 h8a h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

theorem inv_part5 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart5 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart5), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part5 h2 h3 h4 h6 h7 h8a h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

theorem step_part5 {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart5 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart5),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part5 h2 h3 h4 h6 h7 h8a h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

/-! ## 2. Part 4b: Universe Instantiation (`inst-lvls`) & Level-Modulo Equality (`expr-lvl-eq`) -/

/-- Cofinite universe-parameter instantiation relation up to semantic level equality. -/
inductive InstLvlsRel (kps : List KName) (kus : List KLevel) : TTerm → TTerm → Prop
  | empty (e : TTerm) : kps = [] → kus = [] → InstLvlsRel kps kus e e
  | sort {u u' : TTerm} :
      (∀ ku, toKLevel? u = some ku →
        ∃ ku', toKLevel? u' = some ku' ∧ Level.SemEq ku' (Level.substParams kps kus ku)) →
      InstLvlsRel kps kus (.app "Sort" [u]) (.app "Sort" [u'])
  | const {c ls ls' : TTerm} :
      (∀ kls, toKLevelList? ls = some kls →
        ∃ kls', toKLevelList? ls' = some kls' ∧
          Forall2 Level.SemEq kls' (kls.map (Level.substParams kps kus))) →
      InstLvlsRel kps kus (.app "Const" [c, ls]) (.app "Const" [c, ls'])
  | natLit (n : TTerm) : InstLvlsRel kps kus (.app "NatLit" [n]) (.app "NatLit" [n])
  | strLit (cs : TTerm) : InstLvlsRel kps kus (.app "StrLit" [cs]) (.app "StrLit" [cs])
  | var {x : TTerm} : IsExprVar x → InstLvlsRel kps kus x x
  | app {f f' a a' : TTerm} :
      InstLvlsRel kps kus f f' → InstLvlsRel kps kus a a' →
      InstLvlsRel kps kus (.app "App" [f, a]) (.app "App" [f', a'])
  | lam {d d' b b' : TTerm} :
      InstLvlsRel kps kus d d' → (L : List Nat) →
      (∀ k, k ∉ L →
        InstLvlsRel kps kus (openLam b (freshAtom k)) (openLam b' (freshAtom k))) →
      InstLvlsRel kps kus (.app "Lam" [d, .lam b]) (.app "Lam" [d', .lam b'])
  | pi {d d' b b' : TTerm} :
      InstLvlsRel kps kus d d' → (L : List Nat) →
      (∀ k, k ∉ L →
        InstLvlsRel kps kus (openLam b (freshAtom k)) (openLam b' (freshAtom k))) →
      InstLvlsRel kps kus (.app "Pi" [d, .lam b]) (.app "Pi" [d', .lam b'])
  | letE {d d' v v' b b' : TTerm} :
      InstLvlsRel kps kus d d' → InstLvlsRel kps kus v v' → (L : List Nat) →
      (∀ k, k ∉ L →
        InstLvlsRel kps kus (openLam b (freshAtom k)) (openLam b' (freshAtom k))) →
      InstLvlsRel kps kus (.app "Let" [d, v, .lam b]) (.app "Let" [d', v', .lam b'])
  | proj {I i s s' : TTerm} :
      InstLvlsRel kps kus s s' →
      InstLvlsRel kps kus (.app "Proj" [I, i, s]) (.app "Proj" [I, i, s'])

/-- Exact soundness of `inst-lvls` (`11` rules `ilvl/nil..ilvl/proj`, `lpRulesPart4` `0..10`). -/
theorem inst_lvls_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ps us e e' : TTerm} {kps : List KName} {kus : List KLevel}
    (hps : toKNameList? ps = some kps) (hus : toKLevelList? us = some kus)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "inst-lvls" [ps, us, e, e'])) :
    InstLvlsRel kps kus e e' := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "inst-lvls" [ps, us, e, e'] =>
        ∀ kps kus, toKNameList? ps = some kps → toKLevelList? us = some kus →
          InstLvlsRel kps kus e e'
    | _ => True
  have hall : M Γ (.app "inst-lvls" [ps, us, e, e']) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "inst-lvls"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "inst-lvls"
          · subst hh
            cases args with
            | cons ps r1 => cases r1 with
              | cons us r2 => cases r2 with
                | cons e r3 => cases r3 with
                  | cons e' nil_ => cases nil_ with
                    | nil =>
                        intro kps kus hkps hkus
                        obtain ⟨rl, hrM, hi⟩ := step_part4 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart4] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp [toKNameList?] at hkps; simp [toKLevelList?] at hkus
                          exact .empty _ hkps hkus
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                          have hsub := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsub
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact .sort (fun ku hku => lvl_subst_sound hS hΓ' hkps hkus hku hsub)
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                          have hsub := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsub
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact .const (fun kls hkls => lvls_subst_sound hS hΓ' hkps hkus hkls hsub)
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩; exact .natLit _
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩; exact .strLit _
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                          have hv := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hv
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩; exact .var (is_expr_var_sound hS hΓ' hv)
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact .app (ih1 hΓ' kps kus hkps hkus) (ih2 hΓ' kps kus hkps hkus)
                        · -- ilvl/lam
                          obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                          have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihd
                          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                            (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                          have hc : ps = hoSW τ 0 (.loc 0) ∧ us = hoSW τ 0 (.loc 1) ∧
                              e = .app "Lam" [hoSW τ 0 (.loc 2), .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] ∧
                              e' = .app "Lam" [hoSW τ 0 (.loc 3), .lam (hoSW τ 1 (.app "@apply" [.loc 6, .bvar 0]))] := by
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [List.map_cons, List.map_nil] at ihd
                          refine .lam (ihd hΓ' kps kus hkps hkus) (L ++ List.range bound) fun k hk => ?_
                          have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                          have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                          have hb := hL k hbk hkL; dsimp only [M] at hb
                          simp only [List.map_cons, List.map_nil,
                            hoSW_updLoc_ne (by omega : 0 ≠ 4),
                            hoSW_updLoc_ne (by omega : 1 ≠ 4)] at hb
                          rw [openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 4),
                              openLam_hoSW_eta_updLoc τ (by omega : 6 ≠ 4)]
                          exact hb hΓ' kps kus hkps hkus
                        · -- ilvl/pi
                          obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                          have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihd
                          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                            (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                          have hc : ps = hoSW τ 0 (.loc 0) ∧ us = hoSW τ 0 (.loc 1) ∧
                              e = .app "Pi" [hoSW τ 0 (.loc 2), .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] ∧
                              e' = .app "Pi" [hoSW τ 0 (.loc 3), .lam (hoSW τ 1 (.app "@apply" [.loc 6, .bvar 0]))] := by
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [List.map_cons, List.map_nil] at ihd
                          refine .pi (ihd hΓ' kps kus hkps hkus) (L ++ List.range bound) fun k hk => ?_
                          have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                          have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                          have hb := hL k hbk hkL; dsimp only [M] at hb
                          simp only [List.map_cons, List.map_nil,
                            hoSW_updLoc_ne (by omega : 0 ≠ 4),
                            hoSW_updLoc_ne (by omega : 1 ≠ 4)] at hb
                          rw [openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 4),
                              openLam_hoSW_eta_updLoc τ (by omega : 6 ≠ 4)]
                          exact hb hΓ' kps kus hkps hkus
                        · -- ilvl/let
                          obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps2, hps2, hp3⟩ := inv_prem_atom hp2
                          have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ihv := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_self))
                          dsimp only [PremHoldsCtx, M] at ihd ihv
                          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp3
                            (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_of_mem _ hq)))
                          have hc : ps = hoSW τ 0 (.loc 0) ∧ us = hoSW τ 0 (.loc 1) ∧
                              e = .app "Let" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 4),
                                .lam (hoSW τ 1 (.app "@apply" [.loc 7, .bvar 0]))] ∧
                              e' = .app "Let" [hoSW τ 0 (.loc 3), hoSW τ 0 (.loc 5),
                                .lam (hoSW τ 1 (.app "@apply" [.loc 8, .bvar 0]))] := by
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [List.map_cons, List.map_nil] at ihd ihv
                          refine .letE (ihd hΓ' kps kus hkps hkus) (ihv hΓ' kps kus hkps hkus) (L ++ List.range bound) fun k hk => ?_
                          have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                          have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                          have hb := hL k hbk hkL; dsimp only [M] at hb
                          simp only [List.map_cons, List.map_nil,
                            hoSW_updLoc_ne (by omega : 0 ≠ 6),
                            hoSW_updLoc_ne (by omega : 1 ≠ 6)] at hb
                          rw [openLam_hoSW_eta_updLoc τ (by omega : 7 ≠ 6),
                              openLam_hoSW_eta_updLoc τ (by omega : 8 ≠ 6)]
                          exact hb hΓ' kps kus hkps hkus
                        · -- ilvl/proj
                          obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact .proj (ih hΓ' kps kus hkps hkus)
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kps kus hps hus

/-- Cofinite structural alpha-equality modulo semantic universe-level equivalence (`Level.SemEq`). -/
inductive ExprLvlEq : TTerm → TTerm → Prop
  | refl (e : TTerm) : ExprLvlEq e e
  | sort {u v : TTerm} :
      (∀ ku kv, toKLevel? u = some ku → toKLevel? v = some kv → Level.SemEq ku kv) →
      ExprLvlEq (.app "Sort" [u]) (.app "Sort" [v])
  | const {c us vs : TTerm} :
      (∀ kus kvs, toKLevelList? us = some kus → toKLevelList? vs = some kvs →
        Forall2 Level.SemEq kus kvs) →
      ExprLvlEq (.app "Const" [c, us]) (.app "Const" [c, vs])
  | app {f1 a1 f2 a2 : TTerm} :
      ExprLvlEq f1 f2 → ExprLvlEq a1 a2 →
      ExprLvlEq (.app "App" [f1, a1]) (.app "App" [f2, a2])
  | lam {d1 b1 d2 b2 : TTerm} :
      ExprLvlEq d1 d2 → (L : List Nat) →
      (∀ k, k ∉ L →
        ExprLvlEq (openLam b1 (freshAtom k)) (openLam b2 (freshAtom k))) →
      ExprLvlEq (.app "Lam" [d1, .lam b1]) (.app "Lam" [d2, .lam b2])
  | pi {d1 b1 d2 b2 : TTerm} :
      ExprLvlEq d1 d2 → (L : List Nat) →
      (∀ k, k ∉ L →
        ExprLvlEq (openLam b1 (freshAtom k)) (openLam b2 (freshAtom k))) →
      ExprLvlEq (.app "Pi" [d1, .lam b1]) (.app "Pi" [d2, .lam b2])
  | letE {d1 v1 b1 d2 v2 b2 : TTerm} :
      ExprLvlEq d1 d2 → ExprLvlEq v1 v2 → (L : List Nat) →
      (∀ k, k ∉ L →
        ExprLvlEq (openLam b1 (freshAtom k)) (openLam b2 (freshAtom k))) →
      ExprLvlEq (.app "Let" [d1, v1, .lam b1]) (.app "Let" [d2, v2, .lam b2])
  | proj {I i s1 s2 : TTerm} :
      ExprLvlEq s1 s2 →
      ExprLvlEq (.app "Proj" [I, i, s1]) (.app "Proj" [I, i, s2])

/-- Exact soundness of `expr-lvl-eq` (`8` rules `eqv/refl..eqv/proj`, `lpRulesPart4` `11..18`). -/
theorem expr_lvl_eq_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e1 e2 : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "expr-lvl-eq" [e1, e2])) :
    ExprLvlEq e1 e2 := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "expr-lvl-eq" [e1, e2] => ExprLvlEq e1 e2
    | _ => True
  have hall : M Γ (.app "expr-lvl-eq" [e1, e2]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "expr-lvl-eq"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "expr-lvl-eq"
          · subst hh
            cases args with
            | cons e1 r1 => cases r1 with
              | cons e2 nil_ => cases nil_ with
                | nil =>
                    obtain ⟨rl, hrM, hi⟩ := step_part4 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [11, 12, 13, 14, 15, 16, 17, 18]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart4] at hrM
                    rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rcases hce with ⟨rfl, rfl⟩; exact .refl _
                    · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                      have hle := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hle
                      rcases hce with ⟨rfl, rfl⟩
                      exact .sort (fun ku kv hu hv => lvl_eq_sound hS hΓ' hu hv hle)
                    · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                      have hle := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hle
                      rcases hce with ⟨rfl, rfl⟩
                      exact .const (fun kus kvs hu hv => lvls_eq_sound hS hΓ' hu hv hle)
                    · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                      have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih1 ih2
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                      rcases hce with ⟨rfl, rfl⟩; exact .app (ih1 hΓ') (ih2 hΓ')
                    · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                      have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ihd
                      obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                        (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                      have hc : e1 = .app "Lam" [hoSW τ 0 (.loc 0), .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] ∧
                          e2 = .app "Lam" [hoSW τ 0 (.loc 2), .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))] := by
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact hce
                      rcases hc with ⟨rfl, rfl⟩
                      simp only [List.map_cons, List.map_nil] at ihd
                      refine .lam (ihd hΓ') (L ++ List.range bound) fun k hk => ?_
                      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                      have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                      have hb := hL k hbk hkL; dsimp only [M] at hb
                      simp only [List.map_cons, List.map_nil] at hb
                      rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 4),
                          openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 4)]
                      exact hb hΓ'
                    · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                      have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ihd
                      obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                        (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                      have hc : e1 = .app "Pi" [hoSW τ 0 (.loc 0), .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] ∧
                          e2 = .app "Pi" [hoSW τ 0 (.loc 2), .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))] := by
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact hce
                      rcases hc with ⟨rfl, rfl⟩
                      simp only [List.map_cons, List.map_nil] at ihd
                      refine .pi (ihd hΓ') (L ++ List.range bound) fun k hk => ?_
                      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                      have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                      have hb := hL k hbk hkL; dsimp only [M] at hb
                      simp only [List.map_cons, List.map_nil] at hb
                      rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 4),
                          openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 4)]
                      exact hb hΓ'
                    · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                      obtain ⟨ps2, hps2, hp3⟩ := inv_prem_atom hp2
                      have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                      have ihv := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_self))
                      dsimp only [PremHoldsCtx, M] at ihd ihv
                      obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp3
                        (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_of_mem _ hq)))
                      have hc : e1 = .app "Let" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1),
                            .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] ∧
                          e2 = .app "Let" [hoSW τ 0 (.loc 3), hoSW τ 0 (.loc 4),
                            .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] := by
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact hce
                      rcases hc with ⟨rfl, rfl⟩
                      simp only [List.map_cons, List.map_nil] at ihd ihv
                      refine .letE (ihd hΓ') (ihv hΓ') (L ++ List.range bound) fun k hk => ?_
                      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                      have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                      have hb := hL k hbk hkL; dsimp only [M] at hb
                      simp only [List.map_cons, List.map_nil] at hb
                      rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 6),
                          openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 6)]
                      exact hb hΓ'
                    · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                      have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                      rcases hce with ⟨rfl, rfl⟩; exact .proj (ih hΓ')
                | cons _ _ => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-! ## 3. Part 4c: Accessors & Safety Ordering (`lpRulesPart4` `19..25`) -/

theorem var_type_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {x T : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "var-type" [x, T])) :
    (∃ f, (f, .app "local-decl" [x, .app "cdecl" [T]]) ∈ Γ) ∨
    (∃ f v, (f, .app "local-decl" [x, .app "ldecl" [T, v]]) ∈ Γ) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part4 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [19, 20]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart4] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hld := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hld
    rcases hce with ⟨rfl, rfl⟩; exact .inl (local_decl_sound hS hld)
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hld := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hld
    rcases hce with ⟨rfl, rfl⟩
    obtain ⟨f, hf⟩ := local_decl_sound hS hld; exact .inr ⟨f, _, hf⟩

theorem const_sig_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {c s : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "const-sig" [c, s])) :
    store (.app "env-sig" [c, s]) ∨ ∃ f, (f, .app "tmp-sig" [c, s]) ∈ Γ := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part4 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [21, 22]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart4] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hs := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hs
    rcases hce with ⟨rfl, rfl⟩; exact .inl (env_sig_sound hΓ hs)
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hs := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hs
    rcases hce with ⟨rfl, rfl⟩; exact .inr (tmp_sig_sound hS hs)

theorem safety_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {csaf saf : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "safety-ok" [csaf, saf])) :
    csaf = .app "s-safe" [] ∨
    (csaf = .app "s-partial" [] ∧ saf ≠ .app "s-safe" []) ∨
    (csaf = .app "s-unsafe" [] ∧ saf = .app "s-unsafe" []) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part4 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [23, 24, 25]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart4] at hrM
  rcases hrM with rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl hce.1
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart4 24).isWild)
      (τ := τ) 0 (.loc 0) (by decide)
    dsimp only [ruleAt, lpRulesPart4] at hml; rw [hml] at hneq
    have hne := hoDiffers_ne_of_ground hneq
      (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) rfl
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne
    exact .inr (.inl ⟨hce.1, by rw [hce.2]; exact hne⟩)
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr hce)

/-! ## 4. Part 5: Policy Gates, Reserved `Quot.*` Names & `LParam` Context Installation -/

def nmEq : TTerm := mkKName (.mkSimple "Eq")
def nmIff : TTerm := mkKName (.mkSimple "Iff")
def nmNonempty : TTerm := mkKName (.mkSimple "Nonempty")
def nmPropext : TTerm := mkKName (.mkSimple "propext")
def nmChoice : TTerm := mkKName (.mkStr2 "Classical" "choice")
def nmQuot : TTerm := mkKName (.mkSimple "Quot")
def nmQuotMk : TTerm := mkKName (.mkStr2 "Quot" "mk")
def nmQuotLift : TTerm := mkKName (.mkStr2 "Quot" "lift")
def nmQuotInd : TTerm := mkKName (.mkStr2 "Quot" "ind")
def nmQuotSound : TTerm := mkKName (.mkStr2 "Quot" "sound")
def eProp : TTerm := .app "Sort" [.app "l-zero" []]
def app2T (f a b : TTerm) : TTerm := .app "App" [.app "App" [f, a], b]
def app3T (f a b c : TTerm) : TTerm := .app "App" [app2T f a b, c]

theorem bool_to_safety_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {b s : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-to-safety" [b, s])) :
    (b = .app "ff" [] ∧ s = .app "s-safe" []) ∨ (b = .app "tt" [] ∧ s = .app "s-unsafe" []) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [0, 1]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl <;>
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first | exact .inl hce | exact .inr hce

theorem policy_unsafe_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {isU allowU : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "policy-unsafe-ok" [isU, allowU])) :
    isU = .app "ff" [] ∨ (isU = .app "tt" [] ∧ allowU = .app "tt" []) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [2, 3]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl hce.1
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr hce

theorem policy_saf_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {saf allowU allowP : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "policy-saf-ok" [saf, allowU, allowP])) :
    saf = .app "s-safe" [] ∨
    (saf = .app "s-partial" [] ∧ allowP = .app "tt" []) ∨
    (saf = .app "s-unsafe" [] ∧ allowU = .app "tt" []) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [4, 5, 6]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl hce.1
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inl ⟨hce.1, hce.2.2⟩)
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr ⟨hce.1, hce.2.1⟩)

theorem nm_not_reserved_quot_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-not-reserved-quot" [nm])) :
    (∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuot, qk])) ∨
    (store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
     nm ≠ nmQuot ∧ nm ≠ nmQuotMk ∧ nm ≠ nmQuotLift ∧ nm ≠ nmQuotInd) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [9, 10]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, τ, _, _, hcs, _, hpi, _⟩ := hi; cases hcs
    obtain ⟨hno, _⟩ := inv_prem_absent hpi
    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart5 9).isWild τ) 0
        (.app "env-quot" [nmQuot, .loc 0]) =
        .app "env-quot" [nmQuot, .loc 0] := by
      have hw0 : (ruleAt lpRulesPart5 9).isWild 0 = true := by decide
      dsimp only [ruleAt, lpRulesPart5] at hw0 ⊢
      simp [nmQuot, KName.mkSimple, mkKName, hoSW, hoSWAppFrom, hoSWList, hoSWKey,
        hoMaskWilds, hoTermOfKey, hw0]
    exact .inl (absent_bin_wild_sound (head := "env-quot") (by decide) (by decide)
      ⟨rfl, rfl, rfl⟩ hpat hno)
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
    obtain ⟨hn1, hp2⟩ := inv_prem_neq hp1
    obtain ⟨hn2, hp3⟩ := inv_prem_neq hp2
    obtain ⟨hn3, hp4⟩ := inv_prem_neq hp3
    obtain ⟨hn4, hnil⟩ := inv_prem_neq hp4
    rw [inv_prem_nil hnil] at hps1
    have hq := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart5 10).isWild)
      (τ := τ) 0 (.loc 0) (by decide)
    dsimp only [ruleAt, lpRulesPart5] at hml
    have hnu := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))
    have e1 := hoDiffers_ne_of_ground (hml ▸ hn1) hnu rfl
    have e2 := hoDiffers_ne_of_ground (hml ▸ hn2) hnu rfl
    have e3 := hoDiffers_ne_of_ground (hml ▸ hn3) hnu rfl
    have e4 := hoDiffers_ne_of_ground (hml ▸ hn4) hnu rfl
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hq e1 e2 e3 e4
    rw [hce]
    exact .inr ⟨env_quot_sound hΓ hq, e1, e2, e3, e4⟩

theorem nms_not_reserved_quot_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ns : TTerm} {nsL : List TTerm}
    (hns : toTList? ns = some nsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nms-not-reserved-quot" [ns])) :
    ∀ n ∈ nsL,
      (∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuot, qk])) ∨
      (store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
       n ≠ nmQuot ∧ n ≠ nmQuotMk ∧ n ≠ nmQuotLift ∧ n ≠ nmQuotInd) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nms-not-reserved-quot" [ns] =>
        ∀ nsL, toTList? ns = some nsL → ∀ n ∈ nsL,
          (∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuot, qk])) ∨
          (store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
           n ≠ nmQuot ∧ n ≠ nmQuotMk ∧ n ≠ nmQuotLift ∧ n ≠ nmQuotInd)
    | _ => True
  have hall : M Γ (.app "nms-not-reserved-quot" [ns]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "nms-not-reserved-quot"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nms-not-reserved-quot"
          · subst hh
            cases args with
            | cons ns nil_ => cases nil_ with
              | nil =>
                  intro nsL hnsL
                  obtain ⟨rl, hrM, hi⟩ := step_part5 hS hr hcj (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (ks := [11, 12]) (by decide)
                  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                  dsimp only [ruleAt, lpRulesPart5] at hrM
                  rcases hrM with rfl | rfl
                  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                    rw [hce] at hnsL; simp [toTList?] at hnsL; subst hnsL
                    intro _ hm; exact nomatch hm
                  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                    obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                    obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                    rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                    have h1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                    have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                    dsimp only [PremHoldsCtx, M] at ih
                    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 ih
                    rw [hce] at hnsL; simp only [toTList?, Option.map_eq_some_iff] at hnsL
                    obtain ⟨tl, htl, rfl⟩ := hnsL
                    intro n hn; rcases List.mem_cons.mp hn with rfl | hm
                    · exact nm_not_reserved_quot_sound hS hΓ' h1
                    · exact ih hΓ' tl htl n hm
              | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nsL hns

/-- Context obtained by installing a list of universe parameters under family `"LParam"`. -/
def pushLParams : List TTerm → TCtx → TCtx
  | [], Γ => Γ
  | p :: ps, Γ => pushLParams ps (("LParam", .app "lparam-in" [p]) :: Γ)

theorem ctxOnlyFamHeads_pushLParams : ∀ (ps : List TTerm) {Γ},
    CtxOnlyFamHeads Γ → CtxOnlyFamHeads (pushLParams ps Γ)
  | [], _, hΓ => hΓ
  | _ :: ps, _, hΓ => ctxOnlyFamHeads_pushLParams ps (ctxOnlyFamHeads_cons hΓ (by decide))

theorem check_type_in_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ps ty u : TTerm} {psL : List TTerm}
    (hps : toTList? ps = some psL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "check-type-in" [ps, ty, u])) :
    SDerivable (LeanTheory maxNat store) (pushLParams psL Γ) (.app "ensure-sort" [ty, u]) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "check-type-in" [ps, ty, u] =>
        ∀ psL, toTList? ps = some psL →
          SDerivable (LeanTheory maxNat store) (pushLParams psL Γ) (.app "ensure-sort" [ty, u])
    | _ => True
  have hall : M Γ (.app "check-type-in" [ps, ty, u]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "check-type-in"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "check-type-in"
          · subst hh
            cases args with
            | cons ps r1 => cases r1 with
              | cons ty r2 => cases r2 with
                | cons u nil_ => cases nil_ with
                  | nil =>
                      intro psL hpsL
                      obtain ⟨rl, hrM, hi⟩ := step_part5 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [33, 34]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart5] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                        have hes := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hes
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp [toTList?] at hpsL; subst hpsL; exact hes
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨ib, ips, hps, hsub, hnil⟩ := inv_prem_with hpi
                        rw [inv_prem_nil hnil, List.append_nil] at hps
                        obtain ⟨ps1, hps1, hnil1⟩ := inv_prem_atom hsub
                        rw [inv_prem_nil hnil1] at hps1
                        rw [hps1, List.map_cons, List.map_nil] at hps
                        have ih := hhold _ (hps ▸ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M, lpFamHead] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hpsL
                        obtain ⟨tl, htl, rfl⟩ := hpsL
                        exact ih (ctxOnlyFamHeads_cons hΓ' (by decide)) tl htl
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ psL hps

theorem check_def_in_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ps ty val u : TTerm} {psL : List TTerm}
    (hps : toTList? ps = some psL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "check-def-in" [ps, ty, val, u])) :
    SDerivable (LeanTheory maxNat store) (pushLParams psL Γ) (.app "ensure-sort" [ty, u]) ∧
    SDerivable (LeanTheory maxNat store) (pushLParams psL Γ) (.app "check-ty" [val, ty]) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "check-def-in" [ps, ty, val, u] =>
        ∀ psL, toTList? ps = some psL →
          SDerivable (LeanTheory maxNat store) (pushLParams psL Γ) (.app "ensure-sort" [ty, u]) ∧
          SDerivable (LeanTheory maxNat store) (pushLParams psL Γ) (.app "check-ty" [val, ty])
    | _ => True
  have hall : M Γ (.app "check-def-in" [ps, ty, val, u]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "check-def-in"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "check-def-in"
          · subst hh
            cases args with
            | cons ps r1 => cases r1 with
              | cons ty r2 => cases r2 with
                | cons val r3 => cases r3 with
                  | cons u nil_ => cases nil_ with
                    | nil =>
                        intro psL hpsL
                        obtain ⟨rl, hrM, hi⟩ := step_part5 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [35, 36]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart5] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have hes := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have hct := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hes hct
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp [toTList?] at hpsL; subst hpsL; exact ⟨hes, hct⟩
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ib, ips, hps, hsub, hnil⟩ := inv_prem_with hpi
                          rw [inv_prem_nil hnil, List.append_nil] at hps
                          obtain ⟨ps1, hps1, hnil1⟩ := inv_prem_atom hsub
                          rw [inv_prem_nil hnil1] at hps1
                          rw [hps1, List.map_cons, List.map_nil] at hps
                          have ih := hhold _ (hps ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M, lpFamHead] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [toTList?, Option.map_eq_some_iff] at hpsL
                          obtain ⟨tl, htl, rfl⟩ := hpsL
                          exact ih (ctxOnlyFamHeads_cons hΓ' (by decide)) tl htl
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ psL hps

/-! ## 5. Part 5: Exact Syntactic Canonical Schemas (`Eq`, `Iff`, `Nonempty`, Std Axioms, `Quot.*`) -/

/-- Exact syntactic non-dependent arrow predicate `ty = Pi dom (_. cod)`. -/
def IsArrTo (ty dom cod : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [dom, .lam b] ∧ ∀ u, openLam b u = cod

/-- Exact syntactic binary relation predicate `ty = a → a → Prop`. -/
def IsRelTy (a ty : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [a, .lam b] ∧ ∃ r, (∀ u, openLam b u = r) ∧ IsArrTo r a eProp

/-- Helper: unpack `(lam-is-const fn (some r))` into `∃ body, fn = .lam body ∧ ∀ u, openLam body u = r`. -/
private theorem lam_is_const_some {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {fn r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lam-is-const" [fn, .app "some" [r]])) :
    ∃ body, fn = .lam body ∧ ∀ u, openLam body u = r := by
  rcases lam_is_const_sound hS hΓ hd with ⟨body, c, hfn, hsome, hconst⟩ | hnone
  · have hrc : r = c := (List.cons.inj (Term.app.inj hsome).2).1
    exact ⟨body, hfn, hrc.symm ▸ hconst⟩
  · exact absurd (Term.app.inj hnone).1 (by decide)

/-- Helper: `term-eq e1 e2` proves exact syntactic equality `e1 = e2` (no level normalization). -/
theorem term_eq_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e1 e2 : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "term-eq" [e1, e2])) :
    e1 = e2 := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [37]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  exact hce.1.trans hce.2.symm

theorem is_arr_to_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ty dom cod : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-arr-to" [ty, dom, cod])) :
    IsArrTo ty dom cod := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [38]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
  have hlic := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have hteq := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hlic hteq
  obtain ⟨body, hfn, hconst⟩ := lam_is_const_some hS hΓ hlic
  have heq := term_eq_sound hS hΓ hteq
  rcases hce with ⟨rfl, rfl, rfl⟩
  rw [hfn]; exact ⟨body, rfl, fun u => (hconst u).trans heq⟩

theorem is_rel_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a ty : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-rel-ty" [a, ty])) :
    IsRelTy a ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [39]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
  have hlic := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have harr := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hlic harr
  obtain ⟨body, hfn, hconst⟩ := lam_is_const_some hS hΓ hlic
  rcases hce with ⟨rfl, rfl⟩
  rw [hfn]; exact ⟨body, rfl, _, hconst, is_arr_to_sound hS hΓ harr⟩

/-- Exact syntactic schema of `Eq : Π (α : Sort u), α → α → Prop`. -/
def IsEqTy (u ty : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [.app "Sort" [u], .lam b] ∧
    ∃ L : List Nat, ∀ ka, ka ∉ L → IsRelTy (freshAtom ka) (openLam b (freshAtom ka))

/-- Exact syntactic schema of `Eq.refl : Π (α : Sort u) (x : α), Eq.{u} α x x`. -/
def IsEqReflTy (u ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [.app "Sort" [u], .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ bx, openLam ba (freshAtom ka) = .app "Pi" [freshAtom ka, .lam bx] ∧
        ∃ Lx : List Nat, ∀ kx, kx ∉ Lx →
          openLam bx (freshAtom kx) =
            app3T (.app "Const" [nmEq, mkTList [u]]) (freshAtom ka) (freshAtom kx) (freshAtom kx)

/-- Exact syntactic schema of `Iff : Prop → Prop → Prop`. -/
def IsIffTy (ty : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [eProp, .lam b] ∧ ∃ r, (∀ u, openLam b u = r) ∧ IsArrTo r eProp eProp

/-- Exact syntactic schema of `Iff.intro : Π (a b : Prop), (a → b) → (b → a) → Iff a b`. -/
def IsIffIntroTy (ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [eProp, .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ bb, openLam ba (freshAtom ka) = .app "Pi" [eProp, .lam bb] ∧
        ∃ Lb : List Nat, ∀ kb, kb ∉ Lb →
          ∃ d1 b1 t2 d2 b2,
            openLam bb (freshAtom kb) = .app "Pi" [d1, .lam b1] ∧
            IsArrTo d1 (freshAtom ka) (freshAtom kb) ∧
            (∀ u, openLam b1 u = t2) ∧
            t2 = .app "Pi" [d2, .lam b2] ∧
            IsArrTo d2 (freshAtom kb) (freshAtom ka) ∧
            ∀ u, openLam b2 u = app2T (.app "Const" [nmIff, .app "nil" []]) (freshAtom ka) (freshAtom kb)

/-- Exact syntactic schema of `Nonempty : Sort u → Prop`. -/
def IsNonemptyTy (u ty : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [.app "Sort" [u], .lam b] ∧ ∀ x, openLam b x = eProp

/-- Exact syntactic schema of `Nonempty.intro : Π (α : Sort u), α → Nonempty.{u} α`. -/
def IsNonemptyIntroTy (u ty : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [.app "Sort" [u], .lam b] ∧
    ∃ L : List Nat, ∀ ka, ka ∉ L →
      IsArrTo (openLam b (freshAtom ka)) (freshAtom ka)
        (.app "App" [.app "Const" [nmNonempty, mkTList [u]], freshAtom ka])

/-- Exact syntactic schema of `propext : Π (a b : Prop), Iff a b → Eq.{1} Prop a b`. -/
def IsPropextTy (ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [eProp, .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ bb, openLam ba (freshAtom ka) = .app "Pi" [eProp, .lam bb] ∧
        ∃ Lb : List Nat, ∀ kb, kb ∉ Lb →
          IsArrTo (openLam bb (freshAtom kb))
            (app2T (.app "Const" [nmIff, .app "nil" []]) (freshAtom ka) (freshAtom kb))
            (app3T (.app "Const" [nmEq, mkTList [.app "l-succ" [.app "l-zero" []]]])
              eProp (freshAtom ka) (freshAtom kb))

/-- Exact syntactic schema of `Classical.choice : Π (α : Sort u), Nonempty.{u} α → α`. -/
def IsChoiceTy (u ty : TTerm) : Prop :=
  ∃ b, ty = .app "Pi" [.app "Sort" [u], .lam b] ∧
    ∃ L : List Nat, ∀ ka, ka ∉ L →
      IsArrTo (openLam b (freshAtom ka))
        (.app "App" [.app "Const" [nmNonempty, mkTList [u]], freshAtom ka]) (freshAtom ka)

/-- Exact syntactic schema of `Quot.sound`. -/
def IsQuotSoundTy (u ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [.app "Sort" [u], .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ dr br, openLam ba (freshAtom ka) = .app "Pi" [dr, .lam br] ∧
        IsRelTy (freshAtom ka) dr ∧
        ∃ Lr : List Nat, ∀ kr, kr ∉ Lr →
          ∃ bx, openLam br (freshAtom kr) = .app "Pi" [freshAtom ka, .lam bx] ∧
            ∃ Lx : List Nat, ∀ kx, kx ∉ Lx →
              ∃ by_, openLam bx (freshAtom kx) = .app "Pi" [freshAtom ka, .lam by_] ∧
                ∃ Ly : List Nat, ∀ ky, ky ∉ Ly →
                  IsArrTo (openLam by_ (freshAtom ky))
                    (app2T (freshAtom kr) (freshAtom kx) (freshAtom ky))
                    (app3T (.app "Const" [nmEq, mkTList [u]])
                      (app2T (.app "Const" [nmQuot, mkTList [u]]) (freshAtom ka) (freshAtom kr))
                      (app3T (.app "Const" [nmQuotMk, mkTList [u]]) (freshAtom ka) (freshAtom kr) (freshAtom kx))
                      (app3T (.app "Const" [nmQuotMk, mkTList [u]]) (freshAtom ka) (freshAtom kr) (freshAtom ky)))

theorem is_eq_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-eq-ty" [u, ty])) :
    IsEqTy u ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [40]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : u = hoSW τ 0 (.loc 2) ∧
      ty = .app "Pi" [.app "Sort" [hoSW τ 0 (.loc 2)], .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact hce
  rcases hc with ⟨rfl, rfl⟩
  refine ⟨_, rfl, cofinite_of_above bound L fun ka hbk hka => ?_⟩
  have h := hL ka hbk hka; simp only [List.map_cons, List.map_nil, hoSW_updLoc_eq] at h
  rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
  exact is_rel_ty_sound hS hΓ h

theorem is_eq_refl_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-eq-refl-ty" [u, ty])) :
    IsEqReflTy u ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [41]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : u = hoSW τ 0 (.loc 1) ∧
      ty = .app "Pi" [.app "Sort" [hoSW τ 0 (.loc 1)], .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact hce
  rcases hc with ⟨rfl, rfl⟩
  refine ⟨_, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩
  have h1 := hLa ka hbk hka
  simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 0), hoSW_updLoc_eq] at h1
  rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 0)]
  obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [42]) (by decide) h1
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
  subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
  obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
  obtain ⟨⟨Lx, hLx⟩, _⟩ := inv_prem_fresh_atom hpi1 (sprem_to_holds hp1)
  have hc1 : hoSW τ 0 (.loc 1) = hoSW τ1 0 (.loc 2) ∧ freshAtom ka = hoSW τ1 0 (.loc 3) ∧
      hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 2, .loc 0]) =
        .app "Pi" [hoSW τ1 0 (.loc 3), .lam (hoSW τ1 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1
    exact ⟨hce1.1, hce1.2.1, hce1.2.2⟩
  rcases hc1 with ⟨hu1, ha1, hty1⟩
  refine ⟨_, by rw [hty1, ← ha1], cofinite_of_above b1 Lx fun kx hbkx hkx => ?_⟩
  have hx := hLx kx hbkx hkx
  simp only [List.map_cons, List.map_nil] at hx
  have hte := term_eq_sound hS hΓ hx
  rw [openLam_hoSW_eta_updLoc τ1 (by omega : 1 ≠ 0), hte]
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
    updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_ne (by omega : 3 ≠ 0),
    updLoc_vLocal_eq, hoLift] at hu1 ha1 ⊢
  rw [← hu1, ← ha1]; rfl

/-- Exact canonical `Eq` + `Eq.refl` prerequisite in `store` (including `isRec = isUnsafe = isReflexive = ff`). -/
def HasCanonicalEq (store : TTerm → Prop) : Prop :=
  ∃ u ety rnm u' rty,
    store (.app "env-ind" [nmEq,
      .app "ind-entry" [.app "ihdr" [nmEq, mkTList [u], ety],
        .app "ind-counts" [.code 2, .code 1, .code 0],
        .app "imeta" [mkTList [nmEq], mkTList [rnm],
          .app "ind-flags" [.app "ff" [], .app "ff" [], .app "ff" []]]]]) ∧
    store (.app "env-ctor" [rnm,
      .app "ctor-entry" [.app "ihdr" [rnm, mkTList [u'], rty],
        nmEq, .app "cinfo" [.code 0, .app "pair" [.code 2, .code 0], .app "ff" []]]]) ∧
    IsEqTy (.app "l-param" [u]) ety ∧
    IsEqReflTy (.app "l-param" [u']) rty

theorem quot_prereq_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {x : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "quot-prereq-ok" [x])) :
    HasCanonicalEq store := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [43]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, _⟩ := hi; cases hcs
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hp3
  rw [inv_prem_nil hnil] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  have h1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have h2 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h4 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at h1 h2 h3 h4
  exact ⟨_, _, _, _, _, env_ind_sound hΓ h1, env_ctor_sound hΓ h2,
    is_eq_ty_sound hS hΓ h3, is_eq_refl_ty_sound hS hΓ h4⟩

/-- Exact canonical `Iff` + `Iff.intro` prerequisite in `store`. -/
def HasCanonicalIff (store : TTerm → Prop) : Prop :=
  ∃ ity inm icty,
    store (.app "env-ind" [nmIff,
      .app "ind-entry" [.app "ihdr" [nmIff, .app "nil" [], ity],
        .app "ind-counts" [.code 2, .code 0, .code 0],
        .app "imeta" [mkTList [nmIff], mkTList [inm],
          .app "ind-flags" [.app "ff" [], .app "ff" [], .app "ff" []]]]]) ∧
    store (.app "env-ctor" [inm,
      .app "ctor-entry" [.app "ihdr" [inm, .app "nil" [], icty],
        nmIff, .app "cinfo" [.code 0, .app "pair" [.code 2, .code 2], .app "ff" []]]]) ∧
    IsIffTy ity ∧ IsIffIntroTy icty

theorem is_iff_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-iff-ty" [ty])) :
    IsIffTy ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [14]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
  have hlic := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have harr := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hlic harr
  obtain ⟨body, hfn, hconst⟩ := lam_is_const_some hS hΓ hlic
  rw [hce, hfn]; exact ⟨body, rfl, _, hconst, is_arr_to_sound hS hΓ harr⟩

theorem is_iff_intro_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-iff-intro-ty" [ty])) :
    IsIffIntroTy ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [15]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : ty = .app "Pi" [eProp, .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce; exact hce
  rw [hc]; refine ⟨_, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩
  have h1 := hLa ka hbk hka; simp only [List.map_cons, List.map_nil, hoSW_updLoc_eq] at h1
  rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
  obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [16]) (by decide) h1
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
  subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
  obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
  obtain ⟨⟨Lb, hLb⟩, _⟩ := inv_prem_fresh_atom hpi1 (sprem_to_holds hp1)
  have hc1 : freshAtom ka = hoSW τ1 0 (.loc 1) ∧
      hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 1, .loc 0]) =
        .app "Pi" [eProp, .lam (hoSW τ1 1 (.app "@apply" [.loc 2, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1; exact hce1
  rcases hc1 with ⟨ha1, hty1⟩
  refine ⟨_, hty1, cofinite_of_above b1 Lb fun kb hbkb hkb => ?_⟩
  have h2 := hLb kb hbkb hkb
  simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 0), hoSW_updLoc_eq] at h2
  rw [openLam_hoSW_eta_updLoc τ1 (by omega : 2 ≠ 0)]
  obtain ⟨rl2, hrM2, _, hi2, hceq2, hp2⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [17]) (by decide) h2
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM2
  subst hrM2; dsimp only [ruleAt, lpRulesPart5] at hi2
  obtain ⟨_, _, _, _, hcs2, _, hpi2, hce2⟩ := hi2; cases hcs2; rw [hceq2] at hce2
  obtain ⟨p21, hp21, q21⟩ := inv_prem_atom hpi2
  obtain ⟨p22, hp22, q22⟩ := inv_prem_atom q21
  obtain ⟨p23, hp23, q2n⟩ := inv_prem_atom q22
  rw [inv_prem_nil q2n] at hp23; rw [hp23] at hp22; rw [hp22] at hp21
  have harr1 := sprem_req (hp2 _ (hp21 ▸ List.mem_cons_self))
  have hlic1 := sprem_req (hp2 _ (hp21 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_req (hp2 _ (hp21 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce2 harr1 hlic1 h3
  obtain ⟨body1, hfn1, hconst1⟩ := lam_is_const_some hS hΓ hlic1
  obtain ⟨rl3, hrM3, _, hi3, hceq3, hp3⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [18]) (by decide) h3
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM3
  subst hrM3; dsimp only [ruleAt, lpRulesPart5] at hi3
  obtain ⟨_, _, _, _, hcs3, _, hpi3, hce3⟩ := hi3; cases hcs3; rw [hceq3] at hce3
  obtain ⟨p31, hp31, q31⟩ := inv_prem_atom hpi3
  obtain ⟨p32, hp32, q32⟩ := inv_prem_atom q31
  obtain ⟨p33, hp33, q3n⟩ := inv_prem_atom q32
  rw [inv_prem_nil q3n] at hp33; rw [hp33] at hp32; rw [hp32] at hp31
  have harr2 := sprem_req (hp3 _ (hp31 ▸ List.mem_cons_self))
  have hlic2 := sprem_req (hp3 _ (hp31 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  have hte := sprem_req (hp3 _ (hp31 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce3 harr2 hlic2 hte
  obtain ⟨body2, hfn2, hconst2⟩ := lam_is_const_some hS hΓ hlic2
  have hret := term_eq_sound hS hΓ hte
  rcases hce2 with ⟨ha2, hb2, hty2⟩
  rcases hce3 with ⟨ha3, hb3, hty3⟩
  have hka_eq : freshAtom ka = _ := ha1.trans ha2
  simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte]
  rw [hty2, hfn1]
  refine ⟨_, body1, _, _, body2, rfl,
    by rw [hka_eq, hb2]; exact is_arr_to_sound hS hΓ harr1,
    hconst1,
    by rw [hty3, hfn2],
    by rw [hka_eq, hb2, ha3, hb3]; exact is_arr_to_sound hS hΓ harr2,
    fun u => by rw [hconst2 u, hret, ← ha3, ← hb3, ← hka_eq, ← hb2]; rfl⟩

theorem iff_prereq_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {x : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "iff-prereq-ok" [x])) :
    HasCanonicalIff store := by
  obtain ⟨rl, hrM, _, hi, _, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [13]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, _⟩ := hi; cases hcs
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hp3
  rw [inv_prem_nil hnil] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  have h1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have h2 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h4 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at h1 h2 h3 h4
  exact ⟨_, _, _, env_ind_sound hΓ h1, env_ctor_sound hΓ h2,
    is_iff_ty_sound hS hΓ h3, is_iff_intro_ty_sound hS hΓ h4⟩

/-- Exact canonical `Nonempty` + `Nonempty.intro` prerequisite in `store`. -/
def HasCanonicalNonempty (store : TTerm → Prop) : Prop :=
  ∃ u nty nnm u' ncty,
    store (.app "env-ind" [nmNonempty,
      .app "ind-entry" [.app "ihdr" [nmNonempty, mkTList [u], nty],
        .app "ind-counts" [.code 1, .code 0, .code 0],
        .app "imeta" [mkTList [nmNonempty], mkTList [nnm],
          .app "ind-flags" [.app "ff" [], .app "ff" [], .app "ff" []]]]]) ∧
    store (.app "env-ctor" [nnm,
      .app "ctor-entry" [.app "ihdr" [nnm, mkTList [u'], ncty],
        nmNonempty, .app "cinfo" [.code 0, .app "pair" [.code 1, .code 1], .app "ff" []]]]) ∧
    IsNonemptyTy (.app "l-param" [u]) nty ∧
    IsNonemptyIntroTy (.app "l-param" [u']) ncty

theorem is_ne_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-ne-ty" [u, ty])) :
    IsNonemptyTy u ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [20]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
  have hlic := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have hte := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hlic hte
  obtain ⟨body, hfn, hconst⟩ := lam_is_const_some hS hΓ hlic
  have heq := term_eq_sound hS hΓ hte
  rcases hce with ⟨rfl, rfl⟩
  rw [hfn]; exact ⟨body, rfl, fun x => (hconst x).trans heq⟩

theorem is_ne_intro_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-ne-intro-ty" [u, ty])) :
    IsNonemptyIntroTy u ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [21]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : u = hoSW τ 0 (.loc 2) ∧
      ty = .app "Pi" [.app "Sort" [hoSW τ 0 (.loc 2)], .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce; exact hce
  rcases hc with ⟨rfl, rfl⟩
  refine ⟨_, rfl, cofinite_of_above bound L fun ka hbk hka => ?_⟩
  have h := hL ka hbk hka
  simp only [List.map_cons, List.map_nil] at h
  have ha := is_arr_to_sound hS hΓ h
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
    updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_eq, hoLift] at ha
  rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
  exact ha

theorem nonempty_prereq_ok_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {x : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nonempty-prereq-ok" [x])) :
    HasCanonicalNonempty store := by
  obtain ⟨rl, hrM, _, hi, _, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [19]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, _⟩ := hi; cases hcs
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hp3
  rw [inv_prem_nil hnil] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  have h1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
  have h2 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h4 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at h1 h2 h3 h4
  exact ⟨_, _, _, _, _, env_ind_sound hΓ h1, env_ctor_sound hΓ h2,
    is_ne_ty_sound hS hΓ h3, is_ne_intro_ty_sound hS hΓ h4⟩

theorem is_propext_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-propext-ty" [ty])) :
    IsPropextTy ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [26]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : ty = .app "Pi" [eProp, .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce; exact hce
  rw [hc]; refine ⟨_, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩
  have h1 := hLa ka hbk hka; simp only [List.map_cons, List.map_nil, hoSW_updLoc_eq] at h1
  rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
  obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [27]) (by decide) h1
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
  subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
  obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
  obtain ⟨⟨Lb, hLb⟩, _⟩ := inv_prem_fresh_atom hpi1 (sprem_to_holds hp1)
  have hc1 : freshAtom ka = hoSW τ1 0 (.loc 2) ∧
      hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 1, .loc 0]) =
        .app "Pi" [eProp, .lam (hoSW τ1 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1; exact hce1
  rcases hc1 with ⟨ha1, hty1⟩
  refine ⟨_, hty1, cofinite_of_above b1 Lb fun kb hbkb hkb => ?_⟩
  have h2 := hLb kb hbkb hkb; simp only [List.map_cons, List.map_nil] at h2
  have ha := is_arr_to_sound hS hΓ h2
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
    updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_eq, hoLift] at ha1 ha
  rw [openLam_hoSW_eta_updLoc τ1 (by omega : 1 ≠ 0), ha1]
  exact ha

theorem is_choice_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-choice-ty" [u, ty])) :
    IsChoiceTy u ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [28]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : u = hoSW τ 0 (.loc 2) ∧
      ty = .app "Pi" [.app "Sort" [hoSW τ 0 (.loc 2)], .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce; exact hce
  rcases hc with ⟨rfl, rfl⟩
  refine ⟨_, rfl, cofinite_of_above bound L fun ka hbk hka => ?_⟩
  have h := hL ka hbk hka; simp only [List.map_cons, List.map_nil] at h
  have ha := is_arr_to_sound hS hΓ h
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
    updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_eq, hoLift] at ha
  rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
  exact ha

theorem is_qsound_ty_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u ty : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-qsound-ty" [u, ty])) :
    IsQuotSoundTy u ty := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [29]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart5] at hi
  obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
  have hc : u = hoSW τ 0 (.loc 1) ∧
      ty = .app "Pi" [.app "Sort" [hoSW τ 0 (.loc 1)], .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce; exact hce
  rcases hc with ⟨rfl, rfl⟩
  refine ⟨_, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩
  have h1 := hLa ka hbk hka
  simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 0), hoSW_updLoc_eq] at h1
  rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 0)]
  -- is-qsound-1 (30)
  obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [30]) (by decide) h1
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
  subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
  obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
  obtain ⟨p11, hp11, q11⟩ := inv_prem_atom hpi1
  have hrel := sprem_req (hp1 _ (hp11 ▸ List.mem_cons_self))
  obtain ⟨⟨Lr, hLr⟩, _⟩ := inv_prem_fresh_atom q11
    (fun q hq => sprem_to_holds hp1 q (hp11 ▸ List.mem_cons_of_mem _ hq))
  have hc1 : hoSW τ 0 (.loc 1) = hoSW τ1 0 (.loc 3) ∧ freshAtom ka = hoSW τ1 0 (.loc 0) ∧
      hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 2, .loc 0]) =
        .app "Pi" [hoSW τ1 0 (.loc 1), .lam (hoSW τ1 1 (.app "@apply" [.loc 4, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1; exact ⟨hce1.1, hce1.2.1, hce1.2.2⟩
  rcases hc1 with ⟨hu1, ha1, hty1⟩
  simp only [List.map_cons, List.map_nil] at hrel
  refine ⟨_, _, hty1, by rw [ha1]; exact is_rel_ty_sound hS hΓ hrel,
    cofinite_of_above b1 Lr fun kr hbkr hkr => ?_⟩
  have h2 := hLr kr hbkr hkr
  simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 3 ≠ 2),
    hoSW_updLoc_ne (by omega : 0 ≠ 2), hoSW_updLoc_eq] at h2
  rw [openLam_hoSW_eta_updLoc τ1 (by omega : 4 ≠ 2)]
  -- is-qsound-2 (31)
  obtain ⟨rl2, hrM2, _, hi2, hceq2, hp2⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [31]) (by decide) h2
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM2
  subst hrM2; dsimp only [ruleAt, lpRulesPart5] at hi2
  obtain ⟨_, τ2, b2, _, hcs2, _, hpi2, hce2⟩ := hi2; cases hcs2; rw [hceq2] at hce2
  obtain ⟨⟨Lx, hLx⟩, _⟩ := inv_prem_fresh_atom hpi2 (sprem_to_holds hp2)
  have hc2 : hoSW τ1 0 (.loc 3) = hoSW τ2 0 (.loc 1) ∧ hoSW τ1 0 (.loc 0) = hoSW τ2 0 (.loc 2) ∧
      freshAtom kr = hoSW τ2 0 (.loc 3) ∧
      hoSW (updLoc τ1 2 (freshAtom kr)) 0 (.app "@apply" [.loc 4, .loc 2]) =
        .app "Pi" [hoSW τ2 0 (.loc 2), .lam (hoSW τ2 1 (.app "@apply" [.loc 4, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce2
    exact ⟨hce2.1, hce2.2.1, hce2.2.2.1, hce2.2.2.2⟩
  rcases hc2 with ⟨hu2, ha2, hr2, hty2⟩
  refine ⟨_, by rw [hty2, ← ha2, ← ha1], cofinite_of_above b2 Lx fun kx hbkx hkx => ?_⟩
  have h3 := hLx kx hbkx hkx
  simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 0),
    hoSW_updLoc_ne (by omega : 2 ≠ 0), hoSW_updLoc_ne (by omega : 3 ≠ 0), hoSW_updLoc_eq] at h3
  rw [openLam_hoSW_eta_updLoc τ2 (by omega : 4 ≠ 0)]
  -- is-qsound-3 (32)
  obtain ⟨rl3, hrM3, _, hi3, hceq3, hp3⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [32]) (by decide) h3
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM3
  subst hrM3; dsimp only [ruleAt, lpRulesPart5] at hi3
  obtain ⟨_, τ3, b3, _, hcs3, _, hpi3, hce3⟩ := hi3; cases hcs3; rw [hceq3] at hce3
  obtain ⟨⟨Ly, hLy⟩, _⟩ := inv_prem_fresh_atom hpi3 (sprem_to_holds hp3)
  have hc3 : hoSW τ2 0 (.loc 1) = hoSW τ3 0 (.loc 4) ∧ hoSW τ2 0 (.loc 2) = hoSW τ3 0 (.loc 5) ∧
      hoSW τ2 0 (.loc 3) = hoSW τ3 0 (.loc 2) ∧ freshAtom kx = hoSW τ3 0 (.loc 3) ∧
      hoSW (updLoc τ2 0 (freshAtom kx)) 0 (.app "@apply" [.loc 4, .loc 0]) =
        .app "Pi" [hoSW τ3 0 (.loc 5), .lam (hoSW τ3 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce3
    exact ⟨hce3.1, hce3.2.1, hce3.2.2.1, hce3.2.2.2.1, hce3.2.2.2.2⟩
  rcases hc3 with ⟨hu3, ha3, hr3, hx3, hty3⟩
  refine ⟨_, by rw [hty3, ← ha3, ← ha2, ← ha1], cofinite_of_above b3 Ly fun ky hbky hky => ?_⟩
  have h4 := hLy ky hbky hky; simp only [List.map_cons, List.map_nil] at h4
  have harr := is_arr_to_sound hS hΓ h4
  rw [openLam_hoSW_eta_updLoc τ3 (by omega : 1 ≠ 0)]
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
    updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_ne (by omega : 3 ≠ 0),
    updLoc_vLocal_ne (by omega : 4 ≠ 0), updLoc_vLocal_ne (by omega : 5 ≠ 0),
    updLoc_vLocal_eq, hoLift] at hu1 hu2 hu3 ha1 ha2 ha3 hr2 hr3 hx3 harr ⊢
  simp only [app2T, app3T, nmEq, nmQuot, nmQuotMk, mkKName, KName.mkSimple, KName.mkStr2, mkTList]
  rw [hu1, hu2, hu3, ha1, ha2, ha3, hr2, hr3, hx3]
  exact harr

/-- Exact soundness of `std-ax-schema-ok` (`sax/pe`, `sax/ch`, `sax/qs`, `sax/oth`, `22..25`). -/
theorem std_ax_schema_ok_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm lps ty : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "std-ax-schema-ok" [nm, lps, ty])) :
    (nm = nmPropext ∧ lps = .app "nil" [] ∧ HasCanonicalEq store ∧ HasCanonicalIff store ∧
      IsPropextTy ty) ∨
    (nm = nmChoice ∧ ∃ u, lps = mkTList [u] ∧ HasCanonicalNonempty store ∧
      IsChoiceTy (.app "l-param" [u]) ty) ∨
    (nm = nmQuotSound ∧ ∃ u, lps = mkTList [u] ∧ HasCanonicalEq store ∧
      store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
      store (.app "env-quot" [nmQuotMk, .app "qk-ctor" []]) ∧
      IsQuotSoundTy (.app "l-param" [u]) ty) ∨
    (nm ≠ nmPropext ∧ nm ≠ nmChoice ∧ nm ≠ nmQuotSound) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [22, 23, 24, 25]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
    obtain ⟨p3, hp3, qn⟩ := inv_prem_atom q2
    rw [inv_prem_nil qn] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
    have h1 := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have h2 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inl ⟨rfl, rfl, quot_prereq_ok_sound hS hΓ h1, iff_prereq_ok_sound hS hΓ h2,
      is_propext_ty_sound hS hΓ h3⟩
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, qn⟩ := inv_prem_atom q1
    rw [inv_prem_nil qn] at hp2; rw [hp2] at hp1
    have h1 := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have h2 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inr (.inl ⟨rfl, _, rfl, nonempty_prereq_ok_sound hS hΓ h1, is_choice_ty_sound hS hΓ h2⟩)
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
    obtain ⟨p3, hp3, q3⟩ := inv_prem_atom q2
    obtain ⟨p4, hp4, qn⟩ := inv_prem_atom q3
    rw [inv_prem_nil qn] at hp4; rw [hp4] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
    have h1 := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have h2 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inr (.inr (.inl ⟨rfl, _, rfl, quot_prereq_ok_sound hS hΓ h1,
      env_quot_sound hΓ h2, env_quot_sound hΓ h3, is_qsound_ty_sound hS hΓ h4⟩))
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hn1, hp1⟩ := inv_prem_neq hpi
    obtain ⟨hn2, hp2⟩ := inv_prem_neq hp1
    obtain ⟨hn3, _⟩ := inv_prem_neq hp2
    have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart5 25).isWild)
      (τ := τ) 0 (.loc 0) (by decide)
    dsimp only [ruleAt, lpRulesPart5] at hml
    have hnu := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))
    have e1 := hoDiffers_ne_of_ground (hml ▸ hn1) hnu rfl
    have e2 := hoDiffers_ne_of_ground (hml ▸ hn2) hnu rfl
    have e3 := hoDiffers_ne_of_ground (hml ▸ hn3) hnu rfl
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce e1 e2 e3
    rw [hce.1]; exact .inr (.inr (.inr ⟨e1, e2, e3⟩))

theorem policy_ax_wl_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {checkWl nm lps ty : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "policy-ax-wl" [checkWl, nm, lps, ty])) :
    checkWl = .app "ff" [] ∨
    (checkWl = .app "tt" [] ∧ store (.app "cfg-allowed-axiom" [nm, .app "unit" []]) ∧
      SDerivable (LeanTheory maxNat store) Γ (.app "std-ax-schema-ok" [nm, lps, ty])) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [7, 8]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl hce.1
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, qn⟩ := inv_prem_atom q1
    rw [inv_prem_nil qn] at hp2; rw [hp2] at hp1
    have h1 := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have h2 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2
    rcases hce with ⟨rfl, rfl, rfl, rfl⟩
    exact .inr ⟨rfl, cfg_allowed_axiom_sound hΓ h1, h2⟩

/-- Exact canonical schemas for the four Lean quotient primitives `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`. -/
def IsQuotTypeTy (u ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [.app "Sort" [u], .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ dr br, openLam ba (freshAtom ka) = .app "Pi" [dr, .lam br] ∧
        IsRelTy (freshAtom ka) dr ∧ ∀ x, openLam br x = .app "Sort" [u]

def IsQuotMkTy (u ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [.app "Sort" [u], .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ dr br, openLam ba (freshAtom ka) = .app "Pi" [dr, .lam br] ∧
        IsRelTy (freshAtom ka) dr ∧
        ∃ Lr : List Nat, ∀ kr, kr ∉ Lr →
          IsArrTo (openLam br (freshAtom kr)) (freshAtom ka)
            (app2T (.app "Const" [nmQuot, mkTList [u]]) (freshAtom ka) (freshAtom kr))

def IsQuotLiftSan (v a r bt f d : TTerm) : Prop :=
  ∃ bx, d = .app "Pi" [a, .lam bx] ∧
    ∃ Lx : List Nat, ∀ kx, kx ∉ Lx →
      ∃ by_, openLam bx (freshAtom kx) = .app "Pi" [a, .lam by_] ∧
        ∃ Ly : List Nat, ∀ ky, ky ∉ Ly →
          IsArrTo (openLam by_ (freshAtom ky)) (app2T r (freshAtom kx) (freshAtom ky))
            (app3T (.app "Const" [nmEq, mkTList [v]]) bt
              (.app "App" [f, freshAtom kx]) (.app "App" [f, freshAtom ky]))

def IsQuotLiftTy (u v ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [.app "Sort" [u], .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ dr br, openLam ba (freshAtom ka) = .app "Pi" [dr, .lam br] ∧
        IsRelTy (freshAtom ka) dr ∧
        ∃ Lr : List Nat, ∀ kr, kr ∉ Lr →
          ∃ bbt, openLam br (freshAtom kr) = .app "Pi" [.app "Sort" [v], .lam bbt] ∧
            ∃ Lb : List Nat, ∀ kb, kb ∉ Lb →
              ∃ df bf, openLam bbt (freshAtom kb) = .app "Pi" [df, .lam bf] ∧
                IsArrTo df (freshAtom ka) (freshAtom kb) ∧
                ∃ Lf : List Nat, ∀ kf, kf ∉ Lf →
                  ∃ ds bs rest, openLam bf (freshAtom kf) = .app "Pi" [ds, .lam bs] ∧
                    IsQuotLiftSan v (freshAtom ka) (freshAtom kr) (freshAtom kb) (freshAtom kf) ds ∧
                    (∀ x, openLam bs x = rest) ∧
                    IsArrTo rest
                      (app2T (.app "Const" [nmQuot, mkTList [u]]) (freshAtom ka) (freshAtom kr))
                      (freshAtom kb)

def IsQuotIndTy (u ty : TTerm) : Prop :=
  ∃ ba, ty = .app "Pi" [.app "Sort" [u], .lam ba] ∧
    ∃ La : List Nat, ∀ ka, ka ∉ La →
      ∃ dr br, openLam ba (freshAtom ka) = .app "Pi" [dr, .lam br] ∧
        IsRelTy (freshAtom ka) dr ∧
        ∃ Lr : List Nat, ∀ kr, kr ∉ Lr →
          ∃ dbt bbt, openLam br (freshAtom kr) = .app "Pi" [dbt, .lam bbt] ∧
            IsArrTo dbt (app2T (.app "Const" [nmQuot, mkTList [u]]) (freshAtom ka) (freshAtom kr)) eProp ∧
            ∃ Lb : List Nat, ∀ kb, kb ∉ Lb →
              ∃ dh bh concl bx bq,
                openLam bbt (freshAtom kb) = .app "Pi" [dh, .lam bh] ∧
                dh = .app "Pi" [freshAtom ka, .lam bx] ∧
                (∃ Lx : List Nat, ∀ kx, kx ∉ Lx →
                  openLam bx (freshAtom kx) =
                    .app "App" [freshAtom kb,
                      app3T (.app "Const" [nmQuotMk, mkTList [u]])
                        (freshAtom ka) (freshAtom kr) (freshAtom kx)]) ∧
                (∀ x, openLam bh x = concl) ∧
                concl = .app "Pi"
                  [app2T (.app "Const" [nmQuot, mkTList [u]]) (freshAtom ka) (freshAtom kr), .lam bq] ∧
                ∃ Lq : List Nat, ∀ kq, kq ∉ Lq →
                  openLam bq (freshAtom kq) = .app "App" [freshAtom kb, freshAtom kq]

private theorem absent_env_tag_sound {maxNat store wild τ i} {nm : TTerm}
    (hnm : GroundNormal nm)
    (hpat : hoSW (hoMaskWilds wild τ) 0 (.app "env-tag" [nm, .loc i]) = .app "env-tag" [nm, .loc i])
    (hno : ∀ a, withNatHostRels maxNat store a →
      hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 (.app "env-tag" [nm, .loc i])) a = true) :
    ∀ t, GroundNormal t → ¬ store (.app "env-tag" [nm, t]) :=
  absent_bin_wild_sound (head := "env-tag") (by decide) (by decide) hnm hpat hno

/-- Exact soundness of `quot-schema-ok` (all `17` rules `lpRulesPart5` `44..60`). -/
theorem quot_schema_ok_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm lps ty qk : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "quot-schema-ok" [nm, lps, ty, qk])) :
    (nm = nmQuot ∧ qk = .app "qk-type" [] ∧
      (∀ t, GroundNormal t → ¬ store (.app "env-tag" [nmQuotMk, t])) ∧
      (∀ t, GroundNormal t → ¬ store (.app "env-tag" [nmQuotLift, t])) ∧
      (∀ t, GroundNormal t → ¬ store (.app "env-tag" [nmQuotInd, t])) ∧
      ∃ u, lps = mkTList [u] ∧ IsQuotTypeTy (.app "l-param" [u]) ty) ∨
    (nm = nmQuotMk ∧ qk = .app "qk-ctor" [] ∧
      store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
      ∃ u, lps = mkTList [u] ∧ IsQuotMkTy (.app "l-param" [u]) ty) ∨
    (nm = nmQuotLift ∧ qk = .app "qk-lift" [] ∧
      store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
      store (.app "env-quot" [nmQuotMk, .app "qk-ctor" []]) ∧
      ∃ u v, lps = mkTList [u, v] ∧ IsQuotLiftTy (.app "l-param" [u]) (.app "l-param" [v]) ty) ∨
    (nm = nmQuotInd ∧ qk = .app "qk-ind" [] ∧
      store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
      store (.app "env-quot" [nmQuotMk, .app "qk-ctor" []]) ∧
      store (.app "env-quot" [nmQuotLift, .app "qk-lift" []]) ∧
      ∃ u, lps = mkTList [u] ∧ IsQuotIndTy (.app "l-param" [u]) ty) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [44, 46, 48, 55]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart5] at hrM
  rcases hrM with rfl | rfl | rfl | rfl
  · -- qsch/type (44)
    obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hno1, hp1⟩ := inv_prem_absent hpi
    obtain ⟨hno2, hp2⟩ := inv_prem_absent hp1
    obtain ⟨hno3, hp3⟩ := inv_prem_absent hp2
    obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hp3 (sprem_to_holds hp)
    have hc : nm = nmQuot ∧ lps = mkTList [hoSW τ 0 (.loc 4)] ∧
        ty = .app "Pi" [.app "Sort" [.app "l-param" [hoSW τ 0 (.loc 4)]],
          .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] ∧
        qk = .app "qk-type" [] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    have hw0 : (ruleAt lpRulesPart5 44).isWild 0 = true := by decide
    have hw1 : (ruleAt lpRulesPart5 44).isWild 1 = true := by decide
    have hw2 : (ruleAt lpRulesPart5 44).isWild 2 = true := by decide
    dsimp only [ruleAt, lpRulesPart5] at hw0 hw1 hw2
    refine .inl ⟨rfl, rfl,
      absent_env_tag_sound ⟨rfl, rfl, rfl⟩ (by
        simp [nmQuotMk, KName.mkStr2, mkKName,
          hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw0]) hno1,
      absent_env_tag_sound ⟨rfl, rfl, rfl⟩ (by
        simp [nmQuotLift, KName.mkStr2, mkKName,
          hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw1]) hno2,
      absent_env_tag_sound ⟨rfl, rfl, rfl⟩ (by
        simp [nmQuotInd, KName.mkStr2, mkKName,
          hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw2]) hno3,
      _, rfl, _, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩
    have h1 := hLa ka hbk hka; simp only [List.map_cons, List.map_nil] at h1
    rw [openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 3)]
    obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [45]) (by decide) h1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
    subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
    obtain ⟨_, _, _, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    obtain ⟨p1, hq1, r1⟩ := inv_prem_atom hpi1
    obtain ⟨p2, hq2, r2⟩ := inv_prem_atom r1
    obtain ⟨p3, hq3, rn⟩ := inv_prem_atom r2
    rw [inv_prem_nil rn] at hq3; rw [hq3] at hq2; rw [hq2] at hq1
    have hrel := sprem_req (hp1' _ (hq1 ▸ List.mem_cons_self))
    have hlic := sprem_req (hp1' _ (hq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have hte := sprem_req (hp1' _ (hq1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true, hoSWKey,
      updLoc_vLocal_ne (by omega : 4 ≠ 3), updLoc_vLocal_eq, hoLift, beq_self_eq_true] at hce1 hrel hlic hte ⊢
    obtain ⟨body, hfn, hconst⟩ := lam_is_const_some hS hΓ hlic
    have heq := term_eq_sound hS hΓ hte
    rcases hce1 with ⟨hu1, ha1, hty1⟩
    rw [hty1, hfn]
    exact ⟨_, body, rfl, by rw [ha1]; exact is_rel_ty_sound hS hΓ hrel,
      fun x => by rw [hconst x, heq, ← hu1]⟩
  · -- qsch/ctor (46)
    obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p0, hq0, hp1⟩ := inv_prem_atom hpi
    have hqt := sprem_req (hp _ (hq0 ▸ List.mem_cons_self))
    obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hp1
      (fun q hq => sprem_to_holds hp q (hq0 ▸ List.mem_cons_of_mem _ hq))
    have hc : nm = nmQuotMk ∧ lps = mkTList [hoSW τ 0 (.loc 1)] ∧
        ty = .app "Pi" [.app "Sort" [.app "l-param" [hoSW τ 0 (.loc 1)]],
          .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] ∧
        qk = .app "qk-ctor" [] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at hqt
    refine .inr (.inl ⟨rfl, rfl, env_quot_sound hΓ hqt, _, rfl, _, rfl,
      cofinite_of_above bound La fun ka hbk hka => ?_⟩)
    have h1 := hLa ka hbk hka; simp only [List.map_cons, List.map_nil] at h1
    rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 0)]
    obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [47]) (by decide) h1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
    subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
    obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    obtain ⟨p1, hq1, r1⟩ := inv_prem_atom hpi1
    have hrel := sprem_req (hp1' _ (hq1 ▸ List.mem_cons_self))
    obtain ⟨⟨Lr, hLr⟩, _⟩ := inv_prem_fresh_atom r1
      (fun q hq => sprem_to_holds hp1' q (hq1 ▸ List.mem_cons_of_mem _ hq))
    have hc1 : .app "l-param" [hoSW τ 0 (.loc 1)] = hoSW τ1 0 (.loc 4) ∧
        freshAtom ka = hoSW τ1 0 (.loc 0) ∧
        hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 2, .loc 0]) =
          .app "Pi" [hoSW τ1 0 (.loc 1), .lam (hoSW τ1 1 (.app "@apply" [.loc 3, .bvar 0]))] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true, hoSWKey,
        updLoc_vLocal_ne (by omega : 1 ≠ 0), updLoc_vLocal_eq, hoLift] at hce1
      exact ⟨hce1.1, hce1.2.1, hce1.2.2⟩
    rcases hc1 with ⟨hu1, ha1, hty1⟩
    simp only [List.map_cons, List.map_nil] at hrel
    refine ⟨_, _, hty1, by rw [ha1]; exact is_rel_ty_sound hS hΓ hrel,
      cofinite_of_above b1 Lr fun kr hbkr hkr => ?_⟩
    have h2 := hLr kr hbkr hkr; simp only [List.map_cons, List.map_nil] at h2
    have harr := is_arr_to_sound hS hΓ h2
    rw [openLam_hoSW_eta_updLoc τ1 (by omega : 3 ≠ 2)]
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
      updLoc_vLocal_ne (by omega : 0 ≠ 2), updLoc_vLocal_ne (by omega : 4 ≠ 2),
      updLoc_vLocal_eq, hoLift] at hu1 ha1 harr ⊢
    simp only [app2T, nmQuot, mkKName, KName.mkSimple, mkTList]
    rw [ha1, hu1]
    exact harr
  · -- qsch/lift (48)
    obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p0, hq0, r0⟩ := inv_prem_atom hpi
    obtain ⟨p1, hq1, hp1⟩ := inv_prem_atom r0
    have hqt := sprem_req (hp _ (hq0 ▸ List.mem_cons_self))
    have hqm := sprem_req (hp _ (hq0 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_self)))
    obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hp1
      (fun q hq => sprem_to_holds hp q (hq0 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_of_mem _ hq)))
    have hc : nm = nmQuotLift ∧ lps = mkTList [hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)] ∧
        ty = .app "Pi" [.app "Sort" [.app "l-param" [hoSW τ 0 (.loc 1)]],
          .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))] ∧
        qk = .app "qk-lift" [] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at hqt hqm
    refine .inr (.inr (.inl ⟨rfl, rfl, env_quot_sound hΓ hqt, env_quot_sound hΓ hqm,
      _, _, rfl, _, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩))
    have h1 := hLa ka hbk hka; simp only [List.map_cons, List.map_nil] at h1
    rw [openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 0)]
    -- is-ql1 (49)
    obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [49]) (by decide) h1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
    subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
    obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    obtain ⟨pa1, hpa1, ra1⟩ := inv_prem_atom hpi1
    have hrel := sprem_req (hp1' _ (hpa1 ▸ List.mem_cons_self))
    obtain ⟨⟨Lr, hLr⟩, _⟩ := inv_prem_fresh_atom ra1
      (fun q hq => sprem_to_holds hp1' q (hpa1 ▸ List.mem_cons_of_mem _ hq))
    have hc1 : .app "l-param" [hoSW τ 0 (.loc 1)] = hoSW τ1 0 (.loc 3) ∧
        .app "l-param" [hoSW τ 0 (.loc 2)] = hoSW τ1 0 (.loc 4) ∧
        freshAtom ka = hoSW τ1 0 (.loc 0) ∧
        hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 3, .loc 0]) =
          .app "Pi" [hoSW τ1 0 (.loc 1), .lam (hoSW τ1 1 (.app "@apply" [.loc 5, .bvar 0]))] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true, hoSWKey,
        updLoc_vLocal_ne (by omega : 1 ≠ 0), updLoc_vLocal_ne (by omega : 2 ≠ 0),
        updLoc_vLocal_eq, hoLift] at hce1
      exact ⟨hce1.1, hce1.2.1, hce1.2.2.1, hce1.2.2.2⟩
    rcases hc1 with ⟨hu1, hv1, ha1, hty1⟩
    simp only [List.map_cons, List.map_nil] at hrel
    refine ⟨_, _, hty1, by rw [ha1]; exact is_rel_ty_sound hS hΓ hrel,
      cofinite_of_above b1 Lr fun kr hbkr hkr => ?_⟩
    have h2 := hLr kr hbkr hkr
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 3 ≠ 2),
      hoSW_updLoc_ne (by omega : 4 ≠ 2), hoSW_updLoc_ne (by omega : 0 ≠ 2), hoSW_updLoc_eq] at h2
    rw [openLam_hoSW_eta_updLoc τ1 (by omega : 5 ≠ 2)]
    -- is-ql2 (50)
    obtain ⟨rl2, hrM2, _, hi2, hceq2, hp2'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [50]) (by decide) h2
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM2
    subst hrM2; dsimp only [ruleAt, lpRulesPart5] at hi2
    obtain ⟨_, τ2, b2, _, hcs2, _, hpi2, hce2⟩ := hi2; cases hcs2; rw [hceq2] at hce2
    obtain ⟨⟨Lb, hLb⟩, _⟩ := inv_prem_fresh_atom hpi2 (sprem_to_holds hp2')
    have hc2 : hoSW τ1 0 (.loc 3) = hoSW τ2 0 (.loc 1) ∧ hoSW τ1 0 (.loc 4) = hoSW τ2 0 (.loc 2) ∧
        hoSW τ1 0 (.loc 0) = hoSW τ2 0 (.loc 3) ∧ freshAtom kr = hoSW τ2 0 (.loc 4) ∧
        hoSW (updLoc τ1 2 (freshAtom kr)) 0 (.app "@apply" [.loc 5, .loc 2]) =
          .app "Pi" [.app "Sort" [hoSW τ2 0 (.loc 2)], .lam (hoSW τ2 1 (.app "@apply" [.loc 5, .bvar 0]))] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce2
      exact ⟨hce2.1, hce2.2.1, hce2.2.2.1, hce2.2.2.2.1, hce2.2.2.2.2⟩
    rcases hc2 with ⟨hu2, hv2, ha2, hr2, hty2⟩
    refine ⟨_, by rw [hty2, ← hv2, ← hv1], cofinite_of_above b2 Lb fun kb hbkb hkb => ?_⟩
    have h3 := hLb kb hbkb hkb
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 0),
      hoSW_updLoc_ne (by omega : 2 ≠ 0), hoSW_updLoc_ne (by omega : 3 ≠ 0),
      hoSW_updLoc_ne (by omega : 4 ≠ 0), hoSW_updLoc_eq] at h3
    rw [openLam_hoSW_eta_updLoc τ2 (by omega : 5 ≠ 0)]
    -- is-ql3 (51)
    obtain ⟨rl3, hrM3, _, hi3, hceq3, hp3'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [51]) (by decide) h3
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM3
    subst hrM3; dsimp only [ruleAt, lpRulesPart5] at hi3
    obtain ⟨_, τ3, b3, _, hcs3, _, hpi3, hce3⟩ := hi3; cases hcs3; rw [hceq3] at hce3
    obtain ⟨pa3, hpa3, ra3⟩ := inv_prem_atom hpi3
    have hfd := sprem_req (hp3' _ (hpa3 ▸ List.mem_cons_self))
    obtain ⟨⟨Lf, hLf⟩, _⟩ := inv_prem_fresh_atom ra3
      (fun q hq => sprem_to_holds hp3' q (hpa3 ▸ List.mem_cons_of_mem _ hq))
    have hc3 : hoSW τ2 0 (.loc 1) = hoSW τ3 0 (.loc 4) ∧ hoSW τ2 0 (.loc 2) = hoSW τ3 0 (.loc 5) ∧
        hoSW τ2 0 (.loc 3) = hoSW τ3 0 (.loc 1) ∧ hoSW τ2 0 (.loc 4) = hoSW τ3 0 (.loc 6) ∧
        freshAtom kb = hoSW τ3 0 (.loc 2) ∧
        hoSW (updLoc τ2 0 (freshAtom kb)) 0 (.app "@apply" [.loc 5, .loc 0]) =
          .app "Pi" [hoSW τ3 0 (.loc 0), .lam (hoSW τ3 1 (.app "@apply" [.loc 7, .bvar 0]))] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce3
      exact ⟨hce3.1, hce3.2.1, hce3.2.2.1, hce3.2.2.2.1, hce3.2.2.2.2.1, hce3.2.2.2.2.2⟩
    rcases hc3 with ⟨hu3, hv3, ha3, hr3, hb3, hty3⟩
    simp only [List.map_cons, List.map_nil] at hfd
    refine ⟨_, _, hty3, by rw [ha1, ha2, ha3, hb3]; exact is_arr_to_sound hS hΓ hfd,
      cofinite_of_above b3 Lf fun kf hbkf hkf => ?_⟩
    have h4 := hLf kf hbkf hkf
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 4 ≠ 3),
      hoSW_updLoc_ne (by omega : 5 ≠ 3), hoSW_updLoc_ne (by omega : 1 ≠ 3),
      hoSW_updLoc_ne (by omega : 6 ≠ 3), hoSW_updLoc_ne (by omega : 2 ≠ 3), hoSW_updLoc_eq] at h4
    rw [openLam_hoSW_eta_updLoc τ3 (by omega : 7 ≠ 3)]
    -- is-ql4 (52)
    obtain ⟨rl4, hrM4, _, hi4, hceq4, hp4'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [52]) (by decide) h4
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM4
    subst hrM4; dsimp only [ruleAt, lpRulesPart5] at hi4
    obtain ⟨_, _, _, _, hcs4, _, hpi4, hce4⟩ := hi4; cases hcs4; rw [hceq4] at hce4
    obtain ⟨pa41, hpa41, ra41⟩ := inv_prem_atom hpi4
    obtain ⟨pa42, hpa42, ra42⟩ := inv_prem_atom ra41
    obtain ⟨pa43, hpa43, ra4n⟩ := inv_prem_atom ra42
    rw [inv_prem_nil ra4n] at hpa43; rw [hpa43] at hpa42; rw [hpa42] at hpa41
    have hsan := sprem_req (hp4' _ (hpa41 ▸ List.mem_cons_self))
    have hlic := sprem_req (hp4' _ (hpa41 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have hrest := sprem_req (hp4' _ (hpa41 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce4 hsan hlic hrest
    obtain ⟨bs, hfbs, hcbs⟩ := lam_is_const_some hS hΓ hlic
    rcases hce4 with ⟨hu4, hv4, ha4, hr4, hb4, hf4, hty4⟩
    -- is-ql-san (53) & is-ql-san2 (54)
    obtain ⟨rl5, hrM5, _, hi5, hceq5, hp5'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [53]) (by decide) hsan
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM5
    subst hrM5; dsimp only [ruleAt, lpRulesPart5] at hi5
    obtain ⟨_, τ5, b5, _, hcs5, _, hpi5, hce5⟩ := hi5; cases hcs5; rw [hceq5] at hce5
    obtain ⟨⟨Lx, hLx⟩, _⟩ := inv_prem_fresh_atom hpi5 (sprem_to_holds hp5')
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce5
    rcases hce5 with ⟨hv5, ha5, hr5, hb5, hf5, hds5⟩
    refine ⟨_, bs, _, by simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte]; rw [hty4, hfbs], ?_, hcbs, ?_⟩
    · rw [hds5]
      refine ⟨hoSW τ5 1 (.app "@apply" [.loc 6, .bvar 0]),
        by simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte] at ha1 ha2 ha3 ha4 ha5 ⊢; rw [ha1, ha2, ha3, ha4, ha5],
        cofinite_of_above b5 Lx fun kx hbkx hkx => ?_⟩
      have hs2 := hLx kx hbkx hkx
      simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 0),
        hoSW_updLoc_ne (by omega : 2 ≠ 0), hoSW_updLoc_ne (by omega : 3 ≠ 0),
        hoSW_updLoc_ne (by omega : 4 ≠ 0), hoSW_updLoc_ne (by omega : 5 ≠ 0), hoSW_updLoc_eq] at hs2
      rw [openLam_hoSW_eta_updLoc τ5 (by omega : 6 ≠ 0)]
      obtain ⟨rl6, hrM6, _, hi6, hceq6, hp6'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (ks := [54]) (by decide) hs2
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM6
      subst hrM6; dsimp only [ruleAt, lpRulesPart5] at hi6
      obtain ⟨_, τ6, b6, _, hcs6, _, hpi6, hce6⟩ := hi6; cases hcs6; rw [hceq6] at hce6
      obtain ⟨⟨Ly, hLy⟩, _⟩ := inv_prem_fresh_atom hpi6 (sprem_to_holds hp6')
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce6
      rcases hce6 with ⟨hv6, ha6, hr6, hb6, hf6, hx6, hty6⟩
      refine ⟨hoSW τ6 1 (.app "@apply" [.loc 1, .bvar 0]),
        by simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte] at ha1 ha2 ha3 ha4 ha5 ha6 ⊢; rw [hty6, ← ha6, ← ha5, ← ha4, ← ha3, ← ha2, ← ha1],
        cofinite_of_above b6 Ly fun ky hbky hky => ?_⟩
      have hsy := hLy ky hbky hky; simp only [List.map_cons, List.map_nil] at hsy
      have harr := is_arr_to_sound hS hΓ hsy
      rw [openLam_hoSW_eta_updLoc τ6 (by omega : 1 ≠ 0)]
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
        updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_ne (by omega : 3 ≠ 0),
        updLoc_vLocal_ne (by omega : 4 ≠ 0), updLoc_vLocal_ne (by omega : 5 ≠ 0),
        updLoc_vLocal_ne (by omega : 6 ≠ 0), updLoc_vLocal_eq, hoLift, beq_self_eq_true] at hv1 hv2 hv3 hv4 hv5 hv6 hr2 hr3 hr4 hr5 hr6 hb3 hb4 hb5 hb6 hf4 hf5 hf6 hx6 harr ⊢
      simp only [app2T, app3T, nmEq, mkKName, KName.mkSimple, mkTList]
      rw [hv1, hv2, hv3, hv4, hv5, hv6, hr2, hr3, hr4, hr5, hr6, hb3, hb4, hb5, hb6, hf4, hf5, hf6, hx6]
      exact harr
    · simp only [hoSW] at hu1 hu2 hu3 hu4 ha1 ha2 ha3 ha4 hr2 hr3 hr4 hb3 hb4 ⊢
      simp only [app2T, nmQuot, mkKName, KName.mkSimple, mkTList]
      rw [hu1, hu2, hu3, hu4, ha1, ha2, ha3, ha4, hr2, hr3, hr4, hb3, hb4]
      exact is_arr_to_sound hS hΓ hrest
  · -- qsch/ind (55)
    obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p0, hq0, r0⟩ := inv_prem_atom hpi
    obtain ⟨p1, hq1, r1⟩ := inv_prem_atom r0
    obtain ⟨p2, hq2, hp1⟩ := inv_prem_atom r1
    have hqt := sprem_req (hp _ (hq0 ▸ List.mem_cons_self))
    have hqm := sprem_req (hp _ (hq0 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_self)))
    have hql := sprem_req (hp _ (hq0 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_of_mem _ (hq2 ▸ List.mem_cons_self))))
    obtain ⟨⟨La, hLa⟩, _⟩ := inv_prem_fresh_atom hp1
      (fun q hq => sprem_to_holds hp q (hq0 ▸ List.mem_cons_of_mem _ (hq1 ▸ List.mem_cons_of_mem _ (hq2 ▸ List.mem_cons_of_mem _ hq))))
    have hc : nm = nmQuotInd ∧ lps = mkTList [hoSW τ 0 (.loc 1)] ∧
        ty = .app "Pi" [.app "Sort" [.app "l-param" [hoSW τ 0 (.loc 1)]],
          .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] ∧
        qk = .app "qk-ind" [] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at hqt hqm hql
    refine .inr (.inr (.inr ⟨rfl, rfl, env_quot_sound hΓ hqt, env_quot_sound hΓ hqm,
      env_quot_sound hΓ hql, _, rfl, _, rfl, cofinite_of_above bound La fun ka hbk hka => ?_⟩))
    have h1 := hLa ka hbk hka; simp only [List.map_cons, List.map_nil] at h1
    rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 0)]
    -- is-qi1 (56)
    obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [56]) (by decide) h1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM1
    subst hrM1; dsimp only [ruleAt, lpRulesPart5] at hi1
    obtain ⟨_, τ1, b1, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    obtain ⟨pa1, hpa1, ra1⟩ := inv_prem_atom hpi1
    have hrel := sprem_req (hp1' _ (hpa1 ▸ List.mem_cons_self))
    obtain ⟨⟨Lr, hLr⟩, _⟩ := inv_prem_fresh_atom ra1
      (fun q hq => sprem_to_holds hp1' q (hpa1 ▸ List.mem_cons_of_mem _ hq))
    have hc1 : .app "l-param" [hoSW τ 0 (.loc 1)] = hoSW τ1 0 (.loc 3) ∧
        freshAtom ka = hoSW τ1 0 (.loc 0) ∧
        hoSW (updLoc τ 0 (freshAtom ka)) 0 (.app "@apply" [.loc 2, .loc 0]) =
          .app "Pi" [hoSW τ1 0 (.loc 1), .lam (hoSW τ1 1 (.app "@apply" [.loc 4, .bvar 0]))] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true, hoSWKey,
        updLoc_vLocal_ne (by omega : 1 ≠ 0), updLoc_vLocal_eq, hoLift] at hce1
      exact ⟨hce1.1, hce1.2.1, hce1.2.2⟩
    rcases hc1 with ⟨hu1, ha1, hty1⟩
    simp only [List.map_cons, List.map_nil] at hrel
    refine ⟨_, _, hty1, by rw [ha1]; exact is_rel_ty_sound hS hΓ hrel,
      cofinite_of_above b1 Lr fun kr hbkr hkr => ?_⟩
    have h2 := hLr kr hbkr hkr
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 3 ≠ 2),
      hoSW_updLoc_ne (by omega : 0 ≠ 2), hoSW_updLoc_eq] at h2
    rw [openLam_hoSW_eta_updLoc τ1 (by omega : 4 ≠ 2)]
    -- is-qi2 (57)
    obtain ⟨rl2, hrM2, _, hi2, hceq2, hp2'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [57]) (by decide) h2
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM2
    subst hrM2; dsimp only [ruleAt, lpRulesPart5] at hi2
    obtain ⟨_, τ2, b2, _, hcs2, _, hpi2, hce2⟩ := hi2; cases hcs2; rw [hceq2] at hce2
    obtain ⟨pa2, hpa2, ra2⟩ := inv_prem_atom hpi2
    have hdbt := sprem_req (hp2' _ (hpa2 ▸ List.mem_cons_self))
    obtain ⟨⟨Lb, hLb⟩, _⟩ := inv_prem_fresh_atom ra2
      (fun q hq => sprem_to_holds hp2' q (hpa2 ▸ List.mem_cons_of_mem _ hq))
    have hc2 : hoSW τ1 0 (.loc 3) = hoSW τ2 0 (.loc 1) ∧ hoSW τ1 0 (.loc 0) = hoSW τ2 0 (.loc 2) ∧
        freshAtom kr = hoSW τ2 0 (.loc 3) ∧
        hoSW (updLoc τ1 2 (freshAtom kr)) 0 (.app "@apply" [.loc 4, .loc 2]) =
          .app "Pi" [hoSW τ2 0 (.loc 0), .lam (hoSW τ2 1 (.app "@apply" [.loc 5, .bvar 0]))] := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce2
      exact ⟨hce2.1, hce2.2.1, hce2.2.2.1, hce2.2.2.2⟩
    rcases hc2 with ⟨hu2, ha2, hr2, hty2⟩
    simp only [List.map_cons, List.map_nil, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hdbt
    refine ⟨_, _, hty2, by rw [hu1, hu2, ha1, ha2, hr2]; exact is_arr_to_sound hS hΓ hdbt,
      cofinite_of_above b2 Lb fun kb hbkb hkb => ?_⟩
    have h3 := hLb kb hbkb hkb
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 1 ≠ 4),
      hoSW_updLoc_ne (by omega : 2 ≠ 4), hoSW_updLoc_ne (by omega : 3 ≠ 4), hoSW_updLoc_eq] at h3
    rw [openLam_hoSW_eta_updLoc τ2 (by omega : 5 ≠ 4)]
    -- is-qi3 (58)
    obtain ⟨rl3, hrM3, _, hi3, hceq3, hp3'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [58]) (by decide) h3
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM3
    subst hrM3; dsimp only [ruleAt, lpRulesPart5] at hi3
    obtain ⟨_, _, _, _, hcs3, _, hpi3, hce3⟩ := hi3; cases hcs3; rw [hceq3] at hce3
    obtain ⟨pa31, hpa31, ra31⟩ := inv_prem_atom hpi3
    obtain ⟨pa32, hpa32, ra32⟩ := inv_prem_atom ra31
    obtain ⟨pa33, hpa33, ra3n⟩ := inv_prem_atom ra32
    rw [inv_prem_nil ra3n] at hpa33; rw [hpa33] at hpa32; rw [hpa32] at hpa31
    have hhyp := sprem_req (hp3' _ (hpa31 ▸ List.mem_cons_self))
    have hlic := sprem_req (hp3' _ (hpa31 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have hcon := sprem_req (hp3' _ (hpa31 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce3 hhyp hlic hcon
    obtain ⟨bh, hfbh, hcbh⟩ := lam_is_const_some hS hΓ hlic
    rcases hce3 with ⟨hu3, ha3, hr3, hb3, hty3⟩
    -- is-qi-hyp (59)
    obtain ⟨rl4, hrM4, _, hi4, hceq4, hp4'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [59]) (by decide) hhyp
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM4
    subst hrM4; dsimp only [ruleAt, lpRulesPart5] at hi4
    obtain ⟨_, τ4, b4, _, hcs4, _, hpi4, hce4⟩ := hi4; cases hcs4; rw [hceq4] at hce4
    obtain ⟨⟨Lx, hLx⟩, _⟩ := inv_prem_fresh_atom hpi4 (sprem_to_holds hp4')
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce4
    rcases hce4 with ⟨hu4, ha4, hr4, hb4, hdh4⟩
    -- is-qi-concl (60)
    obtain ⟨rl5, hrM5, _, hi5, hceq5, hp5'⟩ := inv_part5 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [60]) (by decide) hcon
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM5
    subst hrM5; dsimp only [ruleAt, lpRulesPart5] at hi5
    obtain ⟨_, τ5, b5, _, hcs5, _, hpi5, hce5⟩ := hi5; cases hcs5; rw [hceq5] at hce5
    obtain ⟨pa5, hpa5, ra5⟩ := inv_prem_atom hpi5
    have hdeq := sprem_req (hp5' _ (hpa5 ▸ List.mem_cons_self))
    obtain ⟨⟨Lq, hLq⟩, _⟩ := inv_prem_fresh_atom ra5
      (fun q hq => sprem_to_holds hp5' q (hpa5 ▸ List.mem_cons_of_mem _ hq))
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce5
    rcases hce5 with ⟨hu5, ha5, hr5, hb5, hcon5⟩
    simp only [List.map_cons, List.map_nil, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hdeq
    have hdeq' := term_eq_sound hS hΓ hdeq
    refine ⟨_, bh, _,
      hoSW τ4 1 (.app "@apply" [.loc 1, .bvar 0]),
      hoSW τ5 1 (.app "@apply" [.loc 5, .bvar 0]),
      by simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte]; rw [hty3, hfbh],
      by simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte] at ha1 ha2 ha3 ha4 ⊢; rw [hdh4, ha1, ha2, ha3, ha4],
      cofinite_of_above b4 Lx fun kx hbkx hkx => ?_,
      hcbh,
      by simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte] at hu1 hu2 hu3 hu5 ha1 ha2 ha3 ha5 hr2 hr3 hr5 ⊢
         simp only [app2T, nmQuot, mkKName, KName.mkSimple, mkTList]
         rw [hcon5, hdeq', hu1, hu2, hu3, hu5, ha1, ha2, ha3, ha5, hr2, hr3, hr5],
      cofinite_of_above b5 Lq fun kq hbkq hkq => ?_⟩
    · have hx := hLx kx hbkx hkx; simp only [List.map_cons, List.map_nil] at hx
      have hte := term_eq_sound hS hΓ hx
      rw [openLam_hoSW_eta_updLoc τ4 (by omega : 1 ≠ 0)]
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
        updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_ne (by omega : 3 ≠ 0),
        updLoc_vLocal_ne (by omega : 4 ≠ 0), updLoc_vLocal_ne (by omega : 5 ≠ 0),
        updLoc_vLocal_eq, hoLift, beq_self_eq_true] at hu1 hu2 hu3 hu4 ha1 ha2 ha3 ha4 hr2 hr3 hr4 hb3 hb4 hte ⊢
      simp only [app3T, app2T, nmQuotMk, mkKName, KName.mkStr2, mkTList]
      rw [hte, hu1, hu2, hu3, hu4, ha1, ha2, ha3, ha4, hr2, hr3, hr4, hb3, hb4]
    · have hq := hLq kq hbkq hkq; simp only [List.map_cons, List.map_nil] at hq
      have hte := term_eq_sound hS hΓ hq
      rw [openLam_hoSW_eta_updLoc τ5 (by omega : 5 ≠ 4)]
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey,
        updLoc_vLocal_ne (by omega : 6 ≠ 4), updLoc_vLocal_eq, hoLift, beq_self_eq_true] at hb3 hb5 hte ⊢
      rw [hte, hb3, hb5]

/-! ## 6. Negative & Positive Controls -/

/-- Negative control: `is-eq-ty` demands exact syntactic level equality and refuses `imax 1 0`
    in place of `l-zero` even though `Level.SemEq (.imax (.succ .zero) .zero) .zero`. -/
theorem negative_control_eq_ty_refuses_non_syntactic_imax {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (body : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "is-eq-ty" [.app "l-zero" [],
          .app "Pi" [.app "Sort" [mkKLevel (.imax (.succ .zero) .zero)], .lam body]]) := by
  intro hd
  obtain ⟨_, heq, _⟩ := is_eq_ty_sound hS hΓ hd
  simp [mkKLevel] at heq

/-- Negative control: `quot-prereq-ok` refuses a store where `Eq` is registered `isUnsafe = tt`. -/
theorem negative_control_unsafe_eq_refused {maxNat} {Γ} (hΓ : CtxOnlyFamHeads Γ)
    (u ety rnm : TTerm) :
    let store : TTerm → Prop := fun a =>
      a = .app "env-ind" [nmEq,
        .app "ind-entry" [.app "ihdr" [nmEq, mkTList [u], ety],
          .app "ind-counts" [.code 2, .code 1, .code 0],
          .app "imeta" [mkTList [nmEq], mkTList [rnm],
            .app "ind-flags" [.app "ff" [], .app "tt" [], .app "ff" []]]]]
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "quot-prereq-ok" [.app "unit" []]) := by
  intro store hd
  have hS : StoreHeadsOnly store := fun a ha => by
    subst ha; exact ⟨"env-ind", _, rfl, by decide⟩
  obtain ⟨_, _, _, _, _, hind, _, _, _⟩ := quot_prereq_ok_sound hS hΓ hd
  dsimp only [store] at hind
  simp [nmEq, mkKName, KName.mkSimple, mkTList] at hind

/-- Negative control: forged `propext : Prop` is refused by `std-ax-schema-ok`. -/
theorem negative_control_forged_propext_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "std-ax-schema-ok" [nmPropext, .app "nil" [], eProp]) := by
  intro hd
  rcases std_ax_schema_ok_sound hS hΓ hd with
    ⟨_, _, _, _, ⟨_, hpi, _⟩⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _, _⟩
  · simp [eProp] at hpi
  · simp [nmPropext, nmChoice, mkKName, KName.mkSimple, KName.mkStr2] at hne
  · simp [nmPropext, nmQuotSound, mkKName, KName.mkSimple, KName.mkStr2] at hne
  · exact hne rfl

/-- Negative control: forged `Classical.choice` with `0` universe params is refused. -/
theorem negative_control_forged_choice_no_lps_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (ty : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "std-ax-schema-ok" [nmChoice, .app "nil" [], ty]) := by
  intro hd
  rcases std_ax_schema_ok_sound hS hΓ hd with
    ⟨hne, _⟩ | ⟨_, u, hlps, _, _⟩ | ⟨hne, _⟩ | ⟨_, hne, _⟩
  · simp [nmPropext, nmChoice, mkKName, KName.mkSimple, KName.mkStr2] at hne
  · simp [mkTList] at hlps
  · simp [nmChoice, nmQuotSound, mkKName, KName.mkStr2] at hne
  · exact hne rfl

/-- Negative control: `nm-not-reserved-quot` refuses shadowing `Quot.lift` once `Quot` is admitted. -/
theorem negative_control_quot_lift_shadow_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ)
    (hq : store (.app "env-quot" [nmQuot, .app "qk-type" []])) :
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "nm-not-reserved-quot" [nmQuotLift]) := by
  intro hd
  rcases nm_not_reserved_quot_sound hS hΓ hd with hno | ⟨_, _, _, hne, _⟩
  · exact hno (.app "qk-type" []) ⟨rfl, rfl, rfl⟩ hq
  · exact hne rfl

/-- Negative control: safe context refuses both `s-partial` and `s-unsafe` constants. -/
theorem negative_control_safety_ordering {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "safety-ok" [.app "s-unsafe" [], .app "s-safe" []]) ∧
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "safety-ok" [.app "s-partial" [], .app "s-safe" []]) := by
  constructor <;> intro hd
  · rcases safety_ok_sound hS hΓ hd with h | ⟨h, _⟩ | ⟨_, h⟩ <;>
      exact absurd (Term.app.inj h).1 (by decide)
  · rcases safety_ok_sound hS hΓ hd with h | ⟨_, hne⟩ | ⟨h, _⟩
    · exact absurd (Term.app.inj h).1 (by decide)
    · exact hne rfl
    · exact absurd (Term.app.inj h).1 (by decide)

/-- Negative control: `expr-lvl-eq (Sort (imax 1 u)) (Sort 0)` is unprovable. -/
theorem negative_control_expr_lvl_eq_imax {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (u : KName) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "expr-lvl-eq"
          [.app "Sort" [mkKLevel (.imax (.succ .zero) (.param u))],
           .app "Sort" [mkKLevel .zero]]) := by
  intro hd
  have h := expr_lvl_eq_sound hS hΓ hd
  generalize he1 : Term.app "Sort" [mkKLevel (.imax (.succ .zero) (.param u))] = t1 at h
  generalize he2 : Term.app "Sort" [mkKLevel .zero] = t2 at h
  cases h with
  | refl _ =>
      rw [← he1] at he2; simp [mkKLevel] at he2
  | sort hsem =>
      have h1 := (List.cons.inj (Term.app.inj he1).2).1
      have h2 := (List.cons.inj (Term.app.inj he2).2).1
      have := hsem _ _ (h1 ▸ toKLevel?_mkKLevel _) (h2 ▸ toKLevel?_mkKLevel _) (fun _ => 1)
      simp [Level.eval] at this
  | const _ | app _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ | proj _ =>
      exact absurd (Term.app.inj he1).1 (by decide)

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr
