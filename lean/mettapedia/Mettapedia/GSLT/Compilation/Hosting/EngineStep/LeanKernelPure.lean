module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelNested

/-!
# Lean 4 Kernel — Pure Structural Soundness (Parts 6, 8a, 8c)

Specification-independent inversion wrappers and exact soundness theorems for the pure
structural, anti-shadowing, identity-guard, and syntactic-uniformity predicates in
`lpRulesPart6`, `lpRulesPart8a`, and `lpRulesPart8c`:

- **Reusable store extractors & part inverters:** `env_def_sound`, `env_rec_sound`,
  `cfg_policy_sound`, `cfg_policy_sealed_sound`, `ind_lock_sound`, `pending_ind_sound`,
  `ind_committed_sound`, `inv_part6`/`step_part6`, `inv_part8a`/`step_part8a`,
  `inv_part8c`/`step_part8c`.
- **Part 8a & 8c pure structural rules (`37` rules):**
  - `hints-lt` (`0..3`): strict order `h-opaque < h-reg n < h-abbrev` and `a < b`.
  - `val-tag` (`4..9`) and `not-same-val` (`10..11`): head-constructor discrimination.
  - `nat-head-b` (`12..19`): exact `Nat.succ` (1 arg) and 14 `Nat` binary ops (2 args)
    with empty universe level lists.
  - `struct-of-ctor` (`32`): structure eligibility (non-recursive, single inductive,
    zero indices, zero nested inductives, single constructor index `0`).
  - `is-id1` / `is-id2` / `is-id2-if` (`69..74`): exact two-binder identity-body guard
    used before firing `eagerReduce`.
  - `quot-ready` (`80..84`): presence of all four `Quot.{,mk,lift,ind}` entries.
  - `rec-ctor-lvls` (`99..100`): matching or dropping the single extra elimination level.
  - `peel-lams-unused` (`108..109`): peeling `n` unused leading `Lam` binders.
  - `head-hint` (`8c: 43..45`), `not-ty-or-lam` (`8c: 78`), `head-not-const` (`8c: 80..81`).
- **Part 6 pure structural rules (`48` rules):**
  - `mk-ind-consts` (`13..14`), `entry-nm` (`122..125`), `entry-names` (`126..127`),
    `find-entry` (`128..129`), `nms-all-fresh` (`130..131`), `find-ind-const` (`108..110`),
    `match-prefix` (`111..114`), `rec-lps-match` (`142..143`), `ind-np-of` (`165..166`).
  - `fresh-elim-lvl` / `fel-k` (`67..69`) and `pick-elim-lvl` (`70..71`): guarantees the
    synthesized elimination level parameter `_elim.n` never shadows any user level parameter.
  - `field-lvl-ok` (`42..43`): `Prop` impredicativity or semantic universe bound `fu ≤ rl`.
  - `chk-ctor-uniform` / `chk-unif-*` (`21..38`): full syntactic uniformity over every
    occurrence of a mutual inductive (including inside dead/erased subterms) and rejection
    of `Proj` from a mutual inductive name.
- **Positive and negative controls** covering `hints-lt`, forged `eagerReduce` bodies,
  `_elim.0` anti-shadowing, and non-uniform erased occurrences.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelNested

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

private theorem sprem_to_holds {R : ScopedInst String TTerm → Prop} {Γ : TCtx}
    {ps : List (ScopedPrem String TTerm)} (hp : ∀ p ∈ ps, SPremDerivable R Γ p) :
    ∀ p ∈ ps, PremHoldsCtx (SDerivable R) Γ p :=
  fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
    (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)

private theorem foldl_max_ge : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b
  | [], _ => Nat.le_refl _
  | x :: xs, b => Nat.le_trans (Nat.le_max_left b x) (foldl_max_ge xs _)

private theorem foldl_max_mem : ∀ (xs : List Nat) (b y : Nat), y ∈ xs → y ≤ xs.foldl max b
  | [], _, _, hm => nomatch hm
  | x :: xs, b, y, hm => by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact Nat.le_trans (Nat.le_max_right b y) (foldl_max_ge xs _)
      · exact foldl_max_mem xs _ _ ht

private theorem exists_fresh_above (bound : Nat) (L : List Nat) :
    ∃ k : Nat, bound ≤ k ∧ k ∉ L :=
  ⟨L.foldl max bound + 1,
    Nat.le_trans (foldl_max_ge L bound) (Nat.le_succ _),
    fun hm => by have := foldl_max_mem L bound _ hm; omega⟩

private theorem cofinite_of_above (bound : Nat) (L : List Nat) {P : Nat → Prop}
    (h : ∀ k, bound ≤ k → k ∉ L → P k) :
    ∃ L' : List Nat, ∀ k, k ∉ L' → P k := by
  refine ⟨L ++ List.range bound, fun k hk => h k ?_ (fun hm => hk (List.mem_append_left _ hm))⟩
  exact Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))

private theorem neq_loc_app1 {n bound : Nat} {wild : Nat → Bool} {τ : HOSolution}
    (hwf : solWf n bound τ) {i j : Nat} (hi : i < n)
    (hwi : wild i = false) (hwj : wild j = true)
    {h : String} (hApp : h ≠ "@apply") (hTxt : h ≠ "@text")
    (hd : hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 (.loc i))
      (hoSW (hoMaskWilds wild τ) 0 (.app h [.loc j])) = true) (u : TTerm) :
    hoSW τ 0 (.loc i) ≠ .app h [u] := by
  have ha := hoSW_mask_eq_of_noWild (wild := wild) (τ := τ) 0 (.loc i) (by simp [noWild, hwi])
  have hb : hoSW (hoMaskWilds wild τ) 0 (.app h [.loc j]) = .app h [.loc j] := by
    simp [hoSW, hoSWAppFrom, hoSWList, hApp, hoSWKey, hoMaskWilds, hoTermOfKey, hwj]
  rw [ha, hb] at hd
  have hgn := solWf_hoSW_loc_groundNormal hwf hi
  exact hoDiffers_ne_app1 hd hApp hTxt hgn.1 hgn.2.1 hgn.2.2 u

private theorem neq_loc_app2 {n bound : Nat} {wild : Nat → Bool} {τ : HOSolution}
    (hwf : solWf n bound τ) {i j₁ j₂ : Nat} (hi : i < n) (hne : j₁ ≠ j₂)
    (hwi : wild i = false) (hw1 : wild j₁ = true) (hw2 : wild j₂ = true)
    {h : String} (hApp : h ≠ "@apply") (hTxt : h ≠ "@text")
    (hd : hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 (.loc i))
      (hoSW (hoMaskWilds wild τ) 0 (.app h [.loc j₁, .loc j₂])) = true) (u₁ u₂ : TTerm) :
    hoSW τ 0 (.loc i) ≠ .app h [u₁, u₂] := by
  have ha := hoSW_mask_eq_of_noWild (wild := wild) (τ := τ) 0 (.loc i) (by simp [noWild, hwi])
  have hb : hoSW (hoMaskWilds wild τ) 0 (.app h [.loc j₁, .loc j₂]) = .app h [.loc j₁, .loc j₂] := by
    simp [hoSW, hoSWAppFrom, hoSWList, hApp, hoSWKey, hoMaskWilds, hoTermOfKey, hw1, hw2]
  rw [ha, hb] at hd
  have hgn := solWf_hoSW_loc_groundNormal hwf hi
  exact hoDiffers_ne_app2 hne hd hApp hTxt hgn.1 hgn.2.1 hgn.2.2 u₁ u₂

/-! ## 1. Remaining Store Extractors & Part 6 / 8a / 8c Inversion Wrappers -/

theorem env_def_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm d}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-def" [nm, d])) :
    store (.app "env-def" [nm, d]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem env_rec_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm r}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-rec" [nm, r])) :
    store (.app "env-rec" [nm, r]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem cfg_policy_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {k p}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "cfg-policy" [k, p])) :
    store (.app "cfg-policy" [k, p]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem cfg_policy_sealed_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {k u}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "cfg-policy-sealed" [k, u])) :
    store (.app "cfg-policy-sealed" [k, u]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem ind_lock_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {k u}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "ind-lock" [k, u])) :
    store (.app "ind-lock" [k, u]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem pending_ind_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {k p}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "pending-ind" [k, p])) :
    store (.app "pending-ind" [k, p]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem ind_committed_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {k u}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "ind-committed" [k, u])) :
    store (.app "ind-committed" [k, u]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

theorem inv_part6 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart6 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart6), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part6 h2 h3 h4 h5 h7 h8a h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

theorem step_part6 {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart6 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart6),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part6 h2 h3 h4 h5 h7 h8a h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

theorem inv_part8a {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart8a ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart8a), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part8a h2 h3 h4 h5 h6 h7 h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

theorem step_part8a {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart8a ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart8a),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part8a h2 h3 h4 h5 h6 h7 h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

theorem inv_part8c {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart8c ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart8c), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part8c h2 h3 h4 h5 h6 h7 h8a h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

theorem step_part8c {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart8c ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart8c),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part8c h2 h3 h4 h5 h6 h7 h8a h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

/-! ## 2. Part 8a & 8c Pure Structural Helpers (`37` rules) -/

/-- Exact soundness of `hints-lt` (`hlt/{oa,or,ra,rr}`, `8a: 0..3`). -/
theorem hints_lt_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {h1 h2 : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "hints-lt" [h1, h2])) :
    (h1 = .app "h-opaque" [] ∧ h2 = .app "h-abbrev" []) ∨
    (h1 = .app "h-opaque" [] ∧ ∃ x, h2 = .app "h-reg" [x]) ∨
    ((∃ x, h1 = .app "h-reg" [x]) ∧ h2 = .app "h-abbrev" []) ∨
    (∃ a b : Nat, h1 = .app "h-reg" [.code (a : Int)] ∧ h2 = .app "h-reg" [.code (b : Int)] ∧ a < b) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [0, 1, 2, 3]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl hce
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inl ⟨hce.1, _, hce.2⟩)
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inl ⟨⟨_, hce.1⟩, hce.2⟩))
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
    obtain ⟨p1, hp1e, hnil⟩ := inv_prem_atom hp1
    rw [inv_prem_nil hnil] at hp1e
    have hble := sprem_req (hp _ (hp1e ▸ List.mem_cons_self))
    have hne := hoDiffers_neq_loc_loc hwf (i := 0) (j := 1) (by decide) (by decide)
      (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hble hne
    obtain ⟨na, nb, ha, hb, hbt⟩ := nat_ble_sound hS hΓ hble
    have hle : na ≤ nb := by
      cases hc : decide (na ≤ nb) with
      | true => exact of_decide_eq_true hc
      | false => rw [hc] at hbt; simp [boolTerm] at hbt
    have hnab : na ≠ nb := fun he => by subst he; exact hne (ha.trans hb.symm)
    exact .inr (.inr (.inr ⟨na, nb, hce.1.trans (congrArg (fun t => Term.app "h-reg" [t]) ha),
      hce.2.trans (congrArg (fun t => Term.app "h-reg" [t]) hb), Nat.lt_of_le_of_ne hle hnab⟩))

/-- Exact soundness of `val-tag` (`vt/{s,n,st,l,p,o}`, `8a: 4..9`). -/
theorem val_tag_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e tag : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "val-tag" [e, tag])) :
    (tag = .code 1 ∧ ∃ u, e = .app "Sort" [u]) ∨
    (tag = .code 2 ∧ ∃ n, e = .app "NatLit" [n]) ∨
    (tag = .code 3 ∧ ∃ s, e = .app "StrLit" [s]) ∨
    (tag = .code 4 ∧ ∃ d b, e = .app "Lam" [d, b]) ∨
    (tag = .code 5 ∧ ∃ d b, e = .app "Pi" [d, b]) ∨
    (tag = .code 0 ∧ (∀ u, e ≠ .app "Sort" [u]) ∧ (∀ n, e ≠ .app "NatLit" [n]) ∧
      (∀ s, e ≠ .app "StrLit" [s]) ∧ (∀ d b, e ≠ .app "Lam" [d, b]) ∧
      (∀ d b, e ≠ .app "Pi" [d, b])) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [4, 5, 6, 7, 8, 9]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨hce.2, _, hce.1⟩
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inl ⟨hce.2, _, hce.1⟩)
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inl ⟨hce.2, _, hce.1⟩))
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inr (.inl ⟨hce.2, _, _, hce.1⟩)))
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inr (.inr (.inl ⟨hce.2, _, _, hce.1⟩))))
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hn1, r1⟩ := inv_prem_neq hpi
    obtain ⟨hn2, r2⟩ := inv_prem_neq r1
    obtain ⟨hn3, r3⟩ := inv_prem_neq r2
    obtain ⟨hn4, r4⟩ := inv_prem_neq r3
    obtain ⟨hn5, _⟩ := inv_prem_neq r4
    have e1 := neq_loc_app1 hwf (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide) (by decide) hn1
    have e2 := neq_loc_app1 hwf (i := 0) (j := 2) (by decide) (by decide) (by decide) (by decide) (by decide) hn2
    have e3 := neq_loc_app1 hwf (i := 0) (j := 3) (by decide) (by decide) (by decide) (by decide) (by decide) hn3
    have e4 := neq_loc_app2 hwf (i := 0) (j₁ := 4) (j₂ := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn4
    have e5 := neq_loc_app2 hwf (i := 0) (j₁ := 6) (j₂ := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn5
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce e1 e2 e3 e4 e5
    rcases hce with ⟨rfl, rfl⟩
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl, e1, e2, e3, e4, e5⟩))))

/-- Exact soundness of `not-same-val` (`dnsv/{0,d}`, `8a: 10..11`). -/
theorem not_same_val_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {t s : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "not-same-val" [t, s])) :
    ((∀ u, t ≠ .app "Sort" [u]) ∧ (∀ n, t ≠ .app "NatLit" [n]) ∧ (∀ st, t ≠ .app "StrLit" [st]) ∧
      (∀ d b, t ≠ .app "Lam" [d, b]) ∧ (∀ d b, t ≠ .app "Pi" [d, b])) ∨
    (∃ kt ks : TTerm, kt ≠ .code 0 ∧ kt ≠ ks ∧
      SDerivable (LeanTheory maxNat store) Γ (.app "val-tag" [t, kt]) ∧
      SDerivable (LeanTheory maxNat store) Γ (.app "val-tag" [s, ks])) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [10, 11]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hvt := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hvt
    rcases hce with ⟨rfl, rfl⟩
    rcases val_tag_sound hS hΓ hvt with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    all_goals first | exact .inl h | cases h
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨hn0, q2⟩ := inv_prem_neq q1
    obtain ⟨p2, hp2, q3⟩ := inv_prem_atom q2
    obtain ⟨hnd, hnil⟩ := inv_prem_neq q3
    rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
    have ht1 := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have ht2 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have hm1 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart8a 11).isWild)
      (τ := τ) 0 (.loc 1) (by decide)
    dsimp only [ruleAt, lpRulesPart8a] at hm1
    have hne0 : hoSW τ 0 (.loc 1) ≠ .code 0 :=
      hoDiffers_ne_of_ground (by rw [hm1] at hn0; exact hn0)
        (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 1) hwf (by decide))) rfl
    have hne13 := hoDiffers_neq_loc_loc hwf (i := 1) (j := 3) (by decide) (by decide)
      (by decide) (by decide) hnd
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ht1 ht2 hne0 hne13
    rcases hce with ⟨rfl, rfl⟩
    exact .inr ⟨_, _, hne0, hne13, ht1, ht2⟩

/-- The `14` binary `Nat` kernel reduction operator names. -/
def natBinOpNames : List String :=
  ["add", "sub", "mul", "pow", "gcd", "mod", "div",
   "land", "lor", "xor", "shiftLeft", "shiftRight", "beq", "ble"]

/-- Exact `tt`-soundness of `nat-head-b` (`nhb/{s,b,nc,ul,cn,np,n1,n0}`, `8a: 12..19`). -/
theorem nat_head_b_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {h as b : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nat-head-b" [h, as, b])) :
    b = .app "ff" [] ∨
    (b = .app "tt" [] ∧
      ((h = .app "Const" [mkKName (.str (.str .anonymous "Nat") "succ"), .app "nil" []] ∧
        ∃ a, as = mkTList [a]) ∨
       (∃ op ∈ natBinOpNames,
        h = .app "Const" [mkKName (.str (.str .anonymous "Nat") op), .app "nil" []] ∧
        ∃ a₁ a₂, as = mkTList [a₁, a₂]))) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [12, 13, 14, 15, 16, 17, 18, 19]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inr ⟨rfl, .inl ⟨rfl, _, rfl⟩⟩
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hin := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin
    rcases hce with ⟨rfl, rfl, rfl⟩
    have hops : toTList? (mkTList (natBinOpNames.map Term.str)) = some (natBinOpNames.map Term.str) :=
      toTList?_mkTList _
    rcases nm_in_sound hS hΓ hops hin with ⟨htt, hmem⟩ | ⟨hff, _⟩
    · obtain ⟨op, hopMem, hopEq⟩ := List.mem_map.mp hmem
      exact .inr ⟨htt, .inr ⟨op, hopMem, by rw [← hopEq]; rfl, _, _, rfl⟩⟩
    · exact .inl hff
  all_goals
    obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl hce.2.2

/-- Exact soundness of `struct-of-ctor` (`soc/ok`, `8a: 32`). -/
theorem struct_of_ctor_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {c indNm np nf clps cty : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "struct-of-ctor" [c, indNm, np, nf, clps, cty])) :
    (∃ csaf, store (.app "env-ctor" [c,
      .app "ctor-entry" [.app "ihdr" [c, clps, cty], indNm,
        .app "cinfo" [.code 0, .app "pair" [np, nf], csaf]]])) ∧
    (∃ ihdr isRef isUns, store (.app "env-ind" [indNm,
      .app "ind-entry" [ihdr, .app "ind-counts" [np, .code 0, .code 0],
        .app "imeta" [mkTList [indNm], mkTList [c],
          .app "ind-flags" [.app "ff" [], isRef, isUns]]]])) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [32]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart8a] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
  obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
  rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
  have hc := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
  have hi' := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hc hi'
  rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨_, env_ctor_sound hΓ hc⟩, ⟨_, _, _, env_ind_sound hΓ hi'⟩⟩

/-- Exact syntactic 1-binder identity predicate (`Lam d (x. x)` cofinitely). -/
def IsId1Body (v : TTerm) : Prop :=
  ∃ d b, v = .app "Lam" [d, .lam b] ∧ ∃ L : List Nat, ∀ k, k ∉ L → openLam b (freshAtom k) = freshAtom k

/-- Exact syntactic 2-binder identity predicate (`Lam d1 (_. Lam d2 (x. x))` cofinitely),
    required for `eagerReduce` reduction. -/
def IsId2Body (v : TTerm) : Prop :=
  ∃ d b, v = .app "Lam" [d, .lam b] ∧ ∃ L : List Nat, ∀ k, k ∉ L → IsId1Body (openLam b (freshAtom k))

/-- Exact soundness of `is-id1` (`id1/{lam,no}`, `8a: 73..74`). -/
theorem is_id1_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {v r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-id1" [v, r])) :
    (r = .app "tt" [] ∧ IsId1Body v) ∨ (r = .app "ff" [] ∧ ¬ IsId1Body v) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [73, 74]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
    have hc : v = .app "Lam" [hoSW τ 0 (.loc 3), .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] ∧
        r = hoSW τ 0 (.loc 2) := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact hce
    rcases hc with ⟨rfl, rfl⟩
    let k0 := (L.foldl max bound) + 1
    have hbk0 : bound ≤ k0 := by
      have : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b := fun xs => by
        induction xs with
        | nil => intro b; exact Nat.le_refl _
        | cons x xs ih => intro b; exact Nat.le_trans (Nat.le_max_left b x) (ih _)
      exact Nat.le_trans (this L bound) (Nat.le_succ _)
    have hk0 : k0 ∉ L := by
      have hmem : ∀ (xs : List Nat) (b y : Nat), y ∈ xs → y ≤ xs.foldl max b := fun xs => by
        induction xs with
        | nil => intro _ _ hm; cases hm
        | cons x xs ih =>
            intro b y hm; rcases List.mem_cons.mp hm with rfl | ht
            · have : ∀ (ys : List Nat) (c : Nat), c ≤ ys.foldl max c := fun ys => by
                induction ys with
                | nil => intro c; exact Nat.le_refl _
                | cons z zs ihz => intro c; exact Nat.le_trans (Nat.le_max_left c z) (ihz _)
              exact Nat.le_trans (Nat.le_max_right b y) (this xs _)
            · exact ih _ _ ht
      intro hm; have := hmem L bound k0 hm; omega
    have h0 := hL k0 hbk0 hk0
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_eq, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at h0
    rcases eq_b_sound hS hΓ h0 with ⟨htt, _⟩ | ⟨hff, _⟩
    · refine .inl ⟨htt, _, _, rfl, cofinite_of_above bound L fun k hbk hk => ?_⟩
      have hkD := hL k hbk hk
      simp only [List.map_cons, List.map_nil, hoSW_updLoc_eq, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hkD
      rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
      rcases eq_b_sound hS hΓ hkD with ⟨_, heq⟩ | ⟨hbad, _⟩
      · exact heq
      · rw [htt] at hbad; exact absurd (Term.app.inj hbad).1 (by decide)
    · refine .inr ⟨hff, fun ⟨_, b', heq, L', hL'⟩ => ?_⟩
      have hb : hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]) = b' :=
        Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj heq).2).2).1
      subst hb
      let k1 := ((L ++ L').foldl max bound) + 1
      have hfoldGe : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b := fun xs => by
        induction xs with
        | nil => intro b; exact Nat.le_refl _
        | cons x xs ih => intro b; exact Nat.le_trans (Nat.le_max_left b x) (ih _)
      have hfoldMem : ∀ (xs : List Nat) (b y : Nat), y ∈ xs → y ≤ xs.foldl max b := fun xs => by
        induction xs with
        | nil => intro _ _ hm; cases hm
        | cons x xs ih =>
            intro b y hm; rcases List.mem_cons.mp hm with rfl | ht
            · exact Nat.le_trans (Nat.le_max_right b y) (hfoldGe xs _)
            · exact ih _ _ ht
      have hbk1 : bound ≤ k1 := Nat.le_trans (hfoldGe _ _) (Nat.le_succ _)
      have hk1L : k1 ∉ L := fun hm => by
        have := hfoldMem (L ++ L') bound k1 (List.mem_append_left _ hm); omega
      have hk1L' : k1 ∉ L' := fun hm => by
        have := hfoldMem (L ++ L') bound k1 (List.mem_append_right _ hm); omega
      have hkD := hL k1 hbk1 hk1L
      simp only [List.map_cons, List.map_nil, hoSW_updLoc_eq, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hkD
      rcases eq_b_sound hS hΓ hkD with ⟨hbad, _⟩ | ⟨_, hne⟩
      · rw [hff] at hbad; exact absurd (Term.app.inj hbad).1 (by decide)
      · have heq' := hL' k1 hk1L'
        rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)] at heq'
        exact hne heq'
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hno := neq_loc_app2 hwf (i := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hno
    rcases hce with ⟨rfl, rfl⟩
    exact .inr ⟨rfl, fun ⟨d, b, he, _⟩ => hno d (.lam b) he⟩

/-- Exact soundness of `is-id2` (`id2/{lam,no}`, `8a: 71..72`): `tt` certifies `IsId2Body v`. -/
theorem is_id2_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {v r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-id2" [v, r])) :
    (r = .app "tt" [] ∧ IsId2Body v) ∨ (r = .app "ff" [] ∧ ¬ IsId2Body v) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [71, 72]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
    have hc : v = .app "Lam" [hoSW τ 0 (.loc 3), .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] ∧
        r = hoSW τ 0 (.loc 2) := by
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact hce
    rcases hc with ⟨rfl, rfl⟩
    have hfoldGe : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b := fun xs => by
      induction xs with
      | nil => intro b; exact Nat.le_refl _
      | cons x xs ih => intro b; exact Nat.le_trans (Nat.le_max_left b x) (ih _)
    have hfoldMem : ∀ (xs : List Nat) (b y : Nat), y ∈ xs → y ≤ xs.foldl max b := fun xs => by
      induction xs with
      | nil => intro _ _ hm; cases hm
      | cons x xs ih =>
          intro b y hm; rcases List.mem_cons.mp hm with rfl | ht
          · exact Nat.le_trans (Nat.le_max_right b y) (hfoldGe xs _)
          · exact ih _ _ ht
    let k0 := (L.foldl max bound) + 1
    have h0 := hL k0 (Nat.le_trans (hfoldGe _ _) (Nat.le_succ _))
      (fun hm => by have := hfoldMem L bound k0 hm; omega)
    simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at h0
    rcases is_id1_sound hS hΓ h0 with ⟨htt, _⟩ | ⟨hff, _⟩
    · refine .inl ⟨htt, _, _, rfl, cofinite_of_above bound L fun k hbk hk => ?_⟩
      have hkD := hL k hbk hk
      simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hkD
      rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
      rcases is_id1_sound hS hΓ hkD with ⟨_, hid⟩ | ⟨hbad, _⟩
      · exact hid
      · rw [htt] at hbad; exact absurd (Term.app.inj hbad).1 (by decide)
    · refine .inr ⟨hff, fun ⟨_, b', heq, L', hL'⟩ => ?_⟩
      have hb : hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]) = b' :=
        Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj heq).2).2).1
      subst hb
      let k1 := ((L ++ L').foldl max bound) + 1
      have hkD := hL k1 (Nat.le_trans (hfoldGe _ _) (Nat.le_succ _))
        (fun hm => by have := hfoldMem (L ++ L') bound k1 (List.mem_append_left _ hm); omega)
      simp only [List.map_cons, List.map_nil, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hkD
      rcases is_id1_sound hS hΓ hkD with ⟨hbad, _⟩ | ⟨_, hnot⟩
      · rw [hff] at hbad; exact absurd (Term.app.inj hbad).1 (by decide)
      · have hid := hL' k1 (fun hm => by
          have := hfoldMem (L ++ L') bound k1 (List.mem_append_right _ hm); omega)
        rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)] at hid
        exact hnot hid
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hno := neq_loc_app2 hwf (i := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hno
    rcases hce with ⟨rfl, rfl⟩
    exact .inr ⟨rfl, fun ⟨d, b, he, _⟩ => hno d (.lam b) he⟩

/-- Exact soundness of `is-id2-if` (`id2i/{f,t}`, `8a: 69..70`). -/
theorem is_id2_if_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {flag v r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-id2-if" [flag, v, r])) :
    (r = .app "tt" [] ∧ flag = .app "tt" [] ∧ IsId2Body v) ∨
    (r = .app "ff" [] ∧ (flag = .app "ff" [] ∨ (flag = .app "tt" [] ∧ ¬ IsId2Body v))) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [69, 70]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inr ⟨rfl, .inl rfl⟩
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hid := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hid
    rcases hce with ⟨rfl, rfl, rfl⟩
    rcases is_id2_sound hS hΓ hid with ⟨htt, h⟩ | ⟨hff, h⟩
    · exact .inl ⟨htt, rfl, h⟩
    · exact .inr ⟨hff, .inr ⟨rfl, h⟩⟩

/-- Exact soundness of `quot-ready` (`qr/{y,nq,nm,nl,ni}`, `8a: 80..84`). -/
theorem quot_ready_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "quot-ready" [u, r])) :
    (r = .app "tt" [] ∧
      store (.app "env-quot" [nmQuot, .app "qk-type" []]) ∧
      store (.app "env-quot" [nmQuotMk, .app "qk-ctor" []]) ∧
      store (.app "env-quot" [nmQuotLift, .app "qk-lift" []]) ∧
      store (.app "env-quot" [nmQuotInd, .app "qk-ind" []])) ∨
    (r = .app "ff" [] ∧
      ((∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuot, qk])) ∨
       (∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuotMk, qk])) ∨
       (∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuotLift, qk])) ∨
       (∀ qk, GroundNormal qk → ¬ store (.app "env-quot" [nmQuotInd, qk])))) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [80, 81, 82, 83, 84]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
    obtain ⟨p3, hp3, q3⟩ := inv_prem_atom q2
    obtain ⟨p4, hp4, hnil⟩ := inv_prem_atom q3
    rw [inv_prem_nil hnil] at hp4; rw [hp4] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
    have h1 := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have h2 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4
    exact .inl ⟨hce.2, env_quot_sound hΓ h1, env_quot_sound hΓ h2, env_quot_sound hΓ h3, env_quot_sound hΓ h4⟩
  · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hno, _⟩ := inv_prem_absent hpi
    have hw : (ruleAt lpRulesPart8a 81).isWild 0 = true := by decide
    dsimp only [ruleAt, lpRulesPart8a] at hw
    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart8a 81).isWild τ) 0 (.app "env-quot" [nmQuot, .loc 0]) = .app "env-quot" [nmQuot, .loc 0] := by
      dsimp only [ruleAt, lpRulesPart8a]
      simp [nmQuot, KName.mkSimple, mkKName, hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨hce.2, .inl (absent_bin_wild_sound (head := "env-quot") (by decide) (by decide) ⟨rfl, rfl, rfl⟩ hpat hno)⟩
  · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨_, _, q1⟩ := inv_prem_atom hpi
    obtain ⟨hno, _⟩ := inv_prem_absent q1
    have hw : (ruleAt lpRulesPart8a 82).isWild 0 = true := by decide
    dsimp only [ruleAt, lpRulesPart8a] at hw
    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart8a 82).isWild τ) 0 (.app "env-quot" [nmQuotMk, .loc 0]) = .app "env-quot" [nmQuotMk, .loc 0] := by
      dsimp only [ruleAt, lpRulesPart8a]
      simp [nmQuotMk, KName.mkStr2, mkKName, hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨hce.2, .inr (.inl (absent_bin_wild_sound (head := "env-quot") (by decide) (by decide) ⟨rfl, rfl, rfl⟩ hpat hno))⟩
  · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨_, _, q1⟩ := inv_prem_atom hpi
    obtain ⟨_, _, q2⟩ := inv_prem_atom q1
    obtain ⟨hno, _⟩ := inv_prem_absent q2
    have hw : (ruleAt lpRulesPart8a 83).isWild 0 = true := by decide
    dsimp only [ruleAt, lpRulesPart8a] at hw
    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart8a 83).isWild τ) 0 (.app "env-quot" [nmQuotLift, .loc 0]) = .app "env-quot" [nmQuotLift, .loc 0] := by
      dsimp only [ruleAt, lpRulesPart8a]
      simp [nmQuotLift, KName.mkStr2, mkKName, hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨hce.2, .inr (.inr (.inl (absent_bin_wild_sound (head := "env-quot") (by decide) (by decide) ⟨rfl, rfl, rfl⟩ hpat hno)))⟩
  · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨_, _, q1⟩ := inv_prem_atom hpi
    obtain ⟨_, _, q2⟩ := inv_prem_atom q1
    obtain ⟨_, _, q3⟩ := inv_prem_atom q2
    obtain ⟨hno, _⟩ := inv_prem_absent q3
    have hw : (ruleAt lpRulesPart8a 84).isWild 0 = true := by decide
    dsimp only [ruleAt, lpRulesPart8a] at hw
    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart8a 84).isWild τ) 0 (.app "env-quot" [nmQuotInd, .loc 0]) = .app "env-quot" [nmQuotInd, .loc 0] := by
      dsimp only [ruleAt, lpRulesPart8a]
      simp [nmQuotInd, KName.mkStr2, mkKName, hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨hce.2, .inr (.inr (.inr (absent_bin_wild_sound (head := "env-quot") (by decide) (by decide) ⟨rfl, rfl, rfl⟩ hpat hno)))⟩

/-- Exact soundness of `rec-ctor-lvls` (`rcl/{same,tail}`, `8a: 99..100`). -/
theorem rec_ctor_lvls_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {clps us out : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "rec-ctor-lvls" [clps, us, out])) :
    ∃ clpsL outL : List TTerm, toTList? clps = some clpsL ∧ toTList? out = some outL ∧
      clpsL.length = outL.length ∧ (us = out ∨ ∃ u0, us = .app "cons" [u0, out]) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8a hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [99, 100]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8a] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hsl := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsl
    rcases hce with ⟨rfl, rfl, rfl⟩
    obtain ⟨xsL, ysL, hxs, hys, hor⟩ := same_len_sound hS hΓ hsl
    rcases hor with ⟨_, hlen⟩ | ⟨hbad, _⟩
    · exact ⟨xsL, ysL, hxs, hys, hlen, .inl rfl⟩
    · exact absurd (Term.app.inj hbad).1 (by decide)
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hsl := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsl
    rcases hce with ⟨rfl, rfl, rfl⟩
    obtain ⟨xsL, ysL, hxs, hys, hor⟩ := same_len_sound hS hΓ hsl
    rcases hor with ⟨_, hlen⟩ | ⟨hbad, _⟩
    · exact ⟨xsL, ysL, hxs, hys, hlen, .inr ⟨_, rfl⟩⟩
    · exact absurd (Term.app.inj hbad).1 (by decide)

/-- Peeling `n` unused leading `Lam` binders (`peel-lams-unused`). -/
inductive PeelLamsUnused : Nat → TTerm → Prop
  | zero (e : TTerm) : PeelLamsUnused 0 e
  | succ {n : Nat} {d b c : TTerm} :
      (∀ u, openLam b u = c) → PeelLamsUnused n c → PeelLamsUnused (n + 1) (.app "Lam" [d, .lam b])

/-- Exact soundness of `peel-lams-unused` (`plu/{z,s}`, `8a: 108..109`). -/
theorem peel_lams_unused_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {n e : TTerm} {k : Nat} (hk : n = .code (k : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "peel-lams-unused" [n, e])) :
    PeelLamsUnused k e := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "peel-lams-unused" [n, e] => ∀ k : Nat, n = .code (k : Int) → PeelLamsUnused k e
    | _ => True
  have hall : M Γ (.app "peel-lams-unused" [n, e]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "peel-lams-unused"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "peel-lams-unused"
          · subst hh
            cases args with
            | cons n r1 => cases r1 with
              | cons e nil_ => cases nil_ with
                | nil =>
                    intro k hk
                    obtain ⟨rl, hrM, hi⟩ := step_part8a hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [108, 109]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart8a] at hrM
                    rcases hrM with rfl | rfl
                    · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rw [hk] at hce; have : k = 0 := Int.ofNat.inj (Term.code.inj hce.1)
                      subst this; exact .zero _
                    · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨hneq, q1⟩ := inv_prem_neq hpi
                      obtain ⟨p1, hp1, q2⟩ := inv_prem_atom q1
                      obtain ⟨p2, hp2, q3⟩ := inv_prem_atom q2
                      obtain ⟨p3, hp3, hnil⟩ := inv_prem_atom q3
                      rw [inv_prem_nil hnil] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                      have hlic := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                      have hsub := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                      have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      dsimp only [PremHoldsCtx, M] at ih
                      have hm0 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart8a 109).isWild)
                        (τ := τ) 0 (.loc 0) (by decide)
                      dsimp only [ruleAt, lpRulesPart8a] at hm0
                      have hne0 : hoSW τ 0 (.loc 0) ≠ .code 0 :=
                        hoDiffers_ne_of_ground (by rw [hm0] at hneq; exact hneq)
                          (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) rfl
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hlic hsub ih hne0
                      rcases hce with ⟨rfl, rfl⟩
                      obtain ⟨na, nb, hna, hnb, hnr⟩ := nat_sub_sound hS hΓ' hsub
                      rw [hk] at hna hne0
                      have hka : k = na := Int.ofNat.inj (Term.code.inj hna); subst hka
                      have h1b : 1 = nb := Int.ofNat.inj (Term.code.inj hnb); subst h1b
                      have hknz : k ≠ 0 := fun hz => by subst hz; exact hne0 rfl
                      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hknz
                      simp only [Nat.succ_sub_one] at hnr
                      rcases lam_is_const_sound hS hΓ' hlic with ⟨body, c, hfn, hsome, hconst⟩ | hbad
                      · have hcEq : hoSWKey τ 0 (.vLocal 2) = c := (List.cons.inj (Term.app.inj hsome).2).1
                        have hbEq := Term.lam.inj hfn
                        rw [hbEq]
                        exact .succ (fun u => (hconst u).trans hcEq.symm) (ih hΓ' m hnr)
                      · exact absurd (Term.app.inj hbad).1 (by decide)
                | cons _ _ => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ k hk

/-- Exact soundness of `head-hint` (`hh/{def,ndef,other}`, `8c: 43..45`). -/
theorem head_hint_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {h r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "head-hint" [h, r])) :
    (∃ c us lps val hint, h = .app "Const" [c, us] ∧ r = .app "some" [hint] ∧
      store (.app "env-def" [c, .app "def-info" [lps, val, hint]])) ∨
    (r = .app "none" [] ∧
      ((∃ c us, h = .app "Const" [c, us] ∧ ∀ d, GroundNormal d → ¬ store (.app "env-def" [c, d])) ∨
       (∀ c us, h ≠ .app "Const" [c, us]))) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part8c hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [43, 44, 45]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8c] at hrM
  rcases hrM with rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hdef := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hdef
    exact .inl ⟨_, _, _, _, _, hce.1, hce.2, env_def_sound hΓ hdef⟩
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hno, _⟩ := inv_prem_absent hpi
    have hgn0 := solWf_hoSW_loc_groundNormal (i := 0) hwf (by decide)
    have hm0 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart8c 44).isWild)
      (τ := τ) 0 (.loc 0) (by decide)
    have hw1 : (ruleAt lpRulesPart8c 44).isWild 1 = true := by decide
    dsimp only [ruleAt, lpRulesPart8c] at hm0 hw1
    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart8c 44).isWild τ) 0 (.app "env-def" [.loc 0, .loc 1]) =
        .app "env-def" [hoSW τ 0 (.loc 0), .loc 1] := by
      dsimp only [ruleAt, lpRulesPart8c]
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hm0 ⊢
      exact ⟨hm0, by simp [hoSWKey, hoMaskWilds, hoTermOfKey, hw1]⟩
    have hf := absent_bin_wild_sound (head := "env-def") (by decide) (by decide) hgn0 hpat hno
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hf
    exact .inr ⟨hce.2, .inl ⟨_, _, hce.1, hf⟩⟩
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hno := neq_loc_app2 hwf (i := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hno
    rcases hce with ⟨rfl, rfl⟩
    exact .inr ⟨rfl, .inr hno⟩

/-- Exact soundness of `not-ty-or-lam` (`ntol/go`, `8c: 78`). -/
theorem not_ty_or_lam_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {t s : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "not-ty-or-lam" [t, s])) :
    (∀ u, t ≠ .app "Sort" [u]) ∧ (∀ d b, t ≠ .app "Pi" [d, b]) ∧ (∀ d b, t ≠ .app "Lam" [d, b]) ∧
    (∀ u, s ≠ .app "Sort" [u]) ∧ (∀ d b, s ≠ .app "Pi" [d, b]) ∧ (∀ d b, s ≠ .app "Lam" [d, b]) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part8c hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [78]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart8c] at hi
  obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨hn1, r1⟩ := inv_prem_neq hpi
  obtain ⟨hn2, r2⟩ := inv_prem_neq r1
  obtain ⟨hn3, r3⟩ := inv_prem_neq r2
  obtain ⟨hn4, r4⟩ := inv_prem_neq r3
  obtain ⟨hn5, r5⟩ := inv_prem_neq r4
  obtain ⟨hn6, _⟩ := inv_prem_neq r5
  have e1 := neq_loc_app1 hwf (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide) (by decide) hn1
  have e2 := neq_loc_app2 hwf (i := 0) (j₁ := 2) (j₂ := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn2
  have e3 := neq_loc_app2 hwf (i := 0) (j₁ := 4) (j₂ := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn3
  have e4 := neq_loc_app1 hwf (i := 6) (j := 7) (by decide) (by decide) (by decide) (by decide) (by decide) hn4
  have e5 := neq_loc_app2 hwf (i := 6) (j₁ := 8) (j₂ := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn5
  have e6 := neq_loc_app2 hwf (i := 6) (j₁ := 10) (j₂ := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn6
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce e1 e2 e3 e4 e5 e6
  rcases hce with ⟨rfl, rfl⟩
  exact ⟨e1, e2, e3, e4, e5, e6⟩

/-- Exact soundness of `head-not-const` (`hnc/{c,nc}`, `8c: 80..81`). -/
theorem head_not_const_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {h c : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "head-not-const" [h, c])) :
    ∀ us, h ≠ .app "Const" [c, us] := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part8c hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [80, 81]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart8c] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hwf (i := 0) (j := 1) (by decide) (by decide)
      (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne
    rcases hce with ⟨rfl, rfl⟩
    intro us heq; exact hne (List.cons.inj (Term.app.inj heq).2).1
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hno := neq_loc_app2 hwf (i := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hno
    rcases hce with ⟨rfl, rfl⟩
    intro us; exact hno _ us

/-! ## 3. Part 6 Pure Structural, Anti-Shadowing & Uniformity Helpers (`48` rules) -/

/-- Exact soundness of `mk-ind-consts` (`mk-ic/{nil,cons}`, `6: 13..14`). -/
theorem mk_ind_consts_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ns ls cs : TTerm} {nsL : List TTerm} (hns : toTList? ns = some nsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "mk-ind-consts" [ns, ls, cs])) :
    cs = mkTList (nsL.map fun n => .app "Const" [n, ls]) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "mk-ind-consts" [ns, ls, cs] =>
        ∀ nsL, toTList? ns = some nsL → cs = mkTList (nsL.map fun n => .app "Const" [n, ls])
    | _ => True
  have hall : M Γ (.app "mk-ind-consts" [ns, ls, cs]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "mk-ind-consts"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "mk-ind-consts"
          · subst hh
            cases args with
            | cons ns r1 => cases r1 with
              | cons ls r2 => cases r2 with
                | cons cs nil_ => cases nil_ with
                  | nil =>
                      intro nsL hnsL
                      obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [13, 14]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart6] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp [toTList?] at hnsL; subst hnsL; rfl
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
                        have ih := hhold _ (hp1 ▸ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hnsL
                        obtain ⟨tl, htl, rfl⟩ := hnsL
                        simp [mkTList, ih hΓ' tl htl]
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nsL hns

/-- Extract the header name of an inductive/ctor/rec/raw entry (`entry-nm`). -/
def entryNameOf? : TTerm → Option TTerm
  | .app "ind-entry" [.app "ihdr" [n, _, _], _, _] => some n
  | .app "ctor-entry" [.app "ihdr" [n, _, _], _, _] => some n
  | .app "rec-entry" [.app "ihdr" [n, _, _], _, _] => some n
  | .app "raw-ind" [n, _, _] => some n
  | _ => none

/-- Exact soundness of `entry-nm` (`enm/{ind,ctor,rec,raw}`, `6: 122..125`). -/
theorem entry_nm_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e nm : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "entry-nm" [e, nm])) :
    entryNameOf? e = some nm := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part6 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [122, 123, 124, 125]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart6] at hrM
  rcases hrM with rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    rcases hce with ⟨rfl, rfl⟩; rfl

/-- Exact soundness of `entry-names` (`enms/{nil,cons}`, `6: 126..127`). -/
theorem entry_names_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs ns : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "entry-names" [xs, ns])) :
    ∃ xsL nsL : List TTerm, toTList? xs = some xsL ∧ toTList? ns = some nsL ∧
      xsL.mapM entryNameOf? = some nsL := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "entry-names" [xs, ns] =>
        ∃ xsL nsL : List TTerm, toTList? xs = some xsL ∧ toTList? ns = some nsL ∧
          xsL.mapM entryNameOf? = some nsL
    | _ => True
  have hall : M Γ (.app "entry-names" [xs, ns]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "entry-names"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "entry-names"
          · subst hh
            cases args with
            | cons xs r1 => cases r1 with
              | cons ns nil_ => cases nil_ with
                | nil =>
                    obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [126, 127]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart6] at hrM
                    rcases hrM with rfl | rfl
                    · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rcases hce with ⟨rfl, rfl⟩
                      exact ⟨[], [], rfl, rfl, rfl⟩
                    · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                      obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                      rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                      have hen := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                      have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hen ih
                      rcases hce with ⟨rfl, rfl⟩
                      obtain ⟨tl, ntl, htl, hntl, hm⟩ := ih hΓ'
                      have h1 := entry_nm_sound hS hΓ' hen
                      exact ⟨_ :: tl, _ :: ntl, by simp only [toTList?, htl, Option.map_some]; rfl,
                        by simp only [toTList?, hntl, Option.map_some]; rfl,
                        by simp [List.mapM_cons, h1, hm]⟩
                | cons _ _ => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-- Exact soundness of `find-entry` (`fent/{hit,miss}`, `6: 128..129`). -/
theorem find_entry_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {nm xs r : TTerm} {xsL : List TTerm} (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "find-entry" [nm, xs, r])) :
    r ∈ xsL ∧ entryNameOf? r = some nm := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "find-entry" [nm, xs, r] =>
        ∀ xsL, toTList? xs = some xsL → r ∈ xsL ∧ entryNameOf? r = some nm
    | _ => True
  have hall : M Γ (.app "find-entry" [nm, xs, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "find-entry"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "find-entry"
          · subst hh
            cases args with
            | cons nm r1 => cases r1 with
              | cons xs r2 => cases r2 with
                | cons r nil_ => cases nil_ with
                  | nil =>
                      intro xsL hxsL
                      obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [128, 129]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart6] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
                        have hen := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hen
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hxsL
                        obtain ⟨tl, _, rfl⟩ := hxsL
                        exact ⟨List.mem_cons_self, entry_nm_sound hS hΓ' hen⟩
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                        obtain ⟨_, q2⟩ := inv_prem_neq q1
                        obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q2
                        rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                        have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hxsL
                        obtain ⟨tl, htl, rfl⟩ := hxsL
                        have ⟨hm, he⟩ := ih hΓ' tl htl
                        exact ⟨List.mem_cons_of_mem _ hm, he⟩
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL hxs

/-- Exact soundness of `nms-all-fresh` (`naf/{nil,cons}`, `6: 130..131`). -/
theorem nms_all_fresh_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ns : TTerm} {nsL : List TTerm} (hns : toTList? ns = some nsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nms-all-fresh" [ns])) :
    ∀ n ∈ nsL, ∀ t, GroundNormal t → ¬ store (.app "env-tag" [n, t]) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nms-all-fresh" [ns] =>
        ∀ nsL, toTList? ns = some nsL → ∀ n ∈ nsL, ∀ t, GroundNormal t → ¬ store (.app "env-tag" [n, t])
    | _ => True
  have hall : M Γ (.app "nms-all-fresh" [ns]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "nms-all-fresh"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nms-all-fresh"
          · subst hh
            cases args with
            | cons ns nil_ => cases nil_ with
              | nil =>
                  intro nsL hnsL
                  obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (ks := [130, 131]) (by decide)
                  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                  dsimp only [ruleAt, lpRulesPart6] at hrM
                  rcases hrM with rfl | rfl
                  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                    subst hce; simp [toTList?] at hnsL; subst hnsL; intro _ hm; cases hm
                  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                    obtain ⟨hno, q1⟩ := inv_prem_absent hpi
                    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom q1
                    rw [inv_prem_nil hnil] at hp1
                    have ih := hhold _ (hp1 ▸ List.mem_cons_self)
                    dsimp only [PremHoldsCtx, M] at ih
                    have hgn0 := solWf_hoSW_loc_groundNormal (i := 0) hwf (by decide)
                    have hm0 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart6 131).isWild)
                      (τ := τ) 0 (.loc 0) (by decide)
                    have hw1 : (ruleAt lpRulesPart6 131).isWild 1 = true := by decide
                    dsimp only [ruleAt, lpRulesPart6] at hm0 hw1
                    have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart6 131).isWild τ) 0 (.app "env-tag" [.loc 0, .loc 1]) =
                        .app "env-tag" [hoSW τ 0 (.loc 0), .loc 1] := by
                      dsimp only [ruleAt, lpRulesPart6]
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hm0 ⊢
                      exact ⟨hm0, by simp [hoSWKey, hoMaskWilds, hoTermOfKey, hw1]⟩
                    have hf := absent_bin_wild_sound (head := "env-tag") (by decide) (by decide) hgn0 hpat hno
                    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih hf
                    subst hce
                    simp only [toTList?, Option.map_eq_some_iff] at hnsL
                    obtain ⟨tl, htl, rfl⟩ := hnsL
                    intro n hn; rcases List.mem_cons.mp hn with rfl | hm
                    · exact hf
                    · exact ih hΓ' tl htl n hm
              | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nsL hns

/-- Exact soundness of `find-ind-const` (`fic/{nil,hit,miss}`, `6: 108..110`). -/
theorem find_ind_const_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {c cs ns i r : TTerm} {csL nsL : List TTerm} {ni : Nat}
    (hcs0 : toTList? cs = some csL) (hns0 : toTList? ns = some nsL) (hi0 : i = .code (ni : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "find-ind-const" [c, cs, ns, i, r])) :
    (r = .app "none" [] ∧ c ∉ csL) ∨
    (∃ k nVal, r = .app "some" [.app "pair" [.code ((ni + k : Nat) : Int), nVal]] ∧
      csL[k]? = some c ∧ nsL[k]? = some nVal) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "find-ind-const" [c, cs, ns, i, r] =>
        ∀ (csL nsL : List TTerm) (ni : Nat),
          toTList? cs = some csL → toTList? ns = some nsL → i = .code (ni : Int) →
          (r = .app "none" [] ∧ c ∉ csL) ∨
          (∃ k nVal, r = .app "some" [.app "pair" [.code ((ni + k : Nat) : Int), nVal]] ∧
            csL[k]? = some c ∧ nsL[k]? = some nVal)
    | _ => True
  have hall : M Γ (.app "find-ind-const" [c, cs, ns, i, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "find-ind-const"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "find-ind-const"
          · subst hh
            cases args with
            | cons c r1 => cases r1 with
              | cons cs r2 => cases r2 with
                | cons ns r3 => cases r3 with
                  | cons i r4 => cases r4 with
                    | cons r nil_ => cases nil_ with
                      | nil =>
                          intro csL nsL ni hcsL hnsL hni
                          obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [108, 109, 110]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart6] at hrM
                          rcases hrM with rfl | rfl | rfl
                          · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            simp [toTList?] at hcsL; subst hcsL
                            exact .inl ⟨rfl, by simp⟩
                          · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            simp only [toTList?, Option.map_eq_some_iff] at hcsL hnsL
                            obtain ⟨ctl, _, rfl⟩ := hcsL; obtain ⟨ntl, _, rfl⟩ := hnsL
                            exact .inr ⟨0, _, by simp [hni], rfl, rfl⟩
                          · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨hneq, q1⟩ := inv_prem_neq hpi
                            obtain ⟨p1, hp1, q2⟩ := inv_prem_atom q1
                            obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q2
                            rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                            have hsc := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                            have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            have hne := hoDiffers_neq_loc_loc hwf (i := 0) (j := 1) (by decide) (by decide)
                              (by decide) (by decide) hneq
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsc ih hne
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            simp only [toTList?, Option.map_eq_some_iff] at hcsL hnsL
                            obtain ⟨ctl, hctl, rfl⟩ := hcsL; obtain ⟨ntl, hntl, rfl⟩ := hnsL
                            obtain ⟨na, hna, hscEq, _⟩ := nat_succ_sound hS hΓ' hsc
                            rw [hni] at hna
                            have : ni = na := Int.ofNat.inj (Term.code.inj hna); subst this
                            rcases ih hΓ' ctl ntl (ni + 1) hctl hntl hscEq with ⟨hnone, hnm⟩ | ⟨k, nVal, hsome, hgk, hnk⟩
                            · exact .inl ⟨hnone, fun hm => by rcases List.mem_cons.mp hm with he | ht; exact hne he; exact hnm ht⟩
                            · refine .inr ⟨k + 1, nVal, ?_, hgk, hnk⟩
                              rw [hsome, show ni + 1 + k = ni + (k + 1) by omega]
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ csL nsL ni hcs0 hns0 hi0

/-- Exact soundness of `match-prefix` (`mpfx/{nil,emp,hit,miss}`, `6: 111..114`). -/
theorem match_prefix_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ps xs r : TTerm} {psL xsL : List TTerm}
    (hps : toTList? ps = some psL) (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "match-prefix" [ps, xs, r])) :
    (∃ rest restL, r = .app "some" [rest] ∧ toTList? rest = some restL ∧ psL ++ restL = xsL) ∨
    (r = .app "none" [] ∧ ∀ restL, psL ++ restL ≠ xsL) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "match-prefix" [ps, xs, r] =>
        ∀ psL xsL, toTList? ps = some psL → toTList? xs = some xsL →
          (∃ rest restL, r = .app "some" [rest] ∧ toTList? rest = some restL ∧ psL ++ restL = xsL) ∨
          (r = .app "none" [] ∧ ∀ restL, psL ++ restL ≠ xsL)
    | _ => True
  have hall : M Γ (.app "match-prefix" [ps, xs, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "match-prefix"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "match-prefix"
          · subst hh
            cases args with
            | cons ps r1 => cases r1 with
              | cons xs r2 => cases r2 with
                | cons r nil_ => cases nil_ with
                  | nil =>
                      intro psL xsL hpsL hxsL
                      obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [111, 112, 113, 114]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart6] at hrM
                      rcases hrM with rfl | rfl | rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp [toTList?] at hpsL; subst hpsL
                        exact .inl ⟨_, xsL, rfl, hxsL, rfl⟩
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hpsL
                        simp [toTList?] at hxsL; subst hxsL
                        obtain ⟨_, _, rfl⟩ := hpsL
                        exact .inr ⟨rfl, fun _ h => by simp at h⟩
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
                        have ih := hhold _ (hp1 ▸ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hpsL hxsL
                        obtain ⟨ptl, hptl, rfl⟩ := hpsL; obtain ⟨xtl, hxtl, rfl⟩ := hxsL
                        rcases ih hΓ' ptl xtl hptl hxtl with ⟨rest, restL, hr, hrt, happ⟩ | ⟨hr, hno⟩
                        · exact .inl ⟨rest, restL, hr, hrt, by simp [happ]⟩
                        · exact .inr ⟨hr, fun restL h => hno restL (List.cons.inj h).2⟩
                      · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨hneq, _⟩ := inv_prem_neq hpi
                        have hne := hoDiffers_neq_loc_loc hwf (i := 0) (j := 1) (by decide) (by decide)
                          (by decide) (by decide) hneq
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        simp only [toTList?, Option.map_eq_some_iff] at hpsL hxsL
                        obtain ⟨_, _, rfl⟩ := hpsL; obtain ⟨_, _, rfl⟩ := hxsL
                        exact .inr ⟨rfl, fun _ h => hne (List.cons.inj h).1⟩
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ psL xsL hps hxs

/-- Canonical synthesized elimination level parameter name `_elim.n`. -/
def elimLvlName (n : Nat) : TTerm :=
  mkKName (.num (.str .anonymous "_elim") n)

/-- Exact soundness of `fresh-elim-lvl` (`fel/go`, `6: 67`) and `fel-k` (`felk/{f,t}`, `6: 68..69`):
    guarantees the picked `_elim.n` (`nk ≤ n`) is **not** in `lpsL` (never shadows a user level param). -/
theorem fresh_elim_lvl_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {lps k en : TTerm} {lpsL : List TTerm} {nk : Nat}
    (hlps : toTList? lps = some lpsL) (hk : k = .code (nk : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "fresh-elim-lvl" [lps, k, en])) :
    ∃ n : Nat, nk ≤ n ∧ en = elimLvlName n ∧ elimLvlName n ∉ lpsL := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "fresh-elim-lvl" [lps, k, en] =>
        ∀ (lpsL : List TTerm) (nk : Nat), toTList? lps = some lpsL → k = .code (nk : Int) →
          ∃ n : Nat, nk ≤ n ∧ en = elimLvlName n ∧ elimLvlName n ∉ lpsL
    | .app "fel-k" [hit, k, lps, en] =>
        ∀ (lpsL : List TTerm) (nk : Nat), toTList? lps = some lpsL → k = .code (nk : Int) →
          (hit = .app "ff" [] → elimLvlName nk ∉ lpsL) →
          ∃ n : Nat, nk ≤ n ∧ en = elimLvlName n ∧ elimLvlName n ∉ lpsL
    | _ => True
  have hall : M Γ (.app "fresh-elim-lvl" [lps, k, en]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases h1 : h = "fresh-elim-lvl"
          · subst h1; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h2 : h = "fel-k"
          · subst h2; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          simp [h1, h2]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases h1 : h = "fresh-elim-lvl"
          · subst h1
            cases args with
            | cons lps r1 => cases r1 with
              | cons k r2 => cases r2 with
                | cons en nil_ => cases nil_ with
                  | nil =>
                      intro lpsL nk hlpsL hnk
                      obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [67]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
                      subst hrM; dsimp only [ruleAt, lpRulesPart6] at hi
                      obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                      obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                      rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                      have hin := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                      have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                      rcases hce with ⟨rfl, rfl, rfl⟩
                      refine ih hΓ' lpsL nk hlpsL hnk (fun hff => ?_)
                      rcases nm_in_sound hS hΓ' hlpsL hin with ⟨htt, _⟩ | ⟨_, hnot⟩
                      · rw [hff] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                      · rw [hnk] at hnot; exact hnot
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h2 : h = "fel-k"
          · subst h2
            cases args with
            | cons hit r1 => cases r1 with
              | cons k r2 => cases r2 with
                | cons lps r3 => cases r3 with
                  | cons en nil_ => cases nil_ with
                    | nil =>
                        intro lpsL nk hlpsL hnk hnf
                        obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [68, 69]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart6] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact ⟨nk, Nat.le_refl _, by rw [hnk]; rfl, hnf rfl⟩
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                          rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                          have hsc := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsc ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          obtain ⟨na, hna, hscEq, _⟩ := nat_succ_sound hS hΓ' hsc
                          rw [hnk] at hna
                          have : nk = na := Int.ofNat.inj (Term.code.inj hna); subst this
                          obtain ⟨n, hge, heq, hnot⟩ := ih hΓ' lpsL (nk + 1) hlpsL hscEq
                          exact ⟨n, by omega, heq, hnot⟩
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          simp [h1, h2]
      | _ => trivial) hd
  exact hall hΓ lpsL nk hlps hk

/-- Exact soundness of `pick-elim-lvl` (`pel/{t,f}`, `6: 70..71`). -/
theorem pick_elim_lvl_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {large lps lvls el rlps rlvls : TTerm} {lpsL : List TTerm}
    (hlps : toTList? lps = some lpsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "pick-elim-lvl" [large, lps, lvls, el, rlps, rlvls])) :
    (large = .app "tt" [] ∧ ∃ n : Nat, elimLvlName n ∉ lpsL ∧
      el = .app "l-param" [elimLvlName n] ∧
      rlps = .app "cons" [elimLvlName n, lps] ∧
      rlvls = .app "cons" [.app "l-param" [elimLvlName n], lvls]) ∨
    (large = .app "ff" [] ∧ el = .app "l-zero" [] ∧ rlps = lps ∧ rlvls = lvls) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part6 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [70, 71]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart6] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hfel := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hfel
    rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨n, _, hen, hnot⟩ := fresh_elim_lvl_sound hS hΓ hlps rfl hfel
    exact .inl ⟨rfl, n, hnot, by rw [hen], by rw [hen], by rw [hen]⟩
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact .inr ⟨rfl, rfl, rfl, rfl⟩

/-- Exact soundness of `rec-lps-match` (`rlm/{same,large}`, `6: 142..143`). -/
theorem rec_lps_match_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {large exp act : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "rec-lps-match" [large, exp, act])) :
    exp = act ∨
    (large = .app "tt" [] ∧ ∃ e m tl, m ≠ e ∧ exp = .app "cons" [e, tl] ∧ act = .app "cons" [m, tl]) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part6 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [142, 143]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart6] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl (hce.2.1.trans hce.2.2.symm)
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, _⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hwf (i := 0) (j := 1) (by decide) (by decide)
      (by decide) (by decide) hneq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inr ⟨rfl, _, _, _, hne, rfl, rfl⟩

/-- Exact soundness of `ind-np-of` (`inpo/{t,f}`, `6: 165..166`). -/
theorem ind_np_of_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {isMut indNm np out : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "ind-np-of" [isMut, indNm, np, out])) :
    (isMut = .app "tt" [] ∧ out = np) ∨
    (isMut = .app "ff" [] ∧ ∃ ihdr ni nn imeta,
      store (.app "env-ind" [indNm, .app "ind-entry" [ihdr, .app "ind-counts" [out, ni, nn], imeta]])) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part6 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [165, 166]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart6] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨hce.1, hce.2.2.2.trans hce.2.2.1.symm⟩
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hind := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hind
    rcases hce with ⟨rfl, rfl, rfl, rfl⟩
    exact .inr ⟨rfl, _, _, _, _, env_ind_sound hΓ hind⟩

/-- Exact soundness of `field-lvl-ok` (`flo/{prop,type}`, `6: 42..43`):
    either the resulting inductive universe is semantically `0` (`Prop`, impredicative),
    or `fu ≤ rl` semantically. -/
theorem field_lvl_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {fu rl : TTerm} {kfu krl : KLevel}
    (hfu : toKLevel? fu = some kfu) (hrl : toKLevel? rl = some krl)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "field-lvl-ok" [fu, rl])) :
    Level.SemEq krl .zero ∨ Level.SemLe kfu krl := by
  obtain ⟨r, hrM, _, hi, hceq, hp⟩ := inv_part6 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [42, 43]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart6] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
    have hiz := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hiz
    rcases hce with ⟨rfl, rfl⟩
    rcases lvl_is_zero_sound hS hΓ hrl hiz with ⟨_, hz⟩ | ⟨hbad, _⟩
    · exact .inl hz
    · exact absurd (Term.app.inj hbad).1 (by decide)
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
    rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
    have hle := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hle
    rcases hce with ⟨rfl, rfl⟩
    exact .inr (lvl_leq_sound hS hΓ hfu hrl hle)

/-- Full syntactic uniformity predicate (`chk-unif-expr`): every occurrence of any mutual
    inductive name `c ∈ nmsL` — even under dead/erased binders or non-strictly-positive
    positions — carries exact level list `lvls` and exact leading parameter spine `pvL`,
    and no `Proj I _ _` projects from any `I ∈ nmsL`. -/
inductive UnifExpr (lvls : TTerm) (nmsL pvL : List TTerm) : TTerm → Prop
  | sort (u : TTerm) : UnifExpr lvls nmsL pvL (.app "Sort" [u])
  | natLit (n : TTerm) : UnifExpr lvls nmsL pvL (.app "NatLit" [n])
  | strLit (s : TTerm) : UnifExpr lvls nmsL pvL (.app "StrLit" [s])
  | fvar {x : TTerm} :
      (∀ u, x ≠ .app "Sort" [u]) → (∀ c us, x ≠ .app "Const" [c, us]) →
      (∀ f a, x ≠ .app "App" [f, a]) → (∀ d b, x ≠ .app "Lam" [d, b]) →
      (∀ d b, x ≠ .app "Pi" [d, b]) → (∀ d v b, x ≠ .app "Let" [d, v, b]) →
      UnifExpr lvls nmsL pvL x
  | constNonMut {c us : TTerm} : c ∉ nmsL → UnifExpr lvls nmsL pvL (.app "Const" [c, us])
  | constMut {c : TTerm} : c ∈ nmsL → pvL = [] → UnifExpr lvls nmsL pvL (.app "Const" [c, lvls])
  | appConstNonMut {f a c us : TTerm} {asL : List TTerm} :
      mkTApps (.app "Const" [c, us]) asL = .app "App" [f, a] →
      c ∉ nmsL → (∀ arg ∈ asL, UnifExpr lvls nmsL pvL arg) →
      UnifExpr lvls nmsL pvL (.app "App" [f, a])
  | appConstMut {f a c : TTerm} {asL restL : List TTerm} :
      mkTApps (.app "Const" [c, lvls]) asL = .app "App" [f, a] →
      c ∈ nmsL → pvL ++ restL = asL → (∀ arg ∈ restL, UnifExpr lvls nmsL pvL arg) →
      UnifExpr lvls nmsL pvL (.app "App" [f, a])
  | appOther {f a hd : TTerm} {asL : List TTerm} :
      mkTApps hd asL = .app "App" [f, a] →
      (∀ c us, hd ≠ .app "Const" [c, us]) →
      UnifExpr lvls nmsL pvL hd → (∀ arg ∈ asL, UnifExpr lvls nmsL pvL arg) →
      UnifExpr lvls nmsL pvL (.app "App" [f, a])
  | lam {d b : TTerm} (L : List Nat) :
      UnifExpr lvls nmsL pvL d →
      (∀ k, k ∉ L → UnifExpr lvls nmsL pvL (openLam b (freshAtom k))) →
      UnifExpr lvls nmsL pvL (.app "Lam" [d, .lam b])
  | pi {d b : TTerm} (L : List Nat) :
      UnifExpr lvls nmsL pvL d →
      (∀ k, k ∉ L → UnifExpr lvls nmsL pvL (openLam b (freshAtom k))) →
      UnifExpr lvls nmsL pvL (.app "Pi" [d, .lam b])
  | letE {d v b : TTerm} (L : List Nat) :
      UnifExpr lvls nmsL pvL d → UnifExpr lvls nmsL pvL v →
      (∀ k, k ∉ L → UnifExpr lvls nmsL pvL (openLam b (freshAtom k))) →
      UnifExpr lvls nmsL pvL (.app "Let" [d, v, .lam b])
  | proj {indNm idx s : TTerm} :
      indNm ∉ nmsL → UnifExpr lvls nmsL pvL s →
      UnifExpr lvls nmsL pvL (.app "Proj" [indNm, idx, s])

/-- Mutual exact soundness of `chk-unif-{expr,spine,const,list}` (`6: 23..38`). -/
theorem chk_unif_expr_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {lvls nms pv e : TTerm} {nmsL pvL : List TTerm}
    (hnms : toTList? nms = some nmsL) (hpv : toTList? pv = some pvL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "chk-unif-expr" [lvls, nms, pv, e])) :
    UnifExpr lvls nmsL pvL e := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "chk-unif-expr" [lvls, nms, pv, e] =>
        ∀ nmsL pvL, toTList? nms = some nmsL → toTList? pv = some pvL → UnifExpr lvls nmsL pvL e
    | .app "chk-unif-spine" [lvls, nms, pv, hdT, asT] =>
        ∀ nmsL pvL asL, toTList? nms = some nmsL → toTList? pv = some pvL → toTList? asT = some asL →
          (∀ f a, mkTApps hdT asL = .app "App" [f, a] → UnifExpr lvls nmsL pvL (.app "App" [f, a]))
    | .app "chk-unif-const" [hit, lvls, nms, pv, us, asT] =>
        ∀ nmsL pvL asL, toTList? nms = some nmsL → toTList? pv = some pvL → toTList? asT = some asL →
          (hit = .app "ff" [] → ∀ arg ∈ asL, UnifExpr lvls nmsL pvL arg) ∧
          (hit = .app "tt" [] → us = lvls ∧ ∃ restL, pvL ++ restL = asL ∧ ∀ arg ∈ restL, UnifExpr lvls nmsL pvL arg)
    | .app "chk-unif-list" [lvls, nms, pv, xs] =>
        ∀ nmsL pvL xsL, toTList? nms = some nmsL → toTList? pv = some pvL → toTList? xs = some xsL →
          ∀ arg ∈ xsL, UnifExpr lvls nmsL pvL arg
    | _ => True
  have hall : M Γ (.app "chk-unif-expr" [lvls, nms, pv, e]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases h1 : h = "chk-unif-expr"
          · subst h1; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h2 : h = "chk-unif-spine"
          · subst h2; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h3 : h = "chk-unif-const"
          · subst h3; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h4 : h = "chk-unif-list"
          · subst h4; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          simp [h1, h2, h3, h4]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases h1 : h = "chk-unif-expr"
          · subst h1
            cases args with
            | cons lvls r1 => cases r1 with
              | cons nms r2 => cases r2 with
                | cons pv r3 => cases r3 with
                  | cons e nil_ => cases nil_ with
                    | nil =>
                        intro nmsL pvL hnmsL hpvL
                        obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart6] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩; exact .sort _
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩; exact .natLit _
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩; exact .strLit _
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
                          have hv := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hv
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have hfv := is_expr_var_sound hS hΓ' hv
                          exact .fvar hfv.1 hfv.2.1 hfv.2.2.1 hfv.2.2.2.1 hfv.2.2.2.2.1 hfv.2.2.2.2.2.1
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                          rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                          have hin := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          rcases nm_in_sound hS hΓ' hnmsL hin with ⟨htt, hmem⟩ | ⟨_, hnot⟩
                          · obtain ⟨hus, restL, happ, _⟩ := (ih hΓ' nmsL pvL [] hnmsL hpvL rfl).2 htt
                            rw [hus]
                            exact .constMut hmem (List.append_eq_nil_iff.mp happ).1
                          · exact .constNonMut hnot
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                          rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                          have hsp := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsp ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          obtain ⟨asL, hasL, hmk, _⟩ := e_spine_sound hS hΓ' (accL := []) rfl hsp
                          exact ih hΓ' nmsL pvL asL hnmsL hpvL hasL _ _ hmk
                        · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          have ihd := hhold _ (hp1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihd
                          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom q1
                            (fun q hq => hhold q (hp1 ▸ List.mem_cons_of_mem _ hq))
                          have hc : lvls = hoSW τ 0 (.loc 0) ∧ nms = hoSW τ 0 (.loc 1) ∧ pv = hoSW τ 0 (.loc 2) ∧
                              e = .app "Lam" [hoSW τ 0 (.loc 3), .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] := by
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [List.map_cons, List.map_nil] at ihd
                          refine .lam (L ++ List.range bound) (ihd hΓ' nmsL pvL hnmsL hpvL) (fun k hk => ?_)
                          have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                          have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                          have ihb := hL k hbk hkL
                          dsimp only [M] at ihb
                          simp only [List.map_cons, List.map_nil,
                            hoSW_updLoc_ne (by omega : 0 ≠ 4), hoSW_updLoc_ne (by omega : 1 ≠ 4),
                            hoSW_updLoc_ne (by omega : 2 ≠ 4)] at ihb
                          rw [openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 4)]
                          exact ihb hΓ' nmsL pvL hnmsL hpvL
                        · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          have ihd := hhold _ (hp1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihd
                          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom q1
                            (fun q hq => hhold q (hp1 ▸ List.mem_cons_of_mem _ hq))
                          have hc : lvls = hoSW τ 0 (.loc 0) ∧ nms = hoSW τ 0 (.loc 1) ∧ pv = hoSW τ 0 (.loc 2) ∧
                              e = .app "Pi" [hoSW τ 0 (.loc 3), .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] := by
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [List.map_cons, List.map_nil] at ihd
                          refine .pi (L ++ List.range bound) (ihd hΓ' nmsL pvL hnmsL hpvL) (fun k hk => ?_)
                          have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                          have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                          have ihb := hL k hbk hkL
                          dsimp only [M] at ihb
                          simp only [List.map_cons, List.map_nil,
                            hoSW_updLoc_ne (by omega : 0 ≠ 4), hoSW_updLoc_ne (by omega : 1 ≠ 4),
                            hoSW_updLoc_ne (by omega : 2 ≠ 4)] at ihb
                          rw [openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 4)]
                          exact ihb hΓ' nmsL pvL hnmsL hpvL
                        · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                          have ihd := hhold _ (hp1 ▸ List.mem_cons_self)
                          have ihv := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (hp2 ▸ List.mem_cons_self))
                          dsimp only [PremHoldsCtx, M] at ihd ihv
                          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom q2
                            (fun q hq => hhold q (hp1 ▸ List.mem_cons_of_mem _ (hp2 ▸ List.mem_cons_of_mem _ hq)))
                          have hc : lvls = hoSW τ 0 (.loc 0) ∧ nms = hoSW τ 0 (.loc 1) ∧ pv = hoSW τ 0 (.loc 2) ∧
                              e = .app "Let" [hoSW τ 0 (.loc 3), hoSW τ 0 (.loc 4),
                                .lam (hoSW τ 1 (.app "@apply" [.loc 6, .bvar 0]))] := by
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [List.map_cons, List.map_nil] at ihd ihv
                          refine .letE (L ++ List.range bound) (ihd hΓ' nmsL pvL hnmsL hpvL)
                            (ihv hΓ' nmsL pvL hnmsL hpvL) (fun k hk => ?_)
                          have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                          have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                          have ihb := hL k hbk hkL
                          dsimp only [M] at ihb
                          simp only [List.map_cons, List.map_nil,
                            hoSW_updLoc_ne (by omega : 0 ≠ 5), hoSW_updLoc_ne (by omega : 1 ≠ 5),
                            hoSW_updLoc_ne (by omega : 2 ≠ 5)] at ihb
                          rw [openLam_hoSW_eta_updLoc τ (by omega : 6 ≠ 5)]
                          exact ihb hΓ' nmsL pvL hnmsL hpvL
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                          rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                          have hin := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          rcases nm_in_sound hS hΓ' hnmsL hin with ⟨hbad, _⟩ | ⟨_, hnot⟩
                          · exact absurd (Term.app.inj hbad).1 (by decide)
                          · exact .proj hnot (ih hΓ' nmsL pvL hnmsL hpvL)
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h2 : h = "chk-unif-spine"
          · subst h2
            cases args with
            | cons lvls r1 => cases r1 with
              | cons nms r2 => cases r2 with
                | cons pv r3 => cases r3 with
                  | cons hdT r4 => cases r4 with
                    | cons asT nil_ => cases nil_ with
                      | nil =>
                          intro nmsL pvL asL hnmsL hpvL hasL f a hmk
                          obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [33, 34]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart6] at hrM
                          rcases hrM with rfl | rfl
                          · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                            obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                            rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                            have hin := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                            have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            have hres := ih hΓ' nmsL pvL asL hnmsL hpvL hasL
                            rcases nm_in_sound hS hΓ' hnmsL hin with ⟨htt, hmem⟩ | ⟨hff, hnot⟩
                            · obtain ⟨hus, restL, happ, hargs⟩ := hres.2 htt
                              rw [hus] at hmk; exact .appConstMut hmk hmem happ hargs
                            · exact .appConstNonMut hmk hnot (hres.1 hff)
                          · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨hneq, q1⟩ := inv_prem_neq hpi
                            obtain ⟨p1, hp1, q2⟩ := inv_prem_atom q1
                            obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q2
                            rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                            have ihh := hhold _ (hp1 ▸ List.mem_cons_self)
                            have iha := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ihh iha
                            have hno := neq_loc_app2 hwf (i := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) hneq
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ihh iha hno
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            exact .appOther hmk hno (ihh hΓ' nmsL pvL hnmsL hpvL)
                              (iha hΓ' nmsL pvL asL hnmsL hpvL hasL)
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h3 : h = "chk-unif-const"
          · subst h3
            cases args with
            | cons hit r1 => cases r1 with
              | cons lvls r2 => cases r2 with
                | cons nms r3 => cases r3 with
                  | cons pv r4 => cases r4 with
                    | cons us r5 => cases r5 with
                      | cons asT nil_ => cases nil_ with
                        | nil =>
                            intro nmsL pvL asL hnmsL hpvL hasL
                            obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [35, 36]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart6] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨p1, hp1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hp1
                              have ih := hhold _ (hp1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                              exact ⟨fun _ => ih hΓ' nmsL pvL asL hnmsL hpvL hasL,
                                fun hbad => absurd (Term.app.inj hbad).1 (by decide)⟩
                            · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                              obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                              obtain ⟨p3, hp3, hnil⟩ := inv_prem_atom q2
                              rw [inv_prem_nil hnil] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                              have heqb := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                              have hmp := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                              have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce heqb hmp ih
                              rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                              refine ⟨fun hbad => absurd (Term.app.inj hbad).1 (by decide), fun _ => ?_⟩
                              rcases eq_b_sound hS hΓ' heqb with ⟨_, hus⟩ | ⟨hbad, _⟩
                              · rcases match_prefix_sound hS hΓ' hpvL hasL hmp with ⟨rest, restL, hsr, hrt, happ⟩ | ⟨hbad, _⟩
                                · have hreq := (List.cons.inj (Term.app.inj hsr).2).1
                                  exact ⟨hus, restL, happ, ih hΓ' nmsL pvL restL hnmsL hpvL (hreq ▸ hrt)⟩
                                · exact absurd (Term.app.inj hbad).1 (by decide)
                              · exact absurd (Term.app.inj hbad).1 (by decide)
                        | cons _ _ => trivial
                      | nil => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h4 : h = "chk-unif-list"
          · subst h4
            cases args with
            | cons lvls r1 => cases r1 with
              | cons nms r2 => cases r2 with
                | cons pv r3 => cases r3 with
                  | cons xs nil_ => cases nil_ with
                    | nil =>
                        intro nmsL pvL xsL hnmsL hpvL hxsL
                        obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [37, 38]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart6] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp [toTList?] at hxsL; subst hxsL; intro _ hm; cases hm
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                          rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                          have ih1 := hhold _ (hp1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [toTList?, Option.map_eq_some_iff] at hxsL
                          obtain ⟨tl, htl, rfl⟩ := hxsL
                          intro arg harg; rcases List.mem_cons.mp harg with rfl | hm
                          · exact ih1 hΓ' nmsL pvL hnmsL hpvL
                          · exact ih2 hΓ' nmsL pvL tl hnmsL hpvL htl arg hm
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          simp [h1, h2, h3, h4]
      | _ => trivial) hd
  exact hall hΓ nmsL pvL hnms hpv

/-- Exact parameter-domain & body uniformity predicate (`chk-ctor-uniform`). -/
inductive CtorUniform (maxNat : Nat) (store : TTerm → Prop) (Γ : TCtx)
    (lvls : TTerm) (nmsL pvL : List TTerm) : TTerm → List TTerm → Prop
  | body {e : TTerm} : UnifExpr lvls nmsL pvL e → CtorUniform maxNat store Γ lvls nmsL pvL e []
  | param {d b p : TTerm} {ps : List TTerm} :
      TmAnyFalse maxNat store Γ 0 nmsL d →
      CtorUniform maxNat store Γ lvls nmsL pvL (openLam b p) ps →
      CtorUniform maxNat store Γ lvls nmsL pvL (.app "Pi" [d, .lam b]) (p :: ps)

/-- Exact soundness of `chk-ctor-uniform` (`ccu/{param,body}`, `6: 21..22`). -/
theorem chk_ctor_uniform_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ty ps st lvls a1 a2 b1 nms b2 pv : TTerm} {psL nmsL pvL : List TTerm}
    (hst : st = .app "ind-stats" [.app "triple" [lvls, a1, a2], .app "triple" [b1, nms, b2], pv])
    (hps : toTList? ps = some psL) (hnms : toTList? nms = some nmsL) (hpv : toTList? pv = some pvL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "chk-ctor-uniform" [ty, ps, st])) :
    CtorUniform maxNat store Γ lvls nmsL pvL ty psL := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "chk-ctor-uniform" [ty, ps, st] =>
        ∀ lvls a1 a2 b1 nms b2 pv psL nmsL pvL,
          st = .app "ind-stats" [.app "triple" [lvls, a1, a2], .app "triple" [b1, nms, b2], pv] →
          toTList? ps = some psL → toTList? nms = some nmsL → toTList? pv = some pvL →
          CtorUniform maxNat store Γ lvls nmsL pvL ty psL
    | _ => True
  have hall : M Γ (.app "chk-ctor-uniform" [ty, ps, st]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "chk-ctor-uniform"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "chk-ctor-uniform"
          · subst hh
            cases args with
            | cons ty r1 => cases r1 with
              | cons ps r2 => cases r2 with
                | cons st nil_ => cases nil_ with
                  | nil =>
                      intro lvls a1 a2 b1 nms b2 pv psL nmsL pvL hstEq hpsL hnmsL hpvL
                      obtain ⟨rl, hrM, hi⟩ := step_part6 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [21, 22]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart6] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                        obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                        obtain ⟨p3, hp3, hnil⟩ := inv_prem_atom q2
                        rw [inv_prem_nil hnil] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                        have hid := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                        have htma := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                        have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                        dsimp only [PremHoldsCtx, M] at ih
                        have hc : ty = .app "Pi" [hoSW τ 0 (.loc 6), .lam (hoSW τ 1 (.app "@apply" [.loc 7, .bvar 0]))] ∧
                            ps = .app "cons" [hoSW τ 0 (.loc 8), hoSW τ 0 (.loc 9)] ∧
                            st = hoSW τ 0 (.loc 0) := by
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          exact ⟨hce.1, hce.2.1, hce.2.2⟩
                        rcases hc with ⟨rfl, rfl, rfl⟩
                        simp only [List.map_cons, List.map_nil] at hid htma ih
                        have hst' := id_tm_sound hS hΓ' hid
                        rw [hstEq] at hst'
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hst'
                        have hnmsEq : nms = hoSW τ 0 (.loc 3) := hst'.2.1.2.1
                        simp only [toTList?, Option.map_eq_some_iff] at hpsL
                        obtain ⟨ptl, hptl, rfl⟩ := hpsL
                        refine .param (tm_any_ff hS hΓ' rfl (hnmsEq ▸ hnmsL) htma) ?_
                        rw [openLam_hoSW_eta_arg τ 7 (.loc 8)]
                        exact ih hΓ' lvls a1 a2 b1 nms b2 pv ptl nmsL pvL hstEq hptl hnmsL hpvL
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                        obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q1
                        rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                        have hid := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                        have hcu := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hid hcu
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        have hst' := id_tm_sound hS hΓ' hid
                        rw [hstEq] at hst'
                        simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at hst'
                        rcases hst' with ⟨⟨rfl, _, _⟩, ⟨_, rfl, _⟩, rfl⟩
                        simp [toTList?] at hpsL; subst hpsL
                        exact .body (chk_unif_expr_sound hS hΓ' hnmsL hpvL hcu)
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ lvls a1 a2 b1 nms b2 pv psL nmsL pvL hst hps hnms hpv

/-! ## 4. Positive & Negative Controls -/

/-- Positive control: `hints-lt h-opaque h-abbrev` is derivable directly in `LeanTheory`. -/
theorem positive_control_hints_lt_opaque_abbrev {maxNat store} {Γ} :
    SDerivable (LeanTheory maxNat store) Γ
      (.app "hints-lt" [.app "h-opaque" [], .app "h-abbrev" []]) := by
  have hmem : ruleAt lpRulesPart8a 0 ∈ lpRules := by
    simp only [lpRules, List.mem_append]
    exact .inl (.inl (.inr (by simp [ruleAt, lpRulesPart8a])))
  refine SDerivable.rule (r := ⟨[], .app "hints-lt" [.app "h-opaque" [], .app "h-abbrev" []]⟩)
    (PaperTheory.inferRule hmem ?_) (fun _ hm => nomatch hm)
  refine ⟨.app "hints-lt" [.app "h-opaque" [], .app "h-abbrev" []], fun _ => none, 0,
    rfl, rfl, fun i hi => by simp [ruleAt, lpRulesPart8a, PaperRule.nlocals] at hi, .nil, rfl⟩

/-- Negative control: `is-id2` rejects a forged `eagerReduce` body `λ _ _. Sort 0` (constant). -/
theorem negative_control_forged_eagerReduce_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (d1 d2 : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "is-id2"
          [.app "Lam" [d1, .lam (.app "Lam" [d2, .lam (.app "Sort" [.app "l-zero" []])])],
           .app "tt" []]) := by
  intro hd
  have hfoldGe : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b := fun xs => by
    induction xs with
    | nil => intro b; exact Nat.le_refl _
    | cons x xs ih => intro b; exact Nat.le_trans (Nat.le_max_left b x) (ih _)
  have hfoldMem : ∀ (xs : List Nat) (b y : Nat), y ∈ xs → y ≤ xs.foldl max b := fun xs => by
    induction xs with
    | nil => intro _ _ hm; cases hm
    | cons x xs ih =>
        intro b y hm; rcases List.mem_cons.mp hm with rfl | ht
        · exact Nat.le_trans (Nat.le_max_right b y) (hfoldGe xs _)
        · exact ih _ _ ht
  rcases is_id2_sound hS hΓ hd with ⟨_, ⟨_, b1, he1, L1, hL1⟩⟩ | ⟨hbad, _⟩
  · have hb1 : Term.app "Lam" [d2, .lam (.app "Sort" [.app "l-zero" []])] = b1 :=
      Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj he1).2).2).1
    subst hb1
    let k1 := (L1.foldl max 0) + 1
    obtain ⟨_, b2, he2, L2, hL2⟩ := hL1 k1 (fun hm => by have := hfoldMem L1 0 k1 hm; omega)
    have hopen1 : openLam (.app "Lam" [d2, .lam (.app "Sort" [.app "l-zero" []])]) (freshAtom k1) =
        .app "Lam" [openLam d2 (freshAtom k1), .lam (.app "Sort" [.app "l-zero" []])] := rfl
    rw [hopen1] at he2
    have hb2 : Term.app "Sort" [.app "l-zero" []] = b2 :=
      Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj he2).2).2).1
    subst hb2
    let k2 := (L2.foldl max 0) + 1
    have hbad := hL2 k2 (fun hm => by have := hfoldMem L2 0 k2 hm; omega)
    have hopen2 : openLam (.app "Sort" [.app "l-zero" []]) (freshAtom k2) =
        .app "Sort" [.app "l-zero" []] := rfl
    rw [hopen2] at hbad
    exact absurd (Term.app.inj hbad).1 (by decide)
  · exact absurd (Term.app.inj hbad).1 (by decide)

/-- Negative control: `fresh-elim-lvl` on `[_elim.0]` never returns `_elim.0` (anti-shadowing). -/
theorem negative_control_elim_lvl_never_shadows {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "fresh-elim-lvl" [mkTList [elimLvlName 0], .code 0, elimLvlName 0]) := by
  intro hd
  obtain ⟨_, _, heq, hnot⟩ := fresh_elim_lvl_sound hS hΓ (toTList?_mkTList _) rfl hd
  exact hnot (heq ▸ List.mem_cons_self)

/-- Negative control: `chk-unif-expr` rejects a bare non-uniform occurrence of mutual inductive `I`
    inside a dead/erased lambda `Lam d (_. Const I nil)` when `I` takes parameter `[p]`. -/
theorem negative_control_nonuniform_erased_occ_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (d p : TTerm) :
    let indNm := mkKName (.str .anonymous "I")
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "chk-unif-expr"
          [.app "nil" [], mkTList [indNm], mkTList [p],
           .app "Lam" [d, .lam (.app "Const" [indNm, .app "nil" []])]]) := by
  intro indNm hd
  have hu := chk_unif_expr_sound hS hΓ (toTList?_mkTList _) (toTList?_mkTList _) hd
  generalize he : Term.app "Lam" [d, .lam (.app "Const" [indNm, .app "nil" []])] = t at hu
  cases hu with
  | fvar _ _ _ hnl _ _ => exact hnl _ _ he.symm
  | lam L _ hbody =>
      have hb : Term.app "Const" [indNm, .app "nil" []] = _ :=
        Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj he).2).2).1
      have hfoldGe : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b := fun xs => by
        induction xs with
        | nil => intro b; exact Nat.le_refl _
        | cons x xs ih => intro b; exact Nat.le_trans (Nat.le_max_left b x) (ih _)
      have hfoldMem : ∀ (xs : List Nat) (b y : Nat), y ∈ xs → y ≤ xs.foldl max b := fun xs => by
        induction xs with
        | nil => intro _ _ hm; cases hm
        | cons x xs ih =>
            intro b y hm; rcases List.mem_cons.mp hm with rfl | ht
            · exact Nat.le_trans (Nat.le_max_right b y) (hfoldGe xs _)
            · exact ih _ _ ht
      let k := (L.foldl max 0) + 1
      have hbk := hbody k (fun hm => by have := hfoldMem L 0 k hm; omega)
      rw [← hb] at hbk
      have hopen : openLam (.app "Const" [indNm, .app "nil" []]) (freshAtom k) =
          .app "Const" [indNm, .app "nil" []] := rfl
      rw [hopen] at hbk
      generalize hc : Term.app "Const" [indNm, .app "nil" []] = tc at hbk
      cases hbk with
      | fvar _ hnc _ _ _ _ => exact hnc _ _ hc.symm
      | constNonMut hnot =>
          have hci : indNm = _ := (List.cons.inj (Term.app.inj hc).2).1
          exact hnot (hci ▸ List.mem_cons_self)
      | constMut _ hnil => cases hnil
      | sort _ | natLit _ | strLit _
      | appConstNonMut _ _ _ | appConstMut _ _ _ _ | appOther _ _ _ _
      | lam _ _ _ | pi _ _ _ | letE _ _ _ _ | proj _ _ =>
          exact absurd (Term.app.inj hc).1 (by decide)
  | sort _ | natLit _ | strLit _ | constNonMut _ | constMut _ _
  | appConstNonMut _ _ _ | appConstMut _ _ _ _ | appOther _ _ _ _
  | pi _ _ _ | letE _ _ _ _ | proj _ _ =>
      exact absurd (Term.app.inj he).1 (by decide)

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure
