module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr

/-!
# Part 7 Pure Syntactic Invariants: Nested-to-Mutual Translation & Restoration

Specification-independent soundness for the Part 7 nested inductive translation and restoration
rules (`lpRulesPart7`):

* **Auxiliary freshness (`7` rules, `47..53`):**
  - `ctors-fresh-for` (`51..53`): `tt` implies every constructor strictly extends `jNm` (via
    `nmReplacePrefixStrict`) and its renamed `_nested.*` name is absent from `env-tag`.
  - `fresh-nested-aux` (`47..50`): returns `n ≥ k` and `aux = nm-num pre n` with `aux`,
    `aux.rec`, and every renamed constructor absent from `env-tag` in `store`.
* **Auxiliary recursor naming ceiling (`4` rules, `60..63`):**
  - `mk-aux-rec-nm` (`60, 61`): `marn/hi` requires `(decline dec-aux-limit)`, unprovable via
    `not_derivable_decline`; hence every derived auxiliary recursor index satisfies `i < 16`
    (`rec_1..rec_16`).
  - `build-aux-recs` (`62, 63`): proves `i + auxNms.length ≤ 16` and exact `(a.rec, lead.rec_k)`
    association pairs.
* **Syntactic `Pi`-splitting & opening (`10` rules, `18..25, 58..59`):**
  - `inst-pi-syn`, `split-ctor-pi`, `split-uind-pi`, `inst-ctor-1`, `inst-uind-1`.
* **Nested-head lookup, classifier & fast-bypass scan (`20` rules, `6..17, 42..44, 54..55`):**
  - `find-naux-expr` (`some nm` matches modulo `ExprLvlEq`), `en-pick-res`,
    `ani-pa`, `ani-hd`, `app-nested-info`, `hn-body`, `hnc-list`, `has-nested-ts`.
* **Entry & restoration invariants (`10` rules, `0..1, 4..5, 87..92`):**
  - `nested-to-mutual`: fast bypass (`nn = 0`, `mut = uRaw`) or full nested expansion
    (`mut = uRaw' ++ auxInds`).
  - `rcn-k`, `restore-rr-list`, `restore-rec-list` (preserves entry count, `lps`, `pi`, `pm`,
    `kf`, `iu`, and restores `rshape.all = uAll`).
  - `restore-nested-recs`: identity when `nn = 0`; when `nn ≠ 0`, bounds auxiliary count `≤ 16`,
    restores all recursor entries, and certifies **zero surviving `_nested.*` recursor names,
    types, constructor names, or iota-rule RHSs** (`recs_no_nested_const_sound`).
* **Negative controls:**
  - `mk-aux-rec-nm` refuses index `16` (17th auxiliary inductive) via `decline`.
  - `fresh-nested-aux` refuses returning an index colliding with an admitted `env-tag`.
  - `restore-nested-recs` (`nn ≠ 0`) refuses any output containing a surviving `_nested.*`
    recursor name or rule RHS constant.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelNested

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

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

theorem env_tag_sound {maxNat store} {Γ} (hΓ : CtxOnlyFamHeads Γ) {nm tg}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "env-tag" [nm, tg])) :
    store (.app "env-tag" [nm, tg]) :=
  store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd

private theorem absent_env_tag_of_mask {maxNat store} {nm pat : TTerm} {i : Nat}
    (hnm : GroundNormal nm)
    (hpat : pat = .app "env-tag" [nm, .loc i])
    (hno : ∀ a, withNatHostRels maxNat store a → hoDiffers 0 plainHOState [] pat a = true) :
    ∀ t, GroundNormal t → ¬ store (.app "env-tag" [nm, t]) :=
  absent_bin_wild_sound (head := "env-tag") (by decide) (by decide) hnm hpat hno

theorem inv_part7 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart7 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart7), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part7 h2 h3 h4 h5 h6 h8a h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

theorem step_part7 {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart7 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart7),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part7 h2 h3 h4 h5 h6 h8a h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

/-! ## 1. Auxiliary Name & Constructor Freshness (`lpRulesPart7` `47..53`) -/

/-- Exact soundness of `ctors-fresh-for` (`cff/nil`, `cff/hit`, `cff/ok`, `51..53`). -/
theorem ctors_fresh_for_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {jNm aux cs r : TTerm}
    {kj kaux : KName} {csL : List TTerm}
    (hj : toKName? jNm = some kj) (ha : toKName? aux = some kaux) (hcs0 : toTList? cs = some csL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "ctors-fresh-for" [jNm, aux, cs, r])) :
    r = .app "ff" [] ∨
    (r = .app "tt" [] ∧
      ∀ c ∈ csL, ∀ kc, toKName? c = some kc →
        ∃ kac, nmReplacePrefixStrict kj kaux kc = some kac ∧
          ∀ t, GroundNormal t → ¬ store (.app "env-tag" [mkKName kac, t])) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "ctors-fresh-for" [jNm, aux, cs, r] =>
        ∀ kj kaux csL, toKName? jNm = some kj → toKName? aux = some kaux →
          toTList? cs = some csL →
          r = .app "ff" [] ∨
          (r = .app "tt" [] ∧
            ∀ c ∈ csL, ∀ kc, toKName? c = some kc →
              ∃ kac, nmReplacePrefixStrict kj kaux kc = some kac ∧
                ∀ t, GroundNormal t → ¬ store (.app "env-tag" [mkKName kac, t]))
    | _ => True
  have hall : M Γ (.app "ctors-fresh-for" [jNm, aux, cs, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "ctors-fresh-for"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "ctors-fresh-for"
          · subst hh
            cases args with
            | cons jNm r1 => cases r1 with
              | cons aux r2 => cases r2 with
                | cons cs r3 => cases r3 with
                  | cons r nil_ => cases nil_ with
                    | nil =>
                        intro kj kaux csL hkj hkaux hcsL
                        obtain ⟨rl, hrM, hi⟩ := step_part7 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [51, 52, 53]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart7] at hrM
                        rcases hrM with rfl | rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.2.2.1] at hcsL; simp [toTList?] at hcsL; subst hcsL
                          exact .inr ⟨hce.2.2.2, fun _ hm => nomatch hm⟩
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          exact .inl hce.2.2.2
                        · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          have hrep := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          obtain ⟨hno, hp2⟩ := inv_prem_absent hp1
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps2
                          rw [hps2] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          have hgn3 := solWf_hoSW_loc_groundNormal (i := 3) hwf (by decide)
                          have hpat : hoSW (hoMaskWilds (ruleAt lpRulesPart7 53).isWild τ) 0
                              (.app "env-tag" [.loc 3, .loc 4]) =
                              .app "env-tag" [hoSW τ 0 (.loc 3), .loc 4] := by
                            have hm3 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart7 53).isWild)
                              (τ := τ) 0 (.loc 3) (by decide)
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hm3 ⊢
                            have hw4 : (ruleAt lpRulesPart7 53).isWild 4 = true := by decide
                            exact ⟨hm3, by simp [hoSWKey, hoMaskWilds, hoTermOfKey, hw4]⟩
                          have hfresh := absent_env_tag_of_mask hgn3 hpat hno
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hrep ih hfresh
                          rcases hce with ⟨rfl, rfl, hcsE, rfl⟩
                          rw [hcsE] at hcsL; simp only [toTList?, Option.map_eq_some_iff] at hcsL
                          obtain ⟨tl, htl, rfl⟩ := hcsL
                          rcases ih hΓ' kj kaux tl hkj hkaux htl with hff | ⟨htt, hok⟩
                          · exact .inl hff
                          · refine .inr ⟨htt, fun c hc kc hkc => ?_⟩
                            rcases List.mem_cons.mp hc with rfl | hmem
                            · obtain ⟨kac, hsr, heq⟩ := nm_replace_prefix_strict_sound hS hΓ' hkj hkaux hkc hrep
                              exact ⟨kac, hsr, heq ▸ hfresh⟩
                            · exact hok c hmem kc hkc
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kj kaux csL hj ha hcs0

/-- Exact soundness of `fresh-nested-aux` (`fna/ok`, `fna/hit1..3`, `47..50`):
    the chosen `aux = nm-num pre n` (`n ≥ nk`) has `aux`, `aux.rec`, and every strictly-prefixed
    renamed constructor absent from `env-tag` in `store`. -/
theorem fresh_nested_aux_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {pre k jNm jCs out aux : TTerm}
    {kpre kj : KName} {nk : Nat} {jCsL : List TTerm}
    (hpre : toKName? pre = some kpre) (hk : k = .code (nk : Int))
    (hj : toKName? jNm = some kj) (hcs0 : toTList? jCs = some jCsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "fresh-nested-aux" [pre, k, jNm, jCs, out, aux])) :
    ∃ n : Nat, nk ≤ n ∧ out = .code (n : Int) ∧ aux = mkKName (.num kpre n) ∧
      (∀ t, GroundNormal t → ¬ store (.app "env-tag" [aux, t])) ∧
      (∀ t, GroundNormal t → ¬ store (.app "env-tag" [.app "nm-str" [aux, .str "rec"], t])) ∧
      ∀ c ∈ jCsL, ∀ kc, toKName? c = some kc →
        ∃ kac, nmReplacePrefixStrict kj (.num kpre n) kc = some kac ∧
          ∀ t, GroundNormal t → ¬ store (.app "env-tag" [mkKName kac, t]) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "fresh-nested-aux" [pre, k, jNm, jCs, out, aux] =>
        ∀ (kpre kj : KName) (nk : Nat) (jCsL : List TTerm),
          toKName? pre = some kpre → k = .code (nk : Int) →
          toKName? jNm = some kj → toTList? jCs = some jCsL →
          ∃ n : Nat, nk ≤ n ∧ out = .code (n : Int) ∧ aux = mkKName (.num kpre n) ∧
            (∀ t, GroundNormal t → ¬ store (.app "env-tag" [aux, t])) ∧
            (∀ t, GroundNormal t → ¬ store (.app "env-tag" [.app "nm-str" [aux, .str "rec"], t])) ∧
            ∀ c ∈ jCsL, ∀ kc, toKName? c = some kc →
              ∃ kac, nmReplacePrefixStrict kj (.num kpre n) kc = some kac ∧
                ∀ t, GroundNormal t → ¬ store (.app "env-tag" [mkKName kac, t])
    | _ => True
  have hall : M Γ (.app "fresh-nested-aux" [pre, k, jNm, jCs, out, aux]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "fresh-nested-aux"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "fresh-nested-aux"
          · subst hh
            cases args with
            | cons pre r1 => cases r1 with
              | cons k r2 => cases r2 with
                | cons jNm r3 => cases r3 with
                  | cons jCs r4 => cases r4 with
                    | cons out r5 => cases r5 with
                      | cons aux nil_ => cases nil_ with
                        | nil =>
                            intro kpre kj nk jCsL hkpre hnk hkj hjCsL
                            obtain ⟨rl, hrM, hi⟩ := step_part7 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [47, 48, 49, 50]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart7] at hrM
                            rcases hrM with rfl | rfl | rfl | rfl
                            · -- fna/ok (47)
                              obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hno1, hp1⟩ := inv_prem_absent hpi
                              obtain ⟨hno2, hp2⟩ := inv_prem_absent hp1
                              obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                              rw [inv_prem_nil hnil] at hps3
                              have hcff := sprem_req (hp _ (hps3 ▸ List.mem_cons_self))
                              have hgn0 := solWf_hoSW_loc_groundNormal (i := 0) hwf (by decide)
                              have hgn1 := solWf_hoSW_loc_groundNormal (i := 1) hwf (by decide)
                              have hm0 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart7 47).isWild)
                                (τ := τ) 0 (.loc 0) (by decide)
                              have hm1 := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart7 47).isWild)
                                (τ := τ) 0 (.loc 1) (by decide)
                              simp only [hoSW] at hgn0 hgn1 hm0 hm1
                              have hnuAux : GroundNormal (.app "nm-num" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1)]) := by
                                simp [GroundNormal, noMeta, noMetaList, hoIsNormal, hoIsNormalList,
                                  hoHasText, hoHasTextList, hgn0.1, hgn0.2.1, hgn0.2.2, hgn1.1, hgn1.2.1, hgn1.2.2]
                              have hnuRec : GroundNormal (.app "nm-str" [.app "nm-num" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1)], .str "rec"]) := by
                                simp [GroundNormal, noMeta, noMetaList, hoIsNormal, hoIsNormalList,
                                  hoHasText, hoHasTextList, hgn0.1, hgn0.2.1, hgn0.2.2, hgn1.1, hgn1.2.1, hgn1.2.2]
                              have hpat1 : hoSW (hoMaskWilds (ruleAt lpRulesPart7 47).isWild τ) 0
                                  (.app "env-tag" [.app "nm-num" [.loc 0, .loc 1], .loc 2]) =
                                  .app "env-tag" [.app "nm-num" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1)], .loc 2] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true]
                                have hw2 : (ruleAt lpRulesPart7 47).isWild 2 = true := by decide
                                exact ⟨⟨hm0, hm1⟩, by simp [hoSWKey, hoMaskWilds, hoTermOfKey, hw2]⟩
                              have hpat2 : hoSW (hoMaskWilds (ruleAt lpRulesPart7 47).isWild τ) 0
                                  (.app "env-tag" [.app "nm-str" [.app "nm-num" [.loc 0, .loc 1], .str "rec"], .loc 3]) =
                                  .app "env-tag" [.app "nm-str" [.app "nm-num" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1)], .str "rec"], .loc 3] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true]
                                have hw3 : (ruleAt lpRulesPart7 47).isWild 3 = true := by decide
                                exact ⟨⟨hm0, hm1⟩, by simp [hoSWKey, hoMaskWilds, hoTermOfKey, hw3]⟩
                              have hf1 := absent_env_tag_of_mask hnuAux hpat1 hno1
                              have hf2 := absent_env_tag_of_mask hnuRec hpat2 hno2
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hcff
                              rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                              have hauxEq : Term.app "nm-num" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1)] =
                                  mkKName (.num kpre nk) := by
                                rw [mkKName, ← mkKName_of_toKName? hkpre, hnk]
                              have hauxDec : toKName? (.app "nm-num" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1)]) =
                                  some (.num kpre nk) := by
                                rw [hauxEq]; exact toKName?_mkKName _
                              rcases ctors_fresh_for_sound hS hΓ' hkj hauxDec hjCsL hcff with hff | ⟨_, hok⟩
                              · exact absurd (Term.app.inj hff).1 (by decide)
                              · exact ⟨nk, Nat.le_refl _, hnk, hauxEq, hf1, hf2, hok⟩
                            · -- fna/hit1 (48)
                              obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                              obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                              obtain ⟨p3, hp3, qn⟩ := inv_prem_atom q2
                              rw [inv_prem_nil qn] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                              have hsc := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                              have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsc ih
                              rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                              obtain ⟨na, hna, hk1, _⟩ := nat_succ_sound hS hΓ' hsc
                              have : nk = na := code_nat_inj (hnk.symm.trans hna); subst this
                              obtain ⟨n, hle, ho, ha, hf1, hf2, hok⟩ := ih hΓ' kpre kj (nk + 1) jCsL hkpre hk1 hkj hjCsL
                              exact ⟨n, Nat.le_trans (Nat.le_succ _) hle, ho, ha, hf1, hf2, hok⟩
                            · -- fna/hit2 (49)
                              obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              generalize hpr_ : inst.prems = psAll_ at hpi hp hhold
                              cases hpi with
                              | cons _ q0 =>
                                  obtain ⟨p1, hp1, q1⟩ := inv_prem_atom q0
                                  obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                                  obtain ⟨p3, hp3, qn⟩ := inv_prem_atom q2
                                  rw [inv_prem_nil qn] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                                  have hsc := sprem_req (hp _ (List.mem_append_right _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)))
                                  have ih := hhold _ (List.mem_append_right _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsc ih
                                  rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  obtain ⟨na, hna, hk1, _⟩ := nat_succ_sound hS hΓ' hsc
                                  have : nk = na := code_nat_inj (hnk.symm.trans hna); subst this
                                  obtain ⟨n, hle, ho, ha, hf1, hf2, hok⟩ := ih hΓ' kpre kj (nk + 1) jCsL hkpre hk1 hkj hjCsL
                                  exact ⟨n, Nat.le_trans (Nat.le_succ _) hle, ho, ha, hf1, hf2, hok⟩
                            · -- fna/hit3 (50)
                              obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              generalize hpr_ : inst.prems = psAll_ at hpi hp hhold
                              cases hpi with
                              | cons _ q0 => cases q0 with
                                | cons _ q0' =>
                                    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom q0'
                                    obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                                    obtain ⟨p3, hp3, qn⟩ := inv_prem_atom q2
                                    rw [inv_prem_nil qn] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                                    have hsc := sprem_req (hp _ (List.mem_append_right _ (List.mem_append_right _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))))
                                    have ih := hhold _ (List.mem_append_right _ (List.mem_append_right _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                                    dsimp only [PremHoldsCtx, M] at ih
                                    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsc ih
                                    rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                    obtain ⟨na, hna, hk1, _⟩ := nat_succ_sound hS hΓ' hsc
                                    have : nk = na := code_nat_inj (hnk.symm.trans hna); subst this
                                    obtain ⟨n, hle, ho, ha, hf1, hf2, hok⟩ := ih hΓ' kpre kj (nk + 1) jCsL hkpre hk1 hkj hjCsL
                                    exact ⟨n, Nat.le_trans (Nat.le_succ _) hle, ho, ha, hf1, hf2, hok⟩
                        | cons _ _ => trivial
                      | nil => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kpre kj nk jCsL hpre hk hj hcs0

/-! ## 2. Auxiliary Recursor Naming & `>16` Decline Ceiling (`lpRulesPart7` `60..63`) -/

def auxRecNames : List TTerm :=
  ["rec_1", "rec_2", "rec_3", "rec_4", "rec_5", "rec_6", "rec_7", "rec_8",
   "rec_9", "rec_10", "rec_11", "rec_12", "rec_13", "rec_14", "rec_15", "rec_16"].map Term.str

theorem auxRecNames_length : auxRecNames.length = 16 := rfl

/-- Exact soundness of `mk-aux-rec-nm` (`marn/ok`, `marn/hi`, `60, 61`):
    `marn/hi` requires `(decline dec-aux-limit)` which is unprovable, so `ni < 16` is forced. -/
theorem mk_aux_rec_nm_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {p i r : TTerm} {ni : Nat} (hi0 : i = .code (ni : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "mk-aux-rec-nm" [p, i, r])) :
    ni < 16 ∧ ∃ s, auxRecNames[ni]? = some s ∧ r = .app "nm-str" [p, s] := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part7 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [60, 61]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart7] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, qn⟩ := inv_prem_atom hpi; rw [inv_prem_nil qn] at hp1
    have hnth := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hnth
    rcases hce with ⟨rfl, rfl, rfl⟩
    have hns := list_nth_sound hS hΓ (xsL := auxRecNames) (by rfl) hi0 hnth
    cases hget : auxRecNames[ni]? with
    | none => rw [hget] at hns; exact absurd (Term.app.inj hns).1 (by decide)
    | some s =>
        rw [hget] at hns
        have hlt : ni < 16 := by
          have := (List.getElem?_eq_some_iff.mp hget).1
          rw [auxRecNames_length] at this; exact this
        have hs : _ = s := (List.cons.inj (Term.app.inj hns).2).1
        exact ⟨hlt, s, rfl, by rw [hs]⟩
  · obtain ⟨_, _, _, _, hcs, _, hpi, _⟩ := hi; cases hcs
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, qn⟩ := inv_prem_atom q1
    rw [inv_prem_nil qn] at hp2; rw [hp2] at hp1
    have hdec := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte] at hdec
    exact (not_derivable_decline hS hΓ hdec).elim

/-- Exact soundness of `build-aux-recs` (`rar/nil`, `rar/cons`, `62, 63`):
    caps `ni + asL.length ≤ 16` and records exact length parity. -/
theorem build_aux_recs_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ld as i rs : TTerm} {ni : Nat} {asL : List TTerm}
    (has : toTList? as = some asL) (hi0 : i = .code (ni : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "build-aux-recs" [ld, as, i, rs])) :
    (asL ≠ [] → ni + asL.length ≤ 16) ∧ ∃ rsL : List TTerm, toTList? rs = some rsL ∧ rsL.length = asL.length := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "build-aux-recs" [ld, as, i, rs] =>
        ∀ (ni : Nat) (asL : List TTerm), toTList? as = some asL → i = .code (ni : Int) →
          (asL ≠ [] → ni + asL.length ≤ 16) ∧ ∃ rsL : List TTerm, toTList? rs = some rsL ∧ rsL.length = asL.length
    | _ => True
  have hall : M Γ (.app "build-aux-recs" [ld, as, i, rs]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "build-aux-recs"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "build-aux-recs"
          · subst hh
            cases args with
            | cons ld r1 => cases r1 with
              | cons as r2 => cases r2 with
                | cons i r3 => cases r3 with
                  | cons rs nil_ => cases nil_ with
                    | nil =>
                        intro ni asL hasL hni
                        obtain ⟨rl, hrM, hi⟩ := step_part7 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [62, 63]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart7] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp [toTList?] at hasL; subst hasL
                          exact ⟨fun hne => (hne rfl).elim, [], rfl, rfl⟩
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                          obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                          obtain ⟨p3, hp3, qn⟩ := inv_prem_atom q2
                          rw [inv_prem_nil qn] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                          have hmk := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                          have hsc := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                          have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hmk hsc ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [toTList?, Option.map_eq_some_iff] at hasL
                          obtain ⟨tl, htl, rfl⟩ := hasL
                          have hlt := (mk_aux_rec_nm_sound hS hΓ' hni hmk).1
                          obtain ⟨na, hna, hscEq, _⟩ := nat_succ_sound hS hΓ' hsc
                          rw [hni] at hna
                          have hnaEq : ni = na := Int.ofNat.inj (Term.code.inj hna)
                          subst hnaEq
                          obtain ⟨hbd, rsTl, hrsTl, hlenTl⟩ := ih hΓ' (ni + 1) tl htl hscEq
                          refine ⟨fun _ => ?_, _ :: rsTl, by simp only [toTList?, hrsTl, Option.map_some]; rfl, by simp [hlenTl]⟩
                          cases tl with
                          | nil => simp; omega
                          | cons x xs =>
                              have := hbd (by simp)
                              simp at this ⊢; omega
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ni asL has hi0

/-! ## 3. Syntactic `Pi` Instantiation & Lookup (`58..59, 42..44, 12..17`) -/

/-- Iterative opening of syntactic `Pi` binders (`inst-pi-syn`). -/
inductive PiInstSyn : TTerm → List TTerm → TTerm → Prop
  | nil (e : TTerm) : PiInstSyn e [] e
  | cons {d b a : TTerm} {as : List TTerm} {r : TTerm} :
      PiInstSyn (openLam b a) as r → PiInstSyn (.app "Pi" [d, .lam b]) (a :: as) r

theorem inst_pi_syn_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {e as r : TTerm} {asL : List TTerm}
    (has : toTList? as = some asL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "inst-pi-syn" [e, as, r])) :
    PiInstSyn e asL r := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "inst-pi-syn" [e, as, r] =>
        ∀ asL, toTList? as = some asL → PiInstSyn e asL r
    | _ => True
  have hall : M Γ (.app "inst-pi-syn" [e, as, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "inst-pi-syn"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "inst-pi-syn"
          · subst hh
            cases args with
            | cons e r1 => cases r1 with
              | cons as r2 => cases r2 with
                | cons r nil_ => cases nil_ with
                  | nil =>
                      intro asL hasL
                      obtain ⟨rl, hrM, hi⟩ := step_part7 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [58, 59]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart7] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rw [hce.2.1] at hasL; simp [toTList?] at hasL; subst hasL
                        rw [hce.1, hce.2.2]; exact .nil _
                      · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, qn⟩ := inv_prem_atom hpi; rw [inv_prem_nil qn] at hp1
                        have ih := hhold _ (hp1 ▸ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [List.map_cons, List.map_nil] at ih
                        rw [← openLam_hoSW_eta_arg τ 0 (.loc 1)] at ih
                        have hc : e = .app "Pi" [hoSW τ 0 (.loc 4),
                              .lam (hoSW τ 1 (.app "@apply" [.loc 0, .bvar 0]))] ∧
                            as = .app "cons" [hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)] ∧
                            r = hoSW τ 0 (.loc 3) := by
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          exact ⟨hce.1, hce.2.1, hce.2.2⟩
                        rcases hc with ⟨rfl, hasE, rfl⟩
                        rw [hasE] at hasL; simp only [toTList?, Option.map_eq_some_iff] at hasL
                        obtain ⟨tl, htl, rfl⟩ := hasL
                        exact .cons (ih hΓ' tl htl)
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ asL has

/-- Exact soundness of `find-naux-expr` (`fnae/nil`, `fnae/hit`, `fnae/miss`, `42..44`). -/
theorem find_naux_expr_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ip xs o : TTerm} {xsL : List TTerm}
    (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "find-naux-expr" [ip, xs, o])) :
    o = .app "none" [] ∨
    ∃ nm k rest, o = .app "some" [nm] ∧
      .app "pair" [nm, .app "pair" [k, rest]] ∈ xsL ∧ ExprLvlEq ip k := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "find-naux-expr" [ip, xs, o] =>
        ∀ xsL, toTList? xs = some xsL →
          o = .app "none" [] ∨
          ∃ nm k rest, o = .app "some" [nm] ∧
            .app "pair" [nm, .app "pair" [k, rest]] ∈ xsL ∧ ExprLvlEq ip k
    | _ => True
  have hall : M Γ (.app "find-naux-expr" [ip, xs, o]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "find-naux-expr"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "find-naux-expr"
          · subst hh
            cases args with
            | cons ip r1 => cases r1 with
              | cons xs r2 => cases r2 with
                | cons o nil_ => cases nil_ with
                  | nil =>
                      intro xsL hxsL
                      obtain ⟨rl, hrM, hi⟩ := step_part7 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [42, 43, 44]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart7] at hrM
                      rcases hrM with rfl | rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact .inl hce.2.2
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨p1, hp1, qn⟩ := inv_prem_atom hpi; rw [inv_prem_nil qn] at hp1
                        have heq := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce heq
                        rcases hce with ⟨rfl, hxsE, rfl⟩
                        rw [hxsE] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                        obtain ⟨tl, _, rfl⟩ := hxsL
                        exact .inr ⟨_, _, _, rfl, List.mem_cons_self, expr_lvl_eq_sound hS hΓ' heq⟩
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨_, q1⟩ := inv_prem_neq hpi
                        obtain ⟨p1, hp1, qn⟩ := inv_prem_atom q1; rw [inv_prem_nil qn] at hp1
                        have ih := hhold _ (hp1 ▸ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                        rcases hce with ⟨rfl, hxsE, rfl⟩
                        rw [hxsE] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                        obtain ⟨tl, htl, rfl⟩ := hxsL
                        rcases ih hΓ' tl htl with hnone | ⟨nm, k, rest, hs, hm, hel⟩
                        · exact .inl hnone
                        · exact .inr ⟨nm, k, rest, hs, List.mem_cons_of_mem _ hm, hel⟩
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL hxs

/-- Exact soundness of `app-nested-info` (`ani/go`, `anih/*`, `anip/*`, `12..17`). -/
theorem app_nested_info_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {e nms r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "app-nested-info" [e, nms, r])) :
    r = .app "none" [] ∨
    ∃ c ol onp pa as asL ihdr ni nn imeta,
      r = .app "some" [.app "triple" [c, ol, .app "pair" [onp, .app "pair" [pa, as]]]] ∧
      toTList? as = some asL ∧
      e = mkTApps (.app "Const" [c, ol]) asL ∧
      store (.app "env-ind" [c, .app "ind-entry" [ihdr, .app "ind-counts" [onp, ni, nn], imeta]]) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part7 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [12]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
  subst hrM; dsimp only [ruleAt, lpRulesPart7] at hi
  obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
  obtain ⟨p2, hp2, qn⟩ := inv_prem_atom q1
  rw [inv_prem_nil qn] at hp2; rw [hp2] at hp1
  have hsp := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
  have hah := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsp hah
  rcases hce with ⟨rfl, rfl, rfl⟩
  obtain ⟨asL, hasL, hmk, _⟩ := e_spine_sound hS hΓ (accL := []) rfl hsp
  obtain ⟨rl1, hrM1, _, hi1, hceq1, hp1'⟩ := inv_part7 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [13, 14, 15]) (by decide) hah
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM1
  dsimp only [ruleAt, lpRulesPart7] at hrM1
  rcases hrM1 with rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs1, _, _, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1
    exact .inl hce1.2.2.2
  · obtain ⟨_, _, _, _, hcs1, _, _, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1
    exact .inl hce1.2.2.2
  · obtain ⟨_, _, _, _, hcs1, _, hpi1, hce1⟩ := hi1; cases hcs1; rw [hceq1] at hce1
    obtain ⟨pa1, hpa1, qa1⟩ := inv_prem_atom hpi1
    obtain ⟨pa2, hpa2, qa2⟩ := inv_prem_atom qa1
    obtain ⟨pa3, hpa3, qan⟩ := inv_prem_atom qa2
    rw [inv_prem_nil qan] at hpa3; rw [hpa3] at hpa2; rw [hpa2] at hpa1
    have hind := sprem_req (hp1' _ (hpa1 ▸ List.mem_cons_self))
    have hapa := sprem_req (hp1' _ (hpa1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce1 hind hapa
    rcases hce1 with ⟨hhd, hasE, _, hrE⟩
    obtain ⟨rl2, hrM2, _, hi2, hceq2, hp2'⟩ := inv_part7 hS hΓ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ks := [16, 17]) (by decide) hapa
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM2
    dsimp only [ruleAt, lpRulesPart7] at hrM2
    rcases hrM2 with rfl | rfl
    · obtain ⟨_, _, _, _, hcs2, _, _, hce2⟩ := hi2; cases hcs2; rw [hceq2] at hce2
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce2
      exact .inl (hrE.trans hce2.2.2.2.2.2.2)
    · obtain ⟨_, _, _, _, hcs2, _, hpi2, hce2⟩ := hi2; cases hcs2; rw [hceq2] at hce2
      obtain ⟨pb1, hpb1, qb1⟩ := inv_prem_atom hpi2
      obtain ⟨pb2, hpb2, qbn⟩ := inv_prem_atom qb1
      rw [inv_prem_nil qbn] at hpb2; rw [hpb2] at hpb1
      have hoi := sprem_req (hp2' _ (hpb1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce2 hoi
      rcases hce2 with ⟨_, hcE, holE, honpE, hasE2, _, hrE2⟩
      rcases opt_if_sound hS hΓ hoi with ⟨_, hsome⟩ | ⟨_, hnone⟩
      · refine .inr ⟨_, _, _, _, _, asL, _, _, _, _,
          by rw [hrE, hrE2, hsome, ← hcE, ← holE, ← honpE, ← hasE2, ← hasE],
          hasL, by rw [← hhd]; exact hmk.symm, env_ind_sound hΓ hind⟩
      · exact .inl (hrE.trans (hrE2.trans hnone))

/-! ## 4. Entry & Post-Restoration `_nested.*`-Freedom (`0..1, 4..5, 87..92`) -/

/-- Exact soundness of `nested-to-mutual` (`ntm/fast`, `ntm/go`, `0, 1`). -/
theorem nested_to_mutual_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {decl aux mutDecl : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nested-to-mutual" [decl, aux, mutDecl])) :
    (∃ np lvls all uRaw,
      decl = .app "triple" [np, lvls, .app "pair" [all, uRaw]] ∧
      aux = .app "pair" [.code 0, .app "pair" [.app "nil" [], .app "nil" []]] ∧
      mutDecl = uRaw ∧
      SDerivable (LeanTheory maxNat store) Γ (.app "has-nested-ts" [uRaw, np, all, .app "ff" []])) ∨
    (∃ np lvls all uRaw uRaw' auxInds nn na nc,
      decl = .app "triple" [np, lvls, .app "pair" [all, uRaw]] ∧
      aux = .app "pair" [nn, .app "pair" [na, nc]] ∧
      SDerivable (LeanTheory maxNat store) Γ (.app "has-nested-ts" [uRaw, np, all, .app "tt" []]) ∧
      SDerivable (LeanTheory maxNat store) Γ (.app "list-app" [uRaw', auxInds, mutDecl])) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part7 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [0, 1]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart7] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, qn⟩ := inv_prem_atom hpi; rw [inv_prem_nil qn] at hp1
    have hhn := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hhn
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inl ⟨_, _, _, _, rfl, rfl, rfl, hhn⟩
  · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
    obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
    obtain ⟨p3, hp3, q3⟩ := inv_prem_atom q2
    obtain ⟨p4, hp4, q4⟩ := inv_prem_atom q3
    obtain ⟨p5, hp5, qn⟩ := inv_prem_atom q4
    rw [inv_prem_nil qn] at hp5; rw [hp5] at hp4; rw [hp4] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
    have hhn := sprem_req (hp _ (hp1 ▸ List.mem_cons_self))
    have happ := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hhn happ
    rcases hce with ⟨rfl, rfl, rfl⟩
    exact .inr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, hhn, happ⟩

/-- Exact soundness of `restore-rec-list` (`rrl/nil`, `rrl/cons`, `87, 88`):
    preserves list length and sets every output recursor's `rshape.all` field to `uAll`. -/
theorem restore_rec_list_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {np uAll tbl rs rs' : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "restore-rec-list" [np, uAll, tbl, rs, rs'])) :
    ∃ rsL rsL' : List TTerm,
      toTList? rs = some rsL ∧ toTList? rs' = some rsL' ∧ rsL'.length = rsL.length ∧
      ∀ recE ∈ rsL', ∃ nm' lps ty' pi pm rls' kf iu,
        recE = .app "rec-entry" [.app "ihdr" [nm', lps, ty'],
          .app "rshape" [uAll, pi, pm], .app "rbody" [rls', kf, iu]] := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "restore-rec-list" [_, uAll, _, rs, rs'] =>
        ∃ rsL rsL' : List TTerm,
          toTList? rs = some rsL ∧ toTList? rs' = some rsL' ∧ rsL'.length = rsL.length ∧
          ∀ recE ∈ rsL', ∃ nm' lps ty' pi pm rls' kf iu,
            recE = .app "rec-entry" [.app "ihdr" [nm', lps, ty'],
              .app "rshape" [uAll, pi, pm], .app "rbody" [rls', kf, iu]]
    | _ => True
  have hall : M Γ (.app "restore-rec-list" [np, uAll, tbl, rs, rs']) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "restore-rec-list"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "restore-rec-list"
          · subst hh
            cases args with
            | cons np r1 => cases r1 with
              | cons uAll r2 => cases r2 with
                | cons tbl r3 => cases r3 with
                  | cons rs r4 => cases r4 with
                    | cons rs' nil_ => cases nil_ with
                      | nil =>
                          obtain ⟨rl, hrM, hi⟩ := step_part7 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [87, 88]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart7] at hrM
                          rcases hrM with rfl | rfl
                          · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            exact ⟨[], [], rfl, rfl, rfl, fun _ hm => nomatch hm⟩
                          · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨p1, hp1, q1⟩ := inv_prem_atom hpi
                            obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
                            obtain ⟨p3, hp3, q3⟩ := inv_prem_atom q2
                            obtain ⟨p4, hp4, q4⟩ := inv_prem_atom q3
                            obtain ⟨p5, hp5, q5⟩ := inv_prem_atom q4
                            obtain ⟨p6, hp6, qn⟩ := inv_prem_atom q5
                            rw [inv_prem_nil qn] at hp6; rw [hp6] at hp5; rw [hp5] at hp4
                            rw [hp4] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
                            have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            obtain ⟨tl, tl', htl, htl', hlen, hall'⟩ := ih hΓ'
                            refine ⟨_ :: tl, _ :: tl', by simp only [toTList?, htl, Option.map_some]; rfl, by simp only [toTList?, htl', Option.map_some]; rfl,
                              by simp [hlen], fun recE hrec => ?_⟩
                            rcases List.mem_cons.mp hrec with rfl | hm
                            · exact ⟨_, _, _, _, _, _, _, _, rfl⟩
                            · exact hall' recE hm
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-- Exact soundness of `restore-nested-recs` (`rnr/zero`, `rnr/go`, `4, 5`):
    when `nn = 0`, returns `rs` unchanged; when `nn ≠ 0`, restores `rshape.all = uAll` on every
    recursor and certifies **zero surviving `_nested.*` recursor names, types, constructor names,
    or iota-rule RHSs** anywhere in `rs'`. -/
theorem restore_nested_recs_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {info mutDecl aux rs rs' : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "restore-nested-recs" [info, mutDecl, aux, rs, rs'])) :
    (∃ rest, aux = .app "pair" [.code 0, rest] ∧ rs' = rs) ∨
    (∃ np lead uAll nn na nc rsL rsL',
      info = .app "triple" [np, lead, uAll] ∧
      aux = .app "pair" [nn, .app "pair" [na, nc]] ∧
      nn ≠ .code 0 ∧
      toTList? rs = some rsL ∧ toTList? rs' = some rsL' ∧ rsL'.length = rsL.length ∧
      (∀ recE ∈ rsL', ∃ nm' lps ty' pi pm rls' kf iu rlsL',
        recE = .app "rec-entry" [.app "ihdr" [nm', lps, ty'],
          .app "rshape" [uAll, pi, pm], .app "rbody" [rls', kf, iu]] ∧
        (∀ kn, toKName? nm' = some kn → isNestedAuxName kn = false) ∧
        TmNoNested ty' ∧
        toTList? rls' = some rlsL' ∧
        ∀ rr ∈ rlsL', ∃ c nf rhs, rr = .app "rec-rule" [c, nf, rhs] ∧
          (∀ kc, toKName? c = some kc → isNestedAuxName kc = false) ∧ TmNoNested rhs)) := by
  obtain ⟨rl, hrM, _, hi, hceq, hp⟩ := inv_part7 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [4, 5]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart7] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨_, hce.2.2.1, hce.2.2.2.2.trans hce.2.2.2.1.symm⟩
  · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨hneq, q0⟩ := inv_prem_neq hpi
    obtain ⟨p1, hp1, q1⟩ := inv_prem_atom q0
    obtain ⟨p2, hp2, q2⟩ := inv_prem_atom q1
    obtain ⟨p3, hp3, q3⟩ := inv_prem_atom q2
    obtain ⟨p4, hp4, q4⟩ := inv_prem_atom q3
    obtain ⟨p5, hp5, q5⟩ := inv_prem_atom q4
    obtain ⟨p6, hp6, qn⟩ := inv_prem_atom q5
    rw [inv_prem_nil qn] at hp6; rw [hp6] at hp5; rw [hp5] at hp4
    rw [hp4] at hp3; rw [hp3] at hp2; rw [hp2] at hp1
    have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart7 5).isWild)
      (τ := τ) 0 (.loc 0) (by decide)
    dsimp only [ruleAt, lpRulesPart7] at hml
    have hne0 := hoDiffers_ne_of_ground (hml ▸ hneq)
      (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) rfl
    have hrrl := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have hnnc := sprem_req (hp _ (hp1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne0 hrrl hnnc
    rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rsL, rsL', hrsL, hrsL', hlen, hshp⟩ := restore_rec_list_sound hS hΓ hrrl
    obtain ⟨rsL2, hrsL2, hnnAll⟩ := recs_no_nested_const_sound hS hΓ hnnc
    rw [hrsL'] at hrsL2; cases Option.some.inj hrsL2
    refine .inr ⟨_, _, _, _, _, _, rsL, rsL', rfl, rfl, hne0, hrsL, hrsL', hlen, fun recE hm => ?_⟩
    obtain ⟨nm1, lps1, ty1, pi, pm, rls1, kf1, iu1, he1⟩ := hshp recE hm
    obtain ⟨nm2, lps2, ty2, shp2, rls2, kf2, iu2, rlsL', he2, hnmOk, htyOk, hrlsOk, hrrOk⟩ := hnnAll recE hm
    rw [he1] at he2
    simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at he2
    rcases he2 with ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩⟩
    exact ⟨nm1, lps1, ty1, pi, pm, rls1, kf1, iu1, rlsL', he1, hnmOk, htyOk, hrlsOk, hrrOk⟩

/-! ## 5. Negative Controls -/

/-- Negative control: `mk-aux-rec-nm` declines/refuses index `16` (the 17th auxiliary recursor). -/
theorem negative_control_aux_rec_limit_16 {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (p r : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "mk-aux-rec-nm" [p, .code 16, r]) := by
  intro hd
  have hlt := (mk_aux_rec_nm_sound hS hΓ (ni := 16) rfl hd).1
  omega

/-- Negative control: `fresh-nested-aux` cannot return `k` when `nm-num pre k` is already in `env-tag`. -/
theorem negative_control_fresh_nested_aux_no_collision {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (kpre kj : KName) (nk : Nat) (tg : TTerm)
    (htg : GroundNormal tg)
    (hcol : store (.app "env-tag" [mkKName (.num kpre nk), tg])) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "fresh-nested-aux"
          [mkKName kpre, .code (nk : Int), mkKName kj, .app "nil" [],
           .code (nk : Int), mkKName (.num kpre nk)]) := by
  intro hd
  obtain ⟨_, _, _, _, hf1, _, _⟩ := fresh_nested_aux_sound hS hΓ
    (toKName?_mkKName _) rfl (toKName?_mkKName _) rfl hd
  exact hf1 tg htg hcol

/-- Negative control: `restore-nested-recs` (`nn = 1`) cannot output a recursor still named `_nested.L.1.rec`. -/
theorem negative_control_restore_refuses_surviving_nested_rec {maxNat store}
    (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    (info mutDecl na nc rs lps ty shp rls kf iu : TTerm) :
    let badNm := mkKName (.str (.num (.str (.str .anonymous "_nested") "L") 1) "rec")
    let badRec := Term.app "rec-entry" [.app "ihdr" [badNm, lps, ty], shp, .app "rbody" [rls, kf, iu]]
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "restore-nested-recs"
          [info, mutDecl, .app "pair" [.code 1, .app "pair" [na, nc]], rs, mkTList [badRec]]) := by
  intro badNm badRec hd
  rcases restore_nested_recs_sound hS hΓ hd with ⟨_, hp, _⟩ | ⟨_, _, _, _, _, _, _, rsL', _, _, _, _, hrs', _, hall⟩
  · simp at hp
  · rw [toTList?_mkTList] at hrs'; cases Option.some.inj hrs'
    obtain ⟨nm', _, _, _, _, _, _, _, _, he, hnmOk, _, _, _⟩ := hall badRec List.mem_cons_self
    dsimp only [badRec] at he
    have hnm : badNm = nm' := (List.cons.inj (Term.app.inj (List.cons.inj (Term.app.inj he).2).1).2).1
    have hbad := hnmOk _ (by rw [← hnm]; exact toKName?_mkKName _)
    simp [isNestedAuxName] at hbad

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelNested
