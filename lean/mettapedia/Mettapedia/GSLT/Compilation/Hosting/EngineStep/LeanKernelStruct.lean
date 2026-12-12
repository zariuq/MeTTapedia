module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers

/-!
# Structural Helper & Native Arithmetic Soundness for `LeanKernel.tcalc`

Proves standalone, specification-independent soundness theorems over the unmodified
`LeanTheory maxNat store` covering:
* Fast per-head rule filtering across the 9 `lpRulesPart*` sublists and reusable
  higher-order `PremListInst` / binder-opening (`openLam`) inversion lemmas.
* **Part 2 (`19` rules):** `bool-to-expr`, all `14` binary `nat-binop` rules wired
  directly through `TCalcSpec.Naturals.compute_some_iff` (plus explicit limit-refusal
  negative controls for `Nat.pow`, `Nat.shiftLeft`, and `Nat.add`), `str-chars-to-list`,
  and `str-to-expr`.
* **Pure Part 8a tag & identity-gate rules (`13` rules):** `val-tag`, `not-same-val`,
  `is-id2-if`, `is-id2`, and `is-id1` (proving unconditionally that `is-id2 val tt`
  forces `val = Lam d₁ (lam (Lam d₂ (lam (.bvar 0))))`, plus a negative control refusing
  a constant `∀ P : Prop, P` body).
* **Part 9 (`143` rules):** `id-tm`, `apply1`, `mk-arrow`, `mk-maj-pi`, `mk-bind`,
  boolean/option/equality helpers, `is-expr-var`, `lam-is-const`, `e-spine`, `e-mk-apps`,
  `nm-in`, `all-in`, `nm-distinct` (`List.Nodup`), `assoc-get`, `list-len`, `same-len`,
  `list-nth`, `list-drop`, `list-take`, `list-app`, `list-rev`, `find-rr`, `inst-pabs`,
  `map-lvl-param`, `forall-arity`, `nm-prepend`, `nm-replace-prefix-strict`,
  `nm-is-nested-aux`, `nms-not-nested`, `tm-no-nested-const`, `rrs-no-nested-const`,
  `recs-no-nested-const`, `tm-any` (modes `0..4`), `list-peek`, `split-item`,
  `wrap-list-bind`, `wrap-item`, `wrap-uind-doms`, and `wrap-ctors-doms`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers

private theorem sprem_req_inv {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

/-! ## 1. Fast Per-Head Rule Filtering -/

/-- Decidable filter retaining only `infer` rules whose conclusion head can match `head`. -/
def matchInferHead (head : String) (r : PaperRule) : Bool :=
  r.kind == .infer &&
    match r.concls with
    | [.app h _] => h == head || h == "@apply"
    | _ => true

theorem inferInst_mem_filter {store : TTerm → Prop} {famHead : String → String}
    {head : String} {args : List TTerm} {rs : List PaperRule} {r : PaperRule}
    {inst : ScopedInst String TTerm}
    (hmem : r ∈ rs) (hi : InferInst store famHead r inst)
    (hc : inst.concl = .app head args) :
    r ∈ rs.filter (matchInferHead head) := by
  refine List.mem_filter.mpr ⟨hmem, ?_⟩
  obtain ⟨c, τ, bound, hk, hcs, _, _, hceq⟩ := hi
  simp only [matchInferHead, hk, beq_self_eq_true, Bool.true_and, hcs]
  cases c with
  | app ch cargs =>
      by_cases hca : ch = "@apply"
      · simp [hca]
      · obtain ⟨_, heq, _⟩ := hoSW_app_head (τ := τ) (d := 0) (args := cargs) hca
        rw [heq, hc] at hceq
        have hh := (Term.app.inj hceq).1
        simp [hh]
  | _ => rfl

/-- Kernel-reducible verification that `ks` is the exact sorted list of 0-based indices
    in `sub` satisfying `matchInferHead head`. Avoids `simp` blowing `maxRecDepth` on
    100+-rule `lpRulesPart*` lists while requiring zero rule-AST duplication. -/
def checkFilterIdxsGo (head : String) : Nat → List PaperRule → List Nat → Bool
  | _, [], [] => true
  | i, r :: rest, ks =>
      if matchInferHead head r then
        match ks with
        | k :: ks' => i == k && checkFilterIdxsGo head (i + 1) rest ks'
        | [] => false
      else checkFilterIdxsGo head (i + 1) rest ks
  | _, [], _ :: _ => false

def ruleAt : List PaperRule → Nat → PaperRule
  | x :: _, 0 => x
  | _ :: xs, n + 1 => ruleAt xs n
  | [], _ => { kind := .infer, name := "", localNames := [], prems := [], concls := [] }

private theorem ruleAt_of_getElem? : ∀ (rs : List PaperRule) (k : Nat) {r : PaperRule},
    rs[k]? = some r → r = ruleAt rs k
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; exact h.symm
  | _ :: xs, n + 1, _, h => by simp at h; exact ruleAt_of_getElem? xs n h

private theorem mem_filter_of_checkGo {head : String} {rs : List PaperRule} :
    ∀ (i : Nat) (sub : List PaperRule) (ks : List Nat),
      checkFilterIdxsGo head i sub ks = true →
      (∀ j r, sub[j]? = some r → rs[i + j]? = some r) →
      ∀ {r}, r ∈ sub.filter (matchInferHead head) →
        ∃ k ∈ ks, r = ruleAt rs k
  | _, [], [], _, _, _, hr => by simp at hr
  | _, [], _ :: _, h, _, _, _ => by simp [checkFilterIdxsGo] at h
  | i, x :: rest, ks, h, hshift, r, hr => by
      simp only [checkFilterIdxsGo] at h
      simp only [List.filter_cons] at hr
      cases hm : matchInferHead head x with
      | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at h hr
          exact mem_filter_of_checkGo (i + 1) rest ks h
            (fun j u hu => by
              have := hshift (j + 1) u (by simpa using hu)
              rwa [show i + 1 + j = i + (j + 1) by omega]) hr
      | true =>
          simp only [hm, ↓reduceIte] at h hr
          cases ks with
          | nil => cases h
          | cons k ks' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases List.mem_cons.mp hr with rfl | htl
              · refine ⟨k, List.mem_cons_self, ruleAt_of_getElem? rs k ?_⟩
                rw [← h.1]; exact hshift 0 r (by simp)
              · obtain ⟨k', hk', hget⟩ := mem_filter_of_checkGo (i + 1) rest ks' h.2
                  (fun j u hu => by
                    have := hshift (j + 1) u (by simpa using hu)
                    rwa [show i + 1 + j = i + (j + 1) by omega]) htl
                exact ⟨k', List.mem_cons_of_mem _ hk', hget⟩

theorem mem_of_filterIdxs {head : String} {rs : List PaperRule} (ks : List Nat)
    (h : checkFilterIdxsGo head 0 rs ks = true) {r : PaperRule}
    (hr : r ∈ rs.filter (matchInferHead head)) :
    ∃ k ∈ ks, r = ruleAt rs k :=
  mem_filter_of_checkGo 0 rs ks h (fun j u hu => by simpa using hu) hr

theorem filter_mem_map_ruleAt {head : String} {rs : List PaperRule} (ks : List Nat)
    (h : checkFilterIdxsGo head 0 rs ks = true) {r : PaperRule}
    (hr : r ∈ rs.filter (matchInferHead head)) :
    r ∈ ks.map (ruleAt rs) := by
  obtain ⟨k, hk, rfl⟩ := mem_of_filterIdxs ks h hr
  exact List.mem_map.mpr ⟨k, hk, rfl⟩

/-- Reduce a one-step rule instantiation in `lpRules` to membership in the sublist
    `part.filter (matchInferHead head)` given `noInferHeadIn [head]` on the remaining sublists. -/
theorem mem_lpRules_elim {r : PaperRule} (h : r ∈ lpRules) :
    r ∈ lpRulesPart2 ∨ r ∈ lpRulesPart3 ∨ r ∈ lpRulesPart4 ∨ r ∈ lpRulesPart5 ∨
    r ∈ lpRulesPart6 ∨ r ∈ lpRulesPart7 ∨ r ∈ lpRulesPart8a ∨ r ∈ lpRulesPart8c ∨
    r ∈ lpRulesPart9 := by
  simp only [lpRules, List.mem_append, or_assoc] at h
  exact h

theorem invert_infer_in {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm}
    (hnotStore : head ∉ lpStoreHeads)
    (hnotFam : head ∉ lpFamHeads)
    (hnotNat : NatOp.ofName? head = none)
    {sub : List PaperRule}
    (honly : ∀ r ∈ lpRules, ∀ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst →
      inst.concl = .app head args → r ∈ sub)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ sub.filter (matchInferHead head), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  generalize hj : Term.app head args = j at hd
  cases hd with
  | assumption hm =>
      subst hj; exact (not_mem_ctx_of_head hΓ hnotFam hm).elim
  | rule hr hp =>
      cases hr with
      | storeFact hs =>
          subst hj
          rcases hs with h | h
          · exact (not_store_of_head hS hnotStore h).elim
          · exact (not_natHostRel_of_head hnotNat h).elim
      | inferRule hmem hi =>
          have hsub := honly _ hmem _ hi hj.symm
          exact ⟨_, inferInst_mem_filter hsub hi hj.symm, _, hi, rfl, hp⟩

theorem only_in_part2 {st fh head args}
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart2 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact h
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part3 {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart3 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part4 {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart4 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part5 {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart5 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part6 {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart6 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part7 {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart7 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part8a {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart8a := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part8c {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart8c := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact h
  · exact (inferInst_not_head_of_list h9 h hi List.mem_cons_self hc).elim

theorem only_in_part9 {st fh head args}
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    {r inst} (hm : r ∈ lpRules) (hi : InferInst st fh r inst)
    (hc : inst.concl = .app head args) : r ∈ lpRulesPart9 := by
  rcases mem_lpRules_elim hm with h | h | h | h | h | h | h | h | h
  · exact (inferInst_not_head_of_list h2 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h3 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h4 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h5 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h6 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h7 h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8a h hi List.mem_cons_self hc).elim
  · exact (inferInst_not_head_of_list h8c h hi List.mem_cons_self hc).elim
  · exact h

/-! ## 2. Fresh-Name, `PremListInst`, and `openLam` Combinators -/

/-- Open a single bound variable (`.bvar 0`) with `u`. -/
abbrev openLam (body u : TTerm) : TTerm :=
  hoSubst (hoBetaMap 0 [u]) body

private theorem list_le_foldr_max : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ L.foldr max 0
  | [], _, h => (List.not_mem_nil h).elim
  | a :: as, x, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (list_le_foldr_max as x hm) (Nat.le_max_right _ _)

theorem exists_fresh_above (b : Nat) (L : List Nat) : ∃ k, b ≤ k ∧ k ∉ L := by
  refine ⟨max b (L.foldr max 0 + 1), Nat.le_max_left _ _, fun hm => ?_⟩
  have hle := list_le_foldr_max L _ hm
  omega

theorem updLoc_vLocal_ne {τ : HOSolution} {x i : Nat} {v : TTerm} (hne : i ≠ x) :
    updLoc τ x v (.vLocal i) = τ (.vLocal i) := by
  unfold updLoc
  have h : (VarKey.vLocal i == VarKey.vLocal x) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; cases heq; exact hne rfl
  simp [h]

theorem updLoc_vLocal_eq {τ : HOSolution} {x : Nat} {v : TTerm} :
    updLoc τ x v (.vLocal x) = some v := by
  unfold updLoc; simp

theorem hoSW_updLoc_ne {τ : HOSolution} {x i : Nat} {v : TTerm} (hne : i ≠ x) :
    hoSW (updLoc τ x v) 0 (.loc i) = hoSW τ 0 (.loc i) := by
  simp only [hoSW, hoSWKey, updLoc_vLocal_ne hne]

theorem hoSW_updLoc_eq {τ : HOSolution} {x : Nat} {v : TTerm} :
    hoSW (updLoc τ x v) 0 (.loc x) = v := by
  simp [hoSW, hoSWKey, updLoc_vLocal_eq, hoLift]

theorem lam_of_hoSW_apply_ne {τ : HOSolution} {i : Nat} {u res : TTerm}
    (h : hoSW τ 0 (.app "@apply" [.loc i, u]) = res)
    (hne : ∀ args, res ≠ .app "@apply" args) :
    ∃ body, τ (.vLocal i) = some (.lam body) := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply] at h
  cases hτ : τ (.vLocal i) with
  | none => rw [hτ] at h; exact (hne _ h.symm).elim
  | some v =>
      rw [hτ] at h
      cases v with
      | lam b => exact ⟨b, rfl⟩
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          simp [hoPeel] at h; exact (hne _ h.symm).elim

theorem hoSW_beta1_updLoc {τ : HOSolution} {i x : Nat} {body v : TTerm}
    (h : τ (.vLocal i) = some (.lam body)) (hne : i ≠ x) :
    hoSW (updLoc τ x v) 0 (.app "@apply" [.loc i, .loc x]) = openLam body v := by
  rw [hoSW_beta1 (by rw [updLoc_vLocal_ne hne]; exact h), hoSW_updLoc_eq]

theorem solWf_not_mem_namesOf {n bound i : Nat} {τ : HOSolution}
    (hwf : solWf n bound τ) (hi : i < n) {k : Nat} (hbk : bound ≤ k) :
    k ∉ namesOf (hoSW τ 0 (.loc i)) := by
  obtain ⟨v, _, heq, _, _, hnb, _, _⟩ := inv_hoSW_loc hwf hi
  rw [heq]; intro hm; have := hnb k hm; omega

theorem solWf_namesOf_lam {n bound i : Nat} {τ : HOSolution} {body : TTerm}
    (hwf : solWf n bound τ) (hi : i < n) (h : τ (.vLocal i) = some (.lam body))
    {k : Nat} (hbk : bound ≤ k) : k ∉ namesOf body := by
  obtain ⟨v, hv, _, _, _, hnb, _, _⟩ := inv_hoSW_loc hwf hi
  rw [h] at hv; cases hv
  intro hm; have := hnb k hm; omega

theorem inv_prem_fresh_atom {st fh wild b τ x p args rest ps}
    {M : TCtx → TTerm → Prop} {Γ : TCtx}
    (h : PremListInst st fh wild b τ (.fresh x [.atom p args] :: rest) ps)
    (hhold : ∀ q ∈ ps, PremHoldsCtx M Γ q) :
    (∃ L : List Nat, ∀ k, b ≤ k → k ∉ L →
      M Γ (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
    (∃ ps', PremListInst st fh wild b τ rest ps' ∧ ∀ q ∈ ps', PremHoldsCtx M Γ q) := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | @fresh _ _ _ _ count children opened =>
          have hstep : ∀ k, b ≤ k →
              List.ofFn (children k) =
                [.req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))] := by
            intro k hbk
            obtain ⟨ps0, h1, h2⟩ := inv_prem_atom (opened k hbk)
            rw [inv_prem_nil h2] at h1; exact h1
          have hcnt : count = 1 := by
            have := congrArg List.length (hstep b (Nat.le_refl b)); simp at this; exact this
          subst hcnt
          have hall : PremHoldsCtx M Γ (.all fun k => children k ⟨0, by omega⟩) :=
            hhold _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
          obtain ⟨L, hL⟩ := hall
          refine ⟨⟨L, fun k hbk hkL => ?_⟩, _, hrest, fun q hq =>
            hhold q (List.mem_append_right _ hq)⟩
          have hck : PremHoldsCtx M Γ (children k 0) := hL k hkL
          have heq := hstep k hbk
          simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at heq
          rw [heq] at hck; exact hck

theorem inv_prem_fresh_atom2 {st fh wild b τ x p1 args1 p2 args2 rest ps}
    {M : TCtx → TTerm → Prop} {Γ : TCtx}
    (h : PremListInst st fh wild b τ (.fresh x [.atom p1 args1, .atom p2 args2] :: rest) ps)
    (hhold : ∀ q ∈ ps, PremHoldsCtx M Γ q) :
    (∃ L : List Nat, ∀ k, b ≤ k → k ∉ L →
      M Γ (.app p1 (args1.map (hoSW (updLoc τ x (freshAtom k)) 0))) ∧
      M Γ (.app p2 (args2.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
    (∃ ps', PremListInst st fh wild b τ rest ps' ∧ ∀ q ∈ ps', PremHoldsCtx M Γ q) := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | @fresh _ _ _ _ count children opened =>
          have hstep : ∀ k, b ≤ k →
              List.ofFn (children k) =
                [.req (.app p1 (args1.map (hoSW (updLoc τ x (freshAtom k)) 0))),
                 .req (.app p2 (args2.map (hoSW (updLoc τ x (freshAtom k)) 0)))] := by
            intro k hbk
            obtain ⟨ps1, h1, hp1⟩ := inv_prem_atom (opened k hbk)
            obtain ⟨ps2, h2, hp2⟩ := inv_prem_atom hp1
            rw [inv_prem_nil hp2] at h2; rw [h2] at h1; exact h1
          have hcnt : count = 2 := by
            have := congrArg List.length (hstep b (Nat.le_refl b)); simp at this; exact this
          subst hcnt
          obtain ⟨L, hL⟩ := freshBlock_holdsCtx (fun q hq => hhold q (List.mem_append_left _ hq))
          refine ⟨⟨L, fun k hbk hkL => ?_⟩, _, hrest, fun q hq =>
            hhold q (List.mem_append_right _ hq)⟩
          have hc0 : PremHoldsCtx M Γ (children k 0) := hL k hkL ⟨0, by omega⟩
          have hc1 : PremHoldsCtx M Γ (children k (Fin.succ 0)) := hL k hkL ⟨1, by omega⟩
          have heq := hstep k hbk
          simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at heq
          rcases heq with ⟨e0, e1⟩
          rw [e0] at hc0; rw [e1] at hc1
          exact ⟨hc0, hc1⟩

mutual
/-- If `k` does not appear in `hoSubst S₁ t`, and `S₁ d = freshAtom k`, then `.bvar d`
    never occurs free in `t`, so replacing `S₁ d` by any other term leaves `hoSubst` unchanged. -/
theorem hoSubst_const_of_fresh_absent {d k : Nat}
    (S₁ S₃ : Nat → TTerm)
    (hagree : ∀ i, i ≠ d → S₃ i = S₁ i)
    (hd1 : S₁ d = freshAtom k) :
    ∀ (t : TTerm), k ∉ namesOf (hoSubst S₁ t) → hoSubst S₃ t = hoSubst S₁ t
  | .bvar i, hnot => by
      by_cases hi : i = d
      · subst hi; exfalso; apply hnot
        simp [hoSubst, hd1, freshAtom, namesOf, namesOfList]
      · simp [hoSubst, hagree i hi]
  | .lam b, hnot => by
      simp only [hoSubst, namesOf] at hnot
      simp only [hoSubst, Term.lam.injEq]
      refine hoSubst_const_of_fresh_absent (d := d + 1) (hoUpS S₁) (hoUpS S₃) ?_ ?_ b hnot
      · intro i hi; cases i with
        | zero => rfl
        | succ m => simp [hoUpS, hagree m (by omega)]
      · simp [hoUpS, hd1, hoRen, hoRenList, freshAtom]
  | .app f args, hnot => by
      simp only [hoSubst, namesOf] at hnot
      simp only [hoSubst, Term.app.injEq, true_and]
      exact hoSubstList_const_of_fresh_absent S₁ S₃ hagree hd1 args hnot
  | .var _, _ | .loc _, _ | .fresh _, _ | .name _, _ | .code _, _ | .str _, _ => rfl

theorem hoSubstList_const_of_fresh_absent {d k : Nat}
    (S₁ S₃ : Nat → TTerm)
    (hagree : ∀ i, i ≠ d → S₃ i = S₁ i)
    (hd1 : S₁ d = freshAtom k) :
    ∀ (ts : List TTerm), k ∉ namesOfList (hoSubstList S₁ ts) →
      hoSubstList S₃ ts = hoSubstList S₁ ts
  | [], _ => rfl
  | t :: ts, hnot => by
      simp only [hoSubstList, namesOfList, List.mem_append, not_or] at hnot
      simp only [hoSubstList, List.cons.injEq]
      exact ⟨hoSubst_const_of_fresh_absent S₁ S₃ hagree hd1 t hnot.1,
             hoSubstList_const_of_fresh_absent S₁ S₃ hagree hd1 ts hnot.2⟩
end

theorem openLam_const_of_fresh_absent {body c : TTerm} {k : Nat}
    (hnot : k ∉ namesOf c) (heq : openLam body (freshAtom k) = c) (u : TTerm) :
    openLam body u = c := by
  have h := hoSubst_const_of_fresh_absent (d := 0) (k := k)
    (hoBetaMap 0 [freshAtom k]) (hoBetaMap 0 [u])
    (fun i hi => by cases i with | zero => exact (hi rfl).elim | succ m => simp [hoBetaMap])
    rfl body (by change k ∉ namesOf (openLam body (freshAtom k)); rw [heq]; exact hnot)
  exact h.trans heq

theorem hoSubst_up_eq_bvar0 {b : TTerm} {k : Nat}
    (heq : hoSubst (hoUpS (hoBetaMap 0 [freshAtom k])) b = .bvar 0) :
    b = .bvar 0 := by
  cases b with
  | bvar i =>
      cases i with
      | zero => rfl
      | succ m =>
          cases m with
          | zero => simp [hoSubst, hoUpS, hoBetaMap, freshAtom, hoRen, hoRenList] at heq
          | succ n => simp [hoSubst, hoUpS, hoBetaMap, hoRen] at heq
  | _ => simp [hoSubst] at heq

theorem openLam_eq_lam_bvar0 {b d : TTerm} {k : Nat}
    (heq : openLam b (freshAtom k) = .app "Lam" [d, .lam (.bvar 0)]) :
    ∃ d', b = .app "Lam" [d', .lam (.bvar 0)] := by
  cases b with
  | bvar i =>
      cases i <;> simp [openLam, hoSubst, hoBetaMap, freshAtom] at heq
  | app f args =>
      simp only [openLam, hoSubst, Term.app.injEq] at heq
      obtain ⟨rfl, ha⟩ := heq
      cases args with
      | nil => simp [hoSubstList] at ha
      | cons a rest =>
          cases rest with
          | nil => simp [hoSubstList] at ha
          | cons lb tl =>
              cases tl with
              | cons _ _ => simp [hoSubstList] at ha
              | nil =>
                  simp only [hoSubstList, List.cons.injEq, and_true] at ha
                  cases lb with
                  | lam b2 =>
                      simp only [hoSubst, Term.lam.injEq] at ha
                      exact ⟨a, by rw [hoSubst_up_eq_bvar0 ha.2]⟩
                  | bvar i =>
                      cases i <;> simp [hoSubst, hoBetaMap, freshAtom] at ha
                  | _ => simp [hoSubst] at ha
  | _ => simp [openLam, hoSubst] at heq

/-! ## 3. Canonical Constant Terms & Option/Spine Encodings -/

def optToTerm : Option TTerm → TTerm
  | none => .app "none" []
  | some t => .app "some" [t]

def tNmAnon : TTerm := .app "nm-anon" []
def tNmStr (p : TTerm) (s : String) : TTerm := .app "nm-str" [p, .str s]
def tNm1 (s : String) : TTerm := tNmStr tNmAnon s
def tNm2 (s₁ s₂ : String) : TTerm := tNmStr (tNm1 s₁) s₂

def tNmNat : TTerm := tNm1 "Nat"
def tNmNatZero : TTerm := tNm2 "Nat" "zero"
def tNmNatSucc : TTerm := tNm2 "Nat" "succ"
def tNmBoolTrue : TTerm := tNm2 "Bool" "true"
def tNmBoolFalse : TTerm := tNm2 "Bool" "false"
def tNmChar : TTerm := tNm1 "Char"
def tNmCharOfNat : TTerm := tNm2 "Char" "ofNat"
def tNmString : TTerm := tNm1 "String"
def tNmStringOfList : TTerm := tNm2 "String" "ofList"
def tNmListNil : TTerm := tNm2 "List" "nil"
def tNmListCons : TTerm := tNm2 "List" "cons"
def tNmEq : TTerm := tNm1 "Eq"
def tNmQuot : TTerm := tNm1 "Quot"
def tNmQuotMk : TTerm := tNm2 "Quot" "mk"
def tNmQuotLift : TTerm := tNm2 "Quot" "lift"
def tNmQuotInd : TTerm := tNm2 "Quot" "ind"
def tNmEagerReduce : TTerm := tNm1 "eagerReduce"
def tNmReduceBool : TTerm := tNm2 "Lean" "reduceBool"
def tNmReduceNat : TTerm := tNm2 "Lean" "reduceNat"
def tNmOutParam : TTerm := tNm1 "outParam"
def tNmSemiOutParam : TTerm := tNm1 "semiOutParam"
def tNmOptParam : TTerm := tNm1 "optParam"
def tNmAutoParam : TTerm := tNm1 "autoParam"

def tBoolTrue : TTerm := .app "Const" [tNmBoolTrue, .app "nil" []]
def tBoolFalse : TTerm := .app "Const" [tNmBoolFalse, .app "nil" []]
def tBoolExpr (b : Bool) : TTerm := if b then tBoolTrue else tBoolFalse

def strCharsToListExpr : List TTerm → TTerm
  | [] => .app "App" [.app "Const" [tNmListNil, .app "cons" [.app "l-zero" [], .app "nil" []]],
                      .app "Const" [tNmChar, .app "nil" []]]
  | c :: cs =>
      .app "App" [
        .app "App" [
          .app "App" [.app "Const" [tNmListCons, .app "cons" [.app "l-zero" [], .app "nil" []]],
                      .app "Const" [tNmChar, .app "nil" []]],
          .app "App" [.app "Const" [tNmCharOfNat, .app "nil" []], .app "NatLit" [c]]],
        strCharsToListExpr cs]

def strToExpr (cs : List TTerm) : TTerm :=
  .app "App" [.app "Const" [tNmStringOfList, .app "nil" []], strCharsToListExpr cs]

def appendTList : List TTerm → TTerm → TTerm
  | [], ys => ys
  | x :: xs, ys => .app "cons" [x, appendTList xs ys]

theorem appendTList_mkTList (xs ys : List TTerm) :
    appendTList xs (mkTList ys) = mkTList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendTList, mkTList, ih]

theorem appendTList_assoc (xs ys : List TTerm) (z : TTerm) :
    appendTList (xs ++ ys) z = appendTList xs (appendTList ys z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendTList, ih]

def mkAppSpine (f : TTerm) : List TTerm → TTerm
  | [] => f
  | a :: as => mkAppSpine (.app "App" [f, a]) as

theorem mkAppSpine_append (f : TTerm) (xs ys : List TTerm) :
    mkAppSpine f (xs ++ ys) = mkAppSpine (mkAppSpine f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [mkAppSpine, ih]

/-- Map the 14 binary string tags used by `nat-binop` to `TCalcSpec.Naturals.NatOp`. -/
def natBinOpOfStr? : String → Option NatOp
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "pow" => some .pow
  | "gcd" => some .gcd
  | "mod" => some .mod
  | "div" => some .div
  | "land" => some .land
  | "lor" => some .lor
  | "xor" => some .xor
  | "shiftLeft" => some .shiftLeft
  | "shiftRight" => some .shiftRight
  | "beq" => some .beq
  | "ble" => some .ble
  | _ => none

def natOpToExpr (op : NatOp) (a b : Nat) : TTerm :=
  match op with
  | .beq => tBoolExpr (a == b)
  | .ble => tBoolExpr (decide (a ≤ b))
  | _ => .app "NatLit" [.code ((op.value a b : Nat) : Int)]

/-! ## 4. Part 2 Soundness (`bool-to-expr`, `nat-binop`, `str-chars-to-list`, `str-to-expr`) -/

theorem bool_to_expr_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {b e : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-to-expr" [b, e])) :
    ∃ bv : Bool, b = boolTerm bv ∧ e = tBoolExpr bv := by
  obtain ⟨r, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [0, 1] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart2] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
    cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, Term.app.injEq, List.cons.injEq,
      and_true, true_and, String.reduceEq, ↓reduceIte] at hce
    first
    | exact ⟨true, hce.1.symm, hce.2.symm⟩
    | exact ⟨false, hce.1.symm, hce.2.symm⟩

theorem nat_binop_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {opT a b e : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nat-binop" [opT, a, b, e])) :
    ∃ (s : String) (op : NatOp) (na nb : Nat),
      opT = .str s ∧ natBinOpOfStr? s = some op ∧ op ≠ .succ ∧
      a = .code (na : Int) ∧ b = .code (nb : Int) ∧
      refusedBefore maxNat op na nb = false ∧
      refusedAfter maxNat op (op.value na nb) = false ∧
      e = natOpToExpr op na nb := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart2] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- add
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .add) (by decide) hpre
    exact ⟨"add", .add, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- sub
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .sub) (by decide) hpre
    exact ⟨"sub", .sub, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- mul
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .mul) (by decide) hpre
    exact ⟨"mul", .mul, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- pow
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .pow) (by decide) hpre
    exact ⟨"pow", .pow, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- gcd
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .gcd) (by decide) hpre
    exact ⟨"gcd", .gcd, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- mod
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .mod) (by decide) hpre
    exact ⟨"mod", .mod, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- div
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .div) (by decide) hpre
    exact ⟨"div", .div, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- land
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .land) (by decide) hpre
    exact ⟨"land", .land, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- lor
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .lor) (by decide) hpre
    exact ⟨"lor", .lor, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- xor
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .xor) (by decide) hpre
    exact ⟨"xor", .xor, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- shiftLeft
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .shiftLeft) (by decide) hpre
    exact ⟨"shiftLeft", .shiftLeft, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- shiftRight
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .shiftRight) (by decide) hpre
    exact ⟨"shiftRight", .shiftRight, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, congrArg (fun x => Term.app "NatLit" [x]) hr⟩
  · -- beq
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
    rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
    have hpre1 := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    have hpre2 := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre1 hpre2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .beq) (by decide) hpre1
    obtain ⟨bv, hbv, he⟩ := bool_to_expr_sound hS hΓ hpre2
    rw [hr] at hbv
    have hbeq : (na == nb) = bv := by
      cases h : (na == nb) <;> cases bv <;> simp [NatOp.result, boolTerm, String.reduceEq] at hbv <;> simp_all
    exact ⟨"beq", .beq, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, by simp [natOpToExpr, hbeq, he]⟩
  · -- ble
    obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
    rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
    have hpre1 := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    have hpre2 := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre1 hpre2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
    obtain ⟨na, nb, ha, hb, hbef, haf, hr⟩ := nat_bin_sound hS hΓ (op := .ble) (by decide) hpre1
    obtain ⟨bv, hbv, he⟩ := bool_to_expr_sound hS hΓ hpre2
    rw [hr] at hbv
    have hble : decide (na ≤ nb) = bv := by
      cases h : decide (na ≤ nb) <;> cases bv <;> simp [NatOp.result, boolTerm, String.reduceEq] at hbv <;> simp_all <;> omega
    exact ⟨"ble", .ble, na, nb, rfl, rfl, by decide, ha, hb, hbef, haf, by simp [natOpToExpr, hble, he]⟩

/-- Negative control: `nat-binop "pow"` refuses exponents `≥ 2^32`, even for base `0` or `1`. -/
theorem not_derivable_nat_pow_exp_overflow {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b : Nat} (hb : b ≥ 2 ^ 32) {e : TTerm} :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nat-binop" [.str "pow", .code (a : Int), .code (b : Int), e]) := by
  intro hd
  obtain ⟨s, op, na, nb, hs, hop, _, ha, hb', hbef, _, _⟩ := nat_binop_sound hS hΓ hd
  cases Term.str.inj hs; cases Option.some.inj hop
  cases code_nat_inj ha; cases code_nat_inj hb'
  have : refusedBefore maxNat .pow a b = true := by
    simp only [refusedBefore, Bool.or_eq_true, decide_eq_true_eq]; left; have : natCountMax = 4294967295 := rfl; omega
  rw [this] at hbef; cases hbef

/-- Negative control: `nat-binop "shiftLeft"` with `a ≠ 0` refuses shift counts `≥ 2^32`. -/
theorem not_derivable_nat_shl_exp_overflow {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b : Nat} (ha0 : a ≠ 0) (hb : b ≥ 2 ^ 32) {e : TTerm} :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nat-binop" [.str "shiftLeft", .code (a : Int), .code (b : Int), e]) := by
  intro hd
  obtain ⟨s, op, na, nb, hs, hop, _, ha, hb', hbef, _, _⟩ := nat_binop_sound hS hΓ hd
  cases Term.str.inj hs; cases Option.some.inj hop
  cases code_nat_inj ha; cases code_nat_inj hb'
  have : refusedBefore maxNat .shiftLeft a b = true := by
    simp only [refusedBefore, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨ha0, .inl (by have : natCountMax = 4294967295 := rfl; omega)⟩
  rw [this] at hbef; cases hbef

/-- Negative control: `nat-binop "add"` refuses outputs exceeding `maxNat` bytes. -/
theorem not_derivable_nat_add_size_overflow {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b : Nat} (hbig : natSizeBytes (a + b) > maxNat) {e : TTerm} :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nat-binop" [.str "add", .code (a : Int), .code (b : Int), e]) := by
  intro hd
  obtain ⟨s, op, na, nb, hs, hop, _, ha, hb', _, haf, _⟩ := nat_binop_sound hS hΓ hd
  cases Term.str.inj hs; cases Option.some.inj hop
  cases code_nat_inj ha; cases code_nat_inj hb'
  have : refusedAfter maxNat .add (a + b) = true := by
    simp [refusedAfter, show maxNat < natSizeBytes (a + b) by omega]
  change refusedAfter maxNat .add (a + b) = false at haf; rw [this] at haf; cases haf

theorem str_chars_to_list_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {cs e : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "str-chars-to-list" [cs, e])) :
    ∃ ls : List TTerm, cs = mkTList ls ∧ e = strCharsToListExpr ls := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "str-chars-to-list" [cs, e] =>
        ∃ ls, cs = mkTList ls ∧ e = strCharsToListExpr ls
    | _ => True
  have hall : M Γ (.app "str-chars-to-list" [cs, e]) :=
    sderivable_ind_ctx (M := M)
      (fun Γ' f j hm hΓ' => by
        cases j with
        | app h args =>
            by_cases hh : h = "str-chars-to-list"
            · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
            · simp [hh]
        | _ => trivial)
      (fun Γ' inst hr _ hhold hΓ' => by
        cases hcj : inst.concl with
        | app h args =>
            by_cases hh : h = "str-chars-to-list"
            · subst hh
              cases args with
              | cons cs rest =>
                  cases rest with
                  | cons e nil_ =>
                      cases nil_ with
                      | nil =>
                          cases hr with
                          | storeFact hs =>
                              dsimp only at hcj; rw [hcj] at hs
                              rcases hs with h | h
                              · exact (not_store_of_head hS (by decide) h).elim
                              · exact (not_natHostRel_of_head (by decide) h).elim
                          | inferRule hmem hi =>
                              have hf := inferInst_mem_filter
                                (only_in_part2 (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) hmem hi hcj)
                                hi hcj
                              replace hf := filter_mem_map_ruleAt [16, 17] (by decide) hf
                              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
                              dsimp only [ruleAt, lpRulesPart2] at hf
                              rcases hf with rfl | rfl
                              · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                                cases hcs; rw [hcj] at hce; replace hce := hce.symm
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact ⟨[], hce.1.symm, hce.2.symm⟩
                              · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                                cases hcs; rw [hcj] at hce; replace hce := hce.symm
                                obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                                rw [inv_prem_nil hnil] at hps1
                                have ih0 := hhold _ (hps1 ▸ List.mem_cons_self); dsimp only [PremHoldsCtx, M] at ih0; have ih := ih0 hΓ'
                                simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq,
                                  ↓reduceIte, Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                                obtain ⟨ls, hls, he⟩ := ih
                                exact ⟨hoSW τ 0 (.loc 2) :: ls,
                                  by rw [← hce.1, hls]; rfl,
                                  by rw [← hce.2, he]; rfl⟩
                      | cons _ _ => trivial
                  | nil => trivial
              | nil => trivial
            · simp [hh]
        | _ => trivial) hd
  exact hall hΓ

theorem str_to_expr_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {cs e : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "str-to-expr" [cs, e])) :
    ∃ ls : List TTerm, cs = mkTList ls ∧ e = strToExpr ls := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [18] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr; subst hr
  dsimp only [ruleAt, lpRulesPart2] at hi
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
  have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
  obtain ⟨ls, hls, hxs⟩ := str_chars_to_list_sound hS hΓ hpre
  exact ⟨ls, hce.1.symm.trans hls, by rw [← hce.2, hxs]; rfl⟩

/-! ## 5. Basic Non-Recursive Part 9 Helpers (`id-tm`, `eq-b`, Booleans, Options, Binders) -/

theorem id_tm_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "id-tm" [a, b])) :
    a = b := by
  obtain ⟨r, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [0] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr; subst hr
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  exact hce.1.symm.trans hce.2

theorem eq_b_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "eq-b" [a, b, r])) :
    (r = .app "tt" [] ∧ a = b) ∨ (r = .app "ff" [] ∧ a ≠ b) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [12, 13] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨hce.2.2.symm, hce.1.symm.trans hce.2.1⟩
  · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨hned, _⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hned
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨hce.2.2.symm, by change hoSWKey τ 0 (.vLocal 0) ≠ hoSWKey τ 0 (.vLocal 1) at hne; rw [← hce.1, ← hce.2.1]; exact hne⟩

theorem eq_b_tt {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "eq-b" [a, b, .app "tt" []])) :
    a = b := by
  rcases eq_b_sound hS hΓ hd with ⟨_, h⟩ | ⟨hf, _⟩
  · exact h
  · exact absurd (Term.app.inj hf).1 (by decide)

theorem eq_b_ff {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "eq-b" [a, b, .app "ff" []])) :
    a ≠ b := by
  rcases eq_b_sound hS hΓ hd with ⟨ht, _⟩ | ⟨_, h⟩
  · exact absurd (Term.app.inj ht).1 (by decide)
  · exact h

theorem bool_not_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-not" [a, b])) :
    ∃ bv : Bool, a = mkBool bv ∧ b = mkBool (!bv) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [6, 7] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first | exact ⟨true, hce.1.symm, hce.2.symm⟩ | exact ⟨false, hce.1.symm, hce.2.symm⟩

theorem bool_or_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b c : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-or" [a, b, c])) :
    (a = .app "tt" [] ∧ c = .app "tt" []) ∨ (a = .app "ff" [] ∧ c = b) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [8, 9] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨hce.1.symm, hce.2.2.symm⟩
    | exact .inr ⟨hce.1.symm, hce.2.2.symm.trans hce.2.1⟩

theorem bool_or_bool {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ba bb : Bool} {c : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-or" [mkBool ba, mkBool bb, c])) :
    c = mkBool (ba || bb) := by
  rcases bool_or_sound hS hΓ hd with ⟨ht, hc⟩ | ⟨hf, hc⟩
  · cases ba <;> simp [mkBool] at ht; exact hc
  · cases ba <;> simp [mkBool] at hf; exact hc

theorem bool_and_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b c : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-and" [a, b, c])) :
    (a = .app "tt" [] ∧ c = b) ∨ (a = .app "ff" [] ∧ c = .app "ff" []) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [10, 11] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨hce.1.symm, hce.2.2.symm.trans hce.2.1⟩
    | exact .inr ⟨hce.1.symm, hce.2.2.symm⟩

theorem bool_and_bool {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ba bb : Bool} {c : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "bool-and" [mkBool ba, mkBool bb, c])) :
    c = mkBool (ba && bb) := by
  rcases bool_and_sound hS hΓ hd with ⟨ht, hc⟩ | ⟨hf, hc⟩
  · cases ba <;> simp [mkBool] at ht; exact hc
  · cases ba <;> simp [mkBool] at hf; exact hc

theorem cons_if_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {b x xs r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "cons-if" [b, x, xs, r])) :
    (b = .app "tt" [] ∧ r = .app "cons" [x, xs]) ∨ (b = .app "ff" [] ∧ r = xs) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [14, 15] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨hce.1.symm, by rw [← hce.2.2.2, hce.2.1, hce.2.2.1]⟩
    | exact .inr ⟨hce.1.symm, hce.2.2.2.symm.trans hce.2.2.1⟩

theorem opt_if_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {b x o : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "opt-if" [b, x, o])) :
    (b = .app "tt" [] ∧ o = .app "some" [x]) ∨ (b = .app "ff" [] ∧ o = .app "none" []) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [16, 17] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨hce.1.symm, by rw [← hce.2.2, hce.2.1]⟩
    | exact .inr ⟨hce.1.symm, hce.2.2.symm⟩

theorem opt_is_some_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {o b : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "opt-is-some" [o, b])) :
    (∃ x, o = .app "some" [x] ∧ b = .app "tt" []) ∨ (o = .app "none" [] ∧ b = .app "ff" []) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [18, 19] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨_, hce.1.symm, hce.2.symm⟩
    | exact .inr ⟨hce.1.symm, hce.2.symm⟩

theorem opt_or_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {o d r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "opt-or" [o, d, r])) :
    (o = .app "some" [r]) ∨ (o = .app "none" [] ∧ r = d) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [20, 21] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl (by rw [← hce.1, hce.2.2])
    | exact .inr ⟨hce.1.symm, hce.2.2.symm.trans hce.2.1⟩

theorem mk_bind_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {m d b r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "mk-bind" [m, d, b, r])) :
    (m = .code 0 ∧ ∃ body, b = .lam body ∧ r = .app "Pi" [d, .lam body]) ∨
    (m = .code 1 ∧ ∃ body, b = .lam body ∧ r = .app "Lam" [d, .lam body]) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [4, 5] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨hce.1.symm, _, hce.2.2.1.symm, by rw [← hce.2.2.2, hce.2.1]⟩
    | exact .inr ⟨hce.1.symm, _, hce.2.2.1.symm, by rw [← hce.2.2.2, hce.2.1]⟩

theorem apply1_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {body v r : TTerm} (hne : ∀ args, body ≠ .app "@apply" args)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "apply1" [.lam body, v, r])) :
    r = openLam body v := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [1] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr; subst hr
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨hf, hv, hr⟩ := hce
  have hlam : τ (.vLocal 0) = some (.lam body) := by
    cases hτ : τ (.vLocal 0) with
    | none =>
        simp [hoKeyOf, hoSWApply, hτ] at hf
        exact (hne _ hf.symm).elim
    | some fn =>
        cases fn with
        | lam b0 =>
            have he := hoSW_eta_lam (τ := τ) (i := 0) hτ
            simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte] at he
            rw [he] at hf; cases Term.lam.inj hf; rfl
        | _ =>
            simp [hoKeyOf, hoSWApply, hτ, hoPeel] at hf
            exact (hne _ hf.symm).elim
  have hb := hoSW_beta1 (τ := τ) (i := 0) (u := .loc 1) hlam
  simp only [hoSW, hoSWAppFrom, hoSWList, ↓reduceIte] at hb
  rw [← hr, hb, hv]

theorem mk_arrow_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {dom cod pi : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "mk-arrow" [dom, cod, pi])) :
    ∃ body, pi = .app "Pi" [dom, .lam body] ∧ ∀ u, openLam body u = cod := by
  obtain ⟨rl, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [2] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr; subst hr
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨cl, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
  have hh : ∀ q ∈ inst.prems, PremHoldsCtx (SDerivable (LeanTheory maxNat store)) Γ q :=
    fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
      (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hh
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound L
  have hid := id_tm_sound hS hΓ (hL k hbk hkL)
  rw [hoSW_updLoc_ne (by omega)] at hid
  have hnotCod : k ∉ namesOf (hoSW τ 0 (.loc 1)) := solWf_not_mem_namesOf hwf (by decide) hbk
  have hlam : ∃ body, τ (.vLocal 2) = some (.lam body) := by
    cases hτ : τ (.vLocal 2) with
    | some fn =>
        cases fn with
        | lam body => exact ⟨body, rfl⟩
        | _ =>
            exfalso; apply hnotCod; rw [hid]
            simp [hoSW, hoSWAppFrom, hoSWList, hoKeyOf, hoSWApply, hoSWKey, hoPeel,
              updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_eq, hτ, hoLift,
              freshAtom, namesOf, namesOfList]
    | none =>
        exfalso; apply hnotCod; rw [hid]
        simp [hoSW, hoSWAppFrom, hoSWList, hoKeyOf, hoSWApply, hoSWKey,
          updLoc_vLocal_ne (by omega : 2 ≠ 0), updLoc_vLocal_eq, hτ, hoLift,
          freshAtom, namesOf, namesOfList]
  obtain ⟨body, hbody⟩ := hlam
  rw [hoSW_beta1_updLoc hbody (by omega)] at hid
  have hpiEq : hoSW τ 0 (.app "mk-arrow" [.loc 3, .loc 1, .app "Pi" [.loc 3, .lam (.app "@apply" [.loc 2, .bvar 0])]]) =
      .app "mk-arrow" [hoSW τ 0 (.loc 3), hoSW τ 0 (.loc 1), .app "Pi" [hoSW τ 0 (.loc 3), .lam body]] := by
    have he := hoSW_eta_lam hbody
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at he ⊢
    rw [he]
  rw [hpiEq] at hce
  simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨rfl, rfl, rfl⟩ := hce
  exact ⟨body, rfl, openLam_const_of_fresh_absent hnotCod hid.symm⟩

theorem mk_maj_pi_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {tTy mApp pi : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "mk-maj-pi" [tTy, mApp, pi])) :
    ∃ body, pi = .app "Pi" [tTy, .lam body] ∧ ∀ u, openLam body u = .app "App" [mApp, u] := by
  obtain ⟨rl, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [3] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr; subst hr
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨cl, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
  have hh : ∀ q ∈ inst.prems, PremHoldsCtx (SDerivable (LeanTheory maxNat store)) Γ q :=
    fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
      (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hh
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound L
  have hid := id_tm_sound hS hΓ (hL k hbk hkL)
  have hlhs : hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "App" [.loc 1, .loc 0]) =
      .app "App" [hoSW τ 0 (.loc 1), freshAtom k] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, hoSWKey, updLoc_vLocal_ne (by omega : 1 ≠ 0), updLoc_vLocal_eq, hoLift, beq_self_eq_true]
  rw [hlhs] at hid
  obtain ⟨body, hbody⟩ := lam_of_hoSW_apply_ne hid.symm (fun _ h => absurd (Term.app.inj h).1 (by decide))
  rw [updLoc_vLocal_ne (by omega)] at hbody
  rw [hoSW_beta1_updLoc hbody (by omega)] at hid
  have hnotM : k ∉ namesOf (hoSW τ 0 (.loc 1)) := solWf_not_mem_namesOf hwf (by decide) hbk
  have hnotB : k ∉ namesOf body := solWf_namesOf_lam hwf (by decide) hbody hbk
  have hopen : ∀ u, openLam body u = .app "App" [hoSW τ 0 (.loc 1), u] := by
    cases body with
    | bvar i => cases i <;> simp [openLam, hoSubst, hoBetaMap, freshAtom] at hid
    | app f args =>
        simp only [openLam, hoSubst, Term.app.injEq] at hid
        obtain ⟨hf, ha⟩ := hid; subst hf
        cases args with
        | nil => simp [hoSubstList] at ha
        | cons bf rest =>
            cases rest with
            | nil => simp [hoSubstList] at ha
            | cons ba tl =>
                cases tl with
                | cons _ _ => simp [hoSubstList] at ha
                | nil =>
                    simp only [hoSubstList, List.cons.injEq, and_true] at ha
                    simp only [namesOf, namesOfList, List.mem_append, not_or] at hnotB
                    have hbf := openLam_const_of_fresh_absent hnotM ha.1.symm
                    have hba := hoSubst_freshAtom_eq_freshAtom hnotB.2.1 ha.2.symm
                    subst hba
                    intro u
                    simp [openLam, hoSubst, hoSubstList, hoBetaMap]
                    exact hbf u
    | _ => simp [openLam, hoSubst] at hid
  have hpiEq : hoSW τ 0 (.app "mk-maj-pi" [.loc 3, .loc 1, .app "Pi" [.loc 3, .lam (.app "@apply" [.loc 2, .bvar 0])]]) =
      .app "mk-maj-pi" [hoSW τ 0 (.loc 3), hoSW τ 0 (.loc 1), .app "Pi" [hoSW τ 0 (.loc 3), .lam body]] := by
    have he := hoSW_eta_lam hbody
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at he ⊢
    rw [he]
  rw [hpiEq] at hce
  simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨rfl, rfl, rfl⟩ := hce
  exact ⟨body, rfl, hopen⟩

private theorem mask_app1_wild {wild : Nat → Bool} {τ : HOSolution} {f : String} {j : Nat}
    (hf : f ≠ "@apply") (hw : wild j = true) :
    hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j]) = .app f [.loc j] := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList, hoSWKey, hoMaskWilds, hw, hoTermOfKey]

private theorem mask_app2_wild {wild : Nat → Bool} {τ : HOSolution} {f : String} {j₁ j₂ : Nat}
    (hf : f ≠ "@apply") (hw1 : wild j₁ = true) (hw2 : wild j₂ = true) :
    hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j₁, .loc j₂]) = .app f [.loc j₁, .loc j₂] := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList, hoSWKey, hoMaskWilds, hw1, hw2, hoTermOfKey]

private theorem mask_app3_wild {wild : Nat → Bool} {τ : HOSolution} {f : String} {j₁ j₂ j₃ : Nat}
    (hf : f ≠ "@apply") (hw1 : wild j₁ = true) (hw2 : wild j₂ = true) (hw3 : wild j₃ = true) :
    hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j₁, .loc j₂, .loc j₃]) =
      .app f [.loc j₁, .loc j₂, .loc j₃] := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList, hoSWKey, hoMaskWilds, hw1, hw2, hw3, hoTermOfKey]

theorem is_expr_var_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {x : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-expr-var" [x])) :
    (∀ u, x ≠ .app "Sort" [u]) ∧
    (∀ c us, x ≠ .app "Const" [c, us]) ∧
    (∀ f a, x ≠ .app "App" [f, a]) ∧
    (∀ d b, x ≠ .app "Lam" [d, b]) ∧
    (∀ d b, x ≠ .app "Pi" [d, b]) ∧
    (∀ d v b, x ≠ .app "Let" [d, v, b]) ∧
    (∀ n, x ≠ .app "NatLit" [n]) ∧
    (∀ s, x ≠ .app "StrLit" [s]) ∧
    (∀ I i s, x ≠ .app "Proj" [I, i, s]) := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [22] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr; subst hr
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨cl, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
  obtain ⟨h1, p1⟩ := inv_prem_neq hpi
  obtain ⟨h2, p2⟩ := inv_prem_neq p1
  obtain ⟨h3, p3⟩ := inv_prem_neq p2
  obtain ⟨h4, p4⟩ := inv_prem_neq p3
  obtain ⟨h5, p5⟩ := inv_prem_neq p4
  obtain ⟨h6, p6⟩ := inv_prem_neq p5
  obtain ⟨h7, p7⟩ := inv_prem_neq p6
  obtain ⟨h8, p8⟩ := inv_prem_neq p7
  obtain ⟨h9, _⟩ := inv_prem_neq p8
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨v, _, hv, _, hnm, _, hnorm, htxt⟩ := inv_hoSW_loc hwf (by decide : 0 < 18)
  have hxEq : x = v := hce.symm.trans hv
  have hmask0 := (hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 22).isWild) (τ := τ) 0 (.loc 0) (by decide)).trans hv
  dsimp only [ruleAt, lpRulesPart9] at hmask0
  subst hxEq
  rw [hmask0, mask_app1_wild (by decide) (by decide)] at h1
  rw [hmask0, mask_app2_wild (by decide) (by decide) (by decide)] at h2
  rw [hmask0, mask_app2_wild (by decide) (by decide) (by decide)] at h3
  rw [hmask0, mask_app2_wild (by decide) (by decide) (by decide)] at h4
  rw [hmask0, mask_app2_wild (by decide) (by decide) (by decide)] at h5
  rw [hmask0, mask_app3_wild (by decide) (by decide) (by decide) (by decide)] at h6
  rw [hmask0, mask_app1_wild (by decide) (by decide)] at h7
  rw [hmask0, mask_app1_wild (by decide) (by decide)] at h8
  rw [hmask0, mask_app3_wild (by decide) (by decide) (by decide) (by decide)] at h9
  exact
    ⟨hoDiffers_ne_app1 h1 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app2 (by decide) h2 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app2 (by decide) h3 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app2 (by decide) h4 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app2 (by decide) h5 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app3 (by decide) (by decide) (by decide) h6 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app1 h7 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app1 h8 (by decide) (by decide) hnm hnorm htxt,
     hoDiffers_ne_app3 (by decide) (by decide) (by decide) h9 (by decide) (by decide) hnm hnorm htxt⟩

/-! ## 6. Pure Part 8a Tag & Eager-Identity Gate Soundness (`val-tag`, `is-id2`, `is-id1`) -/

theorem is_id1_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {v r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-id1" [v, r])) :
    (r = .app "tt" [] ∧ ∃ d, v = .app "Lam" [d, .lam (.bvar 0)]) ∨ r = .app "ff" [] := by
  obtain ⟨rl, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part8a (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [73, 74] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart8a] at hr
  rcases hr with rfl | rfl
  · obtain ⟨cl, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    have hh : ∀ q ∈ inst.prems, PremHoldsCtx (SDerivable (LeanTheory maxNat store)) Γ q :=
      fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
        (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hh
    obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound L
    have heqb := eq_b_sound hS hΓ (hL k hbk hkL)
    simp only [hoSW_updLoc_eq, hoSW_updLoc_ne (by omega : 2 ≠ 0)] at heqb
    rcases heqb with ⟨hrt, heq⟩ | ⟨hrf, _⟩
    · obtain ⟨body, hbody⟩ := lam_of_hoSW_apply_ne heq (fun _ h => absurd (Term.app.inj h).1 (by decide))
      rw [updLoc_vLocal_ne (by omega)] at hbody
      rw [hoSW_beta1_updLoc hbody (by omega)] at heq
      have hnotB := solWf_namesOf_lam hwf (by decide) hbody hbk
      have hb0 := hoSubst_freshAtom_eq_freshAtom hnotB heq
      subst hb0
      have hcEq : hoSW τ 0 (.app "is-id1" [.app "Lam" [.loc 3, .lam (.app "@apply" [.loc 1, .bvar 0])], .loc 2]) =
          .app "is-id1" [.app "Lam" [hoSW τ 0 (.loc 3), .lam (.bvar 0)], hoSW τ 0 (.loc 2)] := by
        have he := hoSW_eta_lam hbody
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at he ⊢
        rw [he]
      rw [hcEq] at hce
      simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact .inl ⟨hce.2.symm.trans hrt, hoSW τ 0 (.loc 3), hce.1.symm⟩
    · simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact .inr (hce.2.symm.trans hrf)
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr hce.2.symm

/-- Unconditional soundness of the `eagerReduce` 2-argument identity check:
    `is-id2 val tt` forces `val = Lam d₁ (lam (Lam d₂ (lam (.bvar 0))))`. -/
theorem is_id2_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {v r : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-id2" [v, r])) :
    (r = .app "tt" [] ∧ ∃ d₁ d₂, v = .app "Lam" [d₁, .lam (.app "Lam" [d₂, .lam (.bvar 0)])]) ∨
    r = .app "ff" [] := by
  obtain ⟨rl, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part8a (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [71, 72] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart8a] at hr
  rcases hr with rfl | rfl
  · obtain ⟨cl, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    have hh : ∀ q ∈ inst.prems, PremHoldsCtx (SDerivable (LeanTheory maxNat store)) Γ q :=
      fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
        (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hh
    obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound L
    have hid1 := is_id1_sound hS hΓ (hL k hbk hkL)
    simp only [hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hid1
    rcases hid1 with ⟨hrt, d2, heq⟩ | hrf
    · obtain ⟨body1, hbody1⟩ := lam_of_hoSW_apply_ne heq (fun _ h => absurd (Term.app.inj h).1 (by decide))
      rw [updLoc_vLocal_ne (by omega)] at hbody1
      rw [hoSW_beta1_updLoc hbody1 (by omega)] at heq
      obtain ⟨d2', hb1⟩ := openLam_eq_lam_bvar0 heq
      subst hb1
      have hcEq : hoSW τ 0 (.app "is-id2" [.app "Lam" [.loc 3, .lam (.app "@apply" [.loc 1, .bvar 0])], .loc 2]) =
          .app "is-id2" [.app "Lam" [hoSW τ 0 (.loc 3), .lam (.app "Lam" [d2', .lam (.bvar 0)])], hoSW τ 0 (.loc 2)] := by
        have he := hoSW_eta_lam hbody1
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at he ⊢
        rw [he]
      rw [hcEq] at hce
      simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact .inl ⟨hce.2.symm.trans hrt, hoSW τ 0 (.loc 3), d2', hce.1.symm⟩
    · simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
      exact .inr (hce.2.symm.trans hrf)
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr hce.2.symm

theorem is_id2_if_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {sl v r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "is-id2-if" [sl, v, r])) :
    (r = .app "tt" [] ∧ sl = .app "tt" [] ∧
      ∃ d₁ d₂, v = .app "Lam" [d₁, .lam (.app "Lam" [d₂, .lam (.bvar 0)])]) ∨
    r = .app "ff" [] := by
  obtain ⟨rl, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part8a (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [69, 70] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart8a] at hr
  rcases hr with rfl | rfl
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr hce.2.2.symm
  · obtain ⟨cl, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hpre := sprem_req_inv (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
    rcases is_id2_sound hS hΓ hpre with ⟨ht, d1, d2, hv⟩ | hf
    · exact .inl ⟨hce.2.2.symm.trans ht, hce.1.symm, d1, d2, hce.2.1.symm.trans hv⟩
    · exact .inr (hce.2.2.symm.trans hf)

/-- Negative control: `def eagerReduce (a b : Prop) : Prop := ∀ P : Prop, P` is refused
    by `is-id2 _ tt`. -/
theorem negative_control_eagerReduce_false_body_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    let prop := Term.app "Sort" [.app "l-zero" []]
    let falseTy := Term.app "Pi" [prop, .lam (.bvar 0)]
    let badBody := Term.app "Lam" [prop, .lam (.app "Lam" [prop, .lam falseTy])]
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "is-id2" [badBody, .app "tt" []]) := by
  intro prop falseTy badBody hd
  rcases is_id2_sound hS hΓ hd with ⟨_, _, _, heq⟩ | hf
  · dsimp only [badBody, falseTy, prop] at heq; cases heq
  · exact absurd (Term.app.inj hf).1 (by decide)

theorem val_tag_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e k : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "val-tag" [e, k])) :
    (k = .code 1 ∧ ∃ u, e = .app "Sort" [u]) ∨
    (k = .code 2 ∧ ∃ n, e = .app "NatLit" [n]) ∨
    (k = .code 3 ∧ ∃ s, e = .app "StrLit" [s]) ∨
    (k = .code 4 ∧ ∃ d b, e = .app "Lam" [d, b]) ∨
    (k = .code 5 ∧ ∃ d b, e = .app "Pi" [d, b]) ∨
    k = .code 0 := by
  obtain ⟨rl, hr, inst, hi, hceq, _⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part8a (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [4, 5, 6, 7, 8, 9] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart8a] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
    | exact .inl ⟨hce.2.symm, _, hce.1.symm⟩
    | exact .inr (.inl ⟨hce.2.symm, _, hce.1.symm⟩)
    | exact .inr (.inr (.inl ⟨hce.2.symm, _, hce.1.symm⟩))
    | exact .inr (.inr (.inr (.inl ⟨hce.2.symm, _, _, hce.1.symm⟩)))
    | exact .inr (.inr (.inr (.inr (.inl ⟨hce.2.symm, _, _, hce.1.symm⟩))))
    | exact .inr (.inr (.inr (.inr (.inr hce.2.symm))))

/-! ## 7. `lam-is-const` Unconditional Soundness (`lic/c`, `lic/d`) -/

theorem lam_is_const_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {fn res : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lam-is-const" [fn, res])) :
    (∃ body c, fn = .lam body ∧ res = .app "some" [c] ∧ ∀ u, openLam body u = c) ∨
    res = .app "none" [] := by
  obtain ⟨rl, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ (by decide) (by decide) (by decide)
    (fun _ hm _ hi hc => only_in_part9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hm hi hc) hd
  replace hr := filter_mem_map_ruleAt [23, 24] (by decide) hr
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  dsimp only [ruleAt, lpRulesPart9] at hr
  rcases hr with rfl | rfl
  · obtain ⟨cl, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    have hh : ∀ q ∈ inst.prems, PremHoldsCtx (SDerivable (LeanTheory maxNat store)) Γ q :=
      fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
        (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)
    generalize hps : inst.prems = ps0 at hpi hh
    cases hpi with
    | cons hfr1 hnil0 =>
        cases hnil0
        cases hfr1 with
        | @fresh _ _ _ _ cnt1 ch1 op1 =>
            obtain ⟨L1, hL1⟩ := freshBlock_holdsCtx (fun q hq => hh q (List.mem_append_left _ hq))
            obtain ⟨k₁, hbk1, hk1L⟩ := exists_fresh_above bound L1
            have hop1 := op1 k₁ hbk1
            have hh1 : ∀ q ∈ List.ofFn (ch1 k₁), PremHoldsCtx (SDerivable (LeanTheory maxNat store)) Γ q := by
              intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hL1 k₁ hk1L i
            obtain ⟨⟨L2, hL2⟩, _⟩ := inv_prem_fresh_atom2 hop1 hh1
            obtain ⟨k₂, hbk2, hk2L⟩ := exists_fresh_above (k₁ + 1) L2
            have ⟨heqbD, hidD⟩ := hL2 k₂ hbk2 hk2L
            have heq := eq_b_tt hS hΓ heqbD
            have hid := id_tm_sound hS hΓ hidD
            have hne12 : k₁ ≠ k₂ := by omega
            have hlam : ∃ body, τ (.vLocal 2) = some (.lam body) := by
              cases hτ : τ (.vLocal 2) with
              | none =>
                  simp [hoSW, hoSWAppFrom, hoSWList, hoKeyOf, hoSWApply, hoSWKey,
                    updLoc_vLocal_ne (by omega : 2 ≠ 1), updLoc_vLocal_ne (by omega : 2 ≠ 0),
                    updLoc_vLocal_ne (by omega : 0 ≠ 1), updLoc_vLocal_eq, hτ, hoLift, freshAtom] at heq
                  exact (hne12 heq).elim
              | some v =>
                  cases v with
                  | lam body => exact ⟨body, rfl⟩
                  | _ =>
                      simp [hoSW, hoSWAppFrom, hoSWList, hoKeyOf, hoSWApply, hoSWKey, hoPeel,
                        updLoc_vLocal_ne (by omega : 2 ≠ 1), updLoc_vLocal_ne (by omega : 2 ≠ 0),
                        updLoc_vLocal_ne (by omega : 0 ≠ 1), updLoc_vLocal_eq, hτ, hoLift, freshAtom] at heq
                      exact (hne12 heq).elim
            obtain ⟨body, hbody⟩ := hlam
            have ht2 : updLoc (updLoc τ 0 (freshAtom k₁)) 1 (freshAtom k₂) (.vLocal 2) = some (.lam body) := by
              rw [updLoc_vLocal_ne (by omega), updLoc_vLocal_ne (by omega), hbody]
            rw [hoSW_beta1 ht2, hoSW_beta1 ht2] at heq
            rw [hoSW_beta1 ht2] at hid
            rw [hoSW_updLoc_ne (by omega : 0 ≠ 1), hoSW_updLoc_eq, hoSW_updLoc_eq] at heq
            rw [hoSW_updLoc_ne (by omega : 0 ≠ 1), hoSW_updLoc_eq,
                hoSW_updLoc_ne (by omega : 3 ≠ 1), hoSW_updLoc_ne (by omega : 3 ≠ 0)] at hid
            have hk1B := solWf_namesOf_lam hwf (by decide) hbody hbk1
            have hk2B := solWf_namesOf_lam hwf (by decide) hbody (show bound ≤ k₂ by omega)
            have hconst : ∀ u, openLam body u = hoSW τ 0 (.loc 3) := fun u =>
              (hoSubst_two_freshAtoms_eq hne12 hk1B hk2B heq u).trans hid
            have hcEq : hoSW τ 0 (.app "lam-is-const" [.lam (.app "@apply" [.loc 2, .bvar 0]), .app "some" [.loc 3]]) =
                .app "lam-is-const" [.lam body, .app "some" [hoSW τ 0 (.loc 3)]] := by
              have he := hoSW_eta_lam hbody
              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at he ⊢
              rw [he]
            rw [hcEq] at hce
            simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
            exact .inl ⟨body, hoSW τ 0 (.loc 3), hce.1.symm, hce.2.symm, hconst⟩
  · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce; replace hce := hce.symm
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr hce.2.symm

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct
