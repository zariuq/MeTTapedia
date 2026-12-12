module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct

/-!
# Remaining Part 9 Pure Helper Soundness for `LeanKernel.tcalc`

Extends `LeanKernelStruct` (keeping that sealed `.olean` untouched) with specification-independent
soundness theorems for Part 9 pure list, spine, association, name, and `_nested.*`-auxiliary guard
rules (`lpRulesPart9` indices `55..130`):

* **Spines (`4` rules):** `e-spine` (`sp/app`, `sp/end` — proving `∀ f a, hd ≠ .app "App" [f, a]`
  via `hoDiffers_ne_app2`), `e-mk-apps` (`mka/nil`, `mka/cons`).
* **Membership, uniqueness & lookup (`12` rules):** `nm-in`, `all-in`, `nm-distinct` + `nmd-c`
  (exact `List.Nodup` characterization!), `assoc-get`.
* **List arithmetic & slicing (`18` rules):** `list-len`, `same-len`, `list-nth`, `list-drop`,
  `list-take` + `ltake-c`, `list-app`, `list-rev`, `find-rr`.
* **Level-param & name algebra (`10` rules):** `map-lvl-param`, `nm-prepend`,
  `nm-replace-prefix-strict` (strict prefix obligation: refuses non-prefixed names!).
* **Nested-auxiliary `_nested.*` guard (`7` rules):** `nm-is-nested-aux`, `nms-not-nested`
  (exact characterization of the root component `"_nested"`).
* **Negative controls:** `nm-distinct` refuses duplicates; `nm-replace-prefix-strict`
  refuses non-prefixed constructor names; `nm-is-nested-aux` classifies `_nested.Foo` as `tt` and
  `Foo._nested` as `ff`.

The remaining Part 9 rules (`tm-any` modes `0..4`, `inst-pabs`, `forall-arity`,
`tm-no-nested-const`, `rrs-no-nested-const`, `recs-no-nested-const`, `list-peek`, `split-item`,
and `wrap-*`) are proved in `LeanKernelFold`.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct

/-! ## 1. Reusable Part 9 Inversion & Pure Model Functions -/

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

/-- Shared one-step inversion specialized to `lpRulesPart9` at exact rule indices `ks`. -/
theorem inv_part9 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h3 : noInferHeadIn [head] lpRulesPart3 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart9 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart9), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part9 h2 h3 h4 h5 h6 h7 h8a h8c hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

/-- Shared `sderivable_ind_ctx` rule-case extraction specialized to `lpRulesPart9`. -/
theorem step_part9 {maxNat store} (hS : StoreHeadsOnly store)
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
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart9 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart9),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part9 h2 h3 h4 h5 h6 h7 h8a h8c hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

/-- Left-nested `App` spine builder on `TTerm`. -/
def mkTApps : TTerm → List TTerm → TTerm
  | f, [] => f
  | f, a :: as => mkTApps (.app "App" [f, a]) as

/-- Exact `KName` prefix prepend (`nmPrepend p n` replaces the root `.anonymous` of `n` by `p`). -/
def nmPrepend (p : KName) : KName → KName
  | .anonymous => p
  | .str a s => .str (nmPrepend p a) s
  | .num a k => .num (nmPrepend p a) k

/-- Strict prefix replacement on `KName`: returns `some` iff `old` is a prefix of `x`. -/
def nmReplacePrefixStrict (old new : KName) : KName → Option KName
  | .anonymous => if KName.anonymous = old then some new else none
  | .str a s =>
      if KName.str a s = old then some new
      else (nmReplacePrefixStrict old new a).map fun a' => .str a' s
  | .num a k =>
      if KName.num a k = old then some new
      else (nmReplacePrefixStrict old new a).map fun a' => .num a' k

theorem nmReplacePrefixStrict_self (o n : KName) : nmReplacePrefixStrict o n o = some n := by
  cases o <;> simp [nmReplacePrefixStrict]

/-- True iff the root (outermost) component of a hierarchical `KName` is `"_nested"`. -/
def isNestedAuxName : KName → Bool
  | .anonymous => false
  | .str .anonymous s => s == "_nested"
  | .str pre _ => isNestedAuxName pre
  | .num pre _ => isNestedAuxName pre

theorem isNestedAuxName_root_nested : isNestedAuxName (.str .anonymous "_nested") = true := rfl
theorem isNestedAuxName_child_nested (s : String) :
    isNestedAuxName (.str (.str .anonymous "_nested") s) = true := rfl
theorem isNestedAuxName_inner_not_root :
    isNestedAuxName (.str (.str .anonymous "Foo") "_nested") = false := rfl

/-- Decode an association list of `pair k v` `TTerm`s. -/
def toPairList? : TTerm → Option (List (TTerm × TTerm))
  | .app "nil" [] => some []
  | .app "cons" [.app "pair" [k, v], rest] => (toPairList? rest).map ((k, v) :: ·)
  | _ => none

/-- Decode a list of `rec-rule c nf rhs` `TTerm`s. -/
def toRecRuleList? : TTerm → Option (List (TTerm × TTerm × TTerm))
  | .app "nil" [] => some []
  | .app "cons" [.app "rec-rule" [c, nf, rhs], rest] =>
      (toRecRuleList? rest).map ((c, nf, rhs) :: ·)
  | _ => none

/-- Term-level predicate stating no `Const c _` or `Proj I _ _` subterm has `isNestedAuxName = true`.
    Checks under binders via all fresh-atom openings (`openLam`). -/
inductive NoNestedConst : TTerm → Prop where
  | sort {u} : NoNestedConst (.app "Sort" [u])
  | nat {n} : NoNestedConst (.app "NatLit" [n])
  | str {s} : NoNestedConst (.app "StrLit" [s])
  | var {x} :
      (∀ u, x ≠ .app "Sort" [u]) →
      (∀ c us, x ≠ .app "Const" [c, us]) →
      (∀ f a, x ≠ .app "App" [f, a]) →
      (∀ d b, x ≠ .app "Lam" [d, b]) →
      (∀ d b, x ≠ .app "Pi" [d, b]) →
      (∀ d v b, x ≠ .app "Let" [d, v, b]) →
      (∀ n, x ≠ .app "NatLit" [n]) →
      (∀ s, x ≠ .app "StrLit" [s]) →
      (∀ I i s, x ≠ .app "Proj" [I, i, s]) →
      NoNestedConst x
  | const {c kc us} : toKName? c = some kc → isNestedAuxName kc = false →
      NoNestedConst (.app "Const" [c, us])
  | app {f a} : NoNestedConst f → NoNestedConst a → NoNestedConst (.app "App" [f, a])
  | lam {d b} {L : List Nat} : NoNestedConst d →
      (∀ k, k ∉ L → NoNestedConst (openLam b (freshAtom k))) →
      NoNestedConst (.app "Lam" [d, .lam b])
  | pi {d b} {L : List Nat} : NoNestedConst d →
      (∀ k, k ∉ L → NoNestedConst (openLam b (freshAtom k))) →
      NoNestedConst (.app "Pi" [d, .lam b])
  | letE {d v b} {L : List Nat} : NoNestedConst d → NoNestedConst v →
      (∀ k, k ∉ L → NoNestedConst (openLam b (freshAtom k))) →
      NoNestedConst (.app "Let" [d, v, .lam b])
  | proj {I kI i s} : toKName? I = some kI → isNestedAuxName kI = false →
      NoNestedConst s → NoNestedConst (.app "Proj" [I, i, s])

/-! ## 2. Spine Decomposition & Rebuilding (`e-spine`, `e-mk-apps`) -/

private theorem mask_app2_w {wild : Nat → Bool} {τ : HOSolution} {f : String} {j₁ j₂ : Nat}
    (hf : f ≠ "@apply") (hw1 : wild j₁ = true) (hw2 : wild j₂ = true) :
    hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j₁, .loc j₂]) = .app f [.loc j₁, .loc j₂] := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList, hoSWKey, hoMaskWilds, hw1, hw2, hoTermOfKey]

/-- Soundness of `e-spine` (`sp/app`, `sp/end`): reconstructs `mkTApps e accL = mkTApps hd asL`
    and proves `hd` is NOT an `App` via `RuleFileReader.hoDiffers_ne_app2`. -/
theorem e_spine_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e acc hdT asT : TTerm} {accL : List TTerm}
    (hacc : toTList? acc = some accL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "e-spine" [e, acc, hdT, asT])) :
    ∃ asL : List TTerm, toTList? asT = some asL ∧
      mkTApps hdT asL = mkTApps e accL ∧
      ∀ f a, hdT ≠ .app "App" [f, a] := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "e-spine" [e, acc, hdT, asT] =>
        ∀ accL, toTList? acc = some accL →
          ∃ asL : List TTerm, toTList? asT = some asL ∧
            mkTApps hdT asL = mkTApps e accL ∧
            ∀ f a, hdT ≠ .app "App" [f, a]
    | _ => True
  have hall : M Γ (.app "e-spine" [e, acc, hdT, asT]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "e-spine"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "e-spine"
          · subst hh
            cases args with
            | cons e r1 =>
                cases r1 with
                | cons acc r2 =>
                    cases r2 with
                    | cons hdT r3 =>
                        cases r3 with
                        | cons asT nil_ =>
                            cases nil_ with
                            | nil =>
                                intro accL haccL
                                obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [55, 56]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart9] at hrM
                                rcases hrM with rfl | rfl
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                                  have hcons : toTList? (.app "cons" [hoSWKey τ 0 (.vLocal 1), hoSWKey τ 0 (.vLocal 2)]) =
                                      some (hoSWKey τ 0 (.vLocal 1) :: accL) := by
                                    simp [toTList?, ← hce.2.1, haccL]
                                  obtain ⟨asL, hasL, hmk, hne⟩ := ih hΓ' _ hcons
                                  exact ⟨asL, by rw [hce.2.2.2]; exact hasL,
                                    by rw [hce.2.2.1, hce.1]; exact hmk,
                                    by rw [hce.2.2.1]; exact hne⟩
                                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨hnd, _⟩ := inv_prem_neq hpi
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  obtain ⟨v, _, hv, _, hnm, _, hnorm, htxt⟩ := inv_hoSW_loc hwf (by decide : 0 < 4)
                                  have hmask := (hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 56).isWild)
                                    (τ := τ) 0 (.loc 0) (by decide)).trans hv
                                  dsimp only [ruleAt, lpRulesPart9] at hmask
                                  rw [hmask, mask_app2_w (by decide) (by decide) (by decide)] at hnd
                                  have hev : e = v := hce.1.trans hv
                                  have hdv : hdT = v := hce.2.2.1.trans hv
                                  refine ⟨accL, by rw [hce.2.2.2, ← hce.2.1]; exact haccL,
                                    by rw [hev, hdv], fun f a => ?_⟩
                                  rw [hdv]
                                  exact hoDiffers_ne_app2 (by decide) hnd (by decide) (by decide) hnm hnorm htxt f a
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ accL hacc

/-- Soundness of `e-mk-apps` (`mka/nil`, `mka/cons`). -/
theorem e_mk_apps_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {f asT r : TTerm} {asL : List TTerm}
    (has : toTList? asT = some asL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "e-mk-apps" [f, asT, r])) :
    r = mkTApps f asL := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "e-mk-apps" [f, asT, r] => ∀ asL, toTList? asT = some asL → r = mkTApps f asL
    | _ => True
  have hall : M Γ (.app "e-mk-apps" [f, asT, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "e-mk-apps"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "e-mk-apps"
          · subst hh
            cases args with
            | cons f r1 =>
                cases r1 with
                | cons asT r2 =>
                    cases r2 with
                    | cons r nil_ =>
                        cases nil_ with
                        | nil =>
                            intro asL hasL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [57, 58]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hasL; simp [toTList?] at hasL; subst hasL
                              exact hce.2.2.trans hce.1.symm
                            · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.2.1] at hasL; simp only [toTList?, Option.map_eq_some_iff] at hasL
                              obtain ⟨tl, htl, rfl⟩ := hasL
                              rw [hce.2.2, hce.1]; exact ih hΓ' tl htl
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ asL has

/-! ## 3. Membership, Uniqueness (`List.Nodup`) & Association Lookup -/

/-- Exact soundness of `nm-in` (`nmin/nil`, `nmin/hit`, `nmin/miss`). -/
theorem nm_in_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {x xs b : TTerm} {xsL : List TTerm} (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-in" [x, xs, b])) :
    (b = .app "tt" [] ∧ x ∈ xsL) ∨ (b = .app "ff" [] ∧ x ∉ xsL) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nm-in" [x, xs, b] =>
        ∀ xsL, toTList? xs = some xsL →
          (b = .app "tt" [] ∧ x ∈ xsL) ∨ (b = .app "ff" [] ∧ x ∉ xsL)
    | _ => True
  have hall : M Γ (.app "nm-in" [x, xs, b]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "nm-in"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nm-in"
          · subst hh
            cases args with
            | cons x r1 =>
                cases r1 with
                | cons xs r2 =>
                    cases r2 with
                    | cons b nil_ =>
                        cases nil_ with
                        | nil =>
                            intro xsL hxsL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [59, 60, 61]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                              exact .inr ⟨hce.2.2, List.not_mem_nil⟩
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                              obtain ⟨tl, _, rfl⟩ := hxsL
                              exact .inl ⟨hce.2.2, by rw [hce.1]; exact List.mem_cons_self⟩
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                              rw [inv_prem_nil hnil] at hps1
                              have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hneq
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.2.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                              obtain ⟨tl, htl, rfl⟩ := hxsL
                              rcases ih hΓ' tl htl with ⟨ht, hmem⟩ | ⟨hf, hnot⟩
                              · exact .inl ⟨hce.2.2.trans ht, by rw [hce.1]; exact List.mem_cons_of_mem _ hmem⟩
                              · refine .inr ⟨hce.2.2.trans hf, fun hm => ?_⟩
                                rw [hce.1] at hm
                                rcases List.mem_cons.mp hm with hxy | htlM
                                · exact hne hxy
                                · exact hnot htlM
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL hxs

/-- Exact soundness of `all-in` (`ain/nil`, `ain/cons`). -/
theorem all_in_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs ys b : TTerm} {xsL ysL : List TTerm}
    (hxs : toTList? xs = some xsL) (hys : toTList? ys = some ysL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "all-in" [xs, ys, b])) :
    (b = .app "tt" [] ∧ ∀ x ∈ xsL, x ∈ ysL) ∨
    (b = .app "ff" [] ∧ ∃ x ∈ xsL, x ∉ ysL) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "all-in" [xs, ys, b] =>
        ∀ xsL ysL, toTList? xs = some xsL → toTList? ys = some ysL →
          (b = .app "tt" [] ∧ ∀ x ∈ xsL, x ∈ ysL) ∨
          (b = .app "ff" [] ∧ ∃ x ∈ xsL, x ∉ ysL)
    | _ => True
  have hall : M Γ (.app "all-in" [xs, ys, b]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "all-in"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "all-in"
          · subst hh
            cases args with
            | cons xs r1 =>
                cases r1 with
                | cons ys r2 =>
                    cases r2 with
                    | cons b nil_ =>
                        cases nil_ with
                        | nil =>
                            intro xsL ysL hxsL hysL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [62, 63]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                              exact .inl ⟨hce.2.2, fun _ h => nomatch h⟩
                            · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                              obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                              obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                              rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                              have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                              have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                              have hand := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ List.mem_cons_self)))
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih hand
                              rw [hce.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                              obtain ⟨tl, htl, rfl⟩ := hxsL
                              have hys' : toTList? (hoSWKey τ 0 (.vLocal 1)) = some ysL := by rw [← hce.2.1]; exact hysL
                              rcases nm_in_sound hS hΓ' hys' hin with ⟨hat, hmem⟩ | ⟨haf, hnot⟩
                              · rcases ih hΓ' tl ysL htl hys' with ⟨hbt, hall'⟩ | ⟨hbf, x, hx, hxnot⟩
                                · rw [hat, hbt] at hand
                                  have er := bool_and_bool hS hΓ' (ba := true) (bb := true) hand
                                  refine .inl ⟨hce.2.2.trans er, fun z hz => ?_⟩
                                  rcases List.mem_cons.mp hz with rfl | hzt
                                  · exact hmem
                                  · exact hall' z hzt
                                · rw [hat, hbf] at hand
                                  have er := bool_and_bool hS hΓ' (ba := true) (bb := false) hand
                                  exact .inr ⟨hce.2.2.trans er, x, List.mem_cons_of_mem _ hx, hxnot⟩
                              · rcases bool_and_sound hS hΓ' hand with ⟨h1, _⟩ | ⟨_, h2⟩
                                · rw [haf] at h1; exact absurd (Term.app.inj h1).1 (by decide)
                                · exact .inr ⟨hce.2.2.trans h2, _, List.mem_cons_self, hnot⟩
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL ysL hxs hys

/-- Exact `List.Nodup` soundness of `nm-distinct` + `nmd-c` (`4` rules `64..67`). -/
theorem nm_distinct_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs r : TTerm} {xsL : List TTerm} (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-distinct" [xs, r])) :
    (r = .app "tt" [] ∧ xsL.Nodup) ∨ (r = .app "ff" [] ∧ ¬ xsL.Nodup) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nm-distinct" [xs, r] =>
        ∀ xsL, toTList? xs = some xsL →
          (r = .app "tt" [] ∧ xsL.Nodup) ∨ (r = .app "ff" [] ∧ ¬ xsL.Nodup)
    | .app "nmd-c" [b, xs, r] =>
        ∀ xsL, toTList? xs = some xsL →
          (b = .app "tt" [] ∧ r = .app "ff" []) ∨
          (b = .app "ff" [] ∧ ((r = .app "tt" [] ∧ xsL.Nodup) ∨ (r = .app "ff" [] ∧ ¬ xsL.Nodup)))
    | _ => True
  have hall : M Γ (.app "nm-distinct" [xs, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases h1 : h = "nm-distinct"
          · subst h1; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · by_cases h2 : h = "nmd-c"
            · subst h2; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
            · simp [h1, h2]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases h1 : h = "nm-distinct"
          · subst h1
            cases args with
            | cons xs r1 =>
                cases r1 with
                | cons r nil_ =>
                    cases nil_ with
                    | nil =>
                        intro xsL hxsL
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [64, 65]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                          exact .inl ⟨hce.2, List.nodup_nil⟩
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                          rw [hce.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                          obtain ⟨tl, htl, rfl⟩ := hxsL
                          rcases nm_in_sound hS hΓ' htl hin with ⟨hbt, hmem⟩ | ⟨hbf, hnot⟩
                          · rcases ih hΓ' tl htl with ⟨_, hrf⟩ | ⟨hbf', _⟩
                            · exact .inr ⟨hce.2.trans hrf, fun hnd => (List.nodup_cons.mp hnd).1 hmem⟩
                            · rw [hbt] at hbf'; exact absurd (Term.app.inj hbf').1 (by decide)
                          · rcases ih hΓ' tl htl with ⟨hbt', _⟩ | ⟨_, hres⟩
                            · rw [hbf] at hbt'; exact absurd (Term.app.inj hbt').1 (by decide)
                            · rcases hres with ⟨hrt, hnd⟩ | ⟨hrf, hnnd⟩
                              · exact .inl ⟨hce.2.trans hrt, List.nodup_cons.mpr ⟨hnot, hnd⟩⟩
                              · exact .inr ⟨hce.2.trans hrf, fun hnd => hnnd (List.nodup_cons.mp hnd).2⟩
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · by_cases h2 : h = "nmd-c"
            · subst h2
              cases args with
              | cons b r1 =>
                  cases r1 with
                  | cons xs r2 =>
                      cases r2 with
                      | cons r nil_ =>
                          cases nil_ with
                          | nil =>
                              intro xsL hxsL
                              obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                (by decide) (by decide) (ks := [66, 67]) (by decide)
                              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                              dsimp only [ruleAt, lpRulesPart9] at hrM
                              rcases hrM with rfl | rfl
                              · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact .inl ⟨hce.1, hce.2.2⟩
                              · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                                have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                dsimp only [PremHoldsCtx, M] at ih
                                simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                                have hxs' : toTList? (hoSWKey τ 0 (.vLocal 0)) = some xsL := by rw [← hce.2.1]; exact hxsL
                                exact .inr ⟨hce.1, by rw [hce.2.2]; exact ih hΓ' xsL hxs'⟩
                          | cons _ _ => trivial
                      | nil => trivial
                  | nil => trivial
              | nil => trivial
            · simp [h1, h2]
      | _ => trivial) hd
  exact hall hΓ xsL hxs

theorem nm_distinct_tt {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs : TTerm} {xsL : List TTerm} (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-distinct" [xs, .app "tt" []])) :
    xsL.Nodup := by
  rcases nm_distinct_sound hS hΓ hxs hd with ⟨_, h⟩ | ⟨hf, _⟩
  · exact h
  · exact absurd (Term.app.inj hf).1 (by decide)

/-- Soundness of `assoc-get` (`aget/nil`, `aget/hit`, `aget/miss`). -/
theorem assoc_get_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {k xs o : TTerm} {psL : List (TTerm × TTerm)} (hps : toPairList? xs = some psL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "assoc-get" [k, xs, o])) :
    (∃ v, o = .app "some" [v] ∧ (k, v) ∈ psL) ∨
    (o = .app "none" [] ∧ ∀ v, (k, v) ∉ psL) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "assoc-get" [k, xs, o] =>
        ∀ psL, toPairList? xs = some psL →
          (∃ v, o = .app "some" [v] ∧ (k, v) ∈ psL) ∨
          (o = .app "none" [] ∧ ∀ v, (k, v) ∉ psL)
    | _ => True
  have hall : M Γ (.app "assoc-get" [k, xs, o]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "assoc-get"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "assoc-get"
          · subst hh
            cases args with
            | cons k r1 =>
                cases r1 with
                | cons xs r2 =>
                    cases r2 with
                    | cons o nil_ =>
                        cases nil_ with
                        | nil =>
                            intro psL hpsL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [68, 69, 70]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hpsL; simp [toPairList?] at hpsL; subst hpsL
                              exact .inr ⟨hce.2.2, fun _ h => nomatch h⟩
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hpsL; simp only [toPairList?, Option.map_eq_some_iff] at hpsL
                              obtain ⟨tl, _, rfl⟩ := hpsL
                              exact .inl ⟨_, hce.2.2, by rw [hce.1]; exact List.mem_cons_self⟩
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                              rw [inv_prem_nil hnil] at hps1
                              have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hneq
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.2.1] at hpsL; simp only [toPairList?, Option.map_eq_some_iff] at hpsL
                              obtain ⟨tl, htl, rfl⟩ := hpsL
                              rcases ih hΓ' tl htl with ⟨v, ho, hmem⟩ | ⟨ho, hnot⟩
                              · exact .inl ⟨v, hce.2.2.trans ho, by rw [hce.1]; exact List.mem_cons_of_mem _ hmem⟩
                              · refine .inr ⟨hce.2.2.trans ho, fun v hm => ?_⟩
                                rw [hce.1] at hm
                                rcases List.mem_cons.mp hm with heq | htlM
                                · exact hne (Prod.mk.inj heq).1
                                · exact hnot v htlM
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ psL hps

/-! ## 4. List Length, Indexing, Slicing, Append, Reverse & Recursor Rule Lookup -/

/-- Exact soundness of `list-len` (`llen/nil`, `llen/cons`). -/
theorem list_len_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs n : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-len" [xs, n])) :
    ∃ xsL : List TTerm, toTList? xs = some xsL ∧ n = .code (xsL.length : Int) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "list-len" [xs, n] =>
        ∃ xsL : List TTerm, toTList? xs = some xsL ∧ n = .code (xsL.length : Int)
    | _ => True
  have hall : M Γ (.app "list-len" [xs, n]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "list-len"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "list-len"
          · subst hh
            cases args with
            | cons xs r1 =>
                cases r1 with
                | cons n nil_ =>
                    cases nil_ with
                    | nil =>
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [72, 73]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          exact ⟨[], by rw [hce.1]; rfl, hce.2⟩
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          have hsc := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                          dsimp only [PremHoldsCtx, M] at ih
                          obtain ⟨tl, htl, hn⟩ := ih hΓ'
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce htl hn hsc
                          obtain ⟨na, hna, hn1, _⟩ := nat_succ_sound hS hΓ' hsc
                          have heq : tl.length = na := code_nat_inj (hn.symm.trans hna)
                          subst heq
                          exact ⟨hoSWKey τ 0 (.vLocal 3) :: tl,
                            by rw [hce.1]; simp [toTList?, htl],
                            by rw [hce.2, hn1]; rfl⟩
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-- Exact soundness of `same-len` (`slen/go`). -/
theorem same_len_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs ys r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "same-len" [xs, ys, r])) :
    ∃ xsL ysL : List TTerm, toTList? xs = some xsL ∧ toTList? ys = some ysL ∧
      ((r = .app "tt" [] ∧ xsL.length = ysL.length) ∨
       (r = .app "ff" [] ∧ xsL.length ≠ ysL.length)) := by
  obtain ⟨rl, hrM, inst, hi, hceq, hp⟩ := inv_part9 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [71]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM; subst hrM
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  have hlx := list_len_sound hS hΓ (sprem_req (hp _ (hps1 ▸ List.mem_cons_self)))
  have hly := list_len_sound hS hΓ (sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)))
  have heq := eq_b_sound hS hΓ (sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨xsL, hxsL, hnx⟩ := hlx; obtain ⟨ysL, hysL, hny⟩ := hly
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hxsL hysL hnx hny heq
  refine ⟨xsL, ysL, by rw [hce.1]; exact hxsL, by rw [hce.2.1]; exact hysL, ?_⟩
  rcases heq with ⟨ht, h⟩ | ⟨hf, h⟩
  · exact .inl ⟨hce.2.2.trans ht, code_nat_inj (hnx.symm.trans (h.trans hny))⟩
  · exact .inr ⟨hce.2.2.trans hf, fun he => h (hnx.trans (by rw [he]; exact hny.symm))⟩

/-- Exact soundness of `list-nth` (`lnth/nil`, `lnth/z`, `lnth/s`). -/
theorem list_nth_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs i o : TTerm} {xsL : List TTerm} {ni : Nat}
    (hxs : toTList? xs = some xsL) (hi0 : i = .code (ni : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-nth" [xs, i, o])) :
    match xsL[ni]? with
    | some v => o = .app "some" [v]
    | none => o = .app "none" [] := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "list-nth" [xs, i, o] =>
        ∀ (xsL : List TTerm) (ni : Nat), toTList? xs = some xsL → i = .code (ni : Int) →
          match xsL[ni]? with
          | some v => o = .app "some" [v]
          | none => o = .app "none" []
    | _ => True
  have hall : M Γ (.app "list-nth" [xs, i, o]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "list-nth"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "list-nth"
          · subst hh
            cases args with
            | cons xs r1 =>
                cases r1 with
                | cons i r2 =>
                    cases r2 with
                    | cons o nil_ =>
                        cases nil_ with
                        | nil =>
                            intro xsL ni hxsL hni
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [74, 75, 76]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hxsL; simp [toTList?] at hxsL; subst hxsL; exact hce.2.2
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              have h0 : ni = 0 := code_nat_inj (hni.symm.trans hce.2.1)
                              subst h0
                              rw [hce.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                              obtain ⟨tl, _, rfl⟩ := hxsL; exact hce.2.2
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                              obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                              obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                              rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                              have hne0 : hoSW τ 0 (.loc 0) ≠ .code 0 := by
                                have ha := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 76).isWild)
                                  (τ := τ) 0 (.loc 0) (by decide)
                                dsimp only [ruleAt, lpRulesPart9] at ha
                                rw [ha] at hneq
                                exact hoDiffers_ne_of_ground hneq
                                  (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))) rfl
                              have hsub := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                              have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsub ih
                              obtain ⟨na, nb, hna, hnb, hnr⟩ := nat_sub_sound hS hΓ' hsub
                              have h1 : ni = na := code_nat_inj (hni.symm.trans (hce.2.1.trans hna))
                              have h2 : nb = 1 := code_nat_inj hnb.symm
                              subst h1; subst h2
                              have hpos : ni ≠ 0 := fun h0 => by
                                subst h0; exact hne0 (hce.2.1.symm.trans hni)
                              cases ni with
                              | zero => exact (hpos rfl).elim
                              | succ m =>
                                  rw [hce.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                                  obtain ⟨tl, htl, rfl⟩ := hxsL
                                  have hnr' : hoSWKey τ 0 (.vLocal 1) = .code (m : Int) := by
                                    simpa using hnr
                                  rw [hce.2.2]; exact ih hΓ' tl m htl hnr'
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL ni hxs hi0

/-- Exact soundness of `list-drop` (`ldrop/z`, `ldrop/nil`, `ldrop/s`). -/
theorem list_drop_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {n xs o : TTerm} {nn : Nat} {xsL : List TTerm}
    (hn0 : n = .code (nn : Int)) (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-drop" [n, xs, o])) :
    if nn ≤ xsL.length then o = .app "some" [mkTList (xsL.drop nn)]
    else o = .app "none" [] := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "list-drop" [n, xs, o] =>
        ∀ (nn : Nat) (xsL : List TTerm), n = .code (nn : Int) → toTList? xs = some xsL →
          if nn ≤ xsL.length then o = .app "some" [mkTList (xsL.drop nn)]
          else o = .app "none" []
    | _ => True
  have hall : M Γ (.app "list-drop" [n, xs, o]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "list-drop"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "list-drop"
          · subst hh
            cases args with
            | cons n r1 =>
                cases r1 with
                | cons xs r2 =>
                    cases r2 with
                    | cons o nil_ =>
                        cases nil_ with
                        | nil =>
                            intro nn xsL hnn hxsL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [77, 78, 79]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              have h0 : nn = 0 := code_nat_inj (hnn.symm.trans hce.1)
                              subst h0
                              simp only [Nat.zero_le, ↓reduceIte, List.drop_zero]
                              rw [hce.2.2, ← hce.2.1, mkTList_of_toTList? hxsL]
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, _⟩ := inv_prem_neq hpi
                              have hne0 : hoSW τ 0 (.loc 0) ≠ .code 0 := by
                                have ha := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 78).isWild)
                                  (τ := τ) 0 (.loc 0) (by decide)
                                dsimp only [ruleAt, lpRulesPart9] at ha
                                rw [ha] at hneq
                                exact hoDiffers_ne_of_ground hneq
                                  (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))) rfl
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                              have hpos : nn ≠ 0 := fun h0 => by subst h0; exact hne0 (hce.1.symm.trans hnn)
                              have hgt : ¬ nn ≤ 0 := by omega
                              simp only [List.length_nil, hgt, ↓reduceIte]; exact hce.2.2
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                              obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                              obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                              rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                              have hne0 : hoSW τ 0 (.loc 0) ≠ .code 0 := by
                                have ha := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 79).isWild)
                                  (τ := τ) 0 (.loc 0) (by decide)
                                dsimp only [ruleAt, lpRulesPart9] at ha
                                rw [ha] at hneq
                                exact hoDiffers_ne_of_ground hneq
                                  (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))) rfl
                              have hsub := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                              have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsub ih
                              obtain ⟨na, nb, hna, hnb, hnr⟩ := nat_sub_sound hS hΓ' hsub
                              have h1 : nn = na := code_nat_inj (hnn.symm.trans (hce.1.trans hna))
                              have h2 : nb = 1 := code_nat_inj hnb.symm
                              subst h1; subst h2
                              have hpos : nn ≠ 0 := fun h0 => by subst h0; exact hne0 (hce.1.symm.trans hnn)
                              cases nn with
                              | zero => exact (hpos rfl).elim
                              | succ m =>
                                  rw [hce.2.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                                  obtain ⟨tl, htl, rfl⟩ := hxsL
                                  have hres := ih hΓ' m tl (by simpa using hnr) htl
                                  rw [hce.2.2]
                                  simpa [List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons] using hres
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nn xsL hn0 hxs

/-- Soundness of `ltake-c` (`ltc/none`, `ltc/some`). -/
theorem ltake_c_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {x o r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "ltake-c" [x, o, r])) :
    (o = .app "none" [] ∧ r = .app "none" []) ∨
    (∃ ys, o = .app "some" [ys] ∧ r = .app "some" [.app "cons" [x, ys]]) := by
  obtain ⟨rl, hrM, inst, hi, hceq, _⟩ := inv_part9 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [83, 84]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart9] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨hce.2.1, hce.2.2⟩
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨_, hce.2.1, by rw [hce.2.2, ← hce.1]⟩

/-- Exact soundness of `list-take` (`ltake/z`, `ltake/nil`, `ltake/s`). -/
theorem list_take_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {n xs o : TTerm} {nn : Nat} {xsL : List TTerm}
    (hn0 : n = .code (nn : Int)) (hxs : toTList? xs = some xsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-take" [n, xs, o])) :
    if nn ≤ xsL.length then o = .app "some" [mkTList (xsL.take nn)]
    else o = .app "none" [] := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "list-take" [n, xs, o] =>
        ∀ (nn : Nat) (xsL : List TTerm), n = .code (nn : Int) → toTList? xs = some xsL →
          if nn ≤ xsL.length then o = .app "some" [mkTList (xsL.take nn)]
          else o = .app "none" []
    | _ => True
  have hall : M Γ (.app "list-take" [n, xs, o]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "list-take"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "list-take"
          · subst hh
            cases args with
            | cons n r1 =>
                cases r1 with
                | cons xs r2 =>
                    cases r2 with
                    | cons o nil_ =>
                        cases nil_ with
                        | nil =>
                            intro nn xsL hnn hxsL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [80, 81, 82]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              have h0 : nn = 0 := code_nat_inj (hnn.symm.trans hce.1)
                              subst h0; exact hce.2.2
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, _⟩ := inv_prem_neq hpi
                              have hne0 : hoSW τ 0 (.loc 0) ≠ .code 0 := by
                                have ha := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 81).isWild)
                                  (τ := τ) 0 (.loc 0) (by decide)
                                dsimp only [ruleAt, lpRulesPart9] at ha
                                rw [ha] at hneq
                                exact hoDiffers_ne_of_ground hneq
                                  (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))) rfl
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                              have hpos : nn ≠ 0 := fun h0 => by subst h0; exact hne0 (hce.1.symm.trans hnn)
                              have hgt : ¬ nn ≤ 0 := by omega
                              simp only [List.length_nil, hgt, ↓reduceIte]; exact hce.2.2
                            · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                              obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                              obtain ⟨ps2, hps2, hp3⟩ := inv_prem_atom hp2
                              obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp3
                              rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                              have hne0 : hoSW τ 0 (.loc 0) ≠ .code 0 := by
                                have ha := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 82).isWild)
                                  (τ := τ) 0 (.loc 0) (by decide)
                                dsimp only [ruleAt, lpRulesPart9] at ha
                                rw [ha] at hneq
                                exact hoDiffers_ne_of_ground hneq
                                  (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))) rfl
                              have hsub := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                              have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                              have hltc := ltake_c_sound hS hΓ' (sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ List.mem_cons_self))))
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsub ih hltc
                              obtain ⟨na, nb, hna, hnb, hnr⟩ := nat_sub_sound hS hΓ' hsub
                              have h1 : nn = na := code_nat_inj (hnn.symm.trans (hce.1.trans hna))
                              have h2 : nb = 1 := code_nat_inj hnb.symm
                              subst h1; subst h2
                              have hpos : nn ≠ 0 := fun h0 => by subst h0; exact hne0 (hce.1.symm.trans hnn)
                              cases nn with
                              | zero => exact (hpos rfl).elim
                              | succ m =>
                                  rw [hce.2.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                                  obtain ⟨tl, htl, rfl⟩ := hxsL
                                  have hres := ih hΓ' m tl (by simpa using hnr) htl
                                  by_cases hle : m ≤ tl.length
                                  · simp only [hle, ↓reduceIte] at hres
                                    simp only [List.length_cons, Nat.succ_le_succ_iff, hle, ↓reduceIte,
                                      List.take_succ_cons, mkTList]
                                    rcases hltc with ⟨hn, _⟩ | ⟨ys, hs, hr'⟩
                                    · rw [hres] at hn; exact absurd (Term.app.inj hn).1 (by decide)
                                    · rw [hres] at hs
                                      have hys := (List.cons.inj (Term.app.inj hs).2).1
                                      subst hys; exact hce.2.2.trans hr'
                                  · simp only [hle, ↓reduceIte] at hres
                                    simp only [List.length_cons, Nat.succ_le_succ_iff, hle, ↓reduceIte]
                                    rcases hltc with ⟨_, hr'⟩ | ⟨_, hs, _⟩
                                    · exact hce.2.2.trans hr'
                                    · rw [hres] at hs; exact absurd (Term.app.inj hs).1 (by decide)
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nn xsL hn0 hxs

/-- Exact soundness of `list-app` (`lapp/nil`, `lapp/cons`). -/
theorem list_app_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs ys zs : TTerm} {xsL ysL : List TTerm}
    (hxs : toTList? xs = some xsL) (hys : toTList? ys = some ysL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-app" [xs, ys, zs])) :
    zs = mkTList (xsL ++ ysL) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "list-app" [xs, ys, zs] =>
        ∀ xsL ysL, toTList? xs = some xsL → toTList? ys = some ysL → zs = mkTList (xsL ++ ysL)
    | _ => True
  have hall : M Γ (.app "list-app" [xs, ys, zs]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "list-app"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "list-app"
          · subst hh
            cases args with
            | cons xs r1 =>
                cases r1 with
                | cons ys r2 =>
                    cases r2 with
                    | cons zs nil_ =>
                        cases nil_ with
                        | nil =>
                            intro xsL ysL hxsL hysL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [85, 86]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                              exact hce.2.2.trans (hce.2.1.symm.trans (mkTList_of_toTList? hysL))
                            · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                              obtain ⟨tl, htl, rfl⟩ := hxsL
                              have hys' : toTList? (hoSWKey τ 0 (.vLocal 1)) = some ysL := by rw [← hce.2.1]; exact hysL
                              rw [hce.2.2, ih hΓ' tl ysL htl hys']; rfl
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL ysL hxs hys

/-- Exact soundness of `list-rev` (`lrev/nil`, `lrev/cons`). -/
theorem list_rev_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs acc r : TTerm} {xsL accL : List TTerm}
    (hxs : toTList? xs = some xsL) (hacc : toTList? acc = some accL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-rev" [xs, acc, r])) :
    r = mkTList (xsL.reverse ++ accL) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "list-rev" [xs, acc, r] =>
        ∀ xsL accL, toTList? xs = some xsL → toTList? acc = some accL →
          r = mkTList (xsL.reverse ++ accL)
    | _ => True
  have hall : M Γ (.app "list-rev" [xs, acc, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "list-rev"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "list-rev"
          · subst hh
            cases args with
            | cons xs r1 =>
                cases r1 with
                | cons acc r2 =>
                    cases r2 with
                    | cons r nil_ =>
                        cases nil_ with
                        | nil =>
                            intro xsL accL hxsL haccL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [87, 88]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hxsL; simp [toTList?] at hxsL; subst hxsL
                              exact hce.2.2.trans (hce.2.1.symm.trans (mkTList_of_toTList? haccL))
                            · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.1] at hxsL; simp only [toTList?, Option.map_eq_some_iff] at hxsL
                              obtain ⟨tl, htl, rfl⟩ := hxsL
                              have ha' : toTList? (.app "cons" [hoSWKey τ 0 (.vLocal 1), hoSWKey τ 0 (.vLocal 2)]) =
                                  some (hoSWKey τ 0 (.vLocal 1) :: accL) := by
                                simp [toTList?, ← hce.2.1, haccL]
                              rw [hce.2.2, ih hΓ' tl _ htl ha']; simp [List.reverse_cons, List.append_assoc]
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ xsL accL hxs hacc

/-- Soundness of `find-rr` (`frr/hit`, `frr/miss`). -/
theorem find_rr_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {c rs nf rhs : TTerm} {rsL : List (TTerm × TTerm × TTerm)}
    (hrs : toRecRuleList? rs = some rsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "find-rr" [c, rs, nf, rhs])) :
    (c, nf, rhs) ∈ rsL := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "find-rr" [c, rs, nf, rhs] =>
        ∀ rsL, toRecRuleList? rs = some rsL → (c, nf, rhs) ∈ rsL
    | _ => True
  have hall : M Γ (.app "find-rr" [c, rs, nf, rhs]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "find-rr"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "find-rr"
          · subst hh
            cases args with
            | cons c r1 =>
                cases r1 with
                | cons rs r2 =>
                    cases r2 with
                    | cons nf r3 =>
                        cases r3 with
                        | cons rhs nil_ =>
                            cases nil_ with
                            | nil =>
                                intro rsL hrsL
                                obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [89, 90]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart9] at hrM
                                rcases hrM with rfl | rfl
                                · obtain ⟨cl, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  rw [hce.2.1] at hrsL; simp only [toRecRuleList?, Option.map_eq_some_iff] at hrsL
                                  obtain ⟨tl, _, rfl⟩ := hrsL
                                  rw [hce.1, hce.2.2.1, hce.2.2.2]; exact List.mem_cons_self
                                · obtain ⟨cl, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps1
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                                  rw [hce.2.1] at hrsL; simp only [toRecRuleList?, Option.map_eq_some_iff] at hrsL
                                  obtain ⟨tl, htl, rfl⟩ := hrsL
                                  rw [hce.1, hce.2.2.1, hce.2.2.2]
                                  exact List.mem_cons_of_mem _ (ih hΓ' tl htl)
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ rsL hrs

/-! ## 5. Level-Param Mapping, Name Algebra & `_nested.*` Auxiliary Guards -/

/-- Exact soundness of `map-lvl-param` (`mlp/nil`, `mlp/cons`). -/
theorem map_lvl_param_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ps ls : TTerm} {psL : List TTerm} (hps : toTList? ps = some psL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "map-lvl-param" [ps, ls])) :
    ls = mkTList (psL.map fun p => .app "l-param" [p]) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "map-lvl-param" [ps, ls] =>
        ∀ psL, toTList? ps = some psL → ls = mkTList (psL.map fun p => .app "l-param" [p])
    | _ => True
  have hall : M Γ (.app "map-lvl-param" [ps, ls]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "map-lvl-param"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "map-lvl-param"
          · subst hh
            cases args with
            | cons ps r1 =>
                cases r1 with
                | cons ls nil_ =>
                    cases nil_ with
                    | nil =>
                        intro psL hpsL
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [93, 94]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hpsL; simp [toTList?] at hpsL; subst hpsL; exact hce.2
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hpsL; simp only [toTList?, Option.map_eq_some_iff] at hpsL
                          obtain ⟨tl, htl, rfl⟩ := hpsL
                          rw [hce.2, ih hΓ' tl htl]; rfl
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ psL hps

/-- Exact soundness of `nm-prepend` (`npre/anon`, `npre/str`, `npre/num`). -/
theorem nm_prepend_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {p n r : TTerm} {kp kn : KName}
    (hp0 : toKName? p = some kp) (hn0 : toKName? n = some kn)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-prepend" [p, n, r])) :
    r = mkKName (nmPrepend kp kn) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nm-prepend" [p, n, r] =>
        ∀ kp kn, toKName? p = some kp → toKName? n = some kn → r = mkKName (nmPrepend kp kn)
    | _ => True
  have hall : M Γ (.app "nm-prepend" [p, n, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "nm-prepend"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nm-prepend"
          · subst hh
            cases args with
            | cons p r1 =>
                cases r1 with
                | cons n r2 =>
                    cases r2 with
                    | cons r nil_ =>
                        cases nil_ with
                        | nil =>
                            intro kp kn hkp hkn
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [97, 98, 99]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl
                            · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hkn; simp [toKName?] at hkn; subst hkn
                              exact hce.2.2.trans (hce.1.symm.trans (mkKName_of_toKName? hkp))
                            · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.2.1] at hkn
                              cases hs : hoSWKey τ 0 (.vLocal 3) with
                              | str s =>
                                  rw [hs] at hkn; simp only [toKName?, Option.map_eq_some_iff] at hkn
                                  obtain ⟨ka, hka, rfl⟩ := hkn
                                  have hkp' : toKName? (hoSWKey τ 0 (.vLocal 0)) = some kp := by rw [← hce.1]; exact hkp
                                  rw [hce.2.2, hs, ih hΓ' kp ka hkp' hka]; rfl
                              | _ => rw [hs] at hkn; simp [toKName?] at hkn
                            · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rw [hce.2.1] at hkn
                              cases hk : hoSWKey τ 0 (.vLocal 3) with
                              | code z =>
                                  rw [hk] at hkn; simp only [toKName?] at hkn
                                  split at hkn
                                  · next hge =>
                                      simp only [Option.map_eq_some_iff] at hkn
                                      obtain ⟨ka, hka, rfl⟩ := hkn
                                      have hkp' : toKName? (hoSWKey τ 0 (.vLocal 0)) = some kp := by rw [← hce.1]; exact hkp
                                      rw [hce.2.2, hk, ih hΓ' kp ka hkp' hka, nmPrepend, mkKName,
                                        Int.toNat_of_nonneg hge]
                                  · cases hkn
                              | _ => rw [hk] at hkn; simp [toKName?] at hkn
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kp kn hp0 hn0

/-- Exact strictness & soundness of `nm-replace-prefix-strict` (`nrps/hit`, `nrps/str`, `nrps/num`):
    succeeds ONLY when `ko` is a true prefix of `kx`, returning `nmReplacePrefixStrict ko kn kx`. -/
theorem nm_replace_prefix_strict_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {o n x r : TTerm} {ko kn kx : KName}
    (ho : toKName? o = some ko) (hn : toKName? n = some kn) (hx : toKName? x = some kx)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-replace-prefix-strict" [o, n, x, r])) :
    ∃ kr : KName, nmReplacePrefixStrict ko kn kx = some kr ∧ r = mkKName kr := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nm-replace-prefix-strict" [o, n, x, r] =>
        ∀ ko kn kx, toKName? o = some ko → toKName? n = some kn → toKName? x = some kx →
          ∃ kr : KName, nmReplacePrefixStrict ko kn kx = some kr ∧ r = mkKName kr
    | _ => True
  have hall : M Γ (.app "nm-replace-prefix-strict" [o, n, x, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "nm-replace-prefix-strict"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nm-replace-prefix-strict"
          · subst hh
            cases args with
            | cons o r1 =>
                cases r1 with
                | cons n r2 =>
                    cases r2 with
                    | cons x r3 =>
                        cases r3 with
                        | cons r nil_ =>
                            cases nil_ with
                            | nil =>
                                intro ko kn kx hko hkn hkx
                                obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [100, 101, 102]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart9] at hrM
                                rcases hrM with rfl | rfl | rfl
                                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  have hox : o = x := hce.1.trans hce.2.2.1.symm
                                  subst hox; rw [hko] at hkx; cases Option.some.inj hkx
                                  exact ⟨kn, nmReplacePrefixStrict_self _ _,
                                    hce.2.2.2.trans (hce.2.1.symm.trans (mkKName_of_toKName? hkn))⟩
                                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps1
                                  have hmaskL := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 101).isWild)
                                    (τ := τ) 0 (.loc 0) (by decide)
                                  have hmaskR := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 101).isWild)
                                    (τ := τ) 0 (.app "nm-str" [.loc 1, .loc 2]) (by decide)
                                  dsimp only [ruleAt, lpRulesPart9] at hmaskL hmaskR
                                  rw [hmaskL, hmaskR] at hneq
                                  have hnu1 := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 1) hwf (by decide))
                                  have hnu2 := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 2) hwf (by decide))
                                  simp only [hoSW] at hnu1 hnu2
                                  have hnoU : hoHasUnknown (hoSW τ 0 (.app "nm-str" [.loc 1, .loc 2])) = false := by
                                    simp [hoSW, hoSWAppFrom, hoSWList, hoHasUnknown, hoHasUnknownList, hnu1, hnu2]
                                  have hne := hoDiffers_ne_of_ground hneq
                                    (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) hnoU
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih hne
                                  rw [hce.2.2.1] at hkx
                                  cases hs : hoSWKey τ 0 (.vLocal 2) with
                                  | str s =>
                                      rw [hs] at hkx; simp only [toKName?, Option.map_eq_some_iff] at hkx
                                      obtain ⟨ka, hka, rfl⟩ := hkx
                                      have hko' : toKName? (hoSWKey τ 0 (.vLocal 0)) = some ko := by rw [← hce.1]; exact hko
                                      have hkn' : toKName? (hoSWKey τ 0 (.vLocal 3)) = some kn := by rw [← hce.2.1]; exact hkn
                                      have hnek : KName.str ka s ≠ ko := fun he => by
                                        apply hne
                                        have := mkKName_of_toKName? hko'
                                        rw [this, ← he, mkKName, ← hs, ← mkKName_of_toKName? hka]
                                      obtain ⟨ka', hrep, hra⟩ := ih hΓ' ko kn ka hko' hkn' hka
                                      refine ⟨.str ka' s, ?_, by rw [hce.2.2.2, hs, hra]; rfl⟩
                                      unfold nmReplacePrefixStrict; simp [hnek, hrep]
                                  | _ => rw [hs] at hkx; simp [toKName?] at hkx
                                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps1
                                  have hmaskL := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 102).isWild)
                                    (τ := τ) 0 (.loc 0) (by decide)
                                  have hmaskR := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 102).isWild)
                                    (τ := τ) 0 (.app "nm-num" [.loc 1, .loc 2]) (by decide)
                                  dsimp only [ruleAt, lpRulesPart9] at hmaskL hmaskR
                                  rw [hmaskL, hmaskR] at hneq
                                  have hnu1 := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 1) hwf (by decide))
                                  have hnu2 := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 2) hwf (by decide))
                                  simp only [hoSW] at hnu1 hnu2
                                  have hnoU : hoHasUnknown (hoSW τ 0 (.app "nm-num" [.loc 1, .loc 2])) = false := by
                                    simp [hoSW, hoSWAppFrom, hoSWList, hoHasUnknown, hoHasUnknownList, hnu1, hnu2]
                                  have hne := hoDiffers_ne_of_ground hneq
                                    (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) hnoU
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih hne
                                  rw [hce.2.2.1] at hkx
                                  cases hk : hoSWKey τ 0 (.vLocal 2) with
                                  | code z =>
                                      rw [hk] at hkx; simp only [toKName?] at hkx
                                      split at hkx
                                      · next hge =>
                                          simp only [Option.map_eq_some_iff] at hkx
                                          obtain ⟨ka, hka, rfl⟩ := hkx
                                          have hko' : toKName? (hoSWKey τ 0 (.vLocal 0)) = some ko := by rw [← hce.1]; exact hko
                                          have hkn' : toKName? (hoSWKey τ 0 (.vLocal 3)) = some kn := by rw [← hce.2.1]; exact hkn
                                          have hnek : KName.num ka z.toNat ≠ ko := fun he => by
                                            apply hne
                                            have := mkKName_of_toKName? hko'
                                            rw [this, ← he, mkKName, Int.toNat_of_nonneg hge, ← hk,
                                              ← mkKName_of_toKName? hka]
                                          obtain ⟨ka', hrep, hra⟩ := ih hΓ' ko kn ka hko' hkn' hka
                                          refine ⟨.num ka' z.toNat, ?_,
                                            by rw [hce.2.2.2, hk, hra, mkKName, Int.toNat_of_nonneg hge]⟩
                                          unfold nmReplacePrefixStrict; simp [hnek, hrep]
                                      · cases hkx
                                  | _ => rw [hk] at hkx; simp [toKName?] at hkx
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ko kn kx ho hn hx

/-- Exact soundness of `nm-is-nested-aux` (`5` rules `103..107`). -/
theorem nm_is_nested_aux_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {n r : TTerm} {kn : KName}
    (hn : toKName? n = some kn)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-is-nested-aux" [n, r])) :
    r = mkBool (isNestedAuxName kn) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nm-is-nested-aux" [n, r] =>
        ∀ kn, toKName? n = some kn → r = mkBool (isNestedAuxName kn)
    | _ => True
  have hall : M Γ (.app "nm-is-nested-aux" [n, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "nm-is-nested-aux"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nm-is-nested-aux"
          · subst hh
            cases args with
            | cons n r1 =>
                cases r1 with
                | cons r nil_ =>
                    cases nil_ with
                    | nil =>
                        intro kn hkn
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [103, 104, 105, 106, 107]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hkn; simp [toKName?] at hkn; subst hkn; exact hce.2
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hkn; simp [toKName?] at hkn; subst hkn; exact hce.2
                        · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨hneq, _⟩ := inv_prem_neq hpi
                          have hne : hoSW τ 0 (.loc 0) ≠ .str "_nested" := by
                            have ha := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 105).isWild)
                              (τ := τ) 0 (.loc 0) (by decide)
                            dsimp only [ruleAt, lpRulesPart9] at ha; rw [ha] at hneq
                            exact hoDiffers_ne_of_ground hneq
                              (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf (by decide))) rfl
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hkn
                          cases hs : hoSWKey τ 0 (.vLocal 0) with
                          | str s =>
                              rw [hs] at hkn; simp [toKName?] at hkn; subst hkn
                              have hnes : s ≠ "_nested" := fun he => by subst he; exact hne hs
                              simp [isNestedAuxName, beq_false_of_ne hnes, mkBool]; exact hce.2
                          | _ => rw [hs] at hkn; simp [toKName?] at hkn
                        · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps1
                          have hne := hoDiffers_neq_loc_const hwf (by decide) (by decide) hneq
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hkn
                          cases hs : hoSWKey τ 0 (.vLocal 2) with
                          | str s =>
                              rw [hs] at hkn; simp only [toKName?, Option.map_eq_some_iff] at hkn
                              obtain ⟨kp, hkp, rfl⟩ := hkn
                              cases kp with
                              | anonymous => exact (hne (mkKName_of_toKName? hkp)).elim
                              | str pre' s' =>
                                  rw [hce.2]; exact ih hΓ' (.str pre' s') hkp
                              | num pre' i' =>
                                  rw [hce.2]; exact ih hΓ' (.num pre' i') hkp
                          | _ => rw [hs] at hkn; simp [toKName?] at hkn
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                          rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hkn
                          cases hk : hoSWKey τ 0 (.vLocal 2) with
                          | code z =>
                              rw [hk] at hkn; simp only [toKName?] at hkn
                              split at hkn
                              · simp only [Option.map_eq_some_iff] at hkn
                                obtain ⟨kp, hkp, rfl⟩ := hkn
                                rw [hce.2]; exact ih hΓ' kp hkp
                              · cases hkn
                          | _ => rw [hk] at hkn; simp [toKName?] at hkn
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kn hn

theorem nm_is_nested_aux_ff {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {n : TTerm} {kn : KName}
    (hn : toKName? n = some kn)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nm-is-nested-aux" [n, .app "ff" []])) :
    isNestedAuxName kn = false := by
  have h := nm_is_nested_aux_sound hS hΓ hn hd
  cases hb : isNestedAuxName kn with
  | false => rfl
  | true => rw [hb] at h; simp [mkBool] at h

/-- Soundness of `nms-not-nested` (`nsnn/nil`, `nsnn/cons`). -/
theorem nms_not_nested_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ns : TTerm} {nsL : List TTerm}
    (hns : toTList? ns = some nsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "nms-not-nested" [ns])) :
    ∀ n ∈ nsL, ∀ kn, toKName? n = some kn → isNestedAuxName kn = false := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "nms-not-nested" [ns] =>
        ∀ nsL, toTList? ns = some nsL →
          ∀ n ∈ nsL, ∀ kn, toKName? n = some kn → isNestedAuxName kn = false
    | _ => True
  have hall : M Γ (.app "nms-not-nested" [ns]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "nms-not-nested"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "nms-not-nested"
          · subst hh
            cases args with
            | cons ns nil_ =>
                cases nil_ with
                | nil =>
                    intro nsL hnsL
                    obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [108, 109]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart9] at hrM
                    rcases hrM with rfl | rfl
                    · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rw [hce] at hnsL; simp [toTList?] at hnsL; subst hnsL
                      intro _ hm; nomatch hm
                    · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have hf := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hf ih
                      rw [hce] at hnsL; simp only [toTList?, Option.map_eq_some_iff] at hnsL
                      obtain ⟨tl, htl, rfl⟩ := hnsL
                      intro x hx kx hkx
                      rcases List.mem_cons.mp hx with rfl | hxt
                      · exact nm_is_nested_aux_ff hS hΓ' hkx hf
                      · exact ih hΓ' tl htl x hxt kx hkx
                | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nsL hns

/-! ## 6. Positive & Negative Controls -/

/-- Negative control: `nm-distinct` refuses any duplicate element `[x, x]`. -/
theorem negative_control_nm_distinct_dup_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (x : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nm-distinct" [mkTList [x, x], .app "tt" []]) := by
  intro hd
  have hnd := nm_distinct_tt hS hΓ (toTList?_mkTList [x, x]) hd
  simp [List.nodup_cons] at hnd

/-- Negative control (W4-05 strict prefix check): `nm-replace-prefix-strict` refuses replacing
    prefix `Foo` inside unrelated constructor name `Bar.mk`. -/
theorem negative_control_replace_prefix_nonprefixed_refused {maxNat store}
    (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ) {r : TTerm} :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nm-replace-prefix-strict"
          [mkKName (.mkSimple "Foo"), mkKName (.mkSimple "Aux"),
           mkKName (.mkStr2 "Bar" "mk"), r]) := by
  intro hd
  obtain ⟨kr, hrep, _⟩ := nm_replace_prefix_strict_sound hS hΓ
    (toKName?_mkKName _) (toKName?_mkKName _) (toKName?_mkKName _) hd
  simp [nmReplacePrefixStrict, KName.mkSimple, KName.mkStr2] at hrep

/-- Negative control (C8 nested guard): `nm-is-nested-aux _nested.Foo ff` is refused. -/
theorem negative_control_nested_root_refused {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nm-is-nested-aux" [mkKName (.mkStr2 "_nested" "Foo"), .app "ff" []]) := by
  intro hd
  have h := nm_is_nested_aux_ff hS hΓ (toKName?_mkKName _) hd
  simp [KName.mkStr2, isNestedAuxName] at h

/-- Positive/negative distinction control: `Foo._nested` (non-root segment) cannot derive
    `nm-is-nested-aux _ tt`. -/
theorem negative_control_inner_nested_not_aux {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "nm-is-nested-aux" [mkKName (.mkStr2 "Foo" "_nested"), .app "tt" []]) := by
  intro hd
  have h := nm_is_nested_aux_sound hS hΓ (toKName?_mkKName _) hd
  simp [KName.mkStr2, isNestedAuxName, mkBool] at h

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists
