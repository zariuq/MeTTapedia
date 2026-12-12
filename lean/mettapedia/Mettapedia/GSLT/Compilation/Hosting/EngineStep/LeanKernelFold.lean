module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists

/-!
# Remaining Part 9 Soundness: Eta-Opening, AST Fold (`tm-any`), `_nested.*` Traversal & Binder Closing

Completes formal specification-independent soundness for all `143/143` rules of `lpRulesPart9`
(building on `LeanKernelStruct` and `LeanKernelLists`):

* **Universal HOAS eta-binder opening:** `openLam_hoSW_eta_arg`, `openLam_hoSW_eta_updLoc`, and
  `namesOf_hoSW_eta_not_mem`, valid unconditionally for every `τ : HOSolution`.
* **Context family inversion:** `local_decl_sound` for `local-decl` (`Local`).
* **Parameter abstraction & arity (`4` rules):** `inst-pabs` (`91, 92`), `forall-arity` (`95, 96`).
* **Post-restoration `_nested.*` absence (`14` rules):** `tm-no-nested-const` (`110..119`),
  `rrs-no-nested-const` (`120, 121`), `recs-no-nested-const` (`122, 123`) via cofinite
  `TmNoNested`.
* **Generic binder-closing traversal (`19` rules):** `list-peek` (`124, 125`),
  `split-item` (`126..130`), `wrap-list-bind` (`131`), `wlb-k` (`132, 133`),
  `wrap-item` (`134..138`), `wrap-uind-doms` (`139, 140`), `wrap-ctors-doms` (`141, 142`).
* **Unified short-circuit AST fold `tm-any` (`30` rules, `25..54`):** boolean adequacy across all
  modes `0..4`, plus exact cofinite `ff`-soundness for mode `0` (no const/proj in `nms`), mode `1`
  (no expr-var in `vs`), mode `2` (no nested app matching `app-nested-info`), mode `3` (all
  expr-vars contained in `bvs` extended by binders), and mode `4` (no outer `cdecl`, chasing
  `ldecl` values).
* **Positive & negative controls:** `tm-no-nested-const` accepts `Nat` and refuses
  `_nested.List.1` at top level, in `Proj`, and under a `Lam` binder; `tm-any` mode `0` refuses
  `ff` on a present constant (including under `Lam`); mode `3` refuses `ff` on a free atom;
  `inst-pabs` refuses a non-`pabs` head on non-empty arguments.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

private theorem sprem_to_holds {R : ScopedInst String TTerm → Prop} {Γ : TCtx}
    {ps : List (ScopedPrem String TTerm)}
    (hp : ∀ q ∈ ps, SPremDerivable R Γ q) :
    ∀ q ∈ ps, PremHoldsCtx (SDerivable R) Γ q :=
  fun q hq => sprem_ind_ctx (fun _ _ _ hm => .assumption hm)
    (fun _ _ hr hpr _ => .rule hr hpr) (hp q hq)

private theorem mask_app2_w {wild : Nat → Bool} {τ : HOSolution} {f : String} {j₁ j₂ : Nat}
    (hf : f ≠ "@apply") (hw1 : wild j₁ = true) (hw2 : wild j₂ = true) :
    hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j₁, .loc j₂]) = .app f [.loc j₁, .loc j₂] := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList, hoSWKey, hoMaskWilds, hw1, hw2, hoTermOfKey]

/-! ## 1. Universal HOAS Eta-Binder Opening & `local-decl` Inversion -/

mutual
theorem hoSubst_shiftBVar_one (S : Nat → TTerm) (c : Nat)
    (hlo : ∀ i, i < c → S i = .bvar i)
    (hhi : ∀ i, c ≤ i → S (i + 1) = .bvar i) :
    ∀ t : TTerm, hoSubst S (shiftBVar 1 c t) = t
  | .bvar i => by
      simp only [shiftBVar]
      by_cases hc : c ≤ i
      · have htn : ((i : Int) + 1).toNat = i + 1 := by omega
        simp [hc, htn, hoSubst, hhi i hc]
      · simp [hc, hoSubst, hlo i (by omega)]
  | .lam b => by
      simp only [shiftBVar, hoSubst]
      congr 1
      refine hoSubst_shiftBVar_one (hoUpS S) (c + 1) ?_ ?_ b
      · intro j hj
        cases j with
        | zero => rfl
        | succ m => simp [hoUpS, hlo m (by omega), hoRen]
      · intro j hj
        cases j with
        | zero => omega
        | succ m => simp [hoUpS, hhi m (by omega), hoRen]
  | .app f args => by
      simp only [shiftBVar, hoSubst]
      congr 1
      exact hoSubstList_shiftBVar_one S c hlo hhi args
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ => rfl

theorem hoSubstList_shiftBVar_one (S : Nat → TTerm) (c : Nat)
    (hlo : ∀ i, i < c → S i = .bvar i)
    (hhi : ∀ i, c ≤ i → S (i + 1) = .bvar i) :
    ∀ ts : List TTerm, hoSubstList S (shiftBVarList 1 c ts) = ts
  | [] => rfl
  | t :: ts => by
      simp [shiftBVarList, hoSubstList, hoSubst_shiftBVar_one S c hlo hhi t,
        hoSubstList_shiftBVar_one S c hlo hhi ts]
end

theorem openLam_hoLift_one (u v : TTerm) : openLam (hoLift 1 v) u = v := by
  unfold openLam hoLift
  simpa using hoSubst_shiftBVar_one (hoBetaMap 0 [u]) 0
    (fun _ h => (Nat.not_lt_zero _ h).elim)
    (fun i _ => hoBetaMap_succ_singleton u i) v

/-- Unconditional eta-opening: opening the body of `hoSW τ 0 (lam (@apply (.loc i) ^0))` with
    `hoSW τ 0 a` equals `hoSW τ 0 (@apply (.loc i) a)` for **every** `τ : HOSolution`. -/
theorem openLam_hoSW_eta_arg (τ : HOSolution) (i : Nat) (a : TTerm) :
    openLam (hoSW τ 1 (.app "@apply" [.loc i, .bvar 0])) (hoSW τ 0 a) =
      hoSW τ 0 (.app "@apply" [.loc i, a]) := by
  cases hτ : τ (.vLocal i) with
  | none =>
      simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hτ, openLam, hoSubst, hoSubstList,
        hoTermOfKey]
  | some v =>
      cases v with
      | lam b =>
          have he : hoSW τ 1 (.app "@apply" [.loc i, .bvar 0]) = b := by
            have := hoSW_eta_lam hτ
            simp only [hoSW, Term.lam.injEq] at this
            exact this
          rw [he, hoSW_beta1 hτ]
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply, hoPeel, hτ,
            List.length_cons, List.length_nil, openLam, hoSubst, hoSubstList, hoBetaMap_zero_singleton,
            Term.app.injEq, List.cons.injEq, true_and, and_true]
          exact (openLam_hoLift_one (hoSW τ 0 a) _).trans (by simp [hoLift])

/-- Unconditional eta-opening under a single fresh-variable extension `updLoc τ x u`. -/
theorem openLam_hoSW_eta_updLoc (τ : HOSolution) {i x : Nat} (hne : i ≠ x) (u : TTerm) :
    openLam (hoSW τ 1 (.app "@apply" [.loc i, .bvar 0])) u =
      hoSW (updLoc τ x u) 0 (.app "@apply" [.loc i, .loc x]) := by
  have h1 : hoSW τ 1 (.app "@apply" [.loc i, .bvar 0]) =
      hoSW (updLoc τ x u) 1 (.app "@apply" [.loc i, .bvar 0]) := by
    simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply, updLoc_vLocal_ne hne]
  rw [h1]
  simpa [hoSW_updLoc_eq] using openLam_hoSW_eta_arg (updLoc τ x u) i (.loc x)

/-- Exact inversion for the `local-decl` context family (`Local`): can only come from `Γ`. -/
theorem local_decl_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ : TCtx} {x d : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "local-decl" [x, d])) :
    ∃ f, (f, .app "local-decl" [x, d]) ∈ Γ := by
  generalize hj : Term.app "local-decl" [x, d] = j at hd
  cases hd with
  | assumption hm => subst hj; exact ⟨_, hm⟩
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          dsimp only at hj; rw [← hj] at hs
          rcases hs with h | h
          · exact (not_store_of_head hS (by decide) h).elim
          · exact (not_natHostRel_of_head (by decide) h).elim
      | inferRule hmem hi =>
          have hc := hj.symm
          rcases mem_lpRules_elim hmem with h | h | h | h | h | h | h | h | h
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim
          · exact (inferInst_not_head_of_list (heads := ["local-decl"]) (by decide) h hi List.mem_cons_self hc).elim

/-! ## 2. Parameter Abstraction (`inst-pabs`) & `Pi`-Arity (`forall-arity`) -/

/-- Exact iterative opening of `pabs (lam b)` wrappers across an argument list. -/
inductive PabsInst : List TTerm → TTerm → TTerm → Prop
  | nil (e : TTerm) : PabsInst [] e e
  | cons {a : TTerm} {as : List TTerm} {b r : TTerm} :
      PabsInst as (openLam b a) r → PabsInst (a :: as) (.app "pabs" [.lam b]) r

/-- Exact soundness of `inst-pabs` (`ipabs/nil`, `ipabs/cons`, indices `91, 92`). -/
theorem inst_pabs_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {as e r : TTerm} {asL : List TTerm} (has : toTList? as = some asL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "inst-pabs" [as, e, r])) :
    PabsInst asL e r := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "inst-pabs" [as, e, r] =>
        ∀ asL, toTList? as = some asL → PabsInst asL e r
    | _ => True
  have hall : M Γ (.app "inst-pabs" [as, e, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "inst-pabs"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "inst-pabs"
          · subst hh
            cases args with
            | cons as r1 =>
                cases r1 with
                | cons e r2 =>
                    cases r2 with
                    | cons r nil_ =>
                        cases nil_ with
                        | nil =>
                            intro asL hasL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [91, 92]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨_, τ, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hasL; simp [toTList?] at hasL; subst hasL
                              rw [hce.2.1, hce.2.2]; exact .nil _
                            · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                              rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [List.map_cons, List.map_nil] at ih
                              have hopen := openLam_hoSW_eta_arg τ 1 (.loc 2)
                              rw [← hopen] at ih
                              have hc1 : as = .app "cons" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 0)] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact hce.1
                              have hc2 : e = .app "pabs" [.lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0]))] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact hce.2.1
                              have hc3 : r = hoSW τ 0 (.loc 3) := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact hce.2.2
                              rw [hc1] at hasL; simp only [toTList?, Option.map_eq_some_iff] at hasL
                              obtain ⟨tl, htl, rfl⟩ := hasL
                              rw [hc2, hc3]
                              exact .cons (ih hΓ' tl htl)
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ asL has

/-- Cofinite leading `Pi`-binder count of a term. -/
inductive ForallArity : TTerm → Nat → Prop
  | stop {e : TTerm} : (∀ d b, e ≠ .app "Pi" [d, b]) → ForallArity e 0
  | pi {d b : TTerm} {n : Nat} (L : List Nat) :
      (∀ k, k ∉ L → ForallArity (openLam b (freshAtom k)) n) →
      ForallArity (.app "Pi" [d, .lam b]) (n + 1)

/-- Exact soundness of `forall-arity` (`far/pi`, `far/end`, indices `95, 96`). -/
theorem forall_arity_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {e k r : TTerm} {nk : Nat} (hk : k = .code (nk : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "forall-arity" [e, k, r])) :
    ∃ n : Nat, r = .code ((nk + n : Nat) : Int) ∧ ForallArity e n := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "forall-arity" [e, k, r] =>
        ∀ nk : Nat, k = .code (nk : Int) →
          ∃ n : Nat, r = .code ((nk + n : Nat) : Int) ∧ ForallArity e n
    | _ => True
  have hall : M Γ (.app "forall-arity" [e, k, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "forall-arity"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "forall-arity"
          · subst hh
            cases args with
            | cons e r1 =>
                cases r1 with
                | cons k r2 =>
                    cases r2 with
                    | cons r nil_ =>
                        cases nil_ with
                        | nil =>
                            intro nk hnk
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [95, 96]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                              have hsc := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                              have hhold1 : ∀ q ∈ ps1, PremHoldsCtx M Γ' q :=
                                fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq)
                              obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp1 hhold1
                              have hc1 : e = .app "Pi" [hoSW τ 0 (.loc 5),
                                  .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact hce.1
                              have hc2 : k = hoSW τ 0 (.loc 0) := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact hce.2.1
                              have hc3 : r = hoSW τ 0 (.loc 4) := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact hce.2.2
                              simp only [List.map_cons, List.map_nil] at hsc
                              obtain ⟨na, hna, hk1, _⟩ := nat_succ_sound hS hΓ' hsc
                              have heqn : nk = na := code_nat_inj (hnk.symm.trans (hc2.trans hna))
                              subst heqn
                              obtain ⟨k0, hbk0, hk0L⟩ := exists_fresh_above bound L
                              have h0 := hL k0 hbk0 hk0L
                              dsimp only [M] at h0
                              simp only [List.map_cons, List.map_nil,
                                hoSW_updLoc_ne (by omega : 1 ≠ 2),
                                hoSW_updLoc_ne (by omega : 4 ≠ 2)] at h0
                              obtain ⟨n, hrn, _⟩ := h0 hΓ' (nk + 1) hk1
                              refine ⟨n + 1, ?_, ?_⟩
                              · rw [hc3, hrn]; congr 1; omega
                              · rw [hc1]
                                refine .pi (L ++ List.range bound) fun k' hk' => ?_
                                have hbk' : bound ≤ k' := Nat.le_of_not_lt fun hlt => hk' (List.mem_append_right _ (List.mem_range.mpr hlt))
                                have hk'L : k' ∉ L := fun hm => hk' (List.mem_append_left _ hm)
                                have hk'h := hL k' hbk' hk'L
                                dsimp only [M] at hk'h
                                simp only [List.map_cons, List.map_nil,
                                  hoSW_updLoc_ne (by omega : 1 ≠ 2),
                                  hoSW_updLoc_ne (by omega : 4 ≠ 2)] at hk'h
                                obtain ⟨n', hrn', hfa'⟩ := hk'h hΓ' (nk + 1) hk1
                                have heqn' : n' = n := by
                                  have := code_nat_inj (hrn'.symm.trans hrn); omega
                                subst heqn'
                                rw [openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 2)]
                                exact hfa'
                            · obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨hnd, _⟩ := inv_prem_neq hpi
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              obtain ⟨v, _, hv, _, hnm, _, hnorm, htxt⟩ := inv_hoSW_loc hwf (by decide : 0 < 4)
                              have hmask := (hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 96).isWild)
                                (τ := τ) 0 (.loc 0) (by decide)).trans hv
                              dsimp only [ruleAt, lpRulesPart9] at hmask
                              rw [hmask, mask_app2_w (by decide) (by decide) (by decide)] at hnd
                              refine ⟨0, by rw [hce.2.2, ← hce.2.1, hnk, Nat.add_zero], .stop fun d b => ?_⟩
                              rw [hce.1.trans hv]
                              exact hoDiffers_ne_app2 (by decide) hnd (by decide) (by decide) hnm hnorm htxt d b
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ nk hk

/-! ## 3. Post-Restoration `_nested.*` Absence (`14` rules: `110..123`) -/

/-- Convenience shorthand for the 9-constructor negation certified by `is-expr-var`. -/
def IsExprVar (x : TTerm) : Prop :=
  (∀ u, x ≠ .app "Sort" [u]) ∧
  (∀ c us, x ≠ .app "Const" [c, us]) ∧
  (∀ f a, x ≠ .app "App" [f, a]) ∧
  (∀ d b, x ≠ .app "Lam" [d, b]) ∧
  (∀ d b, x ≠ .app "Pi" [d, b]) ∧
  (∀ d v b, x ≠ .app "Let" [d, v, b]) ∧
  (∀ n, x ≠ .app "NatLit" [n]) ∧
  (∀ s, x ≠ .app "StrLit" [s]) ∧
  (∀ I i s, x ≠ .app "Proj" [I, i, s])

/-- Cofinite absence of any `_nested.*` constant or structure-projection type name anywhere in a term. -/
inductive TmNoNested : TTerm → Prop
  | sort (u : TTerm) : TmNoNested (.app "Sort" [u])
  | natLit (n : TTerm) : TmNoNested (.app "NatLit" [n])
  | strLit (s : TTerm) : TmNoNested (.app "StrLit" [s])
  | var {x : TTerm} : IsExprVar x → TmNoNested x
  | const {c us : TTerm} :
      (∀ kc, toKName? c = some kc → isNestedAuxName kc = false) →
      TmNoNested (.app "Const" [c, us])
  | app {f a : TTerm} : TmNoNested f → TmNoNested a → TmNoNested (.app "App" [f, a])
  | lam {d b : TTerm} : TmNoNested d → (L : List Nat) →
      (∀ k, k ∉ L → TmNoNested (openLam b (freshAtom k))) →
      TmNoNested (.app "Lam" [d, .lam b])
  | pi {d b : TTerm} : TmNoNested d → (L : List Nat) →
      (∀ k, k ∉ L → TmNoNested (openLam b (freshAtom k))) →
      TmNoNested (.app "Pi" [d, .lam b])
  | letE {d v b : TTerm} : TmNoNested d → TmNoNested v → (L : List Nat) →
      (∀ k, k ∉ L → TmNoNested (openLam b (freshAtom k))) →
      TmNoNested (.app "Let" [d, v, .lam b])
  | proj {I i s : TTerm} :
      (∀ kI, toKName? I = some kI → isNestedAuxName kI = false) →
      TmNoNested s → TmNoNested (.app "Proj" [I, i, s])

/-- Exact soundness of `tm-no-nested-const` (`10` rules `tnnc/sort..tnnc/proj`, `110..119`). -/
theorem tm_no_nested_const_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {e : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "tm-no-nested-const" [e])) :
    TmNoNested e := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "tm-no-nested-const" [e] => TmNoNested e
    | _ => True
  have hall : M Γ (.app "tm-no-nested-const" [e]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "tm-no-nested-const"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "tm-no-nested-const"
          · subst hh
            cases args with
            | cons e nil_ =>
                cases nil_ with
                | nil =>
                    obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [110, 111, 112, 113, 114, 115, 116, 117, 118, 119])
                      (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart9] at hrM
                    rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · -- tnnc/sort
                      obtain ⟨_, τ, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rw [hce]; exact .sort _
                    · -- tnnc/nat
                      obtain ⟨_, τ, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rw [hce]; exact .natLit _
                    · -- tnnc/str
                      obtain ⟨_, τ, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      rw [hce]; exact .strLit _
                    · -- tnnc/var
                      obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                      have hv := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hv
                      rw [hce]; exact .var (is_expr_var_sound hS hΓ' hv)
                    · -- tnnc/const
                      obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                      have hf := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hf
                      rw [hce]; exact .const (fun kc hkc => nm_is_nested_aux_ff hS hΓ' hkc hf)
                    · -- tnnc/app
                      obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                      have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih1 ih2
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                      rw [hce]; exact .app (ih1 hΓ') (ih2 hΓ')
                    · -- tnnc/lam
                      obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ihd
                      obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp1
                        (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                      have hc : e = .app "Lam" [hoSW τ 0 (.loc 0),
                          .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] := by
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact hce
                      simp only [List.map_cons, List.map_nil] at ihd
                      rw [hc]
                      refine .lam (ihd hΓ') (L ++ List.range bound) fun k hk => ?_
                      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                      have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                      have hb := hL k hbk hkL
                      dsimp only [M] at hb; simp only [List.map_cons, List.map_nil] at hb
                      rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 1)]
                      exact hb hΓ'
                    · -- tnnc/pi
                      obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ihd
                      obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp1
                        (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                      have hc : e = .app "Pi" [hoSW τ 0 (.loc 0),
                          .lam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0]))] := by
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact hce
                      simp only [List.map_cons, List.map_nil] at ihd
                      rw [hc]
                      refine .pi (ihd hΓ') (L ++ List.range bound) fun k hk => ?_
                      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                      have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                      have hb := hL k hbk hkL
                      dsimp only [M] at hb; simp only [List.map_cons, List.map_nil] at hb
                      rw [openLam_hoSW_eta_updLoc τ (by omega : 2 ≠ 1)]
                      exact hb hΓ'
                    · -- tnnc/let
                      obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                      have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                      have ihv := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_self))
                      dsimp only [PremHoldsCtx, M] at ihd ihv
                      obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                        (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_of_mem _ hq)))
                      have hc : e = .app "Let" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1),
                          .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))] := by
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact hce
                      simp only [List.map_cons, List.map_nil] at ihd ihv
                      rw [hc]
                      refine .letE (ihd hΓ') (ihv hΓ') (L ++ List.range bound) fun k hk => ?_
                      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                      have hkL : k ∉ L := fun hm => hk (List.mem_append_left _ hm)
                      have hb := hL k hbk hkL
                      dsimp only [M] at hb; simp only [List.map_cons, List.map_nil] at hb
                      rw [openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 2)]
                      exact hb hΓ'
                    · -- tnnc/proj
                      obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have hf := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hf ih
                      rw [hce]
                      exact .proj (fun kI hkI => nm_is_nested_aux_ff hS hΓ' hkI hf) (ih hΓ')
                | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-- Exact soundness of `rrs-no-nested-const` (`rrnnc/nil`, `rrnnc/cons`, `120, 121`). -/
theorem rrs_no_nested_const_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {rs : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "rrs-no-nested-const" [rs])) :
    ∃ rsL : List TTerm, toTList? rs = some rsL ∧
      ∀ rr ∈ rsL, ∃ c nf rhs, rr = .app "rec-rule" [c, nf, rhs] ∧
        (∀ kc, toKName? c = some kc → isNestedAuxName kc = false) ∧ TmNoNested rhs := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "rrs-no-nested-const" [rs] =>
        ∃ rsL : List TTerm, toTList? rs = some rsL ∧
          ∀ rr ∈ rsL, ∃ c nf rhs, rr = .app "rec-rule" [c, nf, rhs] ∧
            (∀ kc, toKName? c = some kc → isNestedAuxName kc = false) ∧ TmNoNested rhs
    | _ => True
  have hall : M Γ (.app "rrs-no-nested-const" [rs]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "rrs-no-nested-const"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "rrs-no-nested-const"
          · subst hh
            cases args with
            | cons rs nil_ =>
                cases nil_ with
                | nil =>
                    obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [120, 121]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart9] at hrM
                    rcases hrM with rfl | rfl
                    · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      exact ⟨[], by rw [hce]; rfl, fun _ h => nomatch h⟩
                    · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                      obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                      rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                      have hc := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      have hrhs := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                      have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hc hrhs ih
                      obtain ⟨tl, htl, hok⟩ := ih hΓ'
                      refine ⟨.app "rec-rule" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 3),
                                hoSWKey τ 0 (.vLocal 1)] :: tl,
                        by rw [hce]; simp [toTList?, htl], fun rr hrr => ?_⟩
                      rcases List.mem_cons.mp hrr with rfl | hmem
                      · exact ⟨_, _, _, rfl, fun kc hkc => nm_is_nested_aux_ff hS hΓ' hkc hc,
                          tm_no_nested_const_sound hS hΓ' hrhs⟩
                      · exact hok rr hmem
                | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-- Exact soundness of `recs-no-nested-const` (`rnnc/nil`, `rnnc/cons`, `122, 123`):
    every returned recursor entry has non-`_nested` name, `_nested`-free type, and all
    recursor rules have non-`_nested` constructor names and `_nested`-free RHSs. -/
theorem recs_no_nested_const_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {rs : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "recs-no-nested-const" [rs])) :
    ∃ rsL : List TTerm, toTList? rs = some rsL ∧
      ∀ recE ∈ rsL, ∃ nm lps ty shp rls kf iu rlsL,
        recE = .app "rec-entry" [.app "ihdr" [nm, lps, ty], shp, .app "rbody" [rls, kf, iu]] ∧
        (∀ kn, toKName? nm = some kn → isNestedAuxName kn = false) ∧
        TmNoNested ty ∧
        toTList? rls = some rlsL ∧
        ∀ rr ∈ rlsL, ∃ c nf rhs, rr = .app "rec-rule" [c, nf, rhs] ∧
          (∀ kc, toKName? c = some kc → isNestedAuxName kc = false) ∧ TmNoNested rhs := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "recs-no-nested-const" [rs] =>
        ∃ rsL : List TTerm, toTList? rs = some rsL ∧
          ∀ recE ∈ rsL, ∃ nm lps ty shp rls kf iu rlsL,
            recE = .app "rec-entry" [.app "ihdr" [nm, lps, ty], shp, .app "rbody" [rls, kf, iu]] ∧
            (∀ kn, toKName? nm = some kn → isNestedAuxName kn = false) ∧
            TmNoNested ty ∧
            toTList? rls = some rlsL ∧
            ∀ rr ∈ rlsL, ∃ c nf rhs, rr = .app "rec-rule" [c, nf, rhs] ∧
              (∀ kc, toKName? c = some kc → isNestedAuxName kc = false) ∧ TmNoNested rhs
    | _ => True
  have hall : M Γ (.app "recs-no-nested-const" [rs]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "recs-no-nested-const"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "recs-no-nested-const"
          · subst hh
            cases args with
            | cons rs nil_ =>
                cases nil_ with
                | nil =>
                    obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [122, 123]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart9] at hrM
                    rcases hrM with rfl | rfl
                    · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      exact ⟨[], by rw [hce]; rfl, fun _ h => nomatch h⟩
                    · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                      obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
                      obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hp3
                      rw [inv_prem_nil hnil] at hps4; rw [hps4] at hps3
                      rw [hps3] at hps2; rw [hps2] at hps1
                      have hnm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      have hty := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                      have hrls := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                      have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                      dsimp only [PremHoldsCtx, M] at ih
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hnm hty hrls ih
                      obtain ⟨tl, htl, hok⟩ := ih hΓ'
                      obtain ⟨rlsL, hrlsL, hrok⟩ := rrs_no_nested_const_sound hS hΓ' hrls
                      refine ⟨.app "rec-entry" [.app "ihdr" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 4),
                                hoSWKey τ 0 (.vLocal 1)], hoSWKey τ 0 (.vLocal 5),
                                .app "rbody" [hoSWKey τ 0 (.vLocal 2), hoSWKey τ 0 (.vLocal 6),
                                  hoSWKey τ 0 (.vLocal 7)]] :: tl,
                        by rw [hce]; simp [toTList?, htl], fun recE hrec => ?_⟩
                      rcases List.mem_cons.mp hrec with rfl | hmem
                      · exact ⟨_, _, _, _, _, _, _, rlsL, rfl,
                          fun kn hkn => nm_is_nested_aux_ff hS hΓ' hkn hnm,
                          tm_no_nested_const_sound hS hΓ' hty, hrlsL, hrok⟩
                      · exact hok recE hmem
                | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ

/-! ## 4. Generic Binder-Closing Traversal (`19` rules: `124..142`) -/

/-- Exact soundness of `list-peek` (`lpk/nil`, `lpk/cons`, `124, 125`). -/
theorem list_peek_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {xs tg h t : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "list-peek" [xs, tg, h, t])) :
    (xs = .app "nil" [] ∧ tg = .code 0 ∧ h = .app "unit" [] ∧ t = .app "unit" []) ∨
    (xs = .app "cons" [h, t] ∧ tg = .code 1) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part9 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [124, 125]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart9] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr ⟨by rw [hce.1, hce.2.2.1, hce.2.2.2], hce.2.1⟩

/-- Exact soundness of `split-item` (`si/rec..si/naux`, `126..130`). -/
theorem split_item_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {k x m a b : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "split-item" [k, x, m, a, b])) :
    (k = .code 0 ∧ ∃ nm lps shp kf iu,
      x = .app "rec-entry" [.app "ihdr" [nm, lps, a], shp, .app "rbody" [b, kf, iu]] ∧
      m = .app "pair" [.app "triple" [nm, lps, shp], .app "pair" [kf, iu]]) ∨
    (k = .code 1 ∧ ∃ c nf,
      x = .app "rec-rule" [c, nf, a] ∧ m = .app "pair" [c, nf] ∧ b = .app "unit" []) ∨
    (k = .code 2 ∧ x = .app "raw-ctor" [m, a] ∧ b = .app "unit" []) ∨
    (k = .code 3 ∧ x = .app "raw-ind" [m, a, b]) ∨
    (k = .code 4 ∧ ∃ nm o,
      x = .app "pair" [nm, .app "pair" [a, o]] ∧ m = .app "pair" [nm, o] ∧ b = .app "unit" []) := by
  obtain ⟨rl, hrM, _, hi, hceq, _⟩ := inv_part9 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [126, 127, 128, 129, 130]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart9] at hrM
  rcases hrM with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inl ⟨hce.1, _, _, _, _, _, by rw [hce.2.1, ← hce.2.2.2.1, ← hce.2.2.2.2], hce.2.2.1⟩
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inl ⟨hce.1, _, _, by rw [hce.2.1, ← hce.2.2.2.1], hce.2.2.1, hce.2.2.2.2⟩)
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inl ⟨hce.1, by rw [hce.2.1, ← hce.2.2.1, ← hce.2.2.2.1], hce.2.2.2.2⟩))
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inr (.inl ⟨hce.1, by rw [hce.2.1, ← hce.2.2.1, ← hce.2.2.2.1, ← hce.2.2.2.2]⟩)))
  · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact .inr (.inr (.inr (.inr ⟨hce.1, _, _, by rw [hce.2.1, ← hce.2.2.2.1], hce.2.2.1, hce.2.2.2.2⟩)))

mutual
/-- Cofinite binder-closing relation for `wrap-list-bind`. -/
inductive WrapListRel : TTerm → TTerm → TTerm → TTerm → Prop
  | nil {k D body : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L → openLam body (freshAtom x) = .app "nil" []) →
      WrapListRel k D (.lam body) (.app "nil" [])
  | cons {k D body hb tb h' t' : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam body (freshAtom x) = .app "cons" [openLam hb (freshAtom x), openLam tb (freshAtom x)]) →
      WrapItemRel k D (.lam hb) h' →
      WrapListRel k D (.lam tb) t' →
      WrapListRel k D (.lam body) (.app "cons" [h', t'])

/-- Cofinite binder-closing relation for `wrap-item` (`0=rec, 1=rec-rule, 2=raw-ctor, 3=raw-ind, 4=naux`). -/
inductive WrapItemRel : TTerm → TTerm → TTerm → TTerm → Prop
  | recE {D hb nm lps shp kf iu tyb rlsb rls' : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam hb (freshAtom x) =
          .app "rec-entry" [.app "ihdr" [nm, lps, openLam tyb (freshAtom x)],
                            shp, .app "rbody" [openLam rlsb (freshAtom x), kf, iu]]) →
      WrapListRel (.code 1) D (.lam rlsb) rls' →
      WrapItemRel (.code 0) D (.lam hb)
        (.app "rec-entry" [.app "ihdr" [nm, lps, .app "Pi" [D, .lam tyb]],
                           shp, .app "rbody" [rls', kf, iu]])
  | recRule {D hb c nf rhsb : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam hb (freshAtom x) = .app "rec-rule" [c, nf, openLam rhsb (freshAtom x)]) →
      WrapItemRel (.code 1) D (.lam hb) (.app "rec-rule" [c, nf, .app "Lam" [D, .lam rhsb]])
  | rawCtor {D hb cn tyb : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam hb (freshAtom x) = .app "raw-ctor" [cn, openLam tyb (freshAtom x)]) →
      WrapItemRel (.code 2) D (.lam hb) (.app "raw-ctor" [cn, .app "Pi" [D, .lam tyb]])
  | rawInd {D hb nm tyb csb cs' : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam hb (freshAtom x) =
          .app "raw-ind" [nm, openLam tyb (freshAtom x), openLam csb (freshAtom x)]) →
      WrapListRel (.code 2) D (.lam csb) cs' →
      WrapItemRel (.code 3) D (.lam hb) (.app "raw-ind" [nm, .app "Pi" [D, .lam tyb], cs'])
  | naux {D hb nm o ipb : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam hb (freshAtom x) = .app "pair" [nm, .app "pair" [openLam ipb (freshAtom x), o]]) →
      WrapItemRel (.code 4) D (.lam hb) (.app "pair" [nm, .app "pair" [.app "pabs" [.lam ipb], o]])
end

private theorem wrap_mutual_sound {maxNat store} (hS : StoreHeadsOnly store) :
    ∀ {Γ j}, SDerivable (LeanTheory maxNat store) Γ j → CtxOnlyFamHeads Γ →
      match j with
      | .app "wrap-list-bind" [k, D, xs, out] => WrapListRel k D xs out
      | .app "wlb-k" [tg, k, D, hf, tf, out] =>
          (tg = .code 0 ∧ out = .app "nil" []) ∨
          (tg = .code 1 ∧ ∃ h' t', out = .app "cons" [h', t'] ∧
            WrapItemRel k D hf h' ∧ WrapListRel k D tf t')
      | .app "wrap-item" [k, D, hf, out] => WrapItemRel k D hf out
      | _ => True := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "wrap-list-bind" [k, D, xs, out] => WrapListRel k D xs out
    | .app "wlb-k" [tg, k, D, hf, tf, out] =>
        (tg = .code 0 ∧ out = .app "nil" []) ∨
        (tg = .code 1 ∧ ∃ h' t', out = .app "cons" [h', t'] ∧
          WrapItemRel k D hf h' ∧ WrapListRel k D tf t')
    | .app "wrap-item" [k, D, hf, out] => WrapItemRel k D hf out
    | _ => True
  intro Γ j hd
  exact sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases h1 : h = "wrap-list-bind"
          · subst h1; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · by_cases h2 : h = "wlb-k"
            · subst h2; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
            · by_cases h3 : h = "wrap-item"
              · subst h3; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
              · simp [h1, h2, h3]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases h1 : h = "wrap-list-bind"
          · subst h1
            cases args with
            | cons k r1 => cases r1 with
              | cons D r2 => cases r2 with
                | cons xs r3 => cases r3 with
                  | cons out nil_ => cases nil_ with
                    | nil =>
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [131]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
                        subst hrM; dsimp only [ruleAt, lpRulesPart9] at hi
                        obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
                        generalize hprems_ : inst.prems = psAll_ at hpi hp hhold
                        cases hpi with
                        | cons _ hrest =>
                            obtain ⟨ps2', hps2', hnil'⟩ := inv_prem_atom hrest
                            rw [inv_prem_nil hnil'] at hps2'
                            have ih := hhold _ (List.mem_append_right _ (hps2' ▸ List.mem_cons_self))
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [List.map_cons, List.map_nil] at ih
                            have hc : k = hoSW τ 0 (.loc 5) ∧ D = hoSW τ 0 (.loc 6) ∧
                                xs = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                out = hoSW τ 0 (.loc 7) := by
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                            rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                            have hwres := ih hΓ'
                            rcases hwres with ⟨htg, hout⟩ | ⟨htg, h', t', hout, hwi, hwl⟩
                            · rw [hout]
                              refine .nil ⟨L ++ List.range bound, fun x hx => ?_⟩
                              have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                              have hxL : x ∉ L := fun hm => hx (List.mem_append_left _ hm)
                              have hpk := hL x hbx hxL
                              simp only [List.map_cons, List.map_nil,
                                hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hpk
                              rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0)]
                              rcases list_peek_sound hS hΓ' hpk with ⟨hxs, _, _, _⟩ | ⟨_, htg1⟩
                              · exact hxs
                              · rw [htg] at htg1; cases htg1
                            · rw [hout]
                              refine .cons ⟨L ++ List.range bound, fun x hx => ?_⟩ hwi hwl
                              have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                              have hxL : x ∉ L := fun hm => hx (List.mem_append_left _ hm)
                              have hpk := hL x hbx hxL
                              simp only [List.map_cons, List.map_nil,
                                hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hpk
                              rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                  openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 0),
                                  openLam_hoSW_eta_updLoc τ (by omega : 4 ≠ 0)]
                              rcases list_peek_sound hS hΓ' hpk with ⟨_, htg0, _, _⟩ | ⟨hxs, _⟩
                              · rw [htg] at htg0; cases htg0
                              · exact hxs
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · by_cases h2 : h = "wlb-k"
            · subst h2
              cases args with
              | cons tg r1 => cases r1 with
                | cons k r2 => cases r2 with
                  | cons D r3 => cases r3 with
                    | cons hf r4 => cases r4 with
                      | cons tf r5 => cases r5 with
                        | cons out nil_ => cases nil_ with
                          | nil =>
                              obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                (by decide) (by decide) (ks := [132, 133]) (by decide)
                              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                              dsimp only [ruleAt, lpRulesPart9] at hrM
                              rcases hrM with rfl | rfl
                              · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact .inl ⟨hce.1, hce.2.2.2.2.2⟩
                              · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                                rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                                have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                                have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                                dsimp only [PremHoldsCtx, M] at ih1 ih2
                                simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                                rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                exact .inr ⟨rfl, _, _, rfl, ih1 hΓ', ih2 hΓ'⟩
                          | cons _ _ => trivial
                        | nil => trivial
                      | nil => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            · by_cases h3 : h = "wrap-item"
              · subst h3
                cases args with
                | cons k r1 => cases r1 with
                  | cons D r2 => cases r2 with
                    | cons hf r3 => cases r3 with
                      | cons out nil_ => cases nil_ with
                        | nil =>
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [134, 135, 136, 137, 138]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl | rfl | rfl | rfl
                            · -- wi/rec (k=0)
                              obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
                              generalize hprems_ : inst.prems = psAll_ at hpi hp hhold
                              cases hpi with
                              | cons _ hrest =>
                                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hrest
                                  rw [inv_prem_nil hnil] at hps2
                                  have ih := hhold _ (List.mem_append_right _ (hps2 ▸ List.mem_cons_self))
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [List.map_cons, List.map_nil] at ih
                                  have hc : k = .code 0 ∧ D = hoSW τ 0 (.loc 9) ∧
                                      hf = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                      out = .app "rec-entry" [
                                        .app "ihdr" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3),
                                          .app "Pi" [hoSW τ 0 (.loc 9), .lam (hoSW τ 1 (.app "@apply" [.loc 7, .bvar 0]))]],
                                        hoSW τ 0 (.loc 4),
                                        .app "rbody" [hoSW τ 0 (.loc 10), hoSW τ 0 (.loc 5), hoSW τ 0 (.loc 6)]] := by
                                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                    exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                                  rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                                  refine .recE ⟨L ++ List.range bound, fun x hx => ?_⟩ (ih hΓ')
                                  have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                                  have hsp := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                                  simp only [List.map_cons, List.map_nil] at hsp
                                  have hsp' := split_item_sound hS hΓ' hsp
                                  rcases hsp' with ⟨_, nm, lps, shp, kf, iu, hxe, hme⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
                                  · simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hme
                                    simp only [hoSWKey,
                                      updLoc_vLocal_ne (by omega : 2 ≠ 0),
                                      updLoc_vLocal_ne (by omega : 3 ≠ 0),
                                      updLoc_vLocal_ne (by omega : 4 ≠ 0),
                                      updLoc_vLocal_ne (by omega : 5 ≠ 0),
                                      updLoc_vLocal_ne (by omega : 6 ≠ 0)] at hme
                                    rcases hme with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
                                    rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                        openLam_hoSW_eta_updLoc τ (by omega : 7 ≠ 0),
                                        openLam_hoSW_eta_updLoc τ (by omega : 8 ≠ 0)]
                                    exact hxe
                                  · cases h0
                                  · cases h0
                                  · cases h0
                                  · cases h0
                            · -- wi/rr (k=1)
                              obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
                              have hc : k = .code 1 ∧ D = hoSW τ 0 (.loc 6) ∧
                                  hf = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                  out = .app "rec-rule" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3),
                                    .app "Lam" [hoSW τ 0 (.loc 6), .lam (hoSW τ 1 (.app "@apply" [.loc 4, .bvar 0]))]] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                              rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                              refine .recRule ⟨L ++ List.range bound, fun x hx => ?_⟩
                              have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                              have hsp := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                              simp only [List.map_cons, List.map_nil] at hsp
                              rcases split_item_sound hS hΓ' hsp with ⟨h0, _⟩ | ⟨_, c, nf, hxe, hme, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
                              · cases h0
                              · simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true, hoSWKey,
                                  updLoc_vLocal_ne (by omega : 2 ≠ 0),
                                  updLoc_vLocal_ne (by omega : 3 ≠ 0)] at hme
                                rcases hme with ⟨rfl, rfl⟩
                                rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 4 ≠ 0)]
                                exact hxe
                              · cases h0
                              · cases h0
                              · cases h0
                            · -- wi/ctor (k=2)
                              obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
                              have hc : k = .code 2 ∧ D = hoSW τ 0 (.loc 5) ∧
                                  hf = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                  out = .app "raw-ctor" [hoSW τ 0 (.loc 2),
                                    .app "Pi" [hoSW τ 0 (.loc 5), .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))]] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                              rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                              refine .rawCtor ⟨L ++ List.range bound, fun x hx => ?_⟩
                              have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                              have hsp := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                              simp only [List.map_cons, List.map_nil,
                                hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hsp
                              rcases split_item_sound hS hΓ' hsp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hxe, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
                              · cases h0
                              · cases h0
                              · rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 0)]
                                exact hxe
                              · cases h0
                              · cases h0
                            · -- wi/ind (k=3)
                              obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
                              generalize hprems_ : inst.prems = psAll_ at hpi hp hhold
                              cases hpi with
                              | cons _ hrest =>
                                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hrest
                                  rw [inv_prem_nil hnil] at hps2
                                  have ih := hhold _ (List.mem_append_right _ (hps2 ▸ List.mem_cons_self))
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [List.map_cons, List.map_nil] at ih
                                  have hc : k = .code 3 ∧ D = hoSW τ 0 (.loc 5) ∧
                                      hf = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                      out = .app "raw-ind" [hoSW τ 0 (.loc 2),
                                        .app "Pi" [hoSW τ 0 (.loc 5), .lam (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0]))],
                                        hoSW τ 0 (.loc 6)] := by
                                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                    exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                                  rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                                  refine .rawInd ⟨L ++ List.range bound, fun x hx => ?_⟩ (ih hΓ')
                                  have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                                  have hsp := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                                  simp only [List.map_cons, List.map_nil,
                                    hoSW_updLoc_ne (by omega : 2 ≠ 0)] at hsp
                                  rcases split_item_sound hS hΓ' hsp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hxe⟩ | ⟨h0, _⟩
                                  · cases h0
                                  · cases h0
                                  · cases h0
                                  · rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                        openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 0),
                                        openLam_hoSW_eta_updLoc τ (by omega : 4 ≠ 0)]
                                    exact hxe
                                  · cases h0
                            · -- wi/naux (k=4)
                              obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi (sprem_to_holds hp)
                              have hc : k = .code 4 ∧ D = hoSW τ 0 (.loc 6) ∧
                                  hf = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                  out = .app "pair" [hoSW τ 0 (.loc 2),
                                    .app "pair" [.app "pabs" [.lam (hoSW τ 1 (.app "@apply" [.loc 4, .bvar 0]))],
                                      hoSW τ 0 (.loc 3)]] := by
                                simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2⟩
                              rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                              refine .naux ⟨L ++ List.range bound, fun x hx => ?_⟩
                              have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                              have hsp := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                              simp only [List.map_cons, List.map_nil] at hsp
                              rcases split_item_sound hS hΓ' hsp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, nm, o, hxe, hme, _⟩
                              · cases h0
                              · cases h0
                              · cases h0
                              · cases h0
                              · simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true, hoSWKey,
                                  updLoc_vLocal_ne (by omega : 2 ≠ 0),
                                  updLoc_vLocal_ne (by omega : 3 ≠ 0)] at hme
                                rcases hme with ⟨rfl, rfl⟩
                                rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 4 ≠ 0)]
                                exact hxe
                        | cons _ _ => trivial
                      | nil => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              · simp [h1, h2, h3]
      | _ => trivial) hd

theorem wrap_list_bind_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {k D xs out : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "wrap-list-bind" [k, D, xs, out])) :
    WrapListRel k D xs out :=
  wrap_mutual_sound hS hd hΓ

theorem wrap_item_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {k D hf out : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "wrap-item" [k, D, hf, out])) :
    WrapItemRel k D hf out :=
  wrap_mutual_sound hS hd hΓ

/-- Cofinite constructor-domain wrapping relation (`wrap-ctors-doms`). -/
inductive WrapCtorsDomsRel : List TTerm → TTerm → TTerm → Prop
  | nil (body : TTerm) : WrapCtorsDomsRel [] (.lam body) (.app "nil" [])
  | cons {d : TTerm} {ds : List TTerm} {csb tb cn tyb t' : TTerm} :
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam csb (freshAtom x) =
          .app "cons" [.app "raw-ctor" [cn, openLam tyb (freshAtom x)], openLam tb (freshAtom x)]) →
      WrapCtorsDomsRel ds (.lam tb) t' →
      WrapCtorsDomsRel (d :: ds) (.lam csb)
        (.app "cons" [.app "raw-ctor" [cn, .app "Pi" [d, .lam tyb]], t'])

/-- Exact soundness of `wrap-ctors-doms` (`wcd/nil`, `wcd/cons`, `141, 142`). -/
theorem wrap_ctors_doms_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {ds cs out : TTerm} {dsL : List TTerm}
    (hds : toTList? ds = some dsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "wrap-ctors-doms" [ds, cs, out])) :
    WrapCtorsDomsRel dsL cs out := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "wrap-ctors-doms" [ds, cs, out] =>
        ∀ dsL, toTList? ds = some dsL → WrapCtorsDomsRel dsL cs out
    | _ => True
  have hall : M Γ (.app "wrap-ctors-doms" [ds, cs, out]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "wrap-ctors-doms"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "wrap-ctors-doms"
          · subst hh
            cases args with
            | cons ds r1 => cases r1 with
              | cons cs r2 => cases r2 with
                | cons out nil_ => cases nil_ with
                  | nil =>
                      intro dsL hdsL
                      obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [141, 142]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart9] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, τ, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rw [hce.1] at hdsL; simp [toTList?] at hdsL; subst hdsL
                        rw [hce.2.1, hce.2.2]; exact .nil _
                      · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom2 hpi (sprem_to_holds hp)
                        generalize hprems_ : inst.prems = psAll_ at hpi hp hhold
                        cases hpi with
                        | cons _ hrest =>
                            obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hrest
                            rw [inv_prem_nil hnil] at hps2
                            have ih := hhold _ (List.mem_append_right _ (hps2 ▸ List.mem_cons_self))
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [List.map_cons, List.map_nil] at ih
                            have hc : ds = .app "cons" [hoSW τ 0 (.loc 9), hoSW τ 0 (.loc 7)] ∧
                                cs = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                out = .app "cons" [.app "raw-ctor" [hoSW τ 0 (.loc 4),
                                  .app "Pi" [hoSW τ 0 (.loc 9), .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))]],
                                  hoSW τ 0 (.loc 8)] := by
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              exact ⟨hce.1, hce.2.1, hce.2.2⟩
                            rcases hc with ⟨hc1, rfl, rfl⟩
                            rw [hc1] at hdsL; simp only [toTList?, Option.map_eq_some_iff] at hdsL
                            obtain ⟨tl, htl, rfl⟩ := hdsL
                            refine .cons ⟨L ++ List.range bound, fun x hx => ?_⟩ (ih hΓ' tl htl)
                            have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                            obtain ⟨hpk, hsp⟩ := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                            simp only [List.map_cons, List.map_nil,
                              hoSW_updLoc_ne (by omega : 2 ≠ 0),
                              hoSW_updLoc_ne (by omega : 4 ≠ 0)] at hpk hsp
                            rcases list_peek_sound hS hΓ' hpk with ⟨_, h0, _, _⟩ | ⟨hxs, _⟩
                            · cases h0
                            · rcases split_item_sound hS hΓ' hsp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hhe, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
                              · cases h0
                              · cases h0
                              · rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 0)]
                                rw [hxs, hhe]
                              · cases h0
                              · cases h0
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ dsL hds

/-- Cofinite inductive-block constructor-domain wrapping relation (`wrap-uind-doms`). -/
inductive WrapUIndDomsRel : List TTerm → TTerm → TTerm → Prop
  | nil (body : TTerm) : WrapUIndDomsRel [] (.lam body) (.app "nil" [])
  | cons {ds : TTerm} {dsL : List TTerm} {dss : List TTerm} {tsb rb n ty csb cs' r' : TTerm} :
      toTList? ds = some dsL →
      (∃ L : List Nat, ∀ x, x ∉ L →
        openLam tsb (freshAtom x) =
          .app "cons" [.app "raw-ind" [n, ty, openLam csb (freshAtom x)], openLam rb (freshAtom x)]) →
      WrapCtorsDomsRel dsL (.lam csb) cs' →
      WrapUIndDomsRel dss (.lam rb) r' →
      WrapUIndDomsRel (ds :: dss) (.lam tsb) (.app "cons" [.app "raw-ind" [n, ty, cs'], r'])

/-- Exact soundness of `wrap-uind-doms` (`wud/nil`, `wud/cons`, `139, 140`). -/
theorem wrap_uind_doms_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {dss ts out : TTerm} {dssL : List TTerm}
    (hdss : toTList? dss = some dssL)
    (heach : ∀ ds ∈ dssL, ∃ dsL, toTList? ds = some dsL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "wrap-uind-doms" [dss, ts, out])) :
    WrapUIndDomsRel dssL ts out := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "wrap-uind-doms" [dss, ts, out] =>
        ∀ dssL, toTList? dss = some dssL →
          (∀ ds ∈ dssL, ∃ dsL, toTList? ds = some dsL) →
          WrapUIndDomsRel dssL ts out
    | _ => True
  have hall : M Γ (.app "wrap-uind-doms" [dss, ts, out]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "wrap-uind-doms"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "wrap-uind-doms"
          · subst hh
            cases args with
            | cons dss r1 => cases r1 with
              | cons ts r2 => cases r2 with
                | cons out nil_ => cases nil_ with
                  | nil =>
                      intro dssL hdssL he
                      obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [139, 140]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart9] at hrM
                      rcases hrM with rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rw [hce.1] at hdssL; simp [toTList?] at hdssL; subst hdssL
                        rw [hce.2.1, hce.2.2]; exact .nil _
                      · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom2 hpi (sprem_to_holds hp)
                        generalize hprems_ : inst.prems = psAll_ at hpi hp hhold
                        cases hpi with
                        | cons _ hrest =>
                            obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hrest
                            obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                            rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2
                            have hcd := sprem_req (hp _ (List.mem_append_right _ (hps2 ▸ List.mem_cons_self)))
                            have ih := hhold _ (List.mem_append_right _ (hps2 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [List.map_cons, List.map_nil] at hcd ih
                            have hc : dss = .app "cons" [hoSW τ 0 (.loc 7), hoSW τ 0 (.loc 9)] ∧
                                ts = .lam (hoSW τ 1 (.app "@apply" [.loc 1, .bvar 0])) ∧
                                out = .app "cons" [.app "raw-ind" [hoSW τ 0 (.loc 4), hoSW τ 0 (.loc 5),
                                  hoSW τ 0 (.loc 8)], hoSW τ 0 (.loc 10)] := by
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              exact ⟨hce.1, hce.2.1, hce.2.2⟩
                            rcases hc with ⟨hc1, rfl, rfl⟩
                            rw [hc1] at hdssL; simp only [toTList?, Option.map_eq_some_iff] at hdssL
                            obtain ⟨tl, htl, rfl⟩ := hdssL
                            obtain ⟨dsL, hdsL⟩ := he _ List.mem_cons_self
                            refine .cons hdsL ⟨L ++ List.range bound, fun x hx => ?_⟩
                              (wrap_ctors_doms_sound hS hΓ' hdsL hcd)
                              (ih hΓ' tl htl (fun x hx => he x (List.mem_cons_of_mem _ hx)))
                            have hbx : bound ≤ x := Nat.le_of_not_lt fun hlt => hx (List.mem_append_right _ (List.mem_range.mpr hlt))
                            obtain ⟨hpk, hsp⟩ := hL x hbx (fun hm => hx (List.mem_append_left _ hm))
                            simp only [List.map_cons, List.map_nil,
                              hoSW_updLoc_ne (by omega : 2 ≠ 0),
                              hoSW_updLoc_ne (by omega : 4 ≠ 0),
                              hoSW_updLoc_ne (by omega : 5 ≠ 0)] at hpk hsp
                            rcases list_peek_sound hS hΓ' hpk with ⟨_, h0, _, _⟩ | ⟨hxs, _⟩
                            · cases h0
                            · rcases split_item_sound hS hΓ' hsp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hhe⟩ | ⟨h0, _⟩
                              · cases h0
                              · cases h0
                              · cases h0
                              · rw [openLam_hoSW_eta_updLoc τ (by omega : 1 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 3 ≠ 0),
                                    openLam_hoSW_eta_updLoc τ (by omega : 6 ≠ 0)]
                                rw [hxs, hhe]
                              · cases h0
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ dssL hdss heach

/-! ## 5. Unified Short-Circuit AST Fold `tm-any` (all `30` rules: `25..54`) -/

/-- Exact cofinite `ff`-invariant of `tm-any` parameterized by `(maxNat, store, Γ, mode, argL)`:
    * `mode = 0`: no `Const c _` or `Proj I _ _` with `c ∈ argL` / `I ∈ argL`.
    * `mode = 1`: no `IsExprVar x` with `x ∈ argL`.
    * `mode = 2`: every `App f x` subterm has `app-nested-info (App f x) (mkTList argL) none`.
    * `mode = 3`: every `IsExprVar x` lies in `argL` (extended under each binder).
    * `mode = 4`: every `IsExprVar x ∉ argL` has a `local-decl x (ldecl _ v)` in `Γ` whose RHS
                  satisfies `TmAnyFalse` for mode `4` with `argL = []` (no outer `cdecl`). -/
inductive TmAnyFalse (maxNat : Nat) (store : TTerm → Prop) (Γ : TCtx) :
    Nat → List TTerm → TTerm → Prop
  | sort (m aL u) : TmAnyFalse maxNat store Γ m aL (.app "Sort" [u])
  | natLit (m aL n) : TmAnyFalse maxNat store Γ m aL (.app "NatLit" [n])
  | strLit (m aL s) : TmAnyFalse maxNat store Γ m aL (.app "StrLit" [s])
  | const0 {aL c us} : c ∉ aL → TmAnyFalse maxNat store Γ 0 aL (.app "Const" [c, us])
  | constOther {m aL c us} : m ≠ 0 → TmAnyFalse maxNat store Γ m aL (.app "Const" [c, us])
  | proj0 {aL I i s} : I ∉ aL → TmAnyFalse maxNat store Γ 0 aL s →
      TmAnyFalse maxNat store Γ 0 aL (.app "Proj" [I, i, s])
  | projOther {m aL I i s} : m ≠ 0 → TmAnyFalse maxNat store Γ m aL s →
      TmAnyFalse maxNat store Γ m aL (.app "Proj" [I, i, s])
  | app2 {aL f x} :
      SDerivable (LeanTheory maxNat store) Γ
        (.app "app-nested-info" [.app "App" [f, x], mkTList aL, .app "none" []]) →
      TmAnyFalse maxNat store Γ 2 aL f → TmAnyFalse maxNat store Γ 2 aL x →
      TmAnyFalse maxNat store Γ 2 aL (.app "App" [f, x])
  | appOther {m aL f x} : m ≠ 2 →
      TmAnyFalse maxNat store Γ m aL f → TmAnyFalse maxNat store Γ m aL x →
      TmAnyFalse maxNat store Γ m aL (.app "App" [f, x])
  | lam {m aL d b} :
      TmAnyFalse maxNat store Γ m aL d → (L : List Nat) →
      (∀ k, k ∉ L →
        TmAnyFalse maxNat store Γ m (if 3 ≤ m then freshAtom k :: aL else aL)
          (openLam b (freshAtom k))) →
      TmAnyFalse maxNat store Γ m aL (.app "Lam" [d, .lam b])
  | pi {m aL d b} :
      TmAnyFalse maxNat store Γ m aL d → (L : List Nat) →
      (∀ k, k ∉ L →
        TmAnyFalse maxNat store Γ m (if 3 ≤ m then freshAtom k :: aL else aL)
          (openLam b (freshAtom k))) →
      TmAnyFalse maxNat store Γ m aL (.app "Pi" [d, .lam b])
  | letE {m aL d v b} :
      TmAnyFalse maxNat store Γ m aL d → TmAnyFalse maxNat store Γ m aL v → (L : List Nat) →
      (∀ k, k ∉ L →
        TmAnyFalse maxNat store Γ m (if 3 ≤ m then freshAtom k :: aL else aL)
          (openLam b (freshAtom k))) →
      TmAnyFalse maxNat store Γ m aL (.app "Let" [d, v, .lam b])
  | var0 {aL x} : IsExprVar x → TmAnyFalse maxNat store Γ 0 aL x
  | var1 {aL x} : IsExprVar x → x ∉ aL → TmAnyFalse maxNat store Γ 1 aL x
  | var2 {aL x} : IsExprVar x → TmAnyFalse maxNat store Γ 2 aL x
  | var3 {aL x} : IsExprVar x → x ∈ aL → TmAnyFalse maxNat store Γ 3 aL x
  | var4In {aL x} : IsExprVar x → x ∈ aL → TmAnyFalse maxNat store Γ 4 aL x
  | var4Let {aL x fam ty v} : IsExprVar x → x ∉ aL →
      (fam, .app "local-decl" [x, .app "ldecl" [ty, v]]) ∈ Γ →
      TmAnyFalse maxNat store Γ 4 [] v →
      TmAnyFalse maxNat store Γ 4 aL x

private theorem tm_any_mutual_sound {maxNat store} (hS : StoreHeadsOnly store) :
    ∀ {Γ j}, SDerivable (LeanTheory maxNat store) Γ j → CtxOnlyFamHeads Γ →
      match j with
      | .app "tm-any" [m, a, e, r] =>
          ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
            r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e)
      | .app "tma-var" [m, a, x, r] =>
          ∀ (nm : Nat) (aL : List TTerm), IsExprVar x → m = .code (nm : Int) →
            toTList? a = some aL →
            r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL x)
      | .app "tma-v4" [inn, x, r] =>
          ∀ (aL : List TTerm), IsExprVar x →
            ((inn = .app "tt" [] ∧ x ∈ aL) ∨ (inn = .app "ff" [] ∧ x ∉ aL)) →
            r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ 4 aL x)
      | .app "tm-any-2" [m, a, e1, e2, r] =>
          ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
            r = .app "tt" [] ∨
            (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e1 ∧ TmAnyFalse maxNat store Γ nm aL e2)
      | .app "tma-or" [h, m, a, e, r] =>
          ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
            (h = .app "tt" [] ∧ r = .app "tt" []) ∨
            (h = .app "ff" [] ∧ (r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e)))
      | .app "tma-or2" [h, m, a, f, x, r] =>
          ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
            (h = .app "tt" [] ∧ r = .app "tt" []) ∨
            (h = .app "ff" [] ∧ (r = .app "tt" [] ∨
              (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL f ∧ TmAnyFalse maxNat store Γ nm aL x)))
      | .app "tma-orb" [h, m, a, fn, r] =>
          ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
            (h = .app "tt" [] ∧ r = .app "tt" []) ∨
            (h = .app "ff" [] ∧ (r = .app "tt" [] ∨
              (r = .app "ff" [] ∧ ∃ b, fn = .lam b ∧
                ∃ L : List Nat, ∀ k, k ∉ L →
                  TmAnyFalse maxNat store Γ nm (if 3 ≤ nm then freshAtom k :: aL else aL)
                    (openLam b (freshAtom k)))))
      | .app "tms-any" [m, a, es, r] =>
          ∀ (nm : Nat) (aL esL : List TTerm), m = .code (nm : Int) →
            toTList? a = some aL → toTList? es = some esL →
            r = .app "tt" [] ∨ (r = .app "ff" [] ∧ ∀ e ∈ esL, TmAnyFalse maxNat store Γ nm aL e)
      | .app "tmsa-k" [h, m, a, es, r] =>
          ∀ (nm : Nat) (aL esL : List TTerm), m = .code (nm : Int) →
            toTList? a = some aL → toTList? es = some esL →
            (h = .app "tt" [] ∧ r = .app "tt" []) ∨
            (h = .app "ff" [] ∧ (r = .app "tt" [] ∨
              (r = .app "ff" [] ∧ ∀ e ∈ esL, TmAnyFalse maxNat store Γ nm aL e)))
      | _ => True := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "tm-any" [m, a, e, r] =>
        ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
          r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e)
    | .app "tma-var" [m, a, x, r] =>
        ∀ (nm : Nat) (aL : List TTerm), IsExprVar x → m = .code (nm : Int) →
          toTList? a = some aL →
          r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL x)
    | .app "tma-v4" [inn, x, r] =>
        ∀ (aL : List TTerm), IsExprVar x →
          ((inn = .app "tt" [] ∧ x ∈ aL) ∨ (inn = .app "ff" [] ∧ x ∉ aL)) →
          r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ 4 aL x)
    | .app "tm-any-2" [m, a, e1, e2, r] =>
        ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
          r = .app "tt" [] ∨
          (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e1 ∧ TmAnyFalse maxNat store Γ nm aL e2)
    | .app "tma-or" [h, m, a, e, r] =>
        ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
          (h = .app "tt" [] ∧ r = .app "tt" []) ∨
          (h = .app "ff" [] ∧ (r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e)))
    | .app "tma-or2" [h, m, a, f, x, r] =>
        ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
          (h = .app "tt" [] ∧ r = .app "tt" []) ∨
          (h = .app "ff" [] ∧ (r = .app "tt" [] ∨
            (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL f ∧ TmAnyFalse maxNat store Γ nm aL x)))
    | .app "tma-orb" [h, m, a, fn, r] =>
        ∀ (nm : Nat) (aL : List TTerm), m = .code (nm : Int) → toTList? a = some aL →
          (h = .app "tt" [] ∧ r = .app "tt" []) ∨
          (h = .app "ff" [] ∧ (r = .app "tt" [] ∨
            (r = .app "ff" [] ∧ ∃ b, fn = .lam b ∧
              ∃ L : List Nat, ∀ k, k ∉ L →
                TmAnyFalse maxNat store Γ nm (if 3 ≤ nm then freshAtom k :: aL else aL)
                  (openLam b (freshAtom k)))))
    | .app "tms-any" [m, a, es, r] =>
        ∀ (nm : Nat) (aL esL : List TTerm), m = .code (nm : Int) →
          toTList? a = some aL → toTList? es = some esL →
          r = .app "tt" [] ∨ (r = .app "ff" [] ∧ ∀ e ∈ esL, TmAnyFalse maxNat store Γ nm aL e)
    | .app "tmsa-k" [h, m, a, es, r] =>
        ∀ (nm : Nat) (aL esL : List TTerm), m = .code (nm : Int) →
          toTList? a = some aL → toTList? es = some esL →
          (h = .app "tt" [] ∧ r = .app "tt" []) ∨
          (h = .app "ff" [] ∧ (r = .app "tt" [] ∨
            (r = .app "ff" [] ∧ ∀ e ∈ esL, TmAnyFalse maxNat store Γ nm aL e)))
    | _ => True
  intro Γ j hd
  exact sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases h1 : h = "tm-any"; · subst h1; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h2 : h = "tma-var"; · subst h2; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h3 : h = "tma-v4"; · subst h3; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h4 : h = "tm-any-2"; · subst h4; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h5 : h = "tma-or"; · subst h5; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h6 : h = "tma-or2"; · subst h6; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h7 : h = "tma-orb"; · subst h7; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h8 : h = "tms-any"; · subst h8; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          by_cases h9 : h = "tmsa-k"; · subst h9; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases h1 : h = "tm-any"
          · subst h1
            cases args with
            | cons m r1 => cases r1 with
              | cons a r2 => cases r2 with
                | cons e r3 => cases r3 with
                  | cons r nil_ => cases nil_ with
                    | nil =>
                        intro nm aL hnm haL
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide)
                          (ks := [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · -- tma/app2 (25)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                          have hani := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have hois := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hani hois ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have heq2 : nm = 2 := code_nat_inj hnm.symm; subst heq2
                          rcases ih hΓ' 2 aL rfl haL with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, hff, hfx⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · rcases opt_is_some_sound hS hΓ' hois with ⟨_, _, htt⟩ | ⟨hnone, _⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · rw [hnone, mkTList_of_toTList? haL] at hani
                              exact .inr ⟨hrf, .app2 hani hff hfx⟩
                        · -- tma/appo (26)
                          obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                          have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 26).isWild)
                            (τ := τ) 0 (.loc 0) (by decide)
                          dsimp only [ruleAt, lpRulesPart9] at hml; rw [hml] at hneq
                          have hne2 := hoDiffers_ne_of_ground hneq
                            (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) rfl
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne2 ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have hnm2 : nm ≠ 2 := fun h => by subst h; exact hne2 hnm
                          rcases ih hΓ' nm aL hnm haL with hrt | ⟨hrf, hff, hfx⟩
                          · exact .inl hrt
                          · exact .inr ⟨hrf, .appOther hnm2 hff hfx⟩
                        · -- tma/proj0 (27)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have heq0 : nm = 0 := code_nat_inj hnm.symm; subst heq0
                          rcases ih hΓ' 0 aL rfl haL with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, hfs⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · rcases nm_in_sound hS hΓ' haL hin with ⟨htt, _⟩ | ⟨_, hnot⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · exact .inr ⟨hrf, .proj0 hnot hfs⟩
                        · -- tma/projo (28)
                          obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1; rw [inv_prem_nil hnil] at hps1
                          have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 28).isWild)
                            (τ := τ) 0 (.loc 0) (by decide)
                          dsimp only [ruleAt, lpRulesPart9] at hml; rw [hml] at hneq
                          have hne0 := hoDiffers_ne_of_ground hneq
                            (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) rfl
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne0 ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have hnm0 : nm ≠ 0 := fun h => by subst h; exact hne0 hnm
                          rcases ih hΓ' nm aL hnm haL with hrt | ⟨hrf, hfs⟩
                          · exact .inl hrt
                          · exact .inr ⟨hrf, .projOther hnm0 hfs⟩
                        · -- tma/lam (29)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ihb := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihd ihb
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ihd ihb
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          rcases ihb hΓ' nm aL hnm haL with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, b, hlam, hL⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · cases Term.lam.inj hlam
                            rcases ihd hΓ' nm aL hnm haL with htt | ⟨_, hfd⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · obtain ⟨L, hL⟩ := hL; exact .inr ⟨hrf, .lam hfd L hL⟩
                        · -- tma/pi (30)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ihb := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihd ihb
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ihd ihb
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          rcases ihb hΓ' nm aL hnm haL with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, b, hlam, hL⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · cases Term.lam.inj hlam
                            rcases ihd hΓ' nm aL hnm haL with htt | ⟨_, hfd⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · obtain ⟨L, hL⟩ := hL; exact .inr ⟨hrf, .pi hfd L hL⟩
                        · -- tma/let (31)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ihdv := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ihb := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ihdv ihb
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ihdv ihb
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          rcases ihb hΓ' nm aL hnm haL with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, b, hlam, hL⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · cases Term.lam.inj hlam
                            rcases ihdv hΓ' nm aL hnm haL with htt | ⟨_, hfd, hfv⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · obtain ⟨L, hL⟩ := hL; exact .inr ⟨hrf, .letE hfd hfv L hL⟩
                        · -- tma/c0 (32)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                          have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have heq0 : nm = 0 := code_nat_inj hnm.symm; subst heq0
                          rcases nm_in_sound hS hΓ' haL hin with ⟨htt, _⟩ | ⟨hff, hnot⟩
                          · exact .inl htt
                          · exact .inr ⟨hff, .const0 hnot⟩
                        · -- tma/co (33)
                          obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨hneq, _⟩ := inv_prem_neq hpi
                          have hml := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 33).isWild)
                            (τ := τ) 0 (.loc 0) (by decide)
                          dsimp only [ruleAt, lpRulesPart9] at hml; rw [hml] at hneq
                          have hne0 := hoDiffers_ne_of_ground hneq
                            (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 0) hwf (by decide))) rfl
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hne0
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact .inr ⟨rfl, .constOther (fun h => by subst h; exact hne0 hnm)⟩
                        · -- tma/lit (34)
                          obtain ⟨_, τ, _, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨hn0, hp2⟩ := inv_prem_neq hp1
                          obtain ⟨hn4, hp3⟩ := inv_prem_neq hp2
                          obtain ⟨hn5, hnil⟩ := inv_prem_neq hp3
                          rw [inv_prem_nil hnil] at hps1
                          have hvt := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have hmk := hoSW_mask_eq_of_noWild (wild := (ruleAt lpRulesPart9 34).isWild)
                            (τ := τ) 0 (.loc 1) (by decide)
                          dsimp only [ruleAt, lpRulesPart9] at hmk
                          have hnu := hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta (i := 1) hwf (by decide))
                          have hk0 := hoDiffers_ne_of_ground (hmk ▸ hn0) hnu rfl
                          have hk4 := hoDiffers_ne_of_ground (hmk ▸ hn4) hnu rfl
                          have hk5 := hoDiffers_ne_of_ground (hmk ▸ hn5) hnu rfl
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hvt hk0 hk4 hk5
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          rcases val_tag_sound hS hΓ' hvt with
                            ⟨_, u, heu⟩ | ⟨_, n, hen⟩ | ⟨_, s, hes⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | h0
                          · rw [heu]; exact .inr ⟨rfl, .sort _ _ _⟩
                          · rw [hen]; exact .inr ⟨rfl, .natLit _ _ _⟩
                          · rw [hes]; exact .inr ⟨rfl, .strLit _ _ _⟩
                          · exact (hk4 h4).elim
                          · exact (hk5 h5).elim
                          · exact (hk0 h0).elim
                        · -- tma/var (35)
                          obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have hv := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hv ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          exact ih hΓ' nm aL (is_expr_var_sound hS hΓ' hv) hnm haL
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h2 : h = "tma-var"
          · subst h2
            cases args with
            | cons m r1 => cases r1 with
              | cons a r2 => cases r2 with
                | cons x r3 => cases r3 with
                  | cons r nil_ => cases nil_ with
                    | nil =>
                        intro nm aL hx hnm haL
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [36, 37, 38, 39, 40]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have : nm = 0 := code_nat_inj hnm.symm; subst this
                          exact .inr ⟨rfl, .var0 hx⟩
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                          have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have : nm = 1 := code_nat_inj hnm.symm; subst this
                          rcases nm_in_sound hS hΓ' haL hin with ⟨htt, _⟩ | ⟨hff, hnot⟩
                          · exact .inl htt
                          · exact .inr ⟨hff, .var1 hx hnot⟩
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have : nm = 2 := code_nat_inj hnm.symm; subst this
                          exact .inr ⟨rfl, .var2 hx⟩
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have hbn := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin hbn
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have : nm = 3 := code_nat_inj hnm.symm; subst this
                          obtain ⟨bv, hba, hbb⟩ := bool_not_sound hS hΓ' hbn
                          cases bv with
                          | true =>
                              simp only [mkBool, Bool.not_true] at hba hbb
                              rcases nm_in_sound hS hΓ' haL hin with ⟨_, hmem⟩ | ⟨hf2, _⟩
                              · exact .inr ⟨hbb, .var3 hx hmem⟩
                              · rw [hba] at hf2; exact absurd (Term.app.inj hf2).1 (by decide)
                          | false =>
                              simp only [mkBool, Bool.not_false] at hbb
                              exact .inl hbb
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have hin := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hin ih
                          rcases hce with ⟨rfl, rfl, rfl, rfl⟩
                          have : nm = 4 := code_nat_inj hnm.symm; subst this
                          exact ih hΓ' aL hx (nm_in_sound hS hΓ' haL hin)
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h3 : h = "tma-v4"
          · subst h3
            cases args with
            | cons inn r1 => cases r1 with
              | cons x r2 => cases r2 with
                | cons r nil_ => cases nil_ with
                  | nil =>
                      intro aL hx hmem
                      obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (ks := [41, 42, 43]) (by decide)
                      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                      dsimp only [ruleAt, lpRulesPart9] at hrM
                      rcases hrM with rfl | rfl | rfl
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        rcases hmem with ⟨_, hm⟩ | ⟨hf, _⟩
                        · exact .inr ⟨rfl, .var4In hx hm⟩
                        · exact absurd (Term.app.inj hf).1 (by decide)
                      · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                        exact .inl hce.2.2
                      · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                        obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                        rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                        have hld := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                        have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hld ih
                        rcases hce with ⟨rfl, rfl, rfl⟩
                        rcases hmem with ⟨ht, _⟩ | ⟨_, hnot⟩
                        · exact absurd (Term.app.inj ht).1 (by decide)
                        · obtain ⟨fam, hfam⟩ := local_decl_sound hS hld
                          rcases ih hΓ' 4 [] rfl rfl with hrt | ⟨hrf, hfv⟩
                          · exact .inl hrt
                          · exact .inr ⟨hrf, .var4Let hx hnot hfam hfv⟩
                  | cons _ _ => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h4 : h = "tm-any-2"
          · subst h4
            cases args with
            | cons m r1 => cases r1 with
              | cons a r2 => cases r2 with
                | cons e1 r3 => cases r3 with
                  | cons e2 r4 => cases r4 with
                    | cons r nil_ => cases nil_ with
                      | nil =>
                          intro nm aL hnm haL
                          obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [44]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM
                          subst hrM; dsimp only [ruleAt, lpRulesPart9] at hi
                          obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                          rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                          rcases ih2 hΓ' nm aL hnm haL with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, hf2⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · rcases ih1 hΓ' nm aL hnm haL with htt | ⟨_, hf1⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · exact .inr ⟨hrf, hf1, hf2⟩
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h5 : h = "tma-or"
          · subst h5
            cases args with
            | cons hh0 r1 => cases r1 with
              | cons m r2 => cases r2 with
                | cons a r3 => cases r3 with
                  | cons e r4 => cases r4 with
                    | cons r nil_ => cases nil_ with
                      | nil =>
                          intro nm aL hnm haL
                          obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [45, 46]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart9] at hrM
                          rcases hrM with rfl | rfl
                          · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact .inl ⟨hce.1, hce.2.2.2.2⟩
                          · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                            have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            exact .inr ⟨rfl, ih hΓ' nm aL hnm haL⟩
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h6 : h = "tma-or2"
          · subst h6
            cases args with
            | cons hh0 r1 => cases r1 with
              | cons m r2 => cases r2 with
                | cons a r3 => cases r3 with
                  | cons f r4 => cases r4 with
                    | cons x r5 => cases r5 with
                      | cons r nil_ => cases nil_ with
                        | nil =>
                            intro nm aL hnm haL
                            obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [47, 48]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart9] at hrM
                            rcases hrM with rfl | rfl
                            · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              exact .inl ⟨hce.1, hce.2.2.2.2.2⟩
                            · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                              dsimp only [PremHoldsCtx, M] at ih
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                              rcases hce with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                              exact .inr ⟨rfl, ih hΓ' nm aL hnm haL⟩
                        | cons _ _ => trivial
                      | nil => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h7 : h = "tma-orb"
          · subst h7
            cases args with
            | cons hh0 r1 => cases r1 with
              | cons m r2 => cases r2 with
                | cons a r3 => cases r3 with
                  | cons fn r4 => cases r4 with
                    | cons r nil_ => cases nil_ with
                      | nil =>
                          intro nm aL hnm haL
                          obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [49, 50]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart9] at hrM
                          rcases hrM with rfl | rfl
                          · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact .inl ⟨hce.1, hce.2.2.2.2⟩
                          · obtain ⟨_, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                            have hble := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                            obtain ⟨⟨L1, hL1⟩, _⟩ := inv_prem_fresh_atom2 hp1
                              (fun q hq => sprem_to_holds hp q (hps1 ▸ List.mem_cons_of_mem _ hq))
                            obtain ⟨⟨L2, hL2⟩, _⟩ := inv_prem_fresh_atom2 hp1
                              (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                            have hc : hh0 = .app "ff" [] ∧ m = hoSW τ 0 (.loc 0) ∧
                                a = hoSW τ 0 (.loc 3) ∧
                                fn = .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0])) ∧
                                r = hoSW τ 0 (.loc 6) := by
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              exact ⟨hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1, hce.2.2.2.2⟩
                            rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            simp only [List.map_cons, List.map_nil] at hble
                            obtain ⟨n3, nb, hn3, hnb, hpush⟩ := nat_ble_sound hS hΓ' hble
                            have heq3 : n3 = 3 := code_nat_inj hn3.symm; subst heq3
                            have heqnb : nb = nm := code_nat_inj (hnb.symm.trans hnm); rw [heqnb] at hpush
                            have hstep : ∀ k, bound ≤ k → k ∉ L1 → k ∉ L2 →
                                hoSW τ 0 (.loc 6) = .app "tt" [] ∨
                                (hoSW τ 0 (.loc 6) = .app "ff" [] ∧
                                  TmAnyFalse maxNat store Γ' nm
                                    (if 3 ≤ nm then freshAtom k :: aL else aL)
                                    (openLam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0])) (freshAtom k))) := by
                              intro k hbk hk1 hk2
                              have hcif := (hL1 k hbk hk1).1
                              have hta := (hL2 k hbk hk2).2
                              dsimp only [M] at hta
                              simp only [List.map_cons, List.map_nil,
                                hoSW_updLoc_ne (by omega : 0 ≠ 2),
                                hoSW_updLoc_ne (by omega : 1 ≠ 2),
                                hoSW_updLoc_ne (by omega : 3 ≠ 2),
                                hoSW_updLoc_ne (by omega : 4 ≠ 2),
                                hoSW_updLoc_ne (by omega : 6 ≠ 2),
                                hoSW_updLoc_eq] at hcif hta
                              rw [openLam_hoSW_eta_updLoc τ (by omega : 5 ≠ 2)]
                              rcases cons_if_sound hS hΓ' hcif with ⟨hpt, ha'⟩ | ⟨hpf, ha'⟩
                              · have hle : 3 ≤ nm := by
                                  rw [hpush] at hpt
                                  cases hdec : decide (3 ≤ nm) with
                                  | true => exact of_decide_eq_true hdec
                                  | false => simp [hdec, boolTerm] at hpt
                                simp only [hle, ↓reduceIte]
                                exact hta hΓ' nm (freshAtom k :: aL) hnm (by rw [ha']; simp [toTList?, haL])
                              · have hnle : ¬ 3 ≤ nm := by
                                  rw [hpush] at hpf
                                  cases hdec : decide (3 ≤ nm) with
                                  | false => exact of_decide_eq_false hdec
                                  | true => simp [hdec, boolTerm] at hpf
                                simp only [hnle, ↓reduceIte]
                                exact hta hΓ' nm aL hnm (by rw [ha']; exact haL)
                            obtain ⟨k0, hbk0, hk0⟩ := exists_fresh_above bound (L1 ++ L2)
                            rcases hstep k0 hbk0 (fun hm => hk0 (List.mem_append_left _ hm))
                              (fun hm => hk0 (List.mem_append_right _ hm)) with hrt | ⟨hrf, _⟩
                            · exact .inr ⟨rfl, .inl hrt⟩
                            · refine .inr ⟨rfl, .inr ⟨hrf, _, rfl, L1 ++ L2 ++ List.range bound, fun k hk => ?_⟩⟩
                              have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_append_right _ (List.mem_range.mpr hlt))
                              have hk12 : k ∉ L1 ++ L2 := fun hm => hk (List.mem_append_left _ hm)
                              rcases hstep k hbk (fun hm => hk12 (List.mem_append_left _ hm))
                                (fun hm => hk12 (List.mem_append_right _ hm)) with hrt | ⟨_, hfk⟩
                              · rw [hrf] at hrt; exact absurd (Term.app.inj hrt).1 (by decide)
                              · exact hfk
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h8 : h = "tms-any"
          · subst h8
            cases args with
            | cons m r1 => cases r1 with
              | cons a r2 => cases r2 with
                | cons es r3 => cases r3 with
                  | cons r nil_ => cases nil_ with
                    | nil =>
                        intro nm aL esL hnm haL hesL
                        obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [51, 52]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart9] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.2.2.1] at hesL; simp [toTList?] at hesL; subst hesL
                          exact .inr ⟨hce.2.2.2, fun _ hm => nomatch hm⟩
                        · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                          rcases hce with ⟨rfl, rfl, hesE, rfl⟩
                          rw [hesE] at hesL; simp only [toTList?, Option.map_eq_some_iff] at hesL
                          obtain ⟨tl, htl, rfl⟩ := hesL
                          rcases ih2 hΓ' nm aL tl hnm haL htl with ⟨_, hrt⟩ | ⟨hhf, hrt | ⟨hrf, hftl⟩⟩
                          · exact .inl hrt
                          · exact .inl hrt
                          · rcases ih1 hΓ' nm aL hnm haL with htt | ⟨_, hfe⟩
                            · rw [hhf] at htt; exact absurd (Term.app.inj htt).1 (by decide)
                            · refine .inr ⟨hrf, fun x hx => ?_⟩
                              rcases List.mem_cons.mp hx with rfl | hm
                              · exact hfe
                              · exact hftl x hm
                    | cons _ _ => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          by_cases h9 : h = "tmsa-k"
          · subst h9
            cases args with
            | cons hh0 r1 => cases r1 with
              | cons m r2 => cases r2 with
                | cons a r3 => cases r3 with
                  | cons es r4 => cases r4 with
                    | cons r nil_ => cases nil_ with
                      | nil =>
                          intro nm aL esL hnm haL hesL
                          obtain ⟨rl, hrM, hi⟩ := step_part9 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [53, 54]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart9] at hrM
                          rcases hrM with rfl | rfl
                          · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            exact .inl ⟨hce.1, hce.2.2.2.2⟩
                          · obtain ⟨_, _, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                            have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                            rcases hce with ⟨rfl, rfl, rfl, rfl, rfl⟩
                            exact .inr ⟨rfl, ih hΓ' nm aL esL hnm haL hesL⟩
                      | cons _ _ => trivial
                    | nil => trivial
                  | nil => trivial
                | nil => trivial
              | nil => trivial
            | nil => trivial
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
      | _ => trivial) hd

/-- Exact soundness of `tm-any` for all modes `0..4`. -/
theorem tm_any_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {m a e r : TTerm} {nm : Nat} {aL : List TTerm}
    (hnm : m = .code (nm : Int)) (haL : toTList? a = some aL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "tm-any" [m, a, e, r])) :
    r = .app "tt" [] ∨ (r = .app "ff" [] ∧ TmAnyFalse maxNat store Γ nm aL e) :=
  tm_any_mutual_sound hS hd hΓ nm aL hnm haL

/-- Exact `ff`-soundness of `tm-any`. -/
theorem tm_any_ff {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {m a e : TTerm} {nm : Nat} {aL : List TTerm}
    (hnm : m = .code (nm : Int)) (haL : toTList? a = some aL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "tm-any" [m, a, e, .app "ff" []])) :
    TmAnyFalse maxNat store Γ nm aL e := by
  rcases tm_any_sound hS hΓ hnm haL hd with ht | ⟨_, hf⟩
  · exact absurd (Term.app.inj ht).1 (by decide)
  · exact hf

/-- Exact soundness of `tms-any` for all modes `0..4`. -/
theorem tms_any_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {m a es r : TTerm} {nm : Nat} {aL esL : List TTerm}
    (hnm : m = .code (nm : Int)) (haL : toTList? a = some aL) (hesL : toTList? es = some esL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "tms-any" [m, a, es, r])) :
    r = .app "tt" [] ∨ (r = .app "ff" [] ∧ ∀ e ∈ esL, TmAnyFalse maxNat store Γ nm aL e) :=
  tm_any_mutual_sound hS hd hΓ nm aL esL hnm haL hesL

/-- Exact `ff`-soundness of `tms-any`. -/
theorem tms_any_ff {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {m a es : TTerm} {nm : Nat} {aL esL : List TTerm}
    (hnm : m = .code (nm : Int)) (haL : toTList? a = some aL) (hesL : toTList? es = some esL)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "tms-any" [m, a, es, .app "ff" []])) :
    ∀ e ∈ esL, TmAnyFalse maxNat store Γ nm aL e := by
  rcases tms_any_sound hS hΓ hnm haL hesL hd with ht | ⟨_, hf⟩
  · exact absurd (Term.app.inj ht).1 (by decide)
  · exact hf

/-! ## 6. Positive & Negative Controls -/

/-- Negative control: `tm-no-nested-const` refuses `Const _nested.List.1 []`. -/
theorem negative_control_tm_no_nested_const_top {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "tm-no-nested-const"
          [.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "List") 1), .app "nil" []]]) := by
  intro hd
  have h := tm_no_nested_const_sound hS hΓ hd
  generalize he : Term.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "List") 1), .app "nil" []] = t at h
  cases h with
  | var hv => exact hv.2.1 _ _ he.symm
  | const hc =>
      have hcEq : _ = _ := (List.cons.inj (Term.app.inj he).2).1
      have := hc _ (hcEq ▸ toKName?_mkKName _)
      simp [isNestedAuxName] at this
  | sort _ | natLit _ | strLit _ | app _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ | proj _ _ =>
      exact absurd (Term.app.inj he).1 (by decide)

/-- Negative control: `tm-no-nested-const` refuses `Const _nested.T.1 []` even under a `Lam` binder. -/
theorem negative_control_tm_no_nested_under_lam {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (dom : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "tm-no-nested-const"
          [.app "Lam" [dom, .lam (.app "App"
            [.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "T") 1), .app "nil" []],
             .bvar 0])]]) := by
  intro hd
  have h := tm_no_nested_const_sound hS hΓ hd
  generalize he : Term.app "Lam" [dom, .lam (.app "App"
    [.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "T") 1), .app "nil" []], .bvar 0])] = t at h
  cases h with
  | var hv => exact hv.2.2.2.1 _ _ he.symm
  | lam _ L hL =>
      have hbEq := Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj he).2).2).1
      obtain ⟨k, _, hk⟩ := exists_fresh_above 0 L
      have hb := hL k hk
      rw [← hbEq] at hb
      have hopen : openLam (.app "App"
          [.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "T") 1), .app "nil" []], .bvar 0])
          (freshAtom k) =
          .app "App" [.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "T") 1), .app "nil" []], freshAtom k] := rfl
      rw [hopen] at hb
      generalize ha : Term.app "App"
        [.app "Const" [mkKName (.num (.str (.str .anonymous "_nested") "T") 1), .app "nil" []], freshAtom k] = ta at hb
      cases hb with
      | var hv => exact hv.2.2.1 _ _ ha.symm
      | app hf _ =>
          have hfEq := (List.cons.inj (Term.app.inj ha).2).1
          rw [← hfEq] at hf
          generalize hc0 : Term.app "Const"
            [mkKName (.num (.str (.str .anonymous "_nested") "T") 1), .app "nil" []] = tc at hf
          cases hf with
          | var hv => exact hv.2.1 _ _ hc0.symm
          | const hc =>
              have hcn := (List.cons.inj (Term.app.inj hc0).2).1
              have := hc _ (hcn ▸ toKName?_mkKName _)
              simp [isNestedAuxName] at this
          | sort _ | natLit _ | strLit _ | app _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ | proj _ _ =>
              exact absurd (Term.app.inj hc0).1 (by decide)
      | sort _ | natLit _ | strLit _ | const _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ | proj _ _ =>
          exact absurd (Term.app.inj ha).1 (by decide)
  | sort _ | natLit _ | strLit _ | const _ | app _ _ | pi _ _ _ | letE _ _ _ _ | proj _ _ =>
      exact absurd (Term.app.inj he).1 (by decide)

/-- Negative control: `tm-any` mode `0` refuses `ff` when `c` occurs under a `Lam` binder. -/
theorem negative_control_tm_any_mode0_under_lam {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (c dom : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "tm-any" [.code 0, mkTList [c],
          .app "Lam" [dom, .lam (.app "Const" [hoLift 1 c, .app "nil" []])],
          .app "ff" []]) := by
  intro hd
  have h := tm_any_ff hS hΓ rfl (toTList?_mkTList [c]) hd
  generalize he : Term.app "Lam" [dom, .lam (.app "Const" [hoLift 1 c, .app "nil" []])] = t at h
  cases h with
  | var0 hv => exact hv.2.2.2.1 _ _ he.symm
  | lam _ L hL =>
      have hbEq := Term.lam.inj (List.cons.inj (List.cons.inj (Term.app.inj he).2).2).1
      obtain ⟨k, _, hk⟩ := exists_fresh_above 0 L
      have hb := hL k hk
      rw [← hbEq] at hb
      simp only [show ¬ (3 ≤ 0) by omega, ↓reduceIte] at hb
      have heq : openLam (.app "Const" [hoLift 1 c, .app "nil" []]) (freshAtom k) =
          .app "Const" [c, .app "nil" []] := by
        simp only [openLam, hoSubst, hoSubstList, Term.app.injEq, List.cons.injEq, true_and, and_true]
        exact openLam_hoLift_one _ _
      rw [heq] at hb
      generalize hc0 : Term.app "Const" [c, .app "nil" []] = tc at hb
      cases hb with
      | const0 hnot =>
          have hcn := (List.cons.inj (Term.app.inj hc0).2).1
          exact hnot (hcn ▸ List.mem_cons_self)
      | constOther hne => exact hne rfl
      | var0 hv => exact hv.2.1 _ _ hc0.symm
      | sort _ _ _ | natLit _ _ _ | strLit _ _ _ | proj0 _ _ | projOther _ _
      | appOther _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ =>
          exact absurd (Term.app.inj hc0).1 (by decide)
  | sort _ _ _ | natLit _ _ _ | strLit _ _ _ | const0 _ | constOther _
  | proj0 _ _ | projOther _ _ | appOther _ _ _ | pi _ _ _ | letE _ _ _ _ =>
      exact absurd (Term.app.inj he).1 (by decide)

/-- Negative control: `tm-any` mode `3` (closedness) refuses `ff` on an unbound `freshAtom`. -/
theorem negative_control_tm_any_mode3_free_atom {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (k : Nat) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "tm-any" [.code 3, .app "nil" [], freshAtom k, .app "ff" []]) := by
  intro hd
  have h := tm_any_ff hS hΓ rfl rfl hd
  generalize he : freshAtom k = t at h
  cases h with
  | var3 _ hm => exact List.not_mem_nil hm
  | sort _ _ _ | natLit _ _ _ | strLit _ _ _ | constOther _ | projOther _ _
  | appOther _ _ _ | lam _ _ _ | pi _ _ _ | letE _ _ _ _ =>
      exact absurd (Term.app.inj he).1 (by decide)

/-- Negative control: `inst-pabs` refuses a non-`pabs` head when given a non-empty argument list. -/
theorem negative_control_inst_pabs_non_pabs {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (a u r : TTerm) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "inst-pabs" [mkTList [a], .app "Sort" [u], r]) := by
  intro hd
  have h := inst_pabs_sound hS hΓ (toTList?_mkTList [a]) hd
  generalize he : Term.app "Sort" [u] = t at h
  cases h with
  | cons _ => exact absurd (Term.app.inj he).1 (by decide)

/-- Positive control: `tm-no-nested-const (Const Nat [])` is derivable in the empty context. -/
theorem positive_control_tm_no_nested_nat {maxNat : Nat} :
    SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "tm-no-nested-const" [.app "Const" [mkKName (.mkSimple "Nat"), .app "nil" []]]) := by
  have hmem9 : ∀ i < 143, ruleAt lpRulesPart9 i ∈ lpRules := by
    intro i hi
    have hm : ruleAt lpRulesPart9 i ∈ lpRulesPart9 := by
      have : ∀ (n : Nat) (xs : List PaperRule), n < xs.length → ruleAt xs n ∈ xs := by
        intro n; induction n with
        | zero => intro xs h; cases xs with | nil => simp at h | cons _ _ => exact List.mem_cons_self
        | succ m ih =>
            intro xs h; cases xs with
            | nil => simp at h
            | cons _ tl => exact List.mem_cons_of_mem _ (ih tl (by simpa using h))
      exact this i lpRulesPart9 hi
    simp only [lpRules, List.mem_append]; right; exact hm
  have hnl105 : (ruleAt lpRulesPart9 105).nlocals = 1 := by decide
  have hnl114 : (ruleAt lpRulesPart9 114).nlocals = 2 := by decide
  let τs : HOSolution := fun | .vLocal 0 => some (.str "Nat") | _ => none
  have hnat : SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "nm-is-nested-aux" [mkKName (.mkSimple "Nat"), .app "ff" []]) :=
    .rule (r := ⟨[], .app "nm-is-nested-aux" [mkKName (.mkSimple "Nat"), .app "ff" []]⟩)
      (PaperTheory.inferRule (hmem9 105 (by decide))
        ⟨_, τs, 0, rfl, rfl, fun i hi => by
            rw [hnl105] at hi
            match i with
            | 0 => exact ⟨.str "Nat", rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
            | _ + 1 => omega,
          .cons (.neq (by decide)) .nil, rfl⟩)
      (fun _ h => nomatch h)
  let τc : HOSolution := fun
    | .vLocal 0 => some (mkKName (.mkSimple "Nat"))
    | .vLocal 1 => some (.app "nil" [])
    | _ => none
  refine .rule (r := ⟨[.req (.app "nm-is-nested-aux" [mkKName (.mkSimple "Nat"), .app "ff" []])],
                      .app "tm-no-nested-const" [.app "Const" [mkKName (.mkSimple "Nat"), .app "nil" []]]⟩)
    (PaperTheory.inferRule (hmem9 114 (by decide))
      ⟨_, τc, 0, rfl, rfl, fun i hi => by
          rw [hnl114] at hi
          match i with
          | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
          | 1 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
          | _ + 2 => omega,
        .cons .atom .nil, rfl⟩) ?_
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp; exact .req hnat

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold
