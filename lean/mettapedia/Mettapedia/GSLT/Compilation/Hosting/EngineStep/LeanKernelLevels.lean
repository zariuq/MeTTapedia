module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct

/-!
# Universe Level Algebra & Soundness for `LeanKernel.tcalc` (Part 3)

Proves specification-independent soundness of **all `65` Part 3 `infer` rules** and **all `9`
declarative `(equation ...)` universe level laws** of `LeanKernel.tcalc` directly against
`TCalcSpec.LeanKernel.Level`:

* **Declarative level equations (`9/9`):** `LMaxIdem`, `LMaxZeroL`, `LMaxZeroR`, `LMaxComm`,
  `LSuccMax`, `LIMaxZero`, `LIMaxSucc`, `LIMaxMax`, `LIMaxIMax` in `lpEquationForms` (each
  universally sound under `Level.SemEq`).
* **Scope checks (`7` rules):** `lvl-ok` and `lvls-ok` construct decoded `KLevel`s with
  `Level.paramsInScope allowed ku = true` from `lparam-in` assumptions in `Γ`.
* **Strict positivity (`5` rules):** `lvl-is-nz u b` matches `Level.isNeverZero ku = b`
  exactly (`tt → ∀ ρ, 0 < Level.eval ρ ku`; `ff → Level.eval (fun _ => 0) ku = 0`).
* **Smart constructors & normalization (`19` rules):** `lvl-mk-succ`, `lvl-mk-max`,
  `lvl-norm-imax`, and `lvl-norm` preserve `Level.SemEq` and establish the one-line
  `NormZeroSharp` invariant (`l ≠ .zero → 0 < Level.eval (fun _ => 1) l`).
* **Sharp zero test (`2` rules):** `lvl-is-zero u tt → Level.SemEq ku .zero` and
  `lvl-is-zero u ff → ¬ Level.SemEq ku .zero`.
* **Parallel parameter substitution (`10` rules):** `lvl-lkp`, `lvl-subst`, and `lvls-subst`
  agree up to `Level.SemEq` with `Level.substParams`.
* **Semantic order & equivalence (`22` rules):** `lvl-strip`, `lvl-imax-param`, the mutually
  recursive triple `lvl-leq` / `lvl-leq-n` / `lvl-split` (including Lean 4 `#14613` `imax`
  RHS-parameter case splitting `ρ p = 0 ∨ ρ p = m + 1`), `lvl-eq`, and `lvls-eq`.
* **Positive & negative controls:** `#14613` `imax 1 0 = 0`, `imax u (imax v w) = max (imax u w)
  (imax v w)`, `lvl-leq (imax 1 u) 0` refused, `lvl-is-zero (imax 1 u) tt` refused.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel TCalcSpec.LeanKernel.Level
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct

/-! ## 1. Reusable Helpers, List Decoders & `NormZeroSharp` -/

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

/-- Decode a `cons`/`nil` `TTerm` list into `List KName`. -/
def toKNameList? : TTerm → Option (List KName)
  | .app "nil" [] => some []
  | .app "cons" [x, xs] =>
      match toKName? x, toKNameList? xs with
      | some n, some ns => some (n :: ns)
      | _, _ => none
  | _ => none

/-- Decode a `cons`/`nil` `TTerm` list into `List KLevel`. -/
def toKLevelList? : TTerm → Option (List KLevel)
  | .app "nil" [] => some []
  | .app "cons" [x, xs] =>
      match toKLevel? x, toKLevelList? xs with
      | some l, some ls => some (l :: ls)
      | _, _ => none
  | _ => none

def mkKNameList (ns : List KName) : TTerm := mkTList (ns.map mkKName)
def mkKLevelList (ls : List KLevel) : TTerm := mkTList (ls.map mkKLevel)

/-- Pointwise binary relation on two lists of equal length. -/
inductive Forall2 {α β : Type _} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem toKNameList?_mkKNameList : ∀ ns : List KName, toKNameList? (mkKNameList ns) = some ns
  | [] => rfl
  | n :: ns => by
      rw [mkKNameList, List.map_cons, mkTList, toKNameList?, toKName?_mkKName,
        ← mkKNameList, toKNameList?_mkKNameList ns]

theorem toKLevelList?_mkKLevelList : ∀ ls : List KLevel, toKLevelList? (mkKLevelList ls) = some ls
  | [] => rfl
  | l :: ls => by
      rw [mkKLevelList, List.map_cons, mkTList, toKLevelList?, toKLevel?_mkKLevel,
        ← mkKLevelList, toKLevelList?_mkKLevelList ls]

theorem toKLevel?_mkKLevel_inj {t₁ t₂ : TTerm} {l : KLevel}
    (h₁ : toKLevel? t₁ = some l) (h₂ : toKLevel? t₂ = some l) : t₁ = t₂ :=
  (mkKLevel_of_toKLevel? h₁).trans (mkKLevel_of_toKLevel? h₂).symm

/-- A normalized level is zero-sharp iff being syntactically non-`.zero` implies strictly
    positive under the all-ones valuation `fun _ => 1`. -/
def NormZeroSharp (l : KLevel) : Prop :=
  l ≠ .zero → 0 < Level.eval (fun _ => 1) l

theorem normZeroSharp_of_pos {l : KLevel} (h : 0 < Level.eval (fun _ => 1) l) :
    NormZeroSharp l := fun _ => h

theorem not_semEq_zero_of_sharp {l : KLevel} (hs : NormZeroSharp l) (hne : l ≠ .zero) :
    ¬ Level.SemEq l .zero := by
  intro heq
  have h0 := heq (fun _ => 1)
  have hp := hs hne
  simp only [Level.eval] at h0
  omega

/-- Zero valuation witnesses `isNeverZero l = false → eval (fun _ => 0) l = 0`. -/
theorem eval_zero_of_isNeverZero_false :
    ∀ {l : KLevel}, Level.isNeverZero l = false → Level.eval (fun _ => 0) l = 0
  | .zero, _ => rfl
  | .param _, _ => rfl
  | .succ _, h => by simp [Level.isNeverZero] at h
  | .max a b, h => by
      simp only [Level.isNeverZero, Bool.or_eq_false_iff] at h
      simp [Level.eval, eval_zero_of_isNeverZero_false h.1, eval_zero_of_isNeverZero_false h.2]
  | .imax _ b, h => by
      simp only [Level.isNeverZero] at h
      simp [Level.eval, eval_zero_of_isNeverZero_false h]

/-- Semantic valuation equation for parallel level parameter substitution. -/
theorem eval_substParams (ps : List KName) (us : List KLevel) (l : KLevel) (ρ : KName → Nat) :
    Level.eval ρ (Level.substParams ps us l) =
      Level.eval (fun n => Level.eval ρ ((Level.lookupParam n ps us).getD (.param n))) l := by
  induction l with
  | zero => rfl
  | succ a iha => simp [Level.substParams, Level.eval, iha]
  | max a b iha ihb => simp [Level.substParams, Level.eval_mkMax, Level.eval, iha, ihb]
  | imax a b iha ihb => simp [Level.substParams, Level.eval_mkIMax, Level.eval, iha, ihb]
  | param n => simp [Level.substParams, Level.eval]

theorem semEq_refl (l : KLevel) : Level.SemEq l l := fun _ => rfl
theorem semEq_symm {a b : KLevel} (h : Level.SemEq a b) : Level.SemEq b a := fun ρ => (h ρ).symm
theorem semEq_trans {a b c : KLevel} (h₁ : Level.SemEq a b) (h₂ : Level.SemEq b c) :
    Level.SemEq a c := fun ρ => (h₁ ρ).trans (h₂ ρ)

/-- Shared one-step inversion specialized to `lpRulesPart3` at exact rule indices `ks`. -/
private theorem inv_part3 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart3 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart3), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part3 h2 h4 h5 h6 h7 h8a h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

/-- Shared `sderivable_ind_ctx` rule-case extraction for a Part 3 head `head`. -/
private theorem step_part3 {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat}
    {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart3 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart3),
      InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part3 h2 h4 h5 h6 h7 h8a h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

private theorem nat_ble_tt {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b : Nat}
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "Nat.ble" [.code (a : Int), .code (b : Int), .app "tt" []])) :
    a ≤ b := by
  obtain ⟨na, nb, ha, hb, hr⟩ := nat_ble_sound hS hΓ hd
  cases code_nat_inj ha; cases code_nat_inj hb
  cases h : decide (a ≤ b) with
  | true => exact of_decide_eq_true h
  | false =>
      rw [h] at hr; simp only [boolTerm] at hr
      exact absurd (Term.app.inj hr).1 (by decide)

/-! ## 2. Declarative Level Algebra Equations (`9/9` in `lpEquationForms`) -/

/-- Kernel-reducible syntactic interpreter for the 9 declarative universe-level equations
    in `lpEquationForms`. -/
def evalLevelEqForm (σ : String → KLevel) : TTerm → Option KLevel
  | .app "l-zero" [] => some .zero
  | .app "l-succ" [u] => (evalLevelEqForm σ u).map .succ
  | .app "l-max" [u, v] =>
      match evalLevelEqForm σ u, evalLevelEqForm σ v with
      | some a, some b => some (.max a b)
      | _, _ => none
  | .app "l-imax" [u, v] =>
      match evalLevelEqForm σ u, evalLevelEqForm σ v with
      | some a, some b => some (.imax a b)
      | _, _ => none
  | .app s [] =>
      match s.toList with
      | '$' :: _ => some (σ s)
      | _ => none
  | _ => none

/-- All `9` universe-level `(equation ...)` entries in `lpEquationForms` (every entry except
    `Eta`) hold universally under `Level.SemEq` for every level substitution `σ`. -/
theorem level_equations_sound :
    ∀ eq ∈ lpEquationForms.take 9,
      ∃ name lhs rhs,
        eq = .app "equation" [.app name [], lhs, .app "=" [], rhs] ∧
        ∀ σ : String → KLevel, ∃ l r,
          evalLevelEqForm σ lhs = some l ∧
          evalLevelEqForm σ rhs = some r ∧
          Level.SemEq l r := by
  intro eq hm
  simp only [lpEquationForms, List.take, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨"LMaxIdem", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp [Level.eval]
  · refine ⟨"LMaxZeroL", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp [Level.eval]
  · refine ⟨"LMaxZeroR", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp [Level.eval]
  · refine ⟨"LMaxComm", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp only [Level.eval]; omega
  · refine ⟨"LSuccMax", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp only [Level.eval]; omega
  · refine ⟨"LIMaxZero", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp [Level.eval]
  · refine ⟨"LIMaxSucc", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp [Level.eval]
  · refine ⟨"LIMaxMax", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp only [Level.eval]
    by_cases h1 : Level.eval ρ (σ "$v") = 0 <;>
    by_cases h2 : Level.eval ρ (σ "$w") = 0 <;> simp [h1, h2] <;> omega
  · refine ⟨"LIMaxIMax", _, _, rfl, fun σ => ⟨_, _, rfl, rfl, fun ρ => ?_⟩⟩
    simp only [Level.eval]
    by_cases h2 : Level.eval ρ (σ "$w") = 0 <;> simp [h2] <;> omega

/-! ## 3. Scope Checks (`lvl-ok`, `lvls-ok` — 7 rules) -/

/-- Every `lparam-in p` assumption in `Γ` decodes to a parameter name in `allowed`. -/
def CtxLParamsIn (allowed : List KName) (Γ : TCtx) : Prop :=
  ∀ f p, (f, .app "lparam-in" [p]) ∈ Γ → ∃ kp ∈ allowed, p = mkKName kp

theorem ctxLParamsIn_nil (allowed : List KName) : CtxLParamsIn allowed [] :=
  fun _ _ h => nomatch h

theorem ctxLParamsIn_cons_lparam {allowed : List KName} {Γ : TCtx} {kp : KName}
    (h : CtxLParamsIn allowed Γ) :
    CtxLParamsIn (kp :: allowed) (("LParam", .app "lparam-in" [mkKName kp]) :: Γ) := by
  intro f p hm
  rcases List.mem_cons.mp hm with heq | htl
  · cases (Prod.mk.inj heq).2
    exact ⟨kp, List.mem_cons_self, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := h f p htl
    exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

theorem ctxLParamsIn_cons_other {allowed : List KName} {Γ : TCtx} {fam head : String}
    {args : List TTerm} (hne : head ≠ "lparam-in") (h : CtxLParamsIn allowed Γ) :
    CtxLParamsIn allowed ((fam, .app head args) :: Γ) := by
  intro f p hm
  rcases List.mem_cons.mp hm with heq | htl
  · exact (hne (Term.app.inj (Prod.mk.inj heq).2).1.symm).elim
  · exact h f p htl

private theorem no_infer_lparam_in : noInferHeadIn ["lparam-in"] lpRules = true := by
  simp only [lpRules, noInferHeadIn_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
    by decide⟩, by decide⟩

/-- Every derived `lparam-in p` comes directly from an assumption in `Γ`. -/
theorem lparam_in_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ}
    {p : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lparam-in" [p])) :
    ∃ f, (f, .app "lparam-in" [p]) ∈ Γ := by
  generalize hj : Term.app "lparam-in" [p] = j at hd
  cases hd with
  | assumption hm => subst hj; exact ⟨_, hm⟩
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          subst hj
          rcases hs with h | h
          · exact (not_store_of_head hS (by decide) h).elim
          · exact (not_natHostRel_of_head (by decide) h).elim
      | inferRule hmem hi =>
          exact (inferInst_not_head_of_list no_infer_lparam_in hmem hi List.mem_cons_self hj.symm).elim

/-- Soundness of `lvl-ok` (`lok/zero`, `lok/param`, `lok/succ`, `lok/max`, `lok/imax`):
    deriving `lvl-ok u` constructs a decoded `KLevel` whose parameters all lie in `allowed`. -/
theorem lvl_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {allowed : List KName}
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) (hLP : CtxLParamsIn allowed Γ)
    {u : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-ok" [u])) :
    ∃ ku : KLevel, toKLevel? u = some ku ∧ Level.paramsInScope allowed ku = true := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ → CtxLParamsIn allowed Γ →
    match j with
    | .app "lvl-ok" [u] =>
        ∃ ku : KLevel, toKLevel? u = some ku ∧ Level.paramsInScope allowed ku = true
    | _ => True
  have hall : M Γ (.app "lvl-ok" [u]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-ok"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' hLP' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-ok"
          · subst hh
            cases args with
            | cons u nil_ =>
                cases nil_ with
                | nil =>
                    obtain ⟨r, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [0, 1, 2, 3, 4]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart3] at hrM
                    rcases hrM with rfl | rfl | rfl | rfl | rfl
                    · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      exact ⟨.zero, by rw [hce]; rfl, rfl⟩
                    · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                      rw [inv_prem_nil hnil] at hps1
                      have hpre := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                      simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpre
                      obtain ⟨f, hfm⟩ := lparam_in_sound hS hpre
                      obtain ⟨kp, hkp, hpeq⟩ := hLP' f _ hfm
                      exact ⟨.param kp, by rw [hce, hpeq]; simp [toKLevel?, toKName?_mkKName],
                        by simp [Level.paramsInScope, hkp]⟩
                    · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                      rw [inv_prem_nil hnil] at hps1
                      have ih0 := hhold _ (hps1 ▸ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih0
                      obtain ⟨ku, hku, hsc⟩ := ih0 hΓ' hLP'
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hku
                      exact ⟨.succ ku, by rw [hce]; simp [toKLevel?, hku], hsc⟩
                    · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                      have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih1 ih2
                      obtain ⟨ku, hku, hsu⟩ := ih1 hΓ' hLP'
                      obtain ⟨kv, hkv, hsv⟩ := ih2 hΓ' hLP'
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hku hkv
                      exact ⟨.max ku kv, by rw [hce]; simp [toKLevel?, hku, hkv],
                        by simp [Level.paramsInScope, hsu, hsv]⟩
                    · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                      have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih1 ih2
                      obtain ⟨ku, hku, hsu⟩ := ih1 hΓ' hLP'
                      obtain ⟨kv, hkv, hsv⟩ := ih2 hΓ' hLP'
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hku hkv
                      exact ⟨.imax ku kv, by rw [hce]; simp [toKLevel?, hku, hkv],
                        by simp [Level.paramsInScope, hsu, hsv]⟩
                | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ hLP

/-- Soundness of `lvls-ok` (`lsok/nil`, `lsok/cons`). -/
theorem lvls_ok_sound {maxNat store} (hS : StoreHeadsOnly store) {allowed : List KName}
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) (hLP : CtxLParamsIn allowed Γ)
    {us : TTerm} (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvls-ok" [us])) :
    ∃ kus : List KLevel, toKLevelList? us = some kus ∧
      ∀ l ∈ kus, Level.paramsInScope allowed l = true := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ → CtxLParamsIn allowed Γ →
    match j with
    | .app "lvls-ok" [us] =>
        ∃ kus : List KLevel, toKLevelList? us = some kus ∧
          ∀ l ∈ kus, Level.paramsInScope allowed l = true
    | _ => True
  have hall : M Γ (.app "lvls-ok" [us]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvls-ok"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' hLP' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvls-ok"
          · subst hh
            cases args with
            | cons us nil_ =>
                cases nil_ with
                | nil =>
                    obtain ⟨r, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (ks := [5, 6]) (by decide)
                    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                    dsimp only [ruleAt, lpRulesPart3] at hrM
                    rcases hrM with rfl | rfl
                    · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                      exact ⟨[], by rw [hce]; rfl, fun _ h => nomatch h⟩
                    · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                      cases hcs; rw [hcj] at hce
                      obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                      obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                      rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                      have hu := lvl_ok_sound hS hΓ' hLP' (sprem_req (hp _ (hps1 ▸ List.mem_cons_self)))
                      have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      dsimp only [PremHoldsCtx, M] at ih
                      obtain ⟨ku, hku, hsu⟩ := hu
                      obtain ⟨kus, hkus, hsus⟩ := ih hΓ' hLP'
                      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                        Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hku hkus
                      refine ⟨ku :: kus, by rw [hce]; simp [toKLevelList?, hku, hkus], fun l hl => ?_⟩
                      rcases List.mem_cons.mp hl with rfl | htl
                      · exact hsu
                      · exact hsus l htl
                | cons _ _ => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ hLP

/-! ## 4. Strict Positivity (`lvl-is-nz` — 5 rules) -/

/-- Exact agreement between `lvl-is-nz` (`lnz/z`, `lnz/p`, `lnz/s`, `lnz/m`, `lnz/im`) and
    `TCalcSpec.LeanKernel.Level.isNeverZero`. -/
theorem lvl_is_nz_sound {maxNat store} (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {u b : TTerm} {ku : KLevel}
    (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-is-nz" [u, b])) :
    b = mkBool (Level.isNeverZero ku) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-is-nz" [u, b] => ∀ ku, toKLevel? u = some ku → b = mkBool (Level.isNeverZero ku)
    | _ => True
  have hall : M Γ (.app "lvl-is-nz" [u, b]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-is-nz"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-is-nz"
          · subst hh
            cases args with
            | cons u rest =>
                cases rest with
                | cons b nil_ =>
                    cases nil_ with
                    | nil =>
                        intro ku hku
                        obtain ⟨r, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [7, 8, 9, 10, 11]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart3] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hku; simp [toKLevel?] at hku; subst hku; exact hce.2
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                          obtain ⟨_, _, rfl⟩ := hku; exact hce.2
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                          obtain ⟨_, _, rfl⟩ := hku; exact hce.2
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          have hor := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hor
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [ha] at hku
                          | some la =>
                              cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                              | none => simp [ha, hb] at hku
                              | some lb =>
                                  simp [ha, hb] at hku; subst hku
                                  have e1 := ih1 hΓ' la ha
                                  have e2 := ih2 hΓ' lb hb
                                  rw [e1, e2] at hor
                                  have er := bool_or_bool hS hΓ' hor
                                  rw [hce.2, er]; rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                          rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                          | none => simp [ha] at hku
                          | some la =>
                              cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                              | none => simp [ha, hb] at hku
                              | some lb =>
                                  simp [ha, hb] at hku; subst hku
                                  rw [hce.2, ih hΓ' lb hb]; rfl
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ku hu

theorem lvl_is_nz_tt {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-is-nz" [u, .app "tt" []])) :
    Level.isNeverZero ku = true ∧ ∀ ρ, 0 < Level.eval ρ ku := by
  have hb := lvl_is_nz_sound hS hΓ hu hd
  cases h : Level.isNeverZero ku with
  | true => exact ⟨rfl, Level.isNeverZero_sound h⟩
  | false => rw [h] at hb; simp [mkBool] at hb

theorem lvl_is_nz_ff {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-is-nz" [u, .app "ff" []])) :
    Level.isNeverZero ku = false ∧ Level.eval (fun _ => 0) ku = 0 := by
  have hb := lvl_is_nz_sound hS hΓ hu hd
  cases h : Level.isNeverZero ku with
  | false => exact ⟨rfl, eval_zero_of_isNeverZero_false h⟩
  | true => rw [h] at hb; simp [mkBool] at hb

/-! ## 5. Smart Constructors, Normalization & Sharp `lvl-is-zero` (21 rules) -/

/-- Soundness of `lvl-mk-max` (`lmkm/same`, `lmkm/zl`, `lmkm/zr`, `lmkm/gen`):
    preserves `Level.SemEq` and preserves `NormZeroSharp`. -/
theorem lvl_mk_max_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u v r : TTerm} {ku kv : KLevel}
    (hu : toKLevel? u = some ku) (hv : toKLevel? v = some kv)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-mk-max" [u, v, r])) :
    ∃ kr : KLevel, toKLevel? r = some kr ∧
      Level.SemEq kr (.max ku kv) ∧
      (NormZeroSharp ku → NormZeroSharp kv → NormZeroSharp kr) := by
  obtain ⟨rl, hrM, inst, hi, hceq, _⟩ := inv_part3 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [16, 17, 18, 19]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart3] at hrM
  rcases hrM with rfl | rfl | rfl | rfl
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    have huv : u = v := hce.1.trans hce.2.1.symm
    subst huv; rw [hu] at hv; cases Option.some.inj hv
    exact ⟨ku, by rw [hce.2.2, ← hce.1]; exact hu, fun ρ => by simp [Level.eval], fun h _ => h⟩
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    rw [hce.1] at hu; simp [toKLevel?] at hu; subst hu
    exact ⟨kv, by rw [hce.2.2, ← hce.2.1]; exact hv, fun ρ => by simp [Level.eval], fun _ h => h⟩
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    rw [hce.2.1] at hv; simp [toKLevel?] at hv; subst hv
    exact ⟨ku, by rw [hce.2.2, ← hce.1]; exact hu, fun ρ => by simp [Level.eval], fun h _ => h⟩
  · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨_, p1⟩ := inv_prem_neq hpi
    obtain ⟨huz, p2⟩ := inv_prem_neq p1
    have hnez := hoDiffers_neq_loc_const hwf (by decide) (by decide) huz
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    have hkuz : ku ≠ .zero := by
      intro h0; subst h0
      exact hnez ((hce.1.symm).trans (mkKLevel_of_toKLevel? hu))
    refine ⟨.max ku kv, by rw [hce.2.2]; simp [toKLevel?, ← hce.1, ← hce.2.1, hu, hv],
      semEq_refl _, fun hsu _ _ => ?_⟩
    have := hsu hkuz
    simp only [Level.eval]; omega

/-- Soundness of `lvl-mk-succ` (`lmks/max`, `lmks/other`):
    preserves `Level.SemEq` with `.succ ku` (hence unconditionally `NormZeroSharp`). -/
theorem lvl_mk_succ_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u r : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-mk-succ" [u, r])) :
    ∃ kr : KLevel, toKLevel? r = some kr ∧
      Level.SemEq kr (.succ ku) ∧ NormZeroSharp kr := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-mk-succ" [u, r] =>
        ∀ ku, toKLevel? u = some ku →
          ∃ kr : KLevel, toKLevel? r = some kr ∧ Level.SemEq kr (.succ ku)
    | _ => True
  have hall : M Γ (.app "lvl-mk-succ" [u, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-mk-succ"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-mk-succ"
          · subst hh
            cases args with
            | cons u rest =>
                cases rest with
                | cons r nil_ =>
                    cases nil_ with
                    | nil =>
                        intro ku hku
                        obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [14, 15]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart3] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [ha] at hku
                          | some la =>
                              cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                              | none => simp [ha, hb] at hku
                              | some lb =>
                                  simp [ha, hb] at hku; subst hku
                                  obtain ⟨la', hla', hea⟩ := ih1 hΓ' la ha
                                  obtain ⟨lb', hlb', heb⟩ := ih2 hΓ' lb hb
                                  obtain ⟨kr, hkr, hem, _⟩ := lvl_mk_max_sound hS hΓ' hla' hlb' hm
                                  refine ⟨kr, by rw [hce.2]; exact hkr, fun ρ => ?_⟩
                                  have h1 := hem ρ; have h2 := hea ρ; have h3 := heb ρ
                                  simp only [Level.eval] at h1 h2 h3 ⊢; omega
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                          cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          exact ⟨.succ ku, by rw [hce.2]; simp [toKLevel?, ← hce.1, hku], semEq_refl _⟩
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  obtain ⟨kr, hkr, heq⟩ := hall hΓ ku hu
  refine ⟨kr, hkr, heq, normZeroSharp_of_pos ?_⟩
  have h1 := heq (fun _ => 1); simp only [Level.eval] at h1; omega

/-- Soundness of `lvl-norm-imax` (`8` rules `lnim/z..lnim/pgen`):
    preserves `Level.SemEq` with `.imax ka kb` and establishes `NormZeroSharp kr`
    *unconditionally* (no normality precondition on `ka` or `kb`). -/
theorem lvl_norm_imax_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b r : TTerm} {ka kb : KLevel}
    (ha : toKLevel? a = some ka) (hb : toKLevel? b = some kb)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-norm-imax" [a, b, r])) :
    ∃ kr : KLevel, toKLevel? r = some kr ∧
      Level.SemEq kr (.imax ka kb) ∧ NormZeroSharp kr := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-norm-imax" [a, b, r] =>
        ∀ ka kb, toKLevel? a = some ka → toKLevel? b = some kb →
          ∃ kr : KLevel, toKLevel? r = some kr ∧ Level.SemEq kr (.imax ka kb) ∧ NormZeroSharp kr
    | _ => True
  have hall : M Γ (.app "lvl-norm-imax" [a, b, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-norm-imax"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-norm-imax"
          · subst hh
            cases args with
            | cons a r1 =>
                cases r1 with
                | cons b r2 =>
                    cases r2 with
                    | cons r nil_ =>
                        cases nil_ with
                        | nil =>
                            intro ka kb hka hkb
                            obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              (by decide) (by decide) (ks := [20, 21, 22, 23, 24, 25, 26, 27]) (by decide)
                            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                            dsimp only [ruleAt, lpRulesPart3] at hrM
                            rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · -- lnim/z
                              obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hkb; simp [toKLevel?] at hkb; subst hkb
                              exact ⟨.zero, by rw [hce.2.2]; rfl, fun ρ => by simp [Level.eval],
                                fun h => (h rfl).elim⟩
                            · -- lnim/s
                              obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                              have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hm
                              rw [hce.2.1] at hkb; simp only [toKLevel?, Option.map_eq_some_iff] at hkb
                              obtain ⟨kv, hkv, rfl⟩ := hkb
                              have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                              have hsv' : toKLevel? (.app "l-succ" [hoSWKey τ 0 (.vLocal 1)]) = some (.succ kv) := by
                                simp [toKLevel?, hkv]
                              obtain ⟨kr, hkr, hem, _⟩ := lvl_mk_max_sound hS hΓ' hka' hsv' hm
                              refine ⟨kr, by rw [hce.2.2]; exact hkr, fun ρ => ?_, normZeroSharp_of_pos ?_⟩
                              · have := hem ρ; simp only [Level.eval] at this ⊢; exact this
                              · have := hem (fun _ => 1); simp only [Level.eval] at this; omega
                            · -- lnim/max
                              obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                              obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                              obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                              rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                              have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                              have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                              have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ List.mem_cons_self)))
                              dsimp only [PremHoldsCtx, M] at ih1 ih2
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                              rw [hce.2.1] at hkb; simp only [toKLevel?] at hkb
                              cases hb1 : toKLevel? (hoSWKey τ 0 (.vLocal 1)) with
                              | none => simp [hb1] at hkb
                              | some lb1 =>
                                  cases hb2 : toKLevel? (hoSWKey τ 0 (.vLocal 3)) with
                                  | none => simp [hb1, hb2] at hkb
                                  | some lb2 =>
                                      simp [hb1, hb2] at hkb; subst hkb
                                      have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                                      obtain ⟨kr1, hkr1, he1, hs1⟩ := ih1 hΓ' ka lb1 hka' hb1
                                      obtain ⟨kr2, hkr2, he2, hs2⟩ := ih2 hΓ' ka lb2 hka' hb2
                                      obtain ⟨kr, hkr, hem, hsm⟩ := lvl_mk_max_sound hS hΓ' hkr1 hkr2 hm
                                      refine ⟨kr, by rw [hce.2.2]; exact hkr, fun ρ => ?_, hsm hs1 hs2⟩
                                      have h0 := hem ρ; have h1 := he1 ρ; have h2 := he2 ρ
                                      simp only [Level.eval] at h0 h1 h2 ⊢
                                      by_cases z1 : Level.eval ρ lb1 = 0 <;>
                                      by_cases z2 : Level.eval ρ lb2 = 0 <;> simp [z1, z2] at h1 h2 ⊢ <;> omega
                            · -- lnim/imax
                              obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                              obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                              obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                              rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                              have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                              have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                              have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ List.mem_cons_self)))
                              dsimp only [PremHoldsCtx, M] at ih1 ih2
                              simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                              rw [hce.2.1] at hkb; simp only [toKLevel?] at hkb
                              cases hb1 : toKLevel? (hoSWKey τ 0 (.vLocal 3)) with
                              | none => simp [hb1] at hkb
                              | some lb1 =>
                                  cases hb2 : toKLevel? (hoSWKey τ 0 (.vLocal 1)) with
                                  | none => simp [hb1, hb2] at hkb
                                  | some lb2 =>
                                      simp [hb1, hb2] at hkb; subst hkb
                                      have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                                      obtain ⟨kr1, hkr1, he1, hs1⟩ := ih1 hΓ' ka lb2 hka' hb2
                                      obtain ⟨kr2, hkr2, he2, hs2⟩ := ih2 hΓ' lb1 lb2 hb1 hb2
                                      obtain ⟨kr, hkr, hem, hsm⟩ := lvl_mk_max_sound hS hΓ' hkr1 hkr2 hm
                                      refine ⟨kr, by rw [hce.2.2]; exact hkr, fun ρ => ?_, hsm hs1 hs2⟩
                                      have h0 := hem ρ; have h1 := he1 ρ; have h2 := he2 ρ
                                      simp only [Level.eval] at h0 h1 h2 ⊢
                                      by_cases z2 : Level.eval ρ lb2 = 0 <;> simp [z2] at h1 h2 ⊢ <;> omega
                            · -- lnim/pz
                              obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hka; simp [toKLevel?] at hka; subst hka
                              rw [hce.2.1] at hkb; simp only [toKLevel?, Option.map_eq_some_iff] at hkb
                              obtain ⟨kp, hkp, rfl⟩ := hkb
                              refine ⟨.param kp, by rw [hce.2.2]; simp [toKLevel?, hkp], fun ρ => ?_,
                                normZeroSharp_of_pos (by simp [Level.eval])⟩
                              simp only [Level.eval]; by_cases zp : ρ kp = 0 <;> simp [zp]
                            · -- lnim/p1
                              obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.1] at hka; simp [toKLevel?] at hka; subst hka
                              rw [hce.2.1] at hkb; simp only [toKLevel?, Option.map_eq_some_iff] at hkb
                              obtain ⟨kp, hkp, rfl⟩ := hkb
                              refine ⟨.param kp, by rw [hce.2.2]; simp [toKLevel?, hkp], fun ρ => ?_,
                                normZeroSharp_of_pos (by simp [Level.eval])⟩
                              simp only [Level.eval]; by_cases zp : ρ kp = 0 <;> simp [zp] <;> omega
                            · -- lnim/peq
                              obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              have hab : a = b := hce.1.trans hce.2.1.symm
                              subst hab; rw [hka] at hkb; cases Option.some.inj hkb
                              rw [hce.1] at hka; simp only [toKLevel?, Option.map_eq_some_iff] at hka
                              obtain ⟨kp, hkp, rfl⟩ := hka
                              refine ⟨.param kp, by rw [hce.2.2]; simp [toKLevel?, hkp], fun ρ => ?_,
                                normZeroSharp_of_pos (by simp [Level.eval])⟩
                              simp only [Level.eval]; by_cases zp : ρ kp = 0 <;> simp [zp]
                            · -- lnim/pgen
                              obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                              simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                              rw [hce.2.1] at hkb; simp only [toKLevel?, Option.map_eq_some_iff] at hkb
                              obtain ⟨kp, hkp, rfl⟩ := hkb
                              refine ⟨.imax ka (.param kp),
                                by rw [hce.2.2]; simp [toKLevel?, ← hce.1, hka, hkp],
                                semEq_refl _,
                                normZeroSharp_of_pos (by simp [Level.eval]; omega)⟩
                        | cons _ _ => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ka kb ha hb

/-- Soundness of `lvl-norm` (`5` rules `lnorm/z..lnorm/im`):
    preserves `Level.SemEq` and establishes `NormZeroSharp`. -/
theorem lvl_norm_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u r : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-norm" [u, r])) :
    ∃ kr : KLevel, toKLevel? r = some kr ∧
      Level.SemEq kr ku ∧ NormZeroSharp kr := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-norm" [u, r] =>
        ∀ ku, toKLevel? u = some ku →
          ∃ kr : KLevel, toKLevel? r = some kr ∧ Level.SemEq kr ku ∧ NormZeroSharp kr
    | _ => True
  have hall : M Γ (.app "lvl-norm" [u, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-norm"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-norm"
          · subst hh
            cases args with
            | cons u rest =>
                cases rest with
                | cons r nil_ =>
                    cases nil_ with
                    | nil =>
                        intro ku hku
                        obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [28, 29, 30, 31, 32]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart3] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hku; simp [toKLevel?] at hku; subst hku
                          exact ⟨.zero, by rw [hce.2]; rfl, semEq_refl _, fun h => (h rfl).elim⟩
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                          obtain ⟨kp, hkp, rfl⟩ := hku
                          exact ⟨.param kp, by rw [hce.2]; simp [toKLevel?, hkp], semEq_refl _,
                            normZeroSharp_of_pos (by simp [Level.eval])⟩
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          have hms := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih hms
                          rw [hce.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                          obtain ⟨la, hla, rfl⟩ := hku
                          obtain ⟨la', hla', hea, _⟩ := ih hΓ' la hla
                          obtain ⟨kr, hkr, hes, hsh⟩ := lvl_mk_succ_sound hS hΓ' hla' hms
                          refine ⟨kr, by rw [hce.2]; exact hkr, fun ρ => ?_, hsh⟩
                          have h1 := hes ρ; have h2 := hea ρ; simp only [Level.eval] at h1 h2 ⊢; omega
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          have hmm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hmm
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [ha] at hku
                          | some la =>
                              cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                              | none => simp [ha, hb] at hku
                              | some lb =>
                                  simp [ha, hb] at hku; subst hku
                                  obtain ⟨la', hla', hea, hsa⟩ := ih1 hΓ' la ha
                                  obtain ⟨lb', hlb', heb, hsb⟩ := ih2 hΓ' lb hb
                                  obtain ⟨kr, hkr, hem, hsm⟩ := lvl_mk_max_sound hS hΓ' hla' hlb' hmm
                                  refine ⟨kr, by rw [hce.2]; exact hkr, fun ρ => ?_, hsm hsa hsb⟩
                                  have h0 := hem ρ; have h1 := hea ρ; have h2 := heb ρ
                                  simp only [Level.eval] at h0 h1 h2 ⊢; omega
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                          obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                          rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                          have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                          have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          have hni := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                          dsimp only [PremHoldsCtx, M] at ih1 ih2
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hni
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [ha] at hku
                          | some la =>
                              cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                              | none => simp [ha, hb] at hku
                              | some lb =>
                                  simp [ha, hb] at hku; subst hku
                                  obtain ⟨la', hla', hea, _⟩ := ih1 hΓ' la ha
                                  obtain ⟨lb', hlb', heb, _⟩ := ih2 hΓ' lb hb
                                  obtain ⟨kr, hkr, hei, hsi⟩ := lvl_norm_imax_sound hS hΓ' hla' hlb' hni
                                  refine ⟨kr, by rw [hce.2]; exact hkr, fun ρ => ?_, hsi⟩
                                  rw [hei ρ]; simp only [Level.eval, hea ρ, heb ρ]
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ku hu

/-- Sharp soundness of `lvl-is-zero` (`liz/z`, `liz/nz`):
    `tt` implies `SemEq ku .zero`, and `ff` implies `¬ SemEq ku .zero`. -/
theorem lvl_is_zero_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u b : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-is-zero" [u, b])) :
    (b = .app "tt" [] ∧ Level.SemEq ku .zero) ∨
    (b = .app "ff" [] ∧ ¬ Level.SemEq ku .zero) := by
  obtain ⟨rl, hrM, inst, hi, hceq, hp⟩ := inv_part3 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [12, 13]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart3] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
    have hn := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hn
    have hu' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ku := by rw [← hce.1]; exact hu
    obtain ⟨kr, hkr, heq, _⟩ := lvl_norm_sound hS hΓ hu' hn
    simp [toKLevel?] at hkr; subst hkr
    exact .inl ⟨hce.2, semEq_symm heq⟩
  · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
    obtain ⟨hnez, hnil⟩ := inv_prem_neq hp1
    rw [inv_prem_nil hnil] at hps1
    have hne := hoDiffers_neq_loc_const hwf (by decide) (by decide) hnez
    have hn := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hn
    have hu' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ku := by rw [← hce.1]; exact hu
    obtain ⟨kr, hkr, heq, hsh⟩ := lvl_norm_sound hS hΓ hu' hn
    have hkrne : kr ≠ .zero := by
      intro h0; subst h0; exact hne (mkKLevel_of_toKLevel? hkr)
    exact .inr ⟨hce.2, fun h0 => not_semEq_zero_of_sharp hsh hkrne (semEq_trans heq h0)⟩

theorem lvl_is_zero_tt {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-is-zero" [u, .app "tt" []])) :
    Level.SemEq ku .zero := by
  rcases lvl_is_zero_sound hS hΓ hu hd with ⟨_, h⟩ | ⟨hf, _⟩
  · exact h
  · exact absurd (Term.app.inj hf).1 (by decide)

theorem lvl_is_zero_ff {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-is-zero" [u, .app "ff" []])) :
    ¬ Level.SemEq ku .zero := by
  rcases lvl_is_zero_sound hS hΓ hu hd with ⟨ht, _⟩ | ⟨_, h⟩
  · exact absurd (Term.app.inj ht).1 (by decide)
  · exact h

/-! ## 6. Parallel Level Parameter Substitution (`lvl-lkp`, `lvl-subst`, `lvls-subst` — 10 rules) -/

/-- Exact agreement between `lvl-lkp` (`llkp/nil`, `llkp/hit`, `llkp/miss`) and
    `(Level.lookupParam kp kps kus).getD (.param kp)`. -/
theorem lvl_lkp_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {p ps us r : TTerm} {kp : KName} {kps : List KName} {kus : List KLevel}
    (hp0 : toKName? p = some kp) (hps0 : toKNameList? ps = some kps)
    (hus0 : toKLevelList? us = some kus)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-lkp" [p, ps, us, r])) :
    toKLevel? r = some ((Level.lookupParam kp kps kus).getD (.param kp)) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-lkp" [p, ps, us, r] =>
        ∀ kp kps kus, toKName? p = some kp → toKNameList? ps = some kps →
          toKLevelList? us = some kus →
          toKLevel? r = some ((Level.lookupParam kp kps kus).getD (.param kp))
    | _ => True
  have hall : M Γ (.app "lvl-lkp" [p, ps, us, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-lkp"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-lkp"
          · subst hh
            cases args with
            | cons p r1 =>
                cases r1 with
                | cons ps r2 =>
                    cases r2 with
                    | cons us r3 =>
                        cases r3 with
                        | cons r nil_ =>
                            cases nil_ with
                            | nil =>
                                intro kp kps kus hkp hkps hkus
                                obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [33, 34, 35]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart3] at hrM
                                rcases hrM with rfl | rfl | rfl
                                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  rw [hce.2.1] at hkps; simp [toKNameList?] at hkps; subst hkps
                                  rw [hce.2.2.1] at hkus; simp [toKLevelList?] at hkus; subst hkus
                                  rw [hce.2.2.2]; simp [toKLevel?, ← hce.1, hkp, Level.lookupParam]
                                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  rw [hce.2.1] at hkps; simp only [toKNameList?] at hkps
                                  rw [← hce.1, hkp] at hkps
                                  cases htl : toKNameList? (hoSWKey τ 0 (.vLocal 1)) with
                                  | none => simp [htl] at hkps
                                  | some ps' =>
                                      simp [htl] at hkps; subst hkps
                                      rw [hce.2.2.1] at hkus; simp only [toKLevelList?] at hkus
                                      cases hu0 : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                                      | none => simp [hu0] at hkus
                                      | some u0 =>
                                          cases hus' : toKLevelList? (hoSWKey τ 0 (.vLocal 3)) with
                                          | none => simp [hu0, hus'] at hkus
                                          | some us' =>
                                              simp [hu0, hus'] at hkus; subst hkus
                                              rw [hce.2.2.2, hu0]; simp [Level.lookupParam]
                                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨hneq, hp1⟩ := inv_prem_neq hpi
                                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps1
                                  have hne := hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hneq
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                                  rw [hce.2.1] at hkps; simp only [toKNameList?] at hkps
                                  cases hq : toKName? (hoSWKey τ 0 (.vLocal 1)) with
                                  | none => simp [hq] at hkps
                                  | some kq =>
                                      cases htl : toKNameList? (hoSWKey τ 0 (.vLocal 2)) with
                                      | none => simp [hq, htl] at hkps
                                      | some ps' =>
                                          simp [hq, htl] at hkps; subst hkps
                                          rw [hce.2.2.1] at hkus; simp only [toKLevelList?] at hkus
                                          cases hu0 : toKLevel? (hoSWKey τ 0 (.vLocal 5)) with
                                          | none => simp [hu0] at hkus
                                          | some u0 =>
                                              cases hus' : toKLevelList? (hoSWKey τ 0 (.vLocal 3)) with
                                              | none => simp [hu0, hus'] at hkus
                                              | some us' =>
                                                  simp [hu0, hus'] at hkus; subst hkus
                                                  have hkp' : toKName? (hoSWKey τ 0 (.vLocal 0)) = some kp := by
                                                    rw [← hce.1]; exact hkp
                                                  have hkpq : kp ≠ kq := fun he => by
                                                    subst he; exact hne (toKName?_inj hkp' hq)
                                                  have hbf : (kp == kq) = false := beq_false_of_ne hkpq
                                                  rw [hce.2.2.2, ih hΓ' kp ps' us' hkp' htl hus']
                                                  simp [Level.lookupParam, hbf]
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kp kps kus hp0 hps0 hus0

/-- Soundness of `lvl-subst` (`5` rules `lsub/z..lsub/im`):
    result decodes to a `KLevel` semantically equivalent to `Level.substParams kps kus ku`. -/
theorem lvl_subst_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ps us u r : TTerm} {kps : List KName} {kus : List KLevel} {ku : KLevel}
    (hps0 : toKNameList? ps = some kps) (hus0 : toKLevelList? us = some kus)
    (hu0 : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-subst" [ps, us, u, r])) :
    ∃ kr : KLevel, toKLevel? r = some kr ∧
      Level.SemEq kr (Level.substParams kps kus ku) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-subst" [ps, us, u, r] =>
        ∀ kps kus ku, toKNameList? ps = some kps → toKLevelList? us = some kus →
          toKLevel? u = some ku →
          ∃ kr : KLevel, toKLevel? r = some kr ∧ Level.SemEq kr (Level.substParams kps kus ku)
    | _ => True
  have hall : M Γ (.app "lvl-subst" [ps, us, u, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-subst"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-subst"
          · subst hh
            cases args with
            | cons ps r1 =>
                cases r1 with
                | cons us r2 =>
                    cases r2 with
                    | cons u r3 =>
                        cases r3 with
                        | cons r nil_ =>
                            cases nil_ with
                            | nil =>
                                intro kps kus ku hkps hkus hku
                                obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [36, 37, 38, 39, 40]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart3] at hrM
                                rcases hrM with rfl | rfl | rfl | rfl | rfl
                                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  rw [hce.2.2.1] at hku; simp [toKLevel?] at hku; subst hku
                                  exact ⟨.zero, by rw [hce.2.2.2]; rfl, semEq_refl _⟩
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                                  have hlkp := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hlkp
                                  rw [hce.2.2.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                                  obtain ⟨kp, hkp, rfl⟩ := hku
                                  have hkps' : toKNameList? (hoSWKey τ 0 (.vLocal 1)) = some kps := by rw [← hce.1]; exact hkps
                                  have hkus' : toKLevelList? (hoSWKey τ 0 (.vLocal 2)) = some kus := by rw [← hce.2.1]; exact hkus
                                  exact ⟨_, by rw [hce.2.2.2]; exact lvl_lkp_sound hS hΓ' hkp hkps' hkus' hlkp,
                                    semEq_refl _⟩
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                                  have hms := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih hms
                                  rw [hce.2.2.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                                  obtain ⟨la, hla, rfl⟩ := hku
                                  have hkps' : toKNameList? (hoSWKey τ 0 (.vLocal 0)) = some kps := by rw [← hce.1]; exact hkps
                                  have hkus' : toKLevelList? (hoSWKey τ 0 (.vLocal 1)) = some kus := by rw [← hce.2.1]; exact hkus
                                  obtain ⟨la', hla', hea⟩ := ih hΓ' kps kus la hkps' hkus' hla
                                  obtain ⟨kr, hkr, hes, _⟩ := lvl_mk_succ_sound hS hΓ' hla' hms
                                  refine ⟨kr, by rw [hce.2.2.2]; exact hkr, fun ρ => ?_⟩
                                  rw [hes ρ]; simp only [Level.substParams, Level.eval, hea ρ]
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                                  have hmm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hmm
                                  rw [hce.2.2.1] at hku; simp only [toKLevel?] at hku
                                  cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                                  | none => simp [ha] at hku
                                  | some la =>
                                      cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 4)) with
                                      | none => simp [ha, hb] at hku
                                      | some lb =>
                                          simp [ha, hb] at hku; subst hku
                                          have hkps' : toKNameList? (hoSWKey τ 0 (.vLocal 0)) = some kps := by rw [← hce.1]; exact hkps
                                          have hkus' : toKLevelList? (hoSWKey τ 0 (.vLocal 1)) = some kus := by rw [← hce.2.1]; exact hkus
                                          obtain ⟨la', hla', hea⟩ := ih1 hΓ' kps kus la hkps' hkus' ha
                                          obtain ⟨lb', hlb', heb⟩ := ih2 hΓ' kps kus lb hkps' hkus' hb
                                          obtain ⟨kr, hkr, hem, _⟩ := lvl_mk_max_sound hS hΓ' hla' hlb' hmm
                                          refine ⟨kr, by rw [hce.2.2.2]; exact hkr, fun ρ => ?_⟩
                                          rw [hem ρ]; simp only [Level.substParams, Level.eval_mkMax, Level.eval, hea ρ, heb ρ]
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                                  have hni := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hni
                                  rw [hce.2.2.1] at hku; simp only [toKLevel?] at hku
                                  cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                                  | none => simp [ha] at hku
                                  | some la =>
                                      cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 4)) with
                                      | none => simp [ha, hb] at hku
                                      | some lb =>
                                          simp [ha, hb] at hku; subst hku
                                          have hkps' : toKNameList? (hoSWKey τ 0 (.vLocal 0)) = some kps := by rw [← hce.1]; exact hkps
                                          have hkus' : toKLevelList? (hoSWKey τ 0 (.vLocal 1)) = some kus := by rw [← hce.2.1]; exact hkus
                                          obtain ⟨la', hla', hea⟩ := ih1 hΓ' kps kus la hkps' hkus' ha
                                          obtain ⟨lb', hlb', heb⟩ := ih2 hΓ' kps kus lb hkps' hkus' hb
                                          obtain ⟨kr, hkr, hei, _⟩ := lvl_norm_imax_sound hS hΓ' hla' hlb' hni
                                          refine ⟨kr, by rw [hce.2.2.2]; exact hkr, fun ρ => ?_⟩
                                          rw [hei ρ]; simp only [Level.substParams, Level.eval_mkIMax, Level.eval, hea ρ, heb ρ]
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kps kus ku hps0 hus0 hu0

/-- Soundness of `lvls-subst` (`lssub/nil`, `lssub/cons`). -/
theorem lvls_subst_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {ps us ls ls' : TTerm} {kps : List KName} {kus kls : List KLevel}
    (hps0 : toKNameList? ps = some kps) (hus0 : toKLevelList? us = some kus)
    (hls0 : toKLevelList? ls = some kls)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvls-subst" [ps, us, ls, ls'])) :
    ∃ kls' : List KLevel, toKLevelList? ls' = some kls' ∧
      Forall2 Level.SemEq kls' (kls.map (Level.substParams kps kus)) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvls-subst" [ps, us, ls, ls'] =>
        ∀ kps kus kls, toKNameList? ps = some kps → toKLevelList? us = some kus →
          toKLevelList? ls = some kls →
          ∃ kls' : List KLevel, toKLevelList? ls' = some kls' ∧
            Forall2 Level.SemEq kls' (kls.map (Level.substParams kps kus))
    | _ => True
  have hall : M Γ (.app "lvls-subst" [ps, us, ls, ls']) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvls-subst"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvls-subst"
          · subst hh
            cases args with
            | cons ps r1 =>
                cases r1 with
                | cons us r2 =>
                    cases r2 with
                    | cons ls r3 =>
                        cases r3 with
                        | cons ls' nil_ =>
                            cases nil_ with
                            | nil =>
                                intro kps kus kls hkps hkus hkls
                                obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [41, 42]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart3] at hrM
                                rcases hrM with rfl | rfl
                                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  rw [hce.2.2.1] at hkls; simp [toKLevelList?] at hkls; subst hkls
                                  exact ⟨[], by rw [hce.2.2.2]; rfl, .nil⟩
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                                  have hsub := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsub ih
                                  rw [hce.2.2.1] at hkls; simp only [toKLevelList?] at hkls
                                  cases hu : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                                  | none => simp [hu] at hkls
                                  | some ku =>
                                      cases htl : toKLevelList? (hoSWKey τ 0 (.vLocal 4)) with
                                      | none => simp [hu, htl] at hkls
                                      | some tl =>
                                          simp [hu, htl] at hkls; subst hkls
                                          have hkps' : toKNameList? (hoSWKey τ 0 (.vLocal 0)) = some kps := by rw [← hce.1]; exact hkps
                                          have hkus' : toKLevelList? (hoSWKey τ 0 (.vLocal 1)) = some kus := by rw [← hce.2.1]; exact hkus
                                          obtain ⟨ku', hku', heu⟩ := lvl_subst_sound hS hΓ' hkps' hkus' hu hsub
                                          obtain ⟨tl', htl', hetl⟩ := ih hΓ' kps kus tl hkps' hkus' htl
                                          exact ⟨ku' :: tl', by rw [hce.2.2.2]; simp [toKLevelList?, hku', htl'],
                                            .cons heu hetl⟩
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kps kus kls hps0 hus0 hls0

/-! ## 7. Offset Stripping, `imax` Parameter Extraction & Mutual `lvl-leq` / `lvl-eq` (22 rules) -/

/-- Soundness of `lvl-strip` (`lstrip/s`, `lstrip/end`). -/
theorem lvl_strip_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u k b o : TTerm} {ku : KLevel} {nk : Nat}
    (hu : toKLevel? u = some ku) (hk : k = .code (nk : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-strip" [u, k, b, o])) :
    ∃ (kb : KLevel) (no : Nat), toKLevel? b = some kb ∧ o = .code (no : Int) ∧
      ∀ ρ, Level.eval ρ ku + nk = Level.eval ρ kb + no := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-strip" [u, k, b, o] =>
        ∀ (ku : KLevel) (nk : Nat), toKLevel? u = some ku → k = .code (nk : Int) →
          ∃ (kb : KLevel) (no : Nat), toKLevel? b = some kb ∧ o = .code (no : Int) ∧
            ∀ ρ, Level.eval ρ ku + nk = Level.eval ρ kb + no
    | _ => True
  have hall : M Γ (.app "lvl-strip" [u, k, b, o]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-strip"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-strip"
          · subst hh
            cases args with
            | cons u r1 =>
                cases r1 with
                | cons k r2 =>
                    cases r2 with
                    | cons b r3 =>
                        cases r3 with
                        | cons o nil_ =>
                            cases nil_ with
                            | nil =>
                                intro ku nk hku hnk
                                obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [43, 44]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                                dsimp only [ruleAt, lpRulesPart3] at hrM
                                rcases hrM with rfl | rfl
                                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                                  have hsc := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                                  have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                                  dsimp only [PremHoldsCtx, M] at ih
                                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsc ih
                                  obtain ⟨na, hna, hk1, _⟩ := nat_succ_sound hS hΓ' hsc
                                  have heqnk : nk = na := code_nat_inj (hnk.symm.trans (hce.2.1.trans hna))
                                  subst heqnk
                                  rw [hce.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                                  obtain ⟨la, hla, rfl⟩ := hku
                                  obtain ⟨kb, no, hkb, hno, hev⟩ := ih hΓ' la (nk + 1) hla hk1
                                  refine ⟨kb, no, by rw [hce.2.2.1]; exact hkb,
                                    by rw [hce.2.2.2]; exact hno, fun ρ => ?_⟩
                                  have := hev ρ; simp only [Level.eval] at this ⊢; omega
                                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                                  exact ⟨ku, nk, by rw [hce.2.2.1, ← hce.1]; exact hku,
                                    by rw [hce.2.2.2, ← hce.2.1]; exact hnk, fun _ => rfl⟩
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ku nk hu hk

/-- Soundness of `lvl-imax-param` (`4` rules `lfip/im`, `lfip/s`, `lfip/ml`, `lfip/mr`):
    every extracted parameter from a decodable `KLevel` decodes to a valid `KName`. -/
theorem lvl_imax_param_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u p : TTerm} {ku : KLevel} (hu : toKLevel? u = some ku)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-imax-param" [u, p])) :
    ∃ kp : KName, toKName? p = some kp := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-imax-param" [u, p] => ∀ ku, toKLevel? u = some ku → ∃ kp, toKName? p = some kp
    | _ => True
  have hall : M Γ (.app "lvl-imax-param" [u, p]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-imax-param"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr _ hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-imax-param"
          · subst hh
            cases args with
            | cons u rest =>
                cases rest with
                | cons p nil_ =>
                    cases nil_ with
                    | nil =>
                        intro ku hku
                        obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [45, 46, 47, 48]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart3] at hrM
                        rcases hrM with rfl | rfl | rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [ha] at hku
                          | some _ =>
                              cases hp' : toKName? (hoSWKey τ 0 (.vLocal 1)) with
                              | none => simp [ha, hp'] at hku
                              | some kp => exact ⟨kp, by rw [hce.2]; exact hp'⟩
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hku; simp only [toKLevel?, Option.map_eq_some_iff] at hku
                          obtain ⟨la, hla, _⟩ := hku
                          rw [hce.2]; exact ih hΓ' la hla
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [ha] at hku
                          | some la => rw [hce.2]; exact ih hΓ' la ha
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi; rw [inv_prem_nil hnil] at hps1
                          have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                          rw [hce.1] at hku; simp only [toKLevel?] at hku
                          cases ha : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                          | none => simp [ha] at hku
                          | some _ =>
                              cases hb : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                              | none => simp [ha, hb] at hku
                              | some lb => rw [hce.2]; exact ih hΓ' lb hb
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ku hu

/-- Mutual soundness of `lvl-leq`, `lvl-leq-n`, and `lvl-split` (`12` rules `49..60`),
    including Lean 4 `#14613` case-splitting `ρ p = 0 ∨ ρ p = m + 1`. -/
private theorem lvl_order_mutual_sound {maxNat store} (hS : StoreHeadsOnly store) :
    ∀ {Γ : TCtx} {j : TTerm}, SDerivable (LeanTheory maxNat store) Γ j →
      CtxOnlyFamHeads Γ →
      match j with
      | .app "lvl-leq" [a, b] =>
          ∀ ka kb, toKLevel? a = some ka → toKLevel? b = some kb → Level.SemLe ka kb
      | .app "lvl-leq-n" [a, b] =>
          ∀ ka kb, toKLevel? a = some ka → toKLevel? b = some kb → Level.SemLe ka kb
      | .app "lvl-split" [p, a, b] =>
          ∀ kp ka kb, toKName? p = some kp → toKLevel? a = some ka →
            toKLevel? b = some kb → Level.SemLe ka kb
      | _ => True := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-leq" [a, b] =>
        ∀ ka kb, toKLevel? a = some ka → toKLevel? b = some kb → Level.SemLe ka kb
    | .app "lvl-leq-n" [a, b] =>
        ∀ ka kb, toKLevel? a = some ka → toKLevel? b = some kb → Level.SemLe ka kb
    | .app "lvl-split" [p, a, b] =>
        ∀ kp ka kb, toKName? p = some kp → toKLevel? a = some ka →
          toKLevel? b = some kb → Level.SemLe ka kb
    | _ => True
  intro Γ j hd
  exact sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases h1 : h = "lvl-leq"
          · subst h1; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · by_cases h2 : h = "lvl-leq-n"
            · subst h2; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
            · by_cases h3 : h = "lvl-split"
              · subst h3; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
              · simp [h1, h2, h3]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases h1 : h = "lvl-leq"
          · subst h1
            cases args with
            | cons a r1 =>
                cases r1 with
                | cons b nil_ =>
                    cases nil_ with
                    | nil =>
                        intro ka kb hka hkb
                        obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [49]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM; subst hrM
                        dsimp only [ruleAt, lpRulesPart3] at hi
                        obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                        obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                        obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                        obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                        rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                        have hna := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                        have hnb := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                        have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ List.mem_cons_self))
                        dsimp only [PremHoldsCtx, M] at ih
                        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hna hnb ih
                        have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                        have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 2)) = some kb := by rw [← hce.2]; exact hkb
                        obtain ⟨ka', hka'', hea, _⟩ := lvl_norm_sound hS hΓ' hka' hna
                        obtain ⟨kb', hkb'', heb, _⟩ := lvl_norm_sound hS hΓ' hkb' hnb
                        have hle := ih hΓ' ka' kb' hka'' hkb''
                        intro ρ; rw [← hea ρ, ← heb ρ]; exact hle ρ
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · by_cases h2 : h = "lvl-leq-n"
            · subst h2
              cases args with
              | cons a r1 =>
                  cases r1 with
                  | cons b nil_ =>
                      cases nil_ with
                      | nil =>
                          intro ka kb hka hkb
                          obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (ks := [50, 51, 52, 53, 54, 55, 56, 57, 58, 59]) (by decide)
                          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                          dsimp only [ruleAt, lpRulesPart3] at hrM
                          rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · -- lleqn/refl
                            obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            have hab : a = b := hce.1.trans hce.2.symm
                            subst hab; rw [hka] at hkb; cases Option.some.inj hkb
                            intro ρ; exact Nat.le_refl _
                          · -- lleqn/zero
                            obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                            rw [hce.1] at hka; simp [toKLevel?] at hka; subst hka
                            intro ρ; exact Nat.zero_le _
                          · -- lleqn/maxl
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                            obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                            obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                            rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                            have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                            have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih1 ih2
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                            rw [hce.1] at hka; simp only [toKLevel?] at hka
                            cases ha1 : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                            | none => simp [ha1] at hka
                            | some la1 =>
                                cases ha2 : toKLevel? (hoSWKey τ 0 (.vLocal 1)) with
                                | none => simp [ha1, ha2] at hka
                                | some la2 =>
                                    simp [ha1, ha2] at hka; subst hka
                                    have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 2)) = some kb := by rw [← hce.2]; exact hkb
                                    intro ρ
                                    have l1 := ih1 hΓ' la1 kb ha1 hkb' ρ
                                    have l2 := ih2 hΓ' la2 kb ha2 hkb' ρ
                                    simp only [Level.eval]; omega
                          · -- lleqn/maxr1
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨_, p2⟩ := inv_prem_neq p1
                            obtain ⟨_, p3⟩ := inv_prem_neq p2
                            obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom p3
                            rw [inv_prem_nil hnil] at hps1
                            have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                            rw [hce.2] at hkb; simp only [toKLevel?] at hkb
                            cases hb1 : toKLevel? (hoSWKey τ 0 (.vLocal 1)) with
                            | none => simp [hb1] at hkb
                            | some lb1 =>
                                cases hb2 : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                                | none => simp [hb1, hb2] at hkb
                                | some lb2 =>
                                    simp [hb1, hb2] at hkb; subst hkb
                                    have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                                    intro ρ; have l1 := ih hΓ' ka lb1 hka' hb1 ρ
                                    simp only [Level.eval]; omega
                          · -- lleqn/maxr2
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨_, p2⟩ := inv_prem_neq p1
                            obtain ⟨_, p3⟩ := inv_prem_neq p2
                            obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom p3
                            rw [inv_prem_nil hnil] at hps1
                            have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                            rw [hce.2] at hkb; simp only [toKLevel?] at hkb
                            cases hb1 : toKLevel? (hoSWKey τ 0 (.vLocal 1)) with
                            | none => simp [hb1] at hkb
                            | some lb1 =>
                                cases hb2 : toKLevel? (hoSWKey τ 0 (.vLocal 2)) with
                                | none => simp [hb1, hb2] at hkb
                                | some lb2 =>
                                    simp [hb1, hb2] at hkb; subst hkb
                                    have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                                    intro ρ; have l2 := ih hΓ' ka lb2 hka' hb2 ρ
                                    simp only [Level.eval]; omega
                          · -- lleqn/succ
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom p1
                            rw [inv_prem_nil hnil] at hps1
                            have ih := hhold _ (hps1 ▸ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
                            rw [hce.1] at hka; simp only [toKLevel?, Option.map_eq_some_iff] at hka
                            rw [hce.2] at hkb; simp only [toKLevel?, Option.map_eq_some_iff] at hkb
                            obtain ⟨la, hla, rfl⟩ := hka; obtain ⟨lb, hlb, rfl⟩ := hkb
                            intro ρ; have l := ih hΓ' la lb hla hlb ρ
                            simp only [Level.eval]; omega
                          · -- lleqn/base-z
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨_, p2⟩ := inv_prem_neq p1
                            obtain ⟨_, p3⟩ := inv_prem_neq p2
                            obtain ⟨_, p4⟩ := inv_prem_neq p3
                            obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom p4
                            obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                            obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                            rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                            have hsa := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                            have hsb := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                            have hble := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self)))
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsa hsb hble
                            have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                            have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 1)) = some kb := by rw [← hce.2]; exact hkb
                            obtain ⟨kba, noa, hkba, hnoa, heva⟩ := lvl_strip_sound hS hΓ' hka' rfl hsa
                            obtain ⟨kbb, nob, _, hnob, hevb⟩ := lvl_strip_sound hS hΓ' hkb' rfl hsb
                            simp [toKLevel?] at hkba; subst hkba
                            rw [hnoa, hnob] at hble
                            have hle := nat_ble_tt hS hΓ' hble
                            intro ρ
                            have ea := heva ρ; have eb := hevb ρ
                            simp only [Level.eval] at ea eb; omega
                          · -- lleqn/base-eq
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨_, p2⟩ := inv_prem_neq p1
                            obtain ⟨_, p3⟩ := inv_prem_neq p2
                            obtain ⟨_, p4⟩ := inv_prem_neq p3
                            obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom p4
                            obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                            obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                            rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                            have hsa := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                            have hsb := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                            have hble := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self)))
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsa hsb hble
                            have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                            have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 1)) = some kb := by rw [← hce.2]; exact hkb
                            obtain ⟨kba, noa, hkba, hnoa, heva⟩ := lvl_strip_sound hS hΓ' hka' rfl hsa
                            obtain ⟨kbb, nob, hkbb, hnob, hevb⟩ := lvl_strip_sound hS hΓ' hkb' rfl hsb
                            rw [hkba] at hkbb; cases Option.some.inj hkbb
                            rw [hnoa, hnob] at hble
                            have hle := nat_ble_tt hS hΓ' hble
                            intro ρ
                            have ea := heva ρ; have eb := hevb ρ; omega
                          · -- lleqn/split-l
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨_, p2⟩ := inv_prem_neq p1
                            obtain ⟨_, p3⟩ := inv_prem_neq p2
                            obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom p3
                            obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                            rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                            have hfip := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                            have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hfip ih
                            have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                            have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 1)) = some kb := by rw [← hce.2]; exact hkb
                            obtain ⟨kp, hkp⟩ := lvl_imax_param_sound hS hΓ' hka' hfip
                            exact ih hΓ' kp ka kb hkp hka' hkb'
                          · -- lleqn/split-r
                            obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                            obtain ⟨_, p1⟩ := inv_prem_neq hpi
                            obtain ⟨_, p2⟩ := inv_prem_neq p1
                            obtain ⟨_, p3⟩ := inv_prem_neq p2
                            obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom p3
                            obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                            rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                            have hfip := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                            have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                            dsimp only [PremHoldsCtx, M] at ih
                            simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                              Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hfip ih
                            have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ka := by rw [← hce.1]; exact hka
                            have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 1)) = some kb := by rw [← hce.2]; exact hkb
                            obtain ⟨kp, hkp⟩ := lvl_imax_param_sound hS hΓ' hkb' hfip
                            exact ih hΓ' kp ka kb hkp hka' hkb'
                      | cons _ _ => trivial
                  | nil => trivial
              | nil => trivial
            · by_cases h3 : h = "lvl-split"
              · subst h3
                cases args with
                | cons p r1 =>
                    cases r1 with
                    | cons a r2 =>
                        cases r2 with
                        | cons b nil_ =>
                            cases nil_ with
                            | nil =>
                                intro kp ka kb hkp hka hkb
                                obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  (by decide) (by decide) (ks := [60]) (by decide)
                                simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM; subst hrM
                                dsimp only [ruleAt, lpRulesPart3] at hi
                                obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                                obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                                obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                                obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
                                obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
                                obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
                                obtain ⟨ps6, hps6, hnil⟩ := inv_prem_atom hp5
                                rw [inv_prem_nil hnil] at hps6; rw [hps6] at hps5; rw [hps5] at hps4
                                rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                                have hsa0 := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                                have hsb0 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                                have ih0 := hhold _ (hps1 ▸ List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ List.mem_cons_self))
                                have hsa1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                                have hsb1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                    (List.mem_cons_of_mem _ List.mem_cons_self)))))
                                have ih1 := hhold _ (hps1 ▸ List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                                dsimp only [PremHoldsCtx, M] at ih0 ih1
                                simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                                  Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsa0 hsb0 ih0 hsa1 hsb1 ih1
                                have hkp' : toKName? (hoSWKey τ 0 (.vLocal 0)) = some kp := by rw [← hce.1]; exact hkp
                                have hka' : toKLevel? (hoSWKey τ 0 (.vLocal 1)) = some ka := by rw [← hce.2.1]; exact hka
                                have hkb' : toKLevel? (hoSWKey τ 0 (.vLocal 3)) = some kb := by rw [← hce.2.2]; exact hkb
                                have hpsL : toKNameList? (.app "cons" [hoSWKey τ 0 (.vLocal 0), .app "nil" []]) = some [kp] := by
                                  simp [toKNameList?, hkp']
                                have hzL : toKLevelList? (.app "cons" [.app "l-zero" [], .app "nil" []]) = some [.zero] := rfl
                                have hsL : toKLevelList? (.app "cons" [.app "l-succ" [.app "l-param" [hoSWKey τ 0 (.vLocal 0)]], .app "nil" []]) =
                                    some [.succ (.param kp)] := by
                                  simp [toKLevelList?, toKLevel?, hkp']
                                obtain ⟨ka0, hka0, hea0⟩ := lvl_subst_sound hS hΓ' hpsL hzL hka' hsa0
                                obtain ⟨kb0, hkb0, heb0⟩ := lvl_subst_sound hS hΓ' hpsL hzL hkb' hsb0
                                obtain ⟨ka1, hka1, hea1⟩ := lvl_subst_sound hS hΓ' hpsL hsL hka' hsa1
                                obtain ⟨kb1, hkb1, heb1⟩ := lvl_subst_sound hS hΓ' hpsL hsL hkb' hsb1
                                have hle0 := ih0 hΓ' ka0 kb0 hka0 hkb0
                                have hle1 := ih1 hΓ' ka1 kb1 hka1 hkb1
                                intro ρ
                                cases hρp : ρ kp with
                                | zero =>
                                    have h0 := hle0 ρ
                                    rw [hea0 ρ, heb0 ρ, eval_substParams, eval_substParams] at h0
                                    have hf : (fun n => Level.eval ρ ((Level.lookupParam n [kp] [.zero]).getD (.param n))) = ρ := by
                                      funext n; simp only [Level.lookupParam]
                                      by_cases hn : n = kp
                                      · subst hn; simp [Level.eval, hρp]
                                      · simp [beq_false_of_ne hn, Level.eval]
                                    simpa [hf] using h0
                                | succ m =>
                                    let ρ' : KName → Nat := fun n => if n = kp then m else ρ n
                                    have h1 := hle1 ρ'
                                    rw [hea1 ρ', heb1 ρ', eval_substParams, eval_substParams] at h1
                                    have hf : (fun n => Level.eval ρ' ((Level.lookupParam n [kp] [.succ (.param kp)]).getD (.param n))) = ρ := by
                                      funext n; simp only [Level.lookupParam]
                                      by_cases hn : n = kp
                                      · subst hn; simp [Level.eval, ρ', hρp]
                                      · simp [beq_false_of_ne hn, Level.eval, ρ', hn]
                                    simpa [hf] using h1
                            | cons _ _ => trivial
                        | nil => trivial
                    | nil => trivial
                | nil => trivial
              · simp [h1, h2, h3]
      | _ => trivial) hd

/-- **Main universe inequality soundness (`lvl-leq`):** every derived `lvl-leq a b` on decodable
    levels satisfies `TCalcSpec.LeanKernel.Level.SemLe ka kb`. -/
theorem lvl_leq_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b : TTerm} {ka kb : KLevel}
    (ha : toKLevel? a = some ka) (hb : toKLevel? b = some kb)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-leq" [a, b])) :
    Level.SemLe ka kb :=
  lvl_order_mutual_sound hS hd hΓ ka kb ha hb

/-- **Main universe equivalence soundness (`lvl-eq`, `leq/refl`, `leq/mut`):** every derived
    `lvl-eq u v` on decodable levels satisfies `TCalcSpec.LeanKernel.Level.SemEq ku kv`. -/
theorem lvl_eq_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {u v : TTerm} {ku kv : KLevel}
    (hu : toKLevel? u = some ku) (hv : toKLevel? v = some kv)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-eq" [u, v])) :
    Level.SemEq ku kv := by
  obtain ⟨rl, hrM, inst, hi, hceq, hp⟩ := inv_part3 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [61, 62]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart3] at hrM
  rcases hrM with rfl | rfl
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    have huv : u = v := hce.1.trans hce.2.symm
    subst huv; rw [hu] at hv; cases Option.some.inj hv
    exact semEq_refl _
  · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hceq] at hce
    obtain ⟨_, p1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom p1
    obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
    rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
    have h1 := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
    have h2 := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2
    have hu' : toKLevel? (hoSWKey τ 0 (.vLocal 0)) = some ku := by rw [← hce.1]; exact hu
    have hv' : toKLevel? (hoSWKey τ 0 (.vLocal 1)) = some kv := by rw [← hce.2]; exact hv
    have l1 := lvl_leq_sound hS hΓ hu' hv' h1
    have l2 := lvl_leq_sound hS hΓ hv' hu' h2
    intro ρ; exact Nat.le_antisymm (l1 ρ) (l2 ρ)

/-- Soundness of `lvls-eq` (`lseq/nil`, `lseq/cons`). -/
theorem lvls_eq_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {us vs : TTerm} {kus kvs : List KLevel}
    (hu : toKLevelList? us = some kus) (hv : toKLevelList? vs = some kvs)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvls-eq" [us, vs])) :
    Forall2 Level.SemEq kus kvs := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvls-eq" [us, vs] =>
        ∀ kus kvs, toKLevelList? us = some kus → toKLevelList? vs = some kvs →
          Forall2 Level.SemEq kus kvs
    | _ => True
  have hall : M Γ (.app "lvls-eq" [us, vs]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvls-eq"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvls-eq"
          · subst hh
            cases args with
            | cons us rest =>
                cases rest with
                | cons vs nil_ =>
                    cases nil_ with
                    | nil =>
                        intro kus kvs hkus hkvs
                        obtain ⟨rl, hrM, hi⟩ := step_part3 hS hr hcj (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (ks := [63, 64]) (by decide)
                        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
                        dsimp only [ruleAt, lpRulesPart3] at hrM
                        rcases hrM with rfl | rfl
                        · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                          rw [hce.1] at hkus; simp [toKLevelList?] at hkus; subst hkus
                          rw [hce.2] at hkvs; simp [toKLevelList?] at hkvs; subst hkvs
                          exact .nil
                        · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                          obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                          obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                          rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                          have he := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                          have ih := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                          dsimp only [PremHoldsCtx, M] at ih
                          simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                            Term.app.injEq, List.cons.injEq, true_and, and_true] at hce he ih
                          rw [hce.1] at hkus; simp only [toKLevelList?] at hkus
                          rw [hce.2] at hkvs; simp only [toKLevelList?] at hkvs
                          cases hu0 : toKLevel? (hoSWKey τ 0 (.vLocal 0)) with
                          | none => simp [hu0] at hkus
                          | some ku0 =>
                              cases hut : toKLevelList? (hoSWKey τ 0 (.vLocal 2)) with
                              | none => simp [hu0, hut] at hkus
                              | some kut =>
                                  simp [hu0, hut] at hkus; subst hkus
                                  cases hv0 : toKLevel? (hoSWKey τ 0 (.vLocal 1)) with
                                  | none => simp [hv0] at hkvs
                                  | some kv0 =>
                                      cases hvt : toKLevelList? (hoSWKey τ 0 (.vLocal 3)) with
                                      | none => simp [hv0, hvt] at hkvs
                                      | some kvt =>
                                          simp [hv0, hvt] at hkvs; subst hkvs
                                          exact .cons (lvl_eq_sound hS hΓ' hu0 hv0 he)
                                            (ih hΓ' kut kvt hut hvt)
                    | cons _ _ => trivial
                | nil => trivial
            | nil => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kus kvs hu hv

/-! ## 8. Positive & Negative Controls (including Arena `#14613` edge cases) -/

/-- Negative control: `lvl-leq (imax 1 u) 0` is unprovable for any parameter `u`. -/
theorem negative_control_imax_1_u_not_le_zero {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (u : KName) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "lvl-leq" [mkKLevel (.imax (.succ .zero) (.param u)), mkKLevel .zero]) := by
  intro hd
  have hle := lvl_leq_sound hS hΓ (toKLevel?_mkKLevel _) (toKLevel?_mkKLevel _) hd (fun _ => 1)
  simp [Level.eval] at hle

/-- Negative control: `lvl-is-zero (imax 1 u) tt` is unprovable (`u ↦ 1` evaluates to `1`). -/
theorem negative_control_imax_1_u_not_zero {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) (u : KName) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "lvl-is-zero" [mkKLevel (.imax (.succ .zero) (.param u)), .app "tt" []]) := by
  intro hd
  have hz := lvl_is_zero_tt hS hΓ (toKLevel?_mkKLevel _) hd (fun _ => 1)
  simp [Level.eval] at hz

/-- Negative control (sharpness of `lvl-is-zero ff`): `lvl-is-zero (imax 1 0) ff` is unprovable
    because `imax 1 0` is semantically `0` under every valuation. -/
theorem negative_control_imax_1_0_not_nonzero {maxNat store} (hS : StoreHeadsOnly store)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (LeanTheory maxNat store) Γ
        (.app "lvl-is-zero" [mkKLevel (.imax (.succ .zero) .zero), .app "ff" []]) := by
  intro hd
  exact lvl_is_zero_ff hS hΓ (toKLevel?_mkKLevel _) hd (fun _ => rfl)

/-- Negative control: `lvl-ok (l-param u)` is refused in the empty `LParam` context. -/
theorem negative_control_unbound_lparam_refused {maxNat store} (hS : StoreHeadsOnly store)
    (u : KName) :
    ¬ SDerivable (LeanTheory maxNat store) []
        (.app "lvl-ok" [mkKLevel (.param u)]) := by
  intro hd
  obtain ⟨ku, hku, hsc⟩ := lvl_ok_sound hS ctxOnlyFamHeads_nil (ctxLParamsIn_nil []) hd
  rw [toKLevel?_mkKLevel] at hku; cases Option.some.inj hku
  simp [Level.paramsInScope] at hsc

/-- Positive control: `lvl-is-zero (imax 1 0) tt` IS derivable in the empty context and store. -/
theorem positive_control_imax_1_0_is_zero {maxNat : Nat} :
    SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "lvl-is-zero" [mkKLevel (.imax (.succ .zero) .zero), .app "tt" []]) := by
  have hmem3 : ∀ i < 65, ruleAt lpRulesPart3 i ∈ lpRules := by
    intro i hi
    have hm : ruleAt lpRulesPart3 i ∈ lpRulesPart3 := by
      have : ∀ (n : Nat) (xs : List PaperRule), n < xs.length → ruleAt xs n ∈ xs := by
        intro n; induction n with
        | zero => intro xs h; cases xs with | nil => simp at h | cons _ _ => exact List.mem_cons_self
        | succ m ih =>
            intro xs h; cases xs with
            | nil => simp at h
            | cons _ tl => exact List.mem_cons_of_mem _ (ih tl (by simpa using h))
      exact this i lpRulesPart3 hi
    simp only [lpRules, List.mem_append]; left; left; left; left; left; left; left; right; exact hm
  let τ0 : HOSolution := fun _ => none
  have wf0 : solWf 0 0 τ0 := fun _ h => (Nat.not_lt_zero _ h).elim
  have hnorm0 : SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "lvl-norm" [.app "l-zero" [], .app "l-zero" []]) :=
    .rule (r := ⟨[], .app "lvl-norm" [.app "l-zero" [], .app "l-zero" []]⟩)
      (PaperTheory.inferRule (hmem3 28 (by decide))
        ⟨.app "lvl-norm" [.app "l-zero" [], .app "l-zero" []], τ0, 0, rfl, rfl, wf0, .nil, rfl⟩)
      (fun _ h => nomatch h)
  have hmks : SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "lvl-mk-succ" [.app "l-zero" [], .app "l-succ" [.app "l-zero" []]]) :=
    .rule (r := ⟨[], .app "lvl-mk-succ" [.app "l-zero" [], .app "l-succ" [.app "l-zero" []]]⟩)
      (PaperTheory.inferRule (hmem3 15 (by decide))
        ⟨_, fun | .vLocal 0 => some (.app "l-zero" []) | _ => some (.app "l-zero" []), 0,
          rfl, rfl, fun i _ => ⟨.app "l-zero" [], by cases i <;> rfl, rfl, rfl,
            (fun _ h => nomatch h), rfl, rfl⟩,
          .cons (.neq (by decide)) .nil, rfl⟩)
      (fun _ h => nomatch h)
  have hnorm1 : SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "lvl-norm" [.app "l-succ" [.app "l-zero" []], .app "l-succ" [.app "l-zero" []]]) := by
    let τs : HOSolution := fun
      | .vLocal 0 => some (.app "l-zero" [])
      | .vLocal 1 => some (.app "l-zero" [])
      | .vLocal 2 => some (.app "l-succ" [.app "l-zero" []])
      | _ => none
    have wfs : solWf 3 0 τs := fun i hi => by
      match i with
      | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
      | 1 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
      | 2 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
      | _ + 3 => omega
    refine .rule (r := ⟨[.req (.app "lvl-norm" [.app "l-zero" [], .app "l-zero" []]),
                            .req (.app "lvl-mk-succ" [.app "l-zero" [], .app "l-succ" [.app "l-zero" []]])],
                           .app "lvl-norm" [.app "l-succ" [.app "l-zero" []], .app "l-succ" [.app "l-zero" []]]⟩)
      (PaperTheory.inferRule (hmem3 30 (by decide))
        ⟨_, τs, 0, rfl, rfl, wfs, .cons .atom (.cons .atom .nil), rfl⟩) ?_
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .req hnorm0
    · exact .req hmks
  have hnim : SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "lvl-norm-imax" [.app "l-succ" [.app "l-zero" []], .app "l-zero" [], .app "l-zero" []]) := by
    let τn : HOSolution := fun | .vLocal 0 => some (.app "l-succ" [.app "l-zero" []]) | _ => none
    have wfn : solWf 1 0 τn := fun i hi => by
      match i with
      | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
      | _ + 1 => omega
    exact .rule (r := ⟨[], .app "lvl-norm-imax" [.app "l-succ" [.app "l-zero" []], .app "l-zero" [], .app "l-zero" []]⟩)
      (PaperTheory.inferRule (hmem3 20 (by decide))
        ⟨_, τn, 0, rfl, rfl, wfn, .nil, rfl⟩) (fun _ h => nomatch h)
  have hnormIm : SDerivable (LeanTheory maxNat (fun _ => False)) []
      (.app "lvl-norm" [mkKLevel (.imax (.succ .zero) .zero), .app "l-zero" []]) := by
    let τi : HOSolution := fun
      | .vLocal 0 => some (.app "l-succ" [.app "l-zero" []])
      | .vLocal 1 => some (.app "l-succ" [.app "l-zero" []])
      | .vLocal 2 => some (.app "l-zero" [])
      | .vLocal 3 => some (.app "l-zero" [])
      | .vLocal 4 => some (.app "l-zero" [])
      | _ => none
    have wfi : solWf 5 0 τi := fun i hi => by
      match i with
      | 0 | 1 | 2 | 3 | 4 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
      | _ + 5 => omega
    refine .rule (r := ⟨[.req (.app "lvl-norm" [.app "l-succ" [.app "l-zero" []], .app "l-succ" [.app "l-zero" []]]),
                            .req (.app "lvl-norm" [.app "l-zero" [], .app "l-zero" []]),
                            .req (.app "lvl-norm-imax" [.app "l-succ" [.app "l-zero" []], .app "l-zero" [], .app "l-zero" []])],
                           .app "lvl-norm" [mkKLevel (.imax (.succ .zero) .zero), .app "l-zero" []]⟩)
      (PaperTheory.inferRule (hmem3 32 (by decide))
        ⟨_, τi, 0, rfl, rfl, wfi, .cons .atom (.cons .atom (.cons .atom .nil)), rfl⟩) ?_
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .req hnorm1
    · exact .req hnorm0
    · exact .req hnim
  let τz : HOSolution := fun
    | .vLocal 0 => some (mkKLevel (.imax (.succ .zero) .zero))
    | _ => none
  have wfz : solWf 1 0 τz := fun i hi => by
    match i with
    | 0 => exact ⟨_, rfl, rfl, rfl, (fun _ h => nomatch h), rfl, rfl⟩
    | _ + 1 => omega
  refine .rule (r := ⟨[.req (.app "lvl-norm" [mkKLevel (.imax (.succ .zero) .zero), .app "l-zero" []])],
                         .app "lvl-is-zero" [mkKLevel (.imax (.succ .zero) .zero), .app "tt" []]⟩)
    (PaperTheory.inferRule (hmem3 12 (by decide))
      ⟨_, τz, 0, rfl, rfl, wfz, .cons .atom .nil, rfl⟩) ?_
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  exact .req hnormIm

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
