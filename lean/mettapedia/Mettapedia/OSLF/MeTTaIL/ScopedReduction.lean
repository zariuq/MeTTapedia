module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution

/-!
# Scoped reduction with fixed relation inputs

An endpoint-only interpreter for the fixed-input reference relation. It
carries the capture sites of the whole rule through every recursive call.
A quantified premise checks that each element admits a witness and returns
the original assignment once. This preserves the ordering and multiplicity
of rule alternatives in the contextual engine on aligned presentations.
When individual quantified proofs are needed, use `ReferenceStep.stepsAt`.
For schematic requests, use the generated logic's scoped search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedReduction

open Syntax Match Engine ReferenceStep
open ContextualStep (BasePremiseEvaluator engineBasePremises)

def premiseUsing (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) (sites : Pattern) : Bindings → Premise → List Bindings
  | bindings, .forAll collection parameter body =>
    forAllStep (fun inner => premiseUsing base language recursive (bodySites sites collection parameter)
      inner body) bindings collection parameter
  | bindings, premise =>
    if isBase premise then base language bindings premise
    else
      match stepEndpoints premise with
      | none => []
      | some (source,target) =>
        (applyBindingsMoved? sites bindings (stepDepth sites premise) source).toList.flatMap fun instantiated =>
          (recursive instantiated).flatMap fun candidate =>
            (matchPattern target candidate).filterMap (mergeBindings bindings)

def premisesUsing (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) (sites : Pattern) : List Premise → Bindings → List Bindings
  | [], bindings => [bindings]
  | premise :: rest, bindings =>
    (premiseUsing base language recursive sites bindings premise).flatMap
      (premisesUsing base language recursive sites rest)

/-- Only a successful scope transport of the result contributes an alternative. -/
def applyRuleUsing (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) (rule : RewriteRule) (source : Pattern) : List Pattern :=
  (matchRule rule source).flatMap fun initial =>
    (premisesUsing base language recursive (captureSites rule) rule.premises initial).filterMap
      (fun final => ruleReduct? rule final)

/-- Fuel counts rule layers. The base evaluator supplies the fixed relation and freshness answers. -/
def rewriteAt (base : BasePremiseEvaluator) (language : LanguageDef.Source) : ℕ → Pattern → List Pattern
  | 0, _ => []
  | fuel + 1, source =>
    language.rewrites.flatMap fun rule => applyRuleUsing base language (rewriteAt base language fuel) rule source

def reductsUsing (relations : RelationEnv) (language : LanguageDef.Source) (fuel : ℕ) (source : Pattern) : List Pattern :=
  rewriteAt (engineBasePremises relations) language fuel source

def reducts (language : LanguageDef.Source) (fuel : ℕ) (source : Pattern) : List Pattern :=
  reductsUsing RelationEnv.empty language fuel source

def normalizeFirstAt (base : BasePremiseEvaluator) (language : LanguageDef.Source) (fuel : ℕ) : ℕ → Pattern → Pattern
  | 0, source => source
  | steps + 1, source =>
    match rewriteAt base language fuel source with
    | [] => source
    | target :: _ => normalizeFirstAt base language fuel steps target

def normalizeFirstUsing (relations : RelationEnv) (language : LanguageDef.Source) (fuel steps : ℕ)
    (source : Pattern) : Pattern :=
  normalizeFirstAt (engineBasePremises relations) language fuel steps source

def normalizeFirst (language : LanguageDef.Source) (fuel steps : ℕ) (source : Pattern) : Pattern :=
  normalizeFirstUsing RelationEnv.empty language fuel steps source

/-! ## List agreement where the contextual interpretation is valid -/

variable (base : BasePremiseEvaluator) (language : LanguageDef.Source) (recursive : Pattern → List Pattern)

theorem premise_eq_of_aligned {sites : Pattern} {premise : Premise}
    (aligned : premiseAligned sites premise = true) (bindings : Bindings) :
    premiseUsing base language recursive sites bindings premise =
      ContextualStep.premiseStepUsing base language recursive bindings premise := by
  induction premise generalizing sites bindings with
  | freshness | relationQuery => rfl
  | forAll collection parameter body ih =>
    rw [premiseUsing, ContextualStep.premiseStepUsing]
    exact congrArg (fun body => forAllStep body bindings collection parameter)
      (funext fun b => ih (sites := bodySites sites collection parameter) aligned b)
  | congruence source target =>
    have moved := instantiate_source sites bindings aligned (source := source) (target := target) rfl
    simp [premiseUsing, isBase, stepEndpoints, moved, ContextualStep.premiseStepUsing]
  | scopedStep step =>
    have moved := instantiate_source sites bindings aligned (source := step.source) (target := step.target) rfl
    have empty := (Bool.and_eq_true_iff.mp aligned).1
    simp [premiseUsing, isBase, stepEndpoints, moved, ContextualStep.premiseStepUsing, empty]

theorem premises_eq_of_aligned {sites : Pattern} {premises : List Premise}
    (aligned : ∀ p ∈ premises, premiseAligned sites p = true) (bindings : Bindings) :
    premisesUsing base language recursive sites premises bindings =
      ContextualStep.premisesUsing base language recursive premises bindings := by
  induction premises generalizing bindings with
  | nil => rfl
  | cons p ps ih =>
    rw [premisesUsing, ContextualStep.premisesUsing,
      premise_eq_of_aligned base language recursive (aligned p (by simp))]
    exact congrArg (fun f => List.flatMap f _) (funext fun b => ih (fun q h => aligned q (by simp [h])) b)

theorem applyRule_eq_of_aligned {rule : RewriteRule} (aligned : ruleAligned rule = true) (source : Pattern) :
    applyRuleUsing base language recursive rule source =
      ContextualStep.applyRuleUsing base language recursive rule source := by
  obtain ⟨reads, premises, _⟩ := ruleAligned_parts aligned
  rw [applyRuleUsing, ContextualStep.applyRuleUsing, matchRule_eq_matchPatternForRule language aligned]
  simp only [premises_eq_of_aligned base language recursive premises,
    ruleReduct?_of_readsByCapture reads, instantiate_right language _ aligned, List.filterMap_eq_map']

/-- Equality of lists at every fuel, retaining duplicate alternatives and order. -/
theorem rewriteAt_eq_of_aligned (aligned : ReferenceProfile language) (fuel : ℕ) (source : Pattern) :
    rewriteAt base language fuel source = ContextualStep.rewriteAt base language fuel source := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    rw [rewriteAt, ContextualStep.rewriteAt, funext ih]
    exact List.flatMap_congr fun r h => applyRule_eq_of_aligned base language _ (aligned r h) source

theorem normalizeFirstAt_eq_of_aligned (aligned : ReferenceProfile language) (fuel steps : ℕ) (source : Pattern) :
    normalizeFirstAt base language fuel steps source = ContextualStep.normalizeFirstAt base language fuel steps source := by
  induction steps generalizing source with
  | zero => rfl
  | succ steps ih =>
    rw [normalizeFirstAt, ContextualStep.normalizeFirstAt, rewriteAt_eq_of_aligned base language aligned, funext ih]
    cases ContextualStep.rewriteAt base language fuel source <;> rfl

theorem root_eq_of_aligned (relations : RelationEnv) (aligned : ReferenceProfile language) (source : Pattern) :
    reductsUsing relations language 1 source = rewriteStepWithPremisesUsing relations language source :=
  (rewriteAt_eq_of_aligned _ language aligned _ _).trans
    (ContextualStep.rewriteAt_one_eq_rewriteStepWithPremisesUsing _ _ _)

/-! ## Exactness against the independent witness interpreter -/

private theorem choose_all {α β : Type} (P : α → β → Prop) (xs : List α) :
    (∃ ys, List.Forall₂ P xs ys) ↔ ∀ x ∈ xs, ∃ y, P x y := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => ⟨[], .nil⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨ys, all⟩
      cases all with
      | cons h t =>
        intro z inside
        rcases List.mem_cons.mp inside with rfl | later
        · exact ⟨_, h⟩
        · exact ih.mp ⟨_, t⟩ _ later
    · intro all
      obtain ⟨_, h⟩ := all x (by simp)
      obtain ⟨_, t⟩ := ih.mpr fun y member => all y (by simp [member])
      exact ⟨_, .cons h t⟩

variable (relations : RelationEnv) (witnesses : Pattern → List (Witness × Pattern))
    (exactAt : ∀ s t, t ∈ recursive s ↔ ∃ w, (w,t) ∈ witnesses s)

include exactAt in
theorem premise_iff (sites : Pattern) (bindings : Bindings) (premise : Premise) (result : Bindings) :
    result ∈ premiseUsing (engineBasePremises relations) language recursive sites bindings premise ↔
      ∃ w, (w,result) ∈ premiseAtUsing relations language witnesses sites bindings premise := by
  induction premise generalizing sites bindings result with
  | freshness | relationQuery =>
    simp [premiseUsing, premiseAtUsing, isBase, ContextualStep.engineBasePremises_eq_premiseStepWithEnv]
  | congruence | scopedStep =>
    simp only [premiseUsing, premiseAtUsing, isBase, stepEndpoints, Bool.false_eq_true, ite_false,
      List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, exactAt]
    constructor
    · rintro ⟨s,instanceOf,t,⟨w,valid⟩,b,matched,merged⟩
      exact ⟨_,s,instanceOf,(w,t),valid,b,matched,result,merged,rfl,rfl⟩
    · rintro ⟨_,s,instanceOf,⟨w,t⟩,valid,b,matched,u,merged,_,rfl⟩
      exact ⟨s,instanceOf,t,⟨w,valid⟩,b,matched,merged⟩
  | forAll collection parameter body ih =>
    rw [premiseUsing, mem_forAllStep_iff, premiseAtUsing]
    split
    · rename_i kind elements found
      simp only [found, Option.some.injEq, Pattern.collection.injEq, and_true, List.mem_map, Prod.mk.injEq,
        mem_foldr_choices_iff]
      constructor
      · rintro ⟨same, _, _, ⟨rfl,rfl⟩, all⟩
        subst result
        obtain ⟨ws, bodyProofs⟩ := (choose_all (fun element witness =>
          ∃ answer, (witness,answer) ∈ premiseAtUsing relations language witnesses
            (bodySites sites collection parameter) (bindParameter bindings parameter element) body)
            elements).mpr fun e inside => by
          obtain ⟨answer,chosen⟩ := all e inside
          obtain ⟨w,seen⟩ := (ih _ _ _).mp chosen
          exact ⟨w,answer,seen⟩
        exact ⟨_,ws,bodyProofs,rfl,rfl⟩
      · rintro ⟨_,ws,all,_,rfl⟩
        refine ⟨rfl,kind,elements,⟨rfl,rfl⟩,fun e inside => ?_⟩
        obtain ⟨w,answer,seen⟩ := (choose_all _ _).mp ⟨ws,all⟩ e inside
        exact ⟨answer,(ih _ _ _).mpr ⟨w,seen⟩⟩
    · rename_i missing
      simp only [List.not_mem_nil, exists_false, iff_false]
      rintro ⟨_,k,xs,found,_⟩
      exact missing k xs found

include exactAt in
theorem premises_iff (sites : Pattern) (bindings : Bindings) (premises : List Premise) (result : Bindings) :
    result ∈ premisesUsing (engineBasePremises relations) language recursive sites premises bindings ↔
      ∃ ws, (ws,result) ∈ premisesAtUsing relations language witnesses sites bindings premises := by
  induction premises generalizing bindings with
  | nil => simp [premisesUsing, premisesAtUsing]
  | cons p ps ih =>
    simp only [premisesUsing, premisesAtUsing, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
      premise_iff language recursive relations witnesses exactAt]
    constructor
    · rintro ⟨middle,⟨w,first⟩,later⟩
      obtain ⟨ws,tail⟩ := (ih middle).mp later
      exact ⟨_,(w,middle),first,(ws,result),tail,rfl,rfl⟩
    · rintro ⟨_,⟨w,middle⟩,first,⟨ws,final⟩,tail,_,rfl⟩
      exact ⟨middle,⟨w,first⟩,(ih middle).mpr ⟨ws,tail⟩⟩

theorem mem_reducts_iff (fuel : ℕ) (source target : Pattern) :
    target ∈ reductsUsing relations language fuel source ↔
      ∃ w, (w,target) ∈ stepsAt relations language fuel source := by
  unfold reductsUsing
  induction fuel generalizing source target with
  | zero => simp [rewriteAt, stepsAt]
  | succ fuel ih =>
    simp only [rewriteAt, stepsAt, List.mem_flatMap, List.mem_range, applyRuleUsing, List.mem_filterMap,
      premises_iff language _ relations _ ih]
    constructor
    · rintro ⟨r,member,initial,matched,final,⟨ws,found⟩,produced⟩
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp member
      refine ⟨.rule i initial ws, i, bound, ?_⟩
      simp only [List.getElem?_eq_getElem bound, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
      exact ⟨initial,matched,(ws,final),found,target,produced,rfl⟩
    · rintro ⟨w,i,bound,found⟩
      simp only [List.getElem?_eq_getElem bound, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at found
      obtain ⟨initial,matched,⟨ws,final⟩,chosen,t,produced,eq⟩ := found
      cases eq
      exact ⟨_,List.getElem_mem bound,initial,matched,final,⟨ws,chosen⟩,produced⟩

private theorem premise_bounded {fuel : ℕ}
    (bounded : ∀ {s w t}, (w,t) ∈ witnesses s → w.depth ≤ fuel)
    {sites : Pattern} {bindings result : Bindings} {w : Witness} {premise : Premise}
    (seen : (w,result) ∈ premiseAtUsing relations language witnesses sites bindings premise) :
    w.depth ≤ fuel := by
  induction premise generalizing sites bindings result w with
  | freshness | relationQuery =>
    simp only [premiseAtUsing, isBase, ite_true, List.mem_map, Prod.mk.injEq] at seen
    obtain ⟨_,_,rfl,rfl⟩ := seen
    exact Nat.zero_le _
  | congruence | scopedStep =>
    simp only [premiseAtUsing, isBase, stepEndpoints, Bool.false_eq_true, ite_false, List.mem_flatMap,
      List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at seen
    obtain ⟨_,_,⟨step,_⟩,chosen,_,_,_,_,rfl,rfl⟩ := seen
    exact bounded (w := step) chosen
  | forAll collection parameter body ih =>
    rw [premiseAtUsing] at seen
    split at seen
    · rename_i kind elements found
      obtain ⟨ws,listed,eq⟩ := List.mem_map.mp seen
      cases eq
      have all := (mem_foldr_choices_iff _ elements ws).mp listed
      clear listed seen found
      rw [Witness.depth]
      induction all with
      | nil => exact Nat.zero_le _
      | cons h _ rest =>
        obtain ⟨_,member⟩ := h
        rw [Witness.depthList]
        exact max_le (ih member) rest
    · cases seen

private theorem premises_bounded {fuel : ℕ}
    (bounded : ∀ {s w t}, (w,t) ∈ witnesses s → w.depth ≤ fuel)
    {sites : Pattern} {bindings result : Bindings} {ws : List Witness} {premises : List Premise}
    (seen : (ws,result) ∈ premisesAtUsing relations language witnesses sites bindings premises) :
    Witness.depthList ws ≤ fuel := by
  induction premises generalizing bindings ws with
  | nil =>
    simp only [premisesAtUsing, List.mem_singleton, Prod.mk.injEq] at seen
    rw [seen.1]
    exact Nat.zero_le _
  | cons p ps ih =>
    simp only [premisesAtUsing, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at seen
    obtain ⟨⟨w,mid⟩,head,⟨ws,final⟩,tail,rfl,rfl⟩ := seen
    rw [Witness.depthList]
    exact max_le (premise_bounded language relations witnesses bounded head) (ih tail)

theorem depth_le_of_listed {fuel : ℕ} {source target : Pattern} {w : Witness}
    (seen : (w,target) ∈ stepsAt relations language fuel source) :
    w.depth ≤ fuel := by
  induction fuel generalizing source target w with
  | zero => cases seen
  | succ fuel ih =>
    simp only [stepsAt, List.mem_flatMap] at seen
    obtain ⟨_,_,found⟩ := seen
    split at found
    · cases found
    · simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at found
      obtain ⟨_,_,⟨ws,final⟩,listed,_,_,rfl,rfl⟩ := found
      rw [Witness.depth]
      exact Nat.succ_le_succ (premises_bounded language relations _ (fun h => ih h) listed)

/-- The independent bounded specification. -/
def StepAt (env : RelationEnv) (lang : LanguageDef.Source) (fuel : ℕ) (s t : Pattern) : Prop :=
  ∃ w, Fixed.StepValid env lang s w t ∧ w.depth ≤ fuel

theorem mem_reducts_iff_stepAt {fuel : ℕ} {source target : Pattern} :
    target ∈ reductsUsing relations language fuel source ↔ StepAt relations language fuel source target := by
  rw [mem_reducts_iff]
  exact ⟨fun ⟨w,listed⟩ => ⟨w,stepValid_of_mem_stepsAt relations language listed,
      depth_le_of_listed language relations listed⟩,
    fun ⟨w,valid,bounded⟩ => ⟨w,mem_stepsAt_of_stepValid relations language valid bounded⟩⟩

theorem sound {fuel : ℕ} {source target : Pattern} (listed : target ∈ reductsUsing relations language fuel source) :
    Fixed.Step relations language source target := by
  obtain ⟨w,member⟩ := (mem_reducts_iff language relations fuel source target).mp listed
  exact ⟨w,stepValid_of_mem_stepsAt relations language member⟩

theorem complete {source target : Pattern} (step : Fixed.Step relations language source target) :
    ∃ needed, ∀ fuel ≥ needed, target ∈ reductsUsing relations language fuel source := by
  obtain ⟨w,valid⟩ := step
  exact ⟨w.depth,fun fuel bound => (mem_reducts_iff language relations fuel source target).mpr
    ⟨w,mem_stepsAt_of_stepValid relations language valid bound⟩⟩

theorem step_iff {source target : Pattern} :
    Fixed.Step relations language source target ↔ ∃ fuel, target ∈ reductsUsing relations language fuel source :=
  ⟨fun h => let ⟨n,proof⟩ := complete language relations h; ⟨n,proof n le_rfl⟩,
   fun ⟨_,listed⟩ => sound language relations listed⟩

end Mettapedia.OSLF.MeTTaIL.ScopedReduction
