module

public import Mettapedia.GSLT.Compilation.Uniform.CheckedStep
public import Mettapedia.GSLT.Compilation.Uniform.RuleInstances

/-!
# Checked scoped transitions

A relation query may capture an output at depth zero whose first right-side
use is beneath a binder. Read the capture depth from the whole rule and the
binder types from the corresponding suffix of the use context. Check the
candidate against the scoped typing judgment before using it.

The result carries the fixed-input meaning with an explicit premise budget.
All fired alternatives must have sorted assignments at the requested type,
including collection rests. A refusal leaves the question open. A success
retains the entire ordered list. The checker uses only the capture fragment
of declarations and makes no assertion of compiler totality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.ScopedCheckedStep

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)
open ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open WellFormedCheck (ruleScope ruleSorts checkPremiseTyped checkEquationWellFormed)

/-- The first use may have extra, more recent binders. Retain the suffix
at the capture depth. Missing binder types fail the subsequent check. -/
def siteScope (language : LanguageDef.Source) (rule : RewriteRule) (type : TypeExpr) : BinderScope :=
  fun name =>
    let atUse := ruleScope language rule type name
    atUse.drop (atUse.length - captureOf rule name)

/-- A declaration in the capture fragment with schema typing and well-typed
premises at their binding sites. -/
def checkRuleAt (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (rule : RewriteRule) (type : TypeExpr) : Bool :=
  let scope := siteScope language rule type
  let context := instanceContext rule
  readsByCapture rule && leftByCapture rule &&
    decide (context.map Prod.fst).Nodup &&
    EquationSorts.bindsDeclared rule &&
    context.all (fun e => (scope e.1).length == captureOf rule e.1) &&
    flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises &&
    checkScopedHasType language (captureContext scope context) [] rule.left type &&
    rule.premises.all (checkPremiseTyped language signatures scope (captureSites rule) (premiseContext rule)) &&
    checkScopedHasType language (ruleUseContext (captureSites rule) scope context) [] rule.right type &&
    rule.right.hasCanonicalBinderMetadata

/-- At every variable the scope used by the checker has the actual capture
depth. The right side uses the scopes recorded by the whole rule. -/
theorem typed_rule {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {rule : RewriteRule} {type : TypeExpr}
    (checked : checkRuleAt signatures language rule type = true) :
    let scope := siteScope language rule type
    let context := instanceContext rule
    readsByCapture rule = true ∧ leftByCapture rule = true ∧
    (∀ e ∈ context, (scope e.1).length = captureOf rule e.1) ∧
    ScopedHasType language (captureContext scope context) [] rule.left type ∧
    (∀ p ∈ rule.premises, ∃ bound,
      PremiseTyping language signatures scope (premiseContext rule) bound p ∧
      ∀ depth ∈ premiseStepDepth? (captureSites rule) p, bound.length = depth) ∧
    ScopedHasType language (ruleUseContext (captureSites rule) scope context) [] rule.right type ∧
    rule.right.hasCanonicalBinderMetadata = true := by
  simp only [checkRuleAt, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨reads,left⟩,_⟩,_⟩,depths⟩,_⟩,first⟩,calls⟩,last⟩,metadata⟩ := checked
  refine ⟨reads,left,depths,checkScopedHasType_sound first,?_,checkScopedHasType_sound last,metadata⟩
  intro p member
  obtain ⟨bound,typed,_,depth⟩ := WellFormedCheck.premiseTyped_of_check (calls p member)
  exact ⟨bound,typed,depth⟩

/-- Preservation follows from the assignments in their capture contexts.
In particular, it does not inspect the output for well-sortedness. -/
theorem typed_result {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {free : FreeTypeContext} {ambient : List TypeExpr} {rule : RewriteRule} {type : TypeExpr}
    {bindings : Bindings} {target : Pattern}
    (checked : checkRuleAt signatures language rule type = true)
    (sorted : SortedBindings language free ambient (siteScope language rule type) (instanceContext rule) bindings)
    (spliced : RestsSpliced rule.right bindings)
    (produced : ruleReduct? rule bindings = some target) :
    OpenPatternWellSorted language free ambient type target := by
  obtain ⟨reads,_,_,_,_,right,metadata⟩ := typed_rule checked
  rw [ruleReduct?_of_readsByCapture reads] at produced
  cases produced
  exact instantiate_typed sorted right metadata spliced

/-- A successful assignment with its producer. -/
structure Firing where
  rule : RewriteRule
  final : Bindings
  target : Pattern

def firings (env : RelationEnv) (lang : LanguageDef.Source) : ℕ → Pattern → List Firing
  | 0, _ => []
  | fuel + 1, source =>
    let base := engineBasePremises env
    lang.rewrites.flatMap fun rule =>
      (matchRule rule source).flatMap fun initial =>
        (ScopedReduction.premisesUsing base lang (ScopedReduction.rewriteAt base lang fuel)
          (captureSites rule) rule.premises initial).filterMap fun final =>
          (ruleReduct? rule final).map (fun target => ⟨rule,final,target⟩)

theorem firings_targets (env : RelationEnv) (lang : LanguageDef.Source) (fuel : ℕ) (source : Pattern) :
    (firings env lang fuel source).map Firing.target = ScopedReduction.reductsUsing env lang fuel source := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have forget (p : Option Pattern) : p.map (fun x => x) = p := by cases p <;> rfl
    simp only [firings, ScopedReduction.reductsUsing, ScopedReduction.rewriteAt, ScopedReduction.applyRuleUsing,
      List.map_flatMap, List.map_filterMap, Option.map_map, Function.comp_def, forget]

theorem produced_of_firing {env : RelationEnv} {lang : LanguageDef.Source} {fuel : ℕ} {source : Pattern}
    {firing : Firing} (listed : firing ∈ firings env lang fuel source) :
    ruleReduct? firing.rule firing.final = some firing.target := by
  cases fuel with
  | zero => cases listed
  | succ fuel =>
    simp only [firings, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at listed
    obtain ⟨_,_,_,_,_,_,_,produced,rfl⟩ := listed
    exact produced

def checkLanguage (signatures : List LogicRelationDecl) (language : LanguageDef.Source) : Bool :=
  language.validate.isEmpty &&
    language.rewrites.all (fun rule => (ruleSorts language rule).any (checkRuleAt signatures language rule)) &&
    language.equations.all (checkEquationWellFormed signatures language)

def supported (signatures : List LogicRelationDecl) (lang : LanguageDef.Source)
    (free : FreeTypeContext) (bound : List TypeExpr) (type : TypeExpr) (f : Firing) : Bool :=
  checkRuleAt signatures lang f.rule type &&
    RuleInstances.checkedBindings lang free bound (siteScope lang f.rule type) f.rule f.final

def step? (signatures : List LogicRelationDecl) (env : RelationEnv) (lang : LanguageDef.Source)
    (free : FreeTypeContext) (bound : List TypeExpr) (type : TypeExpr) (fuel : ℕ)
    (source : Pattern) : Option (List Pattern) :=
  if checkLanguage signatures lang && checkOpenPatternWellSorted lang free bound type source then
    let choices := firings env lang fuel source
    if choices.all (supported signatures lang free bound type) then some (choices.map Firing.target)
    else none
  else none

variable {signatures : List LogicRelationDecl} {env : RelationEnv} {lang : LanguageDef.Source}
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {fuel : ℕ}
    {source : Pattern} {results : List Pattern}

/-- No alternative is silently discarded. -/
theorem exact_results (ok : step? signatures env lang free bound type fuel source = some results) :
    results = ScopedReduction.reductsUsing env lang fuel source := by
  simp only [step?] at ok
  split_ifs at ok
  cases ok
  exact firings_targets _ _ _ _

theorem mem_iff (ok : step? signatures env lang free bound type fuel source = some results) (target : Pattern) :
    target ∈ results ↔ ScopedReduction.StepAt env lang fuel source target := by
  rw [exact_results ok, ScopedReduction.mem_reducts_iff_stepAt]

theorem preserves_sort (ok : step? signatures env lang free bound type fuel source = some results) :
    OpenPatternWellSorted lang free bound type source ∧ ∀ target ∈ results,
      OpenPatternWellSorted lang free bound type target := by
  simp only [step?] at ok
  split_ifs at ok with input all
  cases ok
  refine ⟨checkOpenPatternWellSorted_sound (Bool.and_eq_true_iff.mp input).2, ?_⟩
  intro target member
  obtain ⟨f,listed,rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp all f listed
  simp only [supported, RuleInstances.checkedBindings, Bool.and_eq_true] at checked
  exact typed_result checked.1 (sortedBindings_of_check checked.2.1)
    (restsSpliced_of_check checked.2.2) (produced_of_firing listed)

end Mettapedia.GSLT.Compilation.Uniform.ScopedCheckedStep
