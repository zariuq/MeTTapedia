module

public import Mettapedia.OSLF.MeTTaIL.GeneralSchemaGrammarTransport
public import Mettapedia.OSLF.MeTTaIL.RuleBinding

/-!
# Typing schema occurrences under binders

An occurrence check receives the local binder types and the address of a
metavariable. This lets premise admission check the arguments of a contextual
metavariable before substituting its body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralPremise.SchemaTyping

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding
open Mettapedia.GSLT.LanguageDef.WellSorted

/-- Read the authored dependency arguments and type them in the occurrence's
local binder context, in declaration order. -/
def dependencyArgumentsChecked (language : LanguageDef.Source) (domains : List TypeExpr)
    (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) : OccurrenceCheck :=
  fun bound path name =>
    match dependencies? spec name, arguments? rule spec name site path with
    | some sorts, some arguments =>
        (arguments.zip sorts).all fun (argument, sort) =>
          checkSchemaType domains language FreeTypeContext.empty bound argument sort
    | _, _ => false

/-- Every checked dependency spine has one typed argument per declared dependency. -/
theorem dependencyArgumentsChecked_sound {language : LanguageDef.Source} {domains : List TypeExpr}
    {rule : RewriteRule} {spec : RuleBindingSpec} {site : RulePatternSite}
    {bound : List TypeExpr} {path : List Nat} {name : String}
    (checked : dependencyArgumentsChecked language domains rule spec site bound path name = true) :
    ∃ sorts arguments, dependencies? spec name = some sorts ∧
      arguments? rule spec name site path = some arguments ∧
      List.Forall₂ (HasType language FreeTypeContext.empty bound) arguments sorts := by
  cases sortsFound : dependencies? spec name with
  | none => simp [dependencyArgumentsChecked, sortsFound] at checked
  | some sorts =>
      cases argumentsFound : arguments? rule spec name site path with
      | none => simp [dependencyArgumentsChecked, sortsFound, argumentsFound] at checked
      | some arguments =>
          simp only [dependencyArgumentsChecked, sortsFound, argumentsFound, List.all_eq_true] at checked
          obtain ⟨declared, declaredFound, lengthEq⟩ := arguments?_length argumentsFound
          have sortsEq : declared = sorts := Option.some.inj (declaredFound.symm.trans sortsFound)
          refine ⟨sorts, arguments, rfl, rfl, List.forall₂_iff_zip.mpr ⟨sortsEq ▸ lengthEq, ?_⟩⟩
          intro argument sort member
          exact checkSchemaType_sound (checked (argument, sort) member)

/-- Type both scoped templates, including their dependency applications,
under the telescope written on the premise. -/
def checkScopedEndpoints (language : LanguageDef.Source) (domains : List TypeExpr)
    (rule : RewriteRule) (spec : RuleBindingSpec) (index quantifiers : Nat)
    (step : ScopedStepPremise) : Bool :=
  let endpoint := fun argument pattern =>
    checkSchemaType domains language (FreeTypeContext.ofList rule.typeContext)
      step.binders pattern step.resultType
      (dependencyArgumentsChecked language domains rule spec (.premise index quantifiers argument))
  endpoint 0 step.source && endpoint 1 step.target

/-- Locate a scoped premise at its authored index and quantifier depth. -/
def scopedTelescopeChecked (language : LanguageDef.Source) (domains : List TypeExpr → List TypeExpr)
    (rule : RewriteRule) (spec : RuleBindingSpec) (index : Nat) : Nat → Premise → Bool
  | quantifiers, .scopedStep step =>
      checkScopedEndpoints language (domains step.binders) rule spec index quantifiers step
  | quantifiers, .forAll _ _ body => scopedTelescopeChecked language domains rule spec index (quantifiers + 1) body
  | _, _ => true

/-- Check each scoped premise of the selected authored declaration. -/
def scopedTelescopesChecked (language : LanguageDef.Source) (domains : List TypeExpr → List TypeExpr)
    (rule : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  rule.premises.zipIdx.all fun (premise, index) =>
    scopedTelescopeChecked language domains rule spec index 0 premise


private theorem scopedTelescopeChecked_of_body {language : LanguageDef.Source}
    {domains : List TypeExpr → List TypeExpr} {rule : RewriteRule} {spec : RuleBindingSpec}
    {index offset depth : Nat} {premise : Premise} {step : ScopedStepPremise}
    (checked : scopedTelescopeChecked language domains rule spec index offset premise = true)
    (selected : quantifiedBody? depth premise = some (.scopedStep step)) :
    checkScopedEndpoints language (domains step.binders) rule spec index (offset + depth) step = true := by
  induction depth generalizing offset premise with
  | zero =>
    have same := Option.some.inj selected
    subst premise
    exact checked
  | succ depth ih =>
    cases premise <;> simp [quantifiedBody?] at selected
    case forAll collection parameter body =>
      have same : offset + (depth + 1) = offset + 1 + depth := by omega
      rw [same]
      exact ih checked selected

/-- Read the endpoint check at a declared premise index and quantifier depth. -/
theorem scopedTelescopesChecked_at {language : LanguageDef.Source}
    {domains : List TypeExpr → List TypeExpr} {rule : RewriteRule} {spec : RuleBindingSpec}
    {index depth : Nat} {premise : Premise} {step : ScopedStepPremise}
    (checked : scopedTelescopesChecked language domains rule spec = true)
    (found : rule.premises[index]? = some premise)
    (selected : quantifiedBody? depth premise = some (.scopedStep step)) :
    checkScopedEndpoints language (domains step.binders) rule spec index depth step = true := by
  have atIndex : scopedTelescopeChecked language domains rule spec index 0 premise = true :=
    List.all_eq_true.mp checked (premise, index) (List.mk_mem_zipIdx_iff_getElem?.mpr found)
  simpa only [Nat.zero_add] using scopedTelescopeChecked_of_body atIndex selected


theorem dependencyArgumentsChecked_grammar {first second : LanguageDef.Source}
    (terms : first.terms = second.terms)
    (domains : List TypeExpr) (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) :
    dependencyArgumentsChecked first domains rule spec site =
      dependencyArgumentsChecked second domains rule spec site := by
  funext bound address name
  simp only [dependencyArgumentsChecked, checkSchemaType_grammar terms]

theorem checkScopedEndpoints_grammar {first second : LanguageDef.Source}
    (terms : first.terms = second.terms) (domains : List TypeExpr)
    (rule : RewriteRule) (spec : RuleBindingSpec) (index quantifiers : Nat) (step : ScopedStepPremise) :
    checkScopedEndpoints first domains rule spec index quantifiers step =
      checkScopedEndpoints second domains rule spec index quantifiers step := by
  unfold checkScopedEndpoints
  dsimp only
  rw [dependencyArgumentsChecked_grammar terms domains rule spec (.premise index quantifiers 0),
    dependencyArgumentsChecked_grammar terms domains rule spec (.premise index quantifiers 1),
    checkSchemaType_grammar terms domains _ _ _ _ (dependencyArgumentsChecked second domains rule spec (.premise index quantifiers 0)),
    checkSchemaType_grammar terms domains _ _ _ _ (dependencyArgumentsChecked second domains rule spec (.premise index quantifiers 1))]

theorem scopedTelescopeChecked_grammar {first second : LanguageDef.Source}
    (terms : first.terms = second.terms) (domains : List TypeExpr → List TypeExpr)
    (rule : RewriteRule) (spec : RuleBindingSpec) (index quantifiers : Nat) (premise : Premise) :
    scopedTelescopeChecked first domains rule spec index quantifiers premise =
      scopedTelescopeChecked second domains rule spec index quantifiers premise := by
  induction premise generalizing quantifiers <;>
    simp only [scopedTelescopeChecked, checkScopedEndpoints_grammar terms, *]

/-- Admission's scope check depends on the grammar and the authored declaration. -/
theorem scopedTelescopesChecked_grammar {first second : LanguageDef.Source}
    (terms : first.terms = second.terms) (types : first.typeNames = second.typeNames)
    (rule : RewriteRule) (spec : RuleBindingSpec) :
    scopedTelescopesChecked first (declaredDomains first rule) rule spec =
      scopedTelescopesChecked second (declaredDomains second rule) rule spec := by
  have sameDomains : declaredDomains first rule = declaredDomains second rule :=
    funext (declaredDomains_grammar terms types rule)
  unfold scopedTelescopesChecked
  rw [sameDomains]
  simp only [scopedTelescopeChecked_grammar terms]

theorem scopedTelescopeChecked_of_noScopedStep (language : LanguageDef.Source)
    (domains : List TypeExpr → List TypeExpr) (rule : RewriteRule) (spec : RuleBindingSpec)
    (index quantifiers : Nat) (premise : Premise)
    (noScoped : LanguageDef.Source.premiseStepTypeExprs premise = []) :
    scopedTelescopeChecked language domains rule spec index quantifiers premise = true := by
  induction premise generalizing quantifiers with
  | scopedStep step => simp [LanguageDef.Source.premiseStepTypeExprs] at noScoped
  | forAll collection parameter body ih => exact ih (quantifiers + 1) noScoped
  | _ => rfl

theorem scopedTelescopesChecked_of_noScopedStep (language : LanguageDef.Source)
    (domains : List TypeExpr → List TypeExpr) (rule : RewriteRule) (spec : RuleBindingSpec)
    (noScoped : rule.premises.flatMap LanguageDef.Source.premiseStepTypeExprs = []) :
    scopedTelescopesChecked language domains rule spec = true := by
  apply List.all_eq_true.mpr
  intro ⟨premise, index⟩ member
  exact scopedTelescopeChecked_of_noScopedStep language domains rule spec index 0 premise
    (List.flatMap_eq_nil_iff.mp noScoped premise
      (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp member)))

#print axioms scopedTelescopesChecked_at
#print axioms scopedTelescopesChecked_grammar
#print axioms scopedTelescopesChecked_of_noScopedStep

end Mettapedia.OSLF.MeTTaIL.GeneralPremise.SchemaTyping
