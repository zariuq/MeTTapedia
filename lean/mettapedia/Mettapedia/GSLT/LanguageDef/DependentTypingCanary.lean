module

public import Mettapedia.GSLT.LanguageDef.InferenceChecker
public import Mettapedia.GSLT.LanguageDef.CalculusLanguageDef

/-!
# Dependent typing canary for rooted GSLT declarations

This module is an adequacy probe for generic dependent application and
explicit conversion.  The language-specific constructors, judgments, and
ordered inference rules occur only in one `CalculusLanguageDef`; the checker
contains no branch for this fixture.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentTypingCanary

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef

def expressionType : TypeDecl := TypeDecl.plain "Expr"

def expressionConstructor (head : String) (arity : Nat) : GrammarRule :=
  { label := head
    category := "Expr"
    params := (List.range arity).map fun index =>
      .simple s!"argument{index}" (.base "Expr")
    syntaxPattern := [] }

def context : Pattern := .apply "Ctx0" []
def universeZero : Pattern := .apply "U0" []
def universeOne : Pattern := .apply "U1" []
def natural : Pattern := .apply "Nat" []
def zero : Pattern := .apply "Zero" []
def boolean : Pattern := .apply "Bool" []
def falseTerm : Pattern := .apply "False" []
def refl : Pattern := .apply "Refl" []

def pi (domain codomain : Pattern) : Pattern :=
  .apply "Pi" [domain, .lambda none codomain]

def app (function argument : Pattern) : Pattern :=
  .apply "App" [function, argument]

def equality (carrier left right : Pattern) : Pattern :=
  .apply "Eq" [carrier, left, right]

def typing (ctx term type : Pattern) : Pattern :=
  .apply "Ty" [ctx, term, type]

def converts (source target : Pattern) : Pattern :=
  .apply "Converts" [source, target]

def ruleId (value : String) : RuleId := ⟨value⟩

def closedTypingRule (id : String) (term type : Pattern) : RuleSchema :=
  { id := ruleId id
    metavariables := []
    premises := []
    conclusion := typing context term type }

def universeZeroRule : RuleSchema :=
  closedTypingRule "ty-U0" universeZero universeOne

def naturalRule : RuleSchema :=
  closedTypingRule "ty-Nat" natural universeZero

def zeroRule : RuleSchema :=
  closedTypingRule "ty-Zero" zero natural

def booleanRule : RuleSchema :=
  closedTypingRule "ty-Bool" boolean universeZero

def falseRule : RuleSchema :=
  closedTypingRule "ty-False" falseTerm boolean

def equalityBody : Pattern :=
  equality natural (.bvar 0) (.bvar 0)

def reflRule : RuleSchema :=
  closedTypingRule "ty-Refl" refl (pi natural equalityBody)

/-- The codomain metavariable occurs only under one binder: in the `Pi`
premise and in the explicit-substitution result of application. -/
def applicationRule : RuleSchema :=
  { id := ruleId "ty-application"
    metavariables :=
      [("ctx", 0), ("function", 0), ("argument", 0), ("domain", 0),
       ("codomain", 1)]
    premises :=
      [ typing (.fvar "ctx") (.fvar "function")
          (pi (.fvar "domain") (.fvar "codomain")),
        typing (.fvar "ctx") (.fvar "argument") (.fvar "domain") ]
    conclusion :=
      typing (.fvar "ctx")
        (app (.fvar "function") (.fvar "argument"))
        (.subst (.fvar "codomain") (.fvar "argument")) }

/-- One generic conversion edge executes a checked explicit substitution.
The side condition refers only to the ordered rule arguments. -/
def explicitSubstitutionRule : RuleSchema :=
  { id := ruleId "conversion-explicit-substitution"
    metavariables := [("body", 1), ("replacement", 0), ("result", 0)]
    premises := []
    conclusion :=
      converts (.subst (.fvar "body") (.fvar "replacement"))
        (.fvar "result")
    sideConditions := [.explicitSubstitution 0 0 1 2] }

def conversionTypingRule : RuleSchema :=
  { id := ruleId "ty-conversion"
    metavariables :=
      [("ctx", 0), ("term", 0), ("source", 0), ("target", 0)]
    premises :=
      [ typing (.fvar "ctx") (.fvar "term") (.fvar "source"),
        converts (.fvar "source") (.fvar "target") ]
    conclusion :=
      typing (.fvar "ctx") (.fvar "term") (.fvar "target") }

abbrev definition : CalculusLanguageDef :=
  { name := "dependent-typing-canary"
    types := [expressionType]
    terms :=
      [ expressionConstructor "Ctx0" 0,
        expressionConstructor "U0" 0,
        expressionConstructor "U1" 0,
        expressionConstructor "Nat" 0,
        expressionConstructor "Zero" 0,
        expressionConstructor "Bool" 0,
        expressionConstructor "False" 0,
        expressionConstructor "Pi" 2,
        expressionConstructor "App" 2,
        expressionConstructor "Eq" 3,
        expressionConstructor "Refl" 0 ]
    equations := []
    rewrites := []
    judgments := [{ head := "Ty", arity := 3 }, { head := "Converts", arity := 2 }]
    rules :=
      [ universeZeroRule, naturalRule, zeroRule, booleanRule, falseRule,
        reflRule, applicationRule, explicitSubstitutionRule,
        conversionTypingRule ]
    conversion :=
      some { judgmentHead := "Converts", version := "explicit-substitution-v1" } }

private def language : LanguageDef.Source := definition.toSource
private def calculus := definition.toCalculus

private theorem language_validate : language.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorOnly language <;>
    simp [language, expressionType, expressionConstructor,
      LanguageDef.Source.typeNames, TypeDecl.plain, TermParam.typeExpr,
      TypeExpr.baseNames]

theorem definition_valid : definition.isValid = true := by
  have hvalidate : definition.toSource.validate = [] := by
    simpa [language] using language_validate
  unfold CalculusLanguageDef.isValid CalculusLanguageDef.hasValidLocalRules
  rw [hvalidate]
  simp [definition,
    CalculusLanguageDef.ruleIds, CalculusLanguageDef.judgmentSignatureValid,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.conversionDeclarationValid,
    CalculusLanguageDef.lookupJudgment?, RuleSchema.isValidIn,
    RuleSideCondition.isValidFor, RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    CalculusLanguageDef.judgmentSchemaValid, fixedConstructorsValid,
    fixedConstructorListsValid, languageHasConstructorArity,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList, Pattern.zipHead, Pattern.mapHead,
    Pattern.evalHead, expressionType,
    expressionConstructor, universeZeroRule, naturalRule, zeroRule,
    booleanRule, falseRule, reflRule, applicationRule,
    explicitSubstitutionRule, conversionTypingRule, closedTypingRule, typing,
    converts, pi, app, equalityBody, equality, context, universeZero,
    universeOne, natural, zero, boolean, falseTerm, refl, ruleId]
  decide

/-- The complete canary as one GSLT, not merely as checker input. -/
private def totalTheory : Mettapedia.GSLT.GSLT :=
  definition.toGSLTOfEquationFree definition_valid rfl

private theorem totalTheory_Term :
    totalTheory.Term = (Pattern ⊕ List Pattern) := by
  unfold totalTheory CalculusLanguageDef.toGSLTOfEquationFree
  rfl

def checked : ValidatedCalculusLanguageDef := ⟨definition, definition_valid⟩

def reflTypingProof : RawProof :=
  .node { ruleId := ruleId "ty-Refl", arguments := [] } []

def zeroTypingProof : RawProof :=
  .node { ruleId := ruleId "ty-Zero", arguments := [] } []

def falseTypingProof : RawProof :=
  .node { ruleId := ruleId "ty-False", arguments := [] } []

def applicationTerm : Pattern := app refl zero

def structuralResult : Pattern := .subst equalityBody zero

def computedResult : Pattern := equality natural zero zero

def applicationProof : RawProof :=
  .node
    { ruleId := ruleId "ty-application"
      arguments := [context, refl, zero, natural, equalityBody] }
    [reflTypingProof, zeroTypingProof]

def conversionProof : RawProof :=
  .node
    { ruleId := ruleId "conversion-explicit-substitution"
      arguments := [equalityBody, zero, computedResult] }
    []

def convertedApplicationProof : RawProof :=
  .node
    { ruleId := ruleId "ty-conversion"
      arguments := [context, applicationTerm, structuralResult, computedResult] }
    [applicationProof, conversionProof]

/-- Positive: dependent application followed by an explicit checked
conversion proves the computed codomain. -/
theorem dependent_application_accepts :
    checkRaw checked
      (typing context applicationTerm computedResult)
      convertedApplicationProof = true := by
  simp [checkRaw, checkRawChildren, checked, definition,
    convertedApplicationProof, applicationProof, conversionProof,
    reflTypingProof, zeroTypingProof, applicationTerm, structuralResult,
    computedResult, applicationRule, conversionTypingRule,
    explicitSubstitutionRule, reflRule, zeroRule, closedTypingRule,
    universeZeroRule, naturalRule, booleanRule, falseRule,
    instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, RuleSchema.sideConditionsHold, RuleSideCondition.holds,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, typing, converts, app, pi,
    equalityBody, equality, context, refl, zero, natural, ruleId,
    Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList, instantiateBVar,
    instantiateBVarAt, liftBVars]

def mismatchedApplicationProof : RawProof :=
  .node
    { ruleId := ruleId "ty-application"
      arguments := [context, refl, falseTerm, natural, equalityBody] }
    [reflTypingProof, falseTypingProof]

/-- Negative: a `Bool` inhabitant cannot fill the declared `Nat` domain. -/
theorem argument_type_mismatch_rejects :
    checkRaw checked
      (typing context (app refl falseTerm) (.subst equalityBody falseTerm))
      mismatchedApplicationProof = false := by
  simp [checkRaw, checkRawChildren, checked, definition,
    mismatchedApplicationProof, reflTypingProof, falseTypingProof,
    applicationRule, reflRule, falseRule, closedTypingRule,
    universeZeroRule, naturalRule, booleanRule, zeroRule,
    instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, RuleSchema.sideConditionsHold,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, typing, app, pi,
    equalityBody, equality, context, refl, falseTerm, zero, natural, boolean,
    ruleId, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

def omittedConversionProof : RawProof :=
  .node
    { ruleId := ruleId "ty-conversion"
      arguments := [context, applicationTerm, structuralResult, computedResult] }
    [applicationProof]

/-- Negative: conversion is an ordered premise and cannot be omitted. -/
theorem omitted_conversion_rejects :
    checkRaw checked
      (typing context applicationTerm computedResult)
      omittedConversionProof = false := by
  simp [checkRaw, checkRawChildren, checked, definition,
    omittedConversionProof, applicationProof, reflTypingProof, zeroTypingProof,
    applicationTerm, structuralResult, computedResult, applicationRule,
    conversionTypingRule, explicitSubstitutionRule, reflRule, zeroRule,
    closedTypingRule,
    universeZeroRule, naturalRule, booleanRule, falseRule,
    instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, RuleSchema.sideConditionsHold,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, typing, converts, app, pi,
    equalityBody, equality, context, refl, zero, natural, ruleId,
    Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

def swappedApplicationChildren : RawProof :=
  .node
    { ruleId := ruleId "ty-application"
      arguments := [context, refl, zero, natural, equalityBody] }
    [zeroTypingProof, reflTypingProof]

/-- Negative: function and argument evidence cannot be reordered. -/
theorem swapped_application_children_reject :
    checkRaw checked
      (typing context applicationTerm structuralResult)
      swappedApplicationChildren = false := by
  simp [checkRaw, checkRawChildren, checked, definition,
    swappedApplicationChildren, reflTypingProof, zeroTypingProof,
    applicationTerm, structuralResult, applicationRule, reflRule, zeroRule,
    closedTypingRule, universeZeroRule, naturalRule, booleanRule, falseRule,
    instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, RuleSchema.sideConditionsHold,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?,
    typing, app, pi,
    equalityBody, equality, context, refl, zero, natural, ruleId,
    Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

def invalidConversionProof : RawProof :=
  .node
    { ruleId := ruleId "conversion-explicit-substitution"
      arguments := [equalityBody, zero, equality natural zero falseTerm] }
    []

/-- Negative: the generic computation side condition rejects a fabricated
substitution result. -/
theorem fabricated_conversion_result_rejects :
    checkRaw checked
      (converts structuralResult (equality natural zero falseTerm))
      invalidConversionProof = false := by
  simp [checkRaw, checked, definition,
    invalidConversionProof, structuralResult, explicitSubstitutionRule,
    conversionTypingRule, applicationRule, reflRule, zeroRule,
    closedTypingRule, universeZeroRule, naturalRule, booleanRule, falseRule,
    instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    argumentValidAt, RuleSchema.sideConditionsHold,
    typing, converts, app, pi,
    equalityBody, equality, context, refl, falseTerm, zero, natural, ruleId,
    Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList, instantiateBVar,
    instantiateBVarAt, liftBVars]

def falseUniverseCeilingProof : RawProof :=
  .node { ruleId := ruleId "ty-U0", arguments := [] } []

/-- Negative: the finite universe declaration contains `U0 : U1` but no
rule for `U1 : U1`. -/
theorem universe_ceiling_rejects :
    checkRaw checked (typing context universeOne universeOne)
      falseUniverseCeilingProof = false := by
  simp [checkRaw, checkRawChildren, checked, definition,
    falseUniverseCeilingProof, universeZeroRule, applicationRule,
    conversionTypingRule, explicitSubstitutionRule, reflRule, zeroRule,
    closedTypingRule, naturalRule, booleanRule, falseRule,
    instantiateRule?, CalculusLanguageDef.lookupRule?, argumentsValidAt,
    RuleSchema.sideConditionsHold,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, typing, converts, app, pi,
    equalityBody, equality, context, refl, universeZero, universeOne, zero,
    natural, ruleId]

end Mettapedia.GSLT.LanguageDef.DependentTypingCanary
