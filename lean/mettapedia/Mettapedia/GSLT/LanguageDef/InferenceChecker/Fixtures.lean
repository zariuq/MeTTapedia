module

public import Mettapedia.GSLT.LanguageDef.InferenceChecker.Core

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.InferenceChecker

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef.InferenceExtension

/-! ## Generic corpus and boundary fixtures -/

protected def ruleId (name : String) : RuleId := ⟨name⟩

open Mettapedia.GSLT.LanguageDef.InferenceChecker (ruleId)

def judgmentDecl (head : String) (arity : Nat) : JudgmentDecl :=
  { head, arity }

def judgmentFact (theory proposition : Pattern) : Pattern :=
  .apply "Fact" [theory, proposition]

def judgmentEdge (theory source target : Pattern) : Pattern :=
  .apply "Edge" [theory, source, target]

def judgmentPath (theory source target : Pattern) : Pattern :=
  .apply "Path" [theory, source, target]

def factRule : RuleSchema :=
  { id := ruleId "fact"
    metavariables := [("theory", 0), ("proposition", 0)]
    premises := []
    conclusion := judgmentFact (.fvar "theory") (.fvar "proposition") }

def edgeRule : RuleSchema :=
  { id := ruleId "edge"
    metavariables := [("theory", 0), ("source", 0), ("target", 0)]
    premises := []
    conclusion :=
      judgmentEdge (.fvar "theory") (.fvar "source") (.fvar "target") }

def stepRule : RuleSchema :=
  { id := ruleId "step"
    metavariables :=
      [("theory", 0), ("source", 0), ("middle", 0), ("target", 0)]
    premises :=
      [ judgmentEdge (.fvar "theory") (.fvar "source") (.fvar "middle")
      , judgmentEdge (.fvar "theory") (.fvar "middle") (.fvar "target") ]
    conclusion :=
      judgmentPath (.fvar "theory") (.fvar "source") (.fvar "target") }

def corpusDefinition : CalculusLanguageDef :=
  { toSource := LanguageDef.Source.empty "generic-inference-corpus"
    judgments :=
      [judgmentDecl "Fact" 2, judgmentDecl "Edge" 3, judgmentDecl "Path" 3]
    rules := [factRule, edgeRule, stepRule] }

theorem emptyLanguage_validate (name : String) :
    (LanguageDef.Source.empty name).validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorOnly <;>
    simp [LanguageDef.Source.empty, LanguageDef.Source.typeNames]

theorem corpusDefinition_valid : corpusDefinition.isValid = true := by
  simp [corpusDefinition, CalculusLanguageDef.isValid,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    CalculusLanguageDef.hasValidLocalRules, CalculusLanguageDef.ruleIds,
    emptyLanguage_validate, factRule, edgeRule, stepRule, ruleId,
    judgmentDecl, judgmentFact, judgmentEdge, judgmentPath,
    RuleSchema.isValidIn, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, fixedConstructorsValid,
    RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    fixedConstructorListsValid,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  decide

def corpus : ValidatedCalculusLanguageDef :=
  ⟨corpusDefinition, corpusDefinition_valid⟩

def extraFactRule : RuleSchema :=
  { factRule with id := ruleId "fact-extra" }

def extendedCorpusDefinition : CalculusLanguageDef :=
  { corpusDefinition with rules := corpusDefinition.rules ++ [extraFactRule] }

theorem extendedCorpusDefinition_valid :
    extendedCorpusDefinition.isValid = true := by
  simp [extendedCorpusDefinition, corpusDefinition,
    CalculusLanguageDef.isValid, CalculusLanguageDef.judgmentSignatureValid,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.hasValidLocalRules,
    CalculusLanguageDef.ruleIds, emptyLanguage_validate, extraFactRule,
    factRule, edgeRule, stepRule, ruleId, judgmentDecl, judgmentFact,
    judgmentEdge, judgmentPath, RuleSchema.isValidIn,
    CalculusLanguageDef.judgmentSchemaValid, CalculusLanguageDef.lookupJudgment?,
    fixedConstructorsValid, RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt,
    patternsMetavariableOccurrencesAt, patternHasNoCollectionRest,
    patternsHaveNoCollectionRest, fixedConstructorListsValid,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    Pattern.isWellScoped, Pattern.isWellScopedAt,
    Pattern.isWellScopedListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]
  decide

def extendedCorpus : ValidatedCalculusLanguageDef :=
  ⟨extendedCorpusDefinition, extendedCorpusDefinition_valid⟩

/-- Positive extension fixture: adding a genuinely new rule preserves every
lookup and hence every proof in the original corpus. -/
theorem corpus_refines_extendedCorpus :
    RuleLookupRefines corpus extendedCorpus := by
  apply RuleLookupRefines.of_rules_eq_append [extraFactRule]
  rfl

def emptyRuleCorpusDefinition : CalculusLanguageDef :=
  { corpusDefinition with rules := [] }

theorem emptyRuleCorpusDefinition_valid :
    emptyRuleCorpusDefinition.isValid = true := by
  simp [emptyRuleCorpusDefinition, corpusDefinition,
    CalculusLanguageDef.isValid, CalculusLanguageDef.judgmentSignatureValid,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.hasValidLocalRules,
    CalculusLanguageDef.ruleIds, emptyLanguage_validate, judgmentDecl,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead]
  decide

def emptyRuleCorpus : ValidatedCalculusLanguageDef :=
  ⟨emptyRuleCorpusDefinition, emptyRuleCorpusDefinition_valid⟩

/-- Negative extension fixture: removing the `fact` rule destroys lookup
refinement. -/
theorem corpus_does_not_refine_emptyRuleCorpus :
    ¬ RuleLookupRefines corpus emptyRuleCorpus := by
  apply not_ruleLookupRefines_of_missing
      (ruleId := ruleId "fact") (rule := factRule)
  · rfl
  · rfl

def theoryData : Pattern := .apply "TheoryState" []
def aData : Pattern := .apply "A" []
def bData : Pattern := .apply "B" []
def cData : Pattern := .apply "C" []

def factProof : RawProof :=
  .node { ruleId := ruleId "fact", arguments := [theoryData, aData] } []

def edgeABProof : RawProof :=
  .node
    { ruleId := ruleId "edge", arguments := [theoryData, aData, bData] } []

def edgeBCProof : RawProof :=
  .node
    { ruleId := ruleId "edge", arguments := [theoryData, bData, cData] } []

def stepProof : RawProof :=
  .node
    { ruleId := ruleId "step"
      arguments := [theoryData, aData, bData, cData] }
    [edgeABProof, edgeBCProof]

theorem corpus_fact_accepts :
    checkRaw corpus (judgmentFact theoryData aData) factProof = true := by
  simp [checkRaw, checkRawChildren, factProof, corpus, corpusDefinition,
    factRule, edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
    instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentFact,
    judgmentEdge, judgmentPath, theoryData, aData, ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

def corpusFactChecked :
    CheckedProof corpus (judgmentFact theoryData aData) :=
  ⟨factProof, corpus_fact_accepts⟩

/-- The nontrivial extension fixture accepts the identical raw proof payload. -/
theorem extendedCorpus_fact_accepts :
    checkRaw extendedCorpus (judgmentFact theoryData aData) factProof = true :=
  checkRaw_true_of_ruleLookupRefines
    corpus_refines_extendedCorpus corpus_fact_accepts

theorem corpusFactChecked_transport_payload :
    (corpusFactChecked.transport corpus_refines_extendedCorpus).1 = factProof :=
  rfl

theorem corpus_edge_accepts :
    checkRaw corpus (judgmentEdge theoryData aData bData) edgeABProof = true := by
  simp [checkRaw, checkRawChildren, edgeABProof, corpus, corpusDefinition,
    factRule, edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
    instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentFact,
    judgmentEdge, judgmentPath, theoryData, aData, bData, ruleId,
    Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

theorem corpus_step_accepts :
    checkRaw corpus (judgmentPath theoryData aData cData) stepProof = true := by
  simp [checkRaw, checkRawChildren, edgeABProof, edgeBCProof, stepProof, corpus,
    corpusDefinition, factRule, edgeRule, stepRule, instantiateRule?,
    CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge,
    judgmentPath, theoryData, aData, bData, cData, ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

def swappedStepProof : RawProof :=
  .node
    { ruleId := ruleId "step"
      arguments := [theoryData, aData, bData, cData] }
    [edgeBCProof, edgeABProof]

def omittedStepProof : RawProof :=
  .node
    { ruleId := ruleId "step"
      arguments := [theoryData, aData, bData, cData] }
    [edgeABProof]

def extraStepProof : RawProof :=
  .node
    { ruleId := ruleId "step"
      arguments := [theoryData, aData, bData, cData] }
    [edgeABProof, edgeBCProof, edgeBCProof]

def unknownRuleProof : RawProof :=
  .node { ruleId := ruleId "unknown", arguments := [] } []

def wrongArityProof : RawProof :=
  .node
    { ruleId := ruleId "edge", arguments := [theoryData, aData] } []

def nongroundArgumentProof : RawProof :=
  .node
    { ruleId := ruleId "fact", arguments := [theoryData, .fvar "open"] } []

def swappedArgumentFactProof : RawProof :=
  .node
    { ruleId := ruleId "fact", arguments := [aData, theoryData] } []

def extraArgumentFactProof : RawProof :=
  .node
    { ruleId := ruleId "fact", arguments := [theoryData, aData, bData] } []

theorem corpus_swapped_children_reject :
    checkRaw corpus (judgmentPath theoryData aData cData) swappedStepProof = false := by
  simp [checkRaw, checkRawChildren, edgeABProof, edgeBCProof, swappedStepProof,
    corpus, corpusDefinition, factRule, edgeRule, stepRule, instantiateRule?,
    CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge,
    judgmentPath, theoryData, aData, bData, cData, ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

theorem corpus_omitted_child_reject :
    checkRaw corpus (judgmentPath theoryData aData cData) omittedStepProof = false := by
  simp [checkRaw, checkRawChildren, edgeABProof, omittedStepProof, corpus,
    corpusDefinition, factRule, edgeRule, stepRule, instantiateRule?,
    CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge,
    judgmentPath, theoryData, aData, bData, cData, ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

theorem corpus_extra_child_reject :
    checkRaw corpus (judgmentPath theoryData aData cData) extraStepProof = false := by
  simp [checkRaw, checkRawChildren, edgeABProof, edgeBCProof, extraStepProof,
    corpus, corpusDefinition, factRule, edgeRule, stepRule, instantiateRule?,
    CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemas?,
    instantiateSchemasAt?, lookupArgumentAt?, judgmentFact, judgmentEdge,
    judgmentPath, theoryData, aData, bData, cData, ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

theorem corpus_unknown_rule_reject :
    checkRaw corpus (judgmentFact theoryData aData) unknownRuleProof = false := by
  simp [checkRaw, unknownRuleProof, corpus, corpusDefinition, factRule,
    edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?, judgmentFact,
    judgmentEdge, judgmentPath, theoryData, aData, ruleId]

theorem corpus_wrong_arity_reject :
    checkRaw corpus (judgmentEdge theoryData aData bData) wrongArityProof = false := by
  simp [checkRaw, wrongArityProof, corpus, corpusDefinition, factRule,
    edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, judgmentFact, judgmentEdge, judgmentPath, theoryData,
    aData, bData, ruleId]

theorem corpus_nonground_argument_reject :
    checkRaw corpus (judgmentFact theoryData aData) nongroundArgumentProof = false := by
  simp [checkRaw, nongroundArgumentProof, corpus, corpusDefinition, factRule,
    edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, argumentValidAt, judgmentFact, judgmentEdge, judgmentPath,
    theoryData, aData, ruleId, Pattern.isGroundAt, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]

theorem corpus_swapped_arguments_reject :
    checkRaw corpus (judgmentFact theoryData aData) swappedArgumentFactProof = false := by
  simp [checkRaw, swappedArgumentFactProof, corpus, corpusDefinition,
    factRule, edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
    instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentFact,
    judgmentEdge, judgmentPath, theoryData, aData, ruleId, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

theorem corpus_extra_argument_reject :
    checkRaw corpus (judgmentFact theoryData aData) extraArgumentFactProof = false := by
  simp [checkRaw, extraArgumentFactProof, corpus, corpusDefinition,
    factRule, edgeRule, stepRule, instantiateRule?, CalculusLanguageDef.lookupRule?,
    argumentsValidAt, judgmentFact, judgmentEdge, judgmentPath, theoryData,
    aData, bData, ruleId]

/-! ### Exact-depth and structural-substitution gates -/

theorem exactDepth_binder_relative_instantiates :
    argumentsValidAt [("captured", 1)] [.bvar 0] = true ∧
      instantiateSchema? [("captured", 1)] [.bvar 0]
          (.lambda none (.fvar "captured")) =
        some (.lambda none (.bvar 0)) := by
  simp [argumentsValidAt, argumentValidAt, instantiateSchema?,
    instantiateSchemaAt?, lookupArgumentAt?, Pattern.isGroundAt,
    Pattern.hasCanonicalBinderMetadata]

theorem depthZero_bvar_reject :
    argumentsValidAt [("x", 0)] [.bvar 0] = false := by
  rfl

theorem outOfScope_bvar_reject :
    argumentsValidAt [("x", 1)] [.bvar 1] = false := by
  rfl

def wrongDepthZeroRule : RuleSchema :=
  { id := ruleId "wrong-depth-zero"
    metavariables := [("x", 1)]
    premises := []
    conclusion := .fvar "x" }

def wrongDepthTwoRule : RuleSchema :=
  { id := ruleId "wrong-depth-two"
    metavariables := [("x", 1)]
    premises := []
    conclusion := .lambda none (.lambda none (.fvar "x")) }

theorem wrongDepthZero_schema_reject :
    RuleSchema.isLocallyValid wrongDepthZeroRule = false := by
  simp [wrongDepthZeroRule, RuleSchema.isLocallyValid, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt,
    patternsMetavariableOccurrencesAt]

theorem wrongDepthTwo_schema_reject :
    RuleSchema.isLocallyValid wrongDepthTwoRule = false := by
  simp [wrongDepthTwoRule, RuleSchema.isLocallyValid, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt,
    patternsMetavariableOccurrencesAt]

/-- N4: one literal schema name cannot stand simultaneously for values at
depth zero and depth one.  The offending mixed-depth occurrence is rejected
at admission, before any rule instance is checked. -/
def literalMixedDepthRule : RuleSchema :=
  { id := ruleId "literal-mixed-depth"
    metavariables := [("x", 0)]
    premises := []
    conclusion :=
      .apply "MixedDepth" [.fvar "x", .lambda none (.fvar "x")] }

theorem literalMixedDepth_schema_reject :
    RuleSchema.isLocallyValid literalMixedDepthRule = false := by
  simp [literalMixedDepthRule, RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt]

/-- The depth-blind matcher counterexample is rejected: a value captured at
depth one cannot be reused unchanged at depth two. -/
theorem depthBlind_inner_reuse_rejects :
    instantiateSchema? [("x", 1)] [.bvar 0]
        (.lambda none (.lambda none (.fvar "x"))) = none := by
  simp [instantiateSchema?, instantiateSchemaAt?, lookupArgumentAt?]

theorem betaGolden_preserves_explicit_subst :
    argumentsValidAt [("body", 1), ("argument", 0)]
        [.bvar 0, .apply "K" []] = true ∧
      instantiateSchema? [("body", 1), ("argument", 0)]
          [.bvar 0, .apply "K" []]
          (.subst (.fvar "body") (.fvar "argument")) =
        some (.subst (.bvar 0) (.apply "K" [])) := by
  simp [argumentsValidAt, argumentValidAt, instantiateSchema?,
    instantiateSchemaAt?, lookupArgumentAt?, Pattern.isGroundAt,
    Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

def namedBinderRule : RuleSchema :=
  { id := ruleId "named-binder"
    metavariables := [("body", 1)]
    premises := []
    conclusion := .lambda (some "x") (.fvar "body") }

theorem namedBinder_schema_reject :
    RuleSchema.isLocallyValid namedBinderRule = false := by
  simp [namedBinderRule, RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest,
    Pattern.isWellScoped, Pattern.isWellScopedAt,
    Pattern.hasCanonicalBinderMetadata]

theorem namedBinder_argument_reject :
    argumentsValidAt [("function", 0)]
      [.lambda (some "x") (.bvar 0)] = false := by
  decide

def collectionRestRule : RuleSchema :=
  { id := ruleId "collection-rest"
    metavariables := [("rest", 0)]
    premises := []
    conclusion := .collection .vec [] (some "rest") }

theorem collectionRest_schema_reject :
    RuleSchema.isLocallyValid collectionRestRule = false := by
  simp [collectionRestRule, RuleSchema.isLocallyValid, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt,
    patternsMetavariableOccurrencesAt]

def duplicateMetavariableRule : RuleSchema :=
  { id := ruleId "duplicate-metavariable"
    metavariables := [("x", 0), ("x", 0)]
    premises := []
    conclusion := .fvar "x" }

theorem duplicateMetavariable_schema_reject :
    RuleSchema.isLocallyValid duplicateMetavariableRule = false := by
  decide

/-! ### V2 judgment-signature gates -/

def pairConstructor : GrammarRule :=
  { label := "Pair"
    category := "Datum"
    params :=
      [ .simple "left" (.base "Datum")
      , .simple "right" (.base "Datum") ]
    syntaxPattern := [] }

def signatureFixtureLanguage : LanguageDef.Source :=
  { name := "inference-signature-fixture"
    types := [TypeDecl.plain "Datum"]
    terms := [pairConstructor]
    equations := []
    rewrites := [] }

def judgmentHolds (datum : Pattern) : Pattern :=
  .apply "Holds" [datum]

def nestedConstructorRule : RuleSchema :=
  { id := ruleId "nested-constructor"
    metavariables := [("left", 0), ("right", 0)]
    premises := []
    conclusion :=
      judgmentHolds (.apply "Pair" [.fvar "left", .fvar "right"]) }

def nestedConstructorDefinition : CalculusLanguageDef :=
  { toSource := signatureFixtureLanguage
    judgments := [judgmentDecl "Holds" 1]
    rules := [nestedConstructorRule] }

theorem nestedConstructor_schema_accepts :
    (nestedConstructorDefinition.judgmentSchemaValid
      nestedConstructorRule.conclusion) = true := by
  simp [nestedConstructorDefinition, nestedConstructorRule, judgmentHolds,
    CalculusLanguageDef.judgmentSchemaValid, CalculusLanguageDef.lookupJudgment?,
    judgmentDecl, fixedConstructorListsValid, fixedConstructorsValid,
    languageHasConstructorArity, signatureFixtureLanguage, pairConstructor]

def unknownNestedConstructorRule : RuleSchema :=
  { id := ruleId "unknown-nested-constructor"
    metavariables := [("datum", 0)]
    premises := []
    conclusion := judgmentHolds (.apply "UnknownData" [.fvar "datum"]) }

def wrongNestedArityRule : RuleSchema :=
  { id := ruleId "wrong-nested-arity"
    metavariables := [("datum", 0)]
    premises := []
    conclusion := judgmentHolds (.apply "Pair" [.fvar "datum"]) }

theorem unknownNestedConstructor_schema_reject :
    (nestedConstructorDefinition.judgmentSchemaValid
      unknownNestedConstructorRule.conclusion) = false := by
  simp [nestedConstructorDefinition, unknownNestedConstructorRule,
    judgmentHolds, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, judgmentDecl, fixedConstructorListsValid,
    fixedConstructorsValid, languageHasConstructorArity,
    signatureFixtureLanguage, pairConstructor]

theorem wrongNestedArity_schema_reject :
    (nestedConstructorDefinition.judgmentSchemaValid
      wrongNestedArityRule.conclusion) = false := by
  simp [nestedConstructorDefinition, wrongNestedArityRule,
    judgmentHolds, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, judgmentDecl, fixedConstructorListsValid,
    fixedConstructorsValid, languageHasConstructorArity,
    signatureFixtureLanguage, pairConstructor]

theorem unknownJudgmentHead_schema_reject :
    (nestedConstructorDefinition.judgmentSchemaValid
      (.apply "UnknownJudgment" [.fvar "datum"])) = false := by
  simp [nestedConstructorDefinition, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, judgmentDecl]

theorem wrongJudgmentArity_schema_reject :
    (nestedConstructorDefinition.judgmentSchemaValid
      (.apply "Holds" [.fvar "left", .fvar "right"])) = false := by
  simp [nestedConstructorDefinition, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, judgmentDecl]

def binderJudgmentRule : RuleSchema :=
  { id := ruleId "binder-judgment"
    metavariables := [("body", 1)]
    premises := []
    conclusion := .apply "Scoped" [.lambda none (.fvar "body")] }

def binderJudgmentDefinition : CalculusLanguageDef :=
  { toSource := LanguageDef.Source.empty "binder-judgment-fixture"
    judgments := [judgmentDecl "Scoped" 1]
    rules := [binderJudgmentRule] }

/-- V2 imposes no ad hoc ban on a binder-bearing judgment argument; V1's
exact-depth, scope, and canonical-metadata gates remain authoritative. -/
theorem binderJudgment_definition_accepts :
    binderJudgmentDefinition.isValid = true := by
  simp [binderJudgmentDefinition, CalculusLanguageDef.isValid,
    CalculusLanguageDef.hasValidLocalRules, CalculusLanguageDef.ruleIds,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    binderJudgmentRule, judgmentDecl, ruleId,
    RuleSchema.isValidIn, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, fixedConstructorListsValid,
    fixedConstructorsValid, RuleSchema.isLocallyValid,
    RuleSchema.metavariableNames, RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    emptyLanguage_validate]
  decide

def constructorCollisionDefinition : CalculusLanguageDef :=
  { toSource := signatureFixtureLanguage
    judgments := [judgmentDecl "Pair" 2] }

theorem constructorJudgmentCollision_reject :
    constructorCollisionDefinition.judgmentSignatureValid = false := by
  simp [constructorCollisionDefinition,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    judgmentDecl, signatureFixtureLanguage, pairConstructor]

def duplicateIdDefinition : CalculusLanguageDef :=
  { toSource := LanguageDef.Source.empty "duplicate-id"
    judgments :=
      [judgmentDecl "Fact" 2, judgmentDecl "Edge" 3, judgmentDecl "Path" 3]
    rules := [factRule, factRule] }

theorem duplicateId_definition_reject :
    duplicateIdDefinition.isValid = false := by
  have hV1 : duplicateIdDefinition.hasValidLocalRules = false := by
    unfold duplicateIdDefinition CalculusLanguageDef.hasValidLocalRules CalculusLanguageDef.ruleIds
    simp only [Bool.and_eq_false_iff]
    right
    decide
  simp [CalculusLanguageDef.isValid, hV1]

end Mettapedia.GSLT.LanguageDef.InferenceChecker
