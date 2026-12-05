module

public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragmentSubstitution
public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragmentSignature
public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalJudgments
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementJudgments

/-!
# External derivations in the refinement signature

Each rule retains its ordered premise list under syntax inclusion. A
signature map transports the supplied derivation through those premises,
including the separate two-variable branch of dependent sum elimination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment

universe u

open Mettapedia.TypeTheory.JudgmentDerivation

variable {S : Refinement.Symbols.{u}}

def includeJudgment : External.Judgment (symbols S) → Refinement.Judgment S
  | .context context => .context (includeContext context)
  | .type context type => .type (includeContext context) (includeType type)
  | .term context term type => .term (includeContext context) (includeTerm term) (includeType type)
  | .substitution source target substitution =>
      .substitution (includeContext source) (includeContext target) (includeSubstitution substitution)
  | .contextEq first second => .contextEq (includeContext first) (includeContext second)
  | .typeEq context first second =>
      .typeEq (includeContext context) (includeType first) (includeType second)
  | .termEq context first second type =>
      .termEq (includeContext context) (includeTerm first) (includeTerm second) (includeType type)
  | .substitutionEq source target first second =>
      .substitutionEq (includeContext source) (includeContext target) (includeSubstitution first) (includeSubstitution second)

theorem includeSubstitution_extend {n m : Nat} (mapping : External.Substitution (symbols S) n m)
    (term : External.TermExpr (symbols S) m) :
    includeSubstitution (External.extendSubstitution mapping term) =
      Refinement.extendSubstitution (includeSubstitution mapping) (includeTerm term) := by
  funext index
  cases index using Fin.cases <;> rfl

theorem includeSubstitution_instantiate {n : Nat} (term : External.TermExpr (symbols S) n) :
    includeSubstitution (External.instantiate term) = Refinement.instantiate (includeTerm term) :=
  includeSubstitution_extend _ _

theorem includeSubstitution_compose {n m k : Nat} (first : External.Substitution (symbols S) n m)
    (second : External.Substitution (symbols S) m k) :
    includeSubstitution (External.composeSubstitution first second) =
      Refinement.composeSubstitution (includeSubstitution first) (includeSubstitution second) := by
  funext index
  exact includeTerm_substitute second (first index)

theorem includeSubstitution_components {n : Nat} (first second : External.TermExpr (symbols S) n) :
    includeSubstitution (External.instantiateComponents first second) =
      Refinement.instantiateComponents (includeTerm first) (includeTerm second) := by
  simp only [External.instantiateComponents, Refinement.instantiateComponents,
    includeSubstitution_extend, includeSubstitution_instantiate]

theorem include_genericPair {n : Nat} (domain : External.TypeExpr (symbols S) n)
    (body : External.TypeExpr (symbols S) (n + 1)) :
    includeTerm (External.genericPair domain body) = Refinement.genericPair (includeType domain) (includeType body) := by
  simp only [External.genericPair, Refinement.genericPair, includeTerm, includeType_rename]
  rfl

theorem includeSubstitution_pack {n : Nat} (domain : External.TypeExpr (symbols S) n)
    (body : External.TypeExpr (symbols S) (n + 1)) :
    includeSubstitution (External.packSubstitution domain body) =
      Refinement.packSubstitution (includeType domain) (includeType body) := by
  funext index
  cases index using Fin.cases with
  | zero => exact include_genericPair domain body
  | succ index => rfl

theorem includeSubstitution_empty {n : Nat} :
    includeSubstitution (S := S) (Fin.elim0 : External.Substitution (symbols S) 0 n) = Fin.elim0 := by
  funext index
  exact Fin.elim0 index

section Rules

variable {D : External.Signature (symbols S)}
    {predicateRank : S.PredicateSymbol → Nat}
    {predicateParameters : (symbol : S.PredicateSymbol) → Refinement.ContextExpr S (S.predicateArity symbol)}
    {predicateBefore : ∀ symbol, (predicateParameters symbol).before
      D.typeRank D.termRank predicateRank (predicateRank symbol)}

def includeRule : External.RuleCode D →
    Refinement.RuleCode (includeSignature D predicateRank predicateParameters predicateBefore)
  | .contextNil => .contextNil
  | .contextExtend context type => .contextExtend (includeContext context) (includeType type)
  | .variable context index => .variable (includeContext context) index
  | .typeFamily context symbol arguments =>
      .typeFamily (includeContext context) symbol (includeSubstitution arguments)
  | .primitive context symbol arguments =>
      .primitive (includeContext context) symbol (includeSubstitution arguments)
  | .piFormation context domain body => .piFormation (includeContext context) (includeType domain) (includeType body)
  | .sigmaFormation context domain body => .sigmaFormation (includeContext context) (includeType domain) (includeType body)
  | .lambda context domain body term =>
      .lambda (includeContext context) (includeType domain) (includeType body) (includeTerm term)
  | .application context domain body function argument =>
      .application (includeContext context) (includeType domain) (includeType body) (includeTerm function) (includeTerm argument)
  | .pairIntroduction context domain body first second =>
      .pairIntroduction (includeContext context) (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | .firstProjection context domain body pair =>
      .firstProjection (includeContext context) (includeType domain) (includeType body) (includeTerm pair)
  | .secondProjection context domain body pair =>
      .secondProjection (includeContext context) (includeType domain) (includeType body) (includeTerm pair)
  | .sigmaElimination context domain body motive branch pair =>
      .sigmaElimination (includeContext context) (includeType domain) (includeType body) (includeType motive) (includeTerm branch) (includeTerm pair)
  | .termConversion context term first second =>
      .termConversion (includeContext context) (includeTerm term) (includeType first) (includeType second)
  | .substitutionNil context => .substitutionNil (includeContext context)
  | .substitutionExtend source target type substitution term =>
      .substitutionExtend (includeContext source) (includeContext target) (includeType type) (includeSubstitution substitution) (includeTerm term)
  | .substitutionIdentity context => .substitutionIdentity (includeContext context)
  | .substitutionCompose source middle target first second =>
      .substitutionCompose (includeContext source) (includeContext middle) (includeContext target) (includeSubstitution first) (includeSubstitution second)
  | .substitutionWeaken context type => .substitutionWeaken (includeContext context) (includeType type)
  | .substituteType source target substitution type =>
      .substituteType (includeContext source) (includeContext target) (includeSubstitution substitution) (includeType type)
  | .substituteTerm source target substitution term type =>
      .substituteTerm (includeContext source) (includeContext target) (includeSubstitution substitution) (includeTerm term) (includeType type)
  | .contextReflexivity context => .contextReflexivity (includeContext context)
  | .contextSymmetry first second => .contextSymmetry (includeContext first) (includeContext second)
  | .contextTransitivity first middle last =>
      .contextTransitivity (includeContext first) (includeContext middle) (includeContext last)
  | .contextExtendEquality first second firstType secondType =>
      .contextExtendEquality (includeContext first) (includeContext second) (includeType firstType) (includeType secondType)
  | .transportType first second type => .transportType (includeContext first) (includeContext second) (includeType type)
  | .transportTerm first second term type =>
      .transportTerm (includeContext first) (includeContext second) (includeTerm term) (includeType type)
  | .transportSubstitution source source' target target' substitution =>
      .transportSubstitution (includeContext source) (includeContext source') (includeContext target) (includeContext target') (includeSubstitution substitution)
  | .typeReflexivity context type => .typeReflexivity (includeContext context) (includeType type)
  | .typeSymmetry context first second =>
      .typeSymmetry (includeContext context) (includeType first) (includeType second)
  | .typeTransitivity context first middle last =>
      .typeTransitivity (includeContext context) (includeType first) (includeType middle) (includeType last)
  | .termReflexivity context term type => .termReflexivity (includeContext context) (includeTerm term) (includeType type)
  | .termSymmetry context first second type =>
      .termSymmetry (includeContext context) (includeTerm first) (includeTerm second) (includeType type)
  | .termTransitivity context first middle last type =>
      .termTransitivity (includeContext context) (includeTerm first) (includeTerm middle) (includeTerm last) (includeType type)
  | .equalityConversion context first second firstType secondType =>
      .equalityConversion (includeContext context) (includeTerm first) (includeTerm second) (includeType firstType) (includeType secondType)
  | .transportTypeEquality source target first second =>
      .transportTypeEquality (includeContext source) (includeContext target) (includeType first) (includeType second)
  | .transportTermEquality source target first second type =>
      .transportTermEquality (includeContext source) (includeContext target) (includeTerm first) (includeTerm second) (includeType type)
  | .piCongruence context firstDomain secondDomain firstBody secondBody =>
      .piCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody)
  | .sigmaCongruence context firstDomain secondDomain firstBody secondBody =>
      .sigmaCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody)
  | .familyCongruence context symbol first second =>
      .familyCongruence (includeContext context) symbol (includeSubstitution first) (includeSubstitution second)
  | .primitiveCongruence context symbol first second =>
      .primitiveCongruence (includeContext context) symbol (includeSubstitution first) (includeSubstitution second)
  | .lambdaCongruence context domain body first second =>
      .lambdaCongruence (includeContext context) (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | .applicationCongruence context domain body firstFunction secondFunction firstArgument secondArgument =>
      .applicationCongruence (includeContext context) (includeType domain) (includeType body) (includeTerm firstFunction) (includeTerm secondFunction) (includeTerm firstArgument) (includeTerm secondArgument)
  | .pairCongruence context domain body firstLeft secondLeft firstRight secondRight =>
      .pairCongruence (includeContext context) (includeType domain) (includeType body) (includeTerm firstLeft) (includeTerm secondLeft) (includeTerm firstRight) (includeTerm secondRight)
  | .firstCongruence context domain body first second =>
      .firstCongruence (includeContext context) (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | .secondCongruence context domain body first second =>
      .secondCongruence (includeContext context) (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | .sigmaEliminationCongruence context domain body motive firstBranch secondBranch firstPair secondPair =>
      .sigmaEliminationCongruence (includeContext context) (includeType domain) (includeType body) (includeType motive) (includeTerm firstBranch) (includeTerm secondBranch) (includeTerm firstPair) (includeTerm secondPair)
  | .lambdaAnnotationCongruence context firstDomain secondDomain firstBody secondBody first second =>
      .lambdaAnnotationCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody) (includeTerm first) (includeTerm second)
  | .applicationAnnotationCongruence context firstDomain secondDomain firstBody secondBody firstFunction secondFunction firstArgument secondArgument =>
      .applicationAnnotationCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody) (includeTerm firstFunction) (includeTerm secondFunction) (includeTerm firstArgument) (includeTerm secondArgument)
  | .pairAnnotationCongruence context firstDomain secondDomain firstBody secondBody firstLeft secondLeft firstRight secondRight =>
      .pairAnnotationCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody) (includeTerm firstLeft) (includeTerm secondLeft) (includeTerm firstRight) (includeTerm secondRight)
  | .firstAnnotationCongruence context firstDomain secondDomain firstBody secondBody first second =>
      .firstAnnotationCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody) (includeTerm first) (includeTerm second)
  | .secondAnnotationCongruence context firstDomain secondDomain firstBody secondBody first second =>
      .secondAnnotationCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody) (includeTerm first) (includeTerm second)
  | .sigmaEliminationAnnotationCongruence context firstDomain secondDomain firstBody secondBody firstMotive secondMotive firstBranch secondBranch firstPair secondPair =>
      .sigmaEliminationAnnotationCongruence (includeContext context) (includeType firstDomain) (includeType secondDomain) (includeType firstBody) (includeType secondBody) (includeType firstMotive) (includeType secondMotive) (includeTerm firstBranch) (includeTerm secondBranch) (includeTerm firstPair) (includeTerm secondPair)
  | .piBeta context domain body term argument =>
      .piBeta (includeContext context) (includeType domain) (includeType body) (includeTerm term) (includeTerm argument)
  | .piEta context domain body function =>
      .piEta (includeContext context) (includeType domain) (includeType body) (includeTerm function)
  | .sigmaFirstBeta context domain body first second =>
      .sigmaFirstBeta (includeContext context) (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | .sigmaSecondBeta context domain body first second =>
      .sigmaSecondBeta (includeContext context) (includeType domain) (includeType body) (includeTerm first) (includeTerm second)
  | .sigmaEta context domain body pair =>
      .sigmaEta (includeContext context) (includeType domain) (includeType body) (includeTerm pair)
  | .sigmaEliminationBeta context domain body motive branch first second =>
      .sigmaEliminationBeta (includeContext context) (includeType domain) (includeType body) (includeType motive) (includeTerm branch) (includeTerm first) (includeTerm second)
  | .sigmaEliminationEta context domain body motive term pair =>
      .sigmaEliminationEta (includeContext context) (includeType domain) (includeType body) (includeType motive) (includeTerm term) (includeTerm pair)
  | .substituteTypeEquality source target substitution first second =>
      .substituteTypeEquality (includeContext source) (includeContext target) (includeSubstitution substitution) (includeType first) (includeType second)
  | .substituteTermEquality source target substitution first second type =>
      .substituteTermEquality (includeContext source) (includeContext target) (includeSubstitution substitution) (includeTerm first) (includeTerm second) (includeType type)
  | .substitutionReflexivity source target substitution =>
      .substitutionReflexivity (includeContext source) (includeContext target) (includeSubstitution substitution)
  | .substitutionSymmetry source target first second =>
      .substitutionSymmetry (includeContext source) (includeContext target) (includeSubstitution first) (includeSubstitution second)
  | .substitutionTransitivity source target first middle last =>
      .substitutionTransitivity (includeContext source) (includeContext target) (includeSubstitution first) (includeSubstitution middle) (includeSubstitution last)
  | .substitutionExtendEquality source target type first second firstTerm secondTerm =>
      .substitutionExtendEquality (includeContext source) (includeContext target) (includeType type) (includeSubstitution first) (includeSubstitution second) (includeTerm firstTerm) (includeTerm secondTerm)
  | .typeSubstitutionCongruence source target first second type =>
      .typeSubstitutionCongruence (includeContext source) (includeContext target) (includeSubstitution first) (includeSubstitution second) (includeType type)
  | .termSubstitutionCongruence source target first second term type =>
      .termSubstitutionCongruence (includeContext source) (includeContext target) (includeSubstitution first) (includeSubstitution second) (includeTerm term) (includeType type)

theorem includeRule_conclusion (rule : External.RuleCode D) :
    (includeRule (predicateBefore := predicateBefore) rule).conclusion = includeJudgment rule.conclusion := by
  cases rule <;> simp only [includeRule, includeJudgment,
    Refinement.RuleCode.conclusion, includeSignature, includeContext, includeType, includeTerm,
    includeType_rename, includeTerm_rename, includeContext_lookup, includeType_substitute, includeTerm_substitute,
    includeSubstitution_extend, includeSubstitution_instantiate, includeSubstitution_compose,
    includeSubstitution_components, includeSubstitution_pack, includeSubstitution_empty] <;> rfl

theorem includeRule_premises (rule : External.RuleCode D) :
    (includeRule (predicateBefore := predicateBefore) rule).premises = rule.premises.map includeJudgment := by
  cases rule <;> simp only [includeRule, includeJudgment, External.RuleCode.premises,
    Refinement.RuleCode.premises, includeSignature, List.map_nil, List.map_cons, includeContext,
    includeType, includeType_substitute, includeSubstitution_instantiate, includeSubstitution_pack]

theorem includeJudgment_get (original : List (External.Judgment (symbols S)))
    (target : List (Refinement.Judgment S)) (same : target = original.map includeJudgment)
    (position : Fin target.length) :
    includeJudgment (original.get (position.cast (by simp [same]))) = target.get position := by
  subst target
  simp [List.get_eq_getElem]

def signatureMap : SignatureMap (External.judgmentSignature D)
    (Refinement.judgmentSignature (includeSignature D predicateRank predicateParameters predicateBefore)) where
  judgment := includeJudgment
  rule rule := ⟨includeRule rule.val, (includeRule_conclusion rule.val).trans
    (congrArg includeJudgment rule.property)⟩
  position rule position := ⟨position.down.cast (by simp [includeRule_premises])⟩
  hypothesis rule position :=
    includeJudgment_get rule.val.premises _ (includeRule_premises rule.val) position.down

/-- Every target slot retains the numerical position of its source slot. -/
theorem position_value {judgment : External.Judgment (symbols S)}
    (rule : (External.judgmentSignature D).Rule judgment)
    (position : (Refinement.judgmentSignature
      (includeSignature D predicateRank predicateParameters predicateBefore)).Premise
        ((signatureMap (predicateBefore := predicateBefore)).rule rule)) :
    ((signatureMap (predicateBefore := predicateBefore)).position rule position).down.val =
      position.down.val := rfl

end Rules

end Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment
