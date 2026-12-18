module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentSemanticRequirements
public import Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.EtaExpansion

/-!
# The 23 Atlas requirements as proof obligations on one language definition

The Atlas requires one language definition to satisfy all its shared
requirements jointly.  This module states the 23 requirements as proof
obligations on a single index: a language definition of the declaration-based
Prime candidate (the record `SharedJudgmentFragment.Assembly`: declaration
signature, implementation of primitives, certifying services and declared
observations) together with its semantic interpretation record (`Joint`).
That record is the index of the development plan's milestone TRACE-004, which
asks for semantic predicates for every decision family on one shared record.

* **Twelve obligations are stated** (`Stated`), each by a predicate that already
  exists on this record or follows from its rules.  Each predicate witnesses part
  of its requirement and is narrower than the requirement itself: for example,
  programmable strategies is witnessed by two particular strategy programs being
  typed, and the cognitive-language center by soundness and completeness of one
  service.  The predicates:
  - fragmentwise adequacy: the 31 semantic interpretation predicates;
  - exact checking: conversion is decided exactly by its checker;
  - native binding: conversion is stable under simultaneous substitution;
  - dependent families: family coverage with Π formation, introduction,
    elimination and β;
  - the pure type theory is not the ceiling: a computation that emits events
    and chooses nondeterministically is typed under the definition's rules;
  - scoped identity: identity formation, reflexivity, based J and its β;
  - η: the typed equality of the definition's rules equates every typed
    function with its η-expansion (`TypedEquality.eta_expansion`).  This is η
    in the type-directed judgment; the semantic interpretation of this record
    is by the β(ι) conversion;
  - qualified observation: the declared observations support readout and
    commute with resumption;
  - the cognitive-language center: soundness and completeness of the
    matched-index service, whose replies are propositions depending on the
    request;
  - programmable strategies: call-by-need sharing and call-by-name
    re-execution of a selection are both typed under the definition's rules
    (`StrategyTyping`);
  - clean hosting: HOL proofs are accepted by an independent replay checker;
  - open enlargement: universe sorts, codes, decoding, cumulativity and
    substitution.
* **TRACE-004's qualification discharges them on the same index**
  (`trace_qualification_discharges`); joint satisfaction of the full contract
  (milestone ASM-005) would carry them.  For the named definition `common`,
  seven hold outright (`common_obligations`).  On the named quotient
  interpretation with its canonical identity frames, however, that qualification
  is unsatisfiable: the family-only input of identity elimination forgets the
  submitted motive, and exact elimination needs it
  (`ExactIdentityElimination.familyOnly_atlas_fails`).  So the discharge is
  conditional on a hypothesis that fails there.
* **Re-based on the retained-input record**, which keeps the submitted typed
  motive function, all twelve hold outright for `common`
  (`ExactIdentityElimination.common_retained_obligations`).
* **Eleven obligations are unfilled** (`unfilled`), each with the structure the
  index lacks and, where stated, the property a component must have.  Every
  obligation appears exactly once (`accounted`).
* **Strategy choice on the definition's own operations.**  A client may use the
  result of one primitive call of the definition's implementation by
  call-by-name, call-by-value or call-by-need.  The choice is unobservable
  exactly when the call returns one result with no emitted intents, i.e. is
  thunkable (`call_strategy_free_iff`), with the state held fixed.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointObligations

open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.Requirements
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation Presentation.FormationSensitive SharedJudgmentFragment
open Mettapedia.GSLT.LanguageDef
open KernelAuthority SemanticEvidence
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

universe u v w w' uIndex uArtifact uEvidence

/-- The 23 shared requirements of the Atlas ledger, in ledger order. -/
inductive Obligation where
  | fragmentwiseAdequacy | residualNeverFalse | exactChecking | oneSyntax
  | nativeBinding | dependentFamilies | typedModalities | pureNotCeiling
  | scopedIdentity | eta | hyperintensionalCode | occurrencesCounted
  | qualifiedObservation | revisableWorlds | cognitiveCenter | unorderedResults
  | programmableStrategies | callTimeChoice | erasableTypes | cleanHosting
  | stratifiedReflection | openEnlargement | weakestCommitments
  deriving DecidableEq, Repr

def allObligations : List Obligation :=
  [.fragmentwiseAdequacy, .residualNeverFalse, .exactChecking, .oneSyntax,
    .nativeBinding, .dependentFamilies, .typedModalities, .pureNotCeiling,
    .scopedIdentity, .eta, .hyperintensionalCode, .occurrencesCounted,
    .qualifiedObservation, .revisableWorlds, .cognitiveCenter, .unorderedResults,
    .programmableStrategies, .callTimeChoice, .erasableTypes, .cleanHosting,
    .stratifiedReflection, .openEnlargement, .weakestCommitments]

theorem allObligations_length : allObligations.length = 23 := rfl

/-- The obligations with a predicate on this index. -/
inductive Stated where
  | fragmentwiseAdequacy | exactChecking | nativeBinding | dependentFamilies | pureNotCeiling
  | scopedIdentity | eta | qualifiedObservation | cognitiveCenter | programmableStrategies | cleanHosting
  | openEnlargement
  deriving DecidableEq, Repr

def Stated.obligation : Stated → Obligation
  | .fragmentwiseAdequacy => .fragmentwiseAdequacy
  | .exactChecking => .exactChecking
  | .nativeBinding => .nativeBinding
  | .dependentFamilies => .dependentFamilies
  | .pureNotCeiling => .pureNotCeiling
  | .scopedIdentity => .scopedIdentity
  | .eta => .eta
  | .qualifiedObservation => .qualifiedObservation
  | .cognitiveCenter => .cognitiveCenter
  | .programmableStrategies => .programmableStrategies
  | .cleanHosting => .cleanHosting
  | .openEnlargement => .openEnlargement

def allStated : List Stated :=
  [.fragmentwiseAdequacy, .exactChecking, .nativeBinding, .dependentFamilies, .pureNotCeiling,
    .scopedIdentity, .eta, .qualifiedObservation, .cognitiveCenter, .programmableStrategies, .cleanHosting,
    .openEnlargement]

/-- **The unfilled obligations, each with the structure this index lacks.** -/
def unfilled : List (Obligation × String) :=
  [(.residualNeverFalse, "no answer-status component on this index; the required property is MetalogicCriteria.exhausted_silence_is_not_closed_absence"),
   (.oneSyntax, "in this presentation typing judges the very terms the machine runs; the falsifier concerns a runtime that rebuilds a second term language, which this index does not describe"),
   (.typedModalities, "choice, events and need are typed by computation types under the definition's rules (StrategyTyping); spaces, quotation and staging have no typed component here"),
   (.hyperintensionalCode, "no modality under which behaviour of code is extensional; the required property is RequiredProperties.HyperintensionalCode"),
   (.occurrencesCounted, "primitive worlds are ordered lists; the required observer property is RequiredProperties.CountsOccurrences (bags have it, sets do not), and MetalogicCriteria.current_type_is_not_occurrence_adequate shows the current result type lacks it"),
   (.revisableWorlds, "no revision operation on the index; the required property is RequiredProperties.MergesExactly (version vectors have it, totals do not)"),
   (.unorderedResults, "the declared contextual consumers read ordered answer lists; the required open-top property is RequiredProperties.IgnoresOrder (bags have it, lists do not)"),
   (.callTimeChoice, "this index states no call-time-choice predicate; the need machine's external primitive answers are functions of the request, while its cell worlds carry history and choose branches; relating the shared scoped code to that machine at the pair client, where need and value agree with one strict bind and name with two (not arbitrary strategies or state-dependent answers), is developed in the declaration-based lane (PrimeComparisons.NativeActionExecution, Computation.ScopedActionExecution, Computation.ScopedActionDemand); on the MeTTa surface of the constraint-multiset-rewriting development call-time choice holds compositionally with stateful worlds and interleaving: by need and by value every operand that yields its values is used through their diagonal (SourceLanguage.ExampleComposition.need_outcomes, value_outcomes_any), by name every operand without names through their product (name_outcomes), as is every operand whose copies yield with scopes, including operands that bind names (name_outcomes_scoped); every operand built from bags, returned data, failure, let, choice and writes by the closure laws is exact under all three (strategies_exact), yielding is also closed under calls whose equation alone matches (yields_call; with scopes when that equation's head is the call itself, scopedYields_call), the strategy laws hold in every program carrying the selector beside other definitions (strategies_exact_in), so an operand that calls another definition is exact under all three (shadeCall_outcomes), the scoped interface alone suffices for all three (strategies_scoped_in), and calls with one argument close with scopes (scopedYields_callArg), so an operand passing its bound name to another definition is exact under all three (twiceCall_outcomes), and an operand that reads a space yields no fixed values (read_not_yields) but is exact once predictions are indexed by the world, when no alternative writes what it reads (PositionSystems.WorldSystem.outcomes, RelyHandoff.compose; readTwin_outcomes, readProd_outcomes), and through the actual selector by need and by value it answers the diagonal of the rows and by name their product (value_read_outcomes, need_read_outcomes; Atlas.SelectorReadStrategies.name_read_outcomes, selector_read_strategies, selector_read_name_ne), while a write beside a read or a race for handles admits no world-indexed prediction (writeBeside_no_world, race_no_world), exact outcomes bind and add (let_outcomes_any, choice_outcomes_any), and a live revision is seen exactly as the strategy dictates (need_resume_before, need_resume_after, value_resume_after, name_resume_between); the required observer property is CommonObservation.agreeing"),
   (.erasableTypes, "the machine runs raw terms and typing is a separate judgment, so typing evidence cannot change a run; no annotated surface or its elaboration is on this index; the required property is RequiredProperties.ElaborationErases, which holds on the MeTTa surface of the constraint-multiset-rewriting development for certified programs of the by-value fragment (RequiredProperties.surface_erases)"),
   (.stratifiedReflection, "no reflective-level component; the required property is RequiredProperties.StagedMeaning (staged self-modification has it, unstaged does not)"),
   (.weakestCommitments, "a property of selection among candidates, not of one language definition")]

/-- **Every obligation is accounted for exactly once.** -/
theorem accounted : (allStated.map Stated.obligation ++ unfilled.map Prod.fst).Perm allObligations := by
  decide

/-- **The common domain of the obligations**: a language definition of the
declaration-based candidate together with its semantic interpretation record. -/
abbrev Joint (C : Cwf.{u, v, w, w'}) {Index : Type uIndex}
    (targets : Index → AdmissionObject.{uArtifact}) :=
  Σ language : Assembly, SharedJudgmentSemanticRequirements.Data.{u, v, w, w', uIndex, uArtifact, uEvidence}
    language C targets

section Specification

variable {C : Cwf.{u, v, w, w'}} {Index : Type uIndex} {targets : Index → AdmissionObject.{uArtifact}}

/-- The predicates of the stated obligations, read from the same index. -/
def statedHolds : Stated → Joint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets → Prop
  | .fragmentwiseAdequacy, joint => ∀ r, SharedJudgmentSemanticRequirements.holds r joint.2
  | .exactChecking, joint => ConversionQualified joint.1
  | .nativeBinding, joint =>
      ∀ {n m : Nat} (σ : Sub Tower.Head n m) {left right : Tower.Tm n},
        Conv joint.1.rules.headEq left right joint.1.rules.computation →
          Conv joint.1.rules.headEq (subst σ left) (subst σ right) joint.1.rules.computation
  | .dependentFamilies, joint =>
      SharedJudgmentSemanticRequirements.holds .families joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .piFormation joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .piIntroduction joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .piElimination joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .piBeta joint.2
  | .pureNotCeiling, joint => StrategyTyping.EffectfulTyped joint.1
  | .scopedIdentity, joint =>
      SharedJudgmentSemanticRequirements.holds .identityFormation joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .reflexivity joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .basedJ joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .basedBeta joint.2
  | .eta, joint =>
      ∀ {n : Nat} {Γ : Tower.Ctx n} {f A : Tower.Tm n} {B : Tower.Tm (n + 1)} {u : Tower.Head},
        TypedEquality.Typed joint.1.rules Γ (.pi A B) (.head u) → joint.1.rules.isUniverse u →
        TypedEquality.Typed joint.1.rules Γ f (.pi A B) →
        TypedEquality.Equal joint.1.rules Γ f (.lam (.app (rename wk f) (.var 0))) (.pi A B)
  | .qualifiedObservation, joint => ContextualViewsQualified joint.1
  | .cognitiveCenter, joint => MatchAdmission joint.1 ∧ MatchCoverage joint.1
  | .programmableStrategies, joint => StrategyTyping.StrategyTyped joint.1
  | .cleanHosting, joint => HOLReplayQualified joint.1
  | .openEnlargement, joint =>
      SharedJudgmentSemanticRequirements.holds .sortMeaning joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .codeTotal joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .codesDecode joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .cumulativeMeaning joint.2 ∧
      SharedJudgmentSemanticRequirements.holds .universeSubstitution joint.2

/-- The stated Atlas obligations as a specification on the one index. -/
def atlasSpecification :
    Specification (Joint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets) Stated :=
  ⟨statedHolds, allStated⟩

/-- **TRACE-004's qualification discharges the stated obligations at the same
index.** -/
theorem trace_qualification_discharges
    (contract : SharedJudgmentServiceRegistry.Contract.{uIndex, uArtifact, uEvidence} targets)
    (required : SharedJudgmentDeclarationInterpretation.Instance → Prop)
    (joint : Joint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets)
    (qualified : (SharedJudgmentSemanticRequirements.specification contract required).Satisfies joint.2) :
    atlasSpecification.Satisfies joint := by
  obtain ⟨fragment, semantics, _, _⟩ :=
    (SharedJudgmentSemanticRequirements.satisfies_iff contract required joint.2).mp qualified
  have part : ∀ r ∈ SharedJudgmentFragment.specification.required,
      SharedJudgmentFragment.specification.holds r joint.1 := fragment
  intro obligation _
  cases obligation with
  | fragmentwiseAdequacy => exact semantics
  | exactChecking => exact part .conversion (by decide)
  | nativeBinding =>
      intro n m σ left right conversion
      exact Conv.substitute σ conversion
  | dependentFamilies => exact ⟨semantics _, semantics _, semantics _, semantics _, semantics _⟩
  | pureNotCeiling => exact StrategyTyping.effectfulTyped joint.1 (part .declarations (by decide))
  | scopedIdentity => exact ⟨semantics _, semantics _, semantics _, semantics _⟩
  | eta => exact fun formed isUniverse typed => TypedEquality.eta_expansion formed isUniverse typed
  | qualifiedObservation => exact part .contextualViews (by decide)
  | cognitiveCenter => exact ⟨part .matchAdmission (by decide), part .matchCoverage (by decide)⟩
  | programmableStrategies =>
      exact StrategyTyping.strategyTyped joint.1 (part .declarations (by decide))
  | cleanHosting => exact part .holReplay (by decide)
  | openEnlargement => exact ⟨semantics _, semantics _, semantics _, semantics _, semantics _⟩

end Specification

/-! ## Strategy choice on the definition's own primitive calls -/

/-- The results of one primitive call of the definition's implementation, at a
fixed state and branch, with its emitted intents as events. -/
def callResults (language : Assembly) (n : Nat) (operation : ScopedComputation.NativeExamples.Operation)
    (input : Tower.Tm n) (state : Bool) (branch : BranchTrace) : Comp Nat (Tower.Tm n) :=
  ((language.execution n).primitive operation input state branch).map fun world =>
    (world.answer, world.intents)

/-- **Call-by-name, call-by-value and call-by-need agree for every client
exactly when the call is thunkable**: it returns one result and emits no
intents. -/
theorem call_strategy_free_iff (language : Assembly) (n : Nat) (operation : ScopedComputation.NativeExamples.Operation)
    (input : Tower.Tm n) (state : Bool) (branch : BranchTrace) {β : Type} :
    (∀ (use : Tower.Tm n → Comp Nat β) (before : List Nat) (k : Nat) (s s' : Strategy),
      ((run use before (callResults language n operation input state branch) s k : Comp Nat (List β)) :
          Multiset (List β × List Nat)) =
        (run use before (callResults language n operation input state branch) s' k : Comp Nat (List β))) ↔
      ∃ a, callResults language n operation input state branch = Comp.pure a :=
  strategies_agree_iff _

/-! ## The named language definition `common` -/

/-- **Seven obligations hold for the named language definition `common`**, from
its proved fragment qualification: exact checking, native binding, the pure
type theory not being the ceiling, qualified observation, the cognitive-language center,
programmable strategies and clean hosting.  The other four stated obligations
read its semantic record. -/
theorem common_obligations :
    ConversionQualified common ∧
      (∀ {n m : Nat} (σ : Sub Tower.Head n m) {left right : Tower.Tm n},
        Conv common.rules.headEq left right common.rules.computation →
          Conv common.rules.headEq (subst σ left) (subst σ right) common.rules.computation) ∧
      StrategyTyping.EffectfulTyped common ∧ ContextualViewsQualified common ∧
      (MatchAdmission common ∧ MatchCoverage common) ∧ StrategyTyping.StrategyTyped common ∧
      HOLReplayQualified common := by
  have part : ∀ r ∈ SharedJudgmentFragment.specification.required,
      SharedJudgmentFragment.specification.holds r common := common_qualified
  refine ⟨part .conversion (by decide),
    (by intro n m σ left right conversion; exact Conv.substitute σ conversion),
    StrategyTyping.effectfulTyped common common_declarations, part .contextualViews (by decide),
    ⟨part .matchAdmission (by decide), part .matchCoverage (by decide)⟩,
    StrategyTyping.strategyTyped common common_declarations, part .holReplay (by decide)⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointObligations
