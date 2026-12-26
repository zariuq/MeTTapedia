import Lake

open System Lake DSL

package Mettapedia where
  version := v!"0.1.0"

require "leanprover-community" / mathlib @ git "v4.36.0"

-- Editable local repos live in ../externals.
require TauCeti from "../externals/TauCeti"
require ordered_semigroups from "../externals/ordered_semigroups"

require Foundation from "../externals/Foundation"

-- Polynomial functors and lenses (Spivak–Niu Poly); its cslib dependency is ../externals/cslib.
require cslib from "../externals/cslib"
require PolyFun from "../externals/PolyFun"

require exchangeability from "../externals/exchangeability"

require provenance from "../externals/provenance"

require borel_det from "Mettapedia/SetTheory/BorelDeterminacy"

require catLogic from "Mettapedia/CategoricalLogic"

require Metatheory from "../externals/Metatheory"

/- LeaTTa is an optional realization and comparison target.  The ordinary
MeTTapedia profile neither resolves nor builds it; pass `-Kleatta` together
with the recorded package override to opt in. -/
def leattaIntegrationEnabled : Bool := (get_config? leatta).isSome

meta if leattaIntegrationEnabled then
  require MettaHyperonFull from "../externals/LeaTTa"

/- The transform engine's Lean specification (TCalcSpec), for proofs about the engine's step. It
lives in the sibling tcalc checkout. The ordinary MeTTapedia profile neither resolves nor builds
it; to opt in, reconfigure with `-Ktcalc` and the recorded package override:
`lake build -R -Ktcalc --packages=tcalc-packages.json TCalcIntegration`. -/
def tcalcIntegrationEnabled : Bool := (get_config? tcalc).isSome

meta if tcalcIntegrationEnabled then
  require tcalc_spec from "../../../tcalc/reference/lean"

/- Optional semantic set-model bridge (con-leche, Lean 4.36.0, zero dependencies).
The ordinary MeTTapedia profile neither resolves nor builds it; to opt in, pass
`-Kconleche --packages=conleche-packages.json ConLecheIntegration`. -/
def conlecheIntegrationEnabled : Bool := (get_config? conleche).isSome

meta if conlecheIntegrationEnabled then
  require «con-leche» from "../../../repos/con-leche"

require algorithms from "../algorithms"

require mettail_core from "../batteries/mettail-core"

require gf_core from "../batteries/gf-core"

require certifyingDatalog from "../externals/certifyingDatalog"

require «mm-lean4» from "../standalone/mm-lean4"

-- The declarative core and MeTTapedia's inductive extension share one model.
require lean4lean_model from "../lean4lean-model"

-- Standalone Knuth–Skilling external (canonical home; namespace `KnuthSkilling.*`).
-- Replaces the previously embedded copy at `Mettapedia/ProbabilityTheory/KnuthSkilling/`.
require «ks-foundations-of-inference-lean» from "../standalone/ks-foundations-of-inference"

-- OpenAI's flat law of the asymptotic spectrum of tensors: a selection of openai/math, ported to Lean 4.36.
require spectral_books from "../externals/spectral-books"

/-- Authored MeTTa sources consumed by compile-time program quotation.  Making
the directory an explicit text input prevents stale quoted constructor data
when a curriculum file changes without a Lean source edit. -/
input_dir primeMotivationSources where
  path := "../../MettaKernel/Curriculum/PrimeMotivation"
  text := true
  filter := .extension "metta"

@[default_target] lean_lib Mettapedia

/-- Qualification of the contextual Transform step and its scoped language instances. -/
lean_lib HigherOrderTransform where
  roots := #[
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseBeta,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferBatchControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferStepControls,
    `Mettapedia.Languages.Megalodon.ScopedTransformPremiseControls,
    `Mettapedia.Languages.Megalodon.ScopedTransformTermBinders,
    `Mettapedia.Logic.TierZero.Adequacy.HOLScopedTransformRules,
    `Mettapedia.Languages.MeTTa.PeTTa.ScopedBindingReturnControls,
    `Mettapedia.Languages.MeTTa.HE.ScopedUnifyPremiseControls,
    `Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImportControls,
    `Mettapedia.Languages.MeTTa.SpaceTheory.ReachedScopedRules,
    `Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReplay,
    `Mettapedia.Languages.MeTTa.SpaceTheory.ReachedTypedCalls]

/-- Maintained logic-programming theory and executable graph-runtime modules. -/
lean_lib LogicProgrammingTheory where
  roots := #[`Mettapedia.Logic.LP, `Mettapedia.Logic.Prolog]
  globs := #[Glob.one `Mettapedia.Logic.LP, Glob.one `Mettapedia.Logic.Prolog,
    Glob.submodules `Mettapedia.Logic.LP,
    Glob.submodules `Mettapedia.Logic.Prolog]

/-- The versioned PeTTa model, its independent specifications and local proofs. -/
lean_lib PLeaTTaTheory where
  roots := #[`Mettapedia.Languages.MeTTa.PLeaTTa]
  globs := #[Glob.one `Mettapedia.Languages.MeTTa.PLeaTTa,
    Glob.submodules `Mettapedia.Languages.MeTTa.PLeaTTa]

/-- Generic predicate contracts and their runtime call-protocol instance. -/
lean_lib RuntimeTypingTheory where
  roots := #[`Mettapedia.Logic.ConstraintTypes.Audit,
    `Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping.Audit]
  globs := #[Glob.one `Mettapedia.Logic.ConstraintTypes,
    Glob.submodules `Mettapedia.Logic.ConstraintTypes,
    Glob.one `Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping,
    Glob.submodules `Mettapedia.Languages.MeTTa.PeTTa.RuntimeTyping]

/-- The standalone attention-budget models use this package's existing cache. -/
lean_lib AttentionEconomyTheory where
  srcDir := "../pettaclaw"
  roots := #[`StiMass, `StiFloor, `StiFloorDecay]

/-- Generic coloring curriculum and compositional algebra in the companion source tree. -/
lean_lib FourColorCore where
  srcDir := "../fourcolor"
  roots := #[`FourColor, `FourColor.IntegrationCore]

/- The exact maintained roots of the compositional abstract-machine
qualification. This target is deliberately narrower than the aggregate library
and does not pull optional implementation studies into the AM proof boundary. -/
lean_lib AbstractMachines where
  roots := #[
    `Mettapedia.GSLT.Distinction.SpanTransportControls,
    `Mettapedia.Machines.ProductiveCoreAdapters,
    `Mettapedia.Machines.OccurrenceMachine,
    `Mettapedia.Machines.RefocusingControls,
    `Mettapedia.Machines.CategoricalAbstractMachineControls,
    `Mettapedia.Languages.C11.FixedCoreControls,
    `Mettapedia.Languages.C11.CestaFixedCoreControls,
    `Mettapedia.Languages.C11.StatementMachineRefinementControls,
    `Mettapedia.Languages.C11.FixedCoreServiceControls,
    `Mettapedia.Languages.MeTTa.HE.RecursiveControls,
    `Mettapedia.Languages.MeTTa.HE.FirstSuccessScopedAdequacy,
    `Mettapedia.Languages.MeTTa.HE.FirstSuccessScopedRecursiveAdequacy,
    `Mettapedia.Languages.MeTTa.HE.RecursiveService,
    `Mettapedia.Languages.MeTTa.PeTTa.Resumption,
    `Mettapedia.Languages.MeTTa.PeTTa.EagerDFSStreaming,
    `Mettapedia.Languages.MeTTa.PeTTa.CettaOperationAdmission,
    `Mettapedia.Languages.MeTTa.PeTTa.ReadAfterRender,
    `Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance,
    `Mettapedia.Languages.MeTTa.HE.TypeGrounding.SimpleAgreement,
    `Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslateOperationalBridge,
    `Mettapedia.Languages.MeTTa.Translation.HEPeTTaOpenRecursive,
    `Mettapedia.Languages.MeTTa.Translation.HEPeTTaTranslate,
    `Mettapedia.GSLT.LanguageDef.ModuleAlgebra.OrderedRealizations]

/-- Validation (checkers of external traces, receipts and certificates, with their soundness) and
format tools (readers, serializers, wire and trace codecs): the two homes that theory never imports.
Every module under `Mettapedia.Validation` and `Mettapedia.Tools.Formats` belongs here, so none of
them is reachable only through an executable. The search for proofs by cases
(`Mettapedia.Tools.ProofsByCases`) belongs here too: it finds proofs that are stored, and theory
does not import it. Not a default target: build it by name. -/
lean_lib ValidationAndFormats where
  roots := #[]
  globs := #[Glob.submodules `Mettapedia.Validation, Glob.submodules `Mettapedia.Tools.Formats,
    Glob.submodules `Mettapedia.Tools.ProofsByCases]

/-- Layers of the transform calculus kept by the cleanup, built here until they are consolidated
into `Mettapedia.TransformCalculus`: the dependent frame action and its unifier
(`ContextualDependent*`), unification with universe levels, native types and typing after the match,
extensional equality and programs on the dependent step, proof-relevant runs, lemmas of the
source language on binder-core runs and contextual indexing, the logic over the step (modalities,
adequacy, distinctions, prices, numbers, inductive types), and languages as strategies over the
step's runs with HE's machine placed on the step. Not a default target: build it by name. -/
lean_lib TransformCalculusLayers where
  roots := #[
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Distinctions.Certificates.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Distinctions.Certificates.Compact.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.InductiveTypes.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Numbers.Decision,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Numbers.Dialects,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Numbers.Observed,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Numbers.Remainder,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Numbers.Variants,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Prices.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.Prices.Regions.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.ProgramFreeBisimilarity.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.WhenTypesApply.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentAcceptance3ControlsHeads,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentCheckingBudgetControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentCheckingReplayControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentClassificationReadsPattern,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentClassificationReadsSpinesControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentConversionBudgetControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentConversionReplay,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentDecisiveFragmentPruneControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentDecisiveLocalsControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentDispatchControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentElimControlsRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentEliminationsControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentEtaControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentEtaDepthBaseControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentEtaDepthBaseControlsProjections,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentEtaDepthBaseControlsRefutes,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentFibreConservativityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentFragmentReplay,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentGeneralPatternRigidRefutationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentHeadViewControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentInPlaceClosureControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentIntersectionRecoveryControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentMillerClosureReorderRefutes,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentNormalCheckingControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentNormalizedPruningControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentPatternArityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentPatternFiringUnary,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentPatternSolverExchangeControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentPermutationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentRenamingRecognition,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentScopeControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentScopedDispatchControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSigmaExpansionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesCumulativeFixedRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesLeastRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesNarrowExact,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesNarrowPosition,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesOccursRebound,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesOccursRepaired,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesPairsPrincipal,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesPairsRefuted,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesPairsSortRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesPairsWithinRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesRetypedRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSweepWitnessesSortRun,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentUniversal,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.EqualityOnTheStep.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Definitions.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.DirectedAnswers.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Eventually.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Syntax.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Vectors.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProgrammingOnTheStep.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProgrammingOnTheStep.IndexedFamilies.AcceptanceOnTheRepairedStep,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProgrammingOnTheStep.IndexedFamilies.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.All,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.NormalEvaluatorStore,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.NormalFrameTransport,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.QueryProjection,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.TerminalAnswers,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.Overview,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreGradeControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreHelperZonedControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreNeutralControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCorePreparedControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreReadingControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreWeightControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreWeightHarris,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreWeightInterchangeControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreWeightSeparatedControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.KnowledgeTensorCoreWeightTransfer,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamedSpacesControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamedSpacesReachDeputy,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SchematicReachControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SchematicReachPublication,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SchematicReachTemplatePublication,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AdmissionFactoredBoolean,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.CrossingControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.EquationRecheckControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FiniteScopeControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrderAliasBoundaryControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrderAskLocalityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrderJointConservativityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrderLicence,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FixedMatchingControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardCutAbsenceControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardCutBoundaryControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardCutSharedReadControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InstanceLiftingControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LambdaComparisonControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LinearConnectionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LinearHornAdequacyControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsBridges,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsCall,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsDatalog,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ObservationCoverageReversalControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.OrderedPredicateQueryAdmissionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQueryBatchControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQueryCompositionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQueryControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQueryMM2,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQuerySourceControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PrincipalCompositionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProjectedAnswerSets,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofUseControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.QuotedLambdaControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReadCompatibleResourceControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReadCompatibleResourceProjection,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReadPortPushoutControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReadinessPersistenceControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RegionQueryBridge,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RegionTakes,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ResolvedBindingAuthorityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ResourceObservationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ResourceProcessControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RhoContinuationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleTraversal,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SchemaPublicationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ScopePullbackControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StratifiedQueryCollectionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SymbolicPredicateTable,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.TellDependentGuards,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.TensorSequentControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationEnumerationProgress,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnorderedActivationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnorderedConnectionControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.CompletedOutputOrder,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DataRequestFootprint,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ExactInteractionExecution,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceAuthorityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceBindingAuthorityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferencePathFunctorControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceScopedNativePathControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceSelectedApplicationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceTraceNaturalityControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InteractionFormationControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LocatedRequestLifting,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MatchingReceiptSelection,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PersistentInferenceCategoryProductControls,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RequestOccurrenceLifting,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RequiredLocation,
    `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SchemaSchedules]

/- The modules that import the transform engine's Lean specification (TCalcSpec): built only
under `-Ktcalc`, so that the ordinary profile never sees them. -/
meta if tcalcIntegrationEnabled then
@[default_target] lean_lib TCalcIntegration where
  roots := #[`Mettapedia.GSLT.Compilation.Hosting.EngineStep.Theories]
  globs := #[Glob.submodules `Mettapedia.GSLT.Compilation.Hosting.EngineStep,
    Glob.submodules `Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification]

/- Modules bridging Lean4Lean's typed core, and the typed Lean specification through it and
directly, into con-leche's set model: built only under `-Kconleche`, so the ordinary profile
never sees them. -/
meta if conlecheIntegrationEnabled then
@[default_target] lean_lib ConLecheIntegration where
  roots := #[
    `Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness,
    `Mettapedia.Languages.Lean.ConLecheModel.ZFSetInstance,
    `Mettapedia.Languages.Lean.ConLecheModel.TypedSpecSoundness,
    `Mettapedia.Languages.Lean.ConLecheModel.SourceSoundness,
    `Mettapedia.Languages.Lean.ConLecheModel.TraceProducts,
    `Mettapedia.Languages.Lean.ConLecheModel.Upstream.SpecTransferControls,
    `Mettapedia.Languages.Lean.ConLecheModel.EnvironmentViewsControls,
    `Mettapedia.Languages.Lean.ConLecheModel.EqKernelControls,
    `Mettapedia.Languages.Lean.ConLecheModel.SpecSemanticsControls,
    `Mettapedia.Languages.Lean.ConLecheModel.SpecBlocksControls,
    `Mettapedia.Validation.Lean.ConLechePreludeGate]

/- The `Init.Prelude` gate of `ConLechePreludeGate`, compiled: with or without the extensions,
every group's verdict and time (`ConLechePreludeGateMain`). -/
meta if conlecheIntegrationEnabled then
lean_exe conLechePreludeGate where
  root := `Mettapedia.Validation.Lean.ConLechePreludeGateMain

/- Maximal roots of the modules whose declared semantics or executable
comparison depends on LeaTTa.  Their local imports are built recursively. -/
meta if leattaIntegrationEnabled then
@[default_target] lean_lib LeaTTaIntegration where
  roots := #[
    `Mettapedia.GSLT.LanguageDef.DeterministicEquations.MeTTaArgumentExecution,
    `Mettapedia.GSLT.LanguageDef.DeterministicEquations.MeTTaBindingExecutionBoundary,
    `Mettapedia.GSLT.LanguageDef.DeterministicEquations.MeTTaFresheningCorrespondence,
    `Mettapedia.GSLT.LanguageDef.DeterministicEquations.MeTTaPatternExecution,
    `Mettapedia.GSLT.LanguageDef.DeterministicEquations.MeTTaProgramEnvironment,
    `Mettapedia.GSLT.LanguageDef.LFCheckerSim,
    `Mettapedia.GSLT.LanguageDef.LFEngineProbe,
    `Mettapedia.GSLT.LanguageDef.LFEngineReduce,
    `Mettapedia.GSLT.LanguageDef.MIEvalEncoding,
    `Mettapedia.GSLT.LanguageDef.MIEvalHostingEmitter,
    `Mettapedia.GSLT.LanguageDef.MIEvalHostingRevEmitter,
    `Mettapedia.GSLT.ReproducibleBuild.LeaTTaReplayInstance,
    `Mettapedia.Languages.MM0.Presentation.ScopedServiceCorrespondence,
    `Mettapedia.Languages.MeTTa.Experimental.TwoSortPiSigmaId.Adapters.LeaTTaDIndGEvaluator,
    `Mettapedia.Languages.MeTTa.HE.CanonicalEquationBridge,
    `Mettapedia.Languages.MeTTa.HE.EquationScopeControls,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaApplicationTypeCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaArgumentTypeSelectionCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaBranchFresheningDiagnosticCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaCollapseBindingCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaConcreteConformance,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaContextSpaceCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaEvaluatorBindingPayloadCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaEvaluatorServiceAwareConformance,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaExpectedApplicationBindingRetentionCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaExpectedApplicationErrorChronologyCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaExpectedBindingConflictCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaExpectedBindingThreadingCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaExpectedReturnSelectionCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaFuelObservability,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaGetTypeArityCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaGroundTypeCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaMalformedArrowCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaMettaBoundaryCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaMultipleActualTypeCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaMultipleSignatureCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaOperatorHeadCastConformance,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaOperatorHeadEvaluationCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaOperatorHeadFreshnessCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaSignatureExpectedCaptureCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaStateFreeConfigurationConformance,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaStateValueRefinement,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaTypeInferenceScopeCounterexample,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaTypePresentationMatchConformance,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaTypeRefinement,
    `Mettapedia.Languages.MeTTa.HE.LeaTTaTypeVariableEscapeCounterexample,
    `Mettapedia.Languages.MeTTa.HE.MatchAllChildNil,
    `Mettapedia.Languages.MeTTa.HE.NativeBindingsDataControls,
    `Mettapedia.Languages.MeTTa.HE.SpaceAlgebraLeaTTa,
    `Mettapedia.Languages.MeTTa.HE.StateComponentAlgebra,
    `Mettapedia.Languages.MeTTa.HE.UnificationCompleteness,
    `Mettapedia.Languages.MeTTa.LeaTTa]

-- Only this module quotes the curriculum files. Its importers inherit the
-- dependency through the normal module graph, without invalidating unrelated
-- libraries when an authored curriculum file changes.
lean_lib PrimeMotivationQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PrimeCandidates.Native.CandidateMotivationProgramPackages]
  needs := #[`@/primeMotivationSources]

input_dir holLightMeTTaSources where
  path := "../../metta/hol_light"
  text := true
  filter := .extension "metta"

lean_lib HOLLightMeTTaQuotation where
  roots := #[`Mettapedia.Languages.HOLLight.MeTTa.Program]
  needs := #[`@/holLightMeTTaSources]

input_file pettaBoundCallsSource where
  path := "../../metta/fixtures/petta_bound_calls.metta"
  text := false

lean_lib PeTTaBoundCallQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.BoundCallControls]
  needs := #[`@/pettaBoundCallsSource]

-- File quotations must invalidate when their authored data changes. Each
-- quotation root owns only its direct inputs; importers inherit that dependency.
input_file plainBnfDiscoverySource where
  path := "../../metta/cetta/langdef/bnf/plain_bnf_graph_discovery_v1.metta"
  text := false

input_file plainBnfIndexSource where
  path := "../../metta/cetta/langdef/bnf/plain_bnf_graph_index_v1.metta"
  text := false

input_file plainBnfAnalysisSource where
  path := "../../metta/cetta/langdef/bnf/plain_bnf_graph_analysis_v1.metta"
  text := false

input_file plainBnfAdmissionSource where
  path := "../../metta/cetta/langdef/bnf/plain_bnf_semantic_admission_v1.metta"
  text := false

input_file plainBnfIntegerProviderSource where
  path := "../../metta/cetta/experiments/gslt2parse_foundation/presentations/shared/cetta_petta_ground_integer_relations_v1.metta"
  text := false

input_file plainBnfComponentsSource where
  path := "../../metta/cetta/tests/langdef/bnf/generated/plain_bnf_components_v1.metta"
  text := false

input_file plainBnfTypedDiscoverySource where
  path := "../../metta/cetta/tests/langdef/bnf/generated/plain_bnf_typed_discovery_v1.metta"
  text := false

input_file plainBnfGrammarSource where
  path := "../../metta/cetta/langdef/bnf/plain_bnf_grammar_v1.metta"
  text := false

lean_lib PlainBnfCollectorQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfCollectorSourceExecution]
  needs := #[`@/plainBnfDiscoverySource]

lean_lib PlainBnfCollectorAdmissionQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfCollectorSourceAdmission]
  needs := #[`@/plainBnfDiscoverySource, `@/plainBnfIndexSource]

lean_lib PlainBnfReferenceQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfReferenceSourceAdmission]
  needs := #[`@/plainBnfAnalysisSource]

lean_lib PlainBnfScalarOrderQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfScalarOrderSource]
  needs := #[`@/plainBnfAdmissionSource, `@/plainBnfIntegerProviderSource]

lean_lib PlainBnfGeneratedQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfGeneratedPeTTaSyntax]
  needs := #[`@/plainBnfComponentsSource]

lean_lib PlainBnfGeneratedScalarOrderQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfGeneratedScalarOrderSyntax]
  needs := #[`@/plainBnfTypedDiscoverySource]

lean_lib PlainBnfInputQuotation where
  roots := #[`Mettapedia.GSLT.Parsing.PlainBnfInputCarrier]
  needs := #[`@/plainBnfGrammarSource]

-- The GSLT execution library lives beside these proofs in `metta/gslt/lib`.
-- Every quoted file is an input of the module that quotes it.
input_file gsltMatchAutomataSource where
  path := "../../metta/gslt/lib/gslt_match_automata.metta"
  text := false

lean_lib GSLTMatchAutomataQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.MatchAutomataProgram]
  needs := #[`@/gsltMatchAutomataSource]

input_file gsltRuleExecutionSource where
  path := "../../metta/gslt/lib/gslt_rule_execution.metta"
  text := false

input_file gsltPremiseOperationsSource where
  path := "../../metta/gslt/lib/gslt_premise_operations.metta"
  text := false

input_file gsltScopedExecutionSource where
  path := "../../metta/gslt/lib/gslt_scoped_execution.metta"
  text := false

input_file gsltCollectionSelectionSource where
  path := "../../metta/gslt/lib/gslt_collection_selection.metta"
  text := false

input_file gsltCollectionMachineSource where
  path := "../../metta/gslt/lib/gslt_collection_machine.metta"
  text := false

input_file gsltCollectionLoggedSearchSource where
  path := "../../metta/gslt/lib/gslt_collection_logged_search.metta"
  text := false

input_file gsltCollectionBackendSource where
  path := "../../metta/gslt/lib/gslt_collection_backend.metta"
  text := false

input_file gsltCollectionContextsSource where
  path := "../../metta/gslt/lib/gslt_collection_contexts.metta"
  text := false

input_file gsltRecursiveCollectionSource where
  path := "../../metta/gslt/lib/gslt_recursive_collection.metta"
  text := false

input_file gsltCollectionPresentationSource where
  path := "../../metta/gslt/lib/gslt_collection_presentation.metta"
  text := false

input_file gsltCollectionHandoffSource where
  path := "../../metta/gslt/lib/gslt_collection_handoff.metta"
  text := false

input_file gsltCollectionContinuationSource where
  path := "../../metta/gslt/lib/gslt_collection_continuation.metta"
  text := false

input_file gsltCollectionOccurrencesSource where
  path := "../../metta/gslt/lib/gslt_collection_occurrences.metta"
  text := false

input_file gsltCollectionInstallSource where
  path := "../../metta/gslt/lib/gslt_collection_install.metta"
  text := false

input_file gsltCollectionMatchLanesSource where
  path := "../../metta/gslt/lib/gslt_collection_match_lanes.metta"
  text := false

input_file gsltCollectionCollectorSource where
  path := "../../metta/gslt/lib/gslt_collection_collector.metta"
  text := false

input_file gsltCollectionOccurrenceMachineSource where
  path := "../../metta/gslt/lib/gslt_collection_occurrence_machine.metta"
  text := false

input_file gsltCollectionOccurrenceDiscoverySource where
  path := "../../metta/gslt/lib/gslt_collection_occurrence_discovery.metta"
  text := false

input_file gsltCollectionOccurrenceSearchSource where
  path := "../../metta/gslt/lib/gslt_collection_occurrence_search.metta"
  text := false

lean_lib GSLTRuleExecutionQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram]
  needs := #[
    `@/gsltRuleExecutionSource,
    `@/gsltPremiseOperationsSource,
    `@/gsltScopedExecutionSource,
    `@/gsltTypedSitesSource,
    `@/gsltDescentExecutionSource,
    `@/gsltCompleteSource,
    `@/gsltCollectionLawsSource,
    `@/gsltCanonicalSource,
    `@/gsltCollectionSelectionSource,
    `@/gsltCollectionMachineSource,
    `@/gsltCollectionLoggedSearchSource,
    `@/gsltCollectionBackendSource,
    `@/gsltCollectionContextsSource,
    `@/gsltRecursiveCollectionSource,
    `@/gsltCollectionPresentationSource,
    `@/gsltCollectionHandoffSource,
    `@/gsltCollectionContinuationSource,
    `@/gsltCollectionOccurrencesSource,
    `@/gsltCollectionInstallSource,
    `@/gsltCollectionMatchLanesSource,
    `@/gsltCollectionCollectorSource,
    `@/gsltCollectionOccurrenceMachineSource,
    `@/gsltCollectionOccurrenceDiscoverySource,
    `@/gsltCollectionOccurrenceSearchSource,
    `@/gsltRunnerSource]

input_file gsltMatchNormalizedSource where
  path := "../../metta/gslt/lib/gslt_match_normalized.metta"
  text := false

lean_lib GSLTMatchNormalizedQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.MatchAutomataNormalizedExecution]
  needs := #[`@/gsltMatchNormalizedSource]

input_file gsltEquationExecutionSource where
  path := "../../metta/gslt/lib/gslt_equation_execution.metta"
  text := false

lean_lib GSLTEquationExecutionQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.EquationExecutionProgram]
  needs := #[`@/gsltEquationExecutionSource]

input_file gsltEquationContextsSource where
  path := "../../metta/gslt/lib/gslt_equation_contexts.metta"
  text := false

lean_lib GSLTEquationContextsQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.EquationContextExecutionProgram]
  needs := #[`@/gsltEquationContextsSource]

input_file gsltModuleSource where
  path := "../../metta/gslt/lib/gslt_module.metta"
  text := false

input_file gsltSouffleDatalogSyntaxSource where
  path := "../../metta/gslt/module/gold/SouffleDatalog/Syntax.module"
  text := false

input_file gsltDatalogIRSource where
  path := "../../metta/gslt/module/DatalogIR.module"
  text := false

lean_lib GSLTDatalogIRQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR]
  needs := #[`@/gsltDatalogIRSource]

input_file gsltDatalogIRLookupSource where
  path := "../../metta/gslt/module/DatalogIRLookup.module"
  text := false

lean_lib GSLTDatalogIRLookupQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRLookup]
  needs := #[`@/gsltDatalogIRSource, `@/gsltDatalogIRLookupSource]

input_file gsltDatalogIRJoinSource where
  path := "../../metta/gslt/module/DatalogIRJoin.module"
  text := false

lean_lib GSLTDatalogIRJoinQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRJoin]
  needs := #[`@/gsltDatalogIRSource, `@/gsltDatalogIRLookupSource, `@/gsltDatalogIRJoinSource]

input_file gsltDatalogIRQuerySource where
  path := "../../metta/gslt/module/DatalogIRQuery.module"
  text := false

lean_lib GSLTDatalogIRQueryQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRQuery]
  needs := #[`@/gsltDatalogIRSource, `@/gsltDatalogIRQuerySource]

input_file gsltSnapshotClosureSource where
  path := "../../metta/gslt/lib/gslt_snapshot_closure.metta"
  text := false

lean_lib GSLTSnapshotClosureQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureExecution]
  needs := #[`@/gsltSnapshotClosureSource]

input_file gsltSouffleDatalogCoreSource where
  path := "../../metta/gslt/module/gold/SouffleDatalog/Core.module"
  text := false

input_file gsltSouffleDatalogKernelSource where
  path := "../../metta/gslt/module/gold/SouffleDatalog/GroundKernel.module"
  text := false

input_file gsltSouffleDatalogLanguageSource where
  path := "../../metta/gslt/module/gold/SouffleDatalog/Language.module"
  text := false

input_file gsltSouffleDatalogScalarSource where
  path := "../../metta/gslt/module/gold/SouffleDatalog/ScalarRealization.module"
  text := false

input_file gsltSouffleDatalogProjectionSource where
  path := "../../metta/gslt/module/gold/SouffleDatalog/ProgramProjection.module"
  text := false

lean_lib GSLTSouffleDatalogQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog]
  needs := #[`@/gsltSouffleDatalogSyntaxSource, `@/gsltSouffleDatalogCoreSource,
    `@/gsltSouffleDatalogKernelSource, `@/gsltSouffleDatalogLanguageSource]

input_file gsltGoldSourceLexical where
  path := "../../metta/gslt/module/gold/SourceLexical.module"
  text := false

input_file gsltOCamlSyntaxSource where
  path := "../../metta/gslt/module/gold/OCaml/Syntax.module"
  text := false

input_file gsltMaudeSyntaxSource where
  path := "../../metta/gslt/module/gold/Maude/Syntax.module"
  text := false

input_file gsltErlangSyntaxSource where
  path := "../../metta/gslt/module/gold/Erlang/Syntax.module"
  text := false

lean_lib GSLTGoldCoreSyntaxQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.GoldCoreSyntax]
  needs := #[`@/gsltGoldSourceLexical, `@/gsltOCamlSyntaxSource,
    `@/gsltMaudeSyntaxSource, `@/gsltErlangSyntaxSource]

input_file gsltOCamlIRSource where
  path := "../../metta/gslt/module/OCamlIR.module"
  text := false

input_file gsltOCamlMachineSource where
  path := "../../metta/gslt/module/OCamlMachine.module"
  text := false

lean_lib GSLTOCamlMachineQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlMachine]
  needs := #[`@/gsltOCamlIRSource, `@/gsltOCamlMachineSource, `@/gsltRadix16ModuleSource]

input_file gsltErlangDataSource where
  path := "../../metta/gslt/module/ErlangData.module"
  text := false

input_file gsltErlangMailboxSource where
  path := "../../metta/gslt/module/ErlangMailbox.module"
  text := false

lean_lib GSLTErlangMailboxQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangMailbox]
  needs := #[`@/gsltErlangDataSource, `@/gsltErlangMailboxSource, `@/gsltRadix16ModuleSource]

input_file gsltErlangReceiveTimeoutSource where
  path := "../../metta/gslt/module/ErlangReceiveTimeout.module"
  text := false

lean_lib GSLTErlangReceiveTimeoutQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout,
    `Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeoutControls,
    `Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeoutExecution]
  needs := #[`@/gsltErlangReceiveTimeoutSource, `@/gsltErlangDataSource,
    `@/gsltErlangMailboxSource, `@/gsltRadix16ModuleSource]

input_file gsltRadix16ModuleSource where
  path := "../../metta/gslt/module/Radix16.module"
  text := false

lean_lib GSLTRadix16Quotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16,
    `Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Scalar]
  needs := #[`@/gsltRadix16ModuleSource]

input_file gsltCHRIRSource where
  path := "../../metta/gslt/module/CHRIR.module"
  text := false

input_file gsltCHRProgramSource where
  path := "../../metta/gslt/module/CHRProgram.module"
  text := false

input_file gsltCHRKernelSource where
  path := "../../metta/gslt/module/CHRGroundKernel.module"
  text := false

input_file gsltCHRMatchSource where
  path := "../../metta/gslt/module/CHRMatch.module"
  text := false

lean_lib GSLTCHRProgramQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.CHRProgram]
  needs := #[`@/gsltCHRIRSource, `@/gsltCHRProgramSource]

lean_lib GSLTCHRKernelQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.CHRGroundKernel]
  needs := #[`@/gsltCHRIRSource, `@/gsltCHRKernelSource]

lean_lib GSLTCHRMatchQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.CHRRuleCompilation]
  needs := #[`@/gsltCHRIRSource, `@/gsltCHRProgramSource, `@/gsltCHRMatchSource, `@/gsltRadix16ModuleSource]

input_file gsltIntegerSource where
  path := "../../metta/gslt/lib/gslt_integer.metta"
  text := false

input_file gsltCHRControllerSource where
  path := "../../metta/gslt/lib/gslt_chr.metta"
  text := false

lean_lib GSLTCHRControllerQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CHRControllerSource]
  needs := #[`@/gsltIntegerSource, `@/gsltCHRControllerSource]

lean_lib GSLTSouffleDatalogScalarQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogScalars]
  needs := #[`@/gsltSouffleDatalogScalarSource, `@/gsltRadix16ModuleSource]

lean_lib GSLTSouffleDatalogProjectionQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogProgramProjection]
  needs := #[`@/gsltSouffleDatalogProjectionSource]

lean_lib GSLTModuleQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ModuleAssemblyExecution]
  needs := #[`@/gsltModuleSource]

input_file gsltTypedSitesSource where
  path := "../../metta/gslt/lib/gslt_typed_sites.metta"
  text := false

lean_lib GSLTTypedSitesQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralTypedSiteExecution.Program]
  needs := #[`@/gsltTypedSitesSource]

input_file gsltRuleReadoutCacheSource where
  path := "../../metta/gslt/lib/gslt_rule_readout_cache.metta"
  text := false

lean_lib GSLTRuleReadoutCacheQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralRuleReadoutCache]
  needs := #[`@/gsltRuleReadoutCacheSource]

input_file gsltExecutionDriverSource where
  path := "../../metta/gslt/lib/gslt_execution_driver.metta"
  text := false

lean_lib GSLTExecutionDriverQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralRuleDriverExecution.Program]
  needs := #[`@/gsltExecutionDriverSource]

input_file gsltProgramDriverSource where
  path := "../../metta/gslt/lib/gslt_program_driver.metta"
  text := false

lean_lib GSLTProgramDriverQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralProgramDriverExecution]
  needs := #[`@/gsltProgramDriverSource]

input_file gsltProgramResumptionSource where
  path := "../../metta/gslt/lib/gslt_program_resumption.metta"
  text := false

lean_lib GSLTProgramResumptionQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralProgramResumptionExecution]
  needs := #[`@/gsltProgramResumptionSource]

input_file gsltRhoLexCanonicalSource where
  path := "../../metta/gslt/lib/gslt_rho_lex_canonical.metta"
  text := false

lean_lib GSLTRhoLexCanonicalQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RhoLexCanonicalExecution]
  needs := #[`@/gsltRhoLexCanonicalSource]

input_file gsltRhoRunnerSource where
  path := "../../metta/gslt/lib/gslt_rho_runner.metta"
  text := false

lean_lib GSLTRhoRunnerQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RhoRunnerExecution]
  needs := #[`@/gsltRhoRunnerSource]

input_file gsltLiveRunnerSource where
  path := "../../metta/gslt/lib/gslt_live_runner.metta"
  text := false

lean_lib GSLTLiveRunnerQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.GeneralLiveRunnerExecution]
  needs := #[`@/gsltLiveRunnerSource]

input_file gsltDescentExecutionSource where
  path := "../../metta/gslt/lib/gslt_descent_execution.metta"
  text := false

input_file gsltCompleteSource where
  path := "../../metta/gslt/lib/gslt_complete.metta"
  text := false

lean_lib GSLTCompleteQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.Source]
  needs := #[`@/gsltDescentExecutionSource, `@/gsltCompleteSource]

input_file gsltCollectionLawsSource where
  path := "../../metta/gslt/lib/gslt_collection_laws.metta"
  text := false

input_file gsltCanonicalSource where
  path := "../../metta/gslt/lib/gslt_canonical.metta"
  text := false

input_file gsltInductiveAppendSource where
  path := "../../metta/gslt/lib/gslt_inductive_append.metta"
  text := false

input_file gsltIndexedNatVecAppendModule where
  path := "../../metta/gslt/module/IndexedNatVecAppend.module"
  text := false

lean_lib GSLTIndexedAppendSourceQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.IndexedInductiveAppendSource]
  needs := #[`@/gsltIndexedNatVecAppendModule]

input_file gsltIndexedVectorTreeModule where
  path := "../../metta/gslt/module/IndexedVectorTreeFold.module"
  text := false

lean_lib GSLTIndexedVectorTreeQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeElaboration]
  needs := #[`@/gsltIndexedVectorTreeModule]

input_file gsltIndexedSearchTreeModule where
  path := "../../metta/gslt/module/IndexedSearchTreeFold.module"
  text := false

lean_lib GSLTIndexedSearchTreeQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.PositiveInductiveSearchTreeElaboration]
  needs := #[`@/gsltIndexedSearchTreeModule]

lean_lib GSLTInductiveAppendQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.IndexedInductiveAppend,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.IndexedInductiveAppendControls]
  needs := #[`@/gsltInductiveAppendSource]

input_file stableTopKSource where
  path := "../../metta/math/stable_top_k.metta"
  text := false

lean_lib StableTopKQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.StableTopK]
  needs := #[`@/stableTopKSource]

input_file gsltRunnerSource where
  path := "../../metta/gslt/lib/gslt_runner.metta"
  text := false

lean_lib GSLTLawsQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.LawsSource]
  needs := #[`@/gsltCollectionLawsSource]

lean_lib GSLTCanonicalQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.CanonicalSource]
  needs := #[`@/gsltCanonicalSource]

lean_lib GSLTRunnerQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.RunnerSource]
  needs := #[`@/gsltRunnerSource]

input_file gsltRhoNativeQueriesSource where
  path := "../../metta/gslt/lib/gslt_rho_native_queries.metta"
  text := false

lean_lib GSLTRhoNativeQueriesQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.RhoRuntimeSource]
  needs := #[`@/gsltRhoNativeQueriesSource]

input_file gsltNativeSpatialSource where
  path := "../../metta/gslt/lib/gslt_native_spatial.metta"
  text := false

lean_lib GSLTNativeSpatialQuotation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.SpatialSource]
  needs := #[`@/gsltNativeSpatialSource]

input_file gsltInductiveObservationsSource where
  path := "../../metta/gslt/lib/gslt_inductive_observations.metta"
  text := false

lean_lib GSLTInductiveAppendObservation where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.IndexedAppend,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.IndexedAppendControls,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.IndexedAppendExecutionControls]
  needs := #[`@/gsltInductiveAppendSource, `@/gsltNativeSpatialSource,
    `@/gsltIndexedNatVecAppendModule, `@/gsltInductiveObservationsSource]

lean_lib GSLTInductiveAppendPolicy where
  roots := #[`Mettapedia.Languages.MeTTa.PeTTa.Bridges.IndexedInductiveAppendPolicy]
  needs := #[`@/gsltInductiveAppendSource, `@/gsltIndexedNatVecAppendModule]

input_file gsltNativeNaturalCounterModule where
  path := "../../metta/gslt/module/NativeNaturalCounter.module"
  text := false

input_file gsltNativeFixedPointsSource where
  path := "../../metta/gslt/lib/gslt_native_fixed_points.metta"
  text := false

lean_lib GSLTInductiveM1Qualification where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode,
    `Mettapedia.GSLT.LanguageDef.IndexedInductiveAppendSelectedTypingControls,
    `Mettapedia.Languages.MeTTa.PeTTa.ReadAfterRender,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.IndexedInductiveAppendControls,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.IndexedInductiveAppendPolicy,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.IndexedInductiveAppendAnnotated,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.IndexedAppendControls,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.IndexedAppendExecutionControls,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.FiniteMuCalculusSource,
    `Mettapedia.Languages.MeTTa.PeTTa.Bridges.NativeTypes.NaturalCounterExecution,
    `Mettapedia.GSLT.LanguageDef.IndexedInductiveNaturalHOL,
    `Mettapedia.Languages.HOLLight.NaturalFacts,
    `Mettapedia.Languages.MM0.NaturalRecursion,
    `Mettapedia.Languages.MM0.HOLTypeDefinitionBoundary,
    `Mettapedia.GSLT.LanguageDef.IndexedInductiveNaturalMM0,
    `Mettapedia.Languages.Megalodon.NaturalClosure,
    `Mettapedia.Languages.Megalodon.NaturalRecursion,
    `Mettapedia.GSLT.LanguageDef.IndexedInductiveNaturalMegalodonProfile,
    `Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeNaturalVectorCheckingProfiles,
    `Mettapedia.Languages.Megalodon.NativeSyntaxWire,
    `Mettapedia.GSLT.LanguageDef.IntegerRepresentationPublicationControls,
    `Mettapedia.OSLF.NativeTypes.Instances.Natural.RetainedCounterControls]
  needs := #[`@/gsltInductiveAppendSource, `@/gsltIndexedNatVecAppendModule,
    `@/gsltNativeSpatialSource, `@/gsltNativeNaturalCounterModule,
    `@/gsltNativeFixedPointsSource, `@/gsltInductiveObservationsSource]

-- Quotation reads authored files during elaboration. Direct readers need their
-- named sources; recursive readers need their import directories, including
-- files reached by an import added after the initial build.
private def gsltCorpusRoots (stems : Array String) : Array Lean.Name :=
  stems.map (Lean.Name.str `Mettapedia.GSLT.Corpus ·)

private def gsltModuleInputs (pkg : Package) (paths : Array FilePath) : FetchM (Job (Array FilePath)) := do
  let dir := pkg.dir / "../../metta/gslt/module"
  let files ← paths.mapM fun path => inputFile (dir / path) false
  return Job.collectArray files

private def gsltObjectCorpus := #["Aliased", "AmbientComm", "AmbientNu", "CCS", "CCSRec",
  "CCSRep", "FullLambda", "Pi", "Rho"]

input_file gsltAuthoredGrammar where
  path := "../../metta/gslt/module/module_v1.cf"

lean_lib GSLTGrammarQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.Correctness.ModuleNotation]
  needs := #[`@/gsltAuthoredGrammar]

input_dir gsltObjectCorpusSources where
  path := "artifacts/oslf-languages"
  filter := .fileName (.mem ((gsltObjectCorpus.push "Coins").map (· ++ ".module")))

input_dir gsltObjectModuleSources where
  path := "artifacts/oslf-languages"
  filter := .extension "module"

lean_lib GSLTObjectModuleQuotation where
  roots := gsltCorpusRoots gsltObjectCorpus ++ #[`Mettapedia.GSLT.Compilation.CoinsObservation,
    `Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls]
  needs := #[`@/gsltObjectCorpusSources]

input_dir gsltUpstreamModuleSources where
  path := "artifacts/upstream-authoring-20261008"
  filter := .extension "module"

lean_lib GSLTUpstreamModuleQuotation where
  roots := gsltCorpusRoots #["UnivAlg", "Rholang"]
  needs := #[`@/gsltUpstreamModuleSources]

input_dir gsltByteReaderModuleSources where
  path := "../../metta/gslt/module/readers/bytes"
  filter := .extension "module"

lean_lib GSLTByteReaderQuotation where
  roots := gsltCorpusRoots #["ByteScalars", "ByteValues", "ByteArithmetic", "ByteDecode", "ByteRecords"]
  needs := #[`@/gsltByteReaderModuleSources]

input_dir gsltHOLReaderModuleSources where
  path := "../../metta/gslt/module/readers/hol"
  filter := .all #[PathPat.extension "module", PathPat.fileName (.startsWith "HOLR")]

lean_lib GSLTHOLReaderQuotation where
  roots := gsltCorpusRoots #["HOLRData", "HOLRPrefix", "HOLRStreamImports"]
  needs := #[`@/gsltHOLReaderModuleSources]

private def gsltCollectionCorpus := #["CollectionNamedSets", "CollectionNestedGuardedPetri",
  "CollectionPetri", "CollectionQuantifiedWorkflow", "MicromathKernel"]

target gsltCollectionCorpusInputs pkg : Array FilePath :=
  gsltModuleInputs pkg ((gsltCollectionCorpus.push "CollectionReachability").map fun stem => FilePath.mk (stem ++ ".module"))

lean_lib GSLTCollectionCorpusQuotation where
  roots := gsltCorpusRoots gsltCollectionCorpus ++ #[`Mettapedia.GSLT.LanguageDef.CollectionConsumers,
    `Mettapedia.GSLT.LanguageDef.CollectionNestedConsumerControls]
  needs := #[`@/gsltCollectionCorpusInputs]

lean_lib GSLTDatalogCorpusQuotation where
  roots := gsltCorpusRoots #["CHRIR", "CHRGroundKernel", "DatalogIR", "DatalogIRLookup",
    "DatalogIRJoin", "SouffleGroundKernel"]
  needs := #[`@/gsltCHRIRSource, `@/gsltCHRKernelSource, `@/gsltDatalogIRSource,
    `@/gsltDatalogIRLookupSource, `@/gsltDatalogIRJoinSource, `@/gsltSouffleDatalogKernelSource]

target gsltMachineCorpusInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["ErlangChannel.module", "gold/Python/Semantics.module"]

lean_lib GSLTMachineCorpusQuotation where
  roots := gsltCorpusRoots #["Radix16", "OCamlIR", "OCamlMachine", "ErlangData",
    "ErlangMailbox", "ErlangChannel", "PythonSemantics"]
  needs := #[`@/gsltRadix16ModuleSource, `@/gsltOCamlIRSource, `@/gsltOCamlMachineSource,
    `@/gsltErlangDataSource, `@/gsltErlangMailboxSource, `@/gsltMachineCorpusInputs]

target gsltLeanKernelInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["KernelPrim.module", "LeanKernel.module"]

lean_lib GSLTLeanKernelQuotation where
  roots := #[`Mettapedia.Languages.Lean.KernelModule.Source]
  needs := #[`@/gsltLeanKernelInputs]

-- An import of a module file is resolved to the Lean module that read it, so each of these
-- reads one file.
target gsltLeanLogicInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanLogic.module"]

target gsltLeanLogicFixtureInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanLogicFixtures.module"]

lean_lib GSLTLeanLogicQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource]
  needs := #[`@/gsltLeanLogicInputs]

lean_lib GSLTLeanLogicFixtureQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearchControls]
  needs := #[`@/gsltLeanLogicFixtureInputs]

target gsltLeanStructuresInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanStructures.module"]

lean_lib GSLTLeanStructuresQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.StructuresSource]
  needs := #[`@/gsltLeanStructuresInputs]

-- The logic of each system, and its definition of proof checking. Every file has a target of its own, so that
-- a change in one of them rebuilds only the proofs about it.
target gsltHOLLogicInputs pkg : Array FilePath := gsltModuleInputs pkg #["HOLLogic.module"]
lean_lib GSLTHOLLogicQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Page]
  needs := #[`@/gsltHOLLogicInputs]

target gsltDeduktiLogicInputs pkg : Array FilePath := gsltModuleInputs pkg #["DeduktiLogic.module"]
lean_lib GSLTDeduktiLogicQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Page,
    `Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Levels]
  needs := #[`@/gsltDeduktiLogicInputs]

target gsltMegalodonLogicInputs pkg : Array FilePath := gsltModuleInputs pkg #["MegalodonLogic.module"]
lean_lib GSLTMegalodonLogicQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Page]
  needs := #[`@/gsltMegalodonLogicInputs]

target gsltMM0LogicInputs pkg : Array FilePath := gsltModuleInputs pkg #["MM0Logic.module"]
lean_lib GSLTMM0LogicQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Page]
  needs := #[`@/gsltMM0LogicInputs]

-- Lean's definitions, read with their sorts. The checkers are computed from this reading.
lean_lib GSLTLeanPagesQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanPages]
  needs := #[`@/gsltLeanLogicInputs, `@/gsltLeanStructuresInputs]

-- The declarations of Lean, and the page with all of its logic. From here on a file is read together with all files
-- that it imports.
target gsltLeanDeclarationsInputs pkg : Array FilePath := gsltModuleInputs pkg #["LeanDeclarations.module"]
lean_lib GSLTLeanDeclarationsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Source]
  needs := #[`@/gsltLeanDeclarationsInputs]

target gsltLeanConstantsInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanLogic.module", "LeanLevelEquality.module", "LeanConstants.module"]
lean_lib GSLTLeanConstantsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.ConstantsSource]
  needs := #[`@/gsltLeanConstantsInputs]

target gsltLeanWholePageInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanLogic.module", "LeanLevelEquality.module", "LeanConstants.module",
    "LeanInductive.module", "LeanQuotients.module", "LeanLiterals.module"]
lean_lib GSLTLeanWholePageQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanPages.WholePage]
  needs := #[`@/gsltLeanWholePageInputs]

-- The computing kernel of a system.
target gsltMegalodonComputationInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["MegalodonLogic.module", "MegalodonComputation.module", "MegalodonMeanings.module"]
lean_lib GSLTMegalodonComputationQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource.Page]
  needs := #[`@/gsltMegalodonComputationInputs]

target gsltDeduktiComputationInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["DeduktiLogic.module", "DeduktiComputation.module", "DeduktiMeanings.module"]
lean_lib GSLTDeduktiComputationQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page]
  needs := #[`@/gsltDeduktiComputationInputs]

target gsltLeanComputationInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanLogic.module", "LeanLevelEquality.module", "LeanConstants.module",
    "LeanInductive.module", "LeanQuotients.module", "LeanLiterals.module", "LeanAxioms.module", "LeanFiles.module",
    "LeanComputation.module", "LeanMeanings.module"]
lean_lib GSLTLeanComputationQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text,
    `Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticLines]
  needs := #[`@/gsltLeanComputationInputs]

-- Files that such a kernel checks, and a kernel with an inference that is wrong.
target gsltMegalodonKernelExamples pkg : Array FilePath :=
  gsltModuleInputs pkg #["../examples/MegalodonKernelFile.module", "../examples/MegalodonCarelessKernel.module"]
lean_lib GSLTMegalodonKernelExampleQuotation where
  roots := #[`Mettapedia.Validation.Megalodon.KernelPage]
  needs := #[`@/gsltMegalodonComputationInputs, `@/gsltMegalodonKernelExamples]

target gsltDeduktiKernelExamples pkg : Array FilePath :=
  gsltModuleInputs pkg #["../examples/DeduktiKernelFiles.module", "../examples/DeduktiCarelessKernel.module"]
lean_lib GSLTDeduktiKernelExampleQuotation where
  roots := #[`Mettapedia.Validation.Dedukti.KernelPage, `Mettapedia.Validation.Dedukti.KernelPage.CarelessKernel]
  needs := #[`@/gsltDeduktiComputationInputs, `@/gsltDeduktiKernelExamples]

-- A small page that publishes entries under new names.
input_file gsltArticlesSource where
  path := "Mettapedia/Validation/GSLT/Articles.module"
  text := false
lean_lib GSLTArticlesQuotation where
  roots := #[`Mettapedia.Validation.GSLT.Articles]
  needs := #[`@/gsltArticlesSource]

-- Two small theories which show what the theorem on computed checkers does not allow.
input_file gsltPremiseShapesSource where
  path := "Mettapedia/GSLT/Compilation/Correctness/JudgmentsWithProofs/PremiseShapes.module"
  text := false

lean_lib GSLTPremiseShapesQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ConditionOnVariables,
    `Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofsOfAnOldSort]
  needs := #[`@/gsltPremiseShapesSource]

target gsltHOLProofsInputs pkg : Array FilePath := gsltModuleInputs pkg #["HOLProofs.module"]
lean_lib GSLTHOLProofsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.HOLProofs]
  needs := #[`@/gsltHOLProofsInputs]

target gsltMegalodonProofsInputs pkg : Array FilePath := gsltModuleInputs pkg #["MegalodonProofs.module"]
lean_lib GSLTMegalodonProofsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs]
  needs := #[`@/gsltMegalodonProofsInputs]

target gsltMM0ProofsInputs pkg : Array FilePath := gsltModuleInputs pkg #["MM0Proofs.module"]
lean_lib GSLTMM0ProofsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.MM0Proofs]
  needs := #[`@/gsltMM0ProofsInputs]

target gsltLeanLevelsInputs pkg : Array FilePath := gsltModuleInputs pkg #["LeanLevels.module", "LeanLogic.module"]
lean_lib GSLTLeanLevelsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.LeanLevels]
  needs := #[`@/gsltLeanLevelsInputs]

target gsltLeanProofsInputs pkg : Array FilePath := gsltModuleInputs pkg #["LeanProofs.module", "LeanLogic.module"]
lean_lib GSLTLeanProofsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Host]
  needs := #[`@/gsltLeanProofsInputs]

target gsltLeanConversionInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["LeanConversion.module", "LeanLogic.module"]
lean_lib GSLTLeanConversionQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Source]
  needs := #[`@/gsltLeanConversionInputs]

target gsltDeduktiProofsInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["DeduktiProofs.module", "DeduktiLogic.module"]
lean_lib GSLTDeduktiProofsQuotation where
  roots := #[`Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.Host]
  needs := #[`@/gsltDeduktiProofsInputs]

input_file gsltCheckedCallsSource where
  path := "../../metta/gslt/examples/CheckedCalls.module"
  text := false

lean_lib GSLTCheckedCallsQuotation where
  roots := #[`Mettapedia.Languages.Lean.KernelModule.CheckedCallRules]
  needs := #[`@/gsltCheckedCallsSource]

target gsltEntryControlInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["IndexedNatVec.module", "MeTTaSExpressionPresentation.module", "controls/Spellings.module"]

lean_lib GSLTEntryControlQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.ModuleAdmissionControls, `Mettapedia.GSLT.Compilation.ModuleTypingControls,
    `Mettapedia.GSLT.Compilation.SpellingsControls]
  needs := #[`@/gsltEntryControlInputs]

input_dir gsltExampleModuleSources where
  path := "../../metta/gslt/examples"
  filter := .extension "module"

input_dir gsltEvaluationModuleSources where
  path := "../../metta/gslt/examples/evaluation"
  filter := .extension "module"

lean_lib GSLTEvaluationSourceQuotation where
  roots := #[`Mettapedia.GSLT.Control.AuthoredEvaluationExamples, `Mettapedia.GSLT.Control.RecursiveEvaluationControls,
    `Mettapedia.GSLT.Compilation.DerivedEvaluatorControls, `Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls,
    `Mettapedia.GSLT.Compilation.DispatchRunControls, `Mettapedia.GSLT.Compilation.EvaluationSortedRunControls,
    `Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls, `Mettapedia.GSLT.Compilation.RecursiveGuestReading,
    `Mettapedia.GSLT.Compilation.EvaluationWirePermission, `Mettapedia.GSLT.Compilation.EvaluationBindingReaderControls,
    `Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse,
    `Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSessionControls,
    `Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedQueryControls,
    `Mettapedia.GSLT.Compilation.EvaluationAddressedClausesControls,
    `Mettapedia.GSLT.Compilation.EvaluationCaptureControls,
    `Mettapedia.GSLT.Compilation.EvaluationCaptureReplayControls,
    `Mettapedia.GSLT.Compilation.EvaluationComparisonControls,
    `Mettapedia.GSLT.Compilation.EvaluationLocalFieldControls,
    `Mettapedia.GSLT.Compilation.EvaluationLocalStrategyControls,
    `Mettapedia.GSLT.Compilation.EvaluationLocalWordControls,
    `Mettapedia.GSLT.Compilation.EvaluationLocalWordCycles,
    `Mettapedia.GSLT.Compilation.EvaluationNamedBlockControls,
    `Mettapedia.GSLT.Compilation.EvaluationPremiseControls,
    `Mettapedia.GSLT.Compilation.EvaluationRelayoutControls,
    `Mettapedia.GSLT.Compilation.EvaluationStructuralControls,
    `Mettapedia.GSLT.Compilation.EvaluationStructuralPublicationOrder,
    `Mettapedia.GSLT.Compilation.EvaluationStructuralTransitionControls,
    `Mettapedia.GSLT.Compilation.OccurrencePolicyControls]
  needs := #[`@/gsltEvaluationModuleSources]

lean_lib GSLTExampleModuleQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.ModuleProgramControls, `Mettapedia.GSLT.LanguageDef.IndexedOperationPrograms,
    `Mettapedia.GSLT.LanguageDef.IndexedTabulation,
    `Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples,
    `Mettapedia.GSLT.Compilation.Correctness.AuthoredStageExamples,
    `Mettapedia.GSLT.Compilation.Correctness.FamilyExamples,
    `Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarationExamples,
    `Mettapedia.Validation.GSLT.AuthoredMotion, `Mettapedia.Validation.GSLT.BilateralScopes,
    `Mettapedia.Validation.GSLT.CollectionJudgments, `Mettapedia.Validation.GSLT.ContextualApplications,
    `Mettapedia.Validation.GSLT.ContextualLaws, `Mettapedia.Validation.GSLT.DependentData,
    `Mettapedia.Validation.GSLT.DependentMovement, `Mettapedia.Validation.GSLT.DependentOrder,
    `Mettapedia.Validation.GSLT.DisplayScopes, `Mettapedia.Validation.GSLT.FormationChoices,
    `Mettapedia.Validation.GSLT.IndexedMembers, `Mettapedia.Validation.GSLT.MixedApplications,
    `Mettapedia.Validation.GSLT.MixedReplacements, `Mettapedia.Validation.GSLT.NestedApplications,
    `Mettapedia.Validation.GSLT.ReturnArguments, `Mettapedia.Validation.GSLT.ScopedInteractions]
  needs := #[`@/gsltExampleModuleSources]

target gsltCompilerModuleInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #[
    "BinaryCollectionJoin.module", "CollectionIndependentMonoids.module",
    "CollectionNamedSets.module", "CollectionNestedInputPetri.module",
    "CollectionNestedOutputPetri.module", "CollectionPetri.module",
    "CollectionQuantifiedWorkflow.module", "IndexedNatVec.module", "NamedReplacementControl.module",
    "NativeNaturalCounter.module", "controls/QuotedVariables.module",
    "controls/ScopedPremises.module"]

lean_lib GSLTCompilerModuleQuotation where
  roots := #[
    `Mettapedia.GSLT.Compilation.Correctness.ModuleFiringExamples,
    `Mettapedia.GSLT.LanguageDef.CollectionInputGuardControls,
    `Mettapedia.GSLT.LanguageDef.Examples.NativeNaturalCounter,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpellingControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.BinaryCollectionControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionRepresentationControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSourceControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedVariableControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransportControls,
    `Mettapedia.GSLT.LanguageDef.ScopedPremiseLabelsControls, `Mettapedia.Validation.GSLT.ReplacedPrograms,
    `Mettapedia.Validation.GSLT.ReplacementMaps]
  needs := #[`@/gsltCompilerModuleInputs]

input_file gsltInterpreterStrategies where
  path := "../../metta/gslt/lib/InterpreterStrategies.module"
  text := false

lean_lib GSLTInterpreterQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.PrivateCalls.WordExport]
  needs := #[`@/gsltInterpreterStrategies]

target gsltDeclarationInputs pkg : Array FilePath :=
  gsltModuleInputs pkg #["KernelPrim.module"]

lean_lib GSLTDeclarationQuotation where
  roots := #[`Mettapedia.Validation.GSLT.DeclarationComposition]
  needs := #[`@/gsltDeclarationInputs, `@/gsltExampleModuleSources]

-- A tree can change its imports. Inventory its declared source domains at the
-- recursive quotation boundary; downstream proofs depend on the resulting Lean module.
input_dir gsltModuleTreeSources where
  path := "../../metta/gslt/module"
  filter := .extension "module"

lean_lib GSLTPresentationTreeQuotation where
  roots := #[`Mettapedia.GSLT.LanguageDef.ModuleSource.PresentationModuleControls,
    `Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs]
  needs := #[`@/gsltModuleTreeSources]

lean_lib GSLTCompositionTreeQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.ComposedTranslationReplay]
  needs := #[`@/gsltExampleModuleSources, `@/gsltModuleTreeSources]

lean_lib GSLTLibraryTreeQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.LibraryEntryControls]
  needs := #[`@/gsltObjectModuleSources, `@/gsltModuleTreeSources]

lean_lib GSLTImportRootQuotation where
  roots := #[`Mettapedia.GSLT.Compilation.ImportRootControls,
    `Mettapedia.Languages.ProcessCalculi.OrientedRho.Module]
  needs := #[`@/gsltModuleTreeSources, `@/gsltUpstreamModuleSources]

-- Concrete MM2 execution examples are an explicit proof audit, not a
-- dependency of the routine language umbrellas or the default library.
lean_lib MetamathProofRegression where
  roots := #[`Mettapedia.Languages.Metamath.MM2AssembledNormalExecution]

-- Each quotation depends on its own retained source files. Editing an
-- unquoted frontend module does not invalidate the kernel quotation.
input_file mm0MeTTaDataSource where
  path := "../../metta/mm0/data.metta"
  text := true

input_file mm0MeTTaKernelSource where
  path := "../../metta/mm0/kernel.generated.metta"
  text := true

input_file mm0MeTTaServiceSource where
  path := "../../metta/mm0/service.metta"
  text := true

input_file mm0MeTTaStreamSource where
  path := "../../metta/mm0/stream.metta"
  text := true

input_file mm0MeTTaTextualSource where
  path := "../../metta/mm0/textual.metta"
  text := true

input_file mm0MeTTaMMUSource where
  path := "../../metta/mm0/mmu.metta"
  text := true

input_file mm0MeTTaMMBSource where
  path := "../../metta/mm0/mmb.metta"
  text := true

lean_lib MM0MeTTaQuotation where
  roots := #[`Mettapedia.Languages.MM0.MeTTa.Program]
  needs := #[`@/mm0MeTTaDataSource, `@/mm0MeTTaKernelSource,
    `@/mm0MeTTaServiceSource, `@/mm0MeTTaStreamSource]

lean_lib MM0TextualQuotation where
  roots := #[`Mettapedia.Languages.MM0.MeTTa.Formats.Textual.TextualExecution]
  needs := #[`@/mm0MeTTaTextualSource]

lean_lib MM0MMUQuotation where
  roots := #[`Mettapedia.Languages.MM0.MeTTa.Formats.MMU.MMUResolution]
  needs := #[`@/mm0MeTTaMMUSource]

-- The authored frontend quotation owns these exact inputs. Its proof
-- importers inherit changes through the ordinary module graph.
input_file mm0AuthoredGroundSource where
  path := "../../metta/mm0/syntax/shared/ground_relations_v1.metta"
  text := true

input_file mm0AuthoredPeTTaGroundSource where
  path := "../../metta/mm0/syntax/shared/cetta_petta_ground_relations_v1.metta"
  text := true

input_file mm0AuthoredFoldSource where
  path := "../../metta/mm0/syntax/source_fold_v1.metta"
  text := true

input_file mm0AuthoredSortSource where
  path := "../../metta/mm0/syntax/sort_environment_v1.metta"
  text := true

input_file mm0AuthoredTermSource where
  path := "../../metta/mm0/syntax/term_environment_v1.metta"
  text := true

input_file mm0AuthoredLexerSource where
  path := "../../metta/mm0/syntax/secondary_lexer_v1.metta"
  text := true

input_file mm0AuthoredNotationSource where
  path := "../../metta/mm0/syntax/notation_environment_v1.metta"
  text := true

input_file mm0AuthoredPrattSource where
  path := "../../metta/mm0/syntax/common/dynamic_pratt_v1.metta"
  text := true

input_file mm0AuthoredMathSource where
  path := "../../metta/mm0/syntax/math_parser_v1.metta"
  text := true

input_file mm0AuthoredExpressionSource where
  path := "../../metta/mm0/syntax/expression_environment_v1.metta"
  text := true

input_file mm0AuthoredAssertionSource where
  path := "../../metta/mm0/syntax/assertion_environment_v1.metta"
  text := true

lean_lib MM0TextualAuthoredQuotation where
  roots := #[`Mettapedia.Languages.MM0.MeTTa.Formats.Textual.TextualAuthoredSource]
  needs := #[
    `@/mm0AuthoredGroundSource,
    `@/mm0AuthoredPeTTaGroundSource,
    `@/mm0AuthoredFoldSource,
    `@/mm0AuthoredSortSource,
    `@/mm0AuthoredTermSource,
    `@/mm0AuthoredLexerSource,
    `@/mm0AuthoredNotationSource,
    `@/mm0AuthoredPrattSource,
    `@/mm0AuthoredMathSource,
    `@/mm0AuthoredExpressionSource,
    `@/mm0AuthoredAssertionSource]

input_file mm0AuthoredSyntaxSource where
  path := "../../metta/mm0/syntax/syntax_v1.metta"
  text := true

input_file mm0AuthoredParserPackSource where
  path := "../../metta/mm0/syntax/generated/parser_pack_v1.abi"
  text := true

lean_lib MM0ParserLinkageQuotation where
  roots := #[`Mettapedia.Languages.MM0.MeTTa.Formats.Textual.TextualParserLinkage]
  needs := #[`@/mm0AuthoredSyntaxSource, `@/mm0AuthoredParserPackSource]

lean_lib MM0MMBQuotation where
  roots := #[`Mettapedia.Languages.MM0.MeTTa.Formats.MMB.MMBExecution]
  needs := #[`@/mm0MeTTaMMBSource]

-- The specification tables prove theorems about the exact bytes of the files they join, so their
-- inputs are traced as binary files. Each module names the files that it reads itself.
private def mm0SpecInputs (pkg : Package) (stems : Array String) : FetchM (Job (Array FilePath)) := do
  let dir := pkg.dir / "../../metta/mm0/lean"
  let files ← stems.mapM fun stem => inputFile (dir / (stem ++ ".mm0")) false
  return Job.collectArray files

target mm0AlphaSpecInputs pkg : Array FilePath :=
  mm0SpecInputs pkg #["core", "alpha"]

target mm0ProjSpecInputs pkg : Array FilePath :=
  mm0SpecInputs pkg #["core", "alpha", "proj"]

target mm0NatLitSpecInputs pkg : Array FilePath :=
  mm0SpecInputs pkg #["core", "alpha", "proj", "natlit"]

target mm0StrLitSpecInputs pkg : Array FilePath :=
  mm0SpecInputs pkg #["core", "alpha", "proj", "natlit", "conj", "strlit"]

target mm0NatOpsSpecInputs pkg : Array FilePath :=
  mm0SpecInputs pkg #["core", "alpha", "proj", "natlit", "conj", "strlit", "natops"]

lean_lib MM0AlphaSpecQuotation where
  roots := #[`Mettapedia.Languages.MM0.LeanLogic.SpecTables,
    `Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity]
  needs := #[`@/mm0AlphaSpecInputs]

-- The controls mutate the theory's text and the module of Lean's logic.
lean_lib MM0AlphaControlQuotation where
  roots := #[`Mettapedia.Languages.MM0.LeanLogic.GSLTControls]
  needs := #[`@/mm0AlphaSpecInputs, `@/gsltLeanLogicInputs]

lean_lib MM0ProjSpecQuotation where
  roots := #[`Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables]
  needs := #[`@/mm0ProjSpecInputs]

lean_lib MM0NatLitSpecQuotation where
  roots := #[`Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables]
  needs := #[`@/mm0NatLitSpecInputs]

lean_lib MM0StrLitSpecQuotation where
  roots := #[`Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables]
  needs := #[`@/mm0StrLitSpecInputs]

lean_lib MM0NatOpsSpecQuotation where
  roots := #[`Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables]
  needs := #[`@/mm0NatOpsSpecInputs]

lean_exe mettapedia where root := `Main

lean_exe metamathCheckerAudit where
  root := `Mettapedia.Languages.Metamath.DatabaseCheckerAudit

lean_exe checkRFC8259NativeForestExact where
  root := `Mettapedia.GSLT.Tools.CheckRFC8259NativeForestExact

lean_exe sumoNativeSourceCheck where
  root := `Mettapedia.Languages.SUMO.Native.SourceElaborationCheck

lean_exe pettaRun where
  root := `Mettapedia.Languages.MeTTa.PeTTa.Main

lean_exe holLightExportReplay where
  root := `scripts.check_hol_light_export

lean_exe arenaMM0 where
  root := `scripts.arena_mm0

lean_exe leanEvidence where
  root := `scripts.replay_lean_derivations

/-- The search that found the stored proofs of Lean's kernel page. -/
lean_exe leanKernelProofs where
  root := `Mettapedia.Tools.ProofsByCases.LeanKernel

lean_exe leanMicromath where
  root := `scripts.lean_micromath

lean_exe rhoNativeCheck where
  root := `Mettapedia.Languages.ProcessCalculi.RhoCalculus.CheckNativeEvidence

lean_exe gsltNativeCheck where
  root := `Mettapedia.GSLT.LanguageDef.CheckGSLTILNative

lean_exe gsltReadCoverage where
  root := `scripts.gslt_read_coverage

lean_exe gsltRewriteCheck where
  root := `Mettapedia.Validation.GSLT.CheckRewriteRecipe

lean_exe gsltResourceHistoryCheck where
  root := `scripts.check_resource_history

lean_exe relayTheoryCheck where
  root := `scripts.CheckRelayTheories

lean_exe nativeInferenceCheck where
  root := `Mettapedia.Validation.Logic.CheckNativeInference

lean_exe nativeIndexedMachineFormationCheck where
  root := `scripts.check_native_indexed_machine_formation

lean_exe nativeAuthoredCubeCheck where
  root := `scripts.check_native_authored_cubes

lean_exe guardedAtomRuleCheck where
  root := `Mettapedia.Languages.GuardedAtomRule.CheckEvidence

lean_exe rhoNativeServices where
  root := `Mettapedia.Languages.ProcessCalculi.RhoCalculus.CheckScopedNativeServices

lean_exe authoredBindingEquations where
  root := `Mettapedia.GSLT.LanguageDef.CheckAuthoredBindingEquations

lean_exe authoredPremises where
  root := `Mettapedia.Validation.MeTTaIL.CheckAuthoredPremises

lean_exe candidateBindingEquations where
  root := `Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CheckCandidateBindingEquations

lean_exe rhoCandidateServices where
  root := `Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices

lean_exe oslf where
  root := `Mettapedia.OSLF.NativeTypes.Product.Main
  supportInterpreter := true

lean_exe sourceSyntax where
  root := `Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxMain
  supportInterpreter := true

lean_exe preludeRun where
  root := `Mettapedia.Validation.Lean.PreludeRunMain
  supportInterpreter := true
