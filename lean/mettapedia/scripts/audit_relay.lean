import Lean
import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.SetTheory.Hyperuniverse.Projection
import Mettapedia.SetTheory.Hyperuniverse.Observation
import Mettapedia.SetTheory.Hyperuniverse.QueryTransport
import Mettapedia.SetTheory.Hyperuniverse.PairedObservations
import Mettapedia.SetTheory.Hyperuniverse.Continuation
import Mettapedia.SetTheory.Hyperuniverse.Revision
import Mettapedia.SetTheory.Hyperuniverse.ComprehensionTerms
import Mettapedia.SetTheory.Hyperuniverse.ComprehensionDecision
import Mettapedia.SetTheory.Hyperuniverse.FactorDecision
import Mettapedia.Logic.WorldModel.StockInterpretation
import Mettapedia.Logic.WorldModel.ConditionalJoin
import Mettapedia.Logic.ModalMuCalculusDiagnosis
import Mettapedia.Logic.CompactTraceDiagnosis
import Mettapedia.Logic.PreparedTraceDiagnosis
import Mettapedia.SetTheory.Hyperuniverse.PositiveInclusion
import Mettapedia.SetTheory.Hyperuniverse.FiniteScreens
import Mettapedia.SetTheory.Hyperuniverse.BoundedRefinement
import Mettapedia.SetTheory.Hyperuniverse.Partition
import Mettapedia.GSLT.Logic.MaterialPerspectives
import Mettapedia.GSLT.Compilation.Correctness.ExplicitContexts
import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedW
import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedWControls
import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedWLift
import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags
import Mettapedia.TypeTheory.MaterialSets.Hypersets.BooleanVectors
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMaterial
import Mettapedia.Languages.MeTTa.Relay.MaterialInquiry
import Mettapedia.Languages.MeTTa.Relay.MaterialReadout
import Mettapedia.Languages.MeTTa.Relay.MaterialStream
import Mettapedia.Languages.MeTTa.Relay.MaterialOccurrence
import Mettapedia.Languages.MeTTa.Relay.OccurrenceWords
import Mettapedia.Languages.MeTTa.Relay.OccurrenceSketch
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionMaterial
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursion
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionReduction
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionBudget
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyReduction
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGround
import Mettapedia.Computability.FirstStop
import Mettapedia.Languages.MeTTa.Relay.MaterialDepth
import Mettapedia.Languages.MeTTa.Relay.MaterialRoute
import Mettapedia.Languages.MeTTa.Relay.ConstructorTyping
import Mettapedia.Languages.MeTTa.Relay.ConstructorLayer
import Mettapedia.Languages.MeTTa.Relay.OpenConstructorLayer
import Mettapedia.Languages.MeTTa.Relay.EquationTemplate
import Mettapedia.Languages.MeTTa.Relay.ConstructorFiring
import Mettapedia.Languages.MeTTa.Relay.FamilyQuestions
import Mettapedia.Languages.MeTTa.Relay.CourseRevision
import Mettapedia.Languages.MeTTa.Relay.TicketReadings
import Mettapedia.Languages.MeTTa.Relay.ExperimentPlans
import Mettapedia.Languages.MeTTa.Relay.ExperimentFront
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionGroup
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionCover
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.QuestionCover
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionProjection
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.QuestionProjection
import Mettapedia.Languages.MeTTa.Relay.DelayedPath
import Mettapedia.Languages.MeTTa.Relay.FamilyAlignment
import Mettapedia.Languages.MeTTa.Relay.DialogAlignment
import Mettapedia.Languages.MeTTa.Relay.FamilyQuestionExamples
import Mettapedia.Languages.MeTTa.Relay.ConstructorSupport
import Mettapedia.Languages.MeTTa.Relay.ConstructorFrontier
import Mettapedia.Languages.MeTTa.Relay.ConstructorDispatch
import Mettapedia.Languages.MeTTa.Relay.ConstructorRevision
import Mettapedia.Algorithms.ExclusionSearch
import Mettapedia.Algorithms.ExclusionRegions
import Mettapedia.Languages.MeTTa.Relay.PartialTransparency
import Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds
import Mettapedia.Languages.MeTTa.Relay.ContinuationReasons
import Mettapedia.Languages.MeTTa.Relay.IndexReasons
import Mettapedia.Algorithms.FirstUsePlacement
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.WrittenInstantiation
import Mettapedia.Languages.MeTTa.Relay.DependentInterface
import Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation
import Mettapedia.Languages.MeTTa.Relay.PrefixRelocation
import Mettapedia.Languages.MeTTa.Relay.MethodArguments
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.QuestionFold
import Mettapedia.Languages.MeTTa.Relay.Intention
import Mettapedia.CognitiveArchitecture.DelegatedChoice
import Mettapedia.Languages.MeTTa.Relay.FamilyRelocation
import Mettapedia.Languages.MeTTa.Relay.TelescopeOrder
import Mettapedia.Languages.MeTTa.Relay.InterfaceCoherence
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportRestriction
import Mettapedia.Languages.MeTTa.Relay.MethodDemand
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSupport
import Mettapedia.Languages.MeTTa.Relay.IndexExpansion
import Mettapedia.Languages.MeTTa.Relay.HalvingMeaning
import Mettapedia.Coalgebra.MaterialPages
import Mettapedia.Coalgebra.MaterialStream
import Mettapedia.Coalgebra.StreamResolution
import Mettapedia.SetTheory.Profiles.OrderedRows
import Mettapedia.SetTheory.Profiles.InitialSegmentGraph
import Mettapedia.SetTheory.Profiles.StreamWindow
import Mettapedia.Logic.HOL.Embedding.ZFSetBinaryDepth
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly
import Mettapedia.Languages.MeTTa.Relay.Publication
import Mettapedia.Languages.MeTTa.Relay.StudyRepair
import Mettapedia.Languages.MeTTa.Relay.Report
import Mettapedia.Languages.MeTTa.Relay.Diagnosis
import Mettapedia.Languages.MeTTa.Relay.Adaptive
import Mettapedia.Languages.MeTTa.Relay.Study
import Mettapedia.Languages.MeTTa.Relay.InquiryDemand
import Mettapedia.Languages.MeTTa.Relay.InductionRevision
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccess
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccessTyping
import Mettapedia.Languages.MeTTa.ContextualTransform.RetainedPath
import Mettapedia.Languages.MeTTa.Relay.HelperIdentification
import Mettapedia.Languages.MeTTa.Relay.ReturnedEvidence
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenEliminator
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSubstitution
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTransport
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DependentAgreement
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTelescope
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.EtaExpansion
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenPrefix
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AppliedSpine
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CaseTreeOccurrences
import Mettapedia.TypeTheory.InvolutionBubble
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ArgumentProjection
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenChecking
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSubstitution
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AnchoredPrefix
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ScopedPrefix
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.LateArguments
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.AppliedSpineControls
import Mettapedia.Languages.MeTTa.Relay.InterfaceAbstraction
import Mettapedia.Languages.MeTTa.Relay.InterfaceProjection
import Mettapedia.Data.List.BatchMap
import Mettapedia.Data.List.DeferredSelection
import Mettapedia.Machines.Cursor.JoinFrontier
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ObservedRevision
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ObservedRevision
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ComparisonPlan
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ComparisonPlan
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ClosedIdentity
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralArguments
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentityConversion
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DependentFields
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DeclarativeArticles
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithFamilies
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ContextualTarskiPresheaf
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TypedTarskiTower
import Mettapedia.TypeTheory.HofmannStreicherUniverse
import Mettapedia.TypeTheory.ContextualPresheafExactness
import Mettapedia.TypeTheory.HostChoiceContextualPresheafControls
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.MegalodonHOTG.Coercions
import Mettapedia.Languages.MeTTa.Relay.ClosedChecking
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.IndexComparison
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PrefixWork
import Mettapedia.Languages.MeTTa.Relay.ConstructorIndices
import Mettapedia.Languages.MeTTa.Relay.ReturnedEquations
import Mettapedia.Languages.MeTTa.Relay.LinkedArithmetic
import Mettapedia.Algebra.NaturalPolynomialComparison
import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaIndexedConjunction
import Mettapedia.Languages.MeTTa.Relay.AutomaticMethod
import Mettapedia.Languages.MeTTa.Relay.AllResults
import Mettapedia.Languages.MeTTa.Relay.JointAnswers
import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualOpenQueries
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualWake
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualRefinementControls
import Mettapedia.Languages.MeTTa.Relay.ScopedFrontier
import Mettapedia.Languages.MeTTa.Relay.EarlyObservation
import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
import Mettapedia.Languages.MeTTa.Relay.CollectedReadings
import Mettapedia.Languages.MeTTa.Relay.DemandClients
import Mettapedia.Languages.MeTTa.Relay.DemandRevision
import Mettapedia.Languages.MeTTa.Relay.ContinuationFlow
import Mettapedia.Languages.MeTTa.Relay.ReplayMemory
import Mettapedia.Languages.MeTTa.Relay.AdvanceReplay
import Mettapedia.Languages.MeTTa.Relay.ReviewCut
import Mettapedia.Machines.BranchLocalNeed.DemandOfferControls
import Mettapedia.Machines.BranchLocalNeed.ReceiptProjection
import Mettapedia.Languages.MeTTa.Relay.NeedSourceWorlds
import Mettapedia.Languages.MeTTa.Relay.PolicyObservation
import Mettapedia.Languages.MeTTa.Relay.MaterialRequests
import Mettapedia.Languages.MeTTa.Relay.MaterialLimits
import Mettapedia.Machines.ConstraintPropagation.DistinctDomains
import Mettapedia.Machines.ConstructorDemand
import Mettapedia.Machines.SharedPrefix
import Mettapedia.Machines.GuardedDispatch
import Mettapedia.Machines.BorrowedVisits
import Mettapedia.GSLT.Dynamics.BoundedWalks
import Mettapedia.Machines.RotatingService
import Mettapedia.Machines.VersionedValidation.GuardedWork
import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.InstanceLabels
import Mettapedia.UniversalAlgebra.ModelColumns
import Mettapedia.OSLF.Syntax.FieldScopes
import Mettapedia.OSLF.Syntax.FieldInduction
import Mettapedia.OSLF.Syntax.FieldRevision
import Mettapedia.OSLF.Syntax.LambdaWeakHead
import Mettapedia.OSLF.Syntax.DisplayedFields
import Mettapedia.OSLF.Syntax.RelatedFields
import Mettapedia.OSLF.Syntax.FieldReach
import Mettapedia.OSLF.Syntax.FieldStages
import Mettapedia.OSLF.Syntax.FieldStageControls
import Mettapedia.OSLF.Syntax.FieldFootprint
import Mettapedia.OSLF.Syntax.FieldInhabitation
import Mettapedia.OSLF.Syntax.FieldPath
import Mettapedia.OSLF.Syntax.PathExclusions
import Mettapedia.OSLF.Syntax.SealedCodeLeaves
import Mettapedia.OSLF.Syntax.SealedCodePresentation
import Mettapedia.OSLF.Syntax.SealedCodeSteps
import Mettapedia.Languages.MeTTa.Relay.RequestPublication
import Mettapedia.Languages.MeTTa.Relay.RequestOutcomes
import Mettapedia.Languages.MeTTa.Relay.RequestPrefixes
import Mettapedia.Languages.MeTTa.Relay.RequestRanks
import Mettapedia.Languages.MeTTa.Relay.RequestCoverage
import Mettapedia.Languages.MeTTa.Relay.LivePolicy
import Mettapedia.Languages.MeTTa.Relay.PolicyObjection
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.PathAction
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ExplicitTransport
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
import Mettapedia.Languages.MeTTa.Relay.IndexedTally
import Mettapedia.Languages.MeTTa.Relay.InductionEquations
import Mettapedia.Languages.MeTTa.Relay.ExpansionCost
import Mettapedia.Languages.MeTTa.Relay.TransparentComparison
import Mettapedia.Languages.MeTTa.Relay.SignatureFormation
import Mettapedia.Languages.MeTTa.Relay.StagedApplication
import Mettapedia.Languages.MeTTa.Relay.StagedVectors
import Mettapedia.Languages.MeTTa.Relay.EquationDemand
import Mettapedia.Languages.MeTTa.Relay.EquationObservation
import Mettapedia.Languages.MeTTa.Relay.EquationSlice
import Mettapedia.Languages.MeTTa.Relay.EquationMethod
import Mettapedia.Languages.MeTTa.Relay.NaturalReceipts
import Mettapedia.Logic.WorldModel.RouteWithdrawal
import Mettapedia.Logic.HOL.Embedding.ZFSetTraceDescent
import Mettapedia.Languages.MeTTa.Relay.SealedConsent
import Mettapedia.Languages.MeTTa.Relay.EquationRecursion
import Mettapedia.Languages.MeTTa.Relay.Channel
import Mettapedia.Languages.MeTTa.Relay.OwnedMemory
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorTypedMapping
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorRealization
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorPrograms
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorConfluence
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorMapping
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorInversion
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorPreservation
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorDeclarations
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyTraversal
import Mettapedia.Languages.MeTTa.Relay.InductionArticle
import Mettapedia.Languages.MeTTa.Relay.Inquiry
import Mettapedia.Languages.MeTTa.Relay.FamilyMeaning
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyBundles
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPaths
import Mettapedia.Languages.MeTTa.Relay.ConversionArticle
import Mettapedia.Algorithms.RevisionComponents
import Mettapedia.PLN.Evidence.RevisionPacking
import Mettapedia.Algorithms.RevisionPacking
import Mettapedia.Languages.MeTTa.Relay.ClausePortfolio
import Mettapedia.Machines.PortfolioReach.ServiceShare
import Mettapedia.Languages.MeTTa.Relay.ClauseExclusion
import Mettapedia.Languages.MeTTa.Relay.ClauseArticleControls
import Mettapedia.Languages.MeTTa.Relay.ClauseArticle
import Mettapedia.Logic.LP.ClauseSupport
import Mettapedia.Logic.LP.ClauseReplay
import Mettapedia.Logic.LP.ClauseConsequences
import Mettapedia.Logic.LP.FiniteClauseCover
import Mettapedia.Logic.LP.FiniteClauseModels
import Mettapedia.Languages.MeTTa.Relay.DependentArticles
import Mettapedia.Languages.MeTTa.Relay.RootBeta
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerVectorsCanonicity
import Mettapedia.Languages.MeTTa.Relay.CheckedApplication
import Mettapedia.Languages.MeTTa.Relay.CodeApplication
import Mettapedia.Algorithms.Retrieval.StablePrefix
import Mettapedia.Languages.MeTTa.Relay.PatternSharing
import Mettapedia.Languages.MeTTa.Relay.Consent
import Mettapedia.Algebra.AffineForecast
import Mettapedia.Languages.MeTTa.Relay.IntegerMethod
import Mettapedia.GSLT.Causality.OccurrencePast
import Mettapedia.Languages.MeTTa.Relay.Journal
import Mettapedia.ProbabilityTheory.IntervalSelection
import Mettapedia.PLN.Comparisons.BinaryScreening
import Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts
import Mettapedia.ProbabilityTheory.QuantumProbability.CoherentRecords
import Mettapedia.Coalgebra.StreamCycle
import Mettapedia.Coalgebra.StreamTail
import Mettapedia.Languages.MeTTa.Relay.UnitProofControls
import Mettapedia.Languages.MeTTa.Relay.Handler
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundResources
import Mettapedia.Languages.MeTTa.Relay.JointPublication
import Mettapedia.Languages.MeTTa.Relay.TeamControls
import Mettapedia.Languages.MeTTa.Relay.VectorSpecialization
import Mettapedia.Languages.MeTTa.Relay.Induction

open Lean Elab Command

run_cmd do
  for n in (← getEnv).header.moduleNames do
    if (`Mettapedia.Validation).isPrefixOf n || (`Mettapedia.Tools.Formats).isPrefixOf n then
      throwError "Unexpected import in Relay theory: {n}"

-- A choice of representatives would change the scope of these laws.
open Mettapedia.TypeTheory.ContextualPresheafExactness.StableEquivalence in
open Mettapedia.TypeTheory.HostChoiceContextualPresheafControls in
open Mettapedia.TypeTheory.HostChoiceContextualPresheafControls.Advancing.Positions in
run_cmd do
  let usesChoice := fun n => do
    let deps ← liftCoreM (collectAxioms n)
    return deps.contains ``Classical.choice
  unless ← usesChoice ``Classical.choose do
    throwError "The audit missed the dependency of Classical.choose"
  for n in #[``sectionEquiv, ``dependent_iff, ``respectsSection_iff, ``dependent_mere,
      ``descend_substitute, ``no_representative, ``factors_iff, ``last_descends,
      ``label_cannot_descend, ``Representatives.equal_iff,
      ``Fixed.splits_iff, ``Fixed.identify_iff, ``Fixed.localPick_right,
      ``Representatives.each, ``Representatives.no_joint, ``Representatives.chooses] do
    if ← usesChoice n then
      throwError "Unexpected choice dependency in {n}"

#audit_standard_axioms [
  Mettapedia.CognitiveArchitecture.DelegatedChoice,
  Mettapedia.SetTheory.Hyperuniverse.Projection,
  Mettapedia.SetTheory.Hyperuniverse.Observation,
  Mettapedia.SetTheory.Hyperuniverse.QueryTransport,
  Mettapedia.SetTheory.Hyperuniverse.PairedObservations,
  Mettapedia.SetTheory.Hyperuniverse.Continuation,
  Mettapedia.SetTheory.Hyperuniverse.Frontier,
  Mettapedia.SetTheory.Hyperuniverse.FrontierRepresentation,
  Mettapedia.SetTheory.Hyperuniverse.ObservableQuestions,
  Mettapedia.SetTheory.Hyperuniverse.Revision,
  Mettapedia.SetTheory.Hyperuniverse.PositiveTests,
  Mettapedia.SetTheory.Hyperuniverse.ComprehensionTerms,
  Mettapedia.SetTheory.Hyperuniverse.PointTests,
  Mettapedia.SetTheory.Hyperuniverse.PositivePlans,
  Mettapedia.SetTheory.Hyperuniverse.PlanTower,
  Mettapedia.SetTheory.Hyperuniverse.PlanOperations,
  Mettapedia.SetTheory.Hyperuniverse.ComprehensionDecision,
  Mettapedia.Data.PositiveTest,
  Mettapedia.GSLT.Dynamics.PositiveWitnesses,
  Mettapedia.SetTheory.Hyperuniverse.PositiveFactors,
  Mettapedia.SetTheory.Hyperuniverse.FactorDecision,
  Mettapedia.SetTheory.Hyperuniverse.PositiveStocks,
  Mettapedia.Logic.WorldModel.StockInterpretation,
  Mettapedia.Logic.WorldModel.ConditionalJoin,
  Mettapedia.Logic.ModalMuCalculusDiagnosis,
  Mettapedia.Logic.CompactTraceDiagnosis,
  Mettapedia.Logic.PreparedTraceDiagnosis,
  Mettapedia.SetTheory.Hyperuniverse.DiagonalClass,
  Mettapedia.SetTheory.Hyperuniverse.AdjoinSelf,
  Mettapedia.SetTheory.Hyperuniverse.FiniteParameters,
  Mettapedia.SetTheory.Hyperuniverse.ClassDecision,
  Mettapedia.SetTheory.Hyperuniverse.FiniteSeparation,
  Mettapedia.SetTheory.Hyperuniverse.PositiveInclusion,
  Mettapedia.SetTheory.Hyperuniverse.FiniteScreens,
  Mettapedia.Data.SupportRevision,
  Mettapedia.SetTheory.Profiles.FiniteIncidencePresentation,
  Mettapedia.SetTheory.Profiles.OrderedRows,
  Mettapedia.SetTheory.Profiles.LabelledEntries,
  Mettapedia.SetTheory.Profiles.InitialSegmentGraph,
  Mettapedia.SetTheory.Profiles.StreamWindow,
  Mettapedia.SetTheory.Hyperuniverse.StreamResolution,
  Mettapedia.Logic.HOL.Embedding.ZFSetBinaryDepth,
  Mettapedia.SetTheory.Hyperuniverse.RefinementChoices,
  Mettapedia.SetTheory.Hyperuniverse.BoundedRefinement,
  Mettapedia.SetTheory.Hyperuniverse.Partition,
  Mettapedia.GSLT.Logic.MaterialPerspectives,
  Mettapedia.GSLT.Compilation.Correctness.ExplicitContexts,
  Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedW,
  Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedWControls,
  Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedWLift,
  Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags,
  Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedLists,
  Mettapedia.TypeTheory.MaterialSets.Hypersets.BooleanVectors,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMaterial,
  Mettapedia.TypeTheory.IndexedPolynomialRecoding,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilySource,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyCoordinates,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyIndexValues,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyFields,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyHeader,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyParameters,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyDomains,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMeaning,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursion,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionReduction,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionMaterial,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.RecoverArguments,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionInterpretation,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionBudget,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyReduction,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGround,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGroundTyping,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSupport,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyRevision,
  Mettapedia.Computability.FirstStop,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyComparison,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPolynomial,
  Mettapedia.Logic.HOL.Embedding.ZFSetTraceDescent,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentity,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.PathAction,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ExplicitTransport,
  Mettapedia.Machines.VersionedValidation.DeferredStep,
  Mettapedia.Machines.VersionedValidation.TaskCredit,
  Mettapedia.CategoryTheory.SelectionUnderSubstitution,
  Mettapedia.Machines.DependentInspection,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccess,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccessTyping,
  Mettapedia.Machines.ReadOnlyQuery.RetainedAppend,
  Mettapedia.Languages.MeTTa.ContextualTransform.RetainedPath,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenEliminator,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSubstitution,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTransport,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DependentAgreement,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTelescope,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.EtaExpansion,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenPrefix,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AppliedSpine,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CaseTreeOccurrences,
  Mettapedia.TypeTheory.InvolutionBubble,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ArgumentProjection,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenChecking,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSubstitution,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AnchoredPrefix,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ScopedPrefix,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.LateArguments,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ProductExposure,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ProductQuestions,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionTelescope,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionGroup,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionCover,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.QuestionCover,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionProjection,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.QuestionProjection,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.InterpretationSupport,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ComputedProducts,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.QuestionFold,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CarriedDomains,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenChecking,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.AppliedSpineControls,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportRestriction,
  Mettapedia.Languages.MeTTa.Relay.InterfaceAbstraction,
  Mettapedia.Languages.MeTTa.Relay.InterfaceProjection,
  Mettapedia.Data.List.BatchMap,
  Mettapedia.Data.List.DeferredSelection,
  Mettapedia.Machines.Cursor.JoinFrontier,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ObservedRevision,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ObservedRevision,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ComparisonPlan,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ComparisonPlan,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ClosedIdentity,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralArguments,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentityConversion,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithFamilies,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithFamilies,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.LocalAgreement,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DependentFields,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DeclarativeArticles,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Checking,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CheckingAlgorithm,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenDomains,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ContextualTarskiPresheaf,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedContextualUniverse,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TypedTarskiTower,
  Mettapedia.TypeTheory.HofmannStreicherUniverse,
  Mettapedia.TypeTheory.ContextualPresheafExactness,
  Mettapedia.TypeTheory.HostChoiceContextualPresheafControls,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.MegalodonHOTG.Coercions,
  Mettapedia.Languages.MeTTa.Relay.ClosedChecking,
  Mettapedia.Languages.MeTTa.Relay.OwnedMemory,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.IndexComparison,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PrefixWork,
  Mettapedia.Languages.MeTTa.Relay.ConstructorIndices,
  Mettapedia.Algebra.NaturalPolynomialLinearity,
  Mettapedia.Algebra.NaturalPolynomialComparison,
  Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaIndexedConjunction,
  Mettapedia.Machines.RegisterCodePromotion,
  Mettapedia.TypeTheory.IndexedPolynomialReconstruction,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyHypotheses,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorFormation,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ClosedCode,
  Mettapedia.Machines.Specialization.PreparationCost,
  Mettapedia.Logic.WorldModel.RouteWithdrawal,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorTypedMapping,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorRealization,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorPrograms,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorConfluence,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorMapping,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorInversion,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorPreservation,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorDeclarations,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyTraversal,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyBundles,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPaths,
  Mettapedia.Algorithms.RevisionComponents,
  Mettapedia.Algorithms.ExclusionSearch,
  Mettapedia.Algorithms.ExclusionRegions,
  Mettapedia.Algorithms.FirstUsePlacement,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.WrittenInstantiation,
  Mettapedia.PLN.Evidence.RevisionPacking,
  Mettapedia.Algorithms.RevisionPacking,
  Mettapedia.Machines.PortfolioReach.ServiceShare,
  Mettapedia.Logic.LP.ClauseSupport,
  Mettapedia.Logic.LP.ClauseReplay,
  Mettapedia.Logic.LP.ClauseConsequences,
  Mettapedia.Logic.LP.FiniteClauseCover,
  Mettapedia.Logic.LP.FiniteClauseModels,
  Mettapedia.GSLT.LanguageDef.InferenceConstructorSubstitution,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerVectorsCanonicity,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.QuotationBoundary,
  Mettapedia.Algorithms.Retrieval.StablePrefix,
  Mettapedia.Algebra.AffineForecast,
  Mettapedia.Machines.RegisterCodeRefinement,
  Mettapedia.OSLF.Syntax.ScopedGeneralization,
  Mettapedia.OSLF.Syntax.DisagreementScope,
  Mettapedia.GSLT.Causality.OccurrencePast,
  Mettapedia.GSLT.Causality.ResourceSequence,
  Mettapedia.GSLT.Causality.ResourceBasis,
  Mettapedia.GSLT.Causality.ObservedDemands,
  Mettapedia.GSLT.Causality.ObservedWaves,
  Mettapedia.GSLT.Causality.OrderedRequests,
  Mettapedia.GSLT.Causality.CollectedRequests,
  Mettapedia.ProbabilityTheory.IntervalSelection,
  Mettapedia.PLN.Comparisons.BinaryScreening,
  Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts,
  Mettapedia.Algebra.IntegralQuadraticTest,
  Mettapedia.ProbabilityTheory.QuantumProbability.CoherentRecords,
  Mettapedia.Coalgebra.StreamCycle,
  Mettapedia.Coalgebra.MaterialPages,
  Mettapedia.Coalgebra.MaterialStream,
  Mettapedia.Coalgebra.StreamResolution,
  Mettapedia.Coalgebra.StreamTail,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionAddresses,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundTables,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.FamilyVectorComputations,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundResources,
  Mettapedia.Machines.DependentFold,
  Mettapedia.Machines.ConstraintPropagation.DistinctDomains,
  Mettapedia.Machines.ConstructorDemand,
  Mettapedia.Machines.SharedPrefix,
  Mettapedia.Machines.GuardedDispatch,
  Mettapedia.Machines.BorrowedVisits,
  Mettapedia.GSLT.Dynamics.BoundedWalks,
  Mettapedia.Machines.RotatingService,
  Mettapedia.Machines.VersionedValidation.GuardedWork,
  Mettapedia.Data.List.CheckedUnionMap,
  Mettapedia.GSLT.LanguageDef.ModuleAlgebra.InstanceLabels,
  Mettapedia.UniversalAlgebra.ModelColumns,
  Mettapedia.OSLF.Syntax.FieldScopes,
  Mettapedia.OSLF.Syntax.FieldInduction,
  Mettapedia.OSLF.Syntax.FieldRevision,
  Mettapedia.OSLF.Syntax.LambdaWeakHead,
  Mettapedia.OSLF.Syntax.DisplayedFields,
  Mettapedia.OSLF.Syntax.RelatedFields,
  Mettapedia.OSLF.Syntax.FieldReach,
  Mettapedia.OSLF.Syntax.FieldStages,
  Mettapedia.OSLF.Syntax.FieldStageControls,
  Mettapedia.OSLF.Syntax.FieldFootprint,
  Mettapedia.OSLF.Syntax.FieldInhabitation,
  Mettapedia.OSLF.Syntax.FieldPath,
  Mettapedia.OSLF.Syntax.PathExclusions,
  Mettapedia.OSLF.Syntax.SealedCodeLeaves,
  Mettapedia.OSLF.Syntax.SealedCodePresentation,
  Mettapedia.OSLF.Syntax.SealedCodeSteps,
  Mettapedia.Machines.ConstraintPropagation.SharedReads,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualPorts,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualTeams,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualReplay,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BirthCuts,
  Mettapedia.Machines.BranchLocalNeed.DemandOffers,
  Mettapedia.Machines.BranchLocalNeed.DemandCompactness,
  Mettapedia.Machines.BranchLocalNeed.DemandOfferControls,
  Mettapedia.Machines.BranchLocalNeed.ReceiptProjection,
  Mettapedia.Order.SupportedCounts,
  Mettapedia.Logic.WorldModel.ConditionalCounts,
  Mettapedia.Logic.WorldModel.RefinedCounts,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualOpenQueries,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualWake,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualRefinementControls,
  Mettapedia.Languages.MeTTa.Relay]
