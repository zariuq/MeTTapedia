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
import Mettapedia.Logic.ModalMuCalculusDiagnosis
import Mettapedia.Logic.CompactTraceDiagnosis
import Mettapedia.Logic.PreparedTraceDiagnosis
import Mettapedia.SetTheory.Hyperuniverse.PositiveInclusion
import Mettapedia.SetTheory.Hyperuniverse.FiniteScreens
import Mettapedia.SetTheory.Hyperuniverse.BoundedRefinement
import Mettapedia.SetTheory.Hyperuniverse.Partition
import Mettapedia.GSLT.Logic.MaterialPerspectives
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
import Mettapedia.Languages.MeTTa.ContextualTransform.RetainedPath
import Mettapedia.Languages.MeTTa.Relay.HelperIdentification
import Mettapedia.Languages.MeTTa.Relay.ReturnedEvidence
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
import Mettapedia.Languages.MeTTa.Relay.ReturnedEquations
import Mettapedia.Languages.MeTTa.Relay.LinkedArithmetic
import Mettapedia.Algebra.NaturalPolynomialComparison
import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaIndexedConjunction
import Mettapedia.Languages.MeTTa.Relay.AutomaticMethod
import Mettapedia.Languages.MeTTa.Relay.AllResults
import Mettapedia.Languages.MeTTa.Relay.RequestPublication
import Mettapedia.Languages.MeTTa.Relay.RequestOutcomes
import Mettapedia.Languages.MeTTa.Relay.RequestPrefixes
import Mettapedia.Languages.MeTTa.Relay.RequestRanks
import Mettapedia.Languages.MeTTa.Relay.RequestCoverage
import Mettapedia.Languages.MeTTa.Relay.LivePolicy
import Mettapedia.Languages.MeTTa.Relay.PolicyObjection
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.PathAction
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
import Mettapedia.Languages.MeTTa.Relay.VectorSpecialization
import Mettapedia.Languages.MeTTa.Relay.Induction

open Lean Elab Command

run_cmd do
  for n in (← getEnv).header.moduleNames do
    if (`Mettapedia.Validation).isPrefixOf n || (`Mettapedia.Tools.Formats).isPrefixOf n then
      throwError "Unexpected import in Relay theory: {n}"

#audit_standard_axioms [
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
  Mettapedia.Machines.VersionedValidation.DeferredStep,
  Mettapedia.CategoryTheory.SelectionUnderSubstitution,
  Mettapedia.Machines.DependentInspection,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccess,
  Mettapedia.Machines.ReadOnlyQuery.RetainedAppend,
  Mettapedia.Languages.MeTTa.ContextualTransform.RetainedPath,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription,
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
  Mettapedia.Languages.MeTTa.Relay]
