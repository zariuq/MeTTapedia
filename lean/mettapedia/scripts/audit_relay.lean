import Lean
import Mettapedia.Tools.AuditStandardAxioms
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
  Mettapedia.ProbabilityTheory.IntervalSelection,
  Mettapedia.PLN.Comparisons.BinaryScreening,
  Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts,
  Mettapedia.Algebra.IntegralQuadraticTest,
  Mettapedia.ProbabilityTheory.QuantumProbability.CoherentRecords,
  Mettapedia.Coalgebra.StreamCycle,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionAddresses,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundTables,
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.FamilyVectorComputations,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundResources,
  Mettapedia.Machines.DependentFold,
  Mettapedia.Languages.MeTTa.Relay]
