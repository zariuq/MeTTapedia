module

public import Mettapedia.Algorithms.Retrieval.BatchedQueryMerge
public import Mettapedia.Machines.Resources.CappedAdmission
public import Mettapedia.Machines.Resources.KeptDerivations
public import Mettapedia.Machines.Resources.RepairedDerivations
public import Mettapedia.Machines.Resources.UncertainDerivations
public import Mettapedia.Machines.Resources.NestedAdmission
public import Mettapedia.Machines.ReadOnlyQuery.RecursiveQuestions
public import Mettapedia.Languages.GuardedAtomRule
public import Mettapedia.Languages.MeTTa.PrimeComparisons.StudyBuild
public import Mettapedia.Languages.FiniteChoice
public import Mettapedia.Machines.Cursor.SharedFactorCost
public import Mettapedia.Machines.Cursor.ProducerOccurrenceLog
public import Mettapedia.Languages.MeTTa.PeTTa.TableReuse
public import Mettapedia.GSLT.Core.StepFree
public import Mettapedia.TypeTheory.Models.RevisionedFamilies
public import Mettapedia.Languages.LazyArithPair.Semantics
public import Mettapedia.Logic.ProofSearch
public import Mettapedia.Logic.Function.EventualStability
public import Mettapedia.Machines.DeterministicTail
public import Mettapedia.Machines.FinitePullProducer
public import Mettapedia.Machines.RememberedSetTrace
public import Mettapedia.Data.List.OrderedOccurrenceCursor
public import Mettapedia.Logic.Unification.BinaryPatternViews
public import Mettapedia.GSLT.Core.OrderedQueryCompilation
public import Mettapedia.GSLT.LanguageDef.GroundDenseQueryCompilation
public import Mettapedia.Logic.Query.Coverage
public import Mettapedia.Logic.Query.MultisetAscription
public import Mettapedia.OSLF.Framework.ReductionViewIndexedModalities
public import Mettapedia.OSLF.Framework.GeneratedDependentNativeQualification
public import Mettapedia.OSLF.Framework.OrdinaryFoundation
public import Mettapedia.TypeTheory.UniverseLevel.ZFSetInterpretation
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
public import Mettapedia.TypeTheory.CompositionalRelationLifting
public import Mettapedia.TypeTheory.AccessibleRecursion
/-
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

# Mettapedia - Encyclopedia of Formalized Mathematics

A comprehensive formalization of mathematics across multiple domains,
inspired by Wikipedia's breadth and Metamath's rigor.

## Project Structure

- **GraphTheory/**: Graph theory (Bondy & Murty, Diestel)
- **ProbabilityTheory/**: Probability theory (Kolmogorov, Billingsley, Durrett)
- **SetTheory/**: Set theory foundations
- **Combinatorics/**: Combinatorial mathematics
- **NumberTheory/**: Number theory
- **Topology/**: Topological spaces
- **Algebra/**: Algebraic structures
- **Logic/**: Mathematical logic
- **Analysis/**: Real and complex analysis

## Tools

- **LeanHammer**: ATP integration (Zipperposition prover)
- **Mathlib**: Lean's standard math library

-/

-- Graph Theory: Mathlib-facing declarative foundations and proved
-- Hamiltonicity degree conditions.
public import Mettapedia.GraphTheory.Basic
public import Mettapedia.GraphTheory.Hamiltonicity
public import Mettapedia.GraphTheory.Representation
public import Mettapedia.GraphTheory.Walk
public import Mettapedia.GraphTheory.FiniteReachability
public import Mettapedia.GraphTheory.RotationSystem
public import Mettapedia.GraphTheory.EdgeColoring.Tables
public import Mettapedia.GraphTheory.EdgeColoring.IncompletableTrail
public import Mettapedia.GraphTheory.OddDegree
public import Mettapedia.GraphTheory.Metric
public import Mettapedia.GraphTheory.Bipartite
public import Mettapedia.GraphTheory.MaxCut
public import Mettapedia.GraphTheory.PathsCycles
public import Mettapedia.GraphTheory.Connectivity
public import Mettapedia.GraphTheory.Trees
public import Mettapedia.GraphTheory.Minors
public import Mettapedia.GraphTheory.Euler
public import Mettapedia.GraphTheory.Infinite
public import Mettapedia.GraphTheory.Ramsey
public import Mettapedia.GraphTheory.Matching
public import Mettapedia.GraphTheory.Mycielski
public import Mettapedia.GraphTheory.GreedyColoring

-- Combinatorics
public import Mettapedia.Combinatorics

-- Group Theory
public import Mettapedia.GroupTheory

-- Probability Theory
public import Mettapedia.ProbabilityTheory.Basic
public import Mettapedia.ProbabilityTheory.MarkovChain
public import Mettapedia.ProbabilityTheory.NormalNumbers.Borel
public import Mettapedia.Algorithms.Retrieval
public import Mettapedia.ProbabilityTheory.Moments
public import Mettapedia.ProbabilityTheory.Exchangeability
public import Mettapedia.ProbabilityTheory.Cox
public import Mettapedia.ProbabilityTheory.ImpreciseProbability
public import KnuthSkilling.Overview
public import Mettapedia.ProbabilityTheory.Hypercube.KnuthSkilling
public import Mettapedia.ProbabilityTheory.OptimalTransport

-- Probability Theory: outside-closure cluster promoted to the verified core at
-- Lean 4.31.  Each module below compiles cleanly, is genuinely `sorry`-free, and
-- is axiom-clean (`#print axioms` ⊆ {propext, Classical.choice, Quot.sound}).
-- (Modules in this cluster with genuine 4.31 proof-level breakage are NOT imported
--  anywhere yet — they stay outside-closure pending repair; they cannot enter the
--  WIP tier either, since that tier must still compile error-free.)
public import Mettapedia.ProbabilityTheory.CommonFoundations
public import Mettapedia.ProbabilityTheory.Common.CombinationRule
public import Mettapedia.ProbabilityTheory.Common.Lattice
public import Mettapedia.ProbabilityTheory.Common.LatticeSummation
public import Mettapedia.ProbabilityTheory.Structures.Valuation.Basic
public import Mettapedia.ProbabilityTheory.Foundations.Distributions.ProbDist
public import Mettapedia.ProbabilityTheory.MeasureBridge
public import Mettapedia.ProbabilityTheory.Unified
public import Mettapedia.ProbabilityTheory.BayesianNetworks.CPTLearning
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DSeparation
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingSchedule
public import Mettapedia.ProbabilityTheory.BayesianNetworks.MessagePassingLiterature
public import Mettapedia.ProbabilityTheory.FreeProbability.NoncrossingPartitions
public import Mettapedia.ProbabilityTheory.FreeProbability.NoncrossingPairings
public import Mettapedia.ProbabilityTheory.HigherOrderProbability.GiryMonad
public import Mettapedia.ProbabilityTheory.HigherOrderProbability.KyburgFlattening
public import Mettapedia.ProbabilityTheory.QuantumProbability
public import Mettapedia.ProbabilityTheory.FiniteGuessing
public import Mettapedia.ProbabilityTheory.StoppedObservationGSLT
public import Mettapedia.ProbabilityTheory.AccruedStoppingCost
public import Mettapedia.ProbabilityTheory.Hypercube.CentralQuestionCounterexample
public import Mettapedia.ProbabilityTheory.Hypercube.Examples
public import Mettapedia.ProbabilityTheory.Hypercube.NovelTheories
public import Mettapedia.ProbabilityTheory.Hypercube.OperationalSemantics
public import Mettapedia.ProbabilityTheory.Hypercube.PLNEvidencePointer
public import Mettapedia.ProbabilityTheory.Hypercube.StayWellsConstruction
public import Mettapedia.ProbabilityTheory.Hypercube.UnifiedTheory

-- Previously-held-back ProbabilityTheory cluster, repaired in place for Lean 4.31 and
-- now folded in.  The breakage was the mechanical transparency set: `simp`/`simpa`
-- run at `.reducible` since 4.31 (→ projection/synonym-defeq mismatches closed with
-- `simpa … using!`, term/`show` mode, or explicit `rw`-in-hypothesis), `def`s no longer
-- unfolding for anonymous constructors, plus mathlib renames (`Finset.not_mem_empty`→
-- `notMem_empty`, `Finset.sum_eq_add_sum_diff_singleton`→`…sum_eq_add_sum_sdiff_singleton_of_mem`,
-- `HasCompl`→`Compl`), the ambient zero-argument `zero_le` (→ `bot_le`), the flipped
-- `add_lt_add_left/right` convention (→ `gcongr`), and `_root_.`-qualifying the
-- KnuthSkilling-external `FactorGraph`/`Valuation` in the `KSFactorGraph` bridge.
-- The three aggregators pull in the whole repaired Bayesian-network / belief-function /
-- hypercube-semantics subtrees transitively.
public import Mettapedia.ProbabilityTheory.AssociativityTheorem
public import Mettapedia.ProbabilityTheory.BayesianNetworks
public import Mettapedia.ProbabilityTheory.BeliefFunctions
public import Mettapedia.ProbabilityTheory.Hypercube
public import Mettapedia.GSLT.Compilation.FiniteInference.MeasuredMarkovPassage
public import Mettapedia.ProbabilityTheory.QuantumProbability.RepeatedDetectionControls
public import Mettapedia.GSLT.Compilation.FiniteInference.FocalFirstPassage
public import Mettapedia.GSLT.Compilation.FiniteInference.GaussianFirstPassage
public import Mettapedia.GSLT.Compilation.FiniteInference.RectangularReach
public import Mettapedia.GSLT.Compilation.FiniteInference.RetryProcess
public import Mettapedia.GSLT.Compilation.FiniteInference.ReachableFirstPassage
public import Mettapedia.GSLT.Compilation.FiniteInference.MullerObservationLaw
public import Mettapedia.GSLT.Compilation.FiniteInference.TemporalVerdictControls
public import Mettapedia.GSLT.Compilation.FiniteInference.EndedStochasticObservation
public import Mettapedia.GSLT.Compilation.FiniteInference.RecurrenceControls
public import Mettapedia.GSLT.Compilation.FiniteInference.RectangularStopping
public import Mettapedia.ProbabilityTheory.UnifiedProbabilityBridge

-- Measure Theory
public import Mettapedia.MeasureTheory.FromSymmetry
public import Mettapedia.MeasureTheory.Integration

-- Quantum Theory
public import Mettapedia.QuantumTheory.FromSymmetry

-- Algebra
public import Mettapedia.Algebra.PrimeDecomposition
public import Mettapedia.Algebra.QuantaleWeakness
public import Mettapedia.Algebra.TemporalQuantale
public import Mettapedia.Algebra.Collections.Folds
public import Mettapedia.Algebra.Collections.Rest
public import Mettapedia.Algebra.AsymptoticSpectrum.Tables
public import Mettapedia.Algebra.AsymptoticSpectrum.Freshness
public import Mettapedia.Algebra.AsymptoticSpectrum.LatentContexts
public import Mettapedia.Algebra.AsymptoticSpectrum.Flattening
public import Mettapedia.Algebra.AsymptoticSpectrum.Prices
public import Mettapedia.Algebra.AsymptoticSpectrum.Spectrum
public import Mettapedia.Algebra.AsymptoticSpectrum.Inference
public import Mettapedia.Algebra.AsymptoticSpectrum.Euclidean
public import Mettapedia.Algebra.Collections.Unification
public import Mettapedia.Algebra.Collections.CanonicalForm
public import Mettapedia.Algebra.Collections.SupportObservation
public import Mettapedia.Algebra.Collections.JoinsByParts
public import Mettapedia.Algebra.QuadraticAlgebras
public import Mettapedia.GSLT.LanguageDef.HyperoperationModule

-- Universal algebra: equational logic, models, and the separation of terms by finite models
public import Mettapedia.UniversalAlgebra

-- Category Theory (Hypercube/OSLF framework for quantales)
public import Mettapedia.CategoryTheory.FuzzyFrame
public import Mettapedia.CategoryTheory.NondeterminismProbability
public import Mettapedia.CategoryTheory.SchedulerResolution
public import Mettapedia.CategoryTheory.LambdaTheory
public import Mettapedia.CategoryTheory.PLNInstance
public import Mettapedia.PLN.Bridges.CategoryTheory.EvidenceFibration
public import Mettapedia.CategoryTheory.PLNTerms
public import Mettapedia.CategoryTheory.ModalTypes
public import Mettapedia.CategoryTheory.Hypercube
public import Mettapedia.CategoryTheory.PLNSemiringQuantale
public import Mettapedia.CategoryTheory.GeneralizedOpenMaps

-- Information theory (combinatorial bounds)
public import Mettapedia.InformationTheory.BinomialEntropy
public import Mettapedia.InformationTheory.RelationStoreFloors
public import Mettapedia.InformationTheory.RelationStoreKolmogorov
public import Mettapedia.InformationTheory.RelationStorePrefixFloor
public import Mettapedia.InformationTheory.RelationStoreRentOrBuy
public import Mettapedia.InformationTheory.RelationStoreVariantKeys
public import Mettapedia.InformationTheory.RelationStoreEliasFano

-- Machine learning
public import Mettapedia.MachineLearning

-- Computability
public import Mettapedia.Computability.KolmogorovComplexity.Basic
-- import Mettapedia.Computability.KolmogorovComplexity.Prefix  -- WIP (Phase 2)

-- Arithmetical Hierarchy (Grain of Truth - Phase 1)
public import Mettapedia.Computability.ArithmeticalHierarchy.Basic
public import Mettapedia.Computability.ArithmeticalHierarchy.Closure
public import Mettapedia.Computability.ArithmeticalHierarchy.PolicyEncoding
public import Mettapedia.Computability.ArithmeticalHierarchy.PolicyClasses

-- OSLF (Operational Semantics of Lambda-based Formalisms)
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.PresentMoment
-- Derived replication/restriction operational layer.  Repaired for the Lean
-- 4.31 `simp`/`dsimp`-at-`.reducible` transparency change (`simpa using! h` for
-- defeq-but-not-reducibly-equal match/`congrFun` closers; the `CoreCanonical`
-- conservativity bridge — `CoreCanonical p := hasDerivedHead p = false` — closed
-- by `subst; exact` instead of relying on `simp` to unfold the plain `def`).
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedRepNu
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocationGuessing
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocationRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.All

-- Taxonomy migration ledger
public import Mettapedia.TaxonomyMigrationLedger

-- Knowledge representation
public import Mettapedia.KR

-- Logic
public import Mettapedia.Logic.Relation.Normalization
public import Mettapedia.Logic.Relation.NormalizationExamples
public import Mettapedia.Logic.Relation.PathConfluence
public import Mettapedia.Logic.Relation.PathConfluenceExamples
public import Mettapedia.Logic.Relation.DecodedPath
public import Mettapedia.Logic.Relation.FiniteReachability
public import Mettapedia.Logic.Relation.ReachabilitySummary
public import Mettapedia.Logic.Prolog
public import Mettapedia.Logic.Relation.NormalFormDecision
public import Mettapedia.Logic.Relation.CommutativeTerms
public import Mettapedia.Logic.Relation.SchematicPresentation
public import Mettapedia.Logic.WorldModel
public import Mettapedia.Logic.WorldModel.DefiniteViews.Withdrawal
public import Mettapedia.Logic.WorldModel.DefiniteViews.Entropy
public import Mettapedia.Logic.WorldModel.DefiniteViews.Undecided
public import Mettapedia.Logic.WorldModel.DefiniteViews.Tradeoff
public import Mettapedia.Logic.WorldModel.DefiniteViews.ExchangeLine
public import Mettapedia.Logic.WorldModel.DefiniteViews.HiddenWorld
public import Mettapedia.Logic.WorldModel.DefiniteViews.Reconstruction
public import Mettapedia.Logic.WorldModel.DefiniteViews.PrivateMemory
public import Mettapedia.Logic.WorldModel.DefiniteViews.OpenGroups
public import Mettapedia.Logic.WorldModel.DefiniteViews.ArmedSites
public import Mettapedia.Logic.WorldModel.DefiniteViews.PermittedMemory
public import Mettapedia.Logic.WorldModel.DefiniteViews.Shares
public import Mettapedia.Logic.WorldModel.DefiniteViews.ShortestWalk
public import Mettapedia.Logic.WorldModel.DefiniteViews.Credence
public import Mettapedia.Logic.WorldModel.DefiniteViews.PublicRecord
public import Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGameOfReports
public import Mettapedia.Computability.EffectivelyClosed.SixQuestions
public import Mettapedia.Computability.EffectivelyClosed.LimitAnswers
public import Mettapedia.Computability.EffectivelyClosed.Chance
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.RevisedAnswers
public import Mettapedia.Logic.EvidenceKinds
public import Mettapedia.Logic.MarkovLogicIndividuationBridge
public import Mettapedia.Logic.MarkovLogicLocalQueryApproximation
public import Mettapedia.Logic.GunkyMereology
public import Mettapedia.Logic.StoneGunkDuality
public import Mettapedia.Logic.Metaphysics
public import Mettapedia.Logic.Arithmetic
public import Mettapedia.Logic.LawsOfForm
public import Mettapedia.Logic.TheoryModel
public import Mettapedia.Logic.GrothendieckInstitution
public import Mettapedia.Logic.InstitutionBorrowing
public import Mettapedia.Logic.TheoroidalComorphism
public import Mettapedia.Logic.HOL.PropositionalSliceRoutes
public import Mettapedia.GSLT.LanguageDef.TheoryGraphProofTransport
public import Mettapedia.Logic.Diagonal
public import Mettapedia.Logic.Propositions
public import Mettapedia.Logic.NonPerception
public import Mettapedia.Logic.NonPerception.Instances
public import Mettapedia.Logic.SaturatedModels
public import Mettapedia.GSLT.LanguageDef.BootstrapCell
public import Mettapedia.UniversalAI.SolomonoffPrior
public import Mettapedia.UniversalAI.UniversalMachineBoundary
public import Mettapedia.UniversalAI.IncrementalCompressionBridge
public import Mettapedia.UniversalAI.OpenEndedCompressionBridge
public import Mettapedia.Computability.KolmogorovComplexity.KraftChaitinStream
public import Mettapedia.Computability.KolmogorovComplexity.KraftChaitinEffective
public import Mettapedia.Computability.KolmogorovComplexity.SaturatedKraftChaitin
public import Mettapedia.Computability.KolmogorovComplexity.DyadicThresholdCoding
public import Mettapedia.Computability.KolmogorovComplexity.DiscreteSemimeasureCoding
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalOutputSemimeasure
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalLowerChainRule
public import Mettapedia.Computability.KolmogorovComplexity.EffectiveConditionalChainRule
public import Mettapedia.Computability.KolmogorovComplexity.EffectiveContainmentRepair
public import Mettapedia.UniversalAI.SolomonoffInduction
public import Mettapedia.UniversalAI.SolomonoffMeasure
public import Mettapedia.UniversalAI.UniversalPrediction
public import Mettapedia.PLN.TruthValues.PLNDistributional
public import Mettapedia.PLN.RuleFamilies.Temporal
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNFrechetBounds
public import Mettapedia.PLN.RuleFamilies.QuantaleSemantics.PLNQuantaleConnection
public import Mettapedia.PLN.RuleFamilies.QuantaleSemantics.PLNQuantaleDivergence
public import Mettapedia.PLN.Bridges.CategoryTheory.PLNEnrichedCategory
public import Mettapedia.PLN.Bridges.KR
public import Mettapedia.PLN.Evidence.BinaryEvidence
public import Mettapedia.PLN.Evidence.PLN_KS_Bridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeductionComposition
public import Mettapedia.CategoryTheory.GeneralizedOpenMaps.Weighted
public import Mettapedia.OSLF.Bridges.CategoryTheory.OpenMap
public import Mettapedia.OSLF.Bridges.CategoryTheory.OpenMapRegression
public import Mettapedia.PLN.Bridges.HOL.PLNWorldModelHOLCore
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelFOL
public import Mettapedia.PLN.Bridges.HOL.PLNWorldModelHOLCompleteness
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLCompletenessControls
public import Mettapedia.PLN.Bridges.HOL.DefinableCuts.CountingControls
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelFOLCompleteness
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelSetTheoryBridge
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelSetTheoryBridgeRegression
public import Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelTwoSortBridge
public import Mettapedia.PLN.WorldModel.WorldModelInstitution
public import Mettapedia.PLN.Bridges.CategoryTheory.WorldModel.PLNWorldModelHyperdoctrine
public import Mettapedia.PLN.Bridges.CategoryTheory.WorldModel.PLNWorldModelCategoricalBridge
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelNeighborhoodConsequence
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeCompleteness
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeCompletenessControls
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeNeighborhoodEmbedding
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeNeighborhoodCanonical
public import Mettapedia.PLN.Bridges.Logic.WorldModel.PLNWorldModelKripkeWeighted
public import Mettapedia.KR.ConceptGeometry.AbstractInheritance
public import Mettapedia.KR.ConceptGeometry.Bridges
public import Mettapedia.NARS
public import Mettapedia.Evidence
public import Mettapedia.Cybernetics
public import Mettapedia.Enactive
public import Mettapedia.FoundationalMeaning.Autonomy
public import Mettapedia.FoundationalMeaning.ReflectionByEvidence
public import Mettapedia.PLN.WorldModel.Experiment
-- PLN confidence/strength/ITV characterization tower (finite + infinite:
-- Ising/Gibbs/DLR and i.i.d. de Finetti).  `PLNTruthTheoryIndex` is the
-- proof-carrying crown index (headline package `plnTruthTheoryPackage`).
public import Mettapedia.PLN.TruthValues.PLNTruthTheoryIndex

-- Universal AI (Hutter Chapters 2-7)
public import Mettapedia.UniversalAI.SimplicityUncertainty
public import Mettapedia.UniversalAI.BayesianAgents
public import Mettapedia.UniversalAI.OptimalityBoundary
public import Mettapedia.UniversalAI.ProblemClasses
public import Mettapedia.UniversalAI.TimeBoundedAIXI
public import Mettapedia.UniversalAI.Omega

-- Value Under Ignorance (Wyeth & Hutter 2025)
public import Mettapedia.UniversalAI.ValueUnderIgnorance

-- Multi-Agent RL Framework (Grain of Truth - Phase 2)
public import Mettapedia.UniversalAI.MultiAgent.JointActions
public import Mettapedia.UniversalAI.MultiAgent.Environment
public import Mettapedia.UniversalAI.MultiAgent.Policy
public import Mettapedia.UniversalAI.MultiAgent.Value
public import Mettapedia.UniversalAI.MultiAgent.BestResponse
public import Mettapedia.UniversalAI.MultiAgent.Nash
public import Mettapedia.UniversalAI.MultiAgent.Examples
public import Mettapedia.UniversalAI.MultiAgent.TwoActionGames

-- Brouwer's fixed-point theorem for cubes, by Kuhn's combinatorial lemma
public import Mettapedia.Combinatorics.Kuhn.Parity
public import Mettapedia.Combinatorics.Kuhn.Operational
public import Mettapedia.Topology.BrouwerCube

-- Reflective oracles (Fallenstein, Taylor & Christiano; Leike, Taylor & Fallenstein)
public import Mettapedia.UniversalAI.ReflectiveOracles.Basic
public import Mettapedia.UniversalAI.ReflectiveOracles.FixedPoints
public import Mettapedia.UniversalAI.ReflectiveOracles.Controls
public import Mettapedia.UniversalAI.ReflectiveOracles.Machines
public import Mettapedia.PLN.Bridges.UniversalAI

-- Bayesian learning with a grain of truth (Leike's thesis, Chapters 5 and 7)
public import Mettapedia.UniversalAI.GrainOfTruth.Main

-- Bridge (connects geometry to probability/logic)
public import Mettapedia.Bridge.BitVectorEvidence

-- Languages
public import Mettapedia.Languages.MeTTa
public import Mettapedia.Languages.MeTTa.Translation.HEPeTTaOpenRecursive
public import Mettapedia.Languages.TuringMachine
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypeQueryGSLT
public import Mettapedia.Languages.MeTTa.PeTTa.CallGuardNativeKernel
public import Mettapedia.Languages.Megalodon.HenkinTypeFragment
public import Mettapedia.Languages.Megalodon.MathdataProofFormation
public import Mettapedia.Languages.Megalodon.TheoryAdmissionKernel
public import Mettapedia.Languages.Megalodon.TheoryAdmissionSequence
public import Mettapedia.Languages.Megalodon.MathdataMixedSubstitutionBoundary
public import Mettapedia.Languages.Megalodon.HenkinTermInterpretation
public import Mettapedia.Languages.Megalodon.HenkinTermSubstitution
public import Mettapedia.Languages.Megalodon.MathdataTypeFormation
public import Mettapedia.Languages.Megalodon.SourceTypeParameters
public import Mettapedia.Languages.Megalodon.HenkinTermTypeSubstitution
public import Mettapedia.Languages.Megalodon.HenkinEqualityInterpretation
public import Mettapedia.Languages.Megalodon.NativeEqualitySpecialization
public import Mettapedia.Languages.Megalodon.DefinitionEnvironmentBoundary
public import Mettapedia.Languages.Megalodon.HenkinDeltaInterpretation
public import Mettapedia.Languages.Megalodon.HenkinDeltaTyping
public import Mettapedia.Languages.Megalodon.HenkinDeltaSemantics
public import Mettapedia.Languages.Megalodon.NativeDefinitionModel
public import Mettapedia.Languages.Megalodon.NativeSupport
public import Mettapedia.Languages.Megalodon.EnvironmentDependency
public import Mettapedia.Languages.Megalodon.EnvironmentDependencyCheck
public import Mettapedia.Languages.Megalodon.NativeProofEnvironment
public import Mettapedia.Languages.Megalodon.NativeEnvironmentExtensionExamples
public import Mettapedia.Languages.Megalodon.HenkinErasureInversion
public import Mettapedia.Languages.Megalodon.HenkinTermStrengthening
public import Mettapedia.Languages.Megalodon.HenkinNormalizationSemantics
public import Mettapedia.Languages.Megalodon.HenkinNormalizationExamples
public import Mettapedia.Languages.Megalodon.HenkinTransitionInvariantProof
public import Mettapedia.Languages.Megalodon.HenkinProofSoundness
public import Mettapedia.Languages.Megalodon.HenkinProofSoundnessExamples
public import Mettapedia.Languages.Megalodon.HenkinTransitionInvariantImport
public import Mettapedia.Languages.Megalodon.ConversionElaboration
public import Mettapedia.Languages.Megalodon.NormalizationGrowth
public import Mettapedia.Languages.Megalodon.NormalizationSharing
public import Mettapedia.Logic.ProofCheckingResources
public import Mettapedia.Logic.InferenceKernelAtlas
public import Mettapedia.Logic.HOL.Syntax.PartialConstSubstitution
public import Mettapedia.Logic.HOL.ConstantSubstitutionSemantics
public import Mettapedia.Logic.HOL.TypeSubstitutionDerivation
public import Mettapedia.Logic.HOL.ProofSyntaxTypeSubstitution
public import Mettapedia.Logic.HOL.ContextualTrinity
public import Mettapedia.Logic.HOL.BetaNormalization
public import Mettapedia.Logic.HOL.ConversionTiers
public import Mettapedia.Logic.HOL.CheckableFragment
public import Mettapedia.Logic.HOL.Semantics.StandardTransport
public import Mettapedia.Logic.HOL.TermModel.HenkinCompletenessControls
public import Mettapedia.Logic.HOL.HeadlineWitnesses
public import Mettapedia.Logic.DDLPlus.FrameControls
public import Mettapedia.Logic.GovernanceReasoning.DTSControls
public import Mettapedia.Logic.HOL.TwoMembershipModels
public import Mettapedia.Logic.HOL.StandardSemanticsBubbles
public import Mettapedia.Logic.HOL.InstitutionTrinity
public import Mettapedia.Languages.HOLLight.RetainedElaboration
public import Mettapedia.Languages.HOLLight.IntensionalFloor
public import Mettapedia.Logic.HOL.ImpredicativeProofTranslation
public import Mettapedia.Logic.HOL.TypeSubstitutionSemantics
public import Mettapedia.Logic.HOL.TypeSubstitutionCompositionSemantics
public import Mettapedia.Logic.HOL.TypeSubstitutionModelCoherence
public import Mettapedia.Logic.HOL.FullDomainInstitution
public import Mettapedia.Logic.HOL.Semantics.LogicalRelationModel
public import Mettapedia.Logic.HOL.TypeDerivedSignatureExamples
public import Mettapedia.GSLT.LanguageDef.HOLTypeDerivedConsequence
public import Mettapedia.GSLT.LanguageDef.HOLFullDomainTheory
public import Mettapedia.Languages.Megalodon.PreambleFragmentVertical
public import Mettapedia.Languages.Megalodon.PreambleDependencyRestriction
public import Mettapedia.Languages.Megalodon.ReductionBubbleElaboration
public import Mettapedia.Languages.Megalodon.DirectedSearchGradedCheck
public import Mettapedia.Languages.Megalodon.RuleModuleBindings
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.TowerTheoryNode
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeRegularity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.DeclarationFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.FormationConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.BetaPreservation
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.FormationSensitiveMIL
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.FormationSensitiveMILElimination
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.FormationSensitiveMILEliminationIota
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeListDeclarations
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeList
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeListElimination
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeListEliminationPreservation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Examples.FormationSensitiveNativeListEliminationExamples
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeIdentity
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeRelatorElimination
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeRelatorEliminationPreservation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Examples.FormationSensitiveNativeRelatorEliminationExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AlgebraicParallelSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstantExpansion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.DefinitionalExpansion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.CheckedDefinitionalExpansion
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.TransparentRelatorExtension
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveDelta
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.DefinitionalExpansionExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SigmaConversionBoundary
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveProjection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveSubjectReduction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveSignaturePreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativePreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.FormationSensitivePreservationExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveDeclarationSpine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveTelescopeSpine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.FormationSensitiveDeclarationSpineExamples
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.FormationSensitiveMILArgumentRecovery
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.FormationSensitiveMILIotaPreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConversionConservativeExtension
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ConservativeConversion
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionCompletion
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionParallel
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionParallelSubstitution
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionParallelSpine
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionParallelCoherence
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionDevelopment
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionDevelopmentChain
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILConversionDevelopmentComplete
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.FormationSensitiveMILQualification
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionCode
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.DeclarationConversionCode
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.DeclarationAdmissionReplay
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionCodeDependencies
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILRootConversionCode
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeIndexedRootConversionCode
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeConversionChecking
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeRelatorRootConversionCode
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeRelatorConversionChecking
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionCompletion
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionParallel
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionParallelSubstitution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionParallelSpine
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionParallelCoherence
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionDevelopment
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionDevelopmentRelator
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionDevelopmentComplete
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeRelatorQualification
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveDependentComputation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.DependentComputation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveThunkComputation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ThunkComputation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationSemantics
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ScopedComputationExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedComputation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedComputationTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineLaws
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineAdmission
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.NeedMachineAdmission
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineTypingLaws
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineControlTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachinePreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ScopedNeedMachinePreservationExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedNaturalSemantics
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineRunSegments
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedNaturalMachineLaws
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedNaturalSoundness
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedNaturalReflection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedNaturalAdequacy
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.NeedNaturalAdequacy
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedMachineStackBoundary
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedImmediateDemand
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.NeedImmediateDemand
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedNeedComputationFunction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.NeedComputationFunction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedSyntax
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedTypedSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.PolarizedNeedTypingExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachineExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedEmbedding
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.PolarizedNeedDependentExecution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedRuntimeTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachineLocalTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachineHeapTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachinePreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.PolarizedNeedPreservationExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalSemantics
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachineRunSegments
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalMachineLaws
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalContinuation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalSoundness
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalMeaning
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalLocalReflection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalActionReflection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalProtocolReflection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalReflection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalAdequacy
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalEquations
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedEvaluationEquivalence
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedFunctionPassing
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedImmediateDemand
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedEquationBoundaries
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.PolarizedNeedNaturalExamples
public import Mettapedia.GSLT.LanguageDef.SortedABTRenaming
public import Mettapedia.GSLT.LanguageDef.SortedABTSubstitution
public import Mettapedia.GSLT.LanguageDef.SortedABTSubstitutionExamples
public import Mettapedia.Machines.BranchLocalNeed.DependentService
public import Mettapedia.Machines.BranchLocalNeed.AllocationBound
public import Mettapedia.Machines.BranchLocalNeed.LocalSteps
public import Mettapedia.Machines.BranchLocalNeed.LocalStepPaths
public import Mettapedia.Machines.BranchLocalNeed.Representation
public import Mettapedia.Machines.BranchLocalNeed.RepresentationRelation
public import Mettapedia.TypeTheory
public import Mettapedia.TypeTheory.ContextualDependentSequencing
public import Mettapedia.TypeTheory.ContextualKleisliAdjunction
public import Mettapedia.TypeTheory.ContextualKleisliProductBoundary
public import Mettapedia.TypeTheory.ContextualComputationAlgebra
public import Mettapedia.TypeTheory.ContextualComputationAlgebraProducts
public import Mettapedia.TypeTheory.ContextualAlgebraSequencing
public import Mettapedia.TypeTheory.ContextualThunkStrategy
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitivePresheafSemantics
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeJudgmentReplay
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeJudgmentReplayTransport
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeJudgmentReplayCoherence
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeJudgmentReplayFormation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeCheckedSubstitutionCategory
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Contextual.NativeCheckedJudgmentPresheaf
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeCheckedContextConversion
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeIntroductionComputationReplay
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativePrincipalComputationReplay
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Examples.NativeConvertedIntroductionControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeDeclarationSpineReplay
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeDeclarationSpineSubstitution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeBranchReturnComputation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeBranchReturnExecution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeBranchReturnControls
public import Mettapedia.Data.Fin.OptionSequence
public import Mettapedia.Data.List.FiniteLookup
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeStructuralCertificateProposal
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeRecursiveSchemaCertificates
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeRecoveredArguments
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativePayloadSchemaCompilation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeRecursiveRootComputation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeDeclaredRootExecution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Examples.NativeDeclaredRootControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeDependentCongruence
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeContextualComputationReplay
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeContextualComputationCompleteness
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Examples.NativeContextualComputationControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeCheckedPathExecution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeCheckedPathControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeConversionPaths
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeParallelReceiptSubstitution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeParallelReceiptControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeParallelReceiptPaths
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeParallelReceiptJoinControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeConversionComponentsControls
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeCheckedBinderAlignment
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveDependencies
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveRestriction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.FormationSensitiveRestrictionExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.FormationSensitiveRestrictionPreservation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.FormationSensitiveHOLInterface
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.HOLImpredicativeRepresentation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.HOLDefinitionAdmission
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.HOLImpredicativeProofCompilation
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.HOL.HOLDependentProofExecution
public import Mettapedia.Languages.GF.GFWMConnections
public import Mettapedia.Languages.GF.GFWMConnectionsRegression
public import Mettapedia.Languages.GF.GFWMObligationAdapter
public import Mettapedia.Languages.GF.GFWMObligationAdapterRegression
public import Mettapedia.Languages.GF.GFToFOLSetBridge
public import Mettapedia.Languages.GF.GFToFOLSetBridgeRegression
public import Mettapedia.Conformance.HECoreFiles
public import Mettapedia.Conformance.SimpleHE
public import Mettapedia.Conformance.SimplePeTTa

-- Examples
public import Mettapedia.Examples.SymmetricMeasures
public import Mettapedia.Examples.PLN
public import Mettapedia.PLN.Bridges.GSLT.PeTTaTypedPLNNativeBridge

-- 100 Creative Proofs
public import Mettapedia.HundredProofs

-- Hyperseed exploration/closure layer
public import Mettapedia.Hyperseed

-- Cognitive architecture: MetaMo / OpenPsi / MicroPsi / Bridges / Values (axiom-free strands)
public import Mettapedia.CognitiveArchitecture

-- GodelClaw (Oruži cognitive architecture) is NOT imported here: its full
-- transitive closure pulls in `Logic.MarkovLogic*` modules that still have genuine
-- 4.31 proof-level breakage (a follow-up round fixes those in place and adds it).

-- Henkin (1950): "Completeness in the Theory of Types"
public import Mettapedia.Logic.HOL.Henkin1950

-- The Navier--Stokes research lane remains available under
-- `Mettapedia.FluidDynamics`, but is intentionally outside the default build.

-- Ethics: FOET / Gewirth PGC / value-attribution + DDLPlus governance bridges
public import Mettapedia.Ethics

-- ============================================================================
-- Computability/  (arithmetical hierarchy · Kolmogorov complexity · Hutter
-- computability · Cantor space · oracle/probabilistic machines)
-- ============================================================================
-- These build at Lean 4.31.  Some carry pre-existing in-place `sorry`s.
-- `LocalityObstruction`/`AsymmetryBudgetObstruction` are repaired for the Lean
-- 4.31 `.reducible`-transparency change (mass/benchmark wrapper `def`s marked
-- `@[reducible]`; one projection-defeq `simpa … using` → `using!`), and the
-- `ProbabilisticTM` `zero_le _` → `bot_le` (the ambient `zero_le` became a
-- zero-argument term).
public import Mettapedia.Computability.ArithmeticalHierarchy.Level3
public import Mettapedia.Computability.CantorSpace
public import Mettapedia.Computability.HutterComputability
public import Mettapedia.Computability.HutterComputabilityClosure
public import Mettapedia.Computability.HutterComputabilityENNReal
public import Mettapedia.Computability.HutterComputabilityRational
public import Mettapedia.Computability.RationalApproximationBridge
public import Mettapedia.Computability.PartialEvaluation
public import Mettapedia.Computability.PartialEvaluationTransformation
public import Mettapedia.Computability.InterpreterMediatedSpecialization
public import Mettapedia.Computability.KolmogorovComplexity.Conditional
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalInterpreter
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalPlainComplexity
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalPlainPrefix
public import Mettapedia.Computability.KolmogorovComplexity.CompressiveFeature
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalChainRule
public import Mettapedia.Computability.KolmogorovComplexity.ConditionalPrefixBridge
public import Mettapedia.Computability.KolmogorovComplexity.ContainmentRepair
public import Mettapedia.Computability.KolmogorovComplexity.DirectionalInformation
public import Mettapedia.Computability.KolmogorovComplexity.Prefix
public import Mettapedia.Computability.KolmogorovComplexity.PrefixComplexity
public import Mettapedia.Computability.KolmogorovComplexity.SelfDelimitingCode
public import Mettapedia.Computability.KolmogorovComplexity.Uncomputability
public import Mettapedia.Computability.ProbabilisticTM
public import Mettapedia.Computability.ProbabilisticTMRefined
-- The P versus NP research lane remains available under
-- `Mettapedia.Computability.PNP`, but is intentionally outside the default build.

-- ============================================================================
-- GSLT/  (Graph-of-Synchronization-Trees: core · graph theory · logic · topos ·
-- causality/trace · weight-cost dynamics · the non-Interactive Meredith modules ·
-- assembly theory)
-- ============================================================================
-- These build at Lean 4.31.  `Causality/SyncTree`, `Dynamics/ExtendedHML`,
-- `Dynamics/PathIntegral`, and `Synthesis/MainConservation` are now repaired for the
-- 4.31 transparency / stricter-elaboration changes (dotted-name resolution via
-- `namespace GSLT`; `▸`-motive, `simp`-vs-defeq on the `VectorialAccount` synonym, and
-- anonymous-constructor unfolds done in term/`show`/`unfold` mode; phantom-`A`
-- instance and missing `[HasMinimalContexts S]` / `{k}` binders supplied; one genuine
-- bisimulation-symmetry proof completed) and imported below.
-- `Life/ReplicationFixedPoint` and the `Meredith/Interactive*` modules were held out
-- last round only because they depend on the `Languages/` cluster (`DerivedRepNu` /
-- `MultiStep` / `SemanticSubstitution`).  That dependency is now repaired for the 4.31
-- transparency change, so all four are folded in below.  `ReplicationFixedPoint`'s own
-- code needed no fix; `InteractiveGSLT` / `InteractiveCostBridge` each needed the
-- `simpa using! h` transparency churn-fix at the defeq-closing sites.
public import Mettapedia.GSLT.Core.GSLT
public import Mettapedia.GSLT.Core.MultiRewrite
public import Mettapedia.GSLT.Core.MultiRewrite.Comm
public import Mettapedia.GSLT.Core.WriterGSLT
public import Mettapedia.GSLT.Core.AnnotatedHornLeastModel
public import Mettapedia.GSLT.Weighting.ClauseNormalForm
public import Mettapedia.GSLT.Dynamics.DecorationInstances
public import Mettapedia.GSLT.Amplitude
public import Mettapedia.GSLT.Compilation.FiniteInference
public import Mettapedia.GSLT.Compilation.HaltDeclarations
public import Mettapedia.GSLT.Compilation.RepresentativeSearch
public import Mettapedia.GSLT.Compilation.SortCheckingPolicies
public import Mettapedia.GSLT.Compilation.OpenSortCallReadback
public import Mettapedia.GSLT.Compilation.OpenSortCheckingControls
public import Mettapedia.GSLT.Compilation.RegularStoppingQueries
public import Mettapedia.GSLT.Compilation.DemandMembershipVerdict
public import Mettapedia.GSLT.Compilation.StoppingLogic
public import Mettapedia.GSLT.Compilation.AuthoredProcessCorrespondence
public import Mettapedia.GSLT.Compilation.ModuleCompilerAudit
public import Mettapedia.GSLT.Compilation.DerivedEvaluatorAudit
public import Mettapedia.GSLT.Compilation.ResolverAudit
public import Mettapedia.GSLT.Compilation.CommittedTemporalQueries
public import Mettapedia.GSLT.Compilation.MaximalCommitExecutions
public import Mettapedia.GSLT.Compilation.ModelPrefixTopology
public import Mettapedia.GSLT.Compilation.FiniteTemporalControls
public import Mettapedia.GSLT.Compilation.TemporalOpenWords
public import Mettapedia.GSLT.Compilation.FiniteQuotientSearch
public import Mettapedia.GSLT.Compilation.RepresentativeSearchLocalCoverage
public import Mettapedia.GSLT.Compilation.CollectionQuotientSearch
public import Mettapedia.GSLT.Compilation.CollectionQuotientSearchBags
public import Mettapedia.GSLT.Compilation.CollectionQuotientSearchRestrictions
public import Mettapedia.GSLT.Compilation.RestrictionQuotientSearchRegions
public import Mettapedia.GSLT.Compilation.RestrictionQuotientSearchSortedCapture
public import Mettapedia.GSLT.Compilation.AmbientQuotientSearchControls
public import Mettapedia.GSLT.Compilation.Hosting.All
public import Mettapedia.GSLT.Core.StopAtObservation
public import Mettapedia.GSLT.Core.StoppingMonitorControls
public import Mettapedia.GSLT.Core.StoppingMonitorErasure
public import Mettapedia.GSLT.Core.MultipleStoppingTargets
public import Mettapedia.GSLT.Contracts.PrefixObservation
public import Mettapedia.GSLT.Observation.DistinctStoppingQueries
public import Mettapedia.GSLT.Observation.CapturedProjectionAdmission
public import Mettapedia.GSLT.Coordination.AddressedCommits
public import Mettapedia.GSLT.Coordination.SignedWaveViews
public import Mettapedia.GSLT.Equations.EquationEpochs
public import Mettapedia.GSLT.Equations.RefinedStateExploration
public import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.PayloadBindingKeys
public import Mettapedia.Algebra.Collections.MultisetFoldSupport
public import Mettapedia.Algebra.Collections.ACUReplacement
public import Mettapedia.Algebra.Collections.ACReplacement
public import Mettapedia.Algebra.Collections.ACUGroundMatching
public import Mettapedia.Algebra.Collections.ACGroundMatching
public import Mettapedia.Machines.PropagationShards
public import Mettapedia.Machines.DeltaShards
public import Mettapedia.Languages.ProcessCalculi.Replication.FixedReplication
public import Mettapedia.Languages.ProcessCalculi.Replication.ReplicationQuotient
public import Mettapedia.Languages.ProcessCalculi.Replication.PersistentContacts
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.FundedPersistentContacts
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Paper.RhoParallelLayout
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Paper.RhoHereditaryLayout
public import Mettapedia.Languages.HOLLight.SourceTypeDefinitionAction
public import Mettapedia.Languages.HOLLight.SourceProducts
public import Mettapedia.Languages.HOLLight.SourceDisjunction
public import Mettapedia.Languages.HOLLight.SourceQuantifierExchangeControls
public import Mettapedia.Languages.HOLLight.DeclarationHistory
public import Mettapedia.Languages.HOLLight.SubstitutionProcedure
public import Mettapedia.Algorithms.Search.BinaryCost
public import Mettapedia.Algorithms.Search.RangeOrder
public import Mettapedia.Algorithms.Search.Enumeration
public import Mettapedia.Machines.OccurrenceKeyBoundedCodec
public import Mettapedia.GSLT.Core.StoppingConservativity
public import Mettapedia.GSLT.Core.StoppingObservationTransport
public import Mettapedia.GSLT.Core.StoppingWordTransport
public import Mettapedia.GSLT.Core.StoppingEventTraces
public import Mettapedia.GSLT.Core.PrefixVerdictComputability
public import Mettapedia.GSLT.Causality.StoppingTraceCuts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifierTheory
public import Mettapedia.GSLT.LanguageDef.OracleTraces
public import Mettapedia.GSLT.LanguageDef.OracleProgramsControls
public import Mettapedia.GSLT.LanguageDef.OracleProgramsInternal
public import Mettapedia.GSLT.LanguageDef.ContextualOperationArity
public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarationsControls
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.SourceRootSearch
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.LiteralScopeControls
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralProgramsCorpus
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenControls
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedFolds
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseModulo
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.OperationalExtension
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransformControls
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.AuthoredConstructorPlaces
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorNatVec
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCases
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairPhaseSearch
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundReachability
public import Mettapedia.GSLT.Core.ReservesSelfModel
public import Mettapedia.GSLT.LanguageDef.MultiRewriteExtension
public import Mettapedia.GSLT.LanguageDef.MultiRewriteJoin
public import Mettapedia.GSLT.LanguageDef.MultiRewriteSchematic
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTClassifyingCategory
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTExponentialObstruction
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTFunctionalHomPresheaf
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTSemanticFunctionObject
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTFunctionPredicate
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTClassifyingInterpretation
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTDisplayedDerivations
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTRepresentableProofs
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTDisplayedInterpretation
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTOpenSearchMachine
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTOccurrencePreservingInterpretation
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTOpenSearchModalAdequacy
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTOpenSearchModalInterpretation
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTLedgerPresheaf
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTLedgerDependentFamily
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTIndexedComprehensionBridge
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTPiVarianceBoundary
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTPresheafPiSubstitution
public import Mettapedia.TypeTheory.CategoryIndexedFamilyGeneralPi
public import Mettapedia.TypeTheory.CategoryIndexedFamilyGeneralPiBoundary
public import Mettapedia.TypeTheory.CategoryOfElementsBaseChangeIndexedBridge
public import Mettapedia.TypeTheory.PresheafPiIndexComparison
public import Mettapedia.TypeTheory.PresheafPiLimitComparison
public import Mettapedia.TypeTheory.PresheafPiEvaluationBaseChange
public import Mettapedia.TypeTheory.PresheafPiIndexedCwfBridge
public import Mettapedia.TypeTheory.DisplayedPresheafCwf
public import Mettapedia.TypeTheory.CwfYoneda
public import Mettapedia.TypeTheory.CwfYonedaCoherence
public import Mettapedia.TypeTheory.DisplayedPresheafSupport
public import Mettapedia.TypeTheory.DisplayedPresheafCwfIndexedComparison
public import Mettapedia.TypeTheory.DisplayedPresheafSigma
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTDisplayedPresheafSigmaRoute
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTDisplayedPresheafCwfBridge
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTExactLedgerTheoryTranslation
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTCanonicalRouteTrinity
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTIndependentSearch
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTLedgerProofRelevanceCanary
public import Mettapedia.GSLT.LanguageDef.HOLNativeAnchorExactLedgerTrinity
public import Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory.MILCheckedNativeListOpenSearchTrinity
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTInterpretationCanary
public import Mettapedia.GSLT.LanguageDef.MultiSortedCloneFiniteProducts
public import Mettapedia.OSLF.Syntax.StepsUpToDefinitions
public import Mettapedia.OSLF.Syntax.TermCloneCategoryComparison
public import Mettapedia.OSLF.Framework.MultiRewriteRely
public import Mettapedia.Languages.OpenTheory.OperationalGSLTAdequacy
public import Mettapedia.Languages.OpenTheory.WorldModelInterpretation
public import Mettapedia.Languages.OpenTheory.ReachabilitySemantics
public import Mettapedia.Languages.OpenTheory.EtaCompletenessHeyting
public import Mettapedia.Languages.OpenTheory.WorldModelQueryGSLT
public import Mettapedia.Languages.OpenTheory.WorldModelObservationalQuotient
public import Mettapedia.Languages.OpenTheory.WorldModelNativeEqualityBoundary
public import Mettapedia.Languages.OpenTheory.WMFreeSemanticModelBoundary
public import Mettapedia.Languages.OpenTheory.WMGeneratedFreeBoundary
public import Mettapedia.Languages.OpenTheory.BinderRenaming
public import Mettapedia.GSLT.Dedukti.DomainErasure
public import Mettapedia.GSLT.Dedukti.Apartness
public import Mettapedia.GSLT.Dedukti.RuleTyping
public import Mettapedia.GSLT.Dedukti.UncheckedSignature
public import Mettapedia.GSLT.Compilation.Correctness.AlikePlaces
public import Mettapedia.GSLT.Compilation.Correctness.LabelsAndHoles
public import Mettapedia.GSLT.Compilation.Correctness.PlacesInBags
public import Mettapedia.GSLT.Compilation.Correctness.PlacesOfScopedRules
public import Mettapedia.GSLT.Compilation.Correctness.MemberObservations
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
public import Mettapedia.GSLT.Logic.Conditions201202
public import Mettapedia.GSLT.Core.SpendLiftInterchange
public import Mettapedia.PLN.WorldModel.WMCalculusAdditiveReading
public import Mettapedia.OSLF.Framework.WMCalculusZeroBoundary
public import Mettapedia.OSLF.Framework.WMCalculusNativeOperationalSharing
public import Mettapedia.OSLF.Framework.WMCalculusNativeObservation
public import Mettapedia.OSLF.Framework.WMCalculusNativeObservationalEquality
public import Mettapedia.OSLF.Framework.WMCalculusNativeContextExample
public import Mettapedia.OSLF.Framework.WMCalculusNativeAnswers
public import Mettapedia.OSLF.Framework.WMCalculusNativeCapability
public import Mettapedia.OSLF.Framework.WMCalculusDependentCapabilitySubjectReduction
public import Mettapedia.OSLF.Framework.WMCalculusNativeCapabilityExample
public import Mettapedia.OSLF.Framework.WMCalculusNativeCapabilityTransport
public import Mettapedia.OSLF.Framework.WMCalculusCapabilityCategory
public import Mettapedia.OSLF.Framework.WMCalculusReadingMorphism
public import Mettapedia.OSLF.Framework.WMCalculusObservationalQuotient
public import Mettapedia.OSLF.Framework.WMCalculusReadingCategory
public import Mettapedia.OSLF.Framework.WMCalculusAnswerFunctor
public import Mettapedia.OSLF.Framework.WMCalculusFreeSemanticModel
public import Mettapedia.OSLF.Framework.WMCalculusGeneratedFreeReading
public import Mettapedia.OSLF.Framework.WMCalculusQuotientFunctor
public import Mettapedia.OSLF.Framework.WMCalculusRewriteCompletenessBoundary
public import Mettapedia.OSLF.Framework.WMCalculusEvidenceConversion
public import Mettapedia.OSLF.Framework.WMCalculusEvidenceConversionSorted
public import Mettapedia.OSLF.Framework.WMCalculusStructuralPresentation
public import Mettapedia.OSLF.Framework.WMCalculusNativeAuthoredConversion
public import Mettapedia.OSLF.Framework.WMCalculusBindingSignature
public import Mettapedia.OSLF.Framework.WMCalculusIntrinsicPresheafObservation
public import Mettapedia.OSLF.Framework.WMCalculusOccurrenceTrace
public import Mettapedia.OSLF.Framework.WMCalculusExecutableOccurrence
public import Mettapedia.OSLF.Framework.WMCalculusExecutableTrace
public import Mettapedia.OSLF.Framework.WMCalculusRedexPosition
public import Mettapedia.OSLF.Framework.WMCalculusGeneratedRely
public import Mettapedia.OSLF.Framework.WMCalculusSortedBoundary
public import Mettapedia.OSLF.Framework.WMCalculusOverlapSortedBoundary
public import Mettapedia.OSLF.Framework.WMCalculusScopeSortedBoundary
public import Mettapedia.OSLF.Framework.WMCalculusCombinedSortedBoundary
public import Mettapedia.OSLF.Framework.WMCalculusCombinedNativeObservation
public import Mettapedia.OSLF.Framework.WMCalculusCombinedStructuralPresentation
public import Mettapedia.OSLF.Framework.WMCalculusCombinedStructuralSemantics
public import Mettapedia.OSLF.Framework.WMCalculusCombinedConcreteReading
public import Mettapedia.OSLF.Framework.WMCalculusCombinedFirstOrderSemantics
public import Mettapedia.OSLF.Framework.WMCalculusCombinedPresentationSignature
public import Mettapedia.OSLF.Framework.WMCalculusCombinedStructuralRelationalModel
public import Mettapedia.OSLF.Framework.WMCalculusCombinedOpenReification
public import Mettapedia.OSLF.Framework.WMCalculusCheckedScopeRelationProvider
public import Mettapedia.OSLF.Framework.WMCalculusCountScopeRelationProvider
public import Mettapedia.OSLF.Framework.WMCalculusCheckedScopeNativeCapability
public import Mettapedia.OSLF.Framework.WMCalculusSortedEncoding
public import Mettapedia.PLN.WorldModel.WMCalculusNativeSpace
public import Mettapedia.PLN.WorldModel.WMCalculusNativeBindingSpace
public import Mettapedia.PLN.WorldModel.WMCalculusIndexedBindingSpace
public import Mettapedia.Logic.MarkovLogicClauseNativeObservation
public import Mettapedia.Logic.Bridges.WMNativeGSLTIL
public import Mettapedia.Logic.Bridges.WMNativeCapabilityGSLTIL
public import Mettapedia.Logic.Bridges.WMCheckedScopeGSLTIL
public import Mettapedia.Logic.Bridges.WMNativeCapabilityGSLTILMorphism
public import Mettapedia.Logic.Bridges.WMNativeCapabilityComputation
public import Mettapedia.Logic.Bridges.WMNativeExecutionTraceGSLTIL
public import Mettapedia.Logic.Bridges.WMExecutableTraceGSLTIL
public import Mettapedia.Logic.Bridges.WMExecutableTraceGSLTILMorphism
public import Mettapedia.Logic.Bridges.WMNativeGSLTILMorphism
public import Mettapedia.Logic.Bridges.WMMeTTaSpaceAlgebra
public import Mettapedia.Logic.Bridges.WMSpaceQueryCoherenceBoundary
public import Mettapedia.Logic.Bridges.WMIndexedBindingSpaceAlgebra
public import Mettapedia.Logic.Bridges.WMSpaceDependentEquality
public import Mettapedia.Logic.BDD.WMPLNBDDWMCExact
public import Mettapedia.PLN.WorldModel.WMCalculusJointEvidenceNative
public import Mettapedia.PLN.WorldModel.WMJointEvidenceCapabilitySpace
public import Mettapedia.PLN.WorldModel.WMStrengthRevisionBoundary
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.ObservationSpaceBoundary
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.SupportQuotient
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.FamilyDescent
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.ObservableIdentitySemantics
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.FamilyNaturality
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.CapabilityFamilyGSLTIL
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.CapabilityPiRepresentability
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.CheckedScopeFamilyBridge
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.ComputedOpenAnswerFamily
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.CheckedOpenScopeExecution
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.CheckedOpenExecutionDisplayed
public import Mettapedia.OSLF.Framework.PremiseAwareOccurrenceExtension
public import Mettapedia.OSLF.Framework.EngineOccurrenceExtensionGSLT
public import Mettapedia.OSLF.Framework.WMEngineOccurrenceCanary
public import Mettapedia.PLN.WorldModel.WMJointEvidencePrimeFamily
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.CapabilityFamilyNaturality
public import Mettapedia.TypeTheory.Models.RevisionedFamilies.ExecutionFamilyBoundary
public import Mettapedia.OSLF.Framework.ConstructorObservationBoundary
public import Mettapedia.OSLF.Framework.SortedInstrumentCongruenceControls
public import Mettapedia.OSLF.Framework.SortedInstrumentCongruenceBranchingControls
public import Mettapedia.Documentation.SourceLedgers.FindingMind
public import Mettapedia.OSLF
public import Mettapedia.OSLF.NativeTypes
public import Mettapedia.OSLF.NativeTypes.Consumers
public import Mettapedia.OSLF.NativeTypes.Instances.Normalized
public import Mettapedia.OSLF.NativeTypes.AcceptanceLedger
public import Mettapedia.GSLT.Dynamics.ContextualStrategyQualification
public import Mettapedia.GSLT.Dynamics.DemandAgreement
public import Mettapedia.CacheCoherenceAndMatcherInstances
public import Mettapedia.PublicationProductionAccounts
public import Mettapedia.Languages.MM0
public import Mettapedia.Languages.MM0.OrderedAdmission
public import Mettapedia.Languages.MM0.Upstream.Nondependence
public import Mettapedia.GSLT.Distinction.Constructive
public import Mettapedia.GSLT.Causality.AbstractionControls
public import Mettapedia.GSLT.Causality.Identifiability
public import Mettapedia.GSLT.Causality.ProbabilitiesOfCausation
public import Mettapedia.GSLT.Causality.ActualCausation
public import Mettapedia.GSLT.Causality.Responsibility
public import Mettapedia.GSLT.Causality.UniqueSolution
public import Mettapedia.GSLT.Causality.AdaptiveExpressibility
public import Mettapedia.GSLT.Causality.BlameScale
public import Mettapedia.GSLT.Causality.DoCalculus.TruncatedFactorization
public import Mettapedia.Languages.MeTTa.PrimeOptions.Manifest
public import Mettapedia.Languages.MeTTa.PrimeOptions.LayerAtlas
public import Mettapedia.GSLT.Causality.WeightedResponseTypes
public import Mettapedia.GSLT.Causality.ContextOperators
public import Mettapedia.GSLT.Causality.ContextBindings
public import Mettapedia.GSLT.Causality.ContextOperatorsControls
public import Mettapedia.GSLT.Causality.ContextOperatorsWeighted
public import Mettapedia.GSLT.Causality.StructuralModels
public import Mettapedia.GSLT.Causality.AdaptiveContexts
public import Mettapedia.GSLT.Causality.ContextChoicePoints
public import Mettapedia.GSLT.Dynamics.OrderedDemand
public import Mettapedia.GSLT.Dynamics.PriorityFairness
public import Mettapedia.GSLT.Dynamics.BoundedOvertaking
public import Mettapedia.GSLT.Dynamics.ServiceEffectProtocol
public import Mettapedia.GSLT.Core.BranchingTemporal
public import Mettapedia.GSLT.Core.LambdaTheoryCategory
public import Mettapedia.GSLT.Core.Web
public import Mettapedia.GSLT.Core.ChangeOfBase
public import Mettapedia.GSLT.GraphTheory.Basic
public import Mettapedia.GSLT.GraphTheory.Solvability
public import Mettapedia.GSLT.GraphTheory.Approximants
public import Mettapedia.GSLT.GraphTheory.BohmTree
public import Mettapedia.GSLT.GraphTheory.ParallelReduction
public import Mettapedia.GSLT.GraphTheory.Substitution
public import Mettapedia.GSLT.GraphTheory.WeakProduct
public import Mettapedia.GSLT.Logic.ContextHML
public import Mettapedia.GSLT.Logic.LogicalMetric
public import Mettapedia.GSLT.Logic.MinimalContext
public import Mettapedia.GSLT.Topos.Yoneda
public import Mettapedia.GSLT.Topos.SubobjectClassifier
public import Mettapedia.GSLT.Topos.PredicateFibration
public import Mettapedia.GSLT.Causality.Trace
public import Mettapedia.GSLT.Causality.OccurrenceHistory
public import Mettapedia.GSLT.Causality.HistoryCover
public import Mettapedia.GSLT.Causality.Mazurkiewicz
public import Mettapedia.GSLT.LanguageDef.InteractiveSemantics
public import Mettapedia.GSLT.Logic.PropositionalFormula
public import Mettapedia.GSLT.Logic.PropositionalResolution
public import Mettapedia.GSLT.Logic.PropositionalResolutionComplete
public import Mettapedia.GSLT.Logic.PropositionalResolutionAuthority
public import Mettapedia.GSLT.Logic.PropositionalCut
public import Mettapedia.GSLT.Logic.PropositionalMLL
public import Mettapedia.GSLT.Logic.HenkinHOL
public import Mettapedia.GSLT.Bridges.Machines.ReadCertifiedQueryReuse
public import Mettapedia.Logic.Bridges.PropositionalCutTait
public import Mettapedia.Logic.Bridges.PropositionalFragment
public import Mettapedia.Logic.Bridges.PropositionalResolutionAuthority
public import Mettapedia.Logic.Bridges.PropositionalResolutionTait
public import Mettapedia.GSLT.Causality.SyncTree
public import Mettapedia.GSLT.Dynamics.WeightCost
public import Mettapedia.GSLT.Dynamics.ExtendedHML
public import Mettapedia.GSLT.Dynamics.PathIntegral
public import Mettapedia.GSLT.Dynamics.KnotDecomposition
public import Mettapedia.GSLT.Dynamics.UnfoldingTraversal
public import Mettapedia.GSLT.Dynamics.SemiringTraversal
public import Mettapedia.GSLT.Dynamics.CollapseAlgebra
public import Mettapedia.GSLT.Dynamics.CollapseObservationContract
public import Mettapedia.GSLT.LanguageDef.GSLTILCollapseObservationContract
public import Mettapedia.GSLT.Dynamics.ProvenanceInterpretation
public import Mettapedia.GSLT.Dynamics.SpaceQueryAlgebra
public import Mettapedia.GSLT.Dynamics.StoreReachability
public import Mettapedia.GSLT.Dynamics.StoreCollectionAdvanced
public import Mettapedia.GSLT.Dynamics.EpochReclamation
public import Mettapedia.GSLT.Dynamics.DialectTranslation
public import Mettapedia.GSLT.Dynamics.DialectObstructions
public import Mettapedia.GSLT.Dynamics.SpaceGuardedReflection
public import Mettapedia.GSLT.LanguageDef.RuleMachineCompilation
public import Mettapedia.GSLT.LanguageDef.ContextualEffectTreeLanguage
public import Mettapedia.GSLT.LanguageDef.ContextualEffectTreeExactness
public import Mettapedia.GSLT.LanguageDef.MatchDecisionContract
public import Mettapedia.GSLT.LanguageDef.InferenceRuleSupport
public import Mettapedia.GSLT.LanguageDef.SequentialBindingDiscipline
public import Mettapedia.GSLT.LanguageDef.ForeignCapabilityLightcone
public import Mettapedia.GSLT.LanguageDef.ErrorObservationCoherence
public import Mettapedia.GSLT.LanguageDef.EmptyDemandCoherence
public import Mettapedia.GSLT.LanguageDef.SortedFirstOrderConversionControls
public import Mettapedia.GSLT.Dynamics.ProofDeterminedGeneralization
public import Mettapedia.GSLT.Synthesis.MainConservation
public import Mettapedia.GSLT.Meredith.GSLT
public import Mettapedia.GSLT.Meredith.LambdaTheory
public import Mettapedia.GSLT.Meredith.Bisimulation
public import Mettapedia.GSLT.Meredith.Modal.Diamond
public import Mettapedia.GSLT.Meredith.Modal.RewriteModality
public import Mettapedia.GSLT.Meredith.RhoExample
public import Mettapedia.GSLT.Meredith.RhoMinimalContext
public import Mettapedia.GSLT.Meredith.WeaknessBridge
public import Mettapedia.GSLT.ObserverIndexed
public import Mettapedia.GSLT.ObserverSite
public import Mettapedia.GSLT.GradedObservers
public import Mettapedia.GSLT.IdentityAsObservation
public import Mettapedia.GSLT.Distinction
public import Mettapedia.Languages.MeTTa.HE.OrderedEffectObservation
public import Mettapedia.Languages.MeTTa.HE.DeclaredApplicationTypes
public import Mettapedia.Languages.MeTTa.HE.DependentTyping
public import Mettapedia.Languages.MeTTa.HE.ReceivedArgument
public import Mettapedia.Languages.MeTTa.HE.ConversionObligations
public import Mettapedia.GSLT.Logic.ViewPluralism
public import Mettapedia.GSLT.Logic.PrivilegedView
public import Mettapedia.GSLT.ScopeAlgebra
public import Mettapedia.GSLT.ScopeConnections
public import Mettapedia.Cybernetics.ApproximateAdequacy
public import Mettapedia.OSLF.Programs
public import Mettapedia.GSLT.ProofPlans
public import Mettapedia.TypeTheory.Unfolding
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerInterpretation
-- Interactive Meredith modules (cost/ReducesN bridges over the rho `Languages` layer),
-- unblocked now that the `Languages/` cluster compiles at 4.31.
public import Mettapedia.GSLT.Meredith.InteractiveGSLT
public import Mettapedia.GSLT.Meredith.InteractiveReducesNBridge
public import Mettapedia.GSLT.Meredith.InteractiveCostBridge
public import Mettapedia.GSLT.Life.AssemblyTheory
-- Replication fixed-point (depends on `RhoCalculus/DerivedRepNu`, repaired above).
public import Mettapedia.GSLT.Life.ReplicationFixedPoint
public import Mettapedia.GSLT.LanguageDef.HOLKernelProfiles
public import Mettapedia.Algebra.FootprintQuantale
public import Mettapedia.Algebra.LocatedUpdates
public import Mettapedia.Algebra.FocusedAccess
public import Mettapedia.OSLF.Framework.GrammarDerives
public import Mettapedia.GSLT.Parsing.CanonicalMorphism
public import Mettapedia.GSLT.Parsing.CanonicalGrammarLowering
public import Mettapedia.GSLT.Parsing.FirstAndFollow
public import Mettapedia.GSLT.Parsing.GrammarSearch
public import Mettapedia.Languages.Metamath.ExprDerive
public import Mettapedia.Languages.Metamath.Flatten
public import Mettapedia.SetTheory.CarveOuts
public import Mettapedia.SetTheory.Profiles.CommonSetProfiles
public import Mettapedia.Languages.MeTTa.PrimeOptions.CarveOuts
public import Mettapedia.SetTheory.CarveOuts.Sites
public import Mettapedia.SetTheory.CarveOuts.Sites.RegionReadingFiber
public import Mettapedia.SetTheory.CarveOuts.Sites.LabelledPathSite
public import Mettapedia.SetTheory.CarveOuts.Sites.ExplicitGSets
public import Mettapedia.Languages.MeTTa.PrimeOptions.CarveOutSites
public import Mettapedia.SetTheory.CarveOuts.Sheaves
public import Mettapedia.SetTheory.CarveOuts.Sheaves.CircleCovers
public import Mettapedia.Languages.MeTTa.PrimeOptions.CarveOutSheaves
public import Mettapedia.SetTheory.CarveOuts.SheafPowers
public import Mettapedia.Languages.MeTTa.PrimeOptions.CarveOutSheafPowers

public import Mettapedia.GSLT.Logic.ObservedHypersetTheory

public import Mettapedia.GSLT.Logic.ObservedHypersetHostProfiles

public import Mettapedia.SetTheory.OpenTower.InternalTower
public import Mettapedia.SetTheory.OpenTower.ExternalTower
public import Mettapedia.SetTheory.OpenTower.Hosting
public import Mettapedia.SetTheory.OpenTower.ZFCStages
public import Mettapedia.SetTheory.OpenTower.Stability
public import Mettapedia.SetTheory.OpenTower.NoIsolatedCompletion
public import Mettapedia.SetTheory.OpenTower.AntiFounded
public import Mettapedia.Languages.MeTTa.PrimeOptions.OpenTower
public import Mettapedia.SetTheory.Profiles.ProfileMaterialContracts
public import Mettapedia.SetTheory.Profiles.ProfileExecutableMaterialContracts
public import Mettapedia.SetTheory.Profiles.ProfileDefinitionHistoryContracts
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableTheory
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableCheckingInstance
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ExecutableWeakHeadControls
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ExecutableWrittenCheckingControls
public import Mettapedia.TypeTheory.UniverseLevel.AssignmentResolution
public import Mettapedia.GSLT.Poly.SortedSignature
public import Mettapedia.GSLT.Poly.SortedTraversal
public import Mettapedia.GSLT.Poly.SortedSignatureControls
public import Mettapedia.GSLT.Poly.FirstOrderLanguage
public import Mettapedia.GSLT.Poly.FirstOrderLanguageControls

public import Mettapedia.PLN.Bridges.CognitiveArchitecture

public import Mettapedia.Algebra.Polynomial
public import Mettapedia.Combinatorics.Matching.GHZ.AxiomAudit
public import Mettapedia.Protocols
public import Mettapedia.Machines.SpaceServiceChecks
public import Mettapedia.Machines.NativeStoreTransactions
public import Mettapedia.Machines.NativeStoreScopes
public import Mettapedia.Machines.NativeProviderDomain
public import Mettapedia.Machines.NativeProviderAdmission
public import Mettapedia.Machines.NativeProviderPolicy
public import Mettapedia.Machines.SharedViewCost
public import Mettapedia.Machines.RegistryIndexCost
public import Mettapedia.Machines.PostingRemovalCost
public import Mettapedia.Machines.RentOrBuyIndex
public import Mettapedia.Machines.PerVisitJoinChoice
public import Mettapedia.Machines.BackoffRetryCost
public import Mettapedia.Machines.IntegerPageCost
public import Mettapedia.Machines.DeepTermCost
public import Mettapedia.Machines.AbsentRemovalCost
public import Mettapedia.Machines.QueryBodyOnTier
public import Mettapedia.Machines.StateReadSharing
public import Mettapedia.Machines.CollectorFirstBaseline
public import Mettapedia.Machines.RegionPromotion
public import Mettapedia.Machines.PromotionCopyWork
public import Mettapedia.Machines.CollectionHeadroom
public import Mettapedia.Machines.GrowingSurvivorSchedule
public import Mettapedia.Machines.DepthFirstFrontier
public import Mettapedia.Machines.VersionedValidation.Clock
public import Mettapedia.Machines.ObservationThreshold
public import Mettapedia.Machines.DeferredLocalUpdate
public import Mettapedia.Machines.TierUpReplayCost
public import Mettapedia.Machines.TierUpCheckpoint
public import Mettapedia.Machines.CallBoundaryReuse
public import Mettapedia.Machines.BackgroundPreparation
public import Mettapedia.GSLT.Dynamics.DeletionReadouts
public import Mettapedia.Machines.FoldCarryRegimes
public import Mettapedia.Machines.MonotoneSingleThreadLatch
public import Mettapedia.Data.List.UniqueWitnessScan
public import Mettapedia.Machines.RemoveAtomUnifies
public import Mettapedia.Machines.SpaceFileLaws
public import Mettapedia.Machines.SpaceFileOverlay
public import Mettapedia.Machines.SpaceFileTerms
public import Mettapedia.Machines.SpaceFileRuns
public import Mettapedia.Machines.PeTTaConsAsData
public import Mettapedia.Machines.AdmissionModuloEquations
public import Mettapedia.Machines.MaximalSharingEquality
public import Mettapedia.Machines.SharedPrependCost
public import Mettapedia.Machines.TierDeoptimization
public import Mettapedia.Machines.RouteCertificates
public import Mettapedia.Machines.AdmissionRewriting
public import Mettapedia.Machines.AnswerRecipes
public import Mettapedia.Machines.SecondSideAnswers
public import Mettapedia.Machines.SpaceReclamationCost
public import Mettapedia.Machines.GracePeriodPins
public import Mettapedia.Machines.HeadIndexCost
public import Mettapedia.Machines.SetPresenceChurn
public import Mettapedia.Machines.PresenceSetForm
public import Mettapedia.Machines.BoundedProbeTable
public import Mettapedia.Machines.ShrinkingTableCost
public import Mettapedia.Machines.RelationNumberingCost
public import Mettapedia.Machines.RelationTransferCost
public import Mettapedia.Machines.KeptSnapshotSize
public import Mettapedia.Machines.ContainerFormCost
public import Mettapedia.Machines.NestedSafePoints
public import Mettapedia.Machines.MovingCollectionHolders
public import Mettapedia.Machines.KeptCursorCeiling
public import Mettapedia.Machines.DeterminateReadAhead
public import Mettapedia.Machines.TrieWindowKeys
public import Mettapedia.Machines.DenseRowCost
public import Mettapedia.Machines.TailFrameCost
public import Mettapedia.Machines.KeyedPlacementCost
public import Mettapedia.Machines.SliceReadCost
public import Mettapedia.Machines.SharedWalkCost
public import Mettapedia.Machines.ShapeStore
public import Mettapedia.Machines.PolyCursor
public import Mettapedia.Languages.Lean.Spec
public import Mettapedia.Logic.TierZero
public import Mettapedia.Logic.TierZero.Adequacy
public import Mettapedia.Logic.TierZero.Certification.All
