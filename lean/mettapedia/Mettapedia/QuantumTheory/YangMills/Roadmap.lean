module

public import Mettapedia.QuantumTheory.YangMills.ProofStateZ2StrongCoupling
public import Mettapedia.QuantumTheory.YangMills.ProofStateZ3StrongCoupling

/-!
# Yang-Mills roadmap

Checked roadmap entries for the active finite-lattice and continuum-scaling
Yang-Mills lane.  This roadmap separates the finite `Z₂` strong-coupling
landmark from the open continuum mass-gap endpoint.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia
namespace QuantumTheory
namespace YangMills

/-- Roadmap stages currently visible in the Yang-Mills lane. -/
inductive YangMillsRoadmapStage where
  | finiteLatticeStrongCouplingGap
  | continuumScalingDiagnostic
  | extractionConstantErratum
  | continuumOSReconstructionConditional
  | continuumMassGapEndpoint
deriving DecidableEq, Repr

/-- One public roadmap entry with PLN-style truth and interval bookkeeping. -/
structure YangMillsRoadmapEntry where
  stage : YangMillsRoadmapStage
  nodeId : String
  status : YangMillsProofStatus
  truthValue : SimpleTruthValue
  itvLowerPercent : Nat
  itvUpperPercent : Nat
  progressPercent : Nat
  evidence : String
  nextObligation : String
deriving Repr

/-- Finite lattice landmark: unconditional and checked, but not a continuum endpoint. -/
def z2StrongCouplingFiniteLandmarkRoadmapEntry : YangMillsRoadmapEntry where
  stage := .finiteLatticeStrongCouplingGap
  nodeId := yangMillsZ2StrongCouplingGapNode.id
  status := .checked
  truthValue := ⟨100, 99⟩
  itvLowerPercent := 100
  itvUpperPercent := 100
  progressPercent := 100
  evidence := "currentYangMillsZ2StrongCouplingGap_packet records the nontrivial finite lattice, reflection positivity, finite OS transfer packet, eigenvectors, and gap lower bound z2StrongCouplingGap >= 1."
  nextObligation := "Treat this as a finite-lattice theorem only; continue through continuum scaling, tightness, covariance, reflection positivity, OS reconstruction, and Hamiltonian transfer before any continuum endpoint."

/-- Finite three-state lattice generalization: unconditional and checked. -/
def z3StrongCouplingFiniteLandmarkRoadmapEntry : YangMillsRoadmapEntry where
  stage := .finiteLatticeStrongCouplingGap
  nodeId := yangMillsZ3StrongCouplingGapNode.id
  status := .checked
  truthValue := ⟨100, 99⟩
  itvLowerPercent := 99
  itvUpperPercent := 100
  progressPercent := 100
  evidence := "currentYangMillsZ3StrongCouplingGap_packet records the nontrivial three-configuration finite lattice, reflection positivity, finite OS transfer packet, two mean-zero eigenvectors, eigenbasis, and gap lower bound z3StrongCouplingGap >= 1."
  nextObligation := "Turn the explicit Z3 canary into a reusable finite Z_N construction and keep the continuum endpoint gated by constructive-QFT obligations."

/-- First continuum-limit diagnostic: a precise heat-time scaling closes the gap. -/
def z2QuadraticHeatTimeGapClosingRoadmapEntry : YangMillsRoadmapEntry where
  stage := .continuumScalingDiagnostic
  nodeId := "yang-mills.z2-quadratic-heat-time-gap-closing"
  status := .checked
  truthValue := ⟨100, 97⟩
  itvLowerPercent := 99
  itvUpperPercent := 100
  progressPercent := 100
  evidence := "z2QuadraticHeatTime_physicalGap_closes proves that the schedule t(a)=a^2 makes the physical transfer gap smaller than any positive threshold."
  nextObligation := "Classify the scaling regimes that preserve a positive physical lower bound, and do not use a fixed finite heat-time gap as a continuum mass-gap witness."

/-- One checked refinement step: half-scale linear heat-time scaling preserves the physical gap. -/
def z3HalfScaleLinearRGStepRoadmapEntry : YangMillsRoadmapEntry where
  stage := .continuumScalingDiagnostic
  nodeId := yangMillsZ3HalfScaleRGStepNode.id
  status := .checked
  truthValue := ⟨100, 96⟩
  itvLowerPercent := 96
  itvUpperPercent := 100
  progressPercent := 100
  evidence := "z3HalfScaleLinearRGStep_preserves_physicalGap proves a concrete kappa=1/2 refinement step preserving t(a)/a, while z3QuadraticHeatTime_physicalGap_closes records the schedule boundary."
  nextObligation := "Classify the full refinement schedules that preserve or close the physical lower bound; this is a scaling diagnostic, not a continuum mass-gap theorem."

/-- Erratum for the extraction constant: the corrected Cauchy estimate keeps
the advertised extended-extraction contraction standing. -/
def yangMillsExtractionConstantErratumRoadmapEntry : YangMillsRoadmapEntry where
  stage := .extractionConstantErratum
  nodeId := yangMillsExtractionConstantErratumNode.id
  status := .checked
  truthValue := ⟨100, 98⟩
  itvLowerPercent := 98
  itvUpperPercent := 100
  progressPercent := 100
  evidence := "currentYangMillsExtractionConstantErratum_packet records that the corrected Cauchy estimate gives C1 <= 2224 and a b=2,dmax=16 gain 693/2560 < 1, so HasExtendedExtractionContraction holds. The old displayed-series contraction failure is retracted as an inverted-ratio erratum, not a Yang-Mills refutation."
  nextObligation := "Treat the extended-extraction contraction as standing route evidence, and keep the continuum mass-gap endpoint gated by constructive-QFT obligations."

/-- Conditional continuum scaffold: OS reconstruction closes the endpoint only
after the explicit lattice gap/clustering, RP, and OS inputs are supplied. -/
def yangMillsContinuumOSConditionalRoadmapEntry : YangMillsRoadmapEntry where
  stage := .continuumOSReconstructionConditional
  nodeId := yangMillsContinuumOSConditionalScaffoldNode.id
  status := .checked
  truthValue := ⟨100, 96⟩
  itvLowerPercent := 96
  itvUpperPercent := 100
  progressPercent := 100
  evidence := "BenYMContinuumOSConditional.continuumMassGap proves the conditional OS/Kirk endpoint: standing Lambda<1 contraction plus an explicit bridge to lattice gap/clustering, OS reflection positivity, and the carried OS reconstruction machine imply HasSpectralMassGap for the continuum Hamiltonian."
  nextObligation := "Do not treat the conditional as a mass-gap theorem until Ben's Lambda<1-to-clustering bridge, Wilson-measure reflection positivity, and OS reconstruction/subsequential-limit inputs are supplied."

/-- The continuum Yang-Mills mass-gap endpoint remains open. -/
def yangMillsContinuumMassGapEndpointRoadmapEntry : YangMillsRoadmapEntry where
  stage := .continuumMassGapEndpoint
  nodeId := yangMillsMassGapEndpointNode.id
  status := .openGoal
  truthValue := ⟨0, 99⟩
  itvLowerPercent := 0
  itvUpperPercent := 1
  progressPercent := 0
  evidence := "currentYangMillsMassGapEndpoint_blockedByConstructiveGate keeps the continuum endpoint blocked until the constructive-QFT gate and Hamiltonian transfer layer are represented."
  nextObligation := "Build or refute the continuum route in dependency order; finite lattice and scaling diagnostics are not substitutes for the continuum mass-gap theorem."

/-- Current checked Yang-Mills roadmap entries. -/
def currentYangMillsRoadmap : List YangMillsRoadmapEntry :=
  [ z2StrongCouplingFiniteLandmarkRoadmapEntry
  , z3StrongCouplingFiniteLandmarkRoadmapEntry
  , z2QuadraticHeatTimeGapClosingRoadmapEntry
  , z3HalfScaleLinearRGStepRoadmapEntry
  , yangMillsExtractionConstantErratumRoadmapEntry
  , yangMillsContinuumOSConditionalRoadmapEntry
  , yangMillsContinuumMassGapEndpointRoadmapEntry
  ]

theorem currentYangMillsRoadmap_nonempty :
    currentYangMillsRoadmap ≠ [] := by
  simp [currentYangMillsRoadmap]

theorem currentYangMillsRoadmap_records_z2_landmark :
    ∃ entry : YangMillsRoadmapEntry,
      entry.nodeId = yangMillsZ2StrongCouplingGapNode.id ∧
        entry.status = .checked ∧
        entry.truthValue = ⟨100, 99⟩ ∧
        entry.progressPercent = 100 := by
  refine ⟨z2StrongCouplingFiniteLandmarkRoadmapEntry, ?_⟩
  simp [z2StrongCouplingFiniteLandmarkRoadmapEntry]

theorem currentYangMillsRoadmap_records_z3_landmark :
    ∃ entry : YangMillsRoadmapEntry,
      entry.nodeId = yangMillsZ3StrongCouplingGapNode.id ∧
        entry.status = .checked ∧
        entry.truthValue = ⟨100, 99⟩ ∧
        entry.progressPercent = 100 ∧
        z3StrongCouplingGap = 1 ∧
        (1 : ℝ) ≤ z3StrongCouplingGap := by
  refine ⟨z3StrongCouplingFiniteLandmarkRoadmapEntry, ?_⟩
  simp [z3StrongCouplingFiniteLandmarkRoadmapEntry,
    z3StrongCouplingGap_eq_one]

theorem currentYangMillsRoadmap_records_gap_closing_diagnostic :
    z2QuadraticHeatTimeGapClosingRoadmapEntry.status = .checked ∧
      z2QuadraticHeatTimeGapClosingRoadmapEntry.progressPercent = 100 ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ a : ℝ,
          0 < a ∧ a < ε ∧ z2HeatTimePhysicalGap a (a ^ 2) < ε) := by
  exact
    ⟨rfl,
      rfl,
      z2QuadraticHeatTime_physicalGap_closes⟩

theorem currentYangMillsRoadmap_records_z3_half_scale_rg_step :
    z3HalfScaleLinearRGStepRoadmapEntry.status = .checked ∧
      z3HalfScaleLinearRGStepRoadmapEntry.progressPercent = 100 ∧
      z3HalfScaleKappa = 1 / 2 ∧
      z3HalfScaleKappa < 1 ∧
      (∀ {a κ : ℝ}, a ≠ 0 →
        z3HeatTimePhysicalGap
            (z3HalfScaleKappa * a) (κ * (z3HalfScaleKappa * a)) =
          z3HeatTimePhysicalGap a (κ * a)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ a : ℝ,
          0 < a ∧ a < ε ∧ z3HeatTimePhysicalGap a (a ^ 2) < ε) := by
  exact
    ⟨rfl,
      rfl,
      rfl,
      z3HalfScaleKappa_lt_one,
      by
        intro a κ ha
        exact z3HalfScaleLinearRGStep_preserves_physicalGap (a := a) (κ := κ) ha,
      z3QuadraticHeatTime_physicalGap_closes⟩

theorem currentYangMillsRoadmap_records_extraction_constant_erratum :
    ∃ entry : YangMillsRoadmapEntry,
      entry.nodeId = yangMillsExtractionConstantErratumNode.id ∧
        entry.status = .checked ∧
        entry.progressPercent = 100 ∧
        HasExtendedExtractionContraction benCauchyC1UpperBound 2 16 ∧
        HasExtendedExtractionContraction 2224 2 16 ∧
        benCauchyC1UpperBound * irrelevantScale 2 16 < 1 := by
  refine ⟨yangMillsExtractionConstantErratumRoadmapEntry, ?_⟩
  exact
    ⟨rfl,
      rfl,
      rfl,
      benCauchyC1UpperBound_contraction_two_sixteen,
      rgContraction_2224_two_sixteen,
      benCauchyC1UpperBound_gain_two_sixteen_lt_one⟩

theorem currentYangMillsRoadmap_records_continuum_os_conditional :
    ∃ entry : YangMillsRoadmapEntry,
      entry.nodeId = yangMillsContinuumOSConditionalScaffoldNode.id ∧
        entry.status = .checked ∧
        entry.progressPercent = 100 ∧
        BenStandingExtendedExtractionContraction ∧
        preprints2025041268Verdict = .notRouteBlocking ∧
        yangMillsMassGapEndpointNode.status = .openGoal := by
  refine ⟨yangMillsContinuumOSConditionalRoadmapEntry, ?_⟩
  exact
    ⟨rfl,
      rfl,
      rfl,
      benStandingExtendedExtractionContraction_checked,
      preprints2025041268Verdict_notRouteBlocking,
      yangMillsMassGapEndpointNode_open⟩

theorem currentYangMillsRoadmap_keeps_continuum_endpoint_open :
    yangMillsContinuumMassGapEndpointRoadmapEntry.status = .openGoal ∧
      yangMillsContinuumMassGapEndpointRoadmapEntry.progressPercent = 0 ∧
      yangMillsMassGapEndpointNode.status = .openGoal := by
  exact
    ⟨rfl,
      rfl,
      yangMillsMassGapEndpointNode_open⟩

end YangMills
end QuantumTheory
end Mettapedia
