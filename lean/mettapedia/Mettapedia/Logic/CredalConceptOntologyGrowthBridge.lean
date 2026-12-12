module

public import Mettapedia.PLN.Bridges.KR.ConceptClosure.CredalConceptFixpointClosureBridge
public import Mettapedia.PLN.Bridges.KR.ConceptClosure.CredalConceptFullInheritanceClosureBridge
public import Mettapedia.Logic.MarkovLogicOntologyGrowth

/-!
# Credal Lower-Formed Concept ↔ Ontology-Growth Bridge

This module composes two already-proved interfaces:

- robust lower-formed credal inheritance obligations encoded as WM queries,
- local ontology-growth stability for infinite MLN query probabilities.

The result is a narrow but honest preservation theorem: if every encoded
robust credal inheritance obligation is supported inside a region whose MLN
semantics is stable under distant ontology growth, then threshold-validity of
that seed family is preserved under the growth step. Generic WM consequence
closure can then be re-applied on the grown side without re-proving the robust
semantic slice.
-/


@[expose] public section

namespace Mettapedia.Logic.CredalConceptOntologyGrowthBridge

open Mettapedia.Logic
open Mettapedia.Logic.MarkovLogicClauseFactorGraph
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.WorldModel.Fixpoint.PLNWorldModelFixpointClosure
open Mettapedia.PLN.Bridges.KR.ConceptClosure
open Mettapedia.Logic.MarkovLogicAbstract
open Mettapedia.Logic.MarkovLogicInfiniteWorldModel
open Mettapedia.Logic.MarkovLogicOntologyGrowth
open Mettapedia.Hyperseed
open MeasureTheory

universe u v w x y

section Generic

variable {Atom ClauseId : Type u} [DecidableEq Atom] [DecidableEq ClauseId]
variable {Obj : Type v} {Attr : Type w} {Q : Type x} {Gate : Type y}
variable [Preorder Q] [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr]

/- For an encoded robust credal inheritance query whose support lies inside a
region of local MLN agreement, ontology growth preserves the induced WM query
strength exactly. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem lowerFormedConceptQueryStrength_eq_of_specAgreesOnRegion
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (subConcept superConcept : _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M)
    (hSupport :
      ∀ p ∈ encode subConcept superConcept,
        (p : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    BinaryWorldModel.queryStrength
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁} :
          MassState (ConstraintQuery Atom))
        (encode subConcept superConcept) =
      BinaryWorldModel.queryStrength
        ({infiniteMLNMassSemantics M₂ μ₂ hμ₂} :
          MassState (ConstraintQuery Atom))
        (encode subConcept superConcept) := by
  simp only [MassState.queryStrength_singleton_eq_queryProb]
  exact queryProb_eq_of_specAgreesOnRegion
    hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    (encode subConcept superConcept) hSupport

/- If a robust credal seed family is threshold-valid in one MLN world-model
state, and every encoded seed query is supported inside a region of local MLN
agreement, then the same robust seed family remains threshold-valid after
ontology growth to the agreeing specification. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem thresholdValid_lowerFormedConceptQuerySet_stable_of_specAgreesOnRegion
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
        GateFamily M encode seed) := by
  intro q hq
  rcases hq with ⟨p, hp, rfl⟩
  have hOld :
      tau ≤ BinaryWorldModel.queryStrength
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) (encode p.1 p.2) :=
    hSeed _ ⟨p, hp, rfl⟩
  have hEq :=
    lowerFormedConceptQueryStrength_eq_of_specAgreesOnRegion
      hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
      GateFamily M encode p.1 p.2 (hSupport p hp)
  simpa [hEq] using hOld

/- Re-applying generic WM consequence closure on the grown ontology preserves
threshold-validity once the encoded robust credal seed family is locally stable
under ontology growth. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (leastRuleClosure
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed)) := by
  apply leastRuleClosure_thresholdValid
  exact thresholdValid_lowerFormedConceptQuerySet_stable_of_specAgreesOnRegion
    hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily M tau encode seed hSeed hSupport

/- The same ontology-growth stability transport also applies to the new
full-inheritance query interface: once a robust lower-formed seed family is
encoded against `fullInheritanceStrength`, local agreement of the MLN
specifications preserves threshold-validity of that exact full-strength family. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem thresholdValid_lowerFormedConceptQuerySet_stable_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
        GateFamily M encode seed) := by
  intro q hq
  rcases hq with ⟨p, hp, rfl⟩
  have hOld :
      tau ≤ BinaryWorldModel.queryStrength
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) (encode p.1 p.2) :=
    hSeed _ ⟨p, hp, rfl⟩
  have hEq :=
    lowerFormedConceptQueryStrength_eq_of_specAgreesOnRegion
      hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
      GateFamily M encode p.1 p.2 (hSupport p hp)
  simpa [hEq] using hOld

/- Re-applying generic WM consequence closure on the grown ontology preserves
threshold-validity for the exact full-inheritance lower-formed query family as
well once the family is locally stable under ontology growth. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (leastRuleClosure
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed)) := by
  apply leastRuleClosure_thresholdValid
  exact thresholdValid_lowerFormedConceptQuerySet_stable_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily M tau encode seed hSeed hSupport

end Generic

section Admissibility

variable {Atom ClauseId : Type u} [DecidableEq Atom] [DecidableEq ClauseId]
variable {Obj : Type v} {Attr : Type w} {Q : Type x} {Gate : Type y}
variable {Signal : Type*} {Cost : Type*}
variable [Preorder Q] [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr] [Preorder Cost]

/- If ontology growth preserves the local semantics of an encoded robust
lower-formed seed family, and the grown state's available region is covered by
the grown closure of that family, then every available query becomes
WM-admissible at the same threshold on the grown ontology. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem generic_availableRegionAt_subset_wmAdmissibleRegionAt_of_specAgreesOnRegion
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
            GateFamily M encode seed)) :
    availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
      Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau := by
  apply Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.availableRegionAt_subset_wmAdmissibleRegionAt_of_thresholdValid
    (S := leastRuleClosure
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
      (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
        GateFamily M encode seed))
  · exact leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion
      R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
      GateFamily M tau encode seed hSeed hSupport
  · exact hAvail

/- If the grown available region is covered by the grown closure of a locally
stable robust lower-formed seed family, the grown WM-admissible region
collapses back to the available region. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem generic_wmAdmissibleRegionAt_eq_availableRegionAt_of_specAgreesOnRegion
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFixpointClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet
            GateFamily M encode seed)) :
    Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau =
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard := by
  apply Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt_eq_availableRegionAt_of_thresholdValid
  exact thresholdValid_mono
    (State := MassState (ConstraintQuery Atom))
    (Query := ConstraintQuery Atom)
    (W := {infiniteMLNMassSemantics M₂ μ₂ hμ₂})
    (τ := tau)
    hAvail
    (leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion
      R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
      GateFamily M tau encode seed hSeed hSupport)

/- The same admissibility transport applies to the exact full-inheritance
lower-formed query family once ontology growth preserves the local semantics of
the encoded seed obligations. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem generic_availableRegionAt_subset_wmAdmissibleRegionAt_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
            GateFamily M encode seed)) :
    availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
      Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau := by
  apply Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.availableRegionAt_subset_wmAdmissibleRegionAt_of_thresholdValid
    (S := leastRuleClosure
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
      (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
        GateFamily M encode seed))
  · exact leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion_of_exactFullInheritanceStrength
      R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
      GateFamily M tau encode seed hSeed hSupport
  · exact hAvail

/- If the grown available region is covered by the grown closure of a locally
stable exact full-inheritance lower-formed seed family, the grown
WM-admissible region again collapses back to the available region. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem generic_wmAdmissibleRegionAt_eq_availableRegionAt_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (M : Obj → Attr → Q)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
        _root_.Mettapedia.KR.ConceptOntology.LowerFormedConcept GateFamily M →
          ConstraintQuery Atom)
    (seed :
      Set (CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
          GateFamily M encode seed))
    (hSupport :
      ∀ p : CredalConceptFullInheritanceClosureBridge.LowerFormedConceptPair GateFamily M, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet
            GateFamily M encode seed)) :
    Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau =
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard := by
  apply Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt_eq_availableRegionAt_of_thresholdValid
  exact thresholdValid_mono
    (State := MassState (ConstraintQuery Atom))
    (Query := ConstraintQuery Atom)
    (W := {infiniteMLNMassSemantics M₂ μ₂ hμ₂})
    (τ := tau)
    hAvail
    (leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion_of_exactFullInheritanceStrength
      R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
      GateFamily M tau encode seed hSeed hSupport)

end Admissibility

section Observation

variable {Atom ClauseId : Type u} [DecidableEq Atom] [DecidableEq ClauseId]
variable {Obs : Type v} {Obj : Type w} {Attr : Type x} {Q : Type*} {Gate : Type y}
variable [AddCommMonoid Q] [Preorder Q] [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr]

/- Observation-level specialization of local ontology-growth stability for
robust lower-formed seed obligations. Positive example: a robust concept pair
formed from a local observation interface keeps its threshold-valid inheritance
query when new remote ontology clauses are added. Negative example: this
theorem does not apply once the encoded query leaves the agreement region. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.thresholdValid_observationLowerFormedConceptQuerySet_stable_of_specAgreesOnRegion
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed) := by
  exact thresholdValid_lowerFormedConceptQuerySet_stable_of_specAgreesOnRegion
    hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) tau encode seed hSeed hSupport

/- Observation-level closure corollary: once a robust observation-formed seed
family is locally stable under ontology growth, generic WM consequence closure
on the grown ontology preserves the same threshold. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.leastRuleClosure_thresholdValid_observationLowerFormedConceptQuerySet_of_specAgreesOnRegion
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (leastRuleClosure
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed)) := by
  exact leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion
    R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) tau encode seed hSeed hSupport

/- Observation-level specialization of local ontology-growth stability for
robust lower-formed exact full-inheritance obligations. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.thresholdValid_observationLowerFormedConceptQuerySet_stable_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed) := by
  exact thresholdValid_lowerFormedConceptQuerySet_stable_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) tau encode seed hSeed hSupport

/- Observation-level closure corollary for the exact full-inheritance
lower-formed interface. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.leastRuleClosure_thresholdValid_observationLowerFormedConceptQuerySet_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ) :
    thresholdValid
      (State := MassState (ConstraintQuery Atom))
      (Query := ConstraintQuery Atom)
      ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) tau
      (leastRuleClosure
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed)) := by
  exact leastRuleClosure_thresholdValid_lowerFormedConceptQuerySet_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) tau encode seed hSeed hSupport

section ObservationAdmissibility

variable {Atom ClauseId : Type u} [DecidableEq Atom] [DecidableEq ClauseId]
variable {Obs : Type v} {Obj : Type w} {Attr : Type x} {Q : Type*} {Gate : Type y}
variable {Signal : Type*} {Cost : Type*}
variable [AddCommMonoid Q] [Preorder Q] [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr]
variable [Preorder Cost]

/- Observation-level admissibility corollary for locally stable robust
lower-formed obligations under ontology growth. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.availableRegionAt_subset_wmAdmissibleRegionAt_of_specAgreesOnRegion
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
            (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed)) :
    availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
      Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau := by
  exact generic_availableRegionAt_subset_wmAdmissibleRegionAt_of_specAgreesOnRegion
    P R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ)
    B guard tau encode seed hSeed hSupport hAvail

/- Observation-level admissibility corollary for locally stable exact
full-inheritance lower-formed obligations under ontology growth. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.availableRegionAt_subset_wmAdmissibleRegionAt_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
            (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed)) :
    availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
      Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau := by
  exact generic_availableRegionAt_subset_wmAdmissibleRegionAt_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    P R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ)
    B guard tau encode seed hSeed hSupport hAvail

/- Observation-level admissible-region collapse corollary for locally stable
robust lower-formed obligations under ontology growth. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.wmAdmissibleRegionAt_eq_availableRegionAt_of_specAgreesOnRegion
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFixpointClosureBridge.lowerFormedConceptQuerySet GateFamily
            (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed)) :
    Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau =
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard := by
  exact generic_wmAdmissibleRegionAt_eq_availableRegionAt_of_specAgreesOnRegion
    P R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ)
    B guard tau encode seed hSeed hSupport hAvail

/- Observation-level admissible-region collapse corollary for locally stable
exact full-inheritance lower-formed obligations under ontology growth. -/
omit [Fintype Gate] [Nonempty Gate] in
theorem ConceptOntology.ObservationEncoder.wmAdmissibleRegionAt_eq_availableRegionAt_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    (P : StatefulPerspective (MassState (ConstraintQuery Atom)) (ConstraintQuery Atom) Signal Cost)
    (R :
      RuleSet
        (MassState (ConstraintQuery Atom))
        (ConstraintQuery Atom))
    {M₁ M₂ : MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec Atom ClauseId}
    {Γ : MarkovLogicInfiniteSpecification.Region Atom}
    (hagree : SpecAgreesOnRegion M₁ M₂ Γ)
    (hclosed₁ : InteractionClosed M₁ Γ)
    (hclosed₂ : InteractionClosed M₂ Γ)
    (hbudget₁ : M₁.PaperUniformSmallTotalInfluence)
    (hbudget₂ : M₂.PaperUniformSmallTotalInfluence)
    (μ₁ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (μ₂ : MeasureTheory.ProbabilityMeasure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom))
    (hμ₁ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₁.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₁ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (hμ₂ : MarkovLogicInfiniteFixedRegionDLR.FixedRegionCylinderDLR
      M₂.toStrictlyPositiveInfiniteGroundMLNSpec
      (μ₂ : MeasureTheory.Measure (MarkovLogicInfiniteSpecification.InfiniteWorld Atom)))
    (S : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder Obs Obj Attr Q)
    (GateFamily : Gate → _root_.Mettapedia.KR.ConceptOntology.EvidenceGate Q) (σ : Multiset Obs)
    (B : Cost) (guard : Set (ConstraintQuery Atom)) (tau : ENNReal)
    (encode :
      _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
        _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ →
          ConstraintQuery Atom)
    (seed :
      Set
        (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ))
    (hSeed :
      thresholdValid
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        ({infiniteMLNMassSemantics M₁ μ₁ hμ₁}) tau
        (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
          (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed))
    (hSupport :
      ∀ p : _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ ×
          _root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.LowerFormedConcept S GateFamily σ, p ∈ seed →
        ∀ c ∈ encode p.1 p.2, (c : Sigma fun _ : Atom => Bool).1 ∈ Γ)
    (hAvail :
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard ⊆
        leastRuleClosure
          (State := MassState (ConstraintQuery Atom))
          (Query := ConstraintQuery Atom)
          R ({infiniteMLNMassSemantics M₂ μ₂ hμ₂})
          (CredalConceptFullInheritanceClosureBridge.lowerFormedConceptQuerySet GateFamily
            (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ) encode seed)) :
    Mettapedia.PLN.RuleFamilies.HigherOrder.PLNWorldModelRegimeAdmissibility.wmAdmissibleRegionAt
        (State := MassState (ConstraintQuery Atom))
        (Query := ConstraintQuery Atom)
        P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard tau =
      availableRegionAt P ({infiniteMLNMassSemantics M₂ μ₂ hμ₂}) B guard := by
  exact generic_wmAdmissibleRegionAt_eq_availableRegionAt_of_specAgreesOnRegion_of_exactFullInheritanceStrength
    P R hagree hclosed₁ hclosed₂ hbudget₁ hbudget₂ μ₁ μ₂ hμ₁ hμ₂
    GateFamily (_root_.Mettapedia.KR.ConceptOntology.ObservationEncoder.aggregate S σ)
    B guard tau encode seed hSeed hSupport hAvail

end ObservationAdmissibility

end Observation

end Mettapedia.Logic.CredalConceptOntologyGrowthBridge
