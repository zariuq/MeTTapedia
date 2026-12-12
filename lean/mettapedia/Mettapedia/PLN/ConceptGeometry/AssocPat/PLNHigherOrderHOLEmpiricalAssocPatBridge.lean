module

public import Mettapedia.KR.ConceptGeometry.Bridges.ProbabilityTheory.EmpiricalIntensionalFactorGraphBridge
public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNTypedSemanticLayerAssocPatBridge

/-!
# Empirical ASSOC/PAT Source for HO Predicate Vocabulary

This module instantiates the calibrated-intent seam from
`PLNHigherOrderHOLAssocPatBridge` on the empirical 2x2 membership
table semantics. It does not identify empirical concepts with HOL predicates.
Instead, it records the exact calibration obligation needed to transport an
empirical pair-subset fact into the finite HO predicate-vocabulary ASSOC/PAT
target.

## References

- B. Goertzel, M. Iklé, I. F. Goertzel, and A. Heljakka, *Probabilistic Logic
  Networks: A Comprehensive Framework for Uncertain Inference*, Springer (2009),
  Ch. 12 (empirical `ASSOC` information-gain and `PAT` subset-semantics bridges).
- B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*,
  Springer (1999) (formed concepts and Galois closure from object-attribute tables).
- D. Koller and N. Friedman, *Probabilistic Graphical Models: Principles and
  Techniques*, MIT Press (2009) (variable-elimination factor-graph marginals).
-/


@[expose] public section

namespace Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLEmpiricalAssocPatBridge

open Mettapedia.Logic.HOL
open Mettapedia.PLN.Evidence (BinaryEvidence)
open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.KR.ConceptOntology (EvidenceGate crispExtensionalInherits crispExtensionalInherits_iff)
open Mettapedia.KR.ConceptGeometry.IntensionalInheritance
open Mettapedia.KR.ConceptGeometry.AbstractInheritance
  (FormedConcept DualConcept ofCrispBaseConcept ofCrispBaseConcept_mem_finiteConceptFamily
   crispInterpretation crispInterpretation_inherits_iff inherits_ofCrispBaseConcept_iff
   formedConceptInterpretation)
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel
open Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLInheritanceBridge
  (UnaryPredicate predicateVocabularyInterpretation)
open Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLSimilarityBridge (predicateVocabularySameIntent)
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge
  (predicateVocabularyIntensionalPairSubsetRel
   predicateVocabularyIntensionalPairSubsetRel_of_interpretationPairSubsetRel_viaIntentCalibration
   predicateVocabularySameIntent_of_interpretationMutualInherits_viaIntentCalibration
   predicateVocabularyWeightedPairOrderRankScore
   semanticLayerIntensionalFacing
   semanticLayerAssocPatEvidence_mono_of_predicateVocabularyWeightedPairOrderRankScore
   semanticLayerAssocPatEvidence_eq_of_predicateVocabularyWeightedPairOrderRankScore_sameIntent
   assocPatEvidence_eq_of_predicateVocabularyWeightedPairOrderRankScore_sameIntent
   mixedEvidence_eq_of_assocPatSemanticModel_predicateVocabularyWeightedPairOrderRankScore_sameIntent
   semanticLayerMixedEvidence_eq_iff_extensionalEvidence_eq_of_predicateVocabularyWeightedPairOrderRankScore_sameIntent
   semanticLayerMixedEvidence_mono_of_predicateVocabularyWeightedPairOrderRankScore)
open InheritanceQueryBuilder
  (IntensionalScoreModel AssocPatSemanticModel intensionalAssocEvidence intensionalPATEvidence
   extensionalEvidence mixedEvidence semanticLayerEvidence)

universe u v w

variable {Base : Type u} {Const : Ty Base → Type v}

/-- Empirical pair-subset facts feed the finite HO predicate-pair
ASSOC/PAT target once decoded HO intent is calibrated to the empirical
`semanticInterpretation` intent.

This is the first semantic-source instantiation of the calibrated seam: the
source interpretation is the concrete 2x2 empirical membership-table
interpretation, while the target remains the existing finite-vocabulary HO
predicate interpretation. -/
theorem predicateVocabularyIntensionalPairSubsetRel_of_empiricalPairSubsetRel_viaIntentCalibration
    (counts : MembershipCounts)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ ((MembershipCounts.semanticInterpretation counts).meaning p).intent)
    {a b c d : MembershipConcept} {AssocState : Type} (W : AssocState)
    (hRel : (MembershipCounts.semanticInterpretation counts).PairSubsetRel a b c d) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W (code a) (code b) (code c) (code d) :=
  predicateVocabularyIntensionalPairSubsetRel_of_interpretationPairSubsetRel_viaIntentCalibration
    (MembershipCounts.semanticInterpretation counts) M σ code decode attrOf hCal W hRel

/-- Finite witness/feature factor-graph tables feed the finite HO predicate-pair
ASSOC/PAT target through the same calibrated-intent seam.

The source interpretation is the `MembershipCounts` interpretation induced by
`FiniteWitnessFeatureTable.toMembershipCounts`; the factor-graph bridge proves
that this table also has exact VE/BP readouts for the same empirical quantities. -/
theorem predicateVocabularyIntensionalPairSubsetRel_of_finiteWitnessFeatureTablePairSubsetRel_viaIntentCalibration
    (table : FiniteWitnessFeatureTable)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ ((MembershipCounts.semanticInterpretation
          (FiniteWitnessFeatureTable.toMembershipCounts table)).meaning p).intent)
    {a b c d : MembershipConcept} {AssocState : Type} (W : AssocState)
    (hRel : (MembershipCounts.semanticInterpretation
      (FiniteWitnessFeatureTable.toMembershipCounts table)).PairSubsetRel a b c d) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W (code a) (code b) (code c) (code d) :=
  predicateVocabularyIntensionalPairSubsetRel_of_empiricalPairSubsetRel_viaIntentCalibration
    (FiniteWitnessFeatureTable.toMembershipCounts table) M σ code decode attrOf hCal W hRel

/-- Formed concepts feed the finite HO predicate-pair ASSOC/PAT
target through the same calibrated-intent seam.

This is the concept-formation source of the bridge: the source relation is the
formed-concept interpretation already provided by `AbstractInheritance`, while
the target remains the finite HO predicate-vocabulary interpretation. -/
theorem predicateVocabularyIntensionalPairSubsetRel_of_formedConceptPairSubsetRel_viaIntentCalibration
    {Obj Attr Q : Type} [Preorder Q] [Fintype Obj] [Fintype Attr]
    (G : EvidenceGate Q) (Memb : Obj → Attr → Q)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : FormedConcept G Memb → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → Attr)
    (hCal : ∀ {p : FormedConcept G Memb} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ ((formedConceptInterpretation G Memb).meaning p).intent)
    {a b c d : FormedConcept G Memb} {AssocState : Type} (W : AssocState)
    (hRel : (formedConceptInterpretation G Memb).PairSubsetRel a b c d) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W (code a) (code b) (code c) (code d) :=
  predicateVocabularyIntensionalPairSubsetRel_of_interpretationPairSubsetRel_viaIntentCalibration
    (formedConceptInterpretation G Memb) M σ code decode attrOf hCal W hRel

/-- Formed concept mutual inheritance feeds the finite HO
predicate-vocabulary same-intent/similarity target under calibrated intent.

This is the predicate-level similarity companion to the pair-subset transport
above: same-intent remains mutual intensional inheritance in the existing HO
vocabulary, not a new similarity semantics. -/
theorem predicateVocabularySameIntent_of_formedConceptMutualInherits_viaIntentCalibration
    {Obj Attr Q : Type} [Preorder Q] [Fintype Obj] [Fintype Attr]
    (G : EvidenceGate Q) (Memb : Obj → Attr → Q)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : FormedConcept G Memb → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → Attr)
    (hCal : ∀ {p : FormedConcept G Memb} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ ((formedConceptInterpretation G Memb).meaning p).intent)
    {p q : FormedConcept G Memb}
    (hMutual : (formedConceptInterpretation G Memb).MutualInherits p q) :
    predicateVocabularySameIntent M σ decode (code p) (code q) :=
  predicateVocabularySameIntent_of_interpretationMutualInherits_viaIntentCalibration
    (formedConceptInterpretation G Memb) M σ code decode attrOf hCal hMutual

/-- Generic finite feature/witness count-table criterion behind the tiny
factor-graph canary.

If all support for a witness state is concentrated in one feature state, then
the VE query for the witness marginal equals the VE query for that
feature-and-witness joint event. This is a factor-graph/count-table fact, not
a new HO semantics. -/
theorem finiteFeatureWitnessCountTable_veWeight_witness_eq_feature_witness_of_support_eq_joint
    {Feature Witness : Type} [Fintype Feature] [Fintype Witness]
    (table : FiniteFeatureWitnessCountTable Feature Witness)
    (feature : Feature) (witness : Witness)
    (hSupport : FiniteFeatureWitnessCountTable.witnessSupport table witness =
      table.count feature witness) :
    FiniteFeatureWitnessCountTable.veWeight table [⟨MembershipConcept.witness, witness⟩] =
      FiniteFeatureWitnessCountTable.veWeight table
        [⟨MembershipConcept.feature, feature⟩, ⟨MembershipConcept.witness, witness⟩] := by
  rw [FiniteFeatureWitnessCountTable.veWeight_witness,
    FiniteFeatureWitnessCountTable.veWeight_feature_witness]
  exact hSupport

/-- A generic finite feature/witness table whose `true` witness is supported
only at the `true` feature state. -/
noncomputable def genericWitnessImpliesFeatureCountTable :
    FiniteFeatureWitnessCountTable Bool Bool where
  count := fun feature witness =>
    match feature, witness with
    | false, false => 1
    | false, true => 0
    | true, false => 1
    | true, true => 1
  total_pos := by decide

/-- The generic count-table canary has all true-witness support at the
true-feature state. -/
theorem genericWitnessImpliesFeatureCountTable_trueWitness_support_eq_joint :
    FiniteFeatureWitnessCountTable.witnessSupport genericWitnessImpliesFeatureCountTable true =
      genericWitnessImpliesFeatureCountTable.count true true := by
  simp [genericWitnessImpliesFeatureCountTable, FiniteFeatureWitnessCountTable.witnessSupport]

/-- The generic finite feature/witness count-table VE canary: true-witness
marginal equals the true-feature/true-witness joint query. -/
theorem genericWitnessImpliesFeatureCountTable_veWeight_trueWitness_eq_trueFeature_trueWitness :
    FiniteFeatureWitnessCountTable.veWeight genericWitnessImpliesFeatureCountTable
        [⟨MembershipConcept.witness, true⟩] =
      FiniteFeatureWitnessCountTable.veWeight genericWitnessImpliesFeatureCountTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩] :=
  finiteFeatureWitnessCountTable_veWeight_witness_eq_feature_witness_of_support_eq_joint
    genericWitnessImpliesFeatureCountTable true true
    genericWitnessImpliesFeatureCountTable_trueWitness_support_eq_joint

/-- Tiny nontrivial empirical table: there are no witness-only cases, so every
witness is also a feature. -/
def witnessImpliesFeatureCounts : MembershipCounts where
  neither := 1
  witnessOnly := 0
  featureOnly := 1
  both := 1
  total_pos := by decide

/-- The same canary as a reusable finite witness/feature factor-graph table. -/
def witnessImpliesFeatureTable : FiniteWitnessFeatureTable where
  neither := 1
  witnessOnly := 0
  featureOnly := 1
  both := 1
  total_pos := by decide

/-- The witness-feature canary has a concrete positive object in the `both`
cell, so formed-concept finite-table readouts are nonvacuous. -/
instance witnessImpliesFeatureEmpiricalObject_nonempty :
    Nonempty (MembershipCounts.EmpiricalObject witnessImpliesFeatureCounts) :=
  ⟨Sum.inr (Sum.inr (Sum.inr ⟨0, by decide⟩))⟩

/-- Tiny empirical table where witness and feature have exactly the same
positive extent. This supplies a nontrivial formed-concept same-intent canary. -/
def witnessEquivalentFeatureCounts : MembershipCounts where
  neither := 1
  witnessOnly := 0
  featureOnly := 0
  both := 1
  total_pos := by decide

/-- The evidence-valued membership relation behind the tiny empirical canary,
factored out so the same source can be viewed as formed concepts. -/
noncomputable def witnessImpliesFeatureMemberEvidence
    (x : MembershipCounts.EmpiricalObject witnessImpliesFeatureCounts)
    (k : MembershipConcept) : BinaryEvidence :=
  MembershipCounts.empiricalMemberEvidence witnessImpliesFeatureCounts
    (MembershipCounts.fullObservationState witnessImpliesFeatureCounts) x k

/-- The evidence-valued membership relation behind the equivalence canary,
where witness and feature have the same positive extent. -/
noncomputable def witnessEquivalentFeatureMemberEvidence
    (x : MembershipCounts.EmpiricalObject witnessEquivalentFeatureCounts)
    (k : MembershipConcept) : BinaryEvidence :=
  MembershipCounts.empiricalMemberEvidence witnessEquivalentFeatureCounts
    (MembershipCounts.fullObservationState witnessEquivalentFeatureCounts) x k

abbrev WIFConcept :=
  FormedConcept EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence

abbrev WEFConcept :=
  FormedConcept EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence

noncomputable abbrev WIFInterp :=
  formedConceptInterpretation EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence

noncomputable abbrev WEFInterp :=
  formedConceptInterpretation EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence

noncomputable abbrev WIFTableInterp :=
  MembershipCounts.semanticInterpretation
    (FiniteWitnessFeatureTable.toMembershipCounts witnessImpliesFeatureTable)

/-- Base attributes in the tiny empirical canary, closed into the finite formed
concept family. This is the smallest actual formed-concept source used by the
HO ASSOC/PAT bridge. -/
noncomputable def witnessImpliesFeatureFormedConcept (k : MembershipConcept) : WIFConcept :=
  ⟨ofCrispBaseConcept EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence k,
   ofCrispBaseConcept_mem_finiteConceptFamily EvidenceGate.positiveSupport
     witnessImpliesFeatureMemberEvidence k⟩

/-- Base attributes in the equivalence canary, closed into the finite formed
concept family. -/
noncomputable def witnessEquivalentFeatureFormedConcept (k : MembershipConcept) : WEFConcept :=
  ⟨ofCrispBaseConcept EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence k,
   ofCrispBaseConcept_mem_finiteConceptFamily EvidenceGate.positiveSupport
     witnessEquivalentFeatureMemberEvidence k⟩

noncomputable abbrev wifC := witnessImpliesFeatureFormedConcept
noncomputable abbrev wefC := witnessEquivalentFeatureFormedConcept

/-- In the tiny empirical canary table, `witness` inherits from `feature`
because the witness extent is contained in the feature extent. -/
theorem witness_inherits_feature_canary :
    (MembershipCounts.semanticInterpretation witnessImpliesFeatureCounts).Inherits
      MembershipConcept.witness MembershipConcept.feature := by
  change (crispInterpretation EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence).Inherits
    MembershipConcept.witness MembershipConcept.feature
  rw [crispInterpretation_inherits_iff, crispExtensionalInherits_iff]
  rintro (n | w | f | b) hx
  · simp [witnessImpliesFeatureMemberEvidence, MembershipCounts.empiricalMemberEvidence_fullObservationState,
      MembershipCounts.empiricalMembershipAtom, BinaryEvidence.zero, EvidenceGate.positiveSupport] at hx
  · exact Fin.elim0 w
  · simp [witnessImpliesFeatureMemberEvidence, MembershipCounts.empiricalMemberEvidence_fullObservationState,
      MembershipCounts.empiricalMembershipAtom, BinaryEvidence.zero, EvidenceGate.positiveSupport] at hx
  · simp [witnessImpliesFeatureMemberEvidence, MembershipCounts.empiricalMemberEvidence_fullObservationState,
      MembershipCounts.empiricalMembershipAtom, BinaryEvidence.one, EvidenceGate.positiveSupport]

/-- The tiny empirical table supplies a concrete pair-subset fact suitable for
ASSOC/PAT monotonicity: `(feature, feature)` is below `(witness, feature)`.

The left half is the empirical `witness -> feature` fact above; the right half
is reflexivity. -/
theorem witnessFeature_pairSubsetRel_canary :
    (MembershipCounts.semanticInterpretation witnessImpliesFeatureCounts).PairSubsetRel
      MembershipConcept.feature MembershipConcept.feature
      MembershipConcept.witness MembershipConcept.feature :=
  ⟨witness_inherits_feature_canary,
   (MembershipCounts.semanticInterpretation witnessImpliesFeatureCounts).inherits_refl
     MembershipConcept.feature⟩

/-- The same tiny canary lifted from base attributes to actual formed
concepts: the formed `witness` concept inherits from the formed `feature`
concept. -/
theorem witness_formedConcept_inherits_feature_formedConcept_canary :
    WIFInterp.Inherits (wifC .witness) (wifC .feature) :=
  (inherits_ofCrispBaseConcept_iff EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence
    .witness .feature).2
    ((crispInterpretation_inherits_iff EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence
      .witness .feature).mp witness_inherits_feature_canary)

private theorem witnessEquivalentFeature_crispExtensionalInherits (a b : MembershipConcept) :
    crispExtensionalInherits EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence a b := by
  rw [crispExtensionalInherits_iff]
  rintro (n | w | f | c) hx
  · cases a <;>
      simp [witnessEquivalentFeatureMemberEvidence, MembershipCounts.empiricalMemberEvidence_fullObservationState,
        MembershipCounts.empiricalMembershipAtom, BinaryEvidence.zero, EvidenceGate.positiveSupport] at hx
  · exact Fin.elim0 w
  · exact Fin.elim0 f
  · cases b <;>
      simp [witnessEquivalentFeatureMemberEvidence, MembershipCounts.empiricalMemberEvidence_fullObservationState,
        MembershipCounts.empiricalMembershipAtom, BinaryEvidence.one, EvidenceGate.positiveSupport]

/-- In the equivalence canary, the witness extent is included in the feature
extent. -/
theorem witnessEquivalentFeature_crispExtensionalInherits_witness_feature :
    crispExtensionalInherits EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence
      MembershipConcept.witness MembershipConcept.feature :=
  witnessEquivalentFeature_crispExtensionalInherits .witness .feature

/-- In the equivalence canary, the feature extent is included in the witness
extent. -/
theorem witnessEquivalentFeature_crispExtensionalInherits_feature_witness :
    crispExtensionalInherits EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence
      MembershipConcept.feature MembershipConcept.witness :=
  witnessEquivalentFeature_crispExtensionalInherits .feature .witness

/-- Equivalent empirical extents close into mutually-inheriting formed
concepts. This is the source-side same-intent canary for predicate-level
similarity. -/
theorem witnessEquivalentFeature_formedConcept_mutualInherits_canary :
    WEFInterp.MutualInherits (wefC .witness) (wefC .feature) :=
  ⟨(inherits_ofCrispBaseConcept_iff EvidenceGate.positiveSupport
      witnessEquivalentFeatureMemberEvidence .witness .feature).2
      witnessEquivalentFeature_crispExtensionalInherits_witness_feature,
   (inherits_ofCrispBaseConcept_iff EvidenceGate.positiveSupport
      witnessEquivalentFeatureMemberEvidence .feature .witness).2
      witnessEquivalentFeature_crispExtensionalInherits_feature_witness⟩

/-- The actual formed-concept source supplies the same pair-subset fact as the
raw empirical and finite-table presentations. -/
theorem witnessFeature_formedConcept_pairSubsetRel_canary :
    WIFInterp.PairSubsetRel (wifC .feature) (wifC .feature) (wifC .witness) (wifC .feature) :=
  ⟨witness_formedConcept_inherits_feature_formedConcept_canary,
   WIFInterp.inherits_refl (wifC .feature)⟩

/-- The finite witness/feature table generated by the same formed-concept
source used by the HO ASSOC/PAT bridge.

This is the concrete source table for the witness-feature canary:
it keeps the pair-subset source and the information-gain ASSOC readout tied to
one formed-concept interpretation. -/
noncomputable def witnessFeatureFormedInheritanceTable : FiniteWitnessFeatureTable :=
  AbstractInheritance.formedConceptInheritanceTable
    EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence (wifC .feature) (wifC .witness)

/-- The concrete formed-concept source has no witness-only mass:
formed `witness` inherits formed `feature`, so every witness extent object is
also a feature extent object in the generated 2x2 table. -/
theorem witnessFeatureFormedInheritanceTable_noWitnessOnly :
    witnessFeatureFormedInheritanceTable.witnessOnly = 0 :=
  Interpretation.toFiniteWitnessFeatureTable_witnessOnly_eq_zero_of_inherits
    (I := WIFInterp) (feature := wifC .feature) (witness := wifC .witness)
    witness_formedConcept_inherits_feature_formedConcept_canary

/-- The concrete formed-concept source table exposes the source inheritance as
an exact finite-table VE readout: the witness marginal is the
feature-and-witness joint. -/
theorem witnessFeatureFormedInheritanceTable_veWeight_witness_eq_feature_witness :
    FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
        [⟨MembershipConcept.witness, true⟩] =
      FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩] := by
  simpa [witnessFeatureFormedInheritanceTable] using
    AbstractInheritance.formedConceptInheritanceTable_veWeight_witness_eq_feature_witness_of_inherits
      (G := EvidenceGate.positiveSupport) (M := witnessImpliesFeatureMemberEvidence)
      (feature := wifC .feature) (witness := wifC .witness)
      witness_formedConcept_inherits_feature_formedConcept_canary

/-- For the concrete formed-concept source, zero witness-only mass is not an
extra assumption: it is exactly the extensional-inheritance source condition. -/
theorem witnessFeatureFormedInheritanceTable_noWitnessOnly_iff_extensionalInherits :
    witnessFeatureFormedInheritanceTable.witnessOnly = 0 ↔
      WIFInterp.ExtensionalInherits (wifC .witness) (wifC .feature) := by
  simpa [witnessFeatureFormedInheritanceTable] using
    AbstractInheritance.formedConceptInheritanceTable_witnessOnly_eq_zero_iff_extensionalInherits
      (G := EvidenceGate.positiveSupport) (M := witnessImpliesFeatureMemberEvidence)
      (feature := wifC .feature) (witness := wifC .witness)

/-- The formed-concept source used for the HO pair-subset bridge also has its
ASSOC/log-ratio score generated by the exact finite-table VE query.

This theorem does not identify PAT with ASSOC. It only records that the ASSOC
side of this formed source has the standard information-gain
readout, while PAT remains the separate structural channel handled by the
typed ASSOC/PAT bridge. -/
theorem witnessFeature_formedConcept_assocLogRatio_eq_veQueryScore :
    Interpretation.finiteInheritanceLogRatioBits WIFInterp (wifC .feature) (wifC .witness) =
      logRatioInformationGainFromEvidence
        (if FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
            [⟨MembershipConcept.feature, true⟩] = 0 then 0
        else
          (FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
            [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩] : ℝ) /
            FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
              [⟨MembershipConcept.feature, true⟩])
        ((FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
          [⟨MembershipConcept.witness, true⟩] : ℝ) /
            FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable []) :=
  AbstractInheritance.finiteInheritanceLogRatioBits_formedConceptInterpretation_eq_veQueryScore
    (G := EvidenceGate.positiveSupport) (M := witnessImpliesFeatureMemberEvidence)
    (subConcept := wifC .feature) (superConcept := wifC .witness)

/-- Proof-carrying profile for the concrete formed-concept source.

The fields keep the semantic source together: actual formed concepts provide a
pair-subset fact, an equivalent-source same-intent canary, the source-table
no-witness-only VE equality, and the ASSOC log-ratio readout through the
finite-table VE bridge. Downstream HO ASSOC/PAT theorems consume this profile
through calibrated intent; this profile itself is not a separate PAT
semantics. -/
structure FormedConceptSourceProfile where
  witnessInheritsFeature : WIFInterp.Inherits (wifC .witness) (wifC .feature)
  equivalentWitnessFeatureMutualInherits : WEFInterp.MutualInherits (wefC .witness) (wefC .feature)
  witnessFeaturePairSubset :
    WIFInterp.PairSubsetRel (wifC .feature) (wifC .feature) (wifC .witness) (wifC .feature)
  noWitnessOnlyVEReadout :
    FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
        [⟨MembershipConcept.witness, true⟩] =
      FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩]
  noWitnessOnlyIffExtensionalInherits :
    witnessFeatureFormedInheritanceTable.witnessOnly = 0 ↔
      WIFInterp.ExtensionalInherits (wifC .witness) (wifC .feature)
  assocLogRatioReadout :
    Interpretation.finiteInheritanceLogRatioBits WIFInterp (wifC .feature) (wifC .witness) =
      logRatioInformationGainFromEvidence
        (if FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
            [⟨MembershipConcept.feature, true⟩] = 0 then 0
        else
          (FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
            [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩] : ℝ) /
            FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
              [⟨MembershipConcept.feature, true⟩])
        ((FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable
          [⟨MembershipConcept.witness, true⟩] : ℝ) /
            FiniteWitnessFeatureTable.veWeight witnessFeatureFormedInheritanceTable [])

/-- Concrete formed-concept source package consumed by the public
ASSOC/PAT theorem index. -/
theorem formedConceptSourceProfile : FormedConceptSourceProfile where
  witnessInheritsFeature := witness_formedConcept_inherits_feature_formedConcept_canary
  equivalentWitnessFeatureMutualInherits := witnessEquivalentFeature_formedConcept_mutualInherits_canary
  witnessFeaturePairSubset := witnessFeature_formedConcept_pairSubsetRel_canary
  noWitnessOnlyVEReadout := witnessFeatureFormedInheritanceTable_veWeight_witness_eq_feature_witness
  noWitnessOnlyIffExtensionalInherits := witnessFeatureFormedInheritanceTable_noWitnessOnly_iff_extensionalInherits
  assocLogRatioReadout := witnessFeature_formedConcept_assocLogRatio_eq_veQueryScore

/-- The finite-table version of the canary has the same empirical inheritance
fact. -/
theorem witness_inherits_feature_table_canary :
    WIFTableInterp.Inherits MembershipConcept.witness MembershipConcept.feature := by
  simpa [WIFTableInterp, witnessImpliesFeatureTable, FiniteWitnessFeatureTable.toMembershipCounts,
    witnessImpliesFeatureCounts] using witness_inherits_feature_canary

/-- The factor-graph table's VE query weights expose the same subset fact:
the witness marginal equals the joint feature-and-witness mass because there
are no witness-only cases. -/
theorem witnessImpliesFeatureTable_veWeight_witness_eq_feature_witness :
    FiniteWitnessFeatureTable.veWeight witnessImpliesFeatureTable
        [⟨MembershipConcept.witness, true⟩] =
      FiniteWitnessFeatureTable.veWeight witnessImpliesFeatureTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩] :=
  FiniteWitnessFeatureTable.veWeight_witness_eq_feature_witness_of_no_witnessOnly
    witnessImpliesFeatureTable rfl

/-- The concrete finite-table canary has the same exact source criterion as the
formed-concept source: no witness-only cases iff the witness concept is
extensionally inherited by the feature concept in the table interpretation. -/
theorem witnessImpliesFeatureTable_noWitnessOnly_iff_extensionalInherits :
    witnessImpliesFeatureTable.witnessOnly = 0 ↔
      WIFTableInterp.ExtensionalInherits MembershipConcept.witness MembershipConcept.feature := by
  simpa using FiniteWitnessFeatureTable.witnessOnly_eq_zero_iff_extensionalInherits
    witnessImpliesFeatureTable

/-- The finite witness/feature table supplies the same pair-subset fact as the
raw empirical-counts presentation. -/
theorem witnessFeature_pairSubsetRel_table_canary :
    WIFTableInterp.PairSubsetRel
      MembershipConcept.feature MembershipConcept.feature
      MembershipConcept.witness MembershipConcept.feature :=
  ⟨witness_inherits_feature_table_canary, WIFTableInterp.inherits_refl MembershipConcept.feature⟩

/-- Tiny finite-table guardrail with a real witness-only case.

Here the witness marginal is strictly larger than the feature/witness joint
mass, so the no-witness-only hypothesis in the positive VE source theorem is
load-bearing. -/
def witnessOnlyCounterexampleTable : FiniteWitnessFeatureTable where
  neither := 0
  witnessOnly := 1
  featureOnly := 0
  both := 1
  total_pos := by decide

/-- Negative finite-table source canary: if a witness-only case exists, the
witness marginal need not equal the feature/witness joint. -/
theorem witnessOnlyCounterexampleTable_veWeight_witness_ne_feature_witness :
    FiniteWitnessFeatureTable.veWeight witnessOnlyCounterexampleTable
        [⟨MembershipConcept.witness, true⟩] ≠
      FiniteWitnessFeatureTable.veWeight witnessOnlyCounterexampleTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩] := by
  change MembershipCounts.veWeight
      (FiniteWitnessFeatureTable.toMembershipCounts witnessOnlyCounterexampleTable)
      [⟨MembershipConcept.witness, true⟩] ≠
    MembershipCounts.veWeight
      (FiniteWitnessFeatureTable.toMembershipCounts witnessOnlyCounterexampleTable)
      [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩]
  rw [MembershipCounts.veWeight_witness_true, MembershipCounts.veWeight_feature_witness_true]
  norm_num [FiniteWitnessFeatureTable.toMembershipCounts, MembershipCounts.witnessSupport,
    witnessOnlyCounterexampleTable]

/-- Negative finite-table source canary: the same witness-only case that breaks
the VE equality also breaks the extensional-inheritance source criterion. -/
theorem witnessOnlyCounterexampleTable_not_extensionalInherits :
    ¬ (MembershipCounts.semanticInterpretation
        (FiniteWitnessFeatureTable.toMembershipCounts witnessOnlyCounterexampleTable)).ExtensionalInherits
        MembershipConcept.witness MembershipConcept.feature := fun hExt =>
  (by norm_num [witnessOnlyCounterexampleTable] : witnessOnlyCounterexampleTable.witnessOnly ≠ 0)
    ((FiniteWitnessFeatureTable.witnessOnly_eq_zero_iff_extensionalInherits
      witnessOnlyCounterexampleTable).2 hExt)

/-- Proof-carrying profile for the finite-table source algebra.

This packages the positive no-witness-only VE equality, the pair-subset source
fact it supports, and the matching witness-only counterexamples. It is a
source profile for the empirical/factor-graph side of ASSOC/PAT, not a new rule
semantics. -/
structure FiniteTableSourceProfile where
  noWitnessOnlyVEReadout :
    FiniteWitnessFeatureTable.veWeight witnessImpliesFeatureTable
        [⟨MembershipConcept.witness, true⟩] =
      FiniteWitnessFeatureTable.veWeight witnessImpliesFeatureTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩]
  noWitnessOnlyIffExtensionalInherits :
    witnessImpliesFeatureTable.witnessOnly = 0 ↔
      WIFTableInterp.ExtensionalInherits MembershipConcept.witness MembershipConcept.feature
  pairSubset :
    WIFTableInterp.PairSubsetRel
      MembershipConcept.feature MembershipConcept.feature
      MembershipConcept.witness MembershipConcept.feature
  witnessOnlyCounterexample :
    FiniteWitnessFeatureTable.veWeight witnessOnlyCounterexampleTable
        [⟨MembershipConcept.witness, true⟩] ≠
      FiniteWitnessFeatureTable.veWeight witnessOnlyCounterexampleTable
        [⟨MembershipConcept.feature, true⟩, ⟨MembershipConcept.witness, true⟩]
  witnessOnlyCounterexampleNotExtensionalInherits :
    ¬ (MembershipCounts.semanticInterpretation
        (FiniteWitnessFeatureTable.toMembershipCounts witnessOnlyCounterexampleTable)).ExtensionalInherits
        MembershipConcept.witness MembershipConcept.feature

/-- Concrete finite-table source algebra package consumed by the
public ASSOC/PAT theorem index. -/
theorem finiteTableSourceProfile : FiniteTableSourceProfile where
  noWitnessOnlyVEReadout := witnessImpliesFeatureTable_veWeight_witness_eq_feature_witness
  noWitnessOnlyIffExtensionalInherits := witnessImpliesFeatureTable_noWitnessOnly_iff_extensionalInherits
  pairSubset := witnessFeature_pairSubsetRel_table_canary
  witnessOnlyCounterexample := witnessOnlyCounterexampleTable_veWeight_witness_ne_feature_witness
  witnessOnlyCounterexampleNotExtensionalInherits := witnessOnlyCounterexampleTable_not_extensionalInherits

/-! ## OSLF pattern-coded source syntax -/

/-- The concrete OSLF pattern type used to name the finite-table
source concepts. -/
abbrev MembershipSourcePattern := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern

/-- OSLF interface name for the feature concept in the finite-table canary. -/
def membershipFeaturePattern : MembershipSourcePattern :=
  .apply "membership-source-feature" []

/-- OSLF interface name for the witness concept in the finite-table canary. -/
def membershipWitnessPattern : MembershipSourcePattern :=
  .apply "membership-source-witness" []

/-- Tiny classifier from OSLF pattern names into the membership
concepts. Unknown patterns default to `feature`; the named witness pattern is
the only witness-classified pattern in this minimal source syntax. -/
def membershipPatternConcept (p : MembershipSourcePattern) : MembershipConcept :=
  if p = membershipWitnessPattern then MembershipConcept.witness else MembershipConcept.feature

/-- The concrete feature and witness OSLF names are distinct. -/
theorem membershipFeaturePattern_ne_witnessPattern :
    membershipFeaturePattern ≠ membershipWitnessPattern := by decide

/-- The feature OSLF name classifies as the feature concept. -/
theorem membershipPatternConcept_feature :
    membershipPatternConcept membershipFeaturePattern = MembershipConcept.feature := by
  simp [membershipPatternConcept, membershipFeaturePattern_ne_witnessPattern]

/-- The witness OSLF name classifies as the witness concept. -/
theorem membershipPatternConcept_witness :
    membershipPatternConcept membershipWitnessPattern = MembershipConcept.witness := by
  simp [membershipPatternConcept]

/-- Role-wrapped OSLF pattern syntax for concept sources.

The role name supplies the concept channel while the payload stays available to
carry richer concrete syntax. This is a source classifier over OSLF patterns,
not a new ASSOC/PAT evidence semantics. -/
def rolePattern (role : String) (payload : MembershipSourcePattern) : MembershipSourcePattern :=
  .apply "membership-source-role" [.apply role [], payload]

/-- Richer pattern classifier.

Role-wrapped patterns classify by their explicit role. Other patterns fall
back to the tiny literal classifier above, so the original finite-table canary
remains a special case. -/
def rolePatternConcept : MembershipSourcePattern → MembershipConcept
  | .apply "membership-source-role" [.apply "witness" [], _] => MembershipConcept.witness
  | .apply "membership-source-role" [.apply "feature" [], _] => MembershipConcept.feature
  | p => membershipPatternConcept p

/-- Any role-wrapped feature payload classifies as the feature concept. -/
theorem rolePatternConcept_featureRole (payload : MembershipSourcePattern) :
    rolePatternConcept (rolePattern "feature" payload) = MembershipConcept.feature := rfl

/-- Any role-wrapped witness payload classifies as the witness concept. -/
theorem rolePatternConcept_witnessRole (payload : MembershipSourcePattern) :
    rolePatternConcept (rolePattern "witness" payload) = MembershipConcept.witness := rfl

/-- A role outside the source vocabulary falls back to the underlying
literal classifier. The concrete fallback remains feature for this canary. -/
theorem rolePatternConcept_otherRole_fallback (payload : MembershipSourcePattern) :
    rolePatternConcept (rolePattern "distractor" payload) = MembershipConcept.feature := by
  simp [rolePatternConcept, rolePattern, membershipPatternConcept, membershipWitnessPattern]

/-- Negative classifier guardrail: a feature role never classifies as witness. -/
theorem rolePatternConcept_featureRole_ne_witness (payload : MembershipSourcePattern) :
    rolePatternConcept (rolePattern "feature" payload) ≠ MembershipConcept.witness := by
  simp [rolePatternConcept_featureRole payload]

/-- Negative classifier guardrail: a witness role never classifies as feature. -/
theorem rolePatternConcept_witnessRole_ne_feature (payload : MembershipSourcePattern) :
    rolePatternConcept (rolePattern "witness" payload) ≠ MembershipConcept.feature := by
  simp [rolePatternConcept_witnessRole payload]

/-- Negative classifier guardrail: an out-of-vocabulary role's concrete
fallback is not witness in this finite canary. -/
theorem rolePatternConcept_otherRole_ne_witness (payload : MembershipSourcePattern) :
    rolePatternConcept (rolePattern "distractor" payload) ≠ MembershipConcept.witness := by
  simp [rolePatternConcept_otherRole_fallback payload]

/-- Rich feature source: a role wrapper with a nontrivial payload. -/
def roleFeaturePattern : MembershipSourcePattern :=
  rolePattern "feature" (.apply "observed" [membershipFeaturePattern])

/-- Rich witness source: a role wrapper with a nontrivial payload. -/
def roleWitnessPattern : MembershipSourcePattern :=
  rolePattern "witness" (.apply "observed" [membershipWitnessPattern])

/-- The rich feature and witness source patterns are syntactically distinct. -/
theorem roleFeaturePattern_ne_witnessPattern :
    roleFeaturePattern ≠ roleWitnessPattern := by decide

/-- The concrete rich feature source classifies as the feature concept. -/
theorem rolePatternConcept_feature :
    rolePatternConcept roleFeaturePattern = MembershipConcept.feature :=
  rolePatternConcept_featureRole _

/-- The concrete rich witness source classifies as the witness concept. -/
theorem rolePatternConcept_witness :
    rolePatternConcept roleWitnessPattern = MembershipConcept.witness :=
  rolePatternConcept_witnessRole _

/-- Classifier-parametric pattern-coded finite-table transport.

Any OSLF pattern classifier with designated feature and witness patterns can
feed the existing finite-table pair-subset source into the predicate-vocabulary
ASSOC/PAT target. The classifier supplies only the source typing; the evidence
flow remains the existing calibrated-intent bridge. -/
theorem patternCoded_pairSubsetRel_transports_to_predicateVocabulary_of_classifies
    (conceptOf : MembershipSourcePattern → MembershipConcept)
    (featurePattern witnessPattern : MembershipSourcePattern)
    (hFeature : conceptOf featurePattern = MembershipConcept.feature)
    (hWitness : conceptOf witnessPattern = MembershipConcept.witness)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipSourcePattern → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning (conceptOf p)).intent)
    {AssocState : Type} (W : AssocState) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W
      (code featurePattern) (code featurePattern) (code witnessPattern) (code featurePattern) := by
  let conceptCode : MembershipConcept → Pred
    | .feature => code featurePattern
    | .witness => code witnessPattern
  have hCalConcept : ∀ {p : MembershipConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (conceptCode p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning p).intent := by
    intro p r
    cases p
    · simpa [conceptCode, hFeature] using (hCal (p := featurePattern) (r := r))
    · simpa [conceptCode, hWitness] using (hCal (p := witnessPattern) (r := r))
  simpa [conceptCode] using
    predicateVocabularyIntensionalPairSubsetRel_of_finiteWitnessFeatureTablePairSubsetRel_viaIntentCalibration
      witnessImpliesFeatureTable M σ conceptCode decode attrOf hCalConcept W
      witnessFeature_pairSubsetRel_table_canary

/-- Proof-carrying profile for the pattern-coded finite-table
interface.

The profile records that concrete OSLF pattern names select the same
witness/feature source algebra already proven for the finite table. It is a
source classifier for the existing calibrated-intent bridge, not a new
ASSOC/PAT semantics. -/
structure PatternCodedSourceProfile where
  featureClassifies : membershipPatternConcept membershipFeaturePattern = MembershipConcept.feature
  witnessClassifies : membershipPatternConcept membershipWitnessPattern = MembershipConcept.witness
  featureWitnessDistinct : membershipFeaturePattern ≠ membershipWitnessPattern
  finiteTableSource : FiniteTableSourceProfile

/-- Concrete pattern-coded source package consumed by the public
ASSOC/PAT theorem index. -/
theorem patternCodedSourceProfile : PatternCodedSourceProfile where
  featureClassifies := membershipPatternConcept_feature
  witnessClassifies := membershipPatternConcept_witness
  featureWitnessDistinct := membershipFeaturePattern_ne_witnessPattern
  finiteTableSource := finiteTableSourceProfile

/-- End-to-end pattern-coded finite-table canary.

The concrete OSLF pattern names for `feature` and `witness` are first classified
into the finite witness/feature table. The already-proven finite
table pair-subset source then feeds the finite HO predicate-vocabulary
ASSOC/PAT target through the same calibrated-intent seam. -/
theorem patternCoded_pairSubsetRel_transports_to_predicateVocabulary_viaFiniteTableCalibration
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipSourcePattern → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning (membershipPatternConcept p)).intent)
    {AssocState : Type} (W : AssocState) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W
      (code membershipFeaturePattern) (code membershipFeaturePattern)
      (code membershipWitnessPattern) (code membershipFeaturePattern) :=
  patternCoded_pairSubsetRel_transports_to_predicateVocabulary_of_classifies
    membershipPatternConcept membershipFeaturePattern membershipWitnessPattern
    membershipPatternConcept_feature membershipPatternConcept_witness
    M σ code decode attrOf hCal W

/-- Rich role-pattern finite-table transport.

The source patterns are no longer bare concept names: they are role wrappers
with payloads. The proof is still the classifier-parametric finite-table
transport above, so richer syntax does not create a parallel ASSOC/PAT
semantics. -/
theorem rolePatternCoded_pairSubsetRel_transports_to_predicateVocabulary_viaFiniteTableCalibration
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipSourcePattern → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning (rolePatternConcept p)).intent)
    {AssocState : Type} (W : AssocState) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W
      (code roleFeaturePattern) (code roleFeaturePattern)
      (code roleWitnessPattern) (code roleFeaturePattern) :=
  patternCoded_pairSubsetRel_transports_to_predicateVocabulary_of_classifies
    rolePatternConcept roleFeaturePattern roleWitnessPattern
    rolePatternConcept_feature rolePatternConcept_witness
    M σ code decode attrOf hCal W

/-- Proof-carrying profile for the richer role-pattern source.

This records the payload-parametric role classifier and the concrete rich
feature/witness source used by the rule-facing transport. -/
structure RolePatternCodedSourceProfile where
  featureRoleClassifies : ∀ payload, rolePatternConcept (rolePattern "feature" payload) = .feature
  witnessRoleClassifies : ∀ payload, rolePatternConcept (rolePattern "witness" payload) = .witness
  otherRoleFallsBack : ∀ payload, rolePatternConcept (rolePattern "distractor" payload) = .feature
  featureRoleNotWitness : ∀ payload, rolePatternConcept (rolePattern "feature" payload) ≠ .witness
  witnessRoleNotFeature : ∀ payload, rolePatternConcept (rolePattern "witness" payload) ≠ .feature
  otherRoleNotWitness : ∀ payload, rolePatternConcept (rolePattern "distractor" payload) ≠ .witness
  richFeatureWitnessDistinct : roleFeaturePattern ≠ roleWitnessPattern
  finiteTableSource : FiniteTableSourceProfile

/-- Concrete richer role-pattern source package. -/
theorem rolePatternCodedSourceProfile : RolePatternCodedSourceProfile where
  featureRoleClassifies := rolePatternConcept_featureRole
  witnessRoleClassifies := rolePatternConcept_witnessRole
  otherRoleFallsBack := rolePatternConcept_otherRole_fallback
  featureRoleNotWitness := rolePatternConcept_featureRole_ne_witness
  witnessRoleNotFeature := rolePatternConcept_witnessRole_ne_feature
  otherRoleNotWitness := rolePatternConcept_otherRole_ne_witness
  richFeatureWitnessDistinct := roleFeaturePattern_ne_witnessPattern
  finiteTableSource := finiteTableSourceProfile

private theorem patternCoded_semanticLayerAssocPatEvidence_mono_of_classifies
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (conceptOf : MembershipSourcePattern → MembershipConcept)
    (featurePattern witnessPattern : MembershipSourcePattern)
    (hFeature : conceptOf featurePattern = .feature)
    (hWitness : conceptOf witnessPattern = .witness)
    (layer : SemanticInheritanceLayer) (hLayer : semanticLayerIntensionalFacing layer)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : MembershipSourcePattern → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning (conceptOf p)).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : IntensionalScoreModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State} :
    semanticLayerEvidence layer .assoc W pairEnc (code featurePattern) (code featurePattern) ≤
        semanticLayerEvidence layer .assoc W pairEnc (code witnessPattern) (code featurePattern) ∧
      semanticLayerEvidence layer .pat W pairEnc (code featurePattern) (code featurePattern) ≤
        semanticLayerEvidence layer .pat W pairEnc (code witnessPattern) (code featurePattern) :=
  semanticLayerAssocPatEvidence_mono_of_predicateVocabularyWeightedPairOrderRankScore
    layer hLayer M σ decode pairEnc model
    hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight hAssocScore hPatScore
    (patternCoded_pairSubsetRel_transports_to_predicateVocabulary_of_classifies
      conceptOf featurePattern witnessPattern hFeature hWitness M σ code decode attrOf hCal W)

/-- Pattern-coded finite-table transport drives typed semantic-layer ASSOC/PAT
evidence monotonicity.

This is the rule-facing consumer of the OSLF pattern source above: the concrete
pattern names supply the pair-subset relation, while the typed layer still
selects the existing weighted ASSOC/PAT evidence channels. -/
theorem patternCoded_semanticLayerAssocPatEvidence_mono_viaFiniteTableCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (layer : SemanticInheritanceLayer) (hLayer : semanticLayerIntensionalFacing layer)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : MembershipSourcePattern → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning (membershipPatternConcept p)).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : IntensionalScoreModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State} :
    semanticLayerEvidence layer .assoc W pairEnc
        (code membershipFeaturePattern) (code membershipFeaturePattern) ≤
        semanticLayerEvidence layer .assoc W pairEnc
          (code membershipWitnessPattern) (code membershipFeaturePattern) ∧
      semanticLayerEvidence layer .pat W pairEnc
        (code membershipFeaturePattern) (code membershipFeaturePattern) ≤
        semanticLayerEvidence layer .pat W pairEnc
          (code membershipWitnessPattern) (code membershipFeaturePattern) :=
  patternCoded_semanticLayerAssocPatEvidence_mono_of_classifies
    membershipPatternConcept membershipFeaturePattern membershipWitnessPattern
    membershipPatternConcept_feature membershipPatternConcept_witness
    layer hLayer M σ code decode attrOf hCal pairEnc model
    hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight hAssocScore hPatScore

/-- Rich role-pattern finite-table transport drives typed semantic-layer
ASSOC/PAT evidence monotonicity.

This is the same consumer theorem as the bare pattern-coded canary, but the
source patterns are role wrappers with payloads. The proof deliberately routes
through the existing rich classifier transport and the shared typed
semantic-layer ASSOC/PAT monotonicity theorem. -/
theorem rolePatternCoded_semanticLayerAssocPatEvidence_mono_viaFiniteTableCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (layer : SemanticInheritanceLayer) (hLayer : semanticLayerIntensionalFacing layer)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : MembershipSourcePattern → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning (rolePatternConcept p)).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : IntensionalScoreModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State} :
    semanticLayerEvidence layer .assoc W pairEnc
        (code roleFeaturePattern) (code roleFeaturePattern) ≤
        semanticLayerEvidence layer .assoc W pairEnc
          (code roleWitnessPattern) (code roleFeaturePattern) ∧
      semanticLayerEvidence layer .pat W pairEnc
        (code roleFeaturePattern) (code roleFeaturePattern) ≤
        semanticLayerEvidence layer .pat W pairEnc
          (code roleWitnessPattern) (code roleFeaturePattern) :=
  patternCoded_semanticLayerAssocPatEvidence_mono_of_classifies
    rolePatternConcept roleFeaturePattern roleWitnessPattern
    rolePatternConcept_feature rolePatternConcept_witness
    layer hLayer M σ code decode attrOf hCal pairEnc model
    hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight hAssocScore hPatScore

/-- Proof-carrying profile for the pattern-coded semantic-layer
consumer.

This packages the source classifier together with the theorem that consumes it
through the existing typed semantic-layer ASSOC/PAT monotonicity bridge. It is
not a new semantics and it does not assert numeric endpoint tightness. -/
structure PatternCodedSemanticLayerConsumerProfile where
  source : PatternCodedSourceProfile
  semanticLayerAssocPatMono :
    ∀ {Base : Type u} {Const : Ty Base → Type v} {State Pred PairQuery : Type}
      [EvidenceType State]
      [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
      (layer : SemanticInheritanceLayer) (_hLayer : semanticLayerIntensionalFacing layer)
      (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
      (code : MembershipSourcePattern → Pred)
      (decode : Pred → UnaryPredicate (Const := Const) σ)
      (attrOf : Pred → MembershipConcept)
      (_hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
        r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
          attrOf r ∈ (WIFTableInterp.meaning (membershipPatternConcept p)).intent)
      (pairEnc : InheritanceQueryBuilder Pred PairQuery)
      (model : IntensionalScoreModel (State := State) pairEnc)
      {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
      (_hAssocLeftWeight : 0 ≤ assocLeftWeight) (_hAssocRightWeight : 0 ≤ assocRightWeight)
      (_hPatLeftWeight : 0 ≤ patLeftWeight) (_hPatRightWeight : 0 ≤ patRightWeight)
      (_hAssocScore : ∀ (W : State) (a b : Pred),
        model.assocScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
      (_hPatScore : ∀ (W : State) (a b : Pred),
        model.patScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
      {W : State},
      semanticLayerEvidence layer .assoc W pairEnc
          (code membershipFeaturePattern) (code membershipFeaturePattern) ≤
          semanticLayerEvidence layer .assoc W pairEnc
            (code membershipWitnessPattern) (code membershipFeaturePattern) ∧
        semanticLayerEvidence layer .pat W pairEnc
          (code membershipFeaturePattern) (code membershipFeaturePattern) ≤
          semanticLayerEvidence layer .pat W pairEnc
            (code membershipWitnessPattern) (code membershipFeaturePattern)

/-- Concrete pattern-coded semantic-layer consumer package. -/
theorem patternCodedSemanticLayerConsumerProfile : PatternCodedSemanticLayerConsumerProfile where
  source := patternCodedSourceProfile
  semanticLayerAssocPatMono := @patternCoded_semanticLayerAssocPatEvidence_mono_viaFiniteTableCalibration

/-- Proof-carrying profile for the richer role-pattern semantic-layer
consumer.

The source classifier recognizes payload-carrying role wrappers before the same
finite-table and typed semantic-layer ASSOC/PAT machinery consumes the source.
It is intentionally a source-syntax refinement, not a new evidence semantics. -/
structure RichPatternCodedSemanticLayerConsumerProfile where
  source : RolePatternCodedSourceProfile
  semanticLayerAssocPatMono :
    ∀ {Base : Type u} {Const : Ty Base → Type v} {State Pred PairQuery : Type}
      [EvidenceType State]
      [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
      (layer : SemanticInheritanceLayer) (_hLayer : semanticLayerIntensionalFacing layer)
      (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
      (code : MembershipSourcePattern → Pred)
      (decode : Pred → UnaryPredicate (Const := Const) σ)
      (attrOf : Pred → MembershipConcept)
      (_hCal : ∀ {p : MembershipSourcePattern} {r : Pred},
        r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
          attrOf r ∈ (WIFTableInterp.meaning (rolePatternConcept p)).intent)
      (pairEnc : InheritanceQueryBuilder Pred PairQuery)
      (model : IntensionalScoreModel (State := State) pairEnc)
      {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
      (_hAssocLeftWeight : 0 ≤ assocLeftWeight) (_hAssocRightWeight : 0 ≤ assocRightWeight)
      (_hPatLeftWeight : 0 ≤ patLeftWeight) (_hPatRightWeight : 0 ≤ patRightWeight)
      (_hAssocScore : ∀ (W : State) (a b : Pred),
        model.assocScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
      (_hPatScore : ∀ (W : State) (a b : Pred),
        model.patScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
      {W : State},
      semanticLayerEvidence layer .assoc W pairEnc
          (code roleFeaturePattern) (code roleFeaturePattern) ≤
          semanticLayerEvidence layer .assoc W pairEnc
            (code roleWitnessPattern) (code roleFeaturePattern) ∧
        semanticLayerEvidence layer .pat W pairEnc
          (code roleFeaturePattern) (code roleFeaturePattern) ≤
          semanticLayerEvidence layer .pat W pairEnc
            (code roleWitnessPattern) (code roleFeaturePattern)

/-- Concrete richer role-pattern semantic-layer consumer package. -/
theorem richPatternCodedSemanticLayerConsumerProfile : RichPatternCodedSemanticLayerConsumerProfile where
  source := rolePatternCodedSourceProfile
  semanticLayerAssocPatMono := @rolePatternCoded_semanticLayerAssocPatEvidence_mono_viaFiniteTableCalibration

/-- End-to-end empirical canary: the concrete 2x2 table's pair-subset fact
feeds the finite HO predicate-vocabulary ASSOC/PAT target once the decoded
predicate vocabulary is calibrated to empirical intent. -/
theorem witnessFeature_pairSubsetRel_transports_to_predicateVocabulary_viaEmpiricalCalibration
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ ((MembershipCounts.semanticInterpretation witnessImpliesFeatureCounts).meaning p).intent)
    {AssocState : Type} (W : AssocState) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W
      (code .feature) (code .feature) (code .witness) (code .feature) :=
  predicateVocabularyIntensionalPairSubsetRel_of_empiricalPairSubsetRel_viaIntentCalibration
    witnessImpliesFeatureCounts M σ code decode attrOf hCal W witnessFeature_pairSubsetRel_canary

/-- End-to-end finite-table canary: the factor-graph table source supplies the
same HO ASSOC/PAT pair-subset target under calibrated intent. -/
theorem witnessFeature_pairSubsetRel_transports_to_predicateVocabulary_viaFiniteTableCalibration
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : MembershipConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : MembershipConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFTableInterp.meaning p).intent)
    {AssocState : Type} (W : AssocState) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W
      (code .feature) (code .feature) (code .witness) (code .feature) :=
  predicateVocabularyIntensionalPairSubsetRel_of_finiteWitnessFeatureTablePairSubsetRel_viaIntentCalibration
    witnessImpliesFeatureTable M σ code decode attrOf hCal W witnessFeature_pairSubsetRel_table_canary

/-- End-to-end formed-concept canary: the actual formed concepts generated
from the tiny empirical membership relation feed the same finite HO
predicate-vocabulary ASSOC/PAT target under calibrated intent. -/
theorem witnessFeature_pairSubsetRel_transports_to_predicateVocabulary_viaFormedConceptCalibration
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : WIFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WIFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFInterp.meaning p).intent)
    {AssocState : Type} (W : AssocState) :
    predicateVocabularyIntensionalPairSubsetRel M σ decode W
      (code (wifC .feature)) (code (wifC .feature)) (code (wifC .witness)) (code (wifC .feature)) :=
  predicateVocabularyIntensionalPairSubsetRel_of_formedConceptPairSubsetRel_viaIntentCalibration
    EvidenceGate.positiveSupport witnessImpliesFeatureMemberEvidence M σ code decode attrOf hCal W
    witnessFeature_formedConcept_pairSubsetRel_canary

/-- End-to-end formed-concept same-intent canary: equivalent empirical
witness/feature extents close into mutually-inheriting formed concepts, and
that source-level similarity feeds the finite HO predicate-vocabulary
same-intent target under calibrated intent. -/
theorem witnessEquivalentFeature_sameIntent_transports_to_predicateVocabulary_viaFormedConceptCalibration
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base)
    {Pred : Type} (code : WEFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WEFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WEFInterp.meaning p).intent) :
    predicateVocabularySameIntent M σ decode (code (wefC .witness)) (code (wefC .feature)) :=
  predicateVocabularySameIntent_of_formedConceptMutualInherits_viaIntentCalibration
    EvidenceGate.positiveSupport witnessEquivalentFeatureMemberEvidence M σ code decode attrOf hCal
    witnessEquivalentFeature_formedConcept_mutualInherits_canary

/-- Formed-concept same-intent drives equality of the ASSOC and PAT evidence
channels for weighted finite-vocabulary predicate-pair scores.

This is a rule-facing consumer of the formed-concept similarity canary: the
source is actual concept formation, while the evidence equality is supplied by
the existing ASSOC/PAT score-family bridge. -/
theorem witnessEquivalentFeature_assocPatEvidence_eq_viaFormedConceptCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : WEFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WEFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WEFInterp.meaning p).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : IntensionalScoreModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State} :
    intensionalAssocEvidence W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
        intensionalAssocEvidence W pairEnc (code (wefC .feature)) (code (wefC .feature)) ∧
      intensionalPATEvidence W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
        intensionalPATEvidence W pairEnc (code (wefC .feature)) (code (wefC .feature)) :=
  let hSame := witnessEquivalentFeature_sameIntent_transports_to_predicateVocabulary_viaFormedConceptCalibration
    M σ code decode attrOf hCal
  assocPatEvidence_eq_of_predicateVocabularyWeightedPairOrderRankScore_sameIntent
    M σ decode pairEnc model hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight
    hAssocScore hPatScore hSame hSame

/-- Typed semantic-layer version of the formed-concept same-intent consumer.

The formed-concept source still supplies same intent; the semantic-layer tag
only selects the existing ASSOC/PAT channel. Extensional and mixed tags are
excluded by the explicit `semanticLayerIntensionalFacing` premise. -/
theorem witnessEquivalentFeature_semanticLayerAssocPatEvidence_eq_viaFormedConceptCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (layer : SemanticInheritanceLayer) (hLayer : semanticLayerIntensionalFacing layer)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : WEFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WEFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WEFInterp.meaning p).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : IntensionalScoreModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State} :
    semanticLayerEvidence layer .assoc W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
        semanticLayerEvidence layer .assoc W pairEnc (code (wefC .feature)) (code (wefC .feature)) ∧
      semanticLayerEvidence layer .pat W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
        semanticLayerEvidence layer .pat W pairEnc (code (wefC .feature)) (code (wefC .feature)) :=
  let hSame := witnessEquivalentFeature_sameIntent_transports_to_predicateVocabulary_viaFormedConceptCalibration
    M σ code decode attrOf hCal
  semanticLayerAssocPatEvidence_eq_of_predicateVocabularyWeightedPairOrderRankScore_sameIntent
    layer hLayer M σ decode pairEnc model
    hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight hAssocScore hPatScore hSame hSame

/-- Proof-carrying profile for the formed-concept ASSOC/PAT semantic-layer
equality theorem.

The source is the actual formed-concept mutual-inheritance canary.
The consumer theorem routes same intent through the existing typed semantic
layer, so only intensional-facing layers expose ASSOC/PAT equality. This is a
reader-facing package for the proven equality theorem, not a new ASSOC/PAT
semantics. -/
structure FormedConceptSemanticLayerAssocPatEqualityProfile where
  source : FormedConceptSourceProfile
  assocPatEqOfIntensionalFacing :
    ∀ {Base : Type u} {Const : Ty Base → Type v} {State Pred PairQuery : Type}
      [EvidenceType State]
      [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
      (layer : SemanticInheritanceLayer) (_hLayer : semanticLayerIntensionalFacing layer)
      (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
      (code : WEFConcept → Pred)
      (decode : Pred → UnaryPredicate (Const := Const) σ)
      (attrOf : Pred → MembershipConcept)
      (_hCal : ∀ {p : WEFConcept} {r : Pred},
        r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
          attrOf r ∈ (WEFInterp.meaning p).intent)
      (pairEnc : InheritanceQueryBuilder Pred PairQuery)
      (model : IntensionalScoreModel (State := State) pairEnc)
      {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
      (_hAssocLeftWeight : 0 ≤ assocLeftWeight) (_hAssocRightWeight : 0 ≤ assocRightWeight)
      (_hPatLeftWeight : 0 ≤ patLeftWeight) (_hPatRightWeight : 0 ≤ patRightWeight)
      (_hAssocScore : ∀ (W : State) (a b : Pred),
        model.assocScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
      (_hPatScore : ∀ (W : State) (a b : Pred),
        model.patScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
      {W : State},
      semanticLayerEvidence layer .assoc W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
          semanticLayerEvidence layer .assoc W pairEnc (code (wefC .feature)) (code (wefC .feature)) ∧
        semanticLayerEvidence layer .pat W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
          semanticLayerEvidence layer .pat W pairEnc (code (wefC .feature)) (code (wefC .feature))

/-- Concrete formed-concept ASSOC/PAT semantic-layer equality package. -/
theorem formedConceptSemanticLayerAssocPatEqualityProfile :
    FormedConceptSemanticLayerAssocPatEqualityProfile where
  source := formedConceptSourceProfile
  assocPatEqOfIntensionalFacing :=
    @witnessEquivalentFeature_semanticLayerAssocPatEvidence_eq_viaFormedConceptCalibration

/-- Mixed evidence preservation for the same formed-concept same-intent source.

The extensional channel is deliberately an explicit hypothesis: formed-concept
same-intent preserves the ASSOC/PAT channels through the existing score-family
bridge, but mixed evidence is preserved only when the extensional channel is
also known to match. -/
theorem witnessEquivalentFeature_mixedEvidence_eq_viaFormedConceptCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : WEFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WEFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WEFInterp.meaning p).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (m : AssocPatSemanticModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      m.scoreModel.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      m.scoreModel.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State}
    (hExt : extensionalEvidence W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
      extensionalEvidence W pairEnc (code (wefC .feature)) (code (wefC .feature))) :
    mixedEvidence W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
      mixedEvidence W pairEnc (code (wefC .feature)) (code (wefC .feature)) :=
  let hSame := witnessEquivalentFeature_sameIntent_transports_to_predicateVocabulary_viaFormedConceptCalibration
    M σ code decode attrOf hCal
  mixedEvidence_eq_of_assocPatSemanticModel_predicateVocabularyWeightedPairOrderRankScore_sameIntent
    M σ decode pairEnc m hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight
    hAssocScore hPatScore hExt hSame hSame

/-- Formed-concept same-intent turns the typed mixed/extensional channel
separation theorem into a concrete consumer.

The source is the actual `witnessEquivalentFeature` formed-concept calibration
canary: formed concepts provide same intent, weighted ASSOC/PAT correspondences
fix the intensional channels, and a left-cancellable mixed combiner makes mixed
evidence equality equivalent to extensional evidence equality. -/
theorem witnessEquivalentFeature_semanticLayerMixedEvidence_eq_iff_extensionalEvidence_eq_viaFormedConceptCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : WEFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WEFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WEFInterp.meaning p).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (m : AssocPatSemanticModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      m.scoreModel.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      m.scoreModel.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    (hCancel : ∀ {x y assoc pat : BinaryEvidence}, m.combine x assoc pat = m.combine y assoc pat → x = y)
    {W : State} :
    semanticLayerEvidence .mixed .assoc W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
        semanticLayerEvidence .mixed .assoc W pairEnc (code (wefC .feature)) (code (wefC .feature)) ↔
      semanticLayerEvidence .extensional .assoc W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
        semanticLayerEvidence .extensional .assoc W pairEnc (code (wefC .feature)) (code (wefC .feature)) :=
  let hSame := witnessEquivalentFeature_sameIntent_transports_to_predicateVocabulary_viaFormedConceptCalibration
    M σ code decode attrOf hCal
  semanticLayerMixedEvidence_eq_iff_extensionalEvidence_eq_of_predicateVocabularyWeightedPairOrderRankScore_sameIntent
    M σ decode pairEnc m hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight
    hAssocScore hPatScore hCancel hSame hSame

/-- Proof-carrying profile for the formed-concept mixed semantic-layer
boundary.

The source is actual concept formation. The consumer theorem says
that, once same intent fixes the ASSOC/PAT channels, mixed-channel equality is
equivalent to extensional equality exactly under the explicit cancellativity
side condition. This is a boundary package, not a new mixed semantics. -/
structure FormedConceptMixedSemanticLayerBoundaryProfile where
  source : FormedConceptSourceProfile
  mixedEqIffExtensionalEq :
    ∀ {Base : Type u} {Const : Ty Base → Type v} {State Pred PairQuery : Type}
      [EvidenceType State]
      [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
      (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
      (code : WEFConcept → Pred)
      (decode : Pred → UnaryPredicate (Const := Const) σ)
      (attrOf : Pred → MembershipConcept)
      (_hCal : ∀ {p : WEFConcept} {r : Pred},
        r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
          attrOf r ∈ (WEFInterp.meaning p).intent)
      (pairEnc : InheritanceQueryBuilder Pred PairQuery)
      (m : AssocPatSemanticModel (State := State) pairEnc)
      {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
      (_hAssocLeftWeight : 0 ≤ assocLeftWeight) (_hAssocRightWeight : 0 ≤ assocRightWeight)
      (_hPatLeftWeight : 0 ≤ patLeftWeight) (_hPatRightWeight : 0 ≤ patRightWeight)
      (_hAssocScore : ∀ (W : State) (a b : Pred),
        m.scoreModel.assocScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
      (_hPatScore : ∀ (W : State) (a b : Pred),
        m.scoreModel.patScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
      (_hCancel : ∀ {x y assoc pat : BinaryEvidence}, m.combine x assoc pat = m.combine y assoc pat → x = y)
      {W : State},
      semanticLayerEvidence .mixed .assoc W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
          semanticLayerEvidence .mixed .assoc W pairEnc (code (wefC .feature)) (code (wefC .feature)) ↔
        semanticLayerEvidence .extensional .assoc W pairEnc (code (wefC .witness)) (code (wefC .witness)) =
          semanticLayerEvidence .extensional .assoc W pairEnc (code (wefC .feature)) (code (wefC .feature))

/-- Concrete formed-concept mixed semantic-layer boundary package. -/
theorem formedConceptMixedSemanticLayerBoundaryProfile :
    FormedConceptMixedSemanticLayerBoundaryProfile where
  source := formedConceptSourceProfile
  mixedEqIffExtensionalEq :=
    @witnessEquivalentFeature_semanticLayerMixedEvidence_eq_iff_extensionalEvidence_eq_viaFormedConceptCalibration

/-- Formed-concept pair-subset transport drives typed semantic-layer ASSOC/PAT
evidence monotonicity.

The actual formed-concept source supplies the pair-subset relation; the layer
tag only chooses the existing ASSOC/PAT channel through the typed semantic gate. -/
theorem witnessFeature_semanticLayerAssocPatEvidence_mono_viaFormedConceptCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (layer : SemanticInheritanceLayer) (hLayer : semanticLayerIntensionalFacing layer)
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : WIFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WIFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFInterp.meaning p).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : IntensionalScoreModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    {W : State} :
    semanticLayerEvidence layer .assoc W pairEnc (code (wifC .feature)) (code (wifC .feature)) ≤
        semanticLayerEvidence layer .assoc W pairEnc (code (wifC .witness)) (code (wifC .feature)) ∧
      semanticLayerEvidence layer .pat W pairEnc (code (wifC .feature)) (code (wifC .feature)) ≤
        semanticLayerEvidence layer .pat W pairEnc (code (wifC .witness)) (code (wifC .feature)) :=
  semanticLayerAssocPatEvidence_mono_of_predicateVocabularyWeightedPairOrderRankScore
    layer hLayer M σ decode pairEnc model
    hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight hAssocScore hPatScore
    (witnessFeature_pairSubsetRel_transports_to_predicateVocabulary_viaFormedConceptCalibration
      M σ code decode attrOf hCal W)

/-- Proof-carrying profile for the formed-concept ASSOC/PAT semantic-layer
monotonicity theorem.

The source is the actual formed-concept pair-subset canary. The
consumer theorem routes it through the existing typed semantic-layer gate, so
the layer must be intensional-facing and the ASSOC/PAT score channels must be
the nonnegatively weighted finite-vocabulary scores. This packages an existing
theorem; it does not introduce a parallel ASSOC/PAT semantics. -/
structure FormedConceptSemanticLayerAssocPatMonotonicityProfile where
  source : FormedConceptSourceProfile
  assocPatMonoOfIntensionalFacing :
    ∀ {Base : Type u} {Const : Ty Base → Type v} {State Pred PairQuery : Type}
      [EvidenceType State]
      [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
      (layer : SemanticInheritanceLayer) (_hLayer : semanticLayerIntensionalFacing layer)
      (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
      (code : WIFConcept → Pred)
      (decode : Pred → UnaryPredicate (Const := Const) σ)
      (attrOf : Pred → MembershipConcept)
      (_hCal : ∀ {p : WIFConcept} {r : Pred},
        r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
          attrOf r ∈ (WIFInterp.meaning p).intent)
      (pairEnc : InheritanceQueryBuilder Pred PairQuery)
      (model : IntensionalScoreModel (State := State) pairEnc)
      {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
      (_hAssocLeftWeight : 0 ≤ assocLeftWeight) (_hAssocRightWeight : 0 ≤ assocRightWeight)
      (_hPatLeftWeight : 0 ≤ patLeftWeight) (_hPatRightWeight : 0 ≤ patRightWeight)
      (_hAssocScore : ∀ (W : State) (a b : Pred),
        model.assocScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
      (_hPatScore : ∀ (W : State) (a b : Pred),
        model.patScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
      {W : State},
      semanticLayerEvidence layer .assoc W pairEnc (code (wifC .feature)) (code (wifC .feature)) ≤
          semanticLayerEvidence layer .assoc W pairEnc (code (wifC .witness)) (code (wifC .feature)) ∧
        semanticLayerEvidence layer .pat W pairEnc (code (wifC .feature)) (code (wifC .feature)) ≤
          semanticLayerEvidence layer .pat W pairEnc (code (wifC .witness)) (code (wifC .feature))

/-- Concrete formed-concept ASSOC/PAT semantic-layer monotonicity package. -/
theorem formedConceptSemanticLayerAssocPatMonotonicityProfile :
    FormedConceptSemanticLayerAssocPatMonotonicityProfile where
  source := formedConceptSourceProfile
  assocPatMonoOfIntensionalFacing :=
    @witnessFeature_semanticLayerAssocPatEvidence_mono_viaFormedConceptCalibration

/-- Formed-concept pair-subset transport drives mixed semantic-layer evidence
monotonicity, provided the extensional channel and the mixed combiner are
monotone too.

This is the formed-source consumer of the typed mixed monotonicity guardrail:
the actual formed-concept source supplies the ASSOC/PAT pair-subset flow, while
mixed evidence remains explicitly dependent on extensional evidence and the
combiner policy. -/
theorem witnessFeature_semanticLayerMixedEvidence_mono_viaFormedConceptCalibration
    {State Pred PairQuery : Type}
    [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
    (code : WIFConcept → Pred)
    (decode : Pred → UnaryPredicate (Const := Const) σ)
    (attrOf : Pred → MembershipConcept)
    (hCal : ∀ {p : WIFConcept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (WIFInterp.meaning p).intent)
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (m : AssocPatSemanticModel (State := State) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      m.scoreModel.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      m.scoreModel.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
    (hCombineMono : ∀ {e₁ e₂ a₁ a₂ p₁ p₂ : BinaryEvidence},
      e₁ ≤ e₂ → a₁ ≤ a₂ → p₁ ≤ p₂ → m.combine e₁ a₁ p₁ ≤ m.combine e₂ a₂ p₂)
    {W : State}
    (hExt : semanticLayerEvidence .extensional .assoc W pairEnc
        (code (wifC .feature)) (code (wifC .feature)) ≤
      semanticLayerEvidence .extensional .assoc W pairEnc
        (code (wifC .witness)) (code (wifC .feature))) :
    semanticLayerEvidence .mixed .assoc W pairEnc (code (wifC .feature)) (code (wifC .feature)) ≤
      semanticLayerEvidence .mixed .assoc W pairEnc (code (wifC .witness)) (code (wifC .feature)) :=
  semanticLayerMixedEvidence_mono_of_predicateVocabularyWeightedPairOrderRankScore
    M σ decode pairEnc m hAssocLeftWeight hAssocRightWeight hPatLeftWeight hPatRightWeight
    hAssocScore hPatScore hCombineMono hExt
    (witnessFeature_pairSubsetRel_transports_to_predicateVocabulary_viaFormedConceptCalibration
      M σ code decode attrOf hCal W)

/-- Proof-carrying profile for the formed-concept mixed semantic-layer
monotonicity theorem.

The source is still the actual formed-concept pair-subset canary.
The consumer theorem records the honest mixed-channel side conditions:
extensional evidence must be monotone, and the mixed combiner must be monotone
in all three evidence inputs. This packages an existing theorem; it does not
introduce a new mixed semantics or a numeric-tightness claim. -/
structure FormedConceptMixedSemanticLayerMonotonicityProfile where
  source : FormedConceptSourceProfile
  mixedMonoOfExtensionalAndCombinerMono :
    ∀ {Base : Type u} {Const : Ty Base → Type v} {State Pred PairQuery : Type}
      [EvidenceType State]
      [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
      (M : HenkinModel.{u, v, w} Base Const) (σ : Ty Base) [Fintype Pred]
      (code : WIFConcept → Pred)
      (decode : Pred → UnaryPredicate (Const := Const) σ)
      (attrOf : Pred → MembershipConcept)
      (_hCal : ∀ {p : WIFConcept} {r : Pred},
        r ∈ ((predicateVocabularyInterpretation M σ decode).meaning (code p)).intent ↔
          attrOf r ∈ (WIFInterp.meaning p).intent)
      (pairEnc : InheritanceQueryBuilder Pred PairQuery)
      (m : AssocPatSemanticModel (State := State) pairEnc)
      {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
      (_hAssocLeftWeight : 0 ≤ assocLeftWeight) (_hAssocRightWeight : 0 ≤ assocRightWeight)
      (_hPatLeftWeight : 0 ≤ patLeftWeight) (_hPatRightWeight : 0 ≤ patRightWeight)
      (_hAssocScore : ∀ (W : State) (a b : Pred),
        m.scoreModel.assocScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode assocLeftWeight assocRightWeight a b)
      (_hPatScore : ∀ (W : State) (a b : Pred),
        m.scoreModel.patScore W a b =
          predicateVocabularyWeightedPairOrderRankScore M σ decode patLeftWeight patRightWeight a b)
      (_hCombineMono : ∀ {e₁ e₂ a₁ a₂ p₁ p₂ : BinaryEvidence},
        e₁ ≤ e₂ → a₁ ≤ a₂ → p₁ ≤ p₂ → m.combine e₁ a₁ p₁ ≤ m.combine e₂ a₂ p₂)
      {W : State}
      (_hExt : semanticLayerEvidence .extensional .assoc W pairEnc
          (code (wifC .feature)) (code (wifC .feature)) ≤
        semanticLayerEvidence .extensional .assoc W pairEnc
          (code (wifC .witness)) (code (wifC .feature))),
      semanticLayerEvidence .mixed .assoc W pairEnc (code (wifC .feature)) (code (wifC .feature)) ≤
        semanticLayerEvidence .mixed .assoc W pairEnc (code (wifC .witness)) (code (wifC .feature))

/-- Concrete formed-concept mixed semantic-layer monotonicity package. -/
theorem formedConceptMixedSemanticLayerMonotonicityProfile :
    FormedConceptMixedSemanticLayerMonotonicityProfile where
  source := formedConceptSourceProfile
  mixedMonoOfExtensionalAndCombinerMono :=
    @witnessFeature_semanticLayerMixedEvidence_mono_viaFormedConceptCalibration

end Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLEmpiricalAssocPatBridge
