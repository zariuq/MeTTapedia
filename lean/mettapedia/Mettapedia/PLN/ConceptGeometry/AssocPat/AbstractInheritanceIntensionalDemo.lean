module

public import Mettapedia.KR.ConceptGeometry.Bridges.PLN.AbstractInheritancePLNBridge
public import Mettapedia.KR.ConceptGeometry.Bridges.PLN.AbstractInheritanceOverlap
public import Mettapedia.KR.ConceptGeometry.AbstractInheritanceStampedWitness
public import Mettapedia.KR.ConceptOntology.Examples
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNTypedSemanticLayerBridge
public import Mathlib.Tactic

/-!
# Live ASSOC/PAT Demo Through Abstract Inheritance

This module instantiates the abstract subset theorems on a concrete, finite
ontology fragment:

- the object/concept membership interface is the WM-backed toy ontology;
- ASSOC/PAT scores are derived from the abstract extent/intent interpretation;
- the Chapter-12 monotonicity theorems are exercised through
  `AbstractExtentPairSubsetRel`, not just the generic theorem family.

## References

- B. Goertzel, M. Iklé, I. F. Goertzel, and A. Heljakka,
  *Probabilistic Logic Networks: A Comprehensive Framework for Uncertain Inference*,
  Springer, 2009 (Chapter 12: Intensional Inheritance, ASSOC/PAT channels).
- B. Ganter and R. Wille, *Formal Concept Analysis: Mathematical Foundations*,
  Springer, 1999 (extent/intent Galois polarities and concept hierarchies).
- L. Henkin, *Completeness in the Theory of Types*,
  Journal of Symbolic Logic 15(2):81–91, 1950.
-/

@[expose] public section

namespace Mettapedia.PLN.ConceptGeometry.AssocPat.AbstractInheritanceIntensionalDemo

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge
open Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLInheritanceBridge
  (UnaryPredicate predicateVocabularyInterpretation)
open Mettapedia.KR.ConceptOntology
open Mettapedia.KR.ConceptOntology.Examples
open Mettapedia.KR.ConceptGeometry.AbstractInheritance
open scoped ENNReal

universe u v w

instance : Fintype Creature where
  elems := {Creature.tweety, Creature.pingu, Creature.plane}
  complete x := by cases x <;> simp

instance : Fintype Concept where
  elems := {Concept.bird, Concept.penguin, Concept.fly}
  complete x := by cases x <;> simp

/-- Scaling state for the fixed ontology fragment. Multiplicity changes evidence
mass additively while keeping the underlying distinction structure. -/
abbrev DemoState := ℕ

noncomputable instance : EvidenceType DemoState := { (inferInstance : AddCommMonoid DemoState) with }

/-- Additive scaling of fixed BinaryEvidence by a natural multiplicity. -/
noncomputable def natScaleEvidence (n : ℕ) (e : BinaryEvidence) : BinaryEvidence where
  pos := (n : ℝ≥0∞) * e.pos
  neg := (n : ℝ≥0∞) * e.neg

@[simp] theorem binaryEvidence_neg_zero : BinaryEvidence.neg (0 : BinaryEvidence) = 0 := rfl

@[simp] theorem natScaleEvidence_zero (e : BinaryEvidence) : natScaleEvidence 0 e = 0 := by
  ext <;> simp [natScaleEvidence]

@[simp] theorem natScaleEvidence_one (e : BinaryEvidence) : natScaleEvidence 1 e = e := by
  ext <;> simp [natScaleEvidence]

@[simp] theorem natScaleEvidence_add (n m : ℕ) (e : BinaryEvidence) :
    natScaleEvidence (n + m) e = natScaleEvidence n e + natScaleEvidence m e := by
  ext <;> simp [natScaleEvidence, BinaryEvidence.hplus_def, add_mul]

noncomputable instance : WorldModelSigma DemoState ToySort ToyQueryFamily where
  evidence W q := natScaleEvidence W (toyWM q)
  evidence_add _ _ _ := by simp only [natScaleEvidence_add]
  evidence_zero _ := by simp only [natScaleEvidence_zero]

/-- Untyped 4-channel inheritance queries over the concept fragment. -/
inductive DemoPairQuery where
  | ext : Concept → Concept → DemoPairQuery
  | assoc : Concept → Concept → DemoPairQuery
  | pat : Concept → Concept → DemoPairQuery
  | mix : Concept → Concept → DemoPairQuery
  deriving DecidableEq, Repr

/-- BinaryEvidence embedding for nonnegative scores. -/
def scoreToEvidenceNNReal (r : NNReal) : BinaryEvidence := ⟨(r : ℝ≥0∞), 0⟩

/-- Real-valued evidence embedding used by the intensional score-model API. -/
def scoreToEvidenceReal (s : ℝ) : BinaryEvidence := ⟨ENNReal.ofReal s, 0⟩

@[simp] theorem scoreToEvidenceReal_ofNNReal (r : NNReal) :
    scoreToEvidenceReal (r : ℝ) = scoreToEvidenceNNReal r := by
  ext <;> simp [scoreToEvidenceReal, scoreToEvidenceNNReal]

theorem natScaleEvidence_scoreToEvidenceNNReal (n : ℕ) (r : NNReal) :
    natScaleEvidence n (scoreToEvidenceNNReal r) =
      scoreToEvidenceReal ((((n : NNReal) * r : NNReal) : ℝ)) := by
  ext <;> simp [natScaleEvidence, scoreToEvidenceNNReal, scoreToEvidenceReal]

/-- The fixed abstract interpretation at unit multiplicity. Positive scaling
preserves the same crisp ontology. -/
noncomputable def baseInterpretation : Interpretation Concept Creature Concept :=
  MembershipQueryBuilder.abstractInterpretationAt (State := DemoState) gate 1 membershipBuilder

noncomputable def extentCard (c : Concept) : NNReal :=
  ((DualConcept.finiteExtent (baseInterpretation.meaning c)).card : NNReal)

noncomputable def intentCard (c : Concept) : NNReal :=
  ((DualConcept.finiteIntent (baseInterpretation.meaning c)).card : NNReal)

/-- ASSOC score: richer antecedent intent and broader consequent extent both
raise the score. -/
noncomputable def assocBaseScore (a b : Concept) : NNReal := intentCard a + extentCard b

/-- PAT score: same abstract shape, with extra weight on consequent extent
to keep the PAT channel distinct from ASSOC in the demo. -/
noncomputable def patBaseScore (a b : Concept) : NNReal :=
  intentCard a + extentCard b + extentCard b

/-- Extensional score view used by the mixed demo channel. -/
noncomputable def extBaseScore (_a b : Concept) : NNReal := extentCard b

noncomputable def mixBaseEvidence (a b : Concept) : BinaryEvidence :=
  scoreToEvidenceNNReal (extBaseScore a b) +
    scoreToEvidenceNNReal (assocBaseScore a b) +
    scoreToEvidenceNNReal (patBaseScore a b)

noncomputable instance : BinaryWorldModel DemoState DemoPairQuery where
  evidence W q :=
    match q with
    | .ext a b => natScaleEvidence W (scoreToEvidenceNNReal (extBaseScore a b))
    | .assoc a b => natScaleEvidence W (scoreToEvidenceNNReal (assocBaseScore a b))
    | .pat a b => natScaleEvidence W (scoreToEvidenceNNReal (patBaseScore a b))
    | .mix a b => natScaleEvidence W (mixBaseEvidence a b)
  evidence_add _ _ q := by cases q <;> simp only [natScaleEvidence_add]
  evidence_zero q := by cases q <;> simp only [natScaleEvidence_zero]

def pairEnc : InheritanceQueryBuilder Concept DemoPairQuery where
  extensional := DemoPairQuery.ext
  intensionalAssoc := DemoPairQuery.assoc
  intensionalPAT := DemoPairQuery.pat
  mixed := DemoPairQuery.mix

noncomputable def assocScoreFn (W : DemoState) (a b : Concept) : ℝ :=
  ((((W : NNReal) * assocBaseScore a b : NNReal) : ℝ))

noncomputable def patScoreFn (W : DemoState) (a b : Concept) : ℝ :=
  ((((W : NNReal) * patBaseScore a b : NNReal) : ℝ))

noncomputable def demoScoreModel :
    InheritanceQueryBuilder.IntensionalScoreModel
      (State := DemoState) (Atom := Concept) (Query := DemoPairQuery) pairEnc where
  assocScore := assocScoreFn
  patScore := patScoreFn
  scoreToEvidence := scoreToEvidenceReal
  scoreToEvidence_mono := fun _ _ hxy => ⟨ENNReal.ofReal_le_ofReal hxy, le_rfl⟩
  assoc_sound := fun W a b => natScaleEvidence_scoreToEvidenceNNReal W (assocBaseScore a b)
  pat_sound := fun W a b => natScaleEvidence_scoreToEvidenceNNReal W (patBaseScore a b)

theorem gate_accept_natScaleEvidence_succ_iff_one (n : ℕ) (e : BinaryEvidence) :
    gate.accept (natScaleEvidence (Nat.succ n) e) ↔ gate.accept (natScaleEvidence 1 e) := by
  simp [gate, natScaleEvidence]

@[simp] theorem accept_memberEvidence_succ_iff_one (n : ℕ) (x : Creature) (c : Concept) :
    gate.accept (MembershipQueryBuilder.memberEvidence (State := DemoState) (Obj := Creature)
      (Con := Concept) (Srt := ToySort) (Query := ToyQueryFamily)
      (Nat.succ n) membershipBuilder x c) ↔
    gate.accept (MembershipQueryBuilder.memberEvidence (State := DemoState) (Obj := Creature)
      (Con := Concept) (Srt := ToySort) (Query := ToyQueryFamily)
      1 membershipBuilder x c) :=
  gate_accept_natScaleEvidence_succ_iff_one n _

@[simp] theorem memberEvidence_one_eq_toy (x : Creature) (c : Concept) :
    MembershipQueryBuilder.memberEvidence (State := DemoState) (Obj := Creature)
      (Con := Concept) (Srt := ToySort) (Query := ToyQueryFamily)
      1 membershipBuilder x c =
    MembershipQueryBuilder.memberEvidence (State := ToyState) (Obj := Creature)
      (Con := Concept) (Srt := ToySort) (Query := ToyQueryFamily)
      toyWM membershipBuilder x c :=
  natScaleEvidence_one _

theorem crispExtensionalInheritsAt_one_iff_toy (a b : Concept) :
    MembershipQueryBuilder.crispExtensionalInheritsAt
        (State := DemoState) gate 1 membershipBuilder a b ↔
    MembershipQueryBuilder.crispExtensionalInheritsAt
        (State := ToyState) gate toyWM membershipBuilder a b := by
  simp [MembershipQueryBuilder.crispExtensionalInheritsAt_iff]

theorem crispExtensionalInheritsAt_succ_iff_one (n : ℕ) (a b : Concept) :
    MembershipQueryBuilder.crispExtensionalInheritsAt
        (State := DemoState) gate (Nat.succ n) membershipBuilder a b ↔
    MembershipQueryBuilder.crispExtensionalInheritsAt
        (State := DemoState) gate 1 membershipBuilder a b := by
  simp only [MembershipQueryBuilder.crispExtensionalInheritsAt_iff,
    accept_memberEvidence_succ_iff_one]

theorem abstractInheritsAt_succ_iff_one (n : ℕ) (a b : Concept) :
    (MembershipQueryBuilder.abstractInterpretationAt
      (State := DemoState) gate (Nat.succ n) membershipBuilder).Inherits a b ↔
    (MembershipQueryBuilder.abstractInterpretationAt
      (State := DemoState) gate 1 membershipBuilder).Inherits a b := by
  rw [MembershipQueryBuilder.abstractInterpretationAt_inherits_iff,
    MembershipQueryBuilder.abstractInterpretationAt_inherits_iff,
    crispExtensionalInheritsAt_succ_iff_one]

theorem abstractExtentPairSubsetRel_succ_iff_one (n : ℕ) (a b c d : Concept) :
    AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
      gate membershipBuilder (Nat.succ n) a b c d ↔
    AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
      gate membershipBuilder 1 a b c d := by
  simp only [AbstractExtentPairSubsetRel, Interpretation.PairSubsetRel,
    abstractInheritsAt_succ_iff_one]

theorem finiteIntent_subset_of_inherits {a c : Concept} (h : baseInterpretation.Inherits c a) :
    DualConcept.finiteIntent (baseInterpretation.meaning a) ⊆
      DualConcept.finiteIntent (baseInterpretation.meaning c) := fun t ht => by
  simpa using h.2 (by simpa using ht)

theorem finiteExtent_subset_of_inherits {b d : Concept} (h : baseInterpretation.Inherits b d) :
    DualConcept.finiteExtent (baseInterpretation.meaning b) ⊆
      DualConcept.finiteExtent (baseInterpretation.meaning d) := fun x hx => by
  simpa using h.1 (by simpa using hx)

theorem intentCard_mono_of_inherits {a c : Concept} (h : baseInterpretation.Inherits c a) :
    intentCard a ≤ intentCard c := by
  dsimp [intentCard]
  exact_mod_cast Finset.card_le_card (finiteIntent_subset_of_inherits h)

theorem extentCard_mono_of_inherits {b d : Concept} (h : baseInterpretation.Inherits b d) :
    extentCard b ≤ extentCard d := by
  dsimp [extentCard]
  exact_mod_cast Finset.card_le_card (finiteExtent_subset_of_inherits h)

theorem assocBaseScore_mono {a b c d : Concept}
    (hLeft : baseInterpretation.Inherits c a) (hRight : baseInterpretation.Inherits b d) :
    assocBaseScore a b ≤ assocBaseScore c d :=
  add_le_add (intentCard_mono_of_inherits hLeft) (extentCard_mono_of_inherits hRight)

theorem patBaseScore_mono {a b c d : Concept}
    (hLeft : baseInterpretation.Inherits c a) (hRight : baseInterpretation.Inherits b d) :
    patBaseScore a b ≤ patBaseScore c d :=
  add_le_add (assocBaseScore_mono hLeft hRight) (extentCard_mono_of_inherits hRight)

private theorem scaledBaseScore_mono {base : Concept → Concept → NNReal}
    (hMono : ∀ {a b c d}, baseInterpretation.Inherits c a →
      baseInterpretation.Inherits b d → base a b ≤ base c d)
    (W : DemoState) {a b c d : Concept}
    (hRel : AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
      gate membershipBuilder W a b c d) :
    ((((W : NNReal) * base a b : NNReal) : ℝ)) ≤ ((((W : NNReal) * base c d : NNReal) : ℝ)) := by
  cases W with
  | zero => simp
  | succ n =>
      have hRel1 := (abstractExtentPairSubsetRel_succ_iff_one n a b c d).1 hRel
      exact_mod_cast mul_le_mul_right (hMono hRel1.1 hRel1.2) (Nat.succ n : NNReal)

theorem assocSubsetSemantics :
    InheritanceQueryBuilder.AssocSubsetSemantics
      (State := DemoState) (Atom := Concept) (Query := DemoPairQuery) pairEnc demoScoreModel
      (AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
        gate membershipBuilder) :=
  fun W _ _ _ _ hRel => scaledBaseScore_mono assocBaseScore_mono W hRel

theorem patSubsetSemantics :
    InheritanceQueryBuilder.PATSubsetSemantics
      (State := DemoState) (Atom := Concept) (Query := DemoPairQuery) pairEnc demoScoreModel
      (AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
        gate membershipBuilder) :=
  fun W _ _ _ _ hRel => scaledBaseScore_mono patBaseScore_mono W hRel

theorem penguin_inherits_bird_at_one :
    (MembershipQueryBuilder.abstractInterpretationAt
      (State := DemoState) gate 1 membershipBuilder).Inherits Concept.penguin Concept.bird :=
  (MembershipQueryBuilder.abstractInterpretationAt_inherits_iff
    gate 1 membershipBuilder Concept.penguin Concept.bird).2 <|
    (crispExtensionalInheritsAt_one_iff_toy Concept.penguin Concept.bird).2
      penguin_extensionally_inherits_bird

theorem bird_inherits_bird_at_one :
    (MembershipQueryBuilder.abstractInterpretationAt
      (State := DemoState) gate 1 membershipBuilder).Inherits Concept.bird Concept.bird :=
  Interpretation.inherits_refl _ Concept.bird

theorem not_bird_inherits_fly_at_one :
    ¬ (MembershipQueryBuilder.abstractInterpretationAt
      (State := DemoState) gate 1 membershipBuilder).Inherits Concept.bird Concept.fly :=
  fun h => bird_not_extensionally_inherits_fly <|
    (crispExtensionalInheritsAt_one_iff_toy Concept.bird Concept.fly).1
      ((MembershipQueryBuilder.abstractInterpretationAt_inherits_iff
        gate 1 membershipBuilder Concept.bird Concept.fly).1 h)

theorem positive_pair_subset_rel :
    AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
      gate membershipBuilder 1 Concept.bird Concept.bird Concept.penguin Concept.bird :=
  ⟨penguin_inherits_bird_at_one, bird_inherits_bird_at_one⟩

/-- The concrete Chapter-12 toy pair-subset witness feeds the finite HO
predicate-vocabulary ASSOC/PAT target once transported into the decoded
predicate vocabulary. -/
theorem positive_pair_subset_rel_transports_to_predicateVocabularyIntensionalPairSubsetRel
    {Base : Type u} {Const : Mettapedia.Logic.HOL.Ty Base → Type v}
    (M : Mettapedia.Logic.HOL.HenkinModel.{u, v, w} Base Const)
    (σ : Mettapedia.Logic.HOL.Ty Base) {Pred : Type}
    (code : Concept → Pred)
    (decode : Pred → UnaryPredicate (Base := Base) (Const := Const) σ)
    (hTransport : ∀ {p q : Concept},
      baseInterpretation.IntensionalInherits p q →
        (predicateVocabularyInterpretation (Base := Base) (Const := Const) M σ decode).IntensionalInherits
          (code p) (code q)) :
    predicateVocabularyIntensionalPairSubsetRel
      (Base := Base) (Const := Const) M σ decode (1 : DemoState)
      (code Concept.bird) (code Concept.bird)
      (code Concept.penguin) (code Concept.bird) :=
  predicateVocabularyIntensionalPairSubsetRel_of_interpretationPairSubsetRel
    (I := baseInterpretation) M σ code decode hTransport (1 : DemoState)
    (by simpa [AbstractExtentPairSubsetRel, baseInterpretation] using positive_pair_subset_rel)

/-- Intent-map variant of the concrete transport canary. -/
theorem positive_pair_subset_rel_transports_to_predicateVocabularyIntensionalPairSubsetRel_viaIntentMap
    {Base : Type u} {Const : Mettapedia.Logic.HOL.Ty Base → Type v}
    (M : Mettapedia.Logic.HOL.HenkinModel.{u, v, w} Base Const)
    (σ : Mettapedia.Logic.HOL.Ty Base) {Pred : Type}
    (code : Concept → Pred)
    (decode : Pred → UnaryPredicate (Base := Base) (Const := Const) σ)
    (attrOf : Pred → Concept)
    (hReflect : ∀ {p : Concept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation
        (Base := Base) (Const := Const) M σ decode).meaning (code p)).intent →
        attrOf r ∈ (baseInterpretation.meaning p).intent)
    (hPreserve : ∀ {p : Concept} {r : Pred},
      attrOf r ∈ (baseInterpretation.meaning p).intent →
        r ∈ ((predicateVocabularyInterpretation
          (Base := Base) (Const := Const) M σ decode).meaning (code p)).intent) :
    predicateVocabularyIntensionalPairSubsetRel
      (Base := Base) (Const := Const) M σ decode (1 : DemoState)
      (code Concept.bird) (code Concept.bird)
      (code Concept.penguin) (code Concept.bird) :=
  predicateVocabularyIntensionalPairSubsetRel_of_interpretationPairSubsetRel_viaIntentMap
    (I := baseInterpretation) M σ code decode attrOf hReflect hPreserve (1 : DemoState)
    (by simpa [AbstractExtentPairSubsetRel, baseInterpretation] using positive_pair_subset_rel)

/-- Calibrated-intent variant of the concrete transport canary. -/
theorem positive_pair_subset_rel_transports_to_predicateVocabularyIntensionalPairSubsetRel_viaIntentCalibration
    {Base : Type u} {Const : Mettapedia.Logic.HOL.Ty Base → Type v}
    (M : Mettapedia.Logic.HOL.HenkinModel.{u, v, w} Base Const)
    (σ : Mettapedia.Logic.HOL.Ty Base) {Pred : Type}
    (code : Concept → Pred)
    (decode : Pred → UnaryPredicate (Base := Base) (Const := Const) σ)
    (attrOf : Pred → Concept)
    (hCal : ∀ {p : Concept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation
        (Base := Base) (Const := Const) M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (baseInterpretation.meaning p).intent) :
    predicateVocabularyIntensionalPairSubsetRel
      (Base := Base) (Const := Const) M σ decode (1 : DemoState)
      (code Concept.bird) (code Concept.bird)
      (code Concept.penguin) (code Concept.bird) :=
  predicateVocabularyIntensionalPairSubsetRel_of_interpretationPairSubsetRel_viaIntentCalibration
    (I := baseInterpretation) M σ code decode attrOf hCal (1 : DemoState)
    (by simpa [AbstractExtentPairSubsetRel, baseInterpretation] using positive_pair_subset_rel)

/-- Concrete Chapter-12 consumer theorem: the calibrated `penguin ≤ bird`
witness drives ASSOC and PAT evidence monotonicity for any nonnegatively
weighted order-rank score model. -/
theorem positive_pair_subset_rel_weightedPredicateVocabularyAssocPatEvidence_mono_viaIntentCalibration
    {Base : Type u} {Const : Mettapedia.Logic.HOL.Ty Base → Type v}
    (M : Mettapedia.Logic.HOL.HenkinModel.{u, v, w} Base Const)
    (σ : Mettapedia.Logic.HOL.Ty Base) {Pred : Type} [Fintype Pred]
    (code : Concept → Pred)
    (decode : Pred → UnaryPredicate (Base := Base) (Const := Const) σ)
    (attrOf : Pred → Concept)
    (hCal : ∀ {p : Concept} {r : Pred},
      r ∈ ((predicateVocabularyInterpretation
        (Base := Base) (Const := Const) M σ decode).meaning (code p)).intent ↔
        attrOf r ∈ (baseInterpretation.meaning p).intent)
    {State PairQuery : Type} [EvidenceType State]
    [WorldModelSigma State InheritanceSort (InheritanceQueryFamily PairQuery)]
    (pairEnc : InheritanceQueryBuilder Pred PairQuery)
    (model : InheritanceQueryBuilder.IntensionalScoreModel
      (State := State) (Atom := Pred) (Query := PairQuery) pairEnc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pred),
      model.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore
          (Base := Base) (Const := Const) M σ decode assocLeftWeight assocRightWeight a b)
    (hPatScore : ∀ (W : State) (a b : Pred),
      model.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore
          (Base := Base) (Const := Const) M σ decode patLeftWeight patRightWeight a b)
    (W : State) :
    InheritanceQueryBuilder.intensionalAssocEvidence
        (State := State) (Atom := Pred) (Query := PairQuery)
        W pairEnc (code Concept.bird) (code Concept.bird) ≤
      InheritanceQueryBuilder.intensionalAssocEvidence
        (State := State) (Atom := Pred) (Query := PairQuery)
        W pairEnc (code Concept.penguin) (code Concept.bird) ∧
      InheritanceQueryBuilder.intensionalPATEvidence
        (State := State) (Atom := Pred) (Query := PairQuery)
        W pairEnc (code Concept.bird) (code Concept.bird) ≤
      InheritanceQueryBuilder.intensionalPATEvidence
        (State := State) (Atom := Pred) (Query := PairQuery)
        W pairEnc (code Concept.penguin) (code Concept.bird) := by
  have hRel :
      predicateVocabularyIntensionalPairSubsetRel
        (Base := Base) (Const := Const) M σ decode W
        (code Concept.bird) (code Concept.bird)
        (code Concept.penguin) (code Concept.bird) := by
    simpa [predicateVocabularyIntensionalPairSubsetRel] using
      positive_pair_subset_rel_transports_to_predicateVocabularyIntensionalPairSubsetRel_viaIntentCalibration
        M σ code decode attrOf hCal
  exact
    ⟨assocEvidence_mono_of_predicateVocabularyIntensionalSubsetSemantics M σ decode pairEnc model
        (assocSubsetSemantics_of_predicateVocabularyWeightedPairOrderRankScore
          M σ decode pairEnc model hAssocLeftWeight hAssocRightWeight hAssocScore) hRel,
      patEvidence_mono_of_predicateVocabularyIntensionalSubsetSemantics M σ decode pairEnc model
        (patSubsetSemantics_of_predicateVocabularyWeightedPairOrderRankScore
          M σ decode pairEnc model hPatLeftWeight hPatRightWeight hPatScore) hRel⟩

theorem negative_pair_subset_rel :
    ¬ AbstractExtentPairSubsetRel DemoState Creature Concept ToySort ToyQueryFamily
      gate membershipBuilder 1 Concept.fly Concept.bird Concept.bird Concept.fly :=
  fun h => not_bird_inherits_fly_at_one h.1

theorem assocEvidence_birdBird_le_penguinBird :
    InheritanceQueryBuilder.intensionalAssocEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.intensionalAssocEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.penguin Concept.bird :=
  assocEvidence_mono_of_abstractSubsetSemantics
    (State := DemoState) (Obj := Creature) (Con := Concept)
    (MemberSrt := ToySort) (PairQuery := DemoPairQuery) (MemberQuery := ToyQueryFamily)
    (G := gate) (memberEnc := membershipBuilder)
    pairEnc demoScoreModel assocSubsetSemantics positive_pair_subset_rel

theorem patEvidence_birdBird_le_penguinBird :
    InheritanceQueryBuilder.intensionalPATEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.intensionalPATEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.penguin Concept.bird :=
  patEvidence_mono_of_abstractSubsetSemantics
    (State := DemoState) (Obj := Creature) (Con := Concept)
    (MemberSrt := ToySort) (PairQuery := DemoPairQuery) (MemberQuery := ToyQueryFamily)
    (G := gate) (memberEnc := membershipBuilder)
    pairEnc demoScoreModel patSubsetSemantics positive_pair_subset_rel

/-- The same concrete `penguin ≤ bird` witness drives the typed semantic-layer ASSOC channel. -/
theorem semanticLayerAssocEvidence_birdBird_le_penguinBird :
    InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .assoc 1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .assoc 1 pairEnc Concept.penguin Concept.bird := by
  simpa using assocEvidence_birdBird_le_penguinBird

/-- The same concrete `penguin ≤ bird` witness drives the typed semantic-layer PAT channel. -/
theorem semanticLayerPATEvidence_birdBird_le_penguinBird :
    InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .pat 1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .pat 1 pairEnc Concept.penguin Concept.bird := by
  simpa using patEvidence_birdBird_le_penguinBird

/-- The mixed demo evidence is monotone for the `penguin ≤ bird` witness. -/
theorem mixBaseEvidence_birdBird_le_penguinBird :
    mixBaseEvidence Concept.bird Concept.bird ≤
      mixBaseEvidence Concept.penguin Concept.bird := by
  rw [BinaryEvidence.le_def]
  refine ⟨?_, by simp [mixBaseEvidence, BinaryEvidence.hplus_def, scoreToEvidenceNNReal]⟩
  simp only [mixBaseEvidence, BinaryEvidence.hplus_def, scoreToEvidenceNNReal]
  have hAssoc := assocBaseScore_mono penguin_inherits_bird_at_one
    (baseInterpretation.inherits_refl Concept.bird)
  have hPat := patBaseScore_mono penguin_inherits_bird_at_one
    (baseInterpretation.inherits_refl Concept.bird)
  exact add_le_add (add_le_add le_rfl (by exact_mod_cast hAssoc)) (by exact_mod_cast hPat)

/-- The concrete mixed semantic-layer channel carries the `penguin ≤ bird` witness. -/
theorem semanticLayerMixedEvidence_birdBird_le_penguinBird :
    InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .mixed .assoc 1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .mixed .assoc 1 pairEnc Concept.penguin Concept.bird := by
  change natScaleEvidence 1 (mixBaseEvidence Concept.bird Concept.bird) ≤
    natScaleEvidence 1 (mixBaseEvidence Concept.penguin Concept.bird)
  simpa only [natScaleEvidence_one] using mixBaseEvidence_birdBird_le_penguinBird

private theorem creature_mem_finiteExtent_of_pos (x : Creature) (c : Concept)
    (hpos : 0 < (toyWM ⟨ToySort.membership, ToyQueryFamily.member x c⟩).pos) :
    x ∈ DualConcept.finiteExtent (baseInterpretation.meaning c) := by
  simp only [DualConcept.mem_finiteExtent_iff, baseInterpretation,
    MembershipQueryBuilder.abstractInterpretationAt, crispInterpretation,
    ofCrispBaseConcept, DualConcept.ofConcept_extent, crispBaseConcept_extent,
    crispExtent, lowerPolar, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  change 0 < (natScaleEvidence 1 (toyWM ⟨ToySort.membership, ToyQueryFamily.member x c⟩)).pos
  simpa [natScaleEvidence] using hpos

/-- The toy bird concept has a concrete positive extent witness. -/
theorem tweety_mem_bird_finiteExtent :
    Creature.tweety ∈ DualConcept.finiteExtent (baseInterpretation.meaning Concept.bird) :=
  creature_mem_finiteExtent_of_pos .tweety .bird (by simp [toyWM, strongYes])

/-- The consequent extent channel used by the demo PAT score is genuinely present for `bird`. -/
theorem extentCard_bird_pos : (0 : NNReal) < extentCard Concept.bird := by
  dsimp [extentCard]
  exact_mod_cast Finset.card_pos.mpr ⟨Creature.tweety, tweety_mem_bird_finiteExtent⟩

/-- In the live toy ontology, PAT is a distinct structural channel from ASSOC. -/
theorem assocBaseScore_birdBird_lt_patBaseScore_birdBird :
    assocBaseScore Concept.bird Concept.bird < patBaseScore Concept.bird Concept.bird := by
  simp [assocBaseScore, patBaseScore, add_assoc]
  exact extentCard_bird_pos

/-- The ASSOC and PAT query channels are separated at the rule-facing
`InheritanceQueryBuilder` evidence interface too. -/
theorem assocEvidence_birdBird_ne_patEvidence_birdBird :
    InheritanceQueryBuilder.intensionalAssocEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.bird Concept.bird ≠
      InheritanceQueryBuilder.intensionalPATEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.bird Concept.bird := by
  intro h
  have hp := congrArg BinaryEvidence.pos h
  change (natScaleEvidence 1 (scoreToEvidenceNNReal (assocBaseScore Concept.bird Concept.bird))).pos =
    (natScaleEvidence 1 (scoreToEvidenceNNReal (patBaseScore Concept.bird Concept.bird))).pos at hp
  simp [natScaleEvidence, scoreToEvidenceNNReal] at hp
  exact ne_of_lt assocBaseScore_birdBird_lt_patBaseScore_birdBird hp

/-- The typed semantic-layer gate preserves the concrete ASSOC/PAT channel separation canary. -/
theorem semanticLayerAssocEvidence_birdBird_ne_semanticLayerPATEvidence_birdBird :
    InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .assoc 1 pairEnc Concept.bird Concept.bird ≠
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .pat 1 pairEnc Concept.bird Concept.bird := by
  simpa using assocEvidence_birdBird_ne_patEvidence_birdBird

noncomputable def penguinBirdStampedEvidence :
    StampedBinaryEvidence (DualConcept.WitnessStamp Creature Concept) :=
  baseInterpretation.finiteInheritanceStampedEvidence Concept.penguin Concept.bird

noncomputable def birdBirdStampedEvidence :
    StampedBinaryEvidence (DualConcept.WitnessStamp Creature Concept) :=
  baseInterpretation.finiteInheritanceStampedEvidence Concept.bird Concept.bird

/-- `pingu` is a concrete positive extent witness for `penguin`. -/
theorem pingu_mem_penguin_finiteExtent :
    Creature.pingu ∈ DualConcept.finiteExtent (baseInterpretation.meaning Concept.penguin) :=
  creature_mem_finiteExtent_of_pos .pingu .penguin (by simp [toyWM, strongYes])

/-- `pingu` is also a concrete positive extent witness for `bird`. -/
theorem pingu_mem_bird_finiteExtent :
    Creature.pingu ∈ DualConcept.finiteExtent (baseInterpretation.meaning Concept.bird) :=
  creature_mem_finiteExtent_of_pos .pingu .bird (by simp [toyWM, strongYes])

theorem bird_mem_baseInterpretation_bird_intent :
    Concept.bird ∈ (baseInterpretation.meaning Concept.bird).intent := by
  simpa [baseInterpretation] using
    (MembershipQueryBuilder.self_mem_intent_abstractInterpretationAt
      (State := DemoState) (Obj := Creature) (Con := Concept)
      (Srt := ToySort) (Query := ToyQueryFamily)
      gate 1 membershipBuilder Concept.bird)

theorem bird_mem_baseInterpretation_penguin_intent :
    Concept.bird ∈ (baseInterpretation.meaning Concept.penguin).intent :=
  penguin_inherits_bird_at_one.2 bird_mem_baseInterpretation_bird_intent

private theorem posExt_mem_stamped {a b : Concept} {x : Creature}
    (ha : x ∈ DualConcept.finiteExtent (baseInterpretation.meaning a))
    (hb : x ∈ DualConcept.finiteExtent (baseInterpretation.meaning b)) :
    DualConcept.WitnessStamp.posExt x ∈
      (baseInterpretation.finiteInheritanceStampedEvidence a b).stamp := by
  rw [Interpretation.finiteInheritanceStampedEvidence_stamp]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_map.mpr ⟨x, Finset.mem_inter.mpr ⟨ha, hb⟩, rfl⟩)))

private theorem posInt_mem_stamped {a b attr : Concept}
    (hb : attr ∈ (baseInterpretation.meaning b).intent)
    (ha : attr ∈ (baseInterpretation.meaning a).intent) :
    DualConcept.WitnessStamp.posInt attr ∈
      (baseInterpretation.finiteInheritanceStampedEvidence a b).stamp := by
  rw [Interpretation.finiteInheritanceStampedEvidence_stamp]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_map.mpr ⟨attr, Finset.mem_inter.mpr ⟨by simpa using hb, by simpa using ha⟩, rfl⟩)))

/-- The `penguin -> bird` stamped evidence carries `pingu` as a positive extensional stamp. -/
theorem posExtPingu_mem_penguinBirdStampedEvidence :
    DualConcept.WitnessStamp.posExt Creature.pingu ∈ penguinBirdStampedEvidence.stamp :=
  posExt_mem_stamped pingu_mem_penguin_finiteExtent pingu_mem_bird_finiteExtent

/-- The `bird -> bird` stamped evidence carries the same `pingu` positive extensional stamp. -/
theorem posExtPingu_mem_birdBirdStampedEvidence :
    DualConcept.WitnessStamp.posExt Creature.pingu ∈ birdBirdStampedEvidence.stamp :=
  posExt_mem_stamped pingu_mem_bird_finiteExtent pingu_mem_bird_finiteExtent

theorem posIntBird_mem_penguinBirdStampedEvidence :
    DualConcept.WitnessStamp.posInt Concept.bird ∈ penguinBirdStampedEvidence.stamp :=
  posInt_mem_stamped bird_mem_baseInterpretation_bird_intent
    bird_mem_baseInterpretation_penguin_intent

theorem posIntBird_mem_birdBirdStampedEvidence :
    DualConcept.WitnessStamp.posInt Concept.bird ∈ birdBirdStampedEvidence.stamp :=
  posInt_mem_stamped bird_mem_baseInterpretation_bird_intent
    bird_mem_baseInterpretation_bird_intent

theorem premiseStampedEvidence_overlap_on_bird_intension :
    ¬ StampedBinaryEvidence.StampDisjoint
      penguinBirdStampedEvidence birdBirdStampedEvidence :=
  StampedBinaryEvidence.not_stampDisjoint_of_mem
    posIntBird_mem_penguinBirdStampedEvidence posIntBird_mem_birdBirdStampedEvidence

/-- The same provenance-overlap guard witnessed extensionally via `pingu`. -/
theorem premiseStampedEvidence_overlap_on_pingu_extension :
    ¬ StampedBinaryEvidence.StampDisjoint
      penguinBirdStampedEvidence birdBirdStampedEvidence :=
  StampedBinaryEvidence.not_stampDisjoint_of_mem
    posExtPingu_mem_penguinBirdStampedEvidence posExtPingu_mem_birdBirdStampedEvidence

theorem premiseStampedEvidence_guardedRevise_eq_none :
    StampedBinaryEvidence.guardedRevise
      penguinBirdStampedEvidence birdBirdStampedEvidence = none :=
  StampedBinaryEvidence.guardedRevise_eq_none_of_shared_stamp
    posIntBird_mem_penguinBirdStampedEvidence posIntBird_mem_birdBirdStampedEvidence

/-- Guarded revision also refuses the premise merge via extensional overlap. -/
theorem premiseStampedEvidence_guardedRevise_eq_none_of_extensional_overlap :
    StampedBinaryEvidence.guardedRevise
      penguinBirdStampedEvidence birdBirdStampedEvidence = none :=
  StampedBinaryEvidence.guardedRevise_eq_none_of_shared_stamp
    posExtPingu_mem_penguinBirdStampedEvidence posExtPingu_mem_birdBirdStampedEvidence

theorem penguinBirdStampedEvidence_guardedInternalRevision_eq_some :
    StampedBinaryEvidence.guardedRevise
      (DualConcept.positiveStampedEvidence
        (baseInterpretation.meaning Concept.penguin) (baseInterpretation.meaning Concept.bird))
      (DualConcept.negativeStampedEvidence
        (baseInterpretation.meaning Concept.penguin) (baseInterpretation.meaning Concept.bird))
      = some penguinBirdStampedEvidence :=
  DualConcept.finiteInheritanceStampedEvidence_guardedRevise_eq_some _ _

theorem birdBirdStampedEvidence_guardedInternalRevision_eq_some :
    StampedBinaryEvidence.guardedRevise
      (DualConcept.positiveStampedEvidence
        (baseInterpretation.meaning Concept.bird) (baseInterpretation.meaning Concept.bird))
      (DualConcept.negativeStampedEvidence
        (baseInterpretation.meaning Concept.bird) (baseInterpretation.meaning Concept.bird))
      = some birdBirdStampedEvidence :=
  DualConcept.finiteInheritanceStampedEvidence_guardedRevise_eq_some _ _

theorem penguinBirdStampedEvidence_correctedInternalRevision_eq_self :
    DualConcept.correctedMerge
      (DualConcept.positiveStampedEvidence
        (baseInterpretation.meaning Concept.penguin) (baseInterpretation.meaning Concept.bird))
      (DualConcept.negativeStampedEvidence
        (baseInterpretation.meaning Concept.penguin) (baseInterpretation.meaning Concept.bird))
      = penguinBirdStampedEvidence :=
  DualConcept.correctedMerge_eq_of_guardedRevise_eq_some
    _ _ penguinBirdStampedEvidence_guardedInternalRevision_eq_some

theorem birdBirdStampedEvidence_correctedInternalRevision_eq_self :
    DualConcept.correctedMerge
      (DualConcept.positiveStampedEvidence
        (baseInterpretation.meaning Concept.bird) (baseInterpretation.meaning Concept.bird))
      (DualConcept.negativeStampedEvidence
        (baseInterpretation.meaning Concept.bird) (baseInterpretation.meaning Concept.bird))
      = birdBirdStampedEvidence :=
  DualConcept.correctedMerge_eq_of_guardedRevise_eq_some
    _ _ birdBirdStampedEvidence_guardedInternalRevision_eq_some

/- The overlap-aware Revision interface at the concept-geometry consumer boundary. -/
theorem assoc_pat_correctedInternalRevision_canary :
    DualConcept.correctedMerge
        (DualConcept.positiveStampedEvidence
          (baseInterpretation.meaning Concept.penguin) (baseInterpretation.meaning Concept.bird))
        (DualConcept.negativeStampedEvidence
          (baseInterpretation.meaning Concept.penguin) (baseInterpretation.meaning Concept.bird))
        = penguinBirdStampedEvidence ∧
      DualConcept.correctedMerge
        (DualConcept.positiveStampedEvidence
          (baseInterpretation.meaning Concept.bird) (baseInterpretation.meaning Concept.bird))
        (DualConcept.negativeStampedEvidence
          (baseInterpretation.meaning Concept.bird) (baseInterpretation.meaning Concept.bird))
        = birdBirdStampedEvidence ∧
      StampedBinaryEvidence.guardedRevise
        penguinBirdStampedEvidence birdBirdStampedEvidence = none :=
  ⟨penguinBirdStampedEvidence_correctedInternalRevision_eq_self,
    birdBirdStampedEvidence_correctedInternalRevision_eq_self,
    premiseStampedEvidence_guardedRevise_eq_none⟩

theorem assoc_pat_provenance_canary :
    InheritanceQueryBuilder.intensionalAssocEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.intensionalAssocEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.penguin Concept.bird ∧
      InheritanceQueryBuilder.intensionalPATEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.intensionalPATEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        1 pairEnc Concept.penguin Concept.bird ∧
      StampedBinaryEvidence.guardedRevise
        penguinBirdStampedEvidence birdBirdStampedEvidence = none :=
  ⟨assocEvidence_birdBird_le_penguinBird, patEvidence_birdBird_le_penguinBird,
    premiseStampedEvidence_guardedRevise_eq_none⟩

/-- Worked semantic-layer canary for the concrete ontology. -/
theorem semanticLayer_assoc_pat_mixed_provenance_canary :
    InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .assoc 1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .assoc 1 pairEnc Concept.penguin Concept.bird ∧
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .pat 1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .pat 1 pairEnc Concept.penguin Concept.bird ∧
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .mixed .assoc 1 pairEnc Concept.bird Concept.bird ≤
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .mixed .assoc 1 pairEnc Concept.penguin Concept.bird ∧
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .assoc 1 pairEnc Concept.bird Concept.bird ≠
      InheritanceQueryBuilder.semanticLayerEvidence
        (State := DemoState) (Atom := Concept) (Query := DemoPairQuery)
        .intensional .pat 1 pairEnc Concept.bird Concept.bird ∧
      StampedBinaryEvidence.guardedRevise
        penguinBirdStampedEvidence birdBirdStampedEvidence = none :=
  ⟨semanticLayerAssocEvidence_birdBird_le_penguinBird,
    semanticLayerPATEvidence_birdBird_le_penguinBird,
    semanticLayerMixedEvidence_birdBird_le_penguinBird,
    semanticLayerAssocEvidence_birdBird_ne_semanticLayerPATEvidence_birdBird,
    premiseStampedEvidence_guardedRevise_eq_none⟩

/-- Dual-channel provenance guardrail canary (shared intensional `bird` and extensional `pingu`). -/
theorem assoc_pat_dual_channel_provenance_canary :
    (DualConcept.WitnessStamp.posInt Concept.bird ∈ penguinBirdStampedEvidence.stamp ∧
      DualConcept.WitnessStamp.posInt Concept.bird ∈ birdBirdStampedEvidence.stamp) ∧
    (DualConcept.WitnessStamp.posExt Creature.pingu ∈ penguinBirdStampedEvidence.stamp ∧
      DualConcept.WitnessStamp.posExt Creature.pingu ∈ birdBirdStampedEvidence.stamp) ∧
    StampedBinaryEvidence.guardedRevise
      penguinBirdStampedEvidence birdBirdStampedEvidence = none :=
  ⟨⟨posIntBird_mem_penguinBirdStampedEvidence, posIntBird_mem_birdBirdStampedEvidence⟩,
    ⟨posExtPingu_mem_penguinBirdStampedEvidence, posExtPingu_mem_birdBirdStampedEvidence⟩,
    premiseStampedEvidence_guardedRevise_eq_none_of_extensional_overlap⟩

/-- Guarded list Revision rejects the overlapping pair rather than double-counting. -/
theorem assoc_pat_guardedListRevise_eq_none_of_dual_channel_overlap :
    StampedBinaryEvidence.guardedListRevise
      [penguinBirdStampedEvidence, birdBirdStampedEvidence] = none := by
  rw [StampedBinaryEvidence.guardedListRevise_eq_none_iff_not_pairwise]
  intro hPair
  exact premiseStampedEvidence_overlap_on_pingu_extension
    ((List.pairwise_cons.mp hPair).1 birdBirdStampedEvidence (by simp))

theorem penguinBirdStampedEvidence_exact :
    DualConcept.ExactStampPacket penguinBirdStampedEvidence :=
  DualConcept.finiteInheritanceStampedEvidence_exact _ _

theorem birdBirdStampedEvidence_exact :
    DualConcept.ExactStampPacket birdBirdStampedEvidence :=
  DualConcept.finiteInheritanceStampedEvidence_exact _ _

private theorem exact_demo_pair :
    ∀ x ∈ [penguinBirdStampedEvidence, birdBirdStampedEvidence], DualConcept.ExactStampPacket x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact penguinBirdStampedEvidence_exact
  · exact birdBirdStampedEvidence_exact

theorem assoc_pat_exactPacket_consumer_canary :
    DualConcept.ExactStampPacket penguinBirdStampedEvidence ∧
      DualConcept.ExactStampPacket birdBirdStampedEvidence ∧
      StampedBinaryEvidence.guardedListRevise
        [penguinBirdStampedEvidence, birdBirdStampedEvidence] = none :=
  ⟨penguinBirdStampedEvidence_exact, birdBirdStampedEvidence_exact,
    assoc_pat_guardedListRevise_eq_none_of_dual_channel_overlap⟩

theorem assoc_pat_packetJointMerge_eq_source_union :
    DualConcept.packetJointMerge [penguinBirdStampedEvidence, birdBirdStampedEvidence] =
      DualConcept.stampSetPacket
        (DualConcept.packetListUnion [penguinBirdStampedEvidence, birdBirdStampedEvidence]) :=
  DualConcept.packetJointMerge_eq_stampSetPacket_packetListUnion_of_exact _ exact_demo_pair

theorem penguinBird_packetJointMerge_duplicate_eq_single :
    DualConcept.packetJointMerge
        [penguinBirdStampedEvidence, penguinBirdStampedEvidence] =
      DualConcept.stampSetPacket penguinBirdStampedEvidence.stamp :=
  DualConcept.packetJointMerge_duplicate_eq_single_of_exact
    penguinBirdStampedEvidence penguinBirdStampedEvidence_exact

theorem assoc_pat_packetJointMerge_duplicate_absorb :
    DualConcept.packetJointMerge
        [penguinBirdStampedEvidence, penguinBirdStampedEvidence, birdBirdStampedEvidence] =
      DualConcept.packetJointMerge
        [penguinBirdStampedEvidence, birdBirdStampedEvidence] :=
  DualConcept.packetJointMerge_cons_duplicate_absorb_of_exact _ _ exact_demo_pair

end Mettapedia.PLN.ConceptGeometry.AssocPat.AbstractInheritanceIntensionalDemo
