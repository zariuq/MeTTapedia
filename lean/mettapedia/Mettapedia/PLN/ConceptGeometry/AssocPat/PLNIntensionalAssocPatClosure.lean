module

public import Mettapedia.PLN.Core.PLNCanonicalAPI
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge

/-!
# Chapter-12 ASSOC+PAT Closure

This module adds theorem-level closure for mixed ASSOC+PAT inheritance channels:

1. Generic WM→OSLF threshold endpoint for 3-ary mixed laws.
2. Model-based endpoint that consumes a concrete `AssocPatSemanticModel`.
3. A concrete nontrivial ASSOC+PAT semantic model where PAT contributes materially,
   together with end-to-end threshold acceptance and a binary-collapse no-go theorem.

## References

- B. Goertzel, M. Iklé, I. F. Goertzel, and A. Heljakka,
  *Probabilistic Logic Networks: A Comprehensive Framework for Uncertain Inference*,
  Springer, 2009 (Chapter 12: Intensional Inheritance, ASSOC/PAT channels).
- P. Walley, *Inferences from Multinomial Data: Learning About a Bag of Marbles*,
  JRSS-B 58(1):3–57, 1996 (Imprecise Dirichlet Model interval semantics).
- L. Henkin, *Completeness in the Theory of Types*,
  Journal of Symbolic Logic 15(2):81–91, 1950.
-/


@[expose] public section

namespace Mettapedia.PLN.Core.PLNCanonicalAPI

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.PLNWMHypercubeBasis (WMIntervalSemantics)
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.Evidence.EvidenceClass (EvidenceType)
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.TruthValues.PLNIndefiniteTruth (ITV)
open Mettapedia.PLN.Bridges.Languages
open Mettapedia.PLN.ConceptGeometry.AssocPat
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel
  (InheritanceQueryBuilder InheritanceSort InheritanceQueryFamily)
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge

universe u v w

abbrev MixedThresholdSem
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (i : WMIntervalSemantics) (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval i)
    (enc : InheritanceQueryBuilder Pattern Query)
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ) : Prop :=
  Mettapedia.OSLF.Formula.sem R
    (PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
      (State := State) (Srt := InheritanceSort) (Query := InheritanceQueryFamily Query)
      (Ctx := WorldModelITVHypercube.CtxOfInterval i)
      (WorldModelITVHypercube.semanticsOfInterval i) ctx W tau coord
      (patternInheritanceQueryOfAtom_mixed enc))
    (.atom a0) p

abbrev ModelCombinedEvidence
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (enc : InheritanceQueryBuilder Pattern Query)
    (model : InheritanceQueryBuilder.AssocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc)
    (W : State) (a0 : String) (p : Pattern) : BinaryEvidence :=
  model.combine
    (InheritanceQueryBuilder.extensionalEvidence
      (State := State) (Atom := Pattern) (Query := Query) W enc (.fvar a0) p)
    (model.scoreModel.scoreToEvidence (model.scoreModel.assocScore W (.fvar a0) p))
    (model.scoreModel.scoreToEvidence (model.scoreModel.patScore W (.fvar a0) p))

/-- Mixed (extensional+ASSOC+PAT) rewrite-to-threshold endpoint under selected `ITV` semantics. -/
theorem intensional_mixed_assocPat_threshold_atom_of_interval
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (i : WMIntervalSemantics) (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval i)
    (enc : InheritanceQueryBuilder Pattern Query)
    (combine : BinaryEvidence → BinaryEvidence → BinaryEvidence → BinaryEvidence)
    (Side : Prop)
    (hSound : Side →
      InheritanceQueryBuilder.MixedPolicyAssocPat
        (State := State) (Atom := Pattern) (Query := Query) enc combine)
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ)
    (hSide : Side)
    (hTau : tau ≤ coord ((WorldModelITVHypercube.semanticsOfInterval i).eval ctx
      (combine
        (InheritanceQueryBuilder.extensionalEvidence
          (State := State) (Atom := Pattern) (Query := Query) W enc (.fvar a0) p)
        (InheritanceQueryBuilder.intensionalAssocEvidence
          (State := State) (Atom := Pattern) (Query := Query) W enc (.fvar a0) p)
        (InheritanceQueryBuilder.intensionalPATEvidence
          (State := State) (Atom := Pattern) (Query := Query) W enc (.fvar a0) p)))) :
    MixedThresholdSem i R ctx enc W a0 p coord tau := by
  simpa [patternInheritanceQueryOfAtom_mixed] using
    (PLNWMOSLFBridgeITV.wmRewriteRuleSigma_itv_threshold_atom
      (State := State) (Srt := InheritanceSort) (Query := InheritanceQueryFamily Query)
      (Ctx := WorldModelITVHypercube.CtxOfInterval i)
      R (WorldModelITVHypercube.semanticsOfInterval i) ctx tau coord
      (r := InheritanceQueryBuilder.mixedRewriteRule_of_assoc_pat
        (State := State) (Atom := Pattern) (Query := Query)
        enc combine Side hSound (.fvar a0) p)
      hSide W (queryOfAtom := patternInheritanceQueryOfAtom_mixed enc)
      (a := a0) (p := p) (hEnc := rfl) hTau)

/-- Model-based mixed (ASSOC+PAT) endpoint: discharges side conditions via
`AssocPatSemanticModel`. -/
theorem intensional_mixed_assocPat_threshold_atom_of_interval_of_assocPatSemanticModel
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (i : WMIntervalSemantics) (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval i)
    (enc : InheritanceQueryBuilder Pattern Query)
    (model : InheritanceQueryBuilder.AssocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc)
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ)
    (hTau : tau ≤ coord ((WorldModelITVHypercube.semanticsOfInterval i).eval ctx
      (ModelCombinedEvidence enc model W a0 p))) :
    MixedThresholdSem i R ctx enc W a0 p coord tau := by
  have hAssoc := model.scoreModel.assoc_sound W (.fvar a0) p
  have hPat := model.scoreModel.pat_sound W (.fvar a0) p
  exact intensional_mixed_assocPat_threshold_atom_of_interval
    (State := State) (Query := Query) i R ctx enc model.combine True
    (fun _ => InheritanceQueryBuilder.mixedPolicyAssocPat_of_assocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc model)
    W a0 p coord tau trivial (by simpa [ModelCombinedEvidence, hAssoc, hPat] using hTau)

/-- Weighted finite-vocabulary HO predicate-score endpoint.

Connects the finite-vocabulary HO predicate order-rank semantics to the OSLF
threshold interface, returning both ASSOC and PAT subset semantics alongside
threshold satisfaction. -/
theorem intensional_mixed_assocPat_threshold_atom_of_interval_of_weightedPredicateVocabularyAssocPatSemanticModel
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (i : WMIntervalSemantics) (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval i)
    {Base : Type u} {Const : Mettapedia.Logic.HOL.Ty Base → Type v}
    (M : Mettapedia.Logic.HOL.HenkinModel.{u, v, w} Base Const)
    (σ : Mettapedia.Logic.HOL.Ty Base)
    {Pred : Type} [Fintype Pred]
    (code : Pattern → Pred)
    (decode : Pred →
      Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLInheritanceBridge.UnaryPredicate
        (Base := Base) (Const := Const) σ)
    (enc : InheritanceQueryBuilder Pattern Query)
    (model : InheritanceQueryBuilder.AssocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc)
    {assocLeftWeight assocRightWeight patLeftWeight patRightWeight : ℝ}
    (hAssocLeftWeight : 0 ≤ assocLeftWeight) (hAssocRightWeight : 0 ≤ assocRightWeight)
    (hPatLeftWeight : 0 ≤ patLeftWeight) (hPatRightWeight : 0 ≤ patRightWeight)
    (hAssocScore : ∀ (W : State) (a b : Pattern),
      model.scoreModel.assocScore W a b =
        predicateVocabularyWeightedPairOrderRankScore
          (Base := Base) (Const := Const) M σ decode assocLeftWeight assocRightWeight
          (code a) (code b))
    (hPatScore : ∀ (W : State) (a b : Pattern),
      model.scoreModel.patScore W a b =
        predicateVocabularyWeightedPairOrderRankScore
          (Base := Base) (Const := Const) M σ decode patLeftWeight patRightWeight
          (code a) (code b))
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ)
    (hTau : tau ≤ coord ((WorldModelITVHypercube.semanticsOfInterval i).eval ctx
      (model.combine
        (InheritanceQueryBuilder.extensionalEvidence
          (State := State) (Atom := Pattern) (Query := Query) W enc (.fvar a0) p)
        (model.scoreModel.scoreToEvidence
          (predicateVocabularyWeightedPairOrderRankScore
            (Base := Base) (Const := Const) M σ decode assocLeftWeight assocRightWeight
            (code (.fvar a0)) (code p)))
        (model.scoreModel.scoreToEvidence
          (predicateVocabularyWeightedPairOrderRankScore
            (Base := Base) (Const := Const) M σ decode patLeftWeight patRightWeight
            (code (.fvar a0)) (code p)))))) :
    InheritanceQueryBuilder.AssocSubsetSemantics
        (State := State) (Atom := Pattern) (Query := Query) enc model.scoreModel
        (fun W a b c d => predicateVocabularyIntensionalPairSubsetRel
          (Base := Base) (Const := Const) M σ decode W (code a) (code b) (code c) (code d)) ∧
      InheritanceQueryBuilder.PATSubsetSemantics
        (State := State) (Atom := Pattern) (Query := Query) enc model.scoreModel
        (fun W a b c d => predicateVocabularyIntensionalPairSubsetRel
          (Base := Base) (Const := Const) M σ decode W (code a) (code b) (code c) (code d)) ∧
      MixedThresholdSem i R ctx enc W a0 p coord tau := by
  refine ⟨?_, ?_, ?_⟩
  · intro W' a b c d hRel
    rw [hAssocScore W' a b, hAssocScore W' c d]
    exact predicateVocabularyWeightedPairOrderRankScore_mono
      (Base := Base) (Const := Const) M σ decode hAssocLeftWeight hAssocRightWeight hRel
  · intro W' a b c d hRel
    rw [hPatScore W' a b, hPatScore W' c d]
    exact predicateVocabularyWeightedPairOrderRankScore_mono
      (Base := Base) (Const := Const) M σ decode hPatLeftWeight hPatRightWeight hRel
  · exact intensional_mixed_assocPat_threshold_atom_of_interval_of_assocPatSemanticModel
      (State := State) (Query := Query) i R ctx enc model W a0 p coord tau
      (by simpa [ModelCombinedEvidence, hAssocScore, hPatScore] using hTau)

/-- Bayes-normal selector wrapper for the model-based ASSOC+PAT endpoint. -/
theorem intensional_mixed_assocPat_threshold_atom_bayesNormal_of_assocPatSemanticModel
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval .bayesNormal)
    (enc : InheritanceQueryBuilder Pattern Query)
    (model : InheritanceQueryBuilder.AssocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc)
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ)
    (hTau : tau ≤ coord ((WorldModelITVHypercube.semanticsOfInterval .bayesNormal).eval ctx
      (ModelCombinedEvidence enc model W a0 p))) :
    MixedThresholdSem .bayesNormal R ctx enc W a0 p coord tau :=
  intensional_mixed_assocPat_threshold_atom_of_interval_of_assocPatSemanticModel
    .bayesNormal R ctx enc model W a0 p coord tau hTau

/-- Bayes-exact selector wrapper for the model-based ASSOC+PAT endpoint. -/
theorem intensional_mixed_assocPat_threshold_atom_bayesExact_of_assocPatSemanticModel
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval .bayesExact)
    (enc : InheritanceQueryBuilder Pattern Query)
    (model : InheritanceQueryBuilder.AssocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc)
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ)
    (hTau : tau ≤ coord ((WorldModelITVHypercube.semanticsOfInterval .bayesExact).eval ctx
      (ModelCombinedEvidence enc model W a0 p))) :
    MixedThresholdSem .bayesExact R ctx enc W a0 p coord tau :=
  intensional_mixed_assocPat_threshold_atom_of_interval_of_assocPatSemanticModel
    .bayesExact R ctx enc model W a0 p coord tau hTau

/-- Walley-IDM selector wrapper for the model-based ASSOC+PAT endpoint. -/
theorem intensional_mixed_assocPat_threshold_atom_walley_of_assocPatSemanticModel
    {State Query : Type} [EvidenceType State] [BinaryWorldModel State Query]
    (R : Pattern → Pattern → Prop)
    (ctx : WorldModelITVHypercube.CtxOfInterval .walleyIDM)
    (enc : InheritanceQueryBuilder Pattern Query)
    (model : InheritanceQueryBuilder.AssocPatSemanticModel
      (State := State) (Atom := Pattern) (Query := Query) enc)
    (W : State) (a0 : String) (p : Pattern) (coord : ITV → ℝ) (tau : ℝ)
    (hTau : tau ≤ coord ((WorldModelITVHypercube.semanticsOfInterval .walleyIDM).eval ctx
      (ModelCombinedEvidence enc model W a0 p))) :
    MixedThresholdSem .walleyIDM R ctx enc W a0 p coord tau :=
  intensional_mixed_assocPat_threshold_atom_of_interval_of_assocPatSemanticModel
    .walleyIDM R ctx enc model W a0 p coord tau hTau

end Mettapedia.PLN.Core.PLNCanonicalAPI

namespace Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalAssocPatClosure

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.ConceptGeometry.AssocPat
open Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalWorldModel
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.PLNWMHypercubeBasis (WMIntervalSemantics)
open scoped ENNReal

/-- Query family with an explicit mixed channel. -/
inductive ConcreteQuery where
  | ext : Pattern → Pattern → ConcreteQuery
  | assoc : Pattern → Pattern → ConcreteQuery
  | pat : Pattern → Pattern → ConcreteQuery
  | mix : Pattern → Pattern → ConcreteQuery
  deriving DecidableEq, Repr

/-- Nonnegative score channel used for ext/ASSOC/PAT components. -/
abbrev ScoreChannel := Pattern → Pattern → NNReal

/-- Triple score state: (extensional, ASSOC, PAT). -/
abbrev ConcreteState := ScoreChannel × ScoreChannel × ScoreChannel

noncomputable instance : EvidenceType ConcreteState where
  toAddCommMonoid := inferInstance

/-- `BinaryEvidence` embedding for nonnegative scores. -/
def scoreToEvidenceNNReal (r : NNReal) : BinaryEvidence := ⟨(r : ℝ≥0∞), 0⟩

/-- Real-valued evidence embedding (used by score-model interfaces). -/
def scoreToEvidenceReal (s : ℝ) : BinaryEvidence := ⟨ENNReal.ofReal s, 0⟩

@[simp] theorem scoreToEvidenceReal_ofNNReal (r : NNReal) :
    scoreToEvidenceReal (r : ℝ) = scoreToEvidenceNNReal r := by
  ext <;> simp [scoreToEvidenceReal, scoreToEvidenceNNReal]

/-- Nontrivial mixed law: extensional + ASSOC + PAT evidence aggregation. -/
noncomputable def combineAssocPatSum
    (eExt eAssoc ePat : BinaryEvidence) : BinaryEvidence :=
  eExt + eAssoc + ePat

noncomputable instance : BinaryWorldModel ConcreteState ConcreteQuery where
  evidence W q :=
    match q with
    | .ext a b => scoreToEvidenceNNReal (W.1 a b)
    | .assoc a b => scoreToEvidenceNNReal (W.2.1 a b)
    | .pat a b => scoreToEvidenceNNReal (W.2.2 a b)
    | .mix a b =>
        combineAssocPatSum (scoreToEvidenceNNReal (W.1 a b))
          (scoreToEvidenceNNReal (W.2.1 a b)) (scoreToEvidenceNNReal (W.2.2 a b))
  evidence_add W₁ W₂ q := by
    cases q <;> ext <;>
      simp [scoreToEvidenceNNReal, combineAssocPatSum, add_assoc, add_left_comm]
  evidence_zero q := by
    cases q <;> ext <;> simp [scoreToEvidenceNNReal, combineAssocPatSum]

/-- Canonical query builder into the concrete 4-channel query family. -/
def enc : InheritanceQueryBuilder Pattern ConcreteQuery where
  extensional := ConcreteQuery.ext
  intensionalAssoc := ConcreteQuery.assoc
  intensionalPAT := ConcreteQuery.pat
  mixed := ConcreteQuery.mix

/-- Canonical ASSOC/PAT score model for the concrete state. -/
noncomputable def scoreModel :
    InheritanceQueryBuilder.IntensionalScoreModel
      (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery) enc where
  assocScore := fun W a b => (W.2.1 a b : ℝ)
  patScore := fun W a b => (W.2.2 a b : ℝ)
  scoreToEvidence := scoreToEvidenceReal
  scoreToEvidence_mono := fun _ _ hxy => ⟨ENNReal.ofReal_le_ofReal hxy, le_rfl⟩
  assoc_sound := fun W a b => (scoreToEvidenceReal_ofNNReal (W.2.1 a b)).symm
  pat_sound := fun W a b => (scoreToEvidenceReal_ofNNReal (W.2.2 a b)).symm

/-- The concrete mixed channel is exactly ext+ASSOC+PAT under the score model. -/
theorem mixed_sound :
    InheritanceQueryBuilder.MixedAssocPatScoreCorrespondence
      (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
      enc combineAssocPatSum
      scoreModel.assocScore scoreModel.patScore scoreModel.scoreToEvidence := fun W a b => by
  change combineAssocPatSum (scoreToEvidenceNNReal (W.1 a b))
      (scoreToEvidenceNNReal (W.2.1 a b)) (scoreToEvidenceNNReal (W.2.2 a b)) =
    combineAssocPatSum (scoreToEvidenceNNReal (W.1 a b))
      (scoreToEvidenceReal (W.2.1 a b : ℝ)) (scoreToEvidenceReal (W.2.2 a b : ℝ))
  simp [scoreToEvidenceReal_ofNNReal]

/-- Concrete nontrivial ASSOC+PAT semantic package for Chapter 12. -/
noncomputable def assocPatModel :
    InheritanceQueryBuilder.AssocPatSemanticModel
      (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery) enc where
  scoreModel := scoreModel
  combine := combineAssocPatSum
  mixed_sound := mixed_sound

/-- Derived policy law from the concrete semantic package. -/
theorem mixedPolicy_assocPat :
    InheritanceQueryBuilder.MixedPolicyAssocPat
      (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
      enc combineAssocPatSum :=
  InheritanceQueryBuilder.mixedPolicyAssocPat_of_assocPatSemanticModel
    (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery) enc assocPatModel

/-- Constant score channel helper. -/
def constScore (r : NNReal) : ScoreChannel := fun _ _ => r

/-- Concrete witness state with nonzero PAT contribution. -/
def Wdemo : ConcreteState := (constScore 3, constScore 2, constScore 1)

/-- PAT channel contributes nontrivially in the concrete model. -/
theorem pat_channel_nontrivial :
    InheritanceQueryBuilder.intensionalPATEvidence
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
        Wdemo enc (.fvar "a0") (.fvar "p") ≠ 0 := by
  intro h
  have h10 := congrArg BinaryEvidence.pos h
  change (1 : ℝ≥0∞) = 0 at h10
  exact one_ne_zero h10

/-- Mixed channel is strictly richer than ext+ASSOC when PAT is nonzero. -/
theorem mixed_not_assoc_only :
    InheritanceQueryBuilder.mixedEvidence
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
        Wdemo enc (.fvar "a0") (.fvar "p") ≠
      InheritanceQueryBuilder.extensionalEvidence
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
        Wdemo enc (.fvar "a0") (.fvar "p") +
      InheritanceQueryBuilder.intensionalAssocEvidence
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
        Wdemo enc (.fvar "a0") (.fvar "p") := by
  intro hEq
  have hPos := congrArg BinaryEvidence.pos hEq
  change (((3 : ℝ≥0∞) + 2) + 1) = (3 : ℝ≥0∞) + 2 at hPos
  norm_num at hPos

/-- Two-state witness with identical ext/ASSOC channels and different PAT channel. -/
def Wpat0 : ConcreteState := (constScore 3, constScore 2, constScore 0)

/-- Two-state witness with identical ext/ASSOC channels and different PAT channel. -/
def Wpat1 : ConcreteState := (constScore 3, constScore 2, constScore 1)

/-- No-go theorem (canonical-binary collapse fails):
there is no binary mixed law over `(extensional, ASSOC)` that can reproduce the
concrete ASSOC+PAT mixed channel on all states. -/
theorem no_binary_mixed_policy_for_assocPat_fixture :
    ¬ ∃ combine2 : BinaryEvidence → BinaryEvidence → BinaryEvidence,
      InheritanceQueryBuilder.MixedPolicyAssoc
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery) enc combine2 := by
  rintro ⟨combine2, hPolicy⟩
  have hEq :
      InheritanceQueryBuilder.mixedEvidence
          (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
          Wpat0 enc (.fvar "a0") (.fvar "p") =
        InheritanceQueryBuilder.mixedEvidence
          (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
          Wpat1 enc (.fvar "a0") (.fvar "p") :=
    (hPolicy Wpat0 (.fvar "a0") (.fvar "p")).trans (hPolicy Wpat1 (.fvar "a0") (.fvar "p")).symm
  have hPos := congrArg BinaryEvidence.pos hEq
  change (((3 : ℝ≥0∞) + 2) + 0) = ((3 : ℝ≥0∞) + 2) + 1 at hPos
  norm_num at hPos

/-- Book-facing no-go alias:
the corrected three-channel mixed law cannot collapse to any binary
extensional+ASSOC policy on the concrete Chapter-12 fixture family. -/
theorem binary_mixed_policy_collapse_no_go :
    ¬ ∃ combine2 : BinaryEvidence → BinaryEvidence → BinaryEvidence,
      InheritanceQueryBuilder.MixedPolicyAssoc
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery) enc combine2 :=
  no_binary_mixed_policy_for_assocPat_fixture

/-- Boundary canary for the mixed ASSOC+PAT lane:
PAT contributes materially, the mixed channel is not merely extensional+ASSOC,
and the corrected three-channel law cannot collapse to any binary
extensional+ASSOC policy on the fixture family. -/
theorem assocPat_boundary_canary :
    InheritanceQueryBuilder.intensionalPATEvidence
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
        Wdemo enc (.fvar "a0") (.fvar "p") ≠ 0
      ∧
      InheritanceQueryBuilder.mixedEvidence
        (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
        Wdemo enc (.fvar "a0") (.fvar "p") ≠
        InheritanceQueryBuilder.extensionalEvidence
          (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
          Wdemo enc (.fvar "a0") (.fvar "p") +
        InheritanceQueryBuilder.intensionalAssocEvidence
          (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery)
          Wdemo enc (.fvar "a0") (.fvar "p")
      ∧
      ¬ ∃ combine2 : BinaryEvidence → BinaryEvidence → BinaryEvidence,
        InheritanceQueryBuilder.MixedPolicyAssoc
          (State := ConcreteState) (Atom := Pattern) (Query := ConcreteQuery) enc combine2 :=
  ⟨pat_channel_nontrivial, mixed_not_assoc_only, binary_mixed_policy_collapse_no_go⟩

private theorem end_to_end_assocPat_lower
    (i : WMIntervalSemantics) (ctx : WorldModelITVHypercube.CtxOfInterval i) :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (Mettapedia.PLN.Bridges.Languages.PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ConcreteState) (Srt := InheritanceSort)
        (Query := InheritanceQueryFamily ConcreteQuery)
        (Ctx := WorldModelITVHypercube.CtxOfInterval i)
        (WorldModelITVHypercube.semanticsOfInterval i) ctx Wdemo 0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed enc))
      (.atom "a0") (.fvar "p") :=
  Mettapedia.PLN.Core.PLNCanonicalAPI.intensional_mixed_assocPat_threshold_atom_of_interval_of_assocPatSemanticModel
    i (fun _ _ => True) ctx enc assocPatModel Wdemo "a0" (.fvar "p") (fun itv => itv.lower) 0
    (((WorldModelITVHypercube.semanticsOfInterval i).eval ctx _).lower_in_unit.1)

/-- End-to-end Chapter-12 ASSOC+PAT theorem:
Bayes-normal selector, lower threshold, concrete semantic model. -/
theorem end_to_end_assocPat_bayesNormal_lower :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (Mettapedia.PLN.Bridges.Languages.PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ConcreteState) (Srt := InheritanceSort)
        (Query := InheritanceQueryFamily ConcreteQuery)
        (Ctx := WorldModelITVHypercube.CtxOfInterval .bayesNormal)
        (WorldModelITVHypercube.semanticsOfInterval .bayesNormal)
        BinaryContext.uniform Wdemo 0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed enc))
      (.atom "a0") (.fvar "p") :=
  end_to_end_assocPat_lower .bayesNormal BinaryContext.uniform

/-- End-to-end Chapter-12 ASSOC+PAT theorem:
Bayes-exact selector, lower threshold, concrete semantic model. -/
theorem end_to_end_assocPat_bayesExact_lower :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (Mettapedia.PLN.Bridges.Languages.PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ConcreteState) (Srt := InheritanceSort)
        (Query := InheritanceQueryFamily ConcreteQuery)
        (Ctx := WorldModelITVHypercube.CtxOfInterval .bayesExact)
        (WorldModelITVHypercube.semanticsOfInterval .bayesExact)
        BinaryContext.uniform Wdemo 0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed enc))
      (.atom "a0") (.fvar "p") :=
  end_to_end_assocPat_lower .bayesExact BinaryContext.uniform

/-- End-to-end Chapter-12 ASSOC+PAT theorem:
Walley selector, lower threshold, concrete semantic model. -/
theorem end_to_end_assocPat_walley_lower :
    Mettapedia.OSLF.Formula.sem (fun _ _ => True)
      (Mettapedia.PLN.Bridges.Languages.PLNWMOSLFBridgeITV.thresholdAtomSemOfWMITVQSigma
        (State := ConcreteState) (Srt := InheritanceSort)
        (Query := InheritanceQueryFamily ConcreteQuery)
        (Ctx := WorldModelITVHypercube.CtxOfInterval .walleyIDM)
        (WorldModelITVHypercube.semanticsOfInterval .walleyIDM)
        Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceDirichlet.IDMPredictiveContext.default
        Wdemo 0 (fun itv => itv.lower)
        (Mettapedia.PLN.Core.PLNCanonicalAPI.patternInheritanceQueryOfAtom_mixed enc))
      (.atom "a0") (.fvar "p") :=
  end_to_end_assocPat_lower .walleyIDM
    Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceDirichlet.IDMPredictiveContext.default

end Mettapedia.PLN.ConceptGeometry.AssocPat.PLNIntensionalAssocPatClosure
