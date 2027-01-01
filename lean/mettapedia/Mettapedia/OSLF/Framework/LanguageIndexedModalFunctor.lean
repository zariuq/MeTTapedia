module

public import Mettapedia.GSLT.Core.StepFree
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Hom.CompleteLattice
public import Mettapedia.GSLT.Core.ProofRelevantGSLT
public import Mettapedia.GSLT.Core.StructuralIsomorphism
public import Mettapedia.OSLF.Framework.GSLTQuotientCoherence
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis
public import Mettapedia.OSLF.Framework.ModeTheory
public import Mettapedia.OSLF.PresheafNativeType.PresheafSemantics

/-!
# Language-Indexed OSLF Functor and Effective Structure

This module packages two related functorial transport layers.

The first is the established witness transport over
`LanguageMorphism _ _ Eq`:

- predicate pullback along language morphisms,
- identity/composition laws,
- modal witness transport via `preserves_diamond`.

The second gives the exact abstract categorical statement.  A map of
operational theories must preserve steps and lift both outgoing and incoming
steps at image states.  Such bounded maps make inverse image commute with
both OSLF modalities, and therefore induce a contravariant functor from
operational GSLTs to modal native predicate theories.

Native type theories are not assumed to be literally a syntactic subcategory
of GSLTs.  Given a separate reification functor, the reified native theories
form its essential image, and reified OSLF is ordinary functor composition.
Natural transformations compare two such constructions; OSLF itself is the
functor.
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.LangMorphism
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.GSLTQuotientCoherence
open _root_.CategoryTheory
open scoped _root_.CategoryTheory

abbrev LanguageEqHom (L₁ L₂ : LanguageDef.Source) := LanguageMorphism L₁ L₂ Eq

/-- Predicate pullback along an equation-preserving language morphism. -/
def predPullback {L₁ L₂ : LanguageDef.Source}
    (m : LanguageEqHom L₁ L₂) :
    EquationPredicate (langGSLT L₂) →
      EquationPredicate (langGSLT L₁) :=
  fun ψ =>
    ⟨fun p => ψ.1 (m.mapTerm p), by
      intro left right equivalent
      exact ψ.2 (m.map_equiv equivalent)⟩

@[simp] theorem predPullback_id (L : LanguageDef.Source)
    (ψ : EquationPredicate (langGSLT L)) :
    predPullback (idLanguageMorphism L) ψ = ψ := by
  apply Subtype.ext
  funext p
  rfl

@[simp] theorem predPullback_comp
    {L₁ L₂ L₃ : LanguageDef.Source}
    (m₁₂ : LanguageEqHom L₁ L₂)
    (m₂₃ : LanguageEqHom L₂ L₃)
    (ψ : EquationPredicate (langGSLT L₃)) :
    predPullback (composeLanguageMorphism m₁₂ m₂₃) ψ =
      predPullback m₁₂ (predPullback m₂₃ ψ) := by
  apply Subtype.ext
  funext p
  rfl

/-- Minimal functor package for language-indexed predicate transport. -/
structure IndexedPredFunctor where
  mapHom : ∀ {L₁ L₂ : LanguageDef.Source}, LanguageEqHom L₁ L₂ →
    EquationPredicate (langGSLT L₂) →
      EquationPredicate (langGSLT L₁)
  map_id : ∀ (L : LanguageDef.Source)
    (ψ : EquationPredicate (langGSLT L)),
    mapHom (idLanguageMorphism L) ψ = ψ
  map_comp :
    ∀ {L₁ L₂ L₃ : LanguageDef.Source}
      (m₁₂ : LanguageEqHom L₁ L₂)
      (m₂₃ : LanguageEqHom L₂ L₃)
      (ψ : EquationPredicate (langGSLT L₃)),
      mapHom (composeLanguageMorphism m₁₂ m₂₃) ψ =
        mapHom m₁₂ (mapHom m₂₃ ψ)

/-- Canonical pullback functor on predicates induced by language morphisms. -/
def runtimePredicatePullbackFunctor : IndexedPredFunctor where
  mapHom := fun {_ _} m => predPullback m
  map_id := predPullback_id
  map_comp := predPullback_comp

/-- Diamond witness transport along an Eq-language morphism. -/
theorem diamond_witness_transport
    {L₁ L₂ : LanguageDef.Source}
    (m : LanguageEqHom L₁ L₂)
    {φ : EquationPredicate (langGSLT L₁)} {p : Pattern}
    (h : langDiamond L₁ φ p) :
    ∃ q, langSemanticReduces L₁ p q ∧ φ q ∧
      ∃ T, LangReducesStar L₂ (m.mapTerm p) T ∧ T = m.mapTerm q := by
  simpa using
    (LanguageMorphism.preserves_diamond (m := m) (φ := φ) (p := p) h)

/-- Composition-level form of diamond witness transport. -/
theorem diamond_witness_transport_comp
    {L₁ L₂ L₃ : LanguageDef.Source}
    (m₁₂ : LanguageEqHom L₁ L₂)
    (m₂₃ : LanguageEqHom L₂ L₃)
    {φ : EquationPredicate (langGSLT L₁)} {p : Pattern}
    (h : langDiamond L₁ φ p) :
    ∃ q, langSemanticReduces L₁ p q ∧ φ q ∧
      ∃ T, LangReducesStar L₃
        ((composeLanguageMorphism m₁₂ m₂₃).mapTerm p) T ∧
        T = (composeLanguageMorphism m₁₂ m₂₃).mapTerm q := by
  simpa using
    (LanguageMorphism.preserves_diamond
      (m := composeLanguageMorphism m₁₂ m₂₃)
      (φ := φ) (p := p) h)

/-! ## Exact modal operational morphisms

`CoveredTranslation` already supplies the outgoing back condition.  OSLF's
right adjoint is predecessor-universal, so exact box transport additionally
needs an incoming back condition.  Together these are the two legs of a
bounded morphism of the proposition-valued reduction graph.  They are
surjectivity-on-fibres, or weak-pullback, conditions for the source and target
legs of the reduction span.  Equivalence of proof fibres over fixed mapped
endpoints is strictly stronger than proposition-valued coverage there, but is
an independent axis from incoming coverage; it is handled separately by
`ExactTranslation`.
-/

universe uTerm uC vC uN vN uR vR

/-- A covered operational translation with local reflection of every target
step entering an image state.  Outgoing coverage controls diamond; incoming
coverage controls box. -/
structure ModalTranslation (source target : GSLT.{uTerm})
    extends CoveredTranslation source target where
  liftIncoming : ∀ {sourceTerm targetTerm},
    target.Step targetTerm (mapTerm sourceTerm) →
      ∃ sourcePredecessor,
        source.Step sourcePredecessor sourceTerm ∧
          mapTerm sourcePredecessor = targetTerm

namespace ModalTranslation

@[ext]
theorem ext {source target : GSLT.{uTerm}}
    {first second : ModalTranslation source target}
    (mapTerm : first.mapTerm = second.mapTerm) : first = second := by
  cases first with
  | mk firstCovered firstIncoming =>
      cases second with
      | mk secondCovered secondIncoming =>
          have coveredEq : firstCovered = secondCovered := by
            apply CoveredTranslation.ext
            exact mapTerm
          cases coveredEq
          rfl

/-- Identity is bounded in both directions. -/
def id (theory : GSLT.{uTerm}) : ModalTranslation theory theory where
  toCoveredTranslation := CoveredTranslation.id theory
  liftIncoming := by
    intro sourceTerm targetTerm step
    exact ⟨targetTerm, step, rfl⟩

/-- Bounded operational translations compose, retaining both lifted stages. -/
def comp {first middle last : GSLT.{uTerm}}
    (earlier : ModalTranslation first middle)
    (later : ModalTranslation middle last) :
    ModalTranslation first last where
  toCoveredTranslation :=
    earlier.toCoveredTranslation.comp later.toCoveredTranslation
  liftIncoming := by
    intro sourceTerm targetTerm step
    obtain ⟨middlePredecessor, middleStep, middleEq⟩ :=
      later.liftIncoming step
    obtain ⟨sourcePredecessor, sourceStep, sourceEq⟩ :=
      earlier.liftIncoming middleStep
    exact ⟨sourcePredecessor, sourceStep,
      (congrArg later.mapTerm sourceEq).trans middleEq⟩

end ModalTranslation

namespace CoveredTranslation

/-- Exact outgoing coverage descends from authored representatives to the
semantic equation classes. -/
def onSemanticTheories {source target : GSLT.{uTerm}}
    (translation : CoveredTranslation source target) :
    CoveredTranslation (semanticTheory source) (semanticTheory target) where
  mapTerm := translation.toOperational.mapSemantic
  mapEquiv := fun equal => congrArg translation.toOperational.mapSemantic equal
  cover :=
    { mapStep := translation.toOperational.mapSemanticStep
      liftStep := by
        intro sourceClass targetClass targetStep
        induction sourceClass using Quotient.inductionOn with
        | _ sourceTerm =>
            induction targetClass using Quotient.inductionOn with
            | _ targetTerm =>
                have targetStep' :
                    target.Step (translation.mapTerm sourceTerm) targetTerm :=
                  (semanticStep_mk_iff_step target
                    (translation.mapTerm sourceTerm) targetTerm).mp targetStep
                obtain ⟨sourceTarget, sourceStep, imageEq⟩ :=
                  translation.cover.liftStep targetStep'
                refine ⟨Quotient.mk source.equations sourceTarget,
                  semanticStep_mk sourceStep, ?_⟩
                exact congrArg (Quotient.mk target.equations) imageEq }

end CoveredTranslation

namespace ModalTranslation

/-- A bounded operational translation descends to a bounded translation of
semantic equation classes. -/
def onSemanticTheories {source target : GSLT.{uTerm}}
    (translation : ModalTranslation source target) :
    ModalTranslation (semanticTheory source) (semanticTheory target) where
  toCoveredTranslation :=
    LanguageIndexedModalFunctor.CoveredTranslation.onSemanticTheories
      translation.toCoveredTranslation
  liftIncoming := by
    intro sourceClass targetClass targetStep
    induction sourceClass using Quotient.inductionOn with
    | _ sourceTerm =>
        induction targetClass using Quotient.inductionOn with
        | _ targetTerm =>
            have targetStep' :
                target.Step targetTerm (translation.mapTerm sourceTerm) :=
              (semanticStep_mk_iff_step target targetTerm
                (translation.mapTerm sourceTerm)).mp targetStep
            obtain ⟨sourcePredecessor, sourceStep, imageEq⟩ :=
              translation.liftIncoming targetStep'
            refine ⟨Quotient.mk source.equations sourcePredecessor,
              semanticStep_mk sourceStep, ?_⟩
            exact congrArg (Quotient.mk target.equations) imageEq

end ModalTranslation

/-- The category on which exact modal OSLF transport is functorial. -/
structure ModallyCoveredTheory where
  theory : GSLT.{uTerm}

instance : CategoryTheory.Category ModallyCoveredTheory where
  Hom source target := ModalTranslation source.theory target.theory
  id source := ModalTranslation.id source.theory
  comp earlier later := earlier.comp later
  id_comp morphism := by
    apply ModalTranslation.ext
    rfl
  comp_id morphism := by
    apply ModalTranslation.ext
    rfl
  assoc first second third := by
    apply ModalTranslation.ext
    rfl

/-- Forget incoming coverage while retaining exact outgoing coverage. -/
def forgetIncoming :
    CategoryTheory.Functor ModallyCoveredTheory.{uTerm} CoveredTheory.{uTerm} where
  obj object := ⟨object.theory⟩
  map translation := translation.toCoveredTranslation
  map_id object := by
    apply CoveredTranslation.ext
    rfl
  map_comp earlier later := by
    apply CoveredTranslation.ext
    rfl

/-! ## The target category of modal native predicate theories -/

/-- The modal predicate fragment generated by the operational half of OSLF.
The richer spatial/fibred native-type construction is supplied separately by
`NativeType.nativeTypeFunctor`. -/
structure ModalPredicateTheory where
  State : Type uTerm
  diamond : Set State → Set State
  box : Set State → Set State
  galois : GaloisConnection diamond box

namespace ModalPredicateTheory

/-- A native-theory morphism maps predicates while commuting exactly with
both generated modalities. -/
structure Hom (source target : ModalPredicateTheory.{uTerm}) where
  mapPred : CompleteLatticeHom (Set source.State) (Set target.State)
  map_diamond : ∀ predicate,
    mapPred (source.diamond predicate) = target.diamond (mapPred predicate)
  map_box : ∀ predicate,
    mapPred (source.box predicate) = target.box (mapPred predicate)

namespace Hom

@[ext]
theorem ext {source target : ModalPredicateTheory.{uTerm}}
    {first second : Hom source target}
    (mapPred : first.mapPred = second.mapPred) : first = second := by
  cases first
  cases second
  cases mapPred
  rfl

def id (theory : ModalPredicateTheory.{uTerm}) : Hom theory theory where
  mapPred := CompleteLatticeHom.id _
  map_diamond := by intros; rfl
  map_box := by intros; rfl

def comp {first middle last : ModalPredicateTheory.{uTerm}}
    (earlier : Hom first middle) (later : Hom middle last) : Hom first last where
  mapPred := later.mapPred.comp earlier.mapPred
  map_diamond := by
    intro predicate
    change later.mapPred (earlier.mapPred (first.diamond predicate)) =
      last.diamond (later.mapPred (earlier.mapPred predicate))
    rw [earlier.map_diamond, later.map_diamond]
  map_box := by
    intro predicate
    change later.mapPred (earlier.mapPred (first.box predicate)) =
      last.box (later.mapPred (earlier.mapPred predicate))
    rw [earlier.map_box, later.map_box]

end Hom

instance : CategoryTheory.Category ModalPredicateTheory where
  Hom := Hom
  id := Hom.id
  comp earlier later := Hom.comp earlier later
  id_comp morphism := by
    apply Hom.ext
    rfl
  comp_id morphism := by
    apply Hom.ext
    rfl
  assoc first second third := by
    apply Hom.ext
    rfl

end ModalPredicateTheory

/-- The operational modal fragment generated by one abstract GSLT. -/
def oslfModalObject (theory : GSLT.{uTerm}) : ModalPredicateTheory.{uTerm} where
  State := SemanticTerm theory
  diamond p := Set.ofPred (equationQuotientDiamond theory (· ∈ p))
  box p := Set.ofPred (equationQuotientBox theory (· ∈ p))
  galois p q := equationQuotientGalois theory (· ∈ p) (· ∈ q)

/-- The categorical modal object is the quotient presentation of the sole
generated `gsltOSLF`: both modalities commute with predicate descent. -/
theorem oslfModalObject_agrees_gsltOSLF (theory : GSLT.{uTerm}) :
    (∀ predicate : EquationPredicate theory,
      (oslfModalObject theory).diamond (Set.ofPred (descendPredicate theory predicate)) =
        Set.ofPred (descendPredicate theory ((gsltOSLF theory).diamond predicate))) ∧
    (∀ predicate : EquationPredicate theory,
      (oslfModalObject theory).box (Set.ofPred (descendPredicate theory predicate)) =
        Set.ofPred (descendPredicate theory ((gsltOSLF theory).box predicate))) := by
  constructor
  · intro predicate
    exact congrArg Set.ofPred (descend_semanticDiamond theory predicate).symm
  · intro predicate
    exact congrArg Set.ofPred (descend_semanticBox theory predicate).symm

namespace CoveredTranslation

/-- Outgoing coverage is precisely the equality needed for diamond
change-of-base. -/
theorem preimage_diamond {source target : GSLT.{uTerm}}
    (translation : CoveredTranslation source target)
    (predicate : Set target.Term) :
    Set.preimage translation.mapTerm (Set.ofPred (gsltDiamond target (· ∈ predicate))) =
      Set.ofPred (gsltDiamond source (· ∈ Set.preimage translation.mapTerm predicate)) := by
  ext sourceTerm
  constructor
  · intro targetDiamond
    change gsltDiamond target (· ∈ predicate) (translation.mapTerm sourceTerm) at targetDiamond
    obtain ⟨targetTerm, targetStep, targetMeaning⟩ :=
      (gsltDiamond_spec target (· ∈ predicate) (translation.mapTerm sourceTerm)).mp
        targetDiamond
    obtain ⟨sourceTarget, sourceStep, targetEq⟩ :=
      translation.cover.liftStep targetStep
    apply (gsltDiamond_spec source
      (· ∈ Set.preimage translation.mapTerm predicate) sourceTerm).mpr
    refine ⟨sourceTarget, sourceStep, ?_⟩
    change translation.mapTerm sourceTarget ∈ predicate
    simpa [targetEq] using targetMeaning
  · intro sourceDiamond
    change gsltDiamond source (· ∈ Set.preimage translation.mapTerm predicate)
      sourceTerm at sourceDiamond
    obtain ⟨sourceTarget, sourceStep, targetMeaning⟩ :=
      (gsltDiamond_spec source
        (· ∈ Set.preimage translation.mapTerm predicate) sourceTerm).mp sourceDiamond
    change gsltDiamond target (· ∈ predicate) (translation.mapTerm sourceTerm)
    apply (gsltDiamond_spec target (· ∈ predicate)
      (translation.mapTerm sourceTerm)).mpr
    exact ⟨translation.mapTerm sourceTarget,
      translation.cover.mapStep sourceStep, targetMeaning⟩

end CoveredTranslation

namespace OperationalTranslation

/-- Exact diamond change-of-base reconstructs the outgoing back condition.
Thus the target cannot hide an invented successor at an image state. -/
theorem coverOfDiamondCommutation {source target : GSLT.{uTerm}}
    (translation : OperationalTranslation source target)
    (commutes : ∀ predicate : Set target.Term,
      Set.preimage translation.mapTerm (Set.ofPred (gsltDiamond target (· ∈ predicate))) =
        Set.ofPred (gsltDiamond source (· ∈ Set.preimage translation.mapTerm predicate))) :
    StepCover source target translation.mapTerm := by
  constructor
  · exact translation.mapStep
  ·
    intro sourceTerm targetTerm targetStep
    let predicate : Set target.Term := Set.singleton targetTerm
    have targetWitness :
        sourceTerm ∈ Set.preimage translation.mapTerm
          (Set.ofPred (gsltDiamond target (· ∈ predicate))) := by
      change gsltDiamond target (· ∈ predicate) (translation.mapTerm sourceTerm)
      exact (gsltDiamond_spec target (· ∈ predicate)
        (translation.mapTerm sourceTerm)).mpr
          ⟨targetTerm, targetStep, Set.mem_singleton targetTerm⟩
    have sourceWitness :
        gsltDiamond source
          (· ∈ Set.preimage translation.mapTerm predicate) sourceTerm := by
      change sourceTerm ∈ Set.ofPred (gsltDiamond source
        (· ∈ Set.preimage translation.mapTerm predicate))
      rw [← commutes predicate]
      exact targetWitness
    obtain ⟨sourceTarget, sourceStep, imageInSingleton⟩ :=
      (gsltDiamond_spec source
        (· ∈ Set.preimage translation.mapTerm predicate) sourceTerm).mp
          sourceWitness
    exact ⟨sourceTarget, sourceStep,
      Set.mem_singleton_iff.mp imageInSingleton⟩

/-- A forward operational translation commutes with every diamond exactly
iff it admits outgoing local coverage. -/
theorem diamondCommutation_iff_covered
    {source target : GSLT.{uTerm}}
    (translation : OperationalTranslation source target) :
    (∀ predicate : Set target.Term,
      Set.preimage translation.mapTerm (Set.ofPred (gsltDiamond target (· ∈ predicate))) =
        Set.ofPred (gsltDiamond source (· ∈ Set.preimage translation.mapTerm predicate))) ↔
      Nonempty (StepCover source target translation.mapTerm) := by
  constructor
  · intro commutes
    exact ⟨coverOfDiamondCommutation translation commutes⟩
  · rintro ⟨cover⟩ predicate
    let covered : CoveredTranslation source target :=
      { mapTerm := translation.mapTerm
        mapEquiv := translation.mapEquiv
        cover := cover }
    exact LanguageIndexedModalFunctor.CoveredTranslation.preimage_diamond
      covered predicate

end OperationalTranslation

namespace ModalTranslation

/-- Incoming coverage is precisely the equality needed for box
change-of-base. -/
theorem preimage_box {source target : GSLT.{uTerm}}
    (translation : ModalTranslation source target)
    (predicate : Set target.Term) :
    Set.preimage translation.mapTerm (Set.ofPred (gsltBox target (· ∈ predicate))) =
      Set.ofPred (gsltBox source (· ∈ Set.preimage translation.mapTerm predicate)) := by
  ext sourceTerm
  constructor
  · intro targetBox
    change gsltBox target (· ∈ predicate) (translation.mapTerm sourceTerm) at targetBox
    apply (gsltBox_spec source
      (· ∈ Set.preimage translation.mapTerm predicate) sourceTerm).mpr
    intro sourcePredecessor sourceStep
    exact (gsltBox_spec target (· ∈ predicate)
      (translation.mapTerm sourceTerm)).mp targetBox
        (translation.mapTerm sourcePredecessor)
        (translation.cover.mapStep sourceStep)
  · intro sourceBox
    change gsltBox source (· ∈ Set.preimage translation.mapTerm predicate)
      sourceTerm at sourceBox
    apply (gsltBox_spec target (· ∈ predicate)
      (translation.mapTerm sourceTerm)).mpr
    intro targetPredecessor targetStep
    obtain ⟨sourcePredecessor, sourceStep, predecessorEq⟩ :=
      translation.liftIncoming targetStep
    have sourceMeaning :=
      (gsltBox_spec source (· ∈ Set.preimage translation.mapTerm predicate)
        sourceTerm).mp sourceBox sourcePredecessor sourceStep
    change translation.mapTerm sourcePredecessor ∈ predicate at sourceMeaning
    simpa [predecessorEq] using sourceMeaning

end ModalTranslation

namespace CoveredTranslation

/-- Exact box change-of-base reconstructs the incoming back condition.  The
predicate used in the proof is the image of all authored predecessors. -/
theorem incomingCoverageOfBoxCommutation
    {source target : GSLT.{uTerm}}
    (translation : CoveredTranslation source target)
    (commutes : ∀ predicate : Set target.Term,
      Set.preimage translation.mapTerm (Set.ofPred (gsltBox target (· ∈ predicate))) =
        Set.ofPred (gsltBox source (· ∈ Set.preimage translation.mapTerm predicate))) :
    ∀ {sourceTerm targetTerm},
      target.Step targetTerm (translation.mapTerm sourceTerm) →
        ∃ sourcePredecessor,
          source.Step sourcePredecessor sourceTerm ∧
            translation.mapTerm sourcePredecessor = targetTerm := by
  intro sourceTerm targetTerm targetStep
  let predecessorImage : Set target.Term := Set.ofPred fun candidate =>
    ∃ sourcePredecessor,
      source.Step sourcePredecessor sourceTerm ∧
        translation.mapTerm sourcePredecessor = candidate
  have sourceBox :
      gsltBox source
        (· ∈ Set.preimage translation.mapTerm predecessorImage) sourceTerm := by
    apply (gsltBox_spec source
      (· ∈ Set.preimage translation.mapTerm predecessorImage) sourceTerm).mpr
    intro sourcePredecessor sourceStep
    exact ⟨sourcePredecessor, sourceStep, rfl⟩
  have targetBox :
      gsltBox target (· ∈ predecessorImage)
        (translation.mapTerm sourceTerm) := by
    have sourceMembership :
        sourceTerm ∈ Set.ofPred (gsltBox source
          (· ∈ Set.preimage translation.mapTerm predecessorImage)) := sourceBox
    rw [← commutes predecessorImage] at sourceMembership
    exact sourceMembership
  exact (gsltBox_spec target (· ∈ predecessorImage)
    (translation.mapTerm sourceTerm)).mp targetBox targetTerm targetStep

/-- An outgoing-covered translation commutes with every box exactly iff it
also admits incoming local coverage. -/
theorem boxCommutation_iff_incomingCovered
    {source target : GSLT.{uTerm}}
    (translation : CoveredTranslation source target) :
    (∀ predicate : Set target.Term,
      Set.preimage translation.mapTerm (Set.ofPred (gsltBox target (· ∈ predicate))) =
        Set.ofPred (gsltBox source (· ∈ Set.preimage translation.mapTerm predicate))) ↔
      (∀ {sourceTerm targetTerm},
        target.Step targetTerm (translation.mapTerm sourceTerm) →
          ∃ sourcePredecessor,
            source.Step sourcePredecessor sourceTerm ∧
              translation.mapTerm sourcePredecessor = targetTerm) := by
  constructor
  · exact incomingCoverageOfBoxCommutation translation
  · intro incoming predicate
    let modal : ModalTranslation source target :=
      { toCoveredTranslation := translation
        liftIncoming := incoming }
    exact LanguageIndexedModalFunctor.ModalTranslation.preimage_box
      modal predicate

end CoveredTranslation

namespace OperationalTranslation

/-- Exact transport of both OSLF modalities is equivalent to extending the
forward translation to a bounded operational map.  This packages the two
separate back conditions into the categorical morphism used by
`oslfModalFunctor`. -/
theorem modalCommutation_iff_hasModalExtension
    {source target : GSLT.{uTerm}}
    (translation : OperationalTranslation source target) :
    ((∀ predicate : Set target.Term,
        Set.preimage translation.mapTerm (Set.ofPred (gsltDiamond target (· ∈ predicate))) =
          Set.ofPred (gsltDiamond source (· ∈ Set.preimage translation.mapTerm predicate))) ∧
      (∀ predicate : Set target.Term,
        Set.preimage translation.mapTerm (Set.ofPred (gsltBox target (· ∈ predicate))) =
          Set.ofPred (gsltBox source (· ∈ Set.preimage translation.mapTerm predicate)))) ↔
      ∃ modal : ModalTranslation source target,
        modal.toCoveredTranslation.toOperational = translation := by
  constructor
  · rintro ⟨diamondCommutes, boxCommutes⟩
    let covered : CoveredTranslation source target :=
      { mapTerm := translation.mapTerm
        mapEquiv := translation.mapEquiv
        cover :=
          LanguageIndexedModalFunctor.OperationalTranslation.coverOfDiamondCommutation
            translation diamondCommutes }
    let modal : ModalTranslation source target :=
      { toCoveredTranslation := covered
        liftIncoming :=
          LanguageIndexedModalFunctor.CoveredTranslation.incomingCoverageOfBoxCommutation
            covered boxCommutes }
    refine ⟨modal, ?_⟩
    apply Mettapedia.GSLT.IndexedOperational.OperationalTranslation.ext
    rfl
  · rintro ⟨modal, agrees⟩
    have mapAgrees : modal.mapTerm = translation.mapTerm :=
      congrArg OperationalTranslation.mapTerm agrees
    constructor
    · intro predicate
      simpa [mapAgrees] using
        (LanguageIndexedModalFunctor.CoveredTranslation.preimage_diamond
          modal.toCoveredTranslation predicate)
    · intro predicate
      simpa [mapAgrees] using
        (LanguageIndexedModalFunctor.ModalTranslation.preimage_box
          modal predicate)

end OperationalTranslation

namespace ModalTranslation

/-- Pullback along a bounded operational map is an exact modal native-theory
morphism. -/
def pullback {source target : GSLT.{uTerm}}
    (translation : ModalTranslation source target) :
    ModalPredicateTheory.Hom (oslfModalObject target) (oslfModalObject source) where
  mapPred := CompleteLatticeHom.setPreimage
    translation.onSemanticTheories.mapTerm
  map_diamond := by
    intro predicate
    change Set.preimage translation.onSemanticTheories.mapTerm
        (Set.ofPred (gsltDiamond (semanticTheory target) (· ∈ predicate))) =
      Set.ofPred (gsltDiamond (semanticTheory source)
        (· ∈ Set.preimage translation.onSemanticTheories.mapTerm predicate))
    exact LanguageIndexedModalFunctor.CoveredTranslation.preimage_diamond
      translation.onSemanticTheories.toCoveredTranslation predicate
  map_box := by
    intro predicate
    change Set.preimage translation.onSemanticTheories.mapTerm
        (Set.ofPred (gsltBox (semanticTheory target) (· ∈ predicate))) =
      Set.ofPred (gsltBox (semanticTheory source)
        (· ∈ Set.preimage translation.onSemanticTheories.mapTerm predicate))
    exact LanguageIndexedModalFunctor.ModalTranslation.preimage_box
      translation.onSemanticTheories predicate

end ModalTranslation

/-- The exact operational part of OSLF is a contravariant functor.  The
variance is forced by predicate pullback. -/
def oslfModalFunctor :
    CategoryTheory.Functor
      (ModallyCoveredTheory.{uTerm})ᵒᵖ ModalPredicateTheory.{uTerm} where
  obj object := oslfModalObject object.unop.theory
  map translation := translation.unop.pullback
  map_id object := by
    apply ModalPredicateTheory.Hom.ext
    apply CompleteLatticeHom.ext
    intro predicate
    ext term
    induction term using Quotient.inductionOn with
    | _ representative => rfl
  map_comp earlier later := by
    apply ModalPredicateTheory.Hom.ext
    apply CompleteLatticeHom.ext
    intro predicate
    ext term
    induction term using Quotient.inductionOn with
    | _ representative => rfl

/-! ## Reification and the categorical status of native presentations -/

/-- If native theories are reified into a syntactic category, their exact
subcategory is the essential image of that reification functor. -/
abbrev ReifiedNativeTheory
    {Native : Type uN} {Reified : Type uR}
    [CategoryTheory.Category.{vN} Native]
    [CategoryTheory.Category.{vR} Reified]
    (reify : CategoryTheory.Functor Native Reified) :=
  reify.EssImageSubcategory

/-- The native-type categories generated by the established NTT functor form
its essential image in `Cat`; they are not literally a subcategory of GSLTs. -/
abbrev NativeTypeEssentialImage :=
  Mettapedia.OSLF.PresheafNativeType.nativeTypeFunctor.EssImageSubcategory

/-- Every native-type category generated from a lambda theory belongs to the
actual NTT functor's essential image. -/
theorem nativeType_obj_mem_essentialImage
    (theory : Mettapedia.CategoryTheory.LambdaTheories.LambdaTheory) :
    Mettapedia.OSLF.PresheafNativeType.nativeTypeFunctor.essImage
      (Mettapedia.OSLF.PresheafNativeType.nativeTypeFunctor.obj theory) :=
  CategoryTheory.Functor.obj_mem_essImage
    Mettapedia.OSLF.PresheafNativeType.nativeTypeFunctor theory

/-- Reifying an OSLF construction is ordinary composition of functors. -/
def reifiedOSLF
    {Source : Type uC} {Native : Type uN} {Reified : Type uR}
    [CategoryTheory.Category.{vC} Source]
    [CategoryTheory.Category.{vN} Native]
    [CategoryTheory.Category.{vR} Reified]
    (oslf : CategoryTheory.Functor Source Native)
    (reify : CategoryTheory.Functor Native Reified) :
    CategoryTheory.Functor Source Reified :=
  CategoryTheory.Functor.comp oslf reify

/-- Every reified OSLF object lies in the essential image of native-theory
reification.  No converse is claimed without an explicit reification
completeness theorem. -/
theorem reifiedOSLF_obj_mem_essentialImage
    {Source : Type uC} {Native : Type uN} {Reified : Type uR}
    [CategoryTheory.Category.{vC} Source]
    [CategoryTheory.Category.{vN} Native]
    [CategoryTheory.Category.{vR} Reified]
    (oslf : CategoryTheory.Functor Source Native)
    (reify : CategoryTheory.Functor Native Reified) (source : Source) :
    reify.essImage ((reifiedOSLF oslf reify).obj source) := by
  exact CategoryTheory.Functor.obj_mem_essImage reify (oslf.obj source)

/-- A natural transformation is the correct object for comparing two OSLF
constructions with the same source and target categories. -/
abbrev OSLFComparison
    {Source : Type uC} {Native : Type uN}
    [CategoryTheory.Category.{vC} Source]
    [CategoryTheory.Category.{vN} Native]
    (first second : CategoryTheory.Functor Source Native) :=
  first ⟶ second

/-! ## Proof-bearing effectiveness requirements for native kernels

OSLF generates semantics for every GSLT.  Execution requires additional
guest-owned structure.  The following interfaces state algorithms together
with exactness laws; they are not capability labels and confer no authority
by themselves.
-/

namespace EffectiveStructure

/-- An exact decision procedure for the one-step judgment. -/
structure StepDecision (theory : GSLT.{uTerm}) where
  decideStep : theory.Term → theory.Term → Bool
  correct : ∀ source target,
    decideStep source target = true ↔ theory.Step source target

/-- An exact decision procedure for authored structural equations. -/
structure EquationDecision (theory : GSLT.{uTerm}) where
  decideEquiv : theory.Term → theory.Term → Bool
  correct : ∀ left right,
    decideEquiv left right = true ↔ theory.Equiv left right

/-- A finite extensional enumeration of all one-step successors.  It does not
by itself retain multiple proof occurrences with equal endpoints. -/
structure SuccessorEnumeration (theory : GSLT.{uTerm}) where
  successors : theory.Term → List theory.Term
  mem_iff : ∀ source target,
    target ∈ successors source ↔ theory.Step source target

/-- A finite enumeration of one representative of every reachable equation
class.  Unlike `SuccessorEnumeration`, this interface remains realizable when
one semantic successor class has infinitely many authored representatives.
Every listed representative is a genuine step, and every genuine step is
covered up to the theory's own equation relation. -/
structure SuccessorClassEnumeration (theory : GSLT.{uTerm}) where
  successors : theory.Term → List theory.Term
  sound : ∀ source target,
    target ∈ successors source → theory.Step source target
  complete : ∀ source target,
    theory.Step source target →
      ∃ representative ∈ successors source,
        theory.Equiv target representative

/-- A finite extensional enumeration of all one-step predecessors. -/
structure PredecessorEnumeration (theory : GSLT.{uTerm}) where
  predecessors : theory.Term → List theory.Term
  mem_iff : ∀ source target,
    source ∈ predecessors target ↔ theory.Step source target

/-- A canonicalizer whose equality test is sound and complete for the
authored equation relation. -/
structure CanonicalEquationNormalizer (theory : GSLT.{uTerm}) where
  normalize : theory.Term → theory.Term
  sound : ∀ term, theory.Equiv term (normalize term)
  complete : ∀ left right,
    theory.Equiv left right ↔ normalize left = normalize right

/-- The finite endpoint-level runtime needed to execute the quotient
transition system without choosing quotient representatives inside the
kernel.  It deliberately says nothing about derivation evidence: languages
whose consumers distinguish proofs additionally require an exact
proof-relevant realization. -/
structure QuotientEndpointRuntime (theory : GSLT.{uTerm}) where
  equationNormalizer : CanonicalEquationNormalizer theory
  successorClasses : SuccessorClassEnumeration theory

/-- An executable normalizer for operational reduction. -/
structure ReductionNormalizer (theory : GSLT.{uTerm}) where
  normalize : theory.Term → theory.Term
  reduces : ∀ term, theory.MultiStep term (normalize term)
  normal : ∀ term, theory.IsNormalForm (normalize term)
  unique : ∀ {term result}, theory.MultiStep term result →
    theory.IsNormalForm result → theory.Equiv result (normalize term)

/-- Closure laws required before a kernel may construct steps under the
guest's own contexts. -/
structure ContextualClosure (theory : GSLT.{uTerm})
    (Context : Type*) (plug : Context → theory.Term → theory.Term) where
  mapEquiv : ∀ context {left right}, theory.Equiv left right →
    theory.Equiv (plug context left) (plug context right)
  mapStep : ∀ context {source target}, theory.Step source target →
    theory.Step (plug context source) (plug context target)

/-- Closure laws required before a kernel may construct guest judgments after
substitution. -/
structure SubstitutionClosure (theory : GSLT.{uTerm})
    (Substitution : Type*)
    (applySubstitution : Substitution → theory.Term → theory.Term) where
  mapEquiv : ∀ substitution {left right}, theory.Equiv left right →
    theory.Equiv (applySubstitution substitution left)
      (applySubstitution substitution right)
  mapStep : ∀ substitution {source target}, theory.Step source target →
    theory.Step (applySubstitution substitution source)
      (applySubstitution substitution target)

namespace SuccessorEnumeration

/-- Exact finite successor enumeration yields a direct step decision whenever
term equality is decidable. -/
def toStepDecision {theory : GSLT.{uTerm}}
    (enumeration : SuccessorEnumeration theory)
    [DecidableEq theory.Term] : StepDecision theory where
  decideStep source target := decide (target ∈ enumeration.successors source)
  correct := by
    intro source target
    simp [enumeration.mem_iff]

end SuccessorEnumeration

namespace SuccessorClassEnumeration

/-- Exact successor-class enumeration transports across a structural GSLT
isomorphism.  This is the executable counterpart of changing syntax without
changing either static equations or operational behavior. -/
def transport {source target : GSLT.{uTerm}}
    (isomorphism : GSLT.StructuralIsomorphism source target)
    (enumeration : SuccessorClassEnumeration target) :
    SuccessorClassEnumeration source where
  successors sourceTerm :=
    (enumeration.successors (isomorphism.termEquiv sourceTerm)).map
      isomorphism.termEquiv.symm
  sound := by
    intro sourceTerm targetTerm member
    obtain ⟨representative, representativeMember, rfl⟩ :=
      List.mem_map.mp member
    apply (isomorphism.step_iff _ _).mp
    simpa using enumeration.sound
      (isomorphism.termEquiv sourceTerm) representative representativeMember
  complete := by
    intro sourceTerm targetTerm step
    have mappedStep := (isomorphism.step_iff sourceTerm targetTerm).mpr step
    obtain ⟨representative, representativeMember, equivalent⟩ :=
      enumeration.complete _ _ mappedStep
    refine ⟨isomorphism.termEquiv.symm representative, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨representative, representativeMember, rfl⟩
    · apply (isomorphism.equiv_iff _ _).mp
      simpa using equivalent

/-- The finite runtime list, projected to semantic equation classes.  The
input remains an authored representative so a kernel can compute it without
choosing a representative from a quotient. -/
def quotientSuccessorsAt {theory : GSLT.{uTerm}}
    (enumeration : SuccessorClassEnumeration theory)
    (source : theory.Term) : List (SemanticTerm theory) :=
  (enumeration.successors source).map
    (Quotient.mk theory.equations)

/-- Representative soundness and class coverage are exactly an all-input
successor enumeration for the quotient semantics. -/
theorem mem_quotientSuccessorsAt_iff_semanticStep
    {theory : GSLT.{uTerm}}
    (enumeration : SuccessorClassEnumeration theory)
    (source target : theory.Term) :
    Quotient.mk theory.equations target ∈
        enumeration.quotientSuccessorsAt source ↔
      SemanticStep theory
        (Quotient.mk theory.equations source)
        (Quotient.mk theory.equations target) := by
  constructor
  · intro member
    obtain ⟨representative, representativeMember, classEquality⟩ :=
      List.mem_map.mp member
    have step := semanticStep_mk
      (enumeration.sound source representative representativeMember)
    rw [classEquality] at step
    exact step
  · intro step
    have authoredStep :=
      (semanticStep_mk_iff_step theory source target).mp step
    obtain ⟨representative, representativeMember, equivalent⟩ :=
      enumeration.complete source target authoredStep
    apply List.mem_map.mpr
    exact ⟨representative, representativeMember,
      (Quotient.sound equivalent).symm⟩

end SuccessorClassEnumeration

namespace CanonicalEquationNormalizer

/-- Exact equation normalization transports across a structural GSLT
isomorphism.  The transported algorithm normalizes in the target
representation and maps the canonical result back. -/
def transport {source target : GSLT.{uTerm}}
    (isomorphism : GSLT.StructuralIsomorphism source target)
    (normalizer : CanonicalEquationNormalizer target) :
    CanonicalEquationNormalizer source where
  normalize term :=
    isomorphism.termEquiv.symm
      (normalizer.normalize (isomorphism.termEquiv term))
  sound := by
    intro term
    apply (isomorphism.equiv_iff _ _).mp
    simpa using normalizer.sound (isomorphism.termEquiv term)
  complete := by
    intro left right
    constructor
    · intro equivalent
      have mappedEquivalent := (isomorphism.equiv_iff left right).mpr equivalent
      exact congrArg isomorphism.termEquiv.symm
        ((normalizer.complete _ _).mp mappedEquivalent)
    · intro equality
      apply (isomorphism.equiv_iff left right).mp
      apply (normalizer.complete _ _).mpr
      exact isomorphism.termEquiv.symm.injective equality

/-- A canonical equation normalizer yields exact equation decision whenever
normal-form equality is decidable. -/
def toEquationDecision {theory : GSLT.{uTerm}}
    (normalizer : CanonicalEquationNormalizer theory)
    [DecidableEq theory.Term] : EquationDecision theory where
  decideEquiv left right := decide (normalizer.normalize left = normalizer.normalize right)
  correct := by
    intro left right
    simp [normalizer.complete]

end CanonicalEquationNormalizer

namespace QuotientEndpointRuntime

/-- Run the successor-class enumerator only after selecting the proved
canonical representative of the source class. -/
def normalizedSuccessorClassesAt {theory : GSLT.{uTerm}}
    (runtime : QuotientEndpointRuntime theory)
    (source : theory.Term) : List (SemanticTerm theory) :=
  runtime.successorClasses.quotientSuccessorsAt
    (runtime.equationNormalizer.normalize source)

/-- Normalizing before enumeration neither loses nor invents a semantic
edge.  This is the all-input contract an endpoint-level generated runtime
must preserve and reflect. -/
theorem mem_normalizedSuccessorClassesAt_iff_semanticStep
    {theory : GSLT.{uTerm}}
    (runtime : QuotientEndpointRuntime theory)
    (source target : theory.Term) :
    Quotient.mk theory.equations target ∈
        runtime.normalizedSuccessorClassesAt source ↔
      SemanticStep theory
        (Quotient.mk theory.equations source)
        (Quotient.mk theory.equations target) := by
  rw [normalizedSuccessorClassesAt,
    runtime.successorClasses.mem_quotientSuccessorsAt_iff_semanticStep]
  rw [← Quotient.sound (runtime.equationNormalizer.sound source)]

/-- Endpoint runtimes transport across exact structural isomorphisms of
GSLTs. -/
def transport {source target : GSLT.{uTerm}}
    (isomorphism : GSLT.StructuralIsomorphism source target)
    (runtime : QuotientEndpointRuntime target) :
    QuotientEndpointRuntime source where
  equationNormalizer := runtime.equationNormalizer.transport isomorphism
  successorClasses := runtime.successorClasses.transport isomorphism

end QuotientEndpointRuntime

#print axioms SuccessorClassEnumeration.transport
#print axioms SuccessorClassEnumeration.mem_quotientSuccessorsAt_iff_semanticStep
#print axioms CanonicalEquationNormalizer.transport
#print axioms QuotientEndpointRuntime.mem_normalizedSuccessorClassesAt_iff_semanticStep
#print axioms QuotientEndpointRuntime.transport

/-- Exact endpoint semantics and proof-relevant semantics are separate
requirements.  A proof-relevant native implementation must be compared by an
`ExactTranslation`, not merely by equality of proposition-valued steps. -/
abbrev ProofRelevantRequirement :=
  Mettapedia.GSLT.ProofRelevant.ExactTranslation

end EffectiveStructure

/-! ## Positive and negative controls -/

namespace Canary

@[reducible] def discreteUnit : GSLT :=
  GSLT.stepFree (Unit)

@[reducible] def outgoingExtra : GSLT where
  Term := Bool
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := fun source target => source = false ∧ target = true
  rewrites_resp_left := by
    intro source source' target sourceEq step
    subst source'
    exact ⟨target, step, rfl⟩
  rewrites_resp_right := by
    intro source target target' step targetEq
    subst target'
    exact step

/-- A forward-only map can ignore an invented outgoing target edge. -/
def forwardToOutgoingExtra :
    OperationalTranslation discreteUnit outgoingExtra where
  mapTerm := fun _ => false
  mapEquiv := by
    intro left right equal
    cases left
    cases right
    rfl
  mapStep := by
    intro source target impossible
    exact impossible.elim

/-- Forward preservation alone does not make diamond commute with pullback. -/
theorem forward_only_does_not_preserve_diamond :
    Set.preimage forwardToOutgoingExtra.mapTerm
        (Set.ofPred (gsltDiamond outgoingExtra (· ∈ Set.singleton true))) ≠
      Set.ofPred (gsltDiamond discreteUnit
        (· ∈ Set.preimage forwardToOutgoingExtra.mapTerm (Set.singleton true))) := by
  intro equalSets
  have observed :
      () ∈ Set.preimage forwardToOutgoingExtra.mapTerm
        (Set.ofPred (gsltDiamond outgoingExtra (· ∈ Set.singleton true))) := by
    change gsltDiamond outgoingExtra (· ∈ Set.singleton true) false
    apply (gsltDiamond_spec outgoingExtra (· ∈ Set.singleton true) false).mpr
    exact ⟨true, ⟨rfl, rfl⟩, Set.mem_singleton true⟩
  rw [equalSets] at observed
  change gsltDiamond discreteUnit
    (· ∈ Set.preimage forwardToOutgoingExtra.mapTerm (Set.singleton true)) () at observed
  obtain ⟨target, impossible, _⟩ :=
    (gsltDiamond_spec discreteUnit _ ()).mp observed
  exact impossible.elim

@[reducible] def incomingExtra : GSLT where
  Term := Bool
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := fun source target => source = true ∧ target = false
  rewrites_resp_left := by
    intro source source' target sourceEq step
    subst source'
    exact ⟨target, step, rfl⟩
  rewrites_resp_right := by
    intro source target target' step targetEq
    subst target'
    exact step

/-- Outgoing coverage alone can still miss an incoming target edge. -/
def coveredToIncomingExtra :
    CoveredTranslation discreteUnit incomingExtra where
  mapTerm := fun _ => false
  mapEquiv := by
    intro left right equal
    cases left
    cases right
    rfl
  cover :=
    { mapStep := by
        intro source target impossible
        exact impossible.elim
      liftStep := by
        intro source target step
        exact (Bool.false_ne_true step.1).elim }

/-- Outgoing coverage is insufficient for exact box transport. -/
theorem outgoing_coverage_does_not_preserve_box :
    Set.preimage coveredToIncomingExtra.mapTerm
        (Set.ofPred (gsltBox incomingExtra (· ∈ Set.singleton false))) ≠
      Set.ofPred (gsltBox discreteUnit
        (· ∈ Set.preimage coveredToIncomingExtra.mapTerm (Set.singleton false))) := by
  intro equalSets
  have sourceBox :
      () ∈ Set.ofPred (gsltBox discreteUnit
        (· ∈ Set.preimage coveredToIncomingExtra.mapTerm (Set.singleton false))) := by
    apply (gsltBox_spec discreteUnit _ ()).mpr
    intro source impossible
    exact impossible.elim
  rw [← equalSets] at sourceBox
  change gsltBox incomingExtra (· ∈ Set.singleton false) false at sourceBox
  have trueIsFalse :=
    (gsltBox_spec incomingExtra (· ∈ Set.singleton false) false).mp sourceBox
      true ⟨rfl, rfl⟩
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp trueIsFalse).symm

/-- There is no incoming-complete extension of the same covered map. -/
theorem no_modal_extension_of_incoming_gap :
    ¬ ∃ translation : ModalTranslation discreteUnit incomingExtra,
      translation.mapTerm = coveredToIncomingExtra.mapTerm := by
  rintro ⟨translation, sameMap⟩
  have mappedUnit : translation.mapTerm () = false := by
    exact congrFun sameMap ()
  have targetStep : incomingExtra.Step true (translation.mapTerm ()) := by
    change true = true ∧ translation.mapTerm () = false
    exact ⟨rfl, mappedUnit⟩
  obtain ⟨sourcePredecessor, impossible, _⟩ :=
    translation.liftIncoming targetStep
  exact impossible.elim

@[reducible] def completeNat : GSLT where
  Term := Nat
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := fun _ _ => True
  rewrites_resp_left := by
    intro source source' target sourceEq _
    subst source'
    exact ⟨target, trivial, rfl⟩
  rewrites_resp_right := by
    intros
    trivial

/-- The complete relation on naturals has an exact direct step decision. -/
def completeNatStepDecision : EffectiveStructure.StepDecision completeNat where
  decideStep _ _ := true
  correct := by
    intros
    simp [GSLT.Step]

/-- No finite list can enumerate all successors of one state in the complete
relation on naturals. -/
theorem completeNat_has_no_finite_successor_enumeration :
    ¬ Nonempty (EffectiveStructure.SuccessorEnumeration completeNat) := by
  rintro ⟨enumeration⟩
  let bound := (enumeration.successors 0).foldr max 0
  have member : bound + 1 ∈ enumeration.successors 0 :=
    (enumeration.mem_iff 0 (bound + 1)).mpr trivial
  have impossible : bound + 1 ≤ bound :=
    List.le_max_of_le' 0 member (le_refl (bound + 1))
  exact (Nat.not_succ_le_self bound) impossible

/-- Direct decision and finite relational search are genuinely distinct
kernel requirements. -/
theorem direct_decision_does_not_imply_finite_search :
    Nonempty (EffectiveStructure.StepDecision completeNat) ∧
      ¬ Nonempty (EffectiveStructure.SuccessorEnumeration completeNat) :=
  ⟨⟨completeNatStepDecision⟩, completeNat_has_no_finite_successor_enumeration⟩

end Canary

#print axioms CoveredTranslation.preimage_diamond
#print axioms OperationalTranslation.diamondCommutation_iff_covered
#print axioms ModalTranslation.preimage_box
#print axioms CoveredTranslation.boxCommutation_iff_incomingCovered
#print axioms OperationalTranslation.modalCommutation_iff_hasModalExtension
#print axioms oslfModalFunctor
#print axioms oslfModalObject_agrees_gsltOSLF
#print axioms nativeType_obj_mem_essentialImage
#print axioms reifiedOSLF_obj_mem_essentialImage
#print axioms EffectiveStructure.SuccessorClassEnumeration.mem_quotientSuccessorsAt_iff_semanticStep
#print axioms Canary.forward_only_does_not_preserve_diamond
#print axioms Canary.outgoing_coverage_does_not_preserve_box
#print axioms Canary.completeNat_has_no_finite_successor_enumeration

end Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
