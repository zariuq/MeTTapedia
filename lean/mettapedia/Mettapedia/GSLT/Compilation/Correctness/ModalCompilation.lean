module

public import Mettapedia.GSLT.Core.ModalPredicateLimit
public import Mettapedia.GSLT.Logic.SaturatedRelativeBisimilarity
public import Mettapedia.GSLT.Compilation.Correctness.JointObservations
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCoverage
public import Mettapedia.GSLT.Compilation.Correctness.DependentOperational
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction
public import Mettapedia.GSLT.Compilation.Correctness.ScopedObservations

/-!
# Native observations of compiled languages

A correspondence on the primitive graph induces an isomorphism of
the generated predicate theories. This comparison applies separately
to every member of an arbitrary filtered family. Maps between families
act contravariantly on predicates if they lift the two orientations of
a step. This additional condition belongs only to the maps whose exact
action on *both* modalities is asserted.

An admissible context may be applied before execution or after each
step. The two equivalences transport separately along the operational
isomorphism. Recurrence along an arbitrary interpretation needs only
outgoing coverage up to equations for the readback of a run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
  (ModalTranslation ModallyCoveredTheory ModalPredicateTheory oslfModalObject)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndexedOperational IndexedOperational.OperationalColimits

namespace ModalCompilation

universe u

variable {A : Type u} {S T : A → OperationalTheory} (equiv : ∀ a, S a ≅ T a)

abbrev types (D : A → OperationalTheory) (a : A) : ModallyCoveredTheory :=
  ⟨(D a).theory⟩

abbrev Language (D : A → OperationalTheory) := InducedCategory ModallyCoveredTheory (types D)

abbrev program := AuthoredStages.Comparison.target (S := types S) (T := types T)
  (fun a => OperationalTheory.modalIso (equiv a))

/-- The arrow in the compiled system is the very same interpretation
transported along the two pointwise computation correspondences. -/
def comparison : inducedFunctor (types S) ≅ program equiv :=
  AuthoredStages.Comparison.natural (S := types S) (T := types T)
    (fun a => OperationalTheory.modalIso (equiv a))

noncomputable section

def faithful : (IndDiagram.lift (program equiv)).FullyFaithful :=
  IndDiagram.liftFullyFaithful ((fullyFaithfulInducedFunctor (types S)).ofIso (comparison equiv))

/-- Every morphism of growing languages with both local lifts acts
on the generated predicates. The action commutes with compilation. -/
def natural :
    (IndDiagram.lift (program equiv)).op ⋙ nativePredicates ≅
      (IndDiagram.lift (inducedFunctor (types S))).op ⋙ nativePredicates :=
  Functor.isoWhiskerRight (NatIso.op (IndDiagram.liftFunctor.mapIso (comparison equiv))) nativePredicates

abbrev family (X : IndDiagram (Language S)) := mapDiagram (program equiv) X

abbrev system (X : IndDiagram (Language S)) := underlying (family equiv X).F

def limit (X : IndDiagram (Language S)) : IsLimit (predicates (family equiv X).F) :=
  predicatesIsLimit _

variable {X Y : IndDiagram (Language S)}

def action (f : X.value ⟶ Y.value) :
    ModalTranslation (theory (system equiv X)) (theory (system equiv Y)) :=
  IndDiagram.descend (𝟭 _) (modalRealization (family equiv X))
    (modalRealization (family equiv Y)) (mapHom (program equiv) f)

theorem action_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a)
    (x : ((program equiv).obj (X.F.obj i)).theory.Term) :
    (action equiv f).mapTerm (inject (system equiv X) i x) =
      inject (system equiv Y) j (((program equiv).map a).mapTerm x) :=
  congrArg (fun g : (program equiv).obj (X.F.obj i) ⟶ (modalCocone (family equiv Y).F).pt =>
    g.mapTerm x) (IndDiagram.ι_descend (𝟭 _) (modalRealization (family equiv X))
      (modalRealization (family equiv Y)) (h.map (program equiv)))

/-- The observable predicate of an endpoint can be computed at
any representative of the ind-morphism. -/
theorem modal_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a)
    (x : ((program equiv).obj (X.F.obj i)).theory.Term)
    (P : EquationPredicate (theory (system equiv Y))) :
    let U := theory (system equiv X)
    let V := theory (system equiv Y)
    let Q := (action equiv f).toOperational.equationMap.pullback P
    let u := inject (system equiv X) i x
    let v := inject (system equiv Y) j (((program equiv).map a).mapTerm x)
    (semanticDiamond U Q u ↔ semanticDiamond V P v) ∧
    (semanticBox U Q u ↔ semanticBox V P v) ∧
    (allNext Q u ↔ allNext P v) ∧
    (mustReach Q u ↔ mustReach P v) := by
  dsimp only
  rw [←action_at equiv h]
  let m := (action equiv f).toCoveredTranslation
  exact ⟨m.semanticDiamond_iff P _, box_of_incoming (action equiv f) P _,
    m.allNext_iff P _,m.mustReach_iff P _⟩

/-- The transformation of every primitive step is a separate issue
from which stage maps happen to lift the two sorts of neighborhoods.
Every isomorphism of operational presentations induces a modal
isomorphism on the realized languages, even for merely forward graphs. -/
def generated {C : Type u} [Category.{0} C] {F G : C ⥤ OperationalTheory}
    (c : F ≅ G) (X : Ind C) :
    oslfModalObject ((IndDiagram.lift G ⋙ steps).obj X).theory ≅
      oslfModalObject ((IndDiagram.lift F ⋙ steps).obj X).theory :=
  OperationalTheory.predicates ((Functor.isoWhiskerRight (IndDiagram.liftFunctor.mapIso c) steps).app X)

end
section Contexts

open Mettapedia.GSLT.MinimalEnablingContext Mettapedia.GSLT.AdmissibleContextCongruence

universe c r a
variable {X Y : OperationalTheory.{u}} (e : X ≅ Y)

/-- An operational isomorphism transports the action of an entire
context, even under binders. Rule indices and the observer's choice
of contexts are retained. -/
def contexts (R : ContextualRules.{c, r} X.theory) : ContextualRules Y.theory where
  Context := R.Context
  identity := R.identity
  compose := R.compose
  plug C y := e.hom.mapTerm (R.plug C (e.inv.mapTerm y))
  plug_identity y := by
    have same := e.hom.mapEquiv (R.plug_identity (e.inv.mapTerm y))
    erw [OperationalTheory.inverse e.symm] at same
    exact same
  plug_compose C D y := by
    rw [OperationalTheory.inverse e]
    exact e.hom.mapEquiv (R.plug_compose C D _)
  plug_resp C := fun {_ _} h => e.hom.mapEquiv (R.plug_resp C (e.inv.mapEquiv h))
  Rule := R.Rule
  fires i x y := R.fires i (e.inv.mapTerm x) (e.inv.mapTerm y)
  fires_resp_left := by
    intro i x y t eq fire
    obtain ⟨z, next, same⟩ := R.fires_resp_left (e.inv.mapEquiv eq) fire
    refine ⟨e.hom.mapTerm z, ?_, ?_⟩
    · rwa [OperationalTheory.inverse e]
    · have h := e.hom.mapEquiv same
      erw [OperationalTheory.inverse e.symm] at h
      exact h
  fires_resp_right fire eq := R.fires_resp_right fire (e.inv.mapEquiv eq)
  fires_step fire := by
    have h := e.hom.mapStep (R.fires_step fire)
    erw [OperationalTheory.inverse e.symm, OperationalTheory.inverse e.symm] at h
    exact h

variable {R : ContextualRules.{c, r} X.theory} (A : AdmissibleClass R)
    (V : ContextualRules.Observations.{a} X.theory)

def admissible : AdmissibleClass (contexts e R) where
  Admissible := A.Admissible
  identity_mem := A.identity_mem
  compose_mem := A.compose_mem

def observations : ContextualRules.Observations Y.theory where
  Atom := V.Atom
  observes j y := V.observes j (e.inv.mapTerm y)
  observes_resp j := fun {_ _} h => V.observes_resp j (e.inv.mapEquiv h)

/-- The observer supplies an admissible context before execution. -/
theorem contextual_iff (x y : Y.theory.Term) :
    (admissible e A).ContextualEquiv (observations e V) x y ↔
      A.ContextualEquiv V (e.inv.mapTerm x) (e.inv.mapTerm y) := by
  let values : V.Atom → EquationPredicate X.theory :=
    fun j => ⟨V.observes j, fun {_ _} h => V.observes_resp j h⟩
  have point (p q : X.theory.Term) :
      ReductionBisimilar (observations e V) (e.hom.mapTerm p) (e.hom.mapTerm q) ↔
        ReductionBisimilar V p q := by
    have h := (OperationalTheory.modal e.symm).toCoveredTranslation.observed_iff values
      (e.hom.mapTerm p) (e.hom.mapTerm q)
    change ReductionBisimilar V (e.inv.mapTerm (e.hom.mapTerm p)) (e.inv.mapTerm (e.hom.mapTerm q))
      ↔ ReductionBisimilar (observations e V) (e.hom.mapTerm p) (e.hom.mapTerm q) at h
    rw [OperationalTheory.inverse e, OperationalTheory.inverse e] at h
    exact h.symm
  exact ⟨fun h C ok => (point _ _).mp (h ok), fun h C ok => (point _ _).mpr (h ok)⟩

/-- If every source test has an image test and every outgoing move can
be lifted up to equations, the receiver’s saturated equivalence pulls back. -/
theorem reflect_saturated {S T : GSLT.{u}}
    {R₁ : ContextualRules.{c, r} S} {R₂ : ContextualRules.{c, r} T}
    (f : SemanticCoveredTranslation S T) (A : AdmissibleClass R₁) (B : AdmissibleClass R₂)
    (U : ContextualRules.Observations.{a} S) (V : ContextualRules.Observations.{a} T)
    (atoms : ∀ i, ∃ j, ∀ x, U.observes i x ↔ V.observes j (f.mapTerm x))
    (images : ∀ c, A.Admissible c → ∃ d, B.Admissible d ∧
      ∀ x, T.Equiv (R₂.plug d (f.mapTerm x)) (f.mapTerm (R₁.plug c x)))
    {x y : S.Term} (h : B.RelEquiv V (f.mapTerm x) (f.mapTerm y)) : A.RelEquiv U x y := by
  let rel := fun p q => B.RelEquiv V (f.mapTerm p) (f.mapTerm q)
  obtain ⟨⟨forth, back⟩, labels⟩ := B.isReductionBisimulation_relEquiv V
  refine A.relEquiv_of_isReductionBisimulation U (relation := rel) ⟨⟨?_, ?_⟩, ?_⟩ ?_ h
  · intro p q related z edge
    obtain ⟨t, step, paired⟩ := forth related (f.mapStep edge)
    obtain ⟨t', lifted, eq⟩ := f.liftStep step
    exact ⟨t', lifted, B.relEquiv_of_equiv_of_equiv V (T.equations.iseqv.refl _)
      (T.equations.iseqv.symm eq) paired⟩
  · intro p q related z edge
    obtain ⟨t, step, paired⟩ := back related (f.mapStep edge)
    obtain ⟨t', lifted, eq⟩ := f.liftStep step
    exact ⟨t', lifted, B.relEquiv_of_equiv_of_equiv V (T.equations.iseqv.symm eq)
      (T.equations.iseqv.refl _) paired⟩
  · intro p q related i
    obtain ⟨j, same⟩ := atoms i
    exact (same p).trans ((labels related j).trans (same q).symm)
  · intro c p q adm related
    obtain ⟨d, allowed, plug⟩ := images c adm
    exact B.relEquiv_of_equiv_of_equiv V (plug p) (plug q)
      (B.relEquiv_closedUnder V allowed related)

/-- Here the observer may supply another context after each step.
The same isomorphism handles the two different tests. -/
theorem saturated_iff (x y : Y.theory.Term) :
    (admissible e A).RelEquiv (observations e V) x y ↔
      A.RelEquiv V (e.inv.mapTerm x) (e.inv.mapTerm y) := by
  constructor
  · intro h
    apply reflect_saturated
      (SemanticCoveredTranslation.ofCoveredTranslation (OperationalTheory.modal e).toCoveredTranslation)
      A (admissible e A) V (observations e V)
    · intro i
      refine ⟨i, fun p => ?_⟩
      change V.observes i p ↔ V.observes i (e.inv.mapTerm (e.hom.mapTerm p))
      rw [OperationalTheory.inverse e]
    · intro c adm
      refine ⟨c, adm, fun p => ?_⟩
      change Y.theory.Equiv (e.hom.mapTerm (R.plug c (e.inv.mapTerm (e.hom.mapTerm p))))
        (e.hom.mapTerm (R.plug c p))
      rw [OperationalTheory.inverse e]
      exact Y.theory.equations.iseqv.refl _
    · change (admissible e A).RelEquiv (observations e V)
        (e.hom.mapTerm (e.inv.mapTerm x)) (e.hom.mapTerm (e.inv.mapTerm y))
      erw [OperationalTheory.inverse e.symm, OperationalTheory.inverse e.symm]
      exact h
  · intro h
    refine reflect_saturated
      (SemanticCoveredTranslation.ofCoveredTranslation (OperationalTheory.modal e.symm).toCoveredTranslation)
      (admissible e A) A (observations e V) V (fun i => ⟨i, fun _ => Iff.rfl⟩) ?_ h
    intro c adm
    refine ⟨c, adm, fun p => ?_⟩
    change X.theory.Equiv (R.plug c (e.inv.mapTerm p))
      (e.inv.mapTerm (e.hom.mapTerm (R.plug c (e.inv.mapTerm p))))
    rw [OperationalTheory.inverse e]
    exact X.theory.equations.iseqv.refl _

#print axioms contextual_iff
#print axioms saturated_iff
#print axioms reflect_saturated

end Contexts

end ModalCompilation

/-- The same generated predicate theory for the actual parser and the
library of contextual instructions it issues. -/
noncomputable def AuthoredStages.predicates (X : Ind AuthoredStages.Language) :=
  ModalCompilation.generated AuthoredStages.comparison X

/-- At fixed arity, dependent judgments use their verified programs of
formation, conversion and proof search to generate the same modal tests. -/
noncomputable def DependentJudgments.Public.predicates {n : Nat}
    (X : Ind (DependentJudgments.Public.View n)) :=
  ModalCompilation.generated (DependentJudgments.Public.natural n) X

def JudgmentReduction.predicates (r : JudgmentReduction) :=
  OperationalTheory.predicates r.comparison

def JointDerivation.Reading.predicates {C J I L : Type} {G : JointDerivation.System C J I L} {γ : C}
    (r : JointDerivation.Reading G γ) (select : Nat → Bool) :=
  OperationalTheory.predicates (r.comparison select)

noncomputable def AuthoredStages.naturalPredicates :=
  ModalCompilation.natural (S := AuthoredStages.operational)
    (T := fun A => ⟨A.execution⟩) AuthoredStages.Stage.comparison

noncomputable def ScopedObservations.naturalPredicates :=
  ModalCompilation.natural (S := fun A : IndExecution.Language => ⟨A.stage.source⟩)
    (T := fun A => ⟨ScopedObservations.steps A⟩) (fun A => (ScopedObservations.observation A).iso)

noncomputable def JointDerivation.naturalPredicates {C J I L : Type} {G : JointDerivation.System C J I L}
    (R : ∀ γ, JointDerivation.Reading G γ) (select : C → Nat → Bool) :=
  ModalCompilation.natural (S := fun γ => ⟨G.source γ⟩)
    (T := fun γ => ⟨(R γ).execution (select γ)⟩) (fun γ => (R γ).comparison (select γ))

namespace AuthoredStages

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.OSLF.NativeTypes.Semantics.ModalFormula
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary (fixedPointsPositive)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-- The compiler and its source have the same fixed-point logic.
No local coverage hypothesis is imposed on the maps in the diagram.
The isomorphism compares the two realizations of the whole diagram. -/
theorem fixed_points (X : Ind Language) {n : ℕ} (φ : Formula Traversal n)
    (pos : fixedPointsPositive φ = true)
    (ρ : Env ((compileInd ⋙ steps).obj X).theory.Term n)
    (x : ((IndDiagram.lift source ⋙ steps).obj X).theory.Term) :
    let iso := (Functor.isoWhiskerRight comparisonInd steps).app X
    satisfies (transitionSystem (gsltSpan ((compileInd ⋙ steps).obj X).theory))
      ρ φ (iso.hom.mapTerm x) ↔
    satisfies (transitionSystem (gsltSpan ((IndDiagram.lift source ⋙ steps).obj X).theory))
      (pullEnvironment iso.hom.mapTerm ρ) φ x := by
  let iso := (Functor.isoWhiskerRight comparisonInd steps).app X
  exact modal_satisfaction (OperationalTheory.modal iso) φ pos ρ x

/-- Under eventual outgoing coverage, an accepting path at the receiver
can be read back as one sequence of emitted proofs, with a choice of
receiving stage at each step. The valuation respects declared equations. -/
theorem recurrent_replay_iff {X Y : IndDiagram Language} {f : X.value ⟶ Y.value}
    (lift : Lifts f) (i : X.I) (x : Pattern) (P : EquationPredicate (theory (system Y))) :
    let m := transport program f
    satisfies (transitionSystem (gsltSpan (theory (system Y)))) (fun _ => Set.ofPred P.val)
        (Formula.buchi .future) (m.mapTerm (atStage X i x)) ↔
      ∃ run : Execution (system X) (fun j => programProofs.steps (X.F.obj j)),
        run.state 0 = ⟨i, x⟩ ∧
        ∀ n, ∃ k ≥ n, P (m.mapTerm (project (system X) (run.state k))) := by
  let m := transport program f
  refine ((programProofs.covered lift).recurrence_iff P (atStage X i x)).trans ?_
  refine (satisfies_buchi_iff_path _ _ _ _).symm.trans ?_
  exact recurrent_execution_iff (system X) (fun j => programProofs.steps (X.F.obj j))
    (m.mapTerm ⁻¹' Set.ofPred P.val) ⟨i, x⟩

#print axioms fixed_points
#print axioms recurrent_replay_iff

end AuthoredStages

#print axioms AuthoredStages.predicates
#print axioms JointDerivation.naturalPredicates
#print axioms DependentJudgments.Public.predicates


#print axioms ModalCompilation.natural
#print axioms ModalCompilation.limit
#print axioms ModalCompilation.modal_at

end Mettapedia.GSLT.Compilation.Correctness
