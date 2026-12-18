module

public import Mettapedia.GSLT.Compilation.Correctness.RealizedEvents
public import Mettapedia.GSLT.Core.CoveredObservations
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Observations of a realized judgment system

A predicate of stage terms gives a predicate of realized terms exactly
when it is invariant under transport and each proved equation declared
at a stage. The computation can then be observed on either side of the
comparison. Possibility, the right adjoint on predecessors, universal
successors and inevitability use different laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor (ModalTranslation)
open IndexedOperational
open IndexedOperational.OperationalColimits (inject inject_along term_from_stage Test StageTerm)

variable (X : IndDiagram JudgmentReduction)

def readback : ModalTranslation (output X) (ambient X) where
  mapTerm := id
  mapEquiv := (conversion_iff X _ _).mpr
  cover :=
    { mapStep := (move_iff X _ _).mpr
      liftStep := fun h => ⟨_,(move_iff X _ _).mp h,rfl⟩ }
  liftIncoming := fun h => ⟨_,(move_iff X _ _).mp h,rfl⟩

theorem observation_iff (t : Test) (x y : State X) :
    t.holds (ambient X) x y ↔ t.holds (output X) x y :=
  ⟨t.carry (traces X).toTranslation.toCovered.toOperational,t.carry (readback X).toOperational⟩

section Predicates

variable (P : ∀ i, (X.F.obj i).State → Prop)

structure Coherent : Prop where
  transport : ∀ {i j : X.I} (f : i ⟶ j) (x : (X.F.obj i).State),
    P i x ↔ P j ((X.F.map f).value x)
  equation : ∀ i x y, (X.F.obj i).selected (X.F.obj i).sourceProof (X.F.obj i).equations x y →
    (P i x ↔ P i y)

def descend (h : Coherent X P) : State X → Prop :=
  Quot.lift (fun t : StageTerm (computation X) => P t.1 t.2) (by
    rintro _ _ ⟨f,x⟩
    exact propext (h.transport f x))

theorem invariant (h : Coherent X P) : EquationInvariant (ambient X) (descend X P h) := by
  intro x y eq
  change converted X x y at eq
  induction eq with
  | rel x y p =>
    obtain ⟨i,a,b,rfl,rfl,yes⟩ :=
      (localize X equations (fun f => f.laws) x y).mp p
    exact h.equation i a b yes
  | refl _ => exact Iff.rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem descends_iff :
    (∃! Q : EquationPredicate (ambient X), ∀ i x, Q.val (inject (computation X) i x) ↔ P i x) ↔
      Coherent X P := by
  constructor
  · rintro ⟨Q,agree,_⟩
    constructor
    · intro i j f x
      exact (agree i x).symm.trans ((iff_of_eq
        (congrArg Q.val (inject_along (computation X) f x))).trans (agree j _))
    · intro i x y eq
      exact (agree i x).symm.trans
        ((Q.property (local_conversion X i (.rel x y eq))).trans (agree i y))
  · intro h
    refine ⟨⟨descend X P h,invariant X P h⟩,fun _ _ => Iff.rfl,?_⟩
    intro Q agree
    apply Subtype.ext
    funext x
    obtain ⟨i,t,rfl⟩ := term_from_stage (computation X) x
    exact propext (agree i t)

end Predicates

abbrev pull := (readback X).toOperational.equationMap.pullback

theorem observations (P : EquationPredicate (ambient X)) (x : State X) :
    (semanticDiamond (output X) (pull X P) x ↔ semanticDiamond (ambient X) P x) ∧
    (semanticBox (output X) (pull X P) x ↔ semanticBox (ambient X) P x) ∧
    (allNext (pull X P) x ↔ allNext P x) ∧
    (semanticReach (output X) (pull X P) x ↔ semanticReach (ambient X) P x) ∧
    (mustReach (pull X P) x ↔ mustReach P x) := by
  let f := (readback X).toCoveredTranslation
  exact ⟨f.semanticDiamond_iff P x, box_of_incoming (readback X) P x, f.allNext_iff P x,
    f.semanticReach_iff P x, f.mustReach_iff P x⟩

theorem behavior {Atom : Type} (V : Atom → EquationPredicate (ambient X)) (x y : State X) :
    (IndexedOperational.observed V).Bisimilar x y ↔
      (IndexedOperational.observed (fun a => pull X (V a))).Bisimilar x y :=
  (readback X).toCoveredTranslation.observed_iff V x y

#print axioms descends_iff
#print axioms observation_iff
#print axioms observations
#print axioms behavior

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization
