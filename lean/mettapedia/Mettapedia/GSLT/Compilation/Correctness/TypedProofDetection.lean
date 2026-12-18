module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofComparison
public import Mettapedia.CategoryTheory.FiniteGenerators

/-!
# Detecting morphisms on the realized proof occurrences

For a finite table the original positions distinguish its maps,
including two occurrences with the same typed boundary. The positions
can therefore be used as generators of the functor of issued proofs.
This gives a faithful action on ind-objects, even when some later
stages merge proof positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

def generators : IndDiagram.FiniteGenerators events.events where
  size t := t.size
  element := named
  separate := by
    intro A B f g test
    apply (compare_iff f g).mp
    refine List.all_eq_true.mpr (fun i _ => decide_eq_true ?_)
    exact congrArg (fun p : B.family.Replay => p.val) (test i)

theorem proof_action_faithful :
    (IndDiagram.extend events.events (IndDiagram.canonical events.events)).Faithful :=
  generators.faithful

variable {X Y : IndDiagram Object}

theorem proof_images_iff (f g : X.value ⟶ Y.value) :
    f = g ↔ ∀ i (p : Fin (X.F.obj i).size),
      events.carry f (events.atStage X i (named _ p)) =
        events.carry g (events.atStage X i (named _ p)) :=
  generators.maps_iff f g

theorem carry_injective : Function.Injective (events.carry (X := X) (Y := Y)) := by
  intro f g same
  exact (proof_images_iff f g).mpr (fun i p => congrFun same _)

#print axioms proof_action_faithful
#print axioms proof_images_iff
#print axioms carry_injective

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table
