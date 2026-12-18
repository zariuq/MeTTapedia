module

public import Mettapedia.CategoryTheory.TransportedGenerators
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIdentification

/-!
# Detecting maps on unrestricted typed proofs

Equality as seen by all realized proof occurrences agrees before
and after replay. Such equality detects the full formal maps out
of a diagram precisely when each stage has finite image after some
further transport. Here even the individual free contexts can be
infinite. No finite encoding of them is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realizeIso TransportedGenerators)
open Fragments (FiniteImages)

noncomputable section

variable {X Y : IndDiagram Family}

def replays (X : IndDiagram Family) : original.Event X ≃ replay.Event X :=
  (realizeIso (canonical _) (canonical _) correspondence X).toEquiv

theorem replays_at (i : X.I) (p : (X.F.obj i).Original) :
    replays X (original.atStage X i p) =
      replay.atStage X i ((X.F.obj i).issued p) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_realize (canonical _) (canonical _)
    correspondence.hom X i) p

theorem replays_natural (f : X.value ⟶ Y.value) (p : original.Event X) :
    replays Y (original.carry f p) = replay.carry f (replays X p) :=
  ConcreteCategory.congr_hom
    (IndDiagram.realize_natural (canonical _) (canonical _) correspondence.hom f) p

theorem replay_equal_iff (f g : X.value ⟶ Y.value) :
    replay.carry f = replay.carry g ↔ original.carry f = original.carry g := by
  constructor
  · intro eq
    funext p
    apply (replays Y).injective
    rw [replays_natural,replays_natural,eq]
  · intro eq
    funext p
    obtain ⟨x,rfl⟩ := (replays X).surjective p
    rw [← replays_natural,← replays_natural,eq]

theorem declared_faithful : declared.Faithful where
  map_injective h := Arrow.ext (funext fun p => ConcreteCategory.congr_hom h p)

theorem recognizes (small : FiniteImages X) : TransportedGenerators declared X := by
  let _ := declared_faithful
  exact IndDiagram.transported_of_finite_images declared X small

theorem original_injective (small : FiniteImages X) :
    Function.Injective (original.carry (X := X) (Y := Y)) := by
  intro f g same
  apply (recognizes small).detects (Y := Y)
  exact ConcreteCategory.hom_ext _ _ (congrFun same)

def Detects (X : IndDiagram Family) :=
  ∀ Y : IndDiagram Family, Function.Injective (replay.carry (X := X) (Y := Y))

theorem detects_iff (X : IndDiagram Family) : Detects X ↔ FiniteImages X := by
  constructor
  · intro all
    exact Fragments.Copies.finite (all _ (Fragments.Copies.identifies X))
  · intro small Y f g same
    exact original_injective small ((replay_equal_iff f g).mp same)

theorem generators_iff (X : IndDiagram Family) :
    TransportedGenerators declared X ↔ FiniteImages X := by
  constructor
  · intro finite
    apply (detects_iff X).mp
    intro Y f g same
    apply finite.detects (Y := Y)
    exact ConcreteCategory.hom_ext _ _ (congrFun ((replay_equal_iff f g).mp same))
  · exact recognizes

theorem recognizes_iso (e : X.value ≅ Y.value) (small : FiniteImages X) : FiniteImages Y := by
  apply (detects_iff Y).mp
  intro Z f g eq
  apply (cancel_epi e.hom).mp
  apply (detects_iff X).mpr small Z
  funext p
  rw [replay.carry_comp,replay.carry_comp,eq]

theorem independent (e : X.value ≅ Y.value) : FiniteImages X ↔ FiniteImages Y :=
  ⟨recognizes_iso e,recognizes_iso e.symm⟩

#print axioms replays_natural
#print axioms replay_equal_iff
#print axioms detects_iff
#print axioms generators_iff
#print axioms independent

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
