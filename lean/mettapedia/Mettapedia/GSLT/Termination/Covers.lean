module

public import Mettapedia.GSLT.Termination.Transfer

/-!
# Termination along step covers

A step cover maps steps to steps and lifts every step leaving an image state
(`Ultrainfinite.StepCover`). Weak normalization, strong normalization and divergence are
preserved and reflected at every state. Normal forms are `StepCover.normal_iff`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination

open Mettapedia.GSLT
open Mettapedia.GSLT.Ultrainfinite (StepCover)

universe uA uB

variable {S : GSLT.{uA}} {T : GSLT.{uB}} {mapTerm : S.Term → T.Term}

theorem stronglyNormalizing_iff_of_cover (cover : StepCover S T mapTerm) (x : S.Term) :
    StronglyNormalizing S x ↔ StronglyNormalizing T (mapTerm x) := by
  constructor
  · intro normalizing
    induction normalizing with
    | intro x _ ih =>
        refine Acc.intro _ fun z step => ?_
        obtain ⟨next, lifted, rfl⟩ := cover.liftStep step
        exact ih next lifted
  · intro normalizing
    generalize image : mapTerm x = y at normalizing
    induction normalizing generalizing x with
    | intro y _ ih =>
        subst image
        exact Acc.intro x fun next step => ih _ (cover.mapStep step) next rfl

theorem weaklyNormalizing_iff_of_cover (cover : StepCover S T mapTerm) (x : S.Term) :
    WeaklyNormalizing S x ↔ WeaklyNormalizing T (mapTerm x) := by
  constructor
  · rintro ⟨n, path, normal⟩
    exact ⟨mapTerm n, cover.mapMultiStep path, (cover.normal_iff n).mp normal⟩
  · rintro ⟨z, path, normal⟩
    obtain ⟨n, rfl, sourcePath⟩ := cover.liftMultiStep path
    exact ⟨n, sourcePath, (cover.normal_iff n).mpr normal⟩

theorem diverges_iff_of_cover (cover : StepCover S T mapTerm) (x : S.Term) :
    Diverges S x ↔ Diverges T (mapTerm x) := by
  rw [← not_iff_not, ← stronglyNormalizing_iff_not_diverges, ← stronglyNormalizing_iff_not_diverges]
  exact stronglyNormalizing_iff_of_cover cover x

#print axioms stronglyNormalizing_iff_of_cover
#print axioms weaklyNormalizing_iff_of_cover
#print axioms diverges_iff_of_cover

end Mettapedia.GSLT.Termination
