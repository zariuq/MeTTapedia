module

public import Mettapedia.CategoryTheory.IndMorphisms

/-!
# Testing a subobject on the stages of an ind-object

A map into an ind-object factors through a given subobject precisely
when each stage does. The individual factorizations need no extra
compatibility proofs because their composite with the inclusion
already commutes. Representable objects suffice to test monicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] {A B : Ind C}

theorem mono_iff (m : A ⟶ B) :
    Mono m ↔ ∀ (T : C) (f g : Ind.yoneda.obj T ⟶ A), f ≫ m = g ≫ m → f = g := by
  constructor
  · intro hm _ _ _
    exact (cancel_mono m).mp
  · intro checked
    constructor
    intro W f g same
    apply (cancel_epi (presentationIso W).hom).mp
    apply hom_ext
    intro i
    apply checked
    simp only [Category.assoc,same]

theorem through_iff (X : IndDiagram C) (m : A ⟶ B) [Mono m] (f : X.value ⟶ B) :
    (∃! g : X.value ⟶ A, g ≫ m = f) ↔
      ∀ i, ∃ t : Ind.yoneda.obj (X.F.obj i) ⟶ A, t ≫ m = X.ι i ≫ f := by
  constructor
  · rintro ⟨g,rfl,_⟩ i
    exact ⟨_,Category.assoc _ _ _⟩
  · intro stages
    choose legs moves using stages
    let cone : Cocone (X.F ⋙ Ind.yoneda) := {
      pt := A
      ι := {
        app := legs
        naturality := by
          intro i j u
          erw [Functor.const_obj_map,Category.comp_id]
          apply (cancel_mono m).mp
          change (Ind.yoneda.map (X.F.map u) ≫ legs j) ≫ m = legs i ≫ m
          rw [Category.assoc,moves,moves,ι_naturality_assoc] } }
    let g : X.value ⟶ A := colimit.desc _ cone
    have eq : g ≫ m = f := by
      apply hom_ext
      intro i
      rw [← Category.assoc]
      exact (congrArg (· ≫ m) (colimit.ι_desc cone i)).trans (moves i)
    exact ⟨g,eq,fun _ h => (cancel_mono m).mp (h.trans eq.symm)⟩

theorem iso_iff_stages (X : IndDiagram C) (m : A ⟶ X.value) [Mono m] :
    IsIso m ↔ ∀ i, ∃ t : Ind.yoneda.obj (X.F.obj i) ⟶ A, t ≫ m = X.ι i := by
  constructor
  · intro iso i
    exact ⟨X.ι i ≫ inv m,by simp⟩
  · intro each
    obtain ⟨g,split,_⟩ := (through_iff X m (𝟙 X.value)).mpr fun i => by
      rw [Category.comp_id]
      exact each i
    exact ⟨⟨g,(cancel_mono m).mp (by rw [Category.assoc,split,Category.id_comp,Category.comp_id]),
      split⟩⟩

#print axioms mono_iff
#print axioms through_iff
#print axioms iso_iff_stages

end Mettapedia.CategoryTheory.IndDiagram
