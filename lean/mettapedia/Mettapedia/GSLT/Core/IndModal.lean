module

public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Core.CoveredObservations

/-!
# Modal translations of filtered presentations

An inverse on steps lifts both incoming and outgoing arrows. For a
filtered family it suffices to lift each kind of arrow at the stages.
The realizing cocone then has both lifting properties and is universal
among such cocones. Thus predicate pullback, including the two
adjoint modalities, acts on arbitrary ind-morphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
  (ModalTranslation ModallyCoveredTheory ModalPredicateTheory forgetIncoming oslfModalFunctor oslfModalObject)

universe u v w

namespace OperationalTheory

variable {X Y : OperationalTheory.{u}} (e : X ≅ Y)

theorem inverse (x : X.theory.Term) : e.inv.mapTerm (e.hom.mapTerm x) = x :=
  congrArg (fun h : X ⟶ X => h.mapTerm x) e.hom_inv_id

/-- An isomorphism of the underlying operational theories already
determines the action on all native modal tests. -/
def modal : ModalTranslation X.theory Y.theory where
  mapTerm := e.hom.mapTerm
  mapEquiv := e.hom.mapEquiv
  cover :=
    { mapStep := e.hom.mapStep
      liftStep := by
        intro x z h
        have back := e.inv.mapStep h
        rw [inverse] at back
        exact ⟨_,back,inverse e.symm z⟩ }
  liftIncoming := by
    intro x z h
    have back := e.inv.mapStep h
    rw [inverse] at back
    exact ⟨_,back,inverse e.symm z⟩

def modalIso : (⟨X.theory⟩ : ModallyCoveredTheory) ≅ ⟨Y.theory⟩ where
  hom := modal e
  inv := modal e.symm
  hom_inv_id := ModalTranslation.ext (funext (inverse e))
  inv_hom_id := ModalTranslation.ext (funext (inverse e.symm))

def coverIso : (⟨X.theory⟩ : CoveredTheory) ≅ ⟨Y.theory⟩ :=
  forgetIncoming.mapIso (modalIso e)

def predicates : oslfModalObject Y.theory ≅ oslfModalObject X.theory :=
  oslfModalFunctor.mapIso (modalIso e).op

end OperationalTheory

namespace OperationalColimits

section

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ ModallyCoveredTheory.{u})

/-- The same operational colimit as for forward maps. -/
abbrev underlying := D ⋙ forgetIncoming ⋙ forgetCoverage

theorem incoming_at (i : J) {x : (D.obj i).theory.Term} {y : Term (underlying D)}
    (h : (theory (underlying D)).Step y (inject (underlying D) i x)) :
    ∃ z, (D.obj i).theory.Step z x ∧ inject (underlying D) i z = y := by
  obtain ⟨j,a,b,s,t,step⟩ := (reduction_iff_has_stage_reduction (underlying D)).mp h
  obtain ⟨k,f,c,first,rfl⟩ := stage_relation_from_inject (underlying D)
    (fun l u v => (D.obj l).theory.Step v u)
    (fun {_ _} g {_ _} => (D.map g).cover.mapStep) x ⟨j,b,a,t,s,step⟩
  obtain ⟨z,hz,same⟩ := (D.map f).liftIncoming first
  exact ⟨z,hz,(inject_along (underlying D) f z).trans (congrArg (inject (underlying D) k) same)⟩

def modalCocone : Cocone D where
  pt := ⟨theory (underlying D)⟩
  ι :=
    { app := fun i =>
        { toCoveredTranslation := (coveredCocone (D ⋙ forgetIncoming)).ι.app i
          liftIncoming := incoming_at D i }
      naturality := by
        intro i j f
        exact ModalTranslation.ext (funext fun x => (inject_along (underlying D) f x).symm) }

def modalDesc (c : Cocone D) : (modalCocone D).pt ⟶ c.pt where
  toCoveredTranslation := coveredDesc (D ⋙ forgetIncoming) (forgetIncoming.mapCocone c)
  liftIncoming := by
    intro x z h
    obtain ⟨i,a,rfl⟩ := term_from_stage (underlying D) x
    obtain ⟨b,step,hit⟩ := (c.ι.app i).liftIncoming h
    exact ⟨inject (underlying D) i b,(inclusion (underlying D) i).mapStep step,hit⟩

def modalIsColimit : IsColimit (modalCocone D) where
  desc := modalDesc D
  fac _ _ := ModalTranslation.ext rfl
  uniq := by
    intro c f hf
    apply ModalTranslation.ext
    funext x
    obtain ⟨i,a,rfl⟩ := term_from_stage (underlying D) x
    exact congrArg (fun g : D.obj i ⟶ c.pt => g.mapTerm a) (hf i)

end

noncomputable section

def modalRealization : IndDiagram.Realization (𝟭 ModallyCoveredTheory.{u}) :=
  fun X => ⟨modalCocone X.F,modalIsColimit X.F⟩

abbrev modal : Ind ModallyCoveredTheory.{u} ⥤ ModallyCoveredTheory.{u} :=
  IndDiagram.extend (𝟭 _) modalRealization

abbrev nativePredicates : (Ind ModallyCoveredTheory.{u})ᵒᵖ ⥤ ModalPredicateTheory.{u} :=
  modal.op ⋙ oslfModalFunctor

end

#print axioms OperationalTheory.predicates
#print axioms modalIsColimit
#print axioms nativePredicates

end OperationalColimits
end Mettapedia.GSLT.IndexedOperational
