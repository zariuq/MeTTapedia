module

public import Mettapedia.GSLT.Core.FilteredEventSpan

/-!
# Reconstructing an operational isomorphism from a map of occurrences

The induced map of presentations can forget a distinction between
stage arrows. Recovery of the observed system needs less. The maps
of states and event occurrences must be bijective, and the map of
states must reflect the declared equations. This suffices for an
isomorphism of operational theories and exact translations in both
directions, retaining all evidence at each fixed pair of endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.EventSpan

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open OperationalColimits (Term transport theory)
open ProofRelevant (ExactTranslation)

noncomputable section

universe u v

variable {C : Type v} [Category.{u} C] {D : C ⥤ OperationalTheory.{u}}
  (S : EventSpan D) {X Y : IndDiagram C} (f : X.value ⟶ Y.value)

structure Recovers : Prop where
  states : Function.Bijective (transport D f).mapTerm
  events : Function.Bijective (S.carry f)
  equations : ∀ x y, (theory (Y.F ⋙ D)).Equiv
    ((transport D f).mapTerm x) ((transport D f).mapTerm y) → (theory (X.F ⋙ D)).Equiv x y

namespace Recovers

variable {S f} (h : S.Recovers f)

def terms : Term (X.F ⋙ D) ≃ Term (Y.F ⋙ D) :=
  Equiv.ofBijective _ h.states

def proofs : S.Event X ≃ S.Event Y :=
  Equiv.ofBijective _ h.events

include h in
theorem reflects {x y : Term (X.F ⋙ D)}
    (step : (theory (Y.F ⋙ D)).Step ((transport D f).mapTerm x) ((transport D f).mapTerm y)) :
    (theory (X.F ⋙ D)).Step x y := by
  obtain ⟨⟨q,ends⟩⟩ := (S.realized Y).steps.witness step
  obtain ⟨p,rfl⟩ := h.events.surjective q
  rw [S.boundary_carry] at ends
  exact (S.realized X).steps.erase ⟨p,Prod.ext
    (h.states.injective (congrArg Prod.fst ends))
    (h.states.injective (congrArg Prod.snd ends))⟩

def systems :
    (⟨theory (X.F ⋙ D)⟩ : OperationalTheory) ≅ ⟨theory (Y.F ⋙ D)⟩ where
  hom := transport D f
  inv :=
    { mapTerm := h.terms.symm
      mapEquiv := by
        intro x y he
        apply h.equations
        change (theory (Y.F ⋙ D)).Equiv (h.terms (h.terms.symm x)) (h.terms (h.terms.symm y))
        erw [h.terms.apply_symm_apply,h.terms.apply_symm_apply]
        exact he
      mapStep := by
        intro x y step
        apply h.reflects
        change (theory (Y.F ⋙ D)).Step (h.terms (h.terms.symm x)) (h.terms (h.terms.symm y))
        erw [h.terms.apply_symm_apply,h.terms.apply_symm_apply]
        exact step }
  hom_inv_id := OperationalTranslation.ext (funext h.terms.symm_apply_apply)
  inv_hom_id := OperationalTranslation.ext (funext h.terms.apply_symm_apply)

def project : ExactTranslation (S.realized X) (S.realized Y) :=
  S.compare S h.systems h.proofs (S.boundary_carry f)

def recover : ExactTranslation (S.realized Y) (S.realized X) :=
  S.compare S h.systems.symm h.proofs.symm (by
    intro q
    obtain ⟨p,rfl⟩ := h.proofs.surjective q
    rw [h.proofs.symm_apply_apply]
    have same : S.boundary Y (h.proofs p) =
        Prod.map h.terms h.terms (S.boundary X p) := S.boundary_carry f p
    rw [same]
    exact Prod.ext (h.terms.symm_apply_apply _).symm (h.terms.symm_apply_apply _).symm)

#print axioms systems
#print axioms project
#print axioms recover

end Recovers
end
end Mettapedia.GSLT.IndexedOperational.EventSpan
