module

public import Mettapedia.GSLT.LanguageDef.MultiSortedClone.Core
public import Mathlib.CategoryTheory.Category.Basic

/-! # The category of ordered contexts for a multisorted clone -/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.MultiSortedClone

universe u v

variable {Sorts : Type u} (clone : MultiSortedClone.{u, v} Sorts)

/-- Contexts for one selected clone.  The clone parameter prevents category
instances for different proof calculi from being conflated. -/
structure ContextObject where
  context : List Sorts
  cloneMarker : clone = clone

/-- Bundle an ordered list as a context of the selected clone. -/
def ContextObject.ofList (context : List Sorts) : ContextObject clone :=
  ⟨context, rfl⟩

instance : Quiver (ContextObject clone) where
  Hom source target := clone.Environment source.context target.context

/-- Ordered contexts and simultaneous proof environments form a category.
Identity is the vector of positional projections; composition substitutes the
earlier environment into every proof in the later environment. -/
instance : CategoryTheory.Category (ContextObject clone) where
  id := fun context index => clone.project index
  comp earlier later := fun index => clone.substitute (later index) earlier
  id_comp environment := by
    funext index
    exact clone.substitute_projects (environment index)
  comp_id environment := by
    funext index
    exact clone.substitute_project environment index
  assoc first second third := by
    funext index
    exact (clone.substitute_assoc (third index) second first).symm

/-- A clone operation is equivalently a morphism from its context to the
singleton context containing its output. -/
def operationAsSingletonMorphism
    {context : List Sorts} {output : Sorts}
    (operation : clone.Hom context output) :
    ContextObject.ofList clone context ⟶
      ContextObject.ofList clone [output] :=
  fun index => Fin.cases operation (fun impossible => Fin.elim0 impossible) index

@[simp]
theorem operationAsSingletonMorphism_zero
    {context : List Sorts} {output : Sorts}
    (operation : clone.Hom context output) :
    clone.operationAsSingletonMorphism operation (0 : Fin 1) = operation :=
  rfl

end Mettapedia.GSLT.LanguageDef.MultiSortedClone
