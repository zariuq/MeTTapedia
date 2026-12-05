module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Equivalence

/-!
# Categories of elements under change of base

Precomposing a type-valued family with a base functor induces a functor
between its categories of elements. If the base functor is an equivalence,
this induced functor is an equivalence as well. Evidence values are carried
by the original family and are never reconstructed by search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.CategoryOfElementsBaseChange

open CategoryTheory

universe uSource vSource uTarget vTarget w

variable {Source : Type uSource} [Category.{vSource} Source]
variable {Target : Type uTarget} [Category.{vTarget} Target]

/-- A change of indexing category carries actual evidence in a
precomposed family to the same evidence in the original family. -/
def mapPrecompElements (change : Source ⥤ Target)
    (family : Target ⥤ Type w) :
    (change ⋙ family).Elements ⥤ family.Elements where
  obj receipt := family.elementsMk (change.obj receipt.obj) receipt.val
  map {first second} arrow :=
    { hom := change.map arrow.hom
      map_val := arrow.map_val }
  map_id receipt := by
    ext
    exact change.map_id receipt.obj
  map_comp firstStep secondStep := by
    ext
    exact change.map_comp firstStep.hom secondStep.hom

/-- Faithfulness of a base change survives when evidence is retained. -/
theorem mapPrecompElements_faithful
    (change : Source ⥤ Target) [change.Faithful]
    (family : Target ⥤ Type w) :
    (mapPrecompElements change family).Faithful := by
  refine ⟨?_⟩
  intro first second earlier later same
  ext
  apply change.map_injective
  exact congrArg Functor.Elements.Hom.hom same

/-- Fullness of a base change survives when the evidence equation is
transported through the chosen preimage arrow. -/
theorem mapPrecompElements_full
    (change : Source ⥤ Target) [change.Full]
    (family : Target ⥤ Type w) :
    (mapPrecompElements change family).Full := by
  refine ⟨?_⟩
  intro first second arrow
  let lifted := change.preimage arrow.hom
  have evidence : (change ⋙ family).map lifted first.val = second.val := by
    change family.map (change.map lifted) first.val = second.val
    have hmap : change.map lifted = arrow.hom := by
      exact change.map_preimage arrow.hom
    rw [hmap]
    exact arrow.map_val
  refine ⟨{ hom := lifted, map_val := evidence }, ?_⟩
  ext
  exact change.map_preimage arrow.hom

/-- An equivalence of base categories reaches every evidence-bearing
target object up to an isomorphism that transports that same evidence. -/
theorem mapPrecompElements_essSurj
    (equivalence : Source ≌ Target)
    (family : Target ⥤ Type w) :
    (mapPrecompElements equivalence.functor family).EssSurj := by
  refine ⟨?_⟩
  intro receipt
  let lifted : (equivalence.functor ⋙ family).Elements :=
    (equivalence.functor ⋙ family).elementsMk (equivalence.inverse.obj receipt.obj)
      (family.map (equivalence.counitIso.inv.app receipt.obj) receipt.val)
  refine ⟨lifted, ⟨Functor.Elements.isoMk
    (equivalence.counitIso.app receipt.obj)
    ?_⟩⟩
  change family.map (equivalence.counitIso.hom.app receipt.obj)
      (family.map (equivalence.counitIso.inv.app receipt.obj) receipt.val) =
    receipt.val
  calc
    _ = family.map
          (equivalence.counitIso.inv.app receipt.obj ≫
            equivalence.counitIso.hom.app receipt.obj) receipt.val := by
          rw [family.map_comp_apply]
    _ = receipt.val := by
          rw [equivalence.counitIso.inv_hom_id_app]
          exact family.map_id_apply receipt.obj receipt.val

/-- An equivalence of bases induces an equivalence of the corresponding
evidence-bearing categories of elements. -/
noncomputable def precompElementsEquivalence
    (equivalence : Source ≌ Target)
    (family : Target ⥤ Type w) :
    (equivalence.functor ⋙ family).Elements ≌ family.Elements := by
  let changed := mapPrecompElements equivalence.functor family
  letI : changed.Faithful :=
    mapPrecompElements_faithful equivalence.functor family
  letI : changed.Full :=
    mapPrecompElements_full equivalence.functor family
  letI : changed.EssSurj :=
    mapPrecompElements_essSurj equivalence family
  letI : changed.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact changed.asEquivalence

#print axioms mapPrecompElements
#print axioms mapPrecompElements_faithful
#print axioms mapPrecompElements_full
#print axioms mapPrecompElements_essSurj
#print axioms precompElementsEquivalence

end Mettapedia.TypeTheory.CategoryOfElementsBaseChange
