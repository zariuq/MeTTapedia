module

public import Mettapedia.TypeTheory.DisplayedPresheafComprehension
public import Mettapedia.TypeTheory.CategoryIndexedFamilyCwf

/-!
# Presheaf total contexts and indexed-family comprehension

A displayed presheaf family is a functor on the category of elements of its
base. Its indexed-family comprehension therefore has objects consisting of a
context, a base value, and evidence. The category of elements of the total
presheaf has the same data, grouped differently. The comparison below keeps
the actual arrows and their evidence-transport conditions, not only an
objectwise bijection.

This is a semantic context comparison. It does not identify an authored
Prime context category with a completed classifying theory.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.DisplayedPresheafIndexedCwfBridge

open CategoryTheory
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.TypeTheory.DisplayedPresheafTransport
open Mettapedia.TypeTheory.DisplayedPresheafComprehension

universe uContext vContext uBase uFibre

variable {Context : Type uContext} [Category.{vContext} Context]
variable {base : Face.{uContext, vContext, uBase} Context}
variable (family : DisplayedFamily.{uContext, vContext, uBase, uFibre} base)

/-- Reassociate the object of a total presheaf's element category with the
corresponding object of the displayed family's element category. -/
def totalElementsObjectEquiv :
    (totalSpace family).Elements ≃ family.Elements where
  toFun point := family.elementsMk (base.elementsMk point.obj point.val.1) point.val.2
  invFun point := (totalSpace family).elementsMk point.obj.obj ⟨point.obj.val, point.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

def totalArrowToDisplayed
    {source target : Contextᵒᵖ} (substitution : source ⟶ target)
    (value : base.obj source) (evidence : family.obj (base.elementsMk source value))
    (receipt : TotalAt family target)
    (follows : totalMap family substitution ⟨value, evidence⟩ = receipt) :
    (let sourcePoint : family.Elements := family.elementsMk (base.elementsMk source value) evidence
     let targetPoint : family.Elements := family.elementsMk (base.elementsMk target receipt.1) receipt.2
     sourcePoint ⟶ targetPoint) := by
  cases follows
  exact Functor.Elements.homMk (Functor.Elements.homMk substitution rfl) rfl

private theorem totalArrowToDisplayed_underlying
    {source target : Contextᵒᵖ} (substitution : source ⟶ target)
    (value : base.obj source) (evidence : family.obj (base.elementsMk source value))
    (receipt : TotalAt family target)
    (follows : totalMap family substitution ⟨value, evidence⟩ = receipt) :
    ((totalArrowToDisplayed family substitution value evidence receipt follows).hom).hom =
      substitution := by
  cases follows
  rfl

def displayedArrowToTotal
    {source target : Contextᵒᵖ} (substitution : source ⟶ target)
    (value : base.obj source) (evidence : family.obj (base.elementsMk source value))
    (receipt : TotalAt family target)
    (followsBase : base.map substitution value = receipt.1)
    (followsEvidence :
      family.map (Functor.Elements.homMk substitution followsBase)
        evidence = receipt.2) :
    (let sourcePoint : (totalSpace family).Elements :=
      (totalSpace family).elementsMk source ⟨value, evidence⟩
     let targetPoint : (totalSpace family).Elements :=
      (totalSpace family).elementsMk target receipt
     sourcePoint ⟶ targetPoint) := by
  rcases receipt with ⟨otherValue, otherEvidence⟩
  cases followsBase
  exact Functor.Elements.homMk substitution (congrArg
    (fun evidence => (⟨base.map substitution value, evidence⟩ :
      TotalAt family target)) followsEvidence)

private theorem displayedArrowToTotal_underlying
    {source target : Contextᵒᵖ} (substitution : source ⟶ target)
    (value : base.obj source) (evidence : family.obj (base.elementsMk source value))
    (receipt : TotalAt family target)
    (followsBase : base.map substitution value = receipt.1)
    (followsEvidence :
      family.map (Functor.Elements.homMk substitution followsBase)
        evidence = receipt.2) :
    (displayedArrowToTotal family substitution value evidence receipt
      followsBase followsEvidence).hom = substitution := by
  rcases receipt with ⟨otherValue, otherEvidence⟩
  cases followsBase
  rfl

def totalHomMap
    {first second : (totalSpace family).Elements}
    (arrow : first ⟶ second) :
    totalElementsObjectEquiv family first ⟶
      totalElementsObjectEquiv family second :=
  totalArrowToDisplayed family arrow.hom first.val.1 first.val.2 second.val arrow.map_val

@[simp] private theorem totalHomMap_underlying
    {first second : (totalSpace family).Elements}
    (arrow : first ⟶ second) :
    ((totalHomMap family arrow).hom).hom = arrow.hom :=
  totalArrowToDisplayed_underlying family arrow.hom first.val.1 first.val.2 second.val arrow.map_val

def displayedHomMap
    {first second : family.Elements}
    (arrow : first ⟶ second) :
    (totalElementsObjectEquiv family).symm first ⟶
      (totalElementsObjectEquiv family).symm second :=
  displayedArrowToTotal family arrow.hom.hom first.obj.val first.val
    ⟨second.obj.val, second.val⟩ arrow.hom.map_val arrow.map_val

@[simp] private theorem displayedHomMap_underlying
    {first second : family.Elements}
    (arrow : first ⟶ second) :
    (displayedHomMap family arrow).hom = arrow.hom.hom :=
  displayedArrowToTotal_underlying family arrow.hom.hom first.obj.val first.val
    ⟨second.obj.val, second.val⟩ arrow.hom.map_val arrow.map_val

/-- The object reassociation transports each contextual arrow with its
actual dependent evidence check to an arrow of indexed comprehension. -/
def totalElementsToDisplayed :
    (totalSpace family).Elements ⥤ family.Elements where
  obj := totalElementsObjectEquiv family
  map := totalHomMap family
  map_id point := by
    apply Functor.Elements.hom_ext
    apply Functor.Elements.hom_ext
    simp
    rfl
  map_comp earlier later := by
    apply Functor.Elements.hom_ext
    apply Functor.Elements.hom_ext
    simp
    rfl

/-- Regroup an indexed-comprehension arrow into a total-presheaf arrow. -/
def displayedToTotalElements :
    family.Elements ⥤ (totalSpace family).Elements where
  obj := (totalElementsObjectEquiv family).symm
  map := displayedHomMap family
  map_id point := by
    apply Functor.Elements.hom_ext
    simp
    rfl
  map_comp earlier later := by
    apply Functor.Elements.hom_ext
    simp
    rfl

@[simp] theorem totalElementsToDisplayed_underlying
    {first second : (totalSpace family).Elements}
    (arrow : first ⟶ second) :
    (((totalElementsToDisplayed family).map arrow).hom).hom = arrow.hom :=
  totalHomMap_underlying family arrow

@[simp] theorem displayedToTotalElements_underlying
    {first second : family.Elements}
    (arrow : first ⟶ second) :
    ((displayedToTotalElements family).map arrow).hom = arrow.hom.hom :=
  displayedHomMap_underlying family arrow

/-- Regrouping a total element into indexed comprehension and back recovers
the same contextual category, including its arrows. -/
theorem totalElements_roundtrip :
    totalElementsToDisplayed family ⋙ displayedToTotalElements family =
      𝟭 (totalSpace family).Elements := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro point target arrow
  apply heq_of_eq
  apply Functor.Elements.hom_ext
  simp
  rfl

/-- Regrouping indexed comprehension into a total element and back is also
the identity on contextual arrows. -/
theorem displayedElements_roundtrip :
    displayedToTotalElements family ⋙ totalElementsToDisplayed family =
      𝟭 family.Elements := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro point target arrow
  apply heq_of_eq
  apply Functor.Elements.hom_ext
  apply Functor.Elements.hom_ext
  simp
  rfl

/-- The total presheaf's element category and indexed-family comprehension
are equivalent as categories, not merely as sets of objects. -/
def totalElementsEquivalence :
    (totalSpace family).Elements ≌ family.Elements :=
  CategoryTheory.Equivalence.mk (totalElementsToDisplayed family)
    (displayedToTotalElements family)
    (eqToIso (totalElements_roundtrip family).symm)
    (eqToIso (displayedElements_roundtrip family))

section OverBase

variable {smallBase : Face.{uContext, vContext, uBase} Context}
variable (smallFamily :
  DisplayedFamily.{uContext, vContext, uBase, uBase} smallBase)

/-- The equivalence is over the original base: regrouping a total receipt
and projecting its indexed-family comprehension agrees with the base
projection of the total presheaf itself. -/
theorem totalElementsEquivalence_over_base :
    totalElementsToDisplayed smallFamily ⋙ Functor.Elements.π smallFamily =
      (totalProjection smallFamily).mapElements := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro first second arrow
  apply heq_of_eq
  apply Functor.Elements.hom_ext
  exact totalElementsToDisplayed_underlying smallFamily arrow

end OverBase

section BaseChangeCoherence

variable {originalBase replacementBase :
  Face.{uContext, vContext, uBase} Context}
variable (change : replacementBase ⟶ originalBase)
variable (originalFamily :
  DisplayedFamily.{uContext, vContext, uBase, uBase} originalBase)

/-- Reindexing a displayed family along a base observation induces the
corresponding map of indexed-comprehension contexts, with no inverse required
for that observation. -/
def reindexedElementsToOriginal :
    (reindexDisplayed change originalFamily).Elements ⥤
      originalFamily.Elements where
  obj point := originalFamily.elementsMk (change.mapElements.obj point.obj) point.val
  map arrow := Functor.Elements.homMk
    (change.mapElements.map arrow.hom) arrow.map_val
  map_id point := by
    apply Functor.Elements.hom_ext
    exact (change.mapElements).map_id point.obj
  map_comp earlier later := by
    apply Functor.Elements.hom_ext
    exact (change.mapElements).map_comp earlier.hom later.hom

@[simp] theorem reindexedElementsToOriginal_underlying
    {first second : (reindexDisplayed change originalFamily).Elements}
    (arrow : first ⟶ second) :
    ((reindexedElementsToOriginal change originalFamily).map arrow).hom.hom =
      arrow.hom.hom := rfl

/-- Regrouping a proof-relevant total context as indexed comprehension
commutes with arbitrary base change on objects and contextual arrows. -/
theorem totalElementsEquivalence_baseChange :
    (totalReindexMap change originalFamily).mapElements ⋙
        totalElementsToDisplayed originalFamily =
      totalElementsToDisplayed (reindexDisplayed change originalFamily) ⋙
        reindexedElementsToOriginal change originalFamily := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro first second arrow
  apply heq_of_eq
  apply Functor.Elements.hom_ext
  apply Functor.Elements.hom_ext
  change
    (((totalElementsToDisplayed originalFamily).map
      ((totalReindexMap change originalFamily).mapElements.map arrow)).hom).hom =
    (((reindexedElementsToOriginal change originalFamily).map
      ((totalElementsToDisplayed (reindexDisplayed change originalFamily)).map arrow)).hom).hom
  rw [totalElementsToDisplayed_underlying,
    reindexedElementsToOriginal_underlying,
    totalElementsToDisplayed_underlying]
  rfl

/-- The indexed-comprehension map for an identity base change is the
identity functor, including its action on evidence-bearing arrows. -/
theorem reindexedElementsToOriginal_id
    {oneBase : Face.{uContext, vContext, uBase} Context}
    (oneFamily : DisplayedFamily.{uContext, vContext, uBase, uBase} oneBase) :
    reindexedElementsToOriginal (𝟙 oneBase) oneFamily =
      𝟭 oneFamily.Elements := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro first second arrow
  apply heq_of_eq
  apply Functor.Elements.hom_ext
  apply Functor.Elements.hom_ext
  rfl

/-- Indexed-comprehension base change respects staged changes of the
observed base. No change is required to be invertible. -/
theorem reindexedElementsToOriginal_comp
    {finalBase : Face.{uContext, vContext, uBase} Context}
    (later : finalBase ⟶ replacementBase) :
    reindexedElementsToOriginal later (reindexDisplayed change originalFamily) ⋙
        reindexedElementsToOriginal change originalFamily =
      reindexedElementsToOriginal (later ≫ change) originalFamily := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro first second arrow
  apply heq_of_eq
  apply Functor.Elements.hom_ext
  apply Functor.Elements.hom_ext
  rfl

end BaseChangeCoherence

#print axioms totalElementsObjectEquiv
#print axioms totalElementsToDisplayed
#print axioms displayedToTotalElements
#print axioms totalElementsEquivalence
#print axioms totalElementsEquivalence_over_base
#print axioms totalElementsEquivalence_baseChange
#print axioms reindexedElementsToOriginal_id
#print axioms reindexedElementsToOriginal_comp

end Mettapedia.TypeTheory.DisplayedPresheafIndexedCwfBridge
