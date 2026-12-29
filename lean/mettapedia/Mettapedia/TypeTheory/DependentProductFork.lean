module

public import Mettapedia.TypeTheory.DependentProductComparison
public import Mettapedia.TypeTheory.CategoryIndexedFamilyGeneralPiBoundary
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Lifting outgoing arrows does not suffice for dependent products

Fold a two-branch span onto one directed edge, identifying its targets.
Every outgoing arrow lifts. The new Boolean argument at the target, which
has no source preimage, can be answered independently along the two lifts.
The comparison fails already for the Boolean power at that argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.DependentProductComparison

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Mettapedia.TypeTheory.CategoryOfElementsBaseChange
open Mettapedia.TypeTheory.CategoryIndexedFamilyCwf
open Mettapedia.TypeTheory.CategoryIndexedFamilyGeneralPi

universe u

variable {X Y Z : Type u} [SmallCategory X] [SmallCategory Y] [SmallCategory Z]
  (σ : X ⥤ Y) (A : Y ⥤ Type u) (B : A.Elements ⥤ Type u)

namespace Fork

open CategoryIndexedFamilyTypeFormers.Canary PresheafElementSubstitutionLifting

abbrev source := WalkingSpan.zero
abbrev left := WalkingSpan.left
abbrev right := WalkingSpan.right

abbrev fold : WalkingSpan ⥤ DirectedPoint :=
  span DirectedHom.forward DirectedHom.forward

abbrev argument : DirectedPoint ⥤ Type := directedVaryingDomain

theorem outgoing : OutgoingLiftProperty fold := by
  intro x y g
  cases x with
  | none =>
    change DirectedHom .source y at g
    cases g with
    | stay => exact ⟨source, 𝟙 source, rfl, rfl⟩
    | forward => exact ⟨left, WalkingSpan.Hom.fst, rfl, rfl⟩
  | some a =>
    cases a <;> change DirectedHom .target y at g <;> cases g
    · exact ⟨left, 𝟙 left, rfl, rfl⟩
    · exact ⟨right, 𝟙 right, rfl, rfl⟩

abbrev lift := mapPrecompElements fold argument

abbrev endpoint : argument.Elements := missingElement

abbrev arrival : fold.obj source ⟶ (projection argument).obj endpoint :=
  DirectedHom.forward

abbrev J := (square fold argument).StructuredArrowRightwards arrival

def leftLift : J :=
  TwoSquare.StructuredArrowRightwards.mk (square fold argument) arrival
    ((fold ⋙ argument).elementsMk left true) WalkingSpan.Hom.fst (𝟙 endpoint) rfl

def rightLift : J :=
  TwoSquare.StructuredArrowRightwards.mk (square fold argument) arrival
    ((fold ⋙ argument).elementsMk right true) WalkingSpan.Hom.snd (𝟙 endpoint) rfl

def branch (f : J) : WalkingSpan := f.right.left.obj

theorem not_source (f : J) : branch f ≠ source := by
  intro e
  have eq (z : (fold ⋙ argument).Elements) (h : z.obj = source) :
      lift.obj z = sourceElement := by
    cases z with
    | @mk p v =>
      change p = source at h
      subst p
      change PUnit at v
      cases v
      rfl
  exact noHom_source_to_missing (eqToHom (eq f.right.left e).symm ≫ f.right.hom)

theorem stays (f g : J) (k : f ⟶ g) : branch f = branch g := by
  have ne := not_source f
  have p : branch f ⟶ branch g := k.right.left.hom
  generalize branch f = a at ne p ⊢
  generalize branch g = b at p ⊢
  cases p
  · rfl
  · exact False.elim (ne rfl)

theorem disconnected : ¬ IsConnected J := by
  intro h
  have eq : left = right := constant_of_preserves_morphisms branch stays leftLift rightLift
  cases eq

theorem fails_on_boolean_probe :
    ¬ IsIso (compare fold argument (RightKanExactness.probes endpoint (ULift.{0} Bool))) := by
  rw [compare_kan]
  intro iso
  exact disconnected (RightKanExactness.connected _ arrival
    (RightKanExactness.restrict_bijective _ source _ iso))

theorem unstable : ¬ Stable fold argument :=
  fun h => fails_on_boolean_probe (h _)

end Fork

end Mettapedia.TypeTheory.DependentProductComparison

