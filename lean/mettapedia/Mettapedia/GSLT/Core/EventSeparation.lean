module

public import Mettapedia.GSLT.Core.FilteredEventComparisons

/-!
# Reflection of proof and endpoint comparisons

An interpretation can identify proofs without identifying any new states.
It can also keep the proofs distinct while merging endpoints. Reflecting
every comparison amounts to two injectivity conditions. On states it
suffices to check those that occur as endpoints of an actual event.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.EventSpan

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open OperationalColimits (Term transport)

universe u

noncomputable section

variable {C : Type u} [Category.{0} C] {D : C ⥤ OperationalTheory.{0}}
    (S : EventSpan D) {X Y Z : IndDiagram C}

/-- The states reachable by selecting either end of a single event. -/
def endpointsAt (X : IndDiagram C) : Set (Term (X.F ⋙ D)) :=
  {x | ∃ e : S.Event X, ∃ side : Side, side.select (S.boundary X e) = x}

def Separates (f : X.value ⟶ Y.value) :=
  Function.Injective (S.carry f) ∧ Set.InjOn (transport D f).mapTerm (S.endpointsAt X)

theorem separates_iff (f : X.value ⟶ Y.value) :
    S.Separates f ↔ ∀ (q : Test) (p r : S.Event X),
      q.holds S (S.carry f p) (S.carry f r) → q.holds S p r := by
  constructor
  · rintro ⟨proofs,states⟩ q p r h
    cases q with
    | same => exact proofs h
    | meet a b =>
      simp only [Test.holds,S.boundary_carry] at h
      erw [Side.mapped,Side.mapped] at h
      exact states ⟨p,a,rfl⟩ ⟨r,b,rfl⟩ h
  · intro reflect
    refine ⟨fun p r h => reflect .same p r h,?_⟩
    rintro _ ⟨p,a,rfl⟩ _ ⟨r,b,rfl⟩ eq
    apply reflect (.meet a b) p r
    simp only [Test.holds,S.boundary_carry]
    erw [Side.mapped,Side.mapped]
    exact eq

theorem separates_comp {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (first : S.Separates f) (last : S.Separates g) : S.Separates (f ≫ g) := by
  refine (S.separates_iff _).mpr fun q p r h => ?_
  rw [S.carry_comp,S.carry_comp] at h
  exact (S.separates_iff _).mp first _ _ _ ((S.separates_iff _).mp last q _ _ h)

theorem separates_iso (e : X.value ≅ Y.value) : S.Separates e.hom :=
  (S.separates_iff _).mpr fun q p r => (q.reflects S e p r).mp

/-- Failure is witnessed by a pair of finite-stage events, possibly
drawn from unrelated vertices of the index category. -/
theorem collision_iff (f : X.value ⟶ Y.value) :
    ¬ S.Separates f ↔
      ∃ (q : Test) (i j : X.I) (p : S.events.obj (X.F.obj i)) (r : S.events.obj (X.F.obj j)),
        q.holds S (S.carry f (S.atStage X i p)) (S.carry f (S.atStage X j r)) ∧
        ¬ q.holds S (S.atStage X i p) (S.atStage X j r) := by
  rw [S.separates_iff]
  constructor
  · intro fails
    push Not at fails
    obtain ⟨q,a,b,after,before⟩ := fails
    obtain ⟨i,p,rfl⟩ := S.representative X a
    obtain ⟨j,r,rfl⟩ := S.representative X b
    exact ⟨q,i,j,p,r,after,before⟩
  · rintro ⟨q,i,j,p,r,after,before⟩ general
    exact before (general q _ _ after)

#print axioms separates_iff
#print axioms separates_comp
#print axioms separates_iso
#print axioms collision_iff

end
end Mettapedia.GSLT.IndexedOperational.EventSpan
