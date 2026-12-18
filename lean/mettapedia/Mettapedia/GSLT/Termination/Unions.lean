module

public import Mettapedia.GSLT.Termination.Covers
public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Growing step relations on one carrier

A language that only gains rules over a fixed carrier is a family of step relations indexed by
`ℕ` that only grows (`Growing`). Its stages form a diagram whose maps are the identity on states
(`Growing.diagram`). The realization of that diagram is the union of the stages
(`Growing.limit`): the class map is a bijective step cover (`Growing.cover`,
`Growing.cls_injective`, `Growing.cls_surjective`). Termination questions about the realization
are therefore questions about the union.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

/-- **A step relation that only grows**: stage `n` allows the steps of every earlier stage. -/
structure Growing (X : Type) where
  step : ℕ → X → X → Prop
  mono : ∀ {n m : ℕ}, n ≤ m → ∀ {x y : X}, step n x y → step m x y

namespace Growing

variable {X : Type} (G : Growing X)

/-- The stages as a diagram whose maps are the identity on states. -/
def diagram : ℕ ⥤ OperationalTheory.{0} where
  obj n := ⟨equalityGSLT X (G.step n)⟩
  map f :=
    { mapTerm := id
      mapEquiv := fun same => same
      mapStep := fun step => G.mono (leOfHom f) step }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

/-- The union of the stages. -/
def union (x y : X) : Prop := ∃ n, G.step n x y

/-- The system of the union of the stages. -/
abbrev limit : GSLT.{0} := equalityGSLT X G.union

/-- The class of a state in the realization. -/
def cls (x : X) : Term G.diagram := inject G.diagram 0 x

theorem inject_eq (n : ℕ) (x : X) : inject G.diagram n x = G.cls x :=
  (inject_along G.diagram (homOfLE (Nat.zero_le n)) x).symm

theorem cls_surjective (z : Term G.diagram) : ∃ x, G.cls x = z := by
  obtain ⟨n, x, rfl⟩ := term_from_stage G.diagram z
  exact ⟨x, (G.inject_eq n x).symm⟩

theorem cls_injective : Function.Injective G.cls := by
  intro x y same
  obtain ⟨_, _, equal⟩ := (inject_eq_iff_equal_after G.diagram x y).mp same
  exact equal

theorem stage_step (n : ℕ) {x y : X} (step : G.step n x y) :
    (theory G.diagram).Step (G.cls x) (G.cls y) := by
  have mapped : (theory G.diagram).Step (inject G.diagram n x) (inject G.diagram n y) :=
    (inclusion G.diagram n).mapStep step
  rwa [G.inject_eq, G.inject_eq] at mapped

theorem step_iff (x : X) (z : Term G.diagram) :
    (theory G.diagram).Step (G.cls x) z ↔ ∃ y, G.union x y ∧ G.cls y = z := by
  constructor
  · intro step
    obtain ⟨k, _, y, stageStep, rfl⟩ := (reduction_from_stage_iff G.diagram x z).mp step
    exact ⟨y, ⟨k, stageStep⟩, (G.inject_eq k y).symm⟩
  · rintro ⟨y, ⟨n, stageStep⟩, rfl⟩
    exact G.stage_step n stageStep

/-- **The class map covers the union.** -/
theorem cover : StepCover G.limit (theory G.diagram) G.cls where
  mapStep := fun {x y} step => (G.step_iff x (G.cls y)).mpr ⟨y, step, rfl⟩
  liftStep := fun {x z} step => by
    obtain ⟨y, union, same⟩ := (G.step_iff x z).mp step
    exact ⟨y, union, same⟩

theorem stronglyNormalizing_iff (x : X) :
    StronglyNormalizing (theory G.diagram) (G.cls x) ↔ StronglyNormalizing G.limit x :=
  (stronglyNormalizing_iff_of_cover G.cover x).symm

theorem weaklyNormalizing_iff (x : X) :
    WeaklyNormalizing (theory G.diagram) (G.cls x) ↔ WeaklyNormalizing G.limit x :=
  (weaklyNormalizing_iff_of_cover G.cover x).symm

theorem diverges_iff (x : X) :
    Diverges (theory G.diagram) (G.cls x) ↔ Diverges G.limit x :=
  (diverges_iff_of_cover G.cover x).symm

theorem isNormalForm_iff (x : X) :
    (theory G.diagram).IsNormalForm (G.cls x) ↔ G.limit.IsNormalForm x :=
  (G.cover.normal_iff x).symm

end Growing

#print axioms Growing.cls_injective
#print axioms Growing.cover
#print axioms Growing.stronglyNormalizing_iff
#print axioms Growing.weaklyNormalizing_iff

end Mettapedia.GSLT.Termination
