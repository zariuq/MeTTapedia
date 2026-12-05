module

public import Mathlib.Logic.Relation

/-!
# Finite paths under a relational simulation

Each individual step supplies a related successor. Finite reachability can
therefore be transported without choosing a global representation function.
An exact endpoint on the source side also requires functional readback.
-/

namespace Mettapedia.Logic.Relation

open _root_.Relation

/-- Lift a finite path by matching each step at the current related state. -/
public theorem lift_reflTransGen {X Y : Type*} {stepX : X → X → Prop} {stepY : Y → Y → Prop}
    {related : X → Y → Prop}
    (advance : ∀ {x x' y}, related x y → stepX x x' → ∃ y', stepY y y' ∧ related x' y')
    {x x' : X} {y : Y} (start : related x y) (path : ReflTransGen stepX x x') :
    ∃ y', ReflTransGen stepY y y' ∧ related x' y' := by
  induction path with
  | refl => exact ⟨y, .refl, start⟩
  | tail _ moved ih =>
    obtain ⟨middle, reached, here⟩ := ih
    obtain ⟨next, moved', there⟩ := advance here moved
    exact ⟨next, reached.tail moved', there⟩

/-- Path lifting in both directions with unique readback gives exact source reachability. -/
public theorem reflTransGen_iff_of_bisimulation {X Y : Type*}
    {stepX : X → X → Prop} {stepY : Y → Y → Prop} {related : X → Y → Prop}
    (forth : ∀ {x x' y}, related x y → stepX x x' → ∃ y', stepY y y' ∧ related x' y')
    (back : ∀ {x y y'}, related x y → stepY y y' → ∃ x', stepX x x' ∧ related x' y')
    (readback : ∀ {x x' y}, related x y → related x' y → x = x')
    {x x' : X} {y : Y} (start : related x y) :
    ReflTransGen stepX x x' ↔ ∃ y', ReflTransGen stepY y y' ∧ related x' y' := by
  constructor
  · exact lift_reflTransGen forth start
  · rintro ⟨_, path, target⟩
    obtain ⟨_, reflected, result⟩ := lift_reflTransGen (related := fun y x => related x y) back start path
    exact readback result target ▸ reflected

end Mettapedia.Logic.Relation
