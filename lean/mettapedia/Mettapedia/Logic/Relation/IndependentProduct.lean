module

public import Mettapedia.Logic.Relation.IndependentNormalization
public import Mathlib.Order.GameAdd

/-!
# Observations of independent interleavings

For two independent components use Mathlib's relation on pairs in which
one coordinate moves at a time. Terminal results form the Cartesian
product, a reachable cycle exists exactly when one component has one,
and termination requires both components to terminate. The relations
may themselves describe nondeterministic or higher-order computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.IndependentProduct

open _root_.Relation
open StrategyNeed (Terminates results)
open IndependentNormalization (Cyclic)
open Prod (GameAdd)

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
  {p q : X × Y} {x : X} {y : Y}

theorem project (path : ReflTransGen (GameAdd R S) p q) :
    ReflTransGen R p.1 q.1 ∧ ReflTransGen S p.2 q.2 := by
  induction path with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ step ih =>
    cases step with
    | fst left => exact ⟨ih.1.tail left, ih.2⟩
    | snd right => exact ⟨ih.1, ih.2.tail right⟩

theorem reach_iff : ReflTransGen (GameAdd R S) p q ↔
    ReflTransGen R p.1 q.1 ∧ ReflTransGen S p.2 q.2 := by
  refine ⟨project, ?_⟩
  rintro ⟨left, right⟩
  apply ReflTransGen.trans (b := (q.1, p.2))
  · exact ReflTransGen.lift (p := GameAdd R S) (fun u => (u,p.2)) (fun _ _ h => .fst h) _ _ left
  · exact ReflTransGen.lift (p := GameAdd R S) (fun u => (q.1,u)) (fun _ _ h => .snd h) _ _ right

theorem normal_iff : IsNormal (GameAdd R S) p ↔ IsNormal R p.1 ∧ IsNormal S p.2 := by
  constructor
  · intro normal
    exact ⟨fun _ h => normal _ (.fst h), fun _ h => normal _ (.snd h)⟩
  · rintro ⟨first, second⟩ target move
    rcases Prod.gameAdd_iff.mp move with firstMove | secondMove
    · exact first _ firstMove.1
    · exact second _ secondMove.1

theorem results_eq : results (GameAdd R S) p = results R p.1 ×ˢ results S p.2 := by
  ext q
  change IsNormalFormOf _ _ _ ↔ IsNormalFormOf _ _ _ ∧ IsNormalFormOf _ _ _
  simp only [IsNormalFormOf, reach_iff, normal_iff]
  tauto

theorem cyclic_iff : Cyclic (GameAdd R S) (x,y) ↔ Cyclic R x ∨ Cyclic S y := by
  constructor
  · rintro ⟨state, start, loop⟩
    obtain ⟨prev, path, last⟩ := TransGen.tail'_iff.mp loop
    rcases Prod.gameAdd_iff.mp last with left | right
    · exact .inl ⟨_, (project start).1, .tail' (project path).1 left.1⟩
    · exact .inr ⟨_, (project start).2, .tail' (project path).2 right.1⟩
  · rintro (⟨a, path, cycle⟩ | ⟨b, path, cycle⟩)
    · exact ⟨(a, y), reach_iff.mpr ⟨path, .refl⟩,
        TransGen.lift (p := GameAdd R S) (fun u => (u,y)) (fun _ _ h => .fst h) _ _ cycle⟩
    · exact ⟨(x, b), reach_iff.mpr ⟨.refl, path⟩,
        TransGen.lift (p := GameAdd R S) (fun u => (x,u)) (fun _ _ h => .snd h) _ _ cycle⟩

theorem terminates_iff : Terminates (GameAdd R S) (x,y) ↔ Terminates R x ∧ Terminates S y := by
  unfold Terminates
  constructor
  · intro h
    refine ⟨Acc.of_fibration Prod.fst ?_ h, Acc.of_fibration Prod.snd ?_ h⟩
    · intro p a edge; exact ⟨(a,p.2), .fst edge, rfl⟩
    · intro p b edge; exact ⟨(p.1,b), .snd edge, rfl⟩
  · rintro ⟨left,right⟩
    refine Subrelation.accessible ?_ (left.prod_gameAdd right)
    intro p q edge
    cases edge with
    | fst h => exact .fst h
    | snd h => exact .snd h

theorem acyclic (h : Terminates R x) : ¬ Cyclic R x := by
  rintro ⟨s, path, loop⟩
  have arrived : Terminates R s := by
    clear loop
    induction path with
    | refl => exact h
    | tail _ last ih => exact ih.inv last
  have cycle : TransGen (Function.swap R) s s := TransGen.swap _ _ loop
  exact StrategyNeed.not_terminates_of_loop (R := Function.swap (TransGen (Function.swap R))) cycle
    (accessible_transitiveClosure arrived)

/-- Executing one component to its unique terminal state permits the
other component to be explored independently. -/
theorem one_side {final : X} (finite : Terminates R x) (unique : results R x = {final}) :
    results (GameAdd R S) (x,y) = Prod.mk final '' results S y ∧
    (Cyclic (GameAdd R S) (x,y) ↔ Cyclic S y) ∧
    (Terminates (GameAdd R S) (x,y) ↔ Terminates S y) := by
  simp only [results_eq, unique, Set.singleton_prod, cyclic_iff, acyclic finite, false_or,
    terminates_iff, finite, true_and]

end Mettapedia.Logic.Relation.IndependentProduct
