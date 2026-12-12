module

public import Mettapedia.GSLT.Dynamics.EffectTraceInterleaving
public import Mettapedia.Logic.Relation.StrategyNeed

/-!
# The order of effects is a strategy of the interleaving step

Two branches each hold a chronological list of effects on one shared state. The unrestricted step
lets the next effect of either branch happen (`Interleave`). Its finished runs are exactly the legal
interleavings of the two lists (`mem_results_interleave`, through `EffectTraceInterleaving.Shuffle`).
A declared order of the effects is a strategy of this step. Here it is the order that finishes the
left branch first (`LeftFirst`, `leftFirst_isStrategy`), whose finished run is the left-serial
trace (`results_leftFirst`).

The observer is the set of finished configurations, whose states are the endpoints of the runs.

* **Needed.** Two writes that do not commute, setting the state to `1` and doubling it. From `3`
  the unrestricted step can finish in `2` or in `1`, and the declared order finishes only in `2`
  (`writes_order_needed`).
* **Efficiency only.** When every effect of one branch commutes with every effect of the other, the
  declared order reaches exactly what the unrestricted step reaches (`results_leftFirst_eq`). For
  additions this holds at every start (`additions_order_efficiencyOnly`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.Control.EffectOrder

open _root_.Relation
open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.StrategyNeed
open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving

universe u w

/-- The pending effects of the left branch and of the right branch, and the current state. -/
abbrev Config (Event : Type u) (State : Type w) : Type (max u w) := List Event × List Event × State

variable {Event : Type u} {State : Type w}

/-- **The unrestricted step**: the next effect of either branch happens. -/
inductive Interleave (act : State → Event → State) : Config Event State → Config Event State → Prop
  | left {event : Event} {left right : List Event} {state : State} :
      Interleave act (event :: left, right, state) (left, right, act state event)
  | right {event : Event} {left right : List Event} {state : State} :
      Interleave act (left, event :: right, state) (left, right, act state event)

/-- **The declared order**: the effects of the left branch happen first. -/
inductive LeftFirst (act : State → Event → State) : Config Event State → Config Event State → Prop
  | left {event : Event} {left right : List Event} {state : State} :
      LeftFirst act (event :: left, right, state) (left, right, act state event)
  | right {event : Event} {right : List Event} {state : State} :
      LeftFirst act ([], event :: right, state) ([], right, act state event)

variable {act : State → Event → State}

/-- The declared order is a strategy of the unrestricted step. -/
theorem leftFirst_isStrategy : IsStrategy (LeftFirst act) (Interleave act) := by
  intro c c' moves
  cases moves with
  | left => exact .left
  | right => exact .right

/-! ## The unrestricted step finishes in the endpoints of the legal interleavings -/

theorem isNormal_interleave (state : State) : IsNormal (Interleave act) ([], [], state) := by
  intro c moves
  cases moves

/-- Every legal interleaving is a finished run of the unrestricted step. -/
theorem interleave_run {left right trace : List Event} (legal : Shuffle left right trace)
    (state : State) :
    ReflTransGen (Interleave act) (left, right, state) ([], [], run act state trace) := by
  induction legal generalizing state with
  | nil => exact .refl
  | left _ ih => exact .head .left (ih _)
  | right _ ih => exact .head .right (ih _)

/-- Every finished run of the unrestricted step follows a legal interleaving. -/
theorem shuffle_of_run {start c : Config Event State} (steps : ReflTransGen (Interleave act) start c)
    (normal : IsNormal (Interleave act) c) :
    ∃ trace, Shuffle start.1 start.2.1 trace ∧ c = ([], [], run act start.2.2 trace) := by
  induction steps using ReflTransGen.head_induction_on with
  | refl =>
      obtain ⟨left, right, state⟩ := c
      cases left with
      | cons event left => exact (normal _ .left).elim
      | nil =>
          cases right with
          | cons event right => exact (normal _ .right).elim
          | nil => exact ⟨[], .nil, rfl⟩
  | head moves _ ih =>
      obtain ⟨trace, legal, rfl⟩ := ih
      cases moves with
      | left => exact ⟨_ :: trace, .left legal, rfl⟩
      | right => exact ⟨_ :: trace, .right legal, rfl⟩

/-- **The finished configurations of the unrestricted step are the endpoints of the legal
interleavings.** -/
theorem mem_results_interleave {left right : List Event} {state : State} {c : Config Event State} :
    c ∈ results (Interleave act) (left, right, state) ↔
      ∃ trace, Shuffle left right trace ∧ c = ([], [], run act state trace) := by
  constructor
  · exact fun reached => shuffle_of_run reached.1 reached.2
  · rintro ⟨trace, legal, rfl⟩
    exact ⟨interleave_run legal state, isNormal_interleave _⟩

/-! ## The declared order finishes in the left-serial endpoint -/

theorem isNormal_leftFirst (state : State) : IsNormal (LeftFirst act) ([], [], state) := by
  intro c moves
  cases moves

/-- The declared order runs the left branch, then the right one. -/
theorem leftFirst_run (left right : List Event) (state : State) :
    ReflTransGen (LeftFirst act) (left, right, state) ([], [], run act state (left ++ right)) := by
  induction left generalizing state with
  | nil =>
      induction right generalizing state with
      | nil => exact .refl
      | cons event right ih => exact .head .right (ih _)
  | cons event left ih => exact .head .left (ih _)

/-- Every finished run of the declared order ends in the left-serial endpoint. -/
theorem leftFirst_endpoint {start c : Config Event State} (steps : ReflTransGen (LeftFirst act) start c)
    (normal : IsNormal (LeftFirst act) c) :
    c = ([], [], run act start.2.2 (start.1 ++ start.2.1)) := by
  induction steps using ReflTransGen.head_induction_on with
  | refl =>
      obtain ⟨left, right, state⟩ := c
      cases left with
      | cons event left => exact (normal _ .left).elim
      | nil =>
          cases right with
          | cons event right => exact (normal _ .right).elim
          | nil => rfl
  | head moves _ ih =>
      subst ih
      cases moves with
      | left => rfl
      | right => rfl

/-- **The declared order finishes in exactly one configuration**, the left-serial endpoint. -/
theorem results_leftFirst (left right : List Event) (state : State) :
    results (LeftFirst act) (left, right, state) = {([], [], run act state (left ++ right))} :=
  Set.Subset.antisymm (fun _ reached => leftFirst_endpoint reached.1 reached.2)
    (Set.singleton_subset_iff.mpr ⟨leftFirst_run left right state, isNormal_leftFirst _⟩)

/-! ## When the order is needed, and when it is an efficiency choice -/

/-- **When the two branches commute, the declared order is an efficiency choice**: it reaches
exactly the finished configurations of the unrestricted step. -/
theorem results_leftFirst_eq {left right : List Event} (commutes : CrossCommutes act left right)
    (state : State) :
    results (LeftFirst act) (left, right, state) = results (Interleave act) (left, right, state) := by
  ext c
  rw [results_leftFirst, Set.mem_singleton_iff, mem_results_interleave]
  constructor
  · rintro rfl
    exact ⟨left ++ right, Shuffle.append left right, rfl⟩
  · rintro ⟨trace, legal, rfl⟩
    rw [run_eq_leftSerial_of_crossCommutes act legal commutes state]

/-- If any two branches commute, the declared order is an efficiency choice at every start. -/
theorem efficiencyOnly_of_crossCommutes (commutes : ∀ left right, CrossCommutes act left right) :
    EfficiencyOnly results (LeftFirst act) (Interleave act) := by
  rintro ⟨left, right, state⟩
  exact results_leftFirst_eq (commutes left right) state

open Canary in
/-- **The order of two writes is needed.** Setting the state to `1` and doubling it do not commute.
From `3` the unrestricted step can finish in `1`, by doubling first, while the declared order
finishes only in `2`. -/
theorem writes_order_needed : Needed results (LeftFirst writeStep) (Interleave writeStep) := by
  refine ⟨([Write.setOne], [Write.double], 3), fun same => ?_⟩
  have reached : (([], [], 1) : Config Write Nat) ∈
      results (Interleave writeStep) ([Write.setOne], [Write.double], 3) :=
    mem_results_interleave.mpr ⟨[Write.double, Write.setOne], .right (.left .nil), rfl⟩
  rw [← same, results_leftFirst, Set.mem_singleton_iff] at reached
  exact absurd (congrArg (fun c : Config Write Nat => c.2.2) reached) (by decide)

open Canary in
/-- **Additions commute, so their order is an efficiency choice at every start.** -/
theorem additions_order_efficiencyOnly : EfficiencyOnly results (LeftFirst addStep) (Interleave addStep) :=
  efficiencyOnly_of_crossCommutes additive_crossCommutes

/-! ## Axiom audit -/

#print axioms leftFirst_isStrategy
#print axioms mem_results_interleave
#print axioms results_leftFirst
#print axioms results_leftFirst_eq
#print axioms efficiencyOnly_of_crossCommutes
#print axioms writes_order_needed
#print axioms additions_order_efficiencyOnly

end Mettapedia.GSLT.Control.EffectOrder
