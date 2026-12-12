module

public import Mettapedia.Machines.VisiblePrefixAdapter

/-!
# The inspected prefix of an answer adapter

Inspection advances by occurrences, even when an occurrence does not
use up an answer slot. The inspected part and the untouched suffix
partition the input. A later observation may use the inspected part,
without extending the inspection or attributing an event to the suffix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VisiblePrefixAdapter

universe u v
variable {Raw : Type u} {Visible : Type v}

structure Inspects (project : Raw → Option Visible)
    (before after : State Raw Visible) (visited : List Raw) : Prop where
  partition : before.source = visited ++ after.source
  count : after.inspected = before.inspected + visited.length
  emitted : answers after = answers before ++ visited.filterMap project
  allowance : before.remaining = after.remaining + (visited.filterMap project).length

theorem Inspects.refl (project : Raw → Option Visible) (state : State Raw Visible) :
    Inspects project state state [] :=
  ⟨rfl, Nat.add_zero _ |>.symm, List.append_nil _ |>.symm, Nat.add_zero _ |>.symm⟩

theorem Inspects.trans {project : Raw → Option Visible} {before middle after : State Raw Visible}
    {first rest : List Raw} (left : Inspects project before middle first)
    (right : Inspects project middle after rest) :
    Inspects project before after (first ++ rest) := by
  constructor
  · rw [left.partition, right.partition, List.append_assoc]
  · rw [right.count, left.count, List.length_append, Nat.add_assoc]
  · rw [right.emitted, left.emitted, List.filterMap_append, List.append_assoc]
  · rw [left.allowance, right.allowance, List.filterMap_append, List.length_append]
    omega

theorem step_inspects (project : Raw → Option Visible) (state : State Raw Visible) :
    ∃ visited, Inspects project state (step project state) visited := by
  rcases state with ⟨remaining, source, reversed, inspected⟩
  cases remaining with
  | zero => exact ⟨[], .refl _ _⟩
  | succ need =>
    cases source with
    | nil => exact ⟨[], .refl _ _⟩
    | cons first rest =>
      cases projected : project first with
      | none =>
        exact ⟨[first], ⟨by simp [step, projected], by simp [step, projected],
          by simp [step, projected, answers], by simp [step, projected]⟩⟩
      | some value =>
        exact ⟨[first], ⟨by simp [step, projected], by simp [step, projected],
          by simp [step, projected, answers], by simp [step, projected]⟩⟩

theorem run_inspects (project : Raw → Option Visible) (budget : Nat) (state : State Raw Visible) :
    ∃ visited, Inspects project state (run project budget state) visited := by
  induction budget generalizing state with
  | zero => exact ⟨[], .refl _ _⟩
  | succ more ih =>
    obtain ⟨first, stepped⟩ := step_inspects project state
    obtain ⟨rest, polled⟩ := ih (step project state)
    exact ⟨first ++ rest, stepped.trans polled⟩

theorem inspected_partition (project : Raw → Option Visible) (bound budget : Nat) (source : List Raw) :
    let after := run project budget (start bound source)
    let visited := source.take after.inspected
    source = visited ++ after.source ∧ after.inspected ≤ source.length ∧
      answers after = visited.filterMap project ∧ bound = after.remaining + (answers after).length := by
  obtain ⟨visited, seen⟩ := run_inspects project budget (start bound source)
  have count : (run project budget (start bound source)).inspected = visited.length := by
    simpa [start] using seen.count
  have partition : source = visited ++ (run project budget (start bound source)).source := seen.partition
  have samePrefix : source.take (run project budget (start bound source)).inspected = visited := by
    rw [count]
    conv_lhs => rw [partition]
    simp
  have emitted : answers (run project budget (start bound source)) = visited.filterMap project := by
    simpa [start, answers] using seen.emitted
  dsimp only
  rw [samePrefix]
  refine ⟨partition, ?_, emitted, ?_⟩
  · rw [count, partition, List.length_append]
    exact Nat.le_add_right _ _
  · rw [emitted]
    exact seen.allowance

/-- Extra offered events cannot be consumed by a slice that already met
its answer demand. This is stronger than equality of returned values:
the same events are visited and the entire new suffix is retained. -/
theorem run_append_after_bound (project : Raw → Option Visible)
    (budget : Nat) (state : State Raw Visible) (later : List Raw)
    (paid : (run project budget state).remaining = 0) :
    run project budget { state with source := state.source ++ later } =
      { run project budget state with source := (run project budget state).source ++ later } := by
  induction budget generalizing state with
  | zero => rfl
  | succ more ih =>
    rcases state with ⟨remaining, source, reversed, inspected⟩
    cases remaining with
    | zero =>
      rw [run_terminal project (more + 1) _ (Or.inl rfl),
        run_terminal project (more + 1) _ (Or.inl rfl)]
    | succ need =>
      cases source with
      | nil =>
        rw [run_terminal project (more + 1) _ (Or.inr rfl)] at paid
        exact (Nat.succ_ne_zero need paid).elim
      | cons head rest =>
        cases projected : project head with
        | none =>
          simpa only [run, step, List.cons_append, projected] using
            ih ⟨need + 1, rest, reversed, inspected + 1⟩
              (by simpa only [run, step, projected] using paid)
        | some value =>
          simpa only [run, step, List.cons_append, projected] using
            ih ⟨need, rest, value :: reversed, inspected + 1⟩
              (by simpa only [run, step, projected] using paid)

end Mettapedia.Machines.VisiblePrefixAdapter
