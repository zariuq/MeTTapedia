module

public import Mettapedia.Machines.BoundedPositiveClosure

/-!
# Projection of a positive rule on the new occurrence frontier

An ordered join witness has a position for each premise. Instead of
replaying the witness at every new position, retain just its last such
position. This changes multiplicity. For the set of conclusions, the
two enumerations have the same image, including at a fuel cutoff.
The empty-premise rule is handled separately by the ordinary reader.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.DeltaProjection

open Mettapedia.Logic
open Mettapedia.Machines.RecursiveInsert.SemiNaive

variable {Fact : Type} [DecidableEq Fact]

def lastFresh (delta : Finset Fact) : List Fact → Option Nat
  | [] => none
  | x :: xs =>
    match lastFresh delta xs with
    | some i => some (i + 1)
    | none => if x ∈ delta then some 0 else none

theorem lastFresh_none (delta : Finset Fact) (xs : List Fact) :
    lastFresh delta xs = none ↔ ∀ x ∈ xs, x ∉ delta := by
  induction xs with
  | nil => simp [lastFresh]
  | cons a xs ih =>
    cases h : lastFresh delta xs with
    | some i => simp [lastFresh, h, ← ih]
    | none =>
      simp [lastFresh, h]
      exact fun _ => ih.mp h

/-- Recover the pivot and prove that every later read came from the
old prefix. Repeating a variable or a premise requires no special case. -/
theorem lastFresh_split (delta : Finset Fact) (xs : List Fact) (i : Nat)
    (found : lastFresh delta xs = some i) :
    ∃ before x after, xs = before ++ x :: after ∧ before.length = i ∧
      x ∈ delta ∧ ∀ y ∈ after, y ∉ delta := by
  induction xs generalizing i with
  | nil => simp [lastFresh] at found
  | cons a xs ih =>
    cases h : lastFresh delta xs with
    | some j =>
      obtain ⟨l, x, r, eq, len, mem, later⟩ := ih j h
      simp [lastFresh, h] at found
      exact ⟨a :: l, x, r, by simp [eq], by simp [len, found], mem, later⟩
    | none =>
      by_cases ha : a ∈ delta
      · simp [lastFresh, h, ha] at found
        exact ⟨[], a, xs, rfl, found, ha, (lastFresh_none _ _).mp h⟩
      · simp [lastFresh, h, ha] at found

variable (p : LP.PropProgram Fact)
  (premises : LP.PropRule Fact → List Fact)

/-- The owner is chosen in occurrence order, before taking the image. -/
def projected (s : State Fact) : Finset Fact :=
  (p.filter fun rule => rule.premises ⊆ s.known ∧
    (rule.premises = ∅ ∨ lastFresh s.delta (premises rule) ≠ none)).image LP.PropRule.head

theorem projected_heads (s : State Fact)
    (covers : ∀ rule ∈ p, (premises rule).toFinset = rule.premises) :
    projected p premises s = heads p s := by
  ext x
  rw [mem_heads]
  simp only [projected, Finset.mem_image, Finset.mem_filter]
  have hit (r : LP.PropRule Fact) (hr : r ∈ p) :
      lastFresh s.delta (premises r) ≠ none ↔ ∃ y ∈ r.premises, y ∈ s.delta := by
    rw [← covers r hr, Ne, lastFresh_none]
    simp
  constructor
  · rintro ⟨r, ⟨hr, enabled, hot'⟩, eq⟩
    exact ⟨r, hr, enabled, hot'.imp_right (hit r hr).mp, eq⟩
  · rintro ⟨r, hr, enabled, hot', eq⟩
    exact ⟨r, ⟨hr, enabled, hot'.imp_right (hit r hr).mpr⟩, eq⟩

theorem bounded_projection (seed : Finset Fact) (fuel : Nat)
    (covers : ∀ rule ∈ p, (premises rule).toFinset = rule.premises) :
    let s := rounds p seed fuel
    s.known ∪ (projected p premises s \ s.known) =
      (BoundedPositiveClosure.bounded p seed (fuel + 1)).1 := by
  intro s
  rw [projected_heads p premises s covers, BoundedPositiveClosure.delta_agrees]
  rfl

theorem duplicate_pivot :
    lastFresh {1} [1, 0, 1, 0] = some 2 ∧
    ([1, 0, 1, 0].filter (· == 1)).length = 2 := by decide

open BoundedPositiveClosure

theorem prefix_extends (seed : Finset Fact) (fuel : Nat) :
    seed ⊆ (bounded p seed fuel).1 := by
  rw [approximant]
  induction fuel with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (LP.step_inflationary p _)

/-- At every budget cut the published positive prefix lies in any
closed set that contained the input. -/
theorem prefix_bounded (seed closed : Finset Fact) (fuel : Nat)
    (start : seed ⊆ closed) (fixed : LP.step p closed = closed) :
    (bounded p seed fuel).1 ⊆ closed := by
  rw [approximant]
  induction fuel with
  | zero => exact start
  | succ k ih =>
    have step := LP.step_monotone p ih
    rw [fixed] at step
    exact step

/-- The retained prefix was obtained by the pivot evaluator. Insertions
preserve its work. A resumed run and a restart may need different budgets,
but on completion they give exactly the same set. -/
theorem insertion_at_cut (seed added : Finset Fact) (used more fresh : Nat)
    (finished : (bounded p ((rounds p seed used).known ∪ added) more).2 = true)
    (restarted : (bounded p (seed ∪ added) fresh).2 = true) :
    (bounded p ((rounds p seed used).known ∪ added) more).1 =
      (bounded p (seed ∪ added) fresh).1 := by
  rw [← delta_agrees] at finished ⊢
  let base := seed ∪ added
  let saved := (bounded p seed used).1 ∪ added
  have new_closed := completion_sound p base fresh restarted
  have old_closed := completion_sound p saved more finished
  have base_le := prefix_extends p base fresh
  have bigger : base ⊆ saved := Finset.union_subset
    ((prefix_extends p seed used).trans Finset.subset_union_left) Finset.subset_union_right
  have saved_le : saved ⊆ (bounded p base fresh).1 := Finset.union_subset
    (prefix_bounded p seed _ used (Finset.subset_union_left.trans base_le) new_closed)
    (Finset.subset_union_right.trans base_le)
  exact Finset.Subset.antisymm (prefix_bounded p saved _ more saved_le new_closed)
    (prefix_bounded p base _ fresh (bigger.trans (prefix_extends p saved more)) old_closed)

/-- A new rule premise can arrive between rounds. The next cut already
knows a consequence of the old prefix that a restart has yet to reach. -/
theorem budget_separates :
    let rules : LP.PropProgram Nat := {⟨{0}, 1⟩, ⟨{1, 2}, 3⟩}
    let saved := (bounded rules {0} 1).1
    3 ∈ (bounded rules (saved ∪ {2}) 1).1 ∧
    3 ∉ (bounded rules {0, 2} 1).1 ∧
    (bounded rules (saved ∪ {2}) 2).2 = true ∧
    (bounded rules {0, 2} 2).2 = false := by decide +kernel

/-- A withdrawal can break a derivation. Seeding the next run with all
old consequences would incorrectly retain a self-supported cycle. -/
theorem withdrawal_separates :
    let rules : LP.PropProgram Nat := {⟨{0}, 1⟩, ⟨{1}, 2⟩, ⟨{2}, 1⟩}
    let saved := (bounded rules {0} 2).1
    (bounded rules (saved.erase 0) 3).1 = {1, 2} ∧
    (bounded rules ∅ 3).1 = ∅ := by decide +kernel

end Mettapedia.Machines.Specialization.DeltaProjection
