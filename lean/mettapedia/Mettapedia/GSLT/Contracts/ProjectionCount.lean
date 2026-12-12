module

public import Mettapedia.GSLT.Contracts.OccurrenceObservers

/-! Cardinality of a completed projection over match witnesses. The producer
must establish completion and a singleton result at each witness. Calls,
effects and source steps remain the producer's obligations. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Contracts.ProjectionCount

open OccurrenceObservers

variable {W : Type*} {A : Type}

def answers (project : W → List A) (witnesses : List W) : Trace A :=
  witnesses.map project

theorem count_eq_witnesses (project : W → List A) (witnesses : List W)
    (unit : ∀ w ∈ witnesses, ∃ a, project w = [a]) :
    observe .count (answers project witnesses) = witnesses.length := by
  induction witnesses with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨a, ha⟩ := unit w (by simp)
    have tail := ih (fun v hv => unit v (by simp [hv]))
    change (rest.map project).flatten.length = rest.length at tail
    change (project w ++ (rest.map project).flatten).length = rest.length + 1
    rw [ha, List.length_append, tail]
    simp [Nat.add_comm]

/-- Every list supplied by the matcher can be counted this way exactly when
each eligible witness has one answer. A positive shortcut also needs to
preserve the match witnesses themselves, including repeated occurrences. -/
theorem count_eq_for_all_iff (project : W → List A) (eligible : W → Prop) :
    (∀ witnesses : List W, (∀ w ∈ witnesses, eligible w) →
      observe .count (answers project witnesses) = witnesses.length) ↔
    ∀ w, eligible w → ∃ a, project w = [a] := by
  constructor
  · intro count w hw
    have one := count [w] (fun v hv => by
      obtain rfl := List.mem_singleton.mp hv
      exact hw)
    change (project w ++ []).length = 1 at one
    have size : (project w).length = 1 := by
      simpa using one
    exact List.length_eq_one_iff.mp size
  · intro unit witnesses h
    exact count_eq_witnesses project witnesses (fun w hw => unit w (h w hw))

theorem count_eq_of_witness_permutation (project : W → List A) {left right : List W}
    (order : left.Perm right)
    (unit : ∀ w ∈ right, ∃ a, project w = [a]) :
    observe .count (answers project left) = observe .count (answers project right) := by
  rw [count_eq_witnesses project right unit,
    count_eq_witnesses project left (fun w hw => unit w (order.mem_iff.mp hw))]
  exact order.length_eq

example : observe .count (answers (fun (_ : Unit) => ([7] : List Nat)) [(), ()]) = (2 : Nat) := rfl

example : observe .count (answers (fun (_ : Unit) => ([7, 8] : List Nat)) [()]) ≠ (1 : Nat) := by
  change 2 ≠ 1
  decide

example : observe .count ([[], [7, 8]] : Trace Nat) = observe .count [[7], [8]] ∧
    atFuel 1 ([[], [7, 8]] : Trace Nat) ≠ atFuel 1 [[7], [8]] := by decide

end Mettapedia.GSLT.Contracts.ProjectionCount
