module

public import Mettapedia.Data.List.OrderedPrefilter

/-! # Borrowing a posting for only part of a plan

A necessary key or conjunction may offer candidates for a full plan. Its
uncertain posting matters only inside the paid window. The caller still
checks the whole plan and does not collapse equal occurrence payloads. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.Retrieval.PlannedLoans

variable {Entry : Type*}

def passes (checks : List (Entry → Bool)) (entry : Entry) : Bool :=
  checks.all (fun check => check entry)

structure Projection (Entry : Type*) where
  tested : List (Entry → Bool)
  keyed : Entry → Bool
  uncertain : Entry → Bool
  covers : ∀ entry, passes tested entry = true →
    keyed entry = true ∨ uncertain entry = true

def candidates (source : List Entry) (paid : Entry → Bool) (index : Projection Entry) :
    List Entry :=
  source.filter fun entry => paid entry && index.keyed entry

def accepts (paid : Entry → Bool) (checks : List (Entry → Bool))
    (exact : Entry → Bool) (entry : Entry) : Bool :=
  paid entry && passes checks entry && exact entry

theorem seek_then_check (source : List Entry) (paid : Entry → Bool)
    (checks : List (Entry → Bool)) (exact : Entry → Bool)
    (index : Projection Entry) (necessary : index.tested ⊆ checks)
    (closedWindow : ∀ entry ∈ source, paid entry = true → index.uncertain entry = false) :
    (candidates source paid index).filter (accepts paid checks exact) =
      source.filter (accepts paid checks exact) := by
  unfold candidates
  apply (Mettapedia.Data.List.OrderedPrefilter.filter_filter_eq_iff _ _ _).mpr
  intro entry member accepted
  simp only [accepts, Bool.and_eq_true] at accepted
  have required : passes index.tested entry = true :=
    List.all_eq_true.mpr (fun check inProbe =>
      List.all_eq_true.mp accepted.1.2 check (necessary inProbe))
  rcases index.covers entry required with keyed | open_
  · simp [accepted.1.1, keyed]
  · rw [closedWindow entry member accepted.1.1] at open_
    contradiction

/-- Cost may choose either loan. It cannot change the observed answer list. -/
theorem loans_agree (source : List Entry) (paid : Entry → Bool)
    (checks : List (Entry → Bool)) (exact : Entry → Bool)
    (left right : Projection Entry)
    (leftNecessary : left.tested ⊆ checks) (rightNecessary : right.tested ⊆ checks)
    (leftClosed : ∀ entry ∈ source, paid entry = true → left.uncertain entry = false)
    (rightClosed : ∀ entry ∈ source, paid entry = true → right.uncertain entry = false) :
    (candidates source paid left).filter (accepts paid checks exact) =
      (candidates source paid right).filter (accepts paid checks exact) := by
  rw [seek_then_check source paid checks exact left leftNecessary leftClosed,
    seek_then_check source paid checks exact right rightNecessary rightClosed]

namespace Controls

def keySeven (entry : Nat × Nat) : Bool := entry.2 == 7
def sample : Projection (Nat × Nat) where
  tested := [keySeven]
  keyed := fun entry => entry.1 != 0 && keySeven entry
  uncertain := fun entry => entry.1 == 0
  covers := by
    intro entry h
    by_cases atZero : entry.1 = 0
    · right; simp [atZero]
    · left; simp [atZero, passes] at h ⊢
      exact h

def source : List (Nat × Nat) := [(0, 7), (1, 7), (2, 7), (3, 9)]
def later (entry : Nat × Nat) : Bool := decide (1 ≤ entry.1 ∧ entry.1 < 3)

theorem outside_open_keeps_both_occurrences :
    (candidates source later sample).filter (accepts later [keySeven] (fun _ => true)) =
      [(1, 7), (2, 7)] := by decide

theorem inside_open_cannot_be_ignored :
    (candidates source (fun _ => true) sample).filter
        (accepts (fun _ => true) [keySeven] (fun _ => true)) ≠
      source.filter (accepts (fun _ => true) [keySeven] (fun _ => true)) := by decide

end Controls

end Mettapedia.Algorithms.Retrieval.PlannedLoans
