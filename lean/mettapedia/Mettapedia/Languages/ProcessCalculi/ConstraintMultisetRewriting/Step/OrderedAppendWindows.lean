module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OrderedStore

/-!
# Positional reads across append-only publication

The calculus can observe a set of atoms while its delta engine uses the
insertion ordinals of a log. The ordinal belongs to an occurrence, not to
its term. These two observations have different representation laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.OrderedStore

variable {A : Type*}

/-- Select occurrences at or above the floor and strictly below the ceiling. -/
def window (test : A → Bool) (floor ceiling : Nat) (slots : List (A × Nat)) :
    List (A × Nat) :=
  slots.filter fun (term, slot) => decide (floor ≤ slot ∧ slot < ceiling) && test term

theorem window_after_append [DecidableEq A] (entry added : List A)
    (test : A → Bool) (floor ceiling : Nat) :
    window test floor ceiling ((publish entry ⟨[], [], added⟩).zipIdx) =
      window test floor ceiling entry.zipIdx ++
      window test floor ceiling (added.zipIdx entry.length) := by
  simp only [append_only, List.zipIdx_append, Nat.zero_add, window, List.filter_append]

/-- A reader already limited to the old occurrence prefix can finish after
the append without reading a new occurrence or losing any old duplicates. -/
theorem window_pinned_prefix [DecidableEq A] (entry added : List A)
    (test : A → Bool) (floor ceiling : Nat) (pinned : ceiling ≤ entry.length) :
    window test floor ceiling ((publish entry ⟨[], [], added⟩).zipIdx) =
      window test floor ceiling entry.zipIdx := by
  rw [window_after_append]
  have empty : window test floor ceiling (added.zipIdx entry.length) = [] := by
    rw [window, List.filter_eq_nil_iff]
    rintro ⟨term, slot⟩ occurrence
    have later := List.le_snd_of_mem_zipIdx occurrence
    have beyond : ¬ slot < ceiling := by omega
    simp [beyond]
  rw [empty, List.append_nil]

/-- The next delta starts at the old ceiling. Even when old and new
occurrences carry equal atoms, it reads just the newly issued positions. -/
theorem window_at_delta [DecidableEq A] (entry added : List A)
    (test : A → Bool) (ceiling : Nat) :
    window test entry.length ceiling ((publish entry ⟨[], [], added⟩).zipIdx) =
      window test entry.length ceiling (added.zipIdx entry.length) := by
  rw [window_after_append]
  have empty : window test entry.length ceiling entry.zipIdx = [] := by
    rw [window, List.filter_eq_nil_iff]
    rintro ⟨term, slot⟩ occurrence
    have old := List.snd_lt_of_mem_zipIdx occurrence
    have below : ¬ entry.length ≤ slot := by simpa using Nat.not_le.mpr old
    simp [below]
  rw [empty, List.nil_append]

theorem window_retains_equal_copies :
    window (fun _ : Nat => true) 0 2 ((publish [7, 7] ⟨[], [], [7]⟩).zipIdx) =
      [(7, 0), (7, 1)] ∧
    window (fun _ : Nat => true) 2 3 ((publish [7, 7] ⟨[], [], [7]⟩).zipIdx) =
      [(7, 2)] := by decide

/-- A bag-preserving rebuild may move a new atom into the old prefix.
There is no valid positional delta if the rebuild forgets the old ordinals. -/
theorem permutation_is_not_ordinal_preservation :
    [0, 1].Perm ([1, 0] : List Nat) ∧
    window (fun n : Nat => n == 1) 1 2 ([0, 1] : List Nat).zipIdx ≠
      window (fun n : Nat => n == 1) 1 2 ([1, 0] : List Nat).zipIdx := by
  exact ⟨List.Perm.swap _ _ _, by decide⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.OrderedStore
