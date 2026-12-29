module

public import Mettapedia.Machines.Cursor.RigidPosting
public import Mettapedia.Machines.Step.RegionStamps
public import Mettapedia.Machines.Step.StampValidation

/-!
# An answer is kept until something it looked at is written

A question is put to a store through an index. The index offers every stored
atom that can meet the question, and perhaps more (`RigidPosting.candidate`,
`RigidPosting.matches_candidate`). What the index would offer is therefore a
region of the store that contains everything the answer can depend on.

* `question_kept`: while nothing was written into that region, every answer
  that depends on the meeting occurrences alone is the one found before. One
  comparison of stamps replaces asking again. The occurrences are pairs of a
  slot and an atom, so equal copies count.
* `whole_space_stamp`: one number for the whole space is the same law with the
  region "everything". It is right, and it says no more than that nothing at
  all was written: a step's own writes move it.
* `reads_must_be_looked_at`: a step that takes one atom and reads another has
  to look at both. Each atom it takes can still be there, no absence can be
  asked for, and the step is not enabled, because the atom it read is gone.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Step.KeptQuestion

open Mettapedia.Machines.Cursor.RigidPosting (Admissible Projection candidate Matches matches_candidate)
open Mettapedia.Machines.Cursor.TermPathPosting (Term)

/-- A question answered through an index keeps its answer while no atom was
written that the index would have offered it. -/
theorem question_kept [DecidableEq (ℕ × Term)] {meets : ℕ → ℕ → Prop} {p : Projection}
    (licence : Admissible meets p) (q : Term) (ws : List (RegionStamps.Write (ℕ × Term))) (t : ℕ)
    (unchanged : RegionStamps.stamp (fun k => candidate p q k.2 = true) ws ≤ t)
    {A : Type*} (answer : Finset (ℕ × Term) → A)
    (only : ∀ s s' : Finset (ℕ × Term),
      (∀ k, Matches meets q k.2 → (k ∈ s ↔ k ∈ s')) → answer s = answer s') :
    answer (RegionStamps.content ws) = answer (RegionStamps.content (ws.take t)) :=
  (RegionStamps.condition_holds_of_stamp_le (fun k => candidate p q k.2 = true) ws t unchanged
    (fun s => answer s = answer (RegionStamps.content (ws.take t)))
    (fun s s' h => by rw [only s s' fun k m => h k (matches_candidate licence m)])).mpr rfl

/-- One number for the whole space says only that nothing at all was written. -/
theorem whole_space_stamp {K : Type*} (ws : List (RegionStamps.Write K)) (t : ℕ) :
    RegionStamps.stamp (fun _ => True) ws ≤ t ↔ ws.length ≤ t := by
  rw [RegionStamps.stamp_le_iff_quiet, ← List.drop_eq_nil_iff]
  constructor
  · intro none
    cases h : ws.drop t with
    | nil => rfl
    | cons w rest => exact absurd trivial (none w (by simp [h]))
  · intro none w member
    simp [none] at member

/-- Looking at the taken atoms alone is not enough. Atom `1` was read and is
gone; the step takes atom `2`, which is there, and is not enabled. -/
theorem reads_must_be_looked_at :
    let store := StampValidation.run [.add 1, .add 2, .remove 0]
      (Mettapedia.Machines.Cursor.StampedSnapshots.empty : _)
    let step : StampValidation.Branch ℕ := ⟨[0], [1], fun _ => False, 0, 2⟩
    (∀ id ∈ step.takes, StampValidation.Alive store id) ∧
      ¬ (StampValidation.firing store step).Enabled (StampValidation.live store) := by
  refine ⟨fun id member => ?_, fun enabled => ?_⟩
  · have : id = 1 := by simpa using member
    subst this
    exact ⟨⟨2, 2, none⟩, by decide, rfl⟩
  · have := enabled.2.1 1 (by decide)
    revert this
    decide

end Mettapedia.Machines.Step.KeptQuestion
