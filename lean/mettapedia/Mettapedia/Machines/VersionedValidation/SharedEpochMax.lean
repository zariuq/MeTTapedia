module

public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Exact maximum of marks issued by one clock

A footprint can hold many publication marks from one increasing clock.
Replacing its vector of marks by the maximum loses no evidence of a
rewrite. A new mark outruns every mark that existed at the read.

The footprint is fixed between the two observations. A changed import
itinerary or a rebound owner still needs its own observation. This
does not validate uncoordinated concurrent reads of a vector, and it
does not apply to a maximum of independent local counters.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Machines.VersionedValidation.SharedEpochMax

variable {Region : Type*} [DecidableEq Region]

structure State (Region : Type*) where
  issued : Nat
  version : Region → Nat

def State.Coherent (s : State Region) : Prop :=
  ∀ region, s.version region ≤ s.issued

def issue (s : State Region) (region : Region) : State Region :=
  ⟨s.issued + 1, Function.update s.version region (s.issued + 1)⟩

def replay : State Region → List Region → State Region
  | s, [] => s
  | s, region :: rest => replay (issue s region) rest

def stamp (watch : Finset Region) (s : State Region) : Nat :=
  watch.sup s.version

omit [DecidableEq Region] in
private theorem bounded (s : State Region) (ok : s.Coherent) (watch : Finset Region) :
    stamp watch s ≤ s.issued :=
  Finset.sup_le fun region _ => ok region

private theorem issue_coherent (s : State Region) (ok : s.Coherent) (region : Region) :
    (issue s region).Coherent := by
  intro key
  by_cases same : key = region
  · simp [issue, same]
  · simp [issue, Function.update_of_ne same, Nat.le_succ_of_le (ok key)]

private theorem issue_mono (s : State Region) (ok : s.Coherent) (region key : Region) :
    s.version key ≤ (issue s region).version key := by
  by_cases same : key = region
  · subst key
    simpa [issue] using Nat.le_succ_of_le (ok region)
  · simp [issue, Function.update_of_ne same]

theorem replay_mono (s : State Region) (ok : s.Coherent) (edits : List Region) (key : Region) :
    s.version key ≤ (replay s edits).version key := by
  induction edits generalizing s with
  | nil => exact le_rfl
  | cons region rest ih =>
    exact (issue_mono s ok region key).trans (ih _ (issue_coherent s ok region))

theorem replay_stamp_mono (s : State Region) (ok : s.Coherent) (edits : List Region)
    (watch : Finset Region) :
    stamp watch s ≤ stamp watch (replay s edits) :=
  Finset.sup_le fun key member =>
    (replay_mono s ok edits key).trans (Finset.le_sup member)

theorem stamp_union (left right : Finset Region) (s : State Region) :
    stamp (left ∪ right) s = max (stamp left s) (stamp right s) :=
  Finset.sup_union

theorem unwatched_issue (s : State Region) (watch : Finset Region) (edit : Region)
    (outside : edit ∉ watch) :
    stamp watch (issue s edit) = stamp watch s := by
  apply Finset.sup_congr rfl
  intro key member
  have distinct : key ≠ edit := by rintro rfl; exact outside member
  simp [issue, Function.update_of_ne distinct]

theorem watched_issue (s : State Region) (ok : s.Coherent) (watch : Finset Region)
    (edit : Region) (inside : edit ∈ watch) :
    stamp watch s < stamp watch (issue s edit) := by
  have member : (issue s edit).version edit ≤ stamp watch (issue s edit) :=
    Finset.le_sup inside
  have newest : s.issued + 1 ≤ stamp watch (issue s edit) := by simpa [issue] using member
  exact lt_of_le_of_lt (bounded s ok watch) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) newest)

/-- This checks the endpoint of any finite committed schedule, not just one
edit. Rewriting a watched prefix and then restoring its contents still
invalidates the original observation. -/
theorem replay_same_iff_no_watched_edit (s : State Region) (ok : s.Coherent)
    (watch : Finset Region) (edits : List Region) :
    stamp watch (replay s edits) = stamp watch s ↔
      ∀ edit ∈ edits, edit ∉ watch := by
  induction edits generalizing s with
  | nil => simp [replay]
  | cons edit rest ih =>
    have nextOk := issue_coherent s ok edit
    by_cases inside : edit ∈ watch
    · have changed : stamp watch s < stamp watch (replay s (edit :: rest)) :=
        (watched_issue s ok watch edit inside).trans_le
          (replay_stamp_mono (issue s edit) nextOk rest watch)
      constructor
      · intro same
        exact False.elim ((ne_of_lt changed) same.symm)
      · intro quiet
        exact False.elim (quiet edit (List.mem_cons_self) inside)
    · simp only [replay]
      rw [← unwatched_issue s watch edit inside, ih (issue s edit) nextOk]
      constructor
      · intro tail key present
        rcases List.mem_cons.mp present with rfl | inRest
        · exact inside
        · exact tail key inRest
      · intro quiet key present
        exact quiet key (List.mem_cons_of_mem _ present)

section Controls

theorem an_independent_counter_can_move_beneath_the_max :
    let before : State Nat := ⟨10, fun k => if k = 0 then 10 else 1⟩
    let localBump : State Nat := ⟨10, fun k => if k = 0 then 10 else 2⟩
    stamp ({0, 1} : Finset Nat) before = stamp {0, 1} localBump ∧
      before.version 1 ≠ localBump.version 1 := by
  decide_cbv

theorem unrelated_edits_do_not_expire_the_projection :
    let before : State Nat := ⟨10, fun k => if k = 0 then 10 else 1⟩
    stamp ({0, 1} : Finset Nat) (replay before [3, 5]) = stamp {0, 1} before ∧
      stamp ({0, 1} : Finset Nat) (replay before [3, 1, 5]) ≠ stamp {0, 1} before := by
  decide_cbv

end Controls
end Mettapedia.Machines.VersionedValidation.SharedEpochMax
