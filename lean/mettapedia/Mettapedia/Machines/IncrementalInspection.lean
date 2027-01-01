module

public import Mettapedia.Machines.InspectionBound
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Updating adaptive computations after semantic edits

The address space describes observations, including misses, the order
of alternatives, permissions and the code actually executed. Programs
may ask the next question as a function of any earlier answer. Changes
to source text are inputs to such programs, as are changes to providers.

Updating an exact reverse index requires consulting only the lists for
the changed keys. The resulting jobs are precisely the jobs whose
complete observations change. Their final answers may coincide. No
lower bound on doing a particular computation again follows from this.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IncrementalInspection

open ReadOnlyQuery

variable {Job Key Word Answer : Type}

structure Snapshot (Job Key Word Answer : Type) where
  results : Job → Observation Key Word Answer
  users : Key → Finset Job

def Uses (r : Observation Key Word Answer) (k : Key) := k ∈ r.reads.map Prod.fst

variable (jobs : Finset Job) (build : Job → Program Key Word Answer)
  {old new : Key → Word} {before : Snapshot Job Key Word Answer}

structure Describes (input : Key → Word) (snap : Snapshot Job Key Word Answer) : Prop where
  correct : ∀ j ∈ jobs, snap.results j = run input (build j)
  exact : ∀ k j, j ∈ snap.users k ↔ j ∈ jobs ∧ Uses (snap.results j) k

variable [DecidableEq Key] [DecidableEq Job]

def fresh (input : Key → Word) : Snapshot Job Key Word Answer where
  results j := run input (build j)
  users k := jobs.filter fun j => k ∈ (run input (build j)).reads.map Prod.fst

omit [DecidableEq Job] in
theorem fresh_correct (input : Key → Word) : Describes jobs build input (fresh jobs build input) :=
  ⟨fun _ _ => rfl, fun _ _ => Finset.mem_filter⟩

def affected (before : Snapshot Job Key Word Answer) (changed : Finset Key) :=
  changed.biUnion before.users

/-- All changes in an observation, even when cancellation in a later
calculation hides the change from the final answer. -/
def Edits (a b : Key → Word) (changed : Finset Key) :=
  ∀ k, k ∈ changed ↔ a k ≠ b k

variable {changed : Finset Key}

omit [DecidableEq Key] in
theorem affected_iff (prior : Describes jobs build old before) (delta : Edits old new changed)
    (j : Job) :
    j ∈ affected before changed ↔ j ∈ jobs ∧ run old (build j) ≠ run new (build j) := by
  constructor
  · intro touched
    obtain ⟨k, edit, used⟩ := Finset.mem_biUnion.mp touched
    obtain ⟨present, read⟩ := (prior.exact k j).mp used
    rw [prior.correct _ present] at read
    obtain ⟨pair, recorded, rfl⟩ := List.mem_map.mp read
    refine ⟨present, fun same => (delta _).mp edit ?_⟩
    exact (run_agrees old (build j) pair recorded).trans
      (run_agrees new (build j) pair (same ▸ recorded)).symm
  · rintro ⟨present, different⟩
    by_contra absent
    apply different
    symm
    apply run_eq_of_agrees
    intro pair recorded
    have unchanged : old pair.1 = new pair.1 := by
      by_contra ne
      apply absent
      refine Finset.mem_biUnion.mpr ⟨pair.1, (delta _).mpr ne, (prior.exact _ _).mpr ⟨present, ?_⟩⟩
      rw [prior.correct _ present]
      exact List.mem_map_of_mem recorded
    exact unchanged.symm.trans (run_agrees old (build j) pair recorded)

def refresh (before : Snapshot Job Key Word Answer) (new : Key → Word) (changed : Finset Key) :
    Snapshot Job Key Word Answer :=
  let work := affected before changed
  let result := fun j => if j ∈ work then run new (build j) else before.results j
  { results := result
    users := fun k => (before.users k \ work) ∪
      work.filter fun j => k ∈ (result j).reads.map Prod.fst }

theorem updated (prior : Describes jobs build old before) (delta : Edits old new changed) :
    Describes jobs build new (refresh build before new changed) := by
  constructor
  · intro j member
    change (if j ∈ affected before changed then _ else _) = _
    split
    · rfl
    · rename_i no
      exact (prior.correct j member).trans
        (by by_contra ne; exact no ((affected_iff jobs build prior delta j).mpr ⟨member, ne⟩))
  · intro k j
    by_cases inWork : j ∈ affected before changed
    · have present := ((affected_iff jobs build prior delta j).mp inWork).1
      simp [refresh, inWork, present, Uses]
    · simpa [refresh, inWork, Uses] using prior.exact k j

omit [DecidableEq Key] in
/-- The lower bound concerns results whose old observation cannot be
retained untouched. Patching an entry is one way of changing it. -/
theorem least_changes (prior : Describes jobs build old before) (delta : Edits old new changed)
    (patched : Job → Observation Key Word Answer) (touched : Finset Job)
    (valid : ∀ j ∈ jobs, patched j = run new (build j))
    (kept : ∀ j ∉ touched, patched j = before.results j) :
    affected before changed ⊆ touched := by
  intro j hit
  obtain ⟨live, different⟩ := (affected_iff jobs build prior delta j).mp hit
  by_contra notTouched
  exact different ((prior.correct j live).symm.trans ((kept j notTouched).symm.trans (valid j live)))

omit [DecidableEq Key] in
theorem answer_change (prior : Describes jobs build old before) (delta : Edits old new changed)
    {j : Job} (member : j ∈ jobs)
    (different : (run old (build j)).answer ≠ (run new (build j)).answer) :
    j ∈ affected before changed :=
  (affected_iff jobs build prior delta j).mpr
    ⟨member, fun eq => different (congrArg Observation.answer eq)⟩

omit [DecidableEq Key] in
/-- Count reverse-index entries traversed separately from distinct
jobs. One job can occur in many lists. -/
theorem posting_bound (before : Snapshot Job Key Word Answer) (changed : Finset Key) :
    (affected before changed).card ≤ ∑ k ∈ changed, (before.users k).card := by
  exact Finset.card_biUnion_le

end Mettapedia.Machines.IncrementalInspection
