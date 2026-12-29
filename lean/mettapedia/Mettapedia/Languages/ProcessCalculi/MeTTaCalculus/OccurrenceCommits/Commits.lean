module

meta import Mettapedia.Tools.ExposedRepr
public import Mettapedia.Languages.ProcessCalculi.OccurrenceCommits.Store

/-!
# Reading, taking and observing an occurrence

`Controls` uses natural-number identities and three atoms. A reader and a taker of one
occurrence are both enabled at a one-occurrence store (`reader_enabled`, `taker_enabled`); a
commit that reads and takes one occurrence is not (`read_take_same_not_enabled`); the absence
read of a region holds at a store without it and fails once one occurrence is added
(`absence_holds_empty`, `absence_not_framed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

namespace Controls

/-- Three atoms. -/
inductive Atom where
  | tok
  | lock
  | out
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.Atom

open Atom

/-- Occurrence `0` is a token, `1` a lock, everything else an output. -/
def label : ℕ → Atom
  | 0 => tok
  | 1 => lock
  | _ => out

/-- Read the token. -/
def reader : Commit ℕ Atom := ⟨∅, {0}, {5}, []⟩

/-- Take the token. -/
def taker : Commit ℕ Atom := ⟨{0}, ∅, {6}, []⟩

/-- Read and take the same token. -/
def readTakeSame : Commit ℕ Atom := ⟨{0}, {0}, {7}, []⟩

/-- The region of locks. -/
def isLock : Atom → Bool
  | lock => true
  | _ => false

/-- Add an output when no lock is present. -/
def unlessLocked : Commit ℕ Atom := ⟨∅, ∅, {8}, [⟨isLock, ∅⟩]⟩

theorem reader_enabled : Enabled label {0} reader where
  taken_subset := by decide
  kept_subset := by decide
  apart := by decide
  fresh := by decide
  queries_hold := by simp [reader]

theorem taker_enabled : Enabled label {0} taker where
  taken_subset := by decide
  kept_subset := by decide
  apart := by decide
  fresh := by decide
  queries_hold := by simp [taker]

/-- Negative identification control: one occurrence cannot be both read and taken. -/
theorem read_take_same_not_enabled (store : Finset ℕ) : ¬ Enabled label store readTakeSame :=
  fun enabled => by
    have := enabled.apart
    simp [readTakeSame] at this

/-- Positive absence control: the absence read holds at a store without a lock. -/
theorem absence_holds_empty : Enabled label {0} unlessLocked where
  taken_subset := by decide
  kept_subset := by decide
  apart := by decide
  fresh := by decide
  queries_hold := by
    intro read member
    simp only [unlessLocked, List.mem_singleton] at member
    subst member
    decide

/-- **Negative frame control**: adding a lock to the store disables the absence read. The frame
law fails for predicate queries. -/
theorem absence_not_framed : ¬ Enabled label ({0} ∪ {1}) unlessLocked := fun enabled => by
  have holds := enabled.queries_hold ⟨isLock, ∅⟩ (by simp [unlessLocked])
  revert holds
  decide

/-- The positive commits do obey the frame law: the reader stays enabled with the lock added. -/
theorem reader_framed : Enabled label ({0} ∪ {1}) reader :=
  reader_enabled.frame_of_positive rfl (by decide)

/-! ### Positive, monotone, writes -/

/-- **Positive control**: the reader has no predicate query. -/
theorem reader_positive : reader.Positive := rfl

/-- **Negative control**: the lock-absence commit has a predicate query, so it is not positive. -/
theorem unlessLocked_not_positive : ¬ unlessLocked.Positive := by
  simp [Commit.Positive, unlessLocked]

/-- **Positive control**: the reader takes nothing and has no predicate query: it is monotone. -/
theorem reader_monotone : reader.Monotone := ⟨rfl, rfl⟩

/-- **Negative control**: the taker has no predicate query but takes the token. -/
theorem taker_not_monotone : ¬ taker.Monotone := by
  simp [Commit.Monotone, taker]

/-- **Negative control**: the lock-absence commit takes nothing but has a predicate query. -/
theorem unlessLocked_not_monotone : ¬ unlessLocked.Monotone := by
  simp [Commit.Monotone, unlessLocked]

/-- **Positive control**: making a lock (occurrence `1`) writes the lock region. -/
theorem makeLock_writes_lock : Writes label (Commit.makeOne 1 : Commit ℕ Atom) isLock := by decide

/-- **Negative control**: the taker takes a token and makes an output; it writes nothing in the
lock region. -/
theorem taker_not_writes_lock : ¬ Writes label taker isLock := by decide

/-! ### The fold view, concretely -/

/-- The region of outputs. -/
def isOutput : Atom → Bool
  | out => true
  | _ => false

/-- **Uniqueness, positive**: at `{0, 1}` the lock region has exactly one match. -/
theorem lock_region_unique : ∃ o, regionOf label ({0, 1} : Finset ℕ) isLock = {o} :=
  ⟨1, by decide⟩

/-- **Uniqueness, negative**: at `{0, 5, 6}` the output region has two matches; its bag has size
two, not one. -/
theorem output_region_not_unique : ¬ ∃ o, regionOf label ({0, 5, 6} : Finset ℕ) isOutput = {o} :=
  (exists_regionOf_eq_singleton_iff label _ _).not.mpr (by decide)

/-- **A count as a fold of the bag**: summing one per label of the output region's bag gives the
count two, the size of the region. -/
theorem output_count_by_fold :
    ((matchBag label ({0, 5, 6} : Finset ℕ) isOutput).map fun _ => (1 : ℕ)).sum = 2 ∧
      (regionOf label ({0, 5, 6} : Finset ℕ) isOutput).card = 2 := by
  decide

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
