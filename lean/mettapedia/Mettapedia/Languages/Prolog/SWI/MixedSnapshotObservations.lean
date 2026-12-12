module

public import Mettapedia.Languages.Prolog.SWI.StockSnapshotObstruction

/-!
# Retained entry observations and live observations in one computation

An entry observation can retain an already selected alternative while
execution still needs a current value for a newly reached occurrence.
This family allows entry and current values to vary independently. The
continuation gets the entry observation and may make adaptive current
lookups. Under that interface, both sources of information are necessary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Prolog.SWI.MixedSnapshotObservations

open Mettapedia.Machines.ReadOnlyQuery
open StockSnapshotObstruction (answersAt unread_key_obstruction captureSuffix capture_suffix_exact)

universe u v
variable {Key : Type u} {Saved : Type v}

/-- The answer exposes which keys passed an entry test and which pass a
current test, with both lists in their original order. -/
def Correct (entryKeys currentKeys : List Key) (prepare : Program Key Bool Saved)
    (resume : Observation Key Bool Saved → Program Key Bool (List Key × List Key)) : Prop :=
  ∀ entry current, (run current (resume (run entry prepare))).answer =
    (answersAt entryKeys entry, answersAt currentKeys current)

theorem coverage [DecidableEq Key]
    {entryKeys currentKeys : List Key} {prepare : Program Key Bool Saved}
    {resume : Observation Key Bool Saved → Program Key Bool (List Key × List Key)}
    (correct : Correct entryKeys currentKeys prepare resume) (entry current : Key → Bool) :
    entryKeys ⊆ (run entry prepare).reads.map Prod.fst ∧
      currentKeys ⊆ (run current (resume (run entry prepare))).reads.map Prod.fst := by
  constructor
  · intro key needed
    by_contra missing
    obtain ⟨rival, indistinguishable, different⟩ :=
      unread_key_obstruction entryKeys prepare entry key needed missing
    apply different
    have same := congrArg (fun saved => (run current (resume saved)).answer.1) indistinguishable
    exact (congrArg Prod.fst (correct entry current)).symm.trans
      (same.trans (congrArg Prod.fst (correct rival current)))
  · intro key needed
    by_contra missing
    obtain ⟨rival, indistinguishable, different⟩ :=
      unread_key_obstruction currentKeys (resume (run entry prepare)) current key needed missing
    apply different
    have same := congrArg (fun observed => observed.answer.2) indistinguishable
    exact (congrArg Prod.snd (correct entry current)).symm.trans
      (same.trans (congrArg Prod.snd (correct entry rival)))

/-- Independent keys require coverage of both versions, even when the same
key occurs in both lists. This counts lookups under the stated interface. -/
theorem lower_bound [DecidableEq Key]
    {entryKeys currentKeys : List Key} {prepare : Program Key Bool Saved}
    {resume : Observation Key Bool Saved → Program Key Bool (List Key × List Key)}
    (correct : Correct entryKeys currentKeys prepare resume)
    (entryDistinct : entryKeys.Nodup) (currentDistinct : currentKeys.Nodup)
    (entry current : Key → Bool) :
    entryKeys.length ≤ (run entry prepare).reads.length ∧
      currentKeys.length ≤ (run current (resume (run entry prepare))).reads.length := by
  obtain ⟨old, live⟩ := coverage correct entry current
  exact ⟨by simpa only [List.length_map] using entryDistinct.length_le_of_subset old,
    by simpa only [List.length_map] using currentDistinct.length_le_of_subset live⟩

def keepAndRead (currentKeys : List Key) (saved : Observation Key Bool (List Key)) :
    Program Key Bool (List Key × List Key) :=
  bind (captureSuffix currentKeys) fun keys => .pure (saved.answer, keys)

theorem keepAndRead_correct (entryKeys currentKeys : List Key) :
    Correct entryKeys currentKeys (captureSuffix entryKeys) (keepAndRead currentKeys) := by
  intro entry current
  simp only [keepAndRead, run_bind, capture_suffix_exact, run]

/-- Capturing the entry observations and querying the current ones
attains both lookup bounds. -/
theorem keepAndRead_cost (entryKeys currentKeys : List Key) (entry current : Key → Bool) :
    (run entry (captureSuffix entryKeys)).reads.length = entryKeys.length ∧
      (run current (keepAndRead currentKeys (run entry (captureSuffix entryKeys)))).reads.length =
        currentKeys.length := by
  simp [keepAndRead, run_bind, capture_suffix_exact, samples, run]

#print axioms coverage
#print axioms lower_bound
#print axioms keepAndRead_correct
#print axioms keepAndRead_cost

end Mettapedia.Languages.Prolog.SWI.MixedSnapshotObservations
