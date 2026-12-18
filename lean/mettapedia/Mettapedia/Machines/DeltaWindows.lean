module

public import Mettapedia.Machines.SemiNaiveInsertSaturation
import Mathlib.Data.Finset.Max

/-!
# Disjoint premise windows for semi-naive joins

A join can begin at any occurrence of a recently added fact. To avoid
enumerating one ground match at several entries, constrain every earlier
premise to the old snapshot. Position refers to the written list of reads,
independently of the order in which an index plan probes those reads.
Repeated premises need no distinctness assumption on the facts they read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RecursiveInsert.SemiNaive

open Mettapedia.Logic

variable {α : Type} [DecidableEq α] (s : State α) (reads : List α)

/-- The entry reads the delta, earlier positions read the old snapshot
and later positions may use the entire current snapshot. -/
def window (entry position : Nat) : Finset α :=
  if position = entry then s.delta
  else if position < entry then s.known \ s.delta
  else s.known

def entries : Finset (Fin reads.length) :=
  Finset.univ.filter fun i => ∀ j : Fin reads.length, reads[j] ∈ window s i j

/-- Characterize a successful entry by its index in the original premise
list. Neither the order of the fact type nor the order of the probes matters. -/
theorem mem_entries (within : s.delta ⊆ s.known) (i : Fin reads.length) :
    i ∈ entries s reads ↔ reads.toFinset ⊆ s.known ∧ reads[i] ∈ s.delta ∧
      ∀ j : Fin reads.length, reads[j] ∈ s.delta → i ≤ j := by
  simp only [entries, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro test
    refine ⟨?_, by simpa [window] using test i, ?_⟩
    · intro x present
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp present)
      have found := test j
      unfold window at found
      split at found
      · exact within found
      · split at found
        · exact (Finset.mem_sdiff.mp found).1
        · exact found
    · intro j recent
      by_contra later
      have earlier : j.val < i.val := lt_of_not_ge later
      have h := test j
      rw [window, ite_eq_right (Nat.ne_of_lt earlier), ite_eq_left earlier] at h
      exact (Finset.mem_sdiff.mp h).2 recent
  · rintro ⟨known, pivot, first⟩ j
    have oldOrNew := known (List.mem_toFinset.mpr (List.get_mem reads j))
    by_cases same : j = i
    · subst j
      simpa [window] using pivot
    rw [window, ite_eq_right (mt Fin.ext same)]
    split
    · next earlier =>
        exact Finset.mem_sdiff.mpr ⟨oldOrNew, fun recent => not_le_of_gt earlier (first j recent)⟩
    · exact oldOrNew

/-- Once empty-premise rules have been seeded, each enabled ground match
with at least one new read is visited at exactly one entry. -/
theorem entries_exact (within : s.delta ⊆ s.known) :
    (∃ i, entries s reads = {i}) ↔
      reads.toFinset ⊆ s.known ∧ ∃ x ∈ reads, x ∈ s.delta := by
  constructor
  · rintro ⟨i, single⟩
    have h := (mem_entries s reads within i).mp (by simp [single])
    exact ⟨h.1, reads[i], List.get_mem reads i, h.2.1⟩
  · rintro ⟨known, x, used, recent⟩
    let fresh := Finset.univ.filter fun j : Fin reads.length => reads[j] ∈ s.delta
    have present : fresh.Nonempty := by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp used
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, recent⟩⟩
    let i := fresh.min' present
    have pivot : reads[i] ∈ s.delta := (Finset.mem_filter.mp (fresh.min'_mem present)).2
    have first : ∀ j : Fin reads.length, reads[j] ∈ s.delta → i ≤ j :=
      fun j h => fresh.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine ⟨i, ?_⟩
    ext j
    rw [mem_entries s reads within, Finset.mem_singleton]
    constructor
    · rintro ⟨_, recent', first'⟩
      exact le_antisymm (first' i pivot) (first j recent')
    · rintro rfl
      exact ⟨known, pivot, first⟩

/-- A seed with no reads has a single route. A match with reads is
visited once for each successful entry. -/
def visits : Nat :=
  if reads.isEmpty then 1 else (entries s reads).card

/-- At every enabled ground match this count is independent of the order
and multiplicity of the read list. The chosen entry need not be. -/
theorem visits_exact (within : s.delta ⊆ s.known) (r : LP.PropRule α)
    (layout : reads.toFinset = r.premises) (enabled : r.premises ⊆ s.known) :
    visits s reads = if hot r s.delta then 1 else 0 := by
  by_cases empty : reads = []
  · have h : hot r s.delta := Or.inl (by simp [← layout, empty])
    simp [empty, visits, h]
  have supply : reads.toFinset ⊆ s.known := layout ▸ enabled
  have active : hot r s.delta ↔ ∃ x ∈ reads, x ∈ s.delta := by
    simp [hot, ← layout, empty]
  rw [visits, ite_eq_right (by simpa using empty)]
  split
  · next recent =>
      obtain ⟨i, single⟩ := (entries_exact s reads within).mpr ⟨supply, active.mp recent⟩
      simp [single]
  · next cold =>
      apply Finset.card_eq_zero.mpr
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i entered => cold ?_
      exact active.mpr ⟨reads[i], List.get_mem reads i,
        ((mem_entries s reads within i).mp entered).2.1⟩

/-- Both positions read the same new fact. Letting both start the join
without the old-snapshot check would count this ground match twice. -/
theorem repeated_delta_read :
    let s : State Nat := ⟨{4}, {4}⟩
    let reads := [4, 4]
    (Finset.univ.filter fun i : Fin reads.length => reads[i] ∈ s.delta).card = 2 ∧
      entries s reads = {0} := by
  decide +kernel

#print axioms mem_entries
#print axioms entries_exact
#print axioms visits_exact
#print axioms repeated_delta_read

end Mettapedia.Machines.RecursiveInsert.SemiNaive
