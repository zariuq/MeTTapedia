module

public import Mettapedia.Algorithms.Retrieval.PrefixSearch
public import Mathlib.Data.List.Sort

/-! # Ordered postings on paid windows

The window is half-open in source coordinates. Binary limits select a range
of posting ranks, not a set of payloads. Selection preserves their order and
the number of times a source coordinate occurs in the posting. A later
append whose coordinates are beyond the window cannot add an observation
to that window. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.Retrieval.PostingWindows
open PrefixSearch

def scan (read : Nat → Int) (length : Nat) (lo hi : Int) : List Nat :=
  (List.range length).filter (fun rank => decide (lo ≤ read rank ∧ read rank < hi))

def slice (read : Nat → Int) (length : Nat) (lo hi : Int) : List Nat :=
  let first := lowerBound read lo 0 length
  let last := lowerBound read hi 0 length
  List.range' first (last - first)

private theorem limit_le (read : Nat → Int) (length : Nat) (cutoff : Int)
    (sorted : SortedTo read length) : lowerBound read cutoff 0 length ≤ length := by
  rw [lowerBound_eq_countBefore read length cutoff sorted, countBefore]
  simpa only [Finset.card_range] using
    Finset.card_le_card (Finset.filter_subset (fun j => read j < cutoff) (Finset.range length))

theorem before_limit (read : Nat → Int) (length : Nat) (cutoff : Int)
    (sorted : SortedTo read length) {i : Nat} (valid : i < length) :
    read i < cutoff ↔ i < lowerBound read cutoff 0 length := by
  rw [lowerBound_eq_countBefore read length cutoff sorted, countBefore]
  by_cases hit : read i < cutoff
  · simp only [hit, true_iff]
    have covered : Finset.range (i + 1) ⊆ (Finset.range length).filter (fun j => read j < cutoff) := by
      intro j hj
      have small := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), lt_of_le_of_lt (sorted j i (by omega) valid) hit⟩
    have count := Finset.card_le_card covered
    rw [Finset.card_range] at count
    omega
  · simp only [hit, false_iff, not_lt]
    have contained : (Finset.range length).filter (fun j => read j < cutoff) ⊆ Finset.range i := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨validJ, hitJ⟩
      apply Finset.mem_range.mpr
      by_contra! order
      exact hit (lt_of_le_of_lt (sorted i j order (Finset.mem_range.mp validJ)) hitJ)
    simpa only [Finset.card_range] using Finset.card_le_card contained

/-- Agreement is over the ordered ranks, not just a count or an extensional
set of values. The empty and inverted windows require no extra convention. -/
theorem slice_eq_scan (read : Nat → Int) (length : Nat) (lo hi : Int)
    (sorted : SortedTo read length) : slice read length lo hi = scan read length lo hi := by
  apply List.SortedLT.eq_of_mem_iff
  · exact List.sortedLT_range' _ _ Nat.one_ne_zero
  · exact (List.pairwise_lt_range.sublist List.filter_sublist).sortedLT
  intro i
  let first := lowerBound read lo 0 length
  let last := lowerBound read hi 0 length
  have upper := limit_le read length hi sorted
  simp only [slice, List.mem_range', scan, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Nat.one_mul]
  change (∃ j < last - first, i = first + j) ↔
    i < length ∧ lo ≤ read i ∧ read i < hi
  constructor
  · rintro ⟨j, small, at_⟩
    have bound : i < length := by dsimp [first, last] at *; omega
    have after : ¬ i < first := by omega
    have before : i < last := by omega
    exact ⟨bound, le_of_not_gt (fun tooLow =>
      after ((before_limit read length lo sorted bound).mp tooLow)),
      (before_limit read length hi sorted bound).mpr before⟩
  · rintro ⟨bound, after, before⟩
    have start : first ≤ i := le_of_not_gt (fun early =>
      (not_lt_of_ge after) ((before_limit read length lo sorted bound).mpr early))
    have stop : i < last := (before_limit read length hi sorted bound).mp before
    exact ⟨i - first, by omega, by omega⟩

theorem append_outside_window (before after : Nat → Int) (length extra : Nat) (lo hi : Int)
    (same : ∀ i < length, after i = before i)
    (late : ∀ i, length ≤ i → i < length + extra → hi ≤ after i) :
    scan after (length + extra) lo hi = scan before length lo hi := by
  unfold scan
  rw [List.range_add, List.filter_append]
  have suffix : ((List.range extra).map (length + ·)).filter
      (fun rank => decide (lo ≤ after rank ∧ after rank < hi)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i member
    rcases List.mem_map.mp member with ⟨k, hk, rfl⟩
    have valid := List.mem_range.mp hk
    simp only [decide_eq_true_eq]
    exact fun h => (not_lt_of_ge (late (length + k) (by omega) (by omega))) h.2
  rw [suffix, List.append_nil]
  apply List.filter_congr
  intro i hi'
  rw [same i (List.mem_range.mp hi')]

/-- Re-opening the same paid coordinates after a genuine suffix append
does not change the borrowed ranks. -/
theorem slice_append_outside_window (before suffix : Nat → Int) (length extra : Nat)
    (lo hi : Int) (sorted : SortedTo before length)
    (later : ∀ i < extra, hi ≤ suffix i)
    (sortedAppend : SortedTo (fun i => if i < length then before i else suffix (i - length))
      (length + extra)) :
    slice (fun i => if i < length then before i else suffix (i - length))
      (length + extra) lo hi = slice before length lo hi := by
  rw [slice_eq_scan _ _ _ _ sortedAppend, slice_eq_scan _ _ _ _ sorted]
  apply append_outside_window
  · intro i valid
    rw [ite_eq_left valid]
  · intro i past valid
    rw [ite_eq_right (not_lt_of_ge past)]
    exact later _ (by omega)

theorem equal_payloads_at_distinct_ranks :
    slice (fun i => if i < 2 then 4 else 7) 4 4 7 = [0, 1] := by decide +kernel

theorem reordered_posting_can_break_a_window :
    slice (fun i => if i = 0 then 7 else 4) 2 4 7 ≠
      scan (fun i => if i = 0 then 7 else 4) 2 4 7 := by decide +kernel

end Mettapedia.Algorithms.Retrieval.PostingWindows
