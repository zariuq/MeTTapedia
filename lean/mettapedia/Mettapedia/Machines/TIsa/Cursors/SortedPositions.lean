module

public import Mettapedia.Machines.Step.SeekerJoin
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Positions in a sorted list as the bounds of a seeker

A reader of a sorted array keeps a position; a reader of a seeker keeps a bound.
`StandsFor keys pos b` says when these are the same state: the entries from `pos`
on are exactly the entries that `b` still admits.

* `ofSorted`: a weakly ascending list is a seeker of the keys that occur in it. Its
  search answers the first admitted entry.
* `seek_of_standsFor`: where `pos` stands for `b`, that search answers the entry at
  `pos`, and answers nothing exactly at the end of the list.
* `standsFor_next_iff`, `StandsFor.next`: once the entry `k` at `pos` has been read,
  `pos + 1` stands for `gt k` exactly when the following entry, if there is one, is
  larger. In a strictly ascending list this holds at every position.
* `drain_of_standsFor`: in a strictly ascending list a drain is the rest of the list.
* `exists_standsFor`, `StandsFor.unique`: in a weakly ascending list every bound has one
  position. This says that the position exists. To find it costs a search, which nothing
  here performs or prices.
* `drains_iff_ascends`: reading a list front to back is the drain of some seeker of its
  entries exactly when the list strictly ascends.

So a reader by position of a list with repeated or unsorted entries is no reader of a
seeker of the entries. It is one once the key says more than the entry:

* `occurrences_ascend_iff`: the pairs (entry, position), in lexicographic order, strictly
  ascend exactly when the entries weakly ascend. Equal entries are then different keys.
* the positions alone, `List.range`, strictly ascend for every list.

Changing the keys changes what is observed. `Controls.three_observations` compares two
lists of equal entries as sets of values, as sets of tagged entries and as bags, and gets
one, two and six answers.

Everything is about one list that does not change. `Controls.changed_list` shows what a
kept position, and a kept bound, mean after an insertion.

Positive examples: `Controls.sorted_drain`, `Controls.repeated_as_occurrences`.
Negative examples: `Controls.repeated_entry` and `Controls.unsorted_entry`, each with two
entries; `ascends_of_short` shows that no shorter list fails. `Controls.unknown_position`:
a reader at the front does not answer a search from a given key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open Step (Bound Seeker)

variable {K : Type*} [LinearOrder K]

/-- Position `pos` of `keys` stands for the bound `b`: the entries `b` admits are exactly
the ones from `pos` on. -/
def StandsFor (keys : List K) (pos : ℕ) (b : Bound K) : Prop :=
  ∀ i, ∀ inside : i < keys.length, b.admits keys[i] ↔ pos ≤ i

/-- The front of a list stands for the bound that admits everything. -/
theorem standsFor_all (keys : List K) : StandsFor keys 0 .all :=
  fun i _ => ⟨fun _ => i.zero_le, fun _ => trivial⟩

/-- A bound has at most one position up to the length of the list. -/
theorem StandsFor.unique {keys : List K} {p q : ℕ} {b : Bound K} (first : StandsFor keys p b)
    (second : StandsFor keys q b) (pInside : p ≤ keys.length) (qInside : q ≤ keys.length) : p = q := by
  have least {p q : ℕ} (first : StandsFor keys p b) (second : StandsFor keys q b)
      (qInside : q ≤ keys.length) : q ≤ p := by
    by_contra later
    have inside : p < keys.length := by omega
    exact later ((second p inside).mp ((first p inside).mpr le_rfl))
  exact le_antisymm (least second first pInside) (least first second qInside)

/-- A weakly ascending list as a seeker of the keys that occur in it. The search answers
the first entry the bound admits; a repeated entry is one key. -/
def ofSorted (keys : List K) (ascends : keys.Pairwise (· ≤ ·)) : Seeker K where
  keys := keys.toFinset
  seek b := keys.find? fun x => decide (b.admits x)
  seek_none b none x mem admitted :=
    List.find?_eq_none.mp none x (List.mem_toFinset.mp mem) (decide_eq_true admitted)
  seek_some b x found := by
    obtain ⟨admitted, i, inside, rfl, before⟩ := List.find?_eq_some_iff_getElem.mp found
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem inside), of_decide_eq_true admitted, fun y mem later => ?_⟩
    obtain ⟨j, within, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp mem)
    rcases Nat.lt_or_ge j i with earlier | after
    · exact absurd (before j earlier) (by simp [later])
    · rcases after.eq_or_lt with rfl | further
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp ascends i j inside within further

@[simp] theorem ofSorted_keys (keys : List K) (ascends : keys.Pairwise (· ≤ ·)) :
    (ofSorted keys ascends).keys = keys.toFinset := rfl

/-- **A search at the bound a position stands for answers the entry at that position**, and
answers nothing exactly when the position is past the last entry. -/
theorem seek_of_standsFor {keys : List K} (ascends : keys.Pairwise (· ≤ ·)) {pos : ℕ} {b : Bound K}
    (stands : StandsFor keys pos b) : (ofSorted keys ascends).seek b = keys[pos]? := by
  change keys.find? (fun x => decide (b.admits x)) = keys[pos]?
  by_cases inside : pos < keys.length
  · rw [List.getElem?_eq_getElem inside]
    refine List.find?_eq_some_iff_getElem.mpr
      ⟨decide_eq_true ((stands pos inside).mpr le_rfl), pos, inside, rfl, fun j earlier => ?_⟩
    simpa using fun admitted => Nat.not_le_of_lt earlier ((stands j (earlier.trans inside)).mp admitted)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt inside)]
    refine List.find?_eq_none.mpr fun x mem => ?_
    obtain ⟨i, within, rfl⟩ := List.getElem_of_mem mem
    simpa using fun admitted => inside (((stands i within).mp admitted).trans_lt within)

/-- After the entry at `pos` is read, the next position stands for `gt` of it exactly when
the following entry, if there is one, is larger. This is what a repeated entry breaks. -/
theorem standsFor_next_iff {keys : List K} (ascends : keys.Pairwise (· ≤ ·)) {pos : ℕ} (inside : pos < keys.length) :
    StandsFor keys (pos + 1) (.gt keys[pos]) ↔ ∀ more : pos + 1 < keys.length, keys[pos] < keys[pos + 1] := by
  have mono := List.pairwise_iff_getElem.mp ascends
  constructor
  · exact fun stands more => (stands (pos + 1) more).mpr le_rfl
  · intro larger i within
    constructor
    · intro past
      by_contra early
      rcases (show i ≤ pos by omega).eq_or_lt with rfl | before
      · exact lt_irrefl _ past
      · exact not_lt_of_ge (mono i pos within inside before) past
    · intro after
      rcases after.eq_or_lt with rfl | further
      · exact larger within
      · exact (larger (after.trans_lt within)).trans_le (mono (pos + 1) i (after.trans_lt within) within further)

/-- In a strictly ascending list, reading the entry at `pos` leaves the position that
stands for `gt` of it. -/
theorem StandsFor.next {keys : List K} (ascends : keys.Pairwise (· < ·)) {pos : ℕ} (inside : pos < keys.length) :
    StandsFor keys (pos + 1) (.gt keys[pos]) :=
  (standsFor_next_iff (ascends.imp le_of_lt) inside).mpr fun more =>
    List.pairwise_iff_getElem.mp ascends pos (pos + 1) inside more pos.lt_succ_self

/-- **The drain from a position is the rest of a strictly ascending list.** -/
theorem drain_of_standsFor {keys : List K} (ascends : keys.Pairwise (· < ·)) {pos : ℕ} {b : Bound K}
    (stands : StandsFor keys pos b) : (ofSorted keys (ascends.imp le_of_lt)).drain b = keys.drop pos := by
  induction left : keys.length - pos generalizing pos b with
  | zero =>
    have seek := seek_of_standsFor (ascends.imp le_of_lt) stands
    rw [List.getElem?_eq_none (by omega)] at seek
    rw [Seeker.drain_of_none _ seek, List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    have inside : pos < keys.length := by omega
    have seek := seek_of_standsFor (ascends.imp le_of_lt) stands
    rw [List.getElem?_eq_getElem inside] at seek
    rw [Seeker.drain_of_some _ seek, ih (StandsFor.next ascends inside) (by omega), ← List.drop_eq_getElem_cons inside]

/-- Every bound has a position in a weakly ascending list: the first admitted entry. The
statement gives no way to find it. -/
theorem exists_standsFor {keys : List K} (ascends : keys.Pairwise (· ≤ ·)) (b : Bound K) :
    ∃ pos ≤ keys.length, StandsFor keys pos b := by
  refine ⟨keys.findIdx fun x => decide (b.admits x), List.findIdx_le_length, fun i inside => ⟨fun admitted => ?_, fun reached => ?_⟩⟩
  · by_contra early
    have refused := List.not_of_lt_findIdx (Nat.lt_of_not_le early)
    simp [admitted] at refused
  · have within := reached.trans_lt inside
    have first : b.admits keys[keys.findIdx fun x => decide (b.admits x)] :=
      of_decide_eq_true (List.findIdx_getElem (w := within))
    rcases reached.eq_or_lt with same | further
    · simpa only [← same] using first
    · exact Bound.admits_mono first (List.pairwise_iff_getElem.mp ascends _ i within inside further)

/-- **Reading a list front to back is a drain exactly when the list strictly ascends.** No
seeker at all, whatever it holds, yields a list with a repeated or an unsorted entry. -/
theorem drains_iff_ascends (keys : List K) :
    (∃ (S : Seeker K) (b : Bound K), S.drain b = keys) ↔ keys.Pairwise (· < ·) := by
  constructor
  · rintro ⟨S, b, rfl⟩
    exact S.drain_pairwise b
  · exact fun ascends => ⟨ofSorted keys (ascends.imp le_of_lt), .all,
      (drain_of_standsFor ascends (standsFor_all keys)).trans List.drop_zero⟩

/-- A list with at most one entry strictly ascends. -/
theorem ascends_of_short {keys : List K} (short : keys.length ≤ 1) : keys.Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j _ jInside earlier => absurd jInside (by omega)

/-! ## Keys that say more than the entry -/

section Occurrences

variable {A : Type*}

/-- Each entry together with its position, in the lexicographic product. -/
def occurrences (keys : List A) : List (A ×ₗ ℕ) := keys.zipIdx.map toLex

@[simp] theorem occurrences_length (keys : List A) : (occurrences keys).length = keys.length := by
  simp [occurrences]

theorem occurrences_getElem (keys : List A) (i : ℕ) (inside : i < (occurrences keys).length) :
    (occurrences keys)[i] = toLex (keys[i]'(occurrences_length keys ▸ inside), i) := by
  simp [occurrences]

/-- Forgetting the positions gives the entries back, repetitions included. -/
theorem occurrences_entries (keys : List A) : (occurrences keys).map (fun p => (ofLex p).1) = keys := by
  simp [occurrences, Function.comp_def]

end Occurrences

/-- **Repeated entries are different keys once the position is part of the key.** -/
theorem occurrences_ascend_iff (keys : List K) :
    (occurrences keys).Pairwise (· < ·) ↔ keys.Pairwise (· ≤ ·) := by
  simp only [List.pairwise_iff_getElem, occurrences_getElem, occurrences_length, Prod.Lex.toLex_lt_toLex]
  constructor
  · intro ascends i j iInside jInside earlier
    rcases ascends i j iInside jInside earlier with less | ⟨same, _⟩
    · exact le_of_lt less
    · exact le_of_eq same
  · intro ascends i j iInside jInside earlier
    rcases (ascends i j iInside jInside earlier).lt_or_eq with less | same
    · exact Or.inl less
    · exact Or.inr ⟨same, earlier⟩

namespace Controls

/-- Positive: from the bound `ge 4` the reader of `[3, 5, 9]` stands at position 1. -/
theorem sorted_drain : (ofSorted [3, 5, 9] (by decide)).drain (.ge 4) = [5, 9] :=
  drain_of_standsFor (by decide) (pos := 1) (by unfold StandsFor; decide)

/-- Positive: `[1, 1]` read by occurrence yields both entries, and the reader that has yielded
the first resumes at the second. -/
theorem repeated_as_occurrences :
    (ofSorted (occurrences [1, 1]) (by decide)).drain .all = [toLex (1, 0), toLex (1, 1)] ∧
      (ofSorted (occurrences [1, 1]) (by decide)).drain (.gt (toLex (1, 0))) = [toLex (1, 1)] :=
  ⟨drain_of_standsFor (by decide) (standsFor_all _),
    drain_of_standsFor (by decide) (StandsFor.next (keys := occurrences [1, 1]) (by decide) (pos := 0) (by decide))⟩

/-- Negative: two equal entries. Position 1 does not stand for `gt 1`: that bound admits
nothing, and the entry at position 1 is still to come. No seeker drains as `[1, 1]`. -/
theorem repeated_entry :
    ¬ StandsFor [1, 1] 1 (.gt 1) ∧ (ofSorted [1, 1] (by decide)).drain (.gt 1) = [] ∧
      ¬ ∃ (S : Seeker ℕ) (b : Bound ℕ), S.drain b = [1, 1] := by
  refine ⟨fun stands => absurd ((stands 1 (by decide)).mpr le_rfl) (by decide),
    Seeker.drain_of_none _ (by decide), fun drains => absurd ((drains_iff_ascends _).mp drains) (by decide)⟩

/-- Negative: two unsorted entries. The front offers `2`, which is not the least admitted
key, and no seeker drains as `[2, 1]`. -/
theorem unsorted_entry :
    (Seeker.ofFinset [2, 1].toFinset).seek .all = some 1 ∧
      ¬ ∃ (S : Seeker ℕ) (b : Bound ℕ), S.drain b = [2, 1] :=
  ⟨by decide, fun drains => absurd ((drains_iff_ascends _).mp drains) (by decide)⟩

/-- Negative: that a bound has a position does not bring a reader there. The front of
`[3, 5, 9]` does not stand for `ge 4`: the entry there is `3`, and the search at `ge 4`
answers `5`. -/
theorem unknown_position :
    ¬ StandsFor [3, 5, 9] 0 (.ge 4) ∧ ([3, 5, 9] : List ℕ)[0]? = some 3 ∧
      (ofSorted [3, 5, 9] (by decide)).seek (.ge 4) = some 5 :=
  ⟨fun stands => absurd ((stands 0 (by decide)).mpr le_rfl) (by decide), rfl, by decide⟩

/-- Negative: a reader of `[3, 5, 9]` has read `5` and stands at position 2, which is
`gt 5`. Then the list changes. If `4` is inserted, position 2 no longer stands for `gt 5`,
and the entry there is `5` once more. If `7` is inserted, position 2 still stands for
`gt 5`, but what follows is the rest of the new list and not of the drain that was begun. -/
theorem changed_list :
    StandsFor [3, 5, 9] 2 (.gt 5) ∧
      (¬ StandsFor [3, 4, 5, 9] 2 (.gt 5) ∧ ([3, 4, 5, 9] : List ℕ)[2]? = some 5) ∧
      StandsFor [3, 5, 7, 9] 2 (.gt 5) ∧
      (ofSorted [3, 5, 9] (by decide)).drain (.gt 5) = [9] ∧
      (ofSorted [3, 5, 7, 9] (by decide)).drain (.gt 5) = [7, 9] := by
  have old : StandsFor [3, 5, 9] 2 (.gt 5) := by unfold StandsFor; decide
  have new : StandsFor [3, 5, 7, 9] 2 (.gt 5) := by unfold StandsFor; decide
  exact ⟨old, ⟨fun stands => absurd ((stands 2 (by decide)).mpr le_rfl) (by decide), rfl⟩, new,
    drain_of_standsFor (by decide) old, drain_of_standsFor (by decide) new⟩

/-- Three ways to compare `[1, 1]` with `[1, 1, 1]`, and three results. As sets of values
the lists share one key. As sets of pairs (value, position) they share two. A join of the
two bags has six answers, one for each pair of equal entries. The first two are
intersections of seekers, over different keys; the third is not. -/
theorem three_observations :
    (Seeker.inter (ofSorted [1, 1] (by decide)) (ofSorted [1, 1, 1] (by decide))).keys.card = 1 ∧
      (Seeker.inter (ofSorted (occurrences [1, 1]) (by decide))
        (ofSorted (occurrences [1, 1, 1]) (by decide))).keys.card = 2 ∧
      ((([1, 1] : List ℕ).product [1, 1, 1]).filter fun p => p.1 = p.2).length = 6 := by
  decide

end Controls

end Mettapedia.Machines.TIsa.Cursors
