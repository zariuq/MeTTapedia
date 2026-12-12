module

public import Mettapedia.GSLT.Dynamics.ResumedTriangle
public import Mettapedia.GSLT.Dynamics.SnapshotConjunctiveJoin

/-!
# Postings for the tail of a resumed join

The two remaining reads bind the same variable. Their postings can be
compared inside their own occurrence windows. Physical occurrences remain
distinct, and a witness records their coordinates in authored read order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ResumedTriangleCursor

open Finset
open Mettapedia.Machines.Step.Seeker
open ResumedTriangle

abbrev Posting (Key : Type) := Nat × Key

section Occurrences

variable {Key : Type}

def postingPrefix (ceiling : Nat) (posting : List (Posting Key)) : List (Posting Key) :=
  posting.takeWhile fun occurrence => occurrence.1 < ceiling

def scanned (left right : List (Posting Key)) : Nat :=
  (if left.length ≤ right.length then left else right).length

theorem scanned_eq_min (left right : List (Posting Key)) :
    scanned left right = min left.length right.length := by
  unfold scanned
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (Nat.le_of_not_ge ‹_›)).symm

theorem scanned_visible (left right : List (Posting Key)) (leftEnd rightEnd : Nat)
    (leftSorted : left.Pairwise (fun a b => a.1 ≤ b.1))
    (rightSorted : right.Pairwise (fun a b => a.1 ≤ b.1)) :
    scanned (postingPrefix leftEnd left) (postingPrefix rightEnd right) =
      min (left.countP fun occurrence => occurrence.1 < leftEnd)
          (right.countP fun occurrence => occurrence.1 < rightEnd) := by
  simp only [scanned_eq_min, postingPrefix, SnapshotConjunctiveJoin.stop_at_ceiling _ _ leftSorted,
    SnapshotConjunctiveJoin.stop_at_ceiling _ _ rightSorted, List.countP_eq_length_filter]

/-- Sorted slots turn visibility into an initial interval of indices. -/
theorem before_ceiling_iff (ceiling : Nat) (posting : List (Posting Key))
    (sorted : posting.Pairwise (fun left right => left.1 ≤ right.1)) (index : Nat)
    (inBounds : index < posting.length) :
    posting[index].1 < ceiling ↔ index < (postingPrefix ceiling posting).length := by
  induction posting generalizing index with
  | nil => simp at inBounds
  | cons first rest ih =>
    obtain ⟨first_le, rest_sorted⟩ := List.pairwise_cons.mp sorted
    by_cases inside : first.1 < ceiling
    · cases index with
      | zero => simp [postingPrefix, inside]
      | succ i =>
        have h : i < rest.length := Nat.lt_of_succ_lt_succ inBounds
        simpa [postingPrefix, inside] using ih rest_sorted i h
    · cases index with
      | zero => simp [postingPrefix, inside]
      | succ i =>
        have h : i < rest.length := Nat.lt_of_succ_lt_succ inBounds
        have outside := (Nat.le_of_not_gt inside).trans (first_le _ (List.getElem_mem h))
        have notVisible : ¬ rest[i].1 < ceiling := Nat.not_lt_of_ge outside
        simp [postingPrefix, inside, notVisible]

variable [DecidableEq Key]

def pairs (left right : Multiset (Posting Key)) : Multiset (Nat × Nat) :=
  ((left ×ˢ right).filter fun pair => pair.1.2 = pair.2.2).map
    fun pair => (pair.1.1, pair.2.1)

def readTail (left right : Multiset (Posting Key)) : Multiset (Nat × Nat) :=
  if left.card ≤ right.card then pairs left right else (pairs right left).map Prod.swap

private theorem pairs_swap (left right : Multiset (Posting Key)) :
    (pairs right left).map Prod.swap = pairs left right := by
  simp only [pairs, Multiset.map_map]
  rw [← Multiset.map_swap_product left right, Multiset.filter_map, Multiset.map_map]
  simp [Function.comp_def, eq_comm]

/-- Switching the driver retains every pair of physical witnesses,
including multiple occurrences with the same value. -/
theorem readTail_exact (left right : Multiset (Posting Key)) :
    readTail left right = pairs left right := by
  unfold readTail
  split
  · rfl
  · exact pairs_swap _ _

/-- On closed postings, each selected occurrence takes one scan attempt and
one closing exhaustion test. Every compatible mate takes one further attempt. -/
def attempts (driver : List (Posting Key)) (mate : Multiset (Posting Key)) : Nat :=
  driver.length + 1 +
    (driver.map fun occurrence => (mate.filter fun other => other.2 = occurrence.2).card + 1).sum

theorem attempts_exact (driver : List (Posting Key)) (mate : Multiset (Posting Key)) :
    attempts driver mate = 1 + 2 * driver.length + (pairs driver mate).card := by
  induction driver with
  | nil => simp [attempts, pairs]
  | cons occurrence rest ih =>
    have pairs_cons : (pairs (occurrence :: rest : List (Posting Key)) mate).card =
        (mate.filter fun other => other.2 = occurrence.2).card + (pairs rest mate).card := by
      change (pairs (occurrence ::ₘ (rest : Multiset (Posting Key))) mate).card = _
      simp only [pairs, Multiset.cons_product, Multiset.filter_add, Multiset.filter_map,
        Multiset.card_map, Multiset.card_add, Function.comp_def]
      have same : (mate.filter fun other => occurrence.2 = other.2) =
          (mate.filter fun other => other.2 = occurrence.2) :=
        Multiset.filter_congr fun _ _ => eq_comm
      rw [same]
    rw [pairs_cons]
    simp only [attempts, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem shorter_attempts (left right : List (Posting Key)) :
    (if left.length ≤ right.length then attempts left (right : Multiset (Posting Key))
      else attempts right (left : Multiset (Posting Key))) =
      1 + 2 * min left.length right.length +
        (pairs (left : Multiset (Posting Key)) (right : Multiset (Posting Key))).card := by
  split
  · rw [attempts_exact, min_eq_left ‹_›]
  · have swapped := congrArg Multiset.card
      (pairs_swap (left : Multiset (Posting Key)) (right : Multiset (Posting Key)))
    rw [Multiset.card_map] at swapped
    rw [attempts_exact, min_eq_right (Nat.le_of_not_ge ‹_›), swapped]

example : (readTail ({(0, 7), (1, 7)} : Multiset (Posting Nat)) {(2, 7)}).card = 2 := by
  decide +kernel

example : readTail (Key := Nat) (postingPrefix 1 [(1, 7)]) {(0, 7)} = 0 := by
  decide +kernel

end Occurrences

section CeilingSearch

structure Bounds where
  lower : Nat
  upper : Nat
  deriving DecidableEq

def Bounds.width (bounds : Bounds) : Nat := bounds.upper - bounds.lower

def Bounds.midpoint (bounds : Bounds) : Nat := bounds.lower + bounds.width / 2

/-- One ceiling comparison in the prepared posting. An empty interval is
terminal and performs no additional comparison. -/
def seekStep (visible : Nat → Bool) (bounds : Bounds) : Bounds :=
  if bounds.lower < bounds.upper then
    if visible bounds.midpoint then ⟨bounds.midpoint + 1, bounds.upper⟩
    else ⟨bounds.lower, bounds.midpoint⟩
  else bounds

def seek (visible : Nat → Bool) (start : Bounds) : Nat → Bounds
  | 0 => start
  | steps + 1 => seekStep visible (seek visible start steps)

theorem seek_append (visible : Nat → Bool) (start : Bounds) (before after : Nat) :
    seek visible start (before + after) = seek visible (seek visible start before) after := by
  induction after with
  | zero => rfl
  | succ n ih =>
    change seekStep visible (seek visible start (before + n)) =
      seekStep visible (seek visible (seek visible start before) n)
    rw [ih]

private theorem seekStep_keeps_cut (visible : Nat → Bool) (length cut : Nat) (bounds : Bounds)
    (frontier : ∀ i < length, visible i = true ↔ i < cut)
    (valid : bounds.lower ≤ cut ∧ cut ≤ bounds.upper ∧ bounds.upper ≤ length) :
    (seekStep visible bounds).lower ≤ cut ∧ cut ≤ (seekStep visible bounds).upper ∧
      (seekStep visible bounds).upper ≤ length := by
  by_cases openInterval : bounds.lower < bounds.upper
  · have middle : bounds.midpoint < length := by
      simp only [Bounds.midpoint, Bounds.width]
      omega
    by_cases hit : visible bounds.midpoint = true
    · have before := (frontier _ middle).mp hit
      simp [seekStep, openInterval, hit, valid.2, Nat.succ_le_of_lt before]
    · have after := Nat.le_of_not_gt (fun before => hit ((frontier _ middle).mpr before))
      simp [seekStep, openInterval, hit, valid.1, after, middle.le]
  · simpa [seekStep, openInterval] using valid

private theorem seekStep_width (visible : Nat → Bool) (bounds : Bounds) :
    (seekStep visible bounds).width ≤ bounds.width / 2 := by
  by_cases openInterval : bounds.lower < bounds.upper
  · by_cases hit : visible bounds.midpoint = true
    · rw [seekStep, ite_eq_left openInterval, ite_eq_left hit]
      simp only [Bounds.midpoint, Bounds.width]
      omega
    · rw [seekStep, ite_eq_left openInterval, ite_eq_right hit]
      simp only [Bounds.midpoint, Bounds.width]
      omega
  · simp [seekStep, openInterval, Bounds.width, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt openInterval)]

theorem seek_width (visible : Nat → Bool) (start : Bounds) (steps : Nat) :
    (seek visible start steps).width ≤ start.width / 2 ^ steps := by
  induction steps with
  | zero => simp [seek]
  | succ n ih =>
    calc
      (seek visible start (n + 1)).width ≤ (seek visible start n).width / 2 :=
        seekStep_width visible _
      _ ≤ (start.width / 2 ^ n) / 2 := Nat.div_le_div_right ih
      _ = start.width / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- The retained interval reaches the visible cut once the comparison budget
covers its initial width under repeated bisection. -/
theorem seek_exact (visible : Nat → Bool) (length cut steps : Nat)
    (frontier : ∀ i < length, visible i = true ↔ i < cut) (within : cut ≤ length)
    (enough : length < 2 ^ steps) :
    seek visible ⟨0, length⟩ steps = ⟨cut, cut⟩ := by
  have valid : ∀ n, (seek visible ⟨0, length⟩ n).lower ≤ cut ∧
      cut ≤ (seek visible ⟨0, length⟩ n).upper ∧
      (seek visible ⟨0, length⟩ n).upper ≤ length := by
    intro n
    induction n with
    | zero => simp [seek, within]
    | succ n ih => exact seekStep_keeps_cut visible length cut _ frontier ih
  have zero := seek_width visible ⟨0, length⟩ steps
  have empty : (seek visible ⟨0, length⟩ steps).width = 0 := by
    simpa [Bounds.width, Nat.div_eq_of_lt enough] using zero
  have kept := valid steps
  cases bounded : seek visible ⟨0, length⟩ steps with
  | mk lower upper =>
    have widthZero : upper - lower = 0 := by simpa [bounded, Bounds.width] using empty
    have cutBound : lower ≤ cut ∧ cut ≤ upper ∧ upper ≤ length := by simpa [bounded] using kept
    have lowerCut : lower = cut := by omega
    have upperCut : upper = cut := by omega
    simp [lowerCut, upperCut]

theorem seek_posting {Key : Type} (ceiling : Nat) (posting : List (Posting Key))
    (sorted : posting.Pairwise (fun left right => left.1 ≤ right.1))
    (steps : Nat) (enough : posting.length < 2 ^ steps) :
    seek (fun i => (posting[i]?).any (fun occurrence => occurrence.1 < ceiling))
        ⟨0, posting.length⟩ steps =
      ⟨(postingPrefix ceiling posting).length, (postingPrefix ceiling posting).length⟩ := by
  apply seek_exact
  · intro index inBounds
    rw [List.getElem?_eq_getElem inBounds]
    simpa using before_ceiling_iff ceiling posting sorted index inBounds
  · exact (List.takeWhile_sublist (l := posting) _).length_le
  · exact enough

example : seek (fun index => decide (index < 3)) ⟨0, 7⟩ 2 = ⟨2, 3⟩ := by decide +kernel

example : seek (fun index => decide (index < 3)) ⟨0, 7⟩ 3 = ⟨3, 3⟩ := by decide +kernel

end CeilingSearch

section Sets

variable {Key : Type} [LinearOrder Key]

theorem clipped_allowance_le (seek : Nat) (delta next closes visibleNext visibleCloses : Finset (Key × Key))
    (hn : visibleNext ⊆ next) (hc : visibleCloses ⊆ closes) :
    allowance seek delta visibleNext visibleCloses ≤ allowance seek delta next closes := by
  have localRow (small large : Finset (Key × Key)) (key : Key) (sub : small ⊆ large) :
      row small key ⊆ row large key := fun other present =>
    (mem_row ..).mpr (sub ((mem_row ..).mp present))
  have scan : visits delta visibleNext visibleCloses ≤ visits delta next closes := by
    apply Finset.sum_le_sum
    intro edge _
    exact min_le_min (Finset.card_le_card (localRow _ _ edge.2 hn))
      (Finset.card_le_card (localRow _ _ edge.1 hc))
  have witnesses : resume delta visibleNext visibleCloses ⊆ resume delta next closes := by
    rintro ⟨⟨a, b⟩, c⟩ present
    obtain ⟨inDelta, inNext, inCloses⟩ := (mem_resume ..).mp present
    exact (mem_resume ..).mpr ⟨inDelta, hn inNext, hc inCloses⟩
  unfold allowance
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ scan) _)
    (Finset.card_le_card witnesses)

/-- In the first owning read both partners use their old ceilings. In the
second only the later read does. The third uses both extended postings. -/
def clippedBatchAllowance (seek : Nat) (r s t r' s' t' : Finset (Key × Key)) : Nat :=
  allowance seek (r' \ r) s t +
    allowance seek (s' \ s) (flip t) (flip r') +
    allowance seek (t' \ t) (flip s') r'

theorem clipped_batch_bound (seek k : Nat) (r s t r' s' t' : Finset (Key × Key))
    (hs : s ⊆ s') (ht : t ⊆ t')
    (sizeR : r'.card ≤ k ^ 2) (sizeS : s'.card ≤ k ^ 2) (sizeT : t'.card ≤ k ^ 2) :
    clippedBatchAllowance seek r s t r' s' t' ≤ 3 * (4 * k ^ 2 + (seek + 3) * k ^ 3) := by
  apply _root_.le_trans _ (balanced_batch_upper seek k r s t r' s' t' sizeR sizeS sizeT)
  unfold clippedBatchAllowance batchAllowance
  gcongr
  · exact clipped_allowance_le _ _ _ _ _ _ hs ht
  · exact clipped_allowance_le _ _ _ _ _ _ (flip_mono ht) (Subset.refl _)

/-- Add two window searches per changed anchor, even when neither posting
contributes a candidate, and one exhaustion attempt per owning read.
`seek_posting` supplies the comparison bound for each prepared window. -/
theorem metered_batch_bound (probe ceilingSteps k : Nat)
    (r s t r' s' t' : Finset (Key × Key))
    (hs : s ⊆ s') (ht : t ⊆ t')
    (sizeR : r'.card ≤ k ^ 2) (sizeS : s'.card ≤ k ^ 2) (sizeT : t'.card ≤ k ^ 2) :
    clippedBatchAllowance probe r s t r' s' t' +
        2 * ceilingSteps * ((r' \ r).card + (s' \ s).card + (t' \ t).card) + 3 ≤
      3 * ((4 + 2 * ceilingSteps) * k ^ 2 + (probe + 3) * k ^ 3 + 1) := by
  have changedR := (Finset.card_le_card (Finset.sdiff_subset (s := r') (t := r))).trans sizeR
  have changedS := (Finset.card_le_card (Finset.sdiff_subset (s := s') (t := s))).trans sizeS
  have changedT := (Finset.card_le_card (Finset.sdiff_subset (s := t') (t := t))).trans sizeT
  have anchors : (r' \ r).card + (s' \ s).card + (t' \ t).card ≤ 3 * k ^ 2 := by omega
  calc
    _ ≤ 3 * (4 * k ^ 2 + (probe + 3) * k ^ 3) + 2 * ceilingSteps * (3 * k ^ 2) + 3 := by
      exact Nat.add_le_add_right
        (Nat.add_le_add (clipped_batch_bound probe k r s t r' s' t' hs ht sizeR sizeS sizeT)
          (Nat.mul_le_mul_left _ anchors)) _
    _ = _ := by ring

end Sets

end Mettapedia.GSLT.Dynamics.ResumedTriangleCursor
