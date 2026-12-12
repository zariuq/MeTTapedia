module

public import Mettapedia.Algorithms.Retrieval.PostingWindows
public import Mettapedia.Algorithms.Retrieval.PlannedLoans
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OrderedAppendWindows

/-!
# Exact delta reads through a bounded posting

The window is in source coordinates but the binary search runs over posting
ranks. A retained index may only test part of the firing's demand. Following
the selected ranks and then checking the full demand must give the same
ordered occurrences as the independent scan of the new suffix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.OrderedStore.PaidPostingReads

open Mettapedia.Algorithms.Retrieval

variable {A : Type*}

def paid (lo hi : Nat) (occurrence : A × Nat) : Bool :=
  decide (lo ≤ occurrence.2 ∧ occurrence.2 < hi)

def rankSlot (posting : List (A × Nat)) (rank : Nat) : Int :=
  Int.ofNat ((posting[rank]?.map Prod.snd).getD 0)

def read (posting : List (A × Nat)) (lo hi : Nat) : List (A × Nat) :=
  if lo ≤ hi then
    let first := PrefixSearch.lowerBound (rankSlot posting) lo 0 posting.length
    let last := PrefixSearch.lowerBound (rankSlot posting) hi first posting.length
    (List.range' first (last - first)).filterMap (fun rank => posting[rank]?)
  else []

private theorem range_getElem? (entries : List A) :
    (List.range entries.length).filterMap (fun n => entries[n]?) = entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simpa only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
        List.getElem?_cons_zero, List.filterMap_map, Function.comp_def,
        List.getElem?_cons_succ] using congrArg (List.cons entry) ih

private theorem follow_filtered_ranks (posting : List (A × Nat)) (lo hi : Nat)
    (ranks : List Nat) :
    (ranks.filter (fun n => decide ((lo : Int) ≤ rankSlot posting n ∧
      rankSlot posting n < (hi : Int)))).filterMap (fun n => posting[n]?) =
      (ranks.filterMap (fun n => posting[n]?)).filter (paid lo hi) := by
  induction ranks with
  | nil => rfl
  | cons rank rest ih =>
      cases found : posting[rank]? with
      | none =>
          by_cases within : (lo : Int) ≤ rankSlot posting rank ∧
              rankSlot posting rank < (hi : Int) <;>
            simp [within, found] <;> simpa using ih
      | some occurrence =>
          by_cases within : lo ≤ occurrence.2 ∧ occurrence.2 < hi <;>
            simp [rankSlot, paid, within, found] <;> simpa [rankSlot] using ih

private theorem lowerBound_from_cut (getSlot : Nat → Int) (cutoff : Int)
    (lo hi cut : Nat) (lower : lo ≤ cut) (upper : cut ≤ hi)
    (partition : ∀ n < hi, getSlot n < cutoff ↔ n < cut) :
    PrefixSearch.lowerBound getSlot cutoff lo hi = cut := by
  by_cases active : lo < hi
  · let mid := lo + (hi - lo) / 2
    have midLt : mid < hi := by dsimp [mid]; omega
    rw [PrefixSearch.lowerBound, dite_eq_left active]
    change (if getSlot mid < cutoff then
      PrefixSearch.lowerBound getSlot cutoff (mid + 1) hi
      else PrefixSearch.lowerBound getSlot cutoff lo mid) = cut
    by_cases earlier : getSlot mid < cutoff
    · rw [ite_eq_left earlier]
      exact lowerBound_from_cut getSlot cutoff (mid + 1) hi cut
        (Nat.succ_le_of_lt ((partition mid midLt).mp earlier)) upper partition
    · rw [ite_eq_right earlier]
      have cutLe : cut ≤ mid := Nat.le_of_not_gt fun h => earlier ((partition mid midLt).mpr h)
      exact lowerBound_from_cut getSlot cutoff lo mid cut lower cutLe
        (fun i before => partition i (Nat.lt_trans before midLt))
  · rw [PrefixSearch.lowerBound, dite_eq_right active]
    omega
termination_by hi - lo
decreasing_by all_goals (dsimp [mid] at *; omega)

/-- Once the floor is known, the ceiling need not search the older ranks. -/
theorem ceiling_from_floor (read : Nat → Int) (length : Nat) (lo hi : Int)
    (ordered : lo ≤ hi) (sorted : PrefixSearch.SortedTo read length) :
    PrefixSearch.lowerBound read hi (PrefixSearch.lowerBound read lo 0 length) length =
      PrefixSearch.lowerBound read hi 0 length := by
  apply lowerBound_from_cut
  · rw [PrefixSearch.lowerBound_eq_countBefore _ _ _ sorted,
      PrefixSearch.lowerBound_eq_countBefore _ _ _ sorted, PrefixSearch.countBefore,
      PrefixSearch.countBefore]
    apply Finset.card_le_card
    intro n found
    obtain ⟨inRange, small⟩ := Finset.mem_filter.mp found
    exact Finset.mem_filter.mpr ⟨inRange, lt_of_lt_of_le small ordered⟩
  · rw [PrefixSearch.lowerBound_eq_countBefore _ _ _ sorted, PrefixSearch.countBefore]
    simpa using Finset.card_le_card
      (Finset.filter_subset (fun n => read n < hi) (Finset.range length))
  · intro n valid
    exact PostingWindows.before_limit read length hi sorted valid

theorem read_eq_filter (posting : List (A × Nat)) (lo hi : Nat)
    (ordered : posting.Pairwise (fun left right => left.2 ≤ right.2)) :
    read posting lo hi = posting.filter (paid lo hi) := by
  have sorted : PrefixSearch.SortedTo (rankSlot posting) posting.length := by
    intro i j ij hj
    obtain rfl | strict := eq_or_lt_of_le ij
    · exact le_rfl
    · have hleft : i < posting.length := Nat.lt_trans strict hj
      have order := List.pairwise_iff_getElem.mp ordered i j hleft hj strict
      simpa [rankSlot, List.getElem?_eq_getElem, hleft, hj] using order
  by_cases valid : lo ≤ hi
  · rw [read, ite_eq_left valid]
    dsimp only
    rw [ceiling_from_floor _ _ (lo : Int) (hi : Int) (by exact_mod_cast valid) sorted]
    change ((PostingWindows.slice (rankSlot posting) posting.length lo hi).filterMap
      (fun rank => posting[rank]?)) = _
    rw [PostingWindows.slice_eq_scan _ _ _ _ sorted, PostingWindows.scan,
      follow_filtered_ranks, range_getElem?]
  · rw [read, ite_eq_right valid, eq_comm, List.filter_eq_nil_iff]
    intro occurrence _ within
    have bounds : lo ≤ occurrence.2 ∧ occurrence.2 < hi := of_decide_eq_true within
    omega

private theorem ordered_numbering (entries : List A) :
    entries.zipIdx.Pairwise (fun left right => left.2 ≤ right.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj order
  simp only [List.getElem_zipIdx, Nat.zero_add]
  omega

def suffixRead [DecidableEq A] (entry added : List A) (hi : Nat)
    (checks : List (A × Nat → Bool)) (exact : A × Nat → Bool)
    (index : PlannedLoans.Projection (A × Nat)) : List (A × Nat) :=
  let published := (publish entry ⟨[], [], added⟩).zipIdx
  (read (published.filter index.keyed) entry.length hi).filter
    (PlannedLoans.accepts (paid entry.length hi) checks exact)

/-- The native reader can seek using a necessary posting before checking
the whole demand, without offering old occurrences to the matcher or
changing the order or multiplicity of the result. -/
theorem suffixRead_exact [DecidableEq A] (entry added : List A) (hi : Nat)
    (checks : List (A × Nat → Bool)) (exact : A × Nat → Bool)
    (index : PlannedLoans.Projection (A × Nat))
    (necessary : index.tested ⊆ checks)
    (closedWindow : ∀ occurrence ∈ (publish entry ⟨[], [], added⟩).zipIdx,
      paid entry.length hi occurrence = true → index.uncertain occurrence = false) :
    suffixRead entry added hi checks exact index =
      (added.zipIdx entry.length).filter (PlannedLoans.accepts (paid entry.length hi) checks exact) := by
  rw [suffixRead, read_eq_filter _ _ _ ((ordered_numbering _).filter _)]
  have matchCandidates :
      (((publish entry ⟨[], [], added⟩).zipIdx).filter index.keyed).filter
          (paid entry.length hi) =
        PlannedLoans.candidates (publish entry ⟨[], [], added⟩).zipIdx
          (paid entry.length hi) index := by
    simp only [PlannedLoans.candidates, List.filter_filter]
  rw [matchCandidates, PlannedLoans.seek_then_check _ _ _ _ _ necessary closedWindow,
    append_only, List.zipIdx_append, Nat.zero_add, List.filter_append]
  have noOld : (entry.zipIdx).filter (PlannedLoans.accepts (paid entry.length hi) checks exact) =
      [] := by
    apply List.filter_eq_nil_iff.mpr
    intro occurrence member
    have early : occurrence.2 < entry.length := by
      simpa using List.snd_lt_of_mem_zipIdx member
    simp [PlannedLoans.accepts, paid, Nat.not_le.mpr early]
  rw [noOld, List.nil_append]

namespace Controls

def seven (occurrence : Nat × Nat) : Bool := occurrence.1 == 7

def postingWithOpen (openAt : Nat) : PlannedLoans.Projection (Nat × Nat) where
  tested := [seven]
  keyed := fun occurrence => occurrence.2 != openAt && seven occurrence
  uncertain := fun occurrence => occurrence.2 == openAt
  covers := by
    intro occurrence tested
    by_cases atOpen : occurrence.2 = openAt
    · right
      simp [atOpen]
    · left
      simpa [atOpen, seven, PlannedLoans.passes] using tested

theorem open_before_floor_keeps_new_copies :
    suffixRead [7] [7, 7, 9] 4 [seven] (fun _ => true) (postingWithOpen 0) =
      [(7, 1), (7, 2)] := by decide +kernel

theorem open_in_window_needs_another_source :
    suffixRead [7] [7, 7, 9] 4 [seven] (fun _ => true) (postingWithOpen 1) ≠
      [(7, 1), (7, 2)] := by decide +kernel

theorem a_reordered_posting_is_not_a_sorted_loan :
    read [(7, 7), (7, 4)] 4 7 ≠
      ([(7, 7), (7, 4)] : List (Nat × Nat)).filter (paid 4 7) := by decide +kernel

end Controls

#print axioms ceiling_from_floor
#print axioms read_eq_filter
#print axioms suffixRead_exact
#print axioms Controls.open_before_floor_keeps_new_copies
#print axioms Controls.open_in_window_needs_another_source
#print axioms Controls.a_reordered_posting_is_not_a_sorted_loan

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.OrderedStore.PaidPostingReads
