module

public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mathlib.Data.Finset.Sort

/-! # Requesting k different witnesses

The lower set contains witnessed answers. The upper set is a certified
finite bound on all possible answers. Each intermediate set is an admissible
completed answer set. A query may return any k different witnesses or certify
that fewer than k exist. Sorting chooses a reproducible witness at the
current prefix; admissibility imposes no rank or publication order.
-/

@[expose] public section

namespace Mettapedia.GSLT.Observation.DistinctStoppingQueries

open PrefixVerdicts (guaranteed Verdict)
variable {X : Type*}

structure Bounds (X : Type*) where
  lower : Finset X
  upper : Finset X
  included : lower ⊆ upper

def Bounds.compatible (b : Bounds X) (actual : Finset X) : Prop :=
  b.lower ⊆ actual ∧ actual ⊆ b.upper

/-- The admissible replies to a request for `k` different witnesses, given the actual
answer set: `k` of its elements, or `none` when it has fewer than `k`. -/
def admissibleReplies (k : Nat) (actual : Finset X) : Set (Option (Finset X)) := Set.ofPred fun
  | some w => w.card = k ∧ w ⊆ actual
  | none => actual.card < k

/-- An open producer can certify witnessed answers without supplying a
finite upper bound on everything it might publish. -/
theorem open_witnesses_iff (k : Nat) (known w : Finset X) :
    some w ∈ guaranteed (fun past actual : Finset X => past ⊆ actual) (admissibleReplies k) known ↔
      w.card = k ∧ w ⊆ known := by
  constructor
  · exact fun safe => safe known (Finset.Subset.refl _)
  · exact fun ⟨size,inPast⟩ _ grows => ⟨size,inPast.trans grows⟩

/-- Without an upper bound, a shortage claim requires every finite set
of possible answers in the alphabet to have fewer than k elements. -/
theorem open_negative_iff [DecidableEq X] (k : Nat) (known : Finset X) :
    none ∈ guaranteed (fun past actual : Finset X => past ⊆ actual) (admissibleReplies k) known ↔
      ∀ possible : Finset X, possible.card < k := by
  constructor
  · intro safe possible
    have below : (known ∪ possible).card < k := safe _ Finset.subset_union_left
    exact (Finset.card_le_card (Finset.subset_union_right (s₁ := known) (s₂ := possible))).trans_lt below
  · exact fun small actual _ => small actual

theorem unbounded_never_insufficient [Infinite X] [DecidableEq X] (k : Nat) (known : Finset X) :
    none ∉ guaranteed (fun past actual : Finset X => past ⊆ actual) (admissibleReplies k) known := by
  intro issued
  obtain ⟨xs, size⟩ := Infinite.exists_subset_card_eq X k
  exact (open_negative_iff k known).mp issued xs |>.ne size

theorem witnesses_iff (k : Nat) (b : Bounds X) (w : Finset X) :
    some w ∈ guaranteed Bounds.compatible (admissibleReplies k) b ↔ w.card = k ∧ w ⊆ b.lower := by
  constructor
  · intro allowed
    exact allowed b.lower ⟨Finset.Subset.refl _,b.included⟩
  · rintro ⟨size,seen⟩ _ ⟨contains,_⟩
    exact ⟨size,seen.trans contains⟩

theorem negative_iff (k : Nat) (b : Bounds X) :
    none ∈ guaranteed Bounds.compatible (admissibleReplies k) b ↔ b.upper.card < k := by
  constructor
  · exact fun allowed => allowed b.upper ⟨b.included,Finset.Subset.refl _⟩
  · exact fun small _ possible => (Finset.card_le_card possible.2).trans_lt small

theorem settled_count_iff (b : Bounds X) :
    (guaranteed Bounds.compatible (fun actual : Finset X => {actual.card}) b).Nonempty ↔ b.lower = b.upper := by
  constructor
  · rintro ⟨n,valid⟩
    apply Finset.eq_of_subset_of_card_le b.included
    have atLower := Set.mem_singleton_iff.mp (valid b.lower ⟨Finset.Subset.refl _,b.included⟩)
    have atUpper := Set.mem_singleton_iff.mp (valid b.upper ⟨b.included,Finset.Subset.refl _⟩)
    exact (atUpper.symm.trans atLower).le
  · intro exactBounds
    refine ⟨b.lower.card, fun actual ⟨lo,hi⟩ => ?_⟩
    have same := Finset.Subset.antisymm lo (exactBounds.symm ▸ hi)
    simp [same]

inductive Reply (X : Type*) where
  | witnesses (items : Finset X)
  | insufficient
  | pending
  deriving DecidableEq

def ask [LinearOrder X] (k : Nat) (b : Bounds X) : Reply X :=
  if k ≤ b.lower.card then .witnesses ((b.lower.sort (· ≤ ·)).take k).toFinset
  else if b.upper.card < k then .insufficient else .pending

theorem witness_sound [LinearOrder X] (k : Nat) (b : Bounds X) (w : Finset X)
    (issued : ask k b = .witnesses w) : some w ∈ guaranteed Bounds.compatible (admissibleReplies k) b := by
  apply (witnesses_iff ..).mpr
  unfold ask at issued
  split at issued
  · rename_i enough
    cases issued
    refine ⟨?_,?_⟩
    · rw [List.toFinset_card_of_nodup (b.lower.sort_nodup (· ≤ ·)).take,List.length_take,
        Finset.length_sort,Nat.min_eq_left enough]
    · intro x hx
      exact (Finset.mem_sort ..).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · split at issued <;> contradiction

theorem insufficient_iff [LinearOrder X] (k : Nat) (b : Bounds X) : ask k b = .insufficient ↔
    none ∈ guaranteed Bounds.compatible (admissibleReplies k) b := by
  rw [negative_iff]
  by_cases enough : k ≤ b.lower.card
  · have large := enough.trans (Finset.card_le_card b.included)
    simp [ask,enough,Nat.not_lt_of_ge large]
  · simp [ask,enough]

theorem pending_iff [LinearOrder X] (k : Nat) (b : Bounds X) :
    ask k b = .pending ↔ guaranteed Bounds.compatible (admissibleReplies k) b = ∅ := by
  by_cases enough : k ≤ b.lower.card
  · obtain ⟨w,subset,size⟩ := Finset.exists_subset_card_eq enough
    have possible := (witnesses_iff k b w).mpr ⟨size,subset⟩
    have nonempty : guaranteed Bounds.compatible (admissibleReplies k) b ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨_,possible⟩
    simp [ask,enough,nonempty]
  · by_cases tooFew : b.upper.card < k
    · have nonempty : guaranteed Bounds.compatible (admissibleReplies k) b ≠ ∅ :=
        Set.nonempty_iff_ne_empty.mp ⟨_,(negative_iff ..).mpr tooFew⟩
      simp [ask,enough,tooFew,nonempty]
    · have empty : guaranteed Bounds.compatible (admissibleReplies k) b = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro (_ | w) allowed
        · exact tooFew ((negative_iff ..).mp allowed)
        · obtain ⟨size,subset⟩ := (witnesses_iff ..).mp allowed
          exact enough (size ▸ Finset.card_le_card subset)
      simp [ask,enough,tooFew,empty]

example : let b : Bounds Nat := ⟨{4}, {4,9}, by decide⟩
    ask 0 b = .witnesses ∅ ∧ ask 1 b = .witnesses {4} ∧ ask 2 b = .pending ∧ ask 3 b = .insufficient := by
  simp [ask]

end Mettapedia.GSLT.Observation.DistinctStoppingQueries
