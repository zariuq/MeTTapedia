module

public import Mathlib.Data.Finset.Sort

/-!
# The increasing list of a finite set of naturals, computed by the kernel

`Finset.sort` sorts by `List.mergeSort`, which is defined by well-founded recursion, so the kernel
does not unfold it: `({i} : Finset ℕ).sort (· ≤ ·)` is not definitionally `[i]`. Insertion sort by
structural recursion is, and `sortedNaturals_eq_sort` proves it equal to Mathlib's sort. Definitions
whose values must compute use `sortedNaturals`; proofs rewrite it to `Finset.sort` to reuse its API.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.Nat.SortedNaturals

/-- Insert a number into an ascending list. -/
def insertSorted (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- Insertion sort of a list of numbers, by structural recursion. -/
def sortNat : List ℕ → List ℕ
  | [] => []
  | a :: l => insertSorted a (sortNat l)

theorem insertSorted_eq (a : ℕ) (l : List ℕ) : insertSorted a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih => simp [insertSorted, ih]

theorem sortNat_eq (l : List ℕ) : sortNat l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => simp [sortNat, List.insertionSort_nil]
  | cons a l ih => simp [sortNat, ih, insertSorted_eq]

/-- Permuted lists sort to the same list. -/
theorem sortNat_perm {l l' : List ℕ} (h : l.Perm l') : sortNat l = sortNat l' := by
  rw [sortNat_eq, sortNat_eq]
  exact (((List.perm_insertionSort _ l).trans h).trans
    (List.perm_insertionSort _ l').symm).eq_of_pairwise'
      (List.pairwise_insertionSort _ l) (List.pairwise_insertionSort _ l')

/-- The elements of a finite set of naturals in increasing order. -/
def sortedNaturals (D : Finset ℕ) : List ℕ :=
  Quot.liftOn D.val sortNat (fun _ _ h => sortNat_perm h)

/-- `sortedNaturals` is Mathlib's sorted list of the set. -/
theorem sortedNaturals_eq_sort (D : Finset ℕ) : sortedNaturals D = D.sort (· ≤ ·) := by
  rcases D with ⟨s, nd⟩
  induction s using Quot.inductionOn with
  | h l =>
    show sortNat l = _
    rw [sortNat_eq]
    refine ((List.perm_insertionSort _ l).trans ?_).eq_of_pairwise'
      (List.pairwise_insertionSort _ l) (Finset.pairwise_sort _ _)
    exact (Multiset.coe_eq_coe.1 (Finset.sort_eq (⟨Quot.mk _ l, nd⟩ : Finset ℕ) (· ≤ ·))).symm

@[simp] theorem mem_sortedNaturals {D : Finset ℕ} {d : ℕ} : d ∈ sortedNaturals D ↔ d ∈ D := by
  rw [sortedNaturals_eq_sort, Finset.mem_sort]

/-! ## Controls -/

/-- The empty set computes to the empty list. -/
theorem sortedNaturals_empty : sortedNaturals ∅ = [] := rfl

/-- A singleton computes to its element for a variable element, with no case analysis on it. -/
theorem sortedNaturals_singleton (i : ℕ) : sortedNaturals {i} = [i] := rfl

example : sortedNaturals {3, 1, 2} = [1, 2, 3] := by decide

example : sortedNaturals {3, 1, 2} ≠ [3, 1, 2] := by decide

example : sortedNaturals {2, 2, 0} = [0, 2] := by decide

example : sortedNaturals {2, 2, 0} ≠ [0, 2, 2] := by decide

end Mettapedia.Data.Nat.SortedNaturals
