module

public import Mathlib.Data.List.Sort

/-!
# Stable runs of posting keys

One reading may give several equal answers. Keep a row for each of them.
A run is ordered by the search key alone. The sequence of rows at any
one key, including repetitions, is a second invariant.

Sorting the concatenation of two batches and merging their sorted runs
give exactly the same list. This permits refreshing an index without
matching the old occurrences again. A prefix of the old *whole* run
need not survive an edit. Only the rows within each key have this
prefix property.

The sort is Lean's stable merge sort. `combine` is the two-way stable
merge of Knuth, *The Art of Computer Programming*, vol. 3, §5.2.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Step.StableRuns

variable {α : Type*} (key : α → ℕ)

/-- Left wins ties. No comparison on the row itself is needed. -/
def before (a b : α) : Bool := decide (key a ≤ key b)

theorem trans (x y z : α) (h : before key x y) (i : before key y z) :
    before key x z := by
  simp only [before, decide_eq_true_eq] at *
  exact h.trans i

theorem total (x y : α) : (before key x y || before key y x) = true := by
  simpa only [before, Bool.or_eq_true, decide_eq_true_eq] using le_total (key x) (key y)

def Ordered (xs : List α) : Prop := xs.Pairwise (fun a b => key a ≤ key b)

def group (k : ℕ) (xs : List α) : List α := xs.filter (fun x => decide (key x = k))

def sort (xs : List α) : List α := xs.mergeSort (before key)

def combine (xs ys : List α) : List α := xs.merge ys (before key)

theorem ordered (xs : List α) : Ordered key (sort key xs) := by
  simpa only [Ordered, sort, before, decide_eq_true_eq] using
    List.pairwise_mergeSort (trans key) (total key) xs

theorem perm (xs : List α) : (sort key xs).Perm xs :=
  List.mergeSort_perm xs _

theorem group_sort (k : ℕ) (xs : List α) : group key k (sort key xs) = group key k xs := by
  have one : (group key k xs).Pairwise (fun a b => before key a b = true) := by
    apply List.pairwise_of_forall_mem_list
    intro a ma b mb
    have ha : key a = k := of_decide_eq_true (List.mem_filter.mp ma).2
    have hb : key b = k := of_decide_eq_true (List.mem_filter.mp mb).2
    simp [before, ha, hb]
  have sub : (group key k xs).Sublist (sort key xs) :=
    List.sublist_mergeSort (trans key) (total key) one List.filter_sublist
  have both := sub.filter (fun x => decide (key x = k))
  have keep : (group key k xs).filter (fun x => decide (key x = k)) = group key k xs :=
    List.filter_eq_self.mpr fun _ m => (List.mem_filter.mp m).2
  rw [keep] at both
  exact (both.eq_of_length ((perm key xs).filter _).length_eq.symm).symm

theorem ordered_combine {xs ys : List α} (left : Ordered key xs) (right : Ordered key ys) :
    Ordered key (combine key xs ys) := by
  have h := List.pairwise_merge (trans key) (total key) xs ys
    (by simpa only [Ordered, before, decide_eq_true_eq] using left)
    (by simpa only [Ordered, before, decide_eq_true_eq] using right)
  simpa only [Ordered, combine, before, decide_eq_true_eq] using h

@[simp] theorem group_cons (k : ℕ) (x : α) (xs : List α) :
    group key k (x :: xs) =
      if key x = k then x :: group key k xs else group key k xs := by
  simp [group, List.filter_cons]

theorem group_empty {k : ℕ} {xs : List α} (h : ∀ x ∈ xs, k < key x) :
    group key k xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [group_cons, ite_eq_right (h x (by simp)).ne']
    exact ih fun y m => h y (List.mem_cons_of_mem _ m)

/-- A newly added row never jumps past an older row of the same key. -/
theorem group_combine {xs ys : List α} (left : Ordered key xs) (k : ℕ) :
    group key k (combine key xs ys) = group key k xs ++ group key k ys := by
  unfold combine
  induction xs generalizing ys with
  | nil => simp [group]
  | cons x xs ih =>
    induction ys with
    | nil => simp [group]
    | cons y ys right =>
      by_cases h : before key x y = true
      · rw [List.cons_merge_cons_pos _ _ _ h, group_cons, ih (List.pairwise_cons.mp left).2,
          group_cons key k x]
        split <;> simp
      · rw [List.cons_merge_cons_neg _ _ _ h, group_cons, right, group_cons key k y]
        by_cases hit : key y = k
        · have lt : k < key x := by
            simp only [before, decide_eq_true_eq, hit] at h
            exact lt_of_not_ge h
          have none : group key k (x :: xs) = [] := by
            apply group_empty
            intro z hz
            rcases List.mem_cons.mp hz with rfl | m
            · exact lt
            · exact lt_of_lt_of_le lt ((List.pairwise_cons.mp left).1 z m)
          rw [none]
          simp [hit]
        · simp [hit]

/-- Ordering and the sequence within each key determine every position. -/
theorem eq_of_groups {xs ys : List α} (left : Ordered key xs) (right : Ordered key ys)
    (same : ∀ k, group key k xs = group key k ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simpa [group] using same (key y)
  | cons x xs ih =>
    cases ys with
    | nil => simpa [group] using same (key x)
    | cons y ys =>
      obtain ⟨lx,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨ry,rs⟩ := List.pairwise_cons.mp right
      have le : key x ≤ key y := by
        by_contra! h
        have none : group key (key y) (x :: xs) = [] := by
          apply group_empty
          intro z hz
          rcases List.mem_cons.mp hz with rfl | m
          · exact h
          · exact lt_of_lt_of_le h (lx z m)
        have eq := same (key y)
        rw [none, group_cons, ite_eq_left rfl] at eq
        contradiction
      have ge : key y ≤ key x := by
        by_contra! h
        have none : group key (key x) (y :: ys) = [] := by
          apply group_empty
          intro z hz
          rcases List.mem_cons.mp hz with rfl | m
          · exact h
          · exact lt_of_lt_of_le h (ry z m)
        have eq := same (key x)
        rw [none, group_cons, ite_eq_left rfl] at eq
        contradiction
      have eq := same (key x)
      rw [group_cons, ite_eq_left rfl, group_cons, ite_eq_left (le_antisymm ge le)] at eq
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      congr 1
      apply ih ls rs
      intro k
      have eq := same k
      rw [group_cons, group_cons] at eq
      split at eq
      · exact (List.cons.inj eq).2
      · exact eq

theorem sort_append (xs ys : List α) :
    sort key (xs ++ ys) = combine key (sort key xs) (sort key ys) := by
  apply eq_of_groups key (ordered key _) (ordered_combine key (ordered key _) (ordered key _))
  intro k
  rw [group_combine key (ordered key _), group_sort, group_sort, group_sort]
  exact List.filter_append xs ys

end Mettapedia.Machines.Step.StableRuns
