module

public import Mathlib.Data.Finset.Sort
public import Mettapedia.Machines.Specialization.RecordedReuse

/-!
# Importing local answer variables in standard term order

Two projections of the same returned syntax are relevant here. Occurrences
determine sharing and position. The total order on variable identities
determines comparisons. Seeding the importer with the sorted support
preserves both. Replacing this support with first-occurrence order loses
comparisons even when every equality test is preserved.

The order statement is local to one invocation. A context that can compare
against an earlier activation needs additional evidence or the ordinary
execution. Equality across fresh activations needs only disjointness.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.OrderedResultImport

variable {V : Type} [LinearOrder V]

def remember (seen : List V) (x : V) :=
  if x ∈ seen then seen else seen.orderedInsert (· ≤ ·) x

def support (xs : List V) := xs.foldl remember []

theorem remember_sorted {seen : List V} (sorted : seen.SortedLT) (v : V) :
    (remember seen v).SortedLT := by
  unfold remember
  split
  · exact sorted
  · rename_i missing
    have le := List.Pairwise.orderedInsert v seen sorted.sortedLE.pairwise
    exact le.sortedLE.sortedLT_of_nodup
      ((List.perm_orderedInsert (· ≤ ·) v seen).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨missing, sorted.nodup⟩))

theorem inventory (xs seen : List V) (sorted : seen.SortedLT) :
    (xs.foldl remember seen).SortedLT ∧
    ∀ x, x ∈ xs.foldl remember seen ↔ x ∈ xs ∨ x ∈ seen := by
  induction xs generalizing seen with
  | nil => exact ⟨sorted, by simp⟩
  | cons y ys ih =>
    obtain ⟨order, members⟩ := ih _ (remember_sorted sorted y)
    refine ⟨order, fun x => ?_⟩
    rw [List.foldl_cons, members, List.mem_cons]
    unfold remember
    split
    · grind
    · rw [List.mem_orderedInsert]
      tauto

theorem support_exact (xs : List V) : support xs = xs.toFinset.sort := by
  obtain ⟨sorted, members⟩ := inventory xs [] (by
    rw [List.sortedLT_iff_strictMono_get]
    intro i
    exact Fin.elim0 i)
  apply sorted.eq_of_mem_iff xs.toFinset.sortedLT_sort
  intro x
  simp [members]

/-- Importer slots start at one. -/
def slot (xs : List V) (v : V) : Nat := (support xs).idxOf v + 1

theorem preserves_order (xs : List V) {x y : V} (hx : x ∈ xs) (hy : y ∈ xs) :
    slot xs x < slot xs y ↔ x < y := by
  let a : xs.toFinset := ⟨x, List.mem_toFinset.mpr hx⟩
  let b : xs.toFinset := ⟨y, List.mem_toFinset.mpr hy⟩
  have law := (xs.toFinset.orderIsoOfFin rfl).symm.lt_iff_lt (x := a) (y := b)
  unfold slot
  rw [support_exact, Nat.succ_lt_succ_iff]
  exact law

theorem preserves_alias (xs : List V) {x y : V} (hx : x ∈ xs) (hy : y ∈ xs) :
    slot xs x = slot xs y ↔ x = y := by
  refine ⟨fun eq => ?_, fun h => congrArg (slot xs) h⟩
  rcases lt_trichotomy x y with h | h | h
  · exact ((preserves_order xs hx hy).mpr h).ne eq |>.elim
  · exact h
  · exact ((preserves_order xs hy hx).mpr h).ne eq.symm |>.elim

/-- Permitting a local ordering observer requires more than alias
preservation. Even projected or repeated variables from the returned
batch can be sorted in the imported order. -/
theorem sort_projection (xs selected : List V) (covered : selected ⊆ xs) :
    (selected.insertionSort (· ≤ ·)).map (slot xs) =
      (selected.map (slot xs)).insertionSort (· ≤ ·) := by
  apply List.map_insertionSort
  intro x hx y hy
  rw [← not_lt, ← not_lt (a := slot xs y), preserves_order xs (covered hy) (covered hx)]

theorem observer_after_sort {R : Type} (xs selected : List V) (covered : selected ⊆ xs)
    (observe : List Nat → R) :
    observe ((selected.insertionSort (· ≤ ·)).map (slot xs)) =
      observe ((selected.map (slot xs)).insertionSort (· ≤ ·)) :=
  congrArg observe (sort_projection xs selected covered)

def importAt (epoch : Nat) (xs : List V) :=
  xs.map fun v => (epoch, slot xs v)

theorem disjoint {i j : Nat} (different : i ≠ j) (xs ys : List V) :
    List.Disjoint (importAt i xs) (importAt j ys) := by
  intro v hv hw
  obtain ⟨_, _, eq⟩ := List.mem_map.mp hv
  obtain ⟨_, _, eq'⟩ := List.mem_map.mp hw
  exact different (congrArg Prod.fst (eq.trans eq'.symm))

theorem traversal_changes_order :
    let xs := [9, 3, 9]
    xs.idxOf 9 < xs.idxOf 3 ∧ slot xs 3 < slot xs 9 ∧
      importAt 7 xs = [(7, 2), (7, 1), (7, 2)] := by
  have computed : support [9, 3, 9] = [3, 9] := by
    simp [support, remember]
  simp only [slot, importAt, computed]
  decide

/-- Two increasing embeddings can disagree on which side of a variable
in the surrounding context the result lies. -/
theorem external_order_needs_a_guard :
    let earlier := fun x => x + 1
    let later := fun x => x + 10
    StrictMono earlier ∧ StrictMono later ∧ earlier 3 < 7 ∧ ¬ later 3 < 7 := by
  refine ⟨fun a b h => Nat.add_lt_add_right h _, fun a b h => Nat.add_lt_add_right h _, ?_, ?_⟩
  · decide
  · decide

end Mettapedia.Machines.Specialization.OrderedResultImport
