module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Induction

/-!
# Maintaining ranked occurrences under extension

Scores may tie and identities may repeat. The retained order is the
original order on every tie. A bounded list suffices for arbitrary future
appends at a fixed score function, but not for withdrawals or for exact
checking that may discard a prefix of candidates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.Retrieval.StablePrefix

variable {X D : Type} [LinearOrder D] (d : X → D)

def insert : ℕ → X → List X → List X
  | 0, _, _ => []
  | _+1, x, [] => [x]
  | k+1, x, y :: ys =>
    if d x < d y then x :: (y :: ys).take k
    else y :: insert k x ys

def rank (xs : List X) : List X :=
  xs.foldl (fun ys x => List.orderedInsert (fun a b => d a < d b) x ys) []

def advance (k : ℕ) (held more : List X) : List X :=
  more.foldl (fun ys x => insert d k x ys) held

theorem bounded (k : ℕ) (x : X) (ys : List X) :
    insert d k x (ys.take k) = (List.orderedInsert (fun a b => d a < d b) x ys).take k := by
  induction k generalizing ys with
  | zero => simp [insert]
  | succ k ih =>
    cases ys with
    | nil => simp [insert]
    | cons y ys =>
      by_cases h : d x < d y
      · simp [insert, h]
        cases k <;> simp [List.take_take]
      · simp [insert, h, ih]

theorem advance_exact (k : ℕ) (xs ys : List X) :
    advance d k ((rank d xs).take k) ys = (rank d (xs ++ ys)).take k := by
  induction ys generalizing xs with
  | nil => simp [advance]
  | cons y ys ih =>
    rw [← List.singleton_append, ← List.append_assoc, ← ih]
    simp [advance, rank, bounded]

theorem retained (k : ℕ) (xs : List X) :
    advance d k [] xs = (rank d xs).take k := by
  simpa [rank] using advance_exact d k [] xs

theorem ranked_perm (xs : List X) : (rank d xs).Perm xs := by
  induction xs using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton xs x ih =>
    have step := List.perm_orderedInsert (fun a b => d a < d b) x (rank d xs)
    simpa [rank] using step.trans ((ih.cons x).trans (List.perm_append_comm : ([x] ++ xs).Perm (xs ++ [x])))

theorem sorted_insert (x : X) (ys : List X)
    (h : ys.Pairwise fun a b => d a ≤ d b) :
    (List.orderedInsert (fun a b => d a < d b) x ys).Pairwise fun a b => d a ≤ d b := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    rw [List.orderedInsert_cons]
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy.le
      · exact hxy.le.trans (h.1 z hz)
    · rename_i hyx
      refine List.pairwise_cons.mpr ⟨?_, ih h.2⟩
      intro z hz
      rw [List.mem_orderedInsert] at hz
      rcases hz with rfl | hz
      · exact le_of_not_gt hyx
      · exact h.1 z hz

theorem sorted (xs : List X) : (rank d xs).Pairwise fun a b => d a ≤ d b := by
  induction xs using List.reverseRecOn with
  | nil => simp [rank]
  | append_singleton ys x ih => simpa [rank] using sorted_insert d x _ ih

/-- Strict insertion walks past all previous ties. -/
theorem append_tie (x : X) (ys : List X) (score : D)
    (h : ys.Pairwise fun a b => d a ≤ d b) :
    (List.orderedInsert (fun a b => d a < d b) x ys).filter (fun a => decide (d a = score)) =
      (ys ++ [x]).filter (fun a => decide (d a = score)) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    rw [List.orderedInsert_cons]
    split
    · rename_i hxy
      by_cases hx : d x = score
      · have diff : ∀ z ∈ y :: ys, ¬ d z = score := by
          intro z hz
          rw [← hx]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxy.ne'
          · exact (hxy.trans_le (h.1 z hz)).ne'
        have empty : (y :: ys).filter (fun a => decide (d a = score)) = [] :=
          List.filter_eq_nil_iff.mpr (by simpa using diff)
        rw [List.filter_cons, List.filter_append, empty]
        simp [hx]
      · rw [List.filter_cons, List.filter_append]; simp [hx]
    · rename_i hyx
      rw [List.filter_cons, List.cons_append, List.filter_cons, ih h.2]

theorem stable (xs : List X) (score : D) :
    (rank d xs).filter (fun a => decide (d a = score)) =
      xs.filter (fun a => decide (d a = score)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys x ih =>
    have step := append_tie d x (rank d ys) score (sorted d ys)
    rw [List.filter_append, ih] at step
    simpa [rank] using step

theorem no_withdraw :
    ¬ ∃ erase : List ℕ → List ℕ, ∀ xs : List ℕ,
      erase (advance id 1 [] xs) = advance id 1 [] (xs.erase 0) := by
  rintro ⟨erase, all⟩
  have one : erase [0] = [1] := all [0,1]
  have two : erase [0] = [2] := all [0,2]
  exact (by decide : [1] ≠ [2]) (one.symm.trans two)

end Mettapedia.Algorithms.Retrieval.StablePrefix
