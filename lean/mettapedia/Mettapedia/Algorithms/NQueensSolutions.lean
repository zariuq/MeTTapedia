module

public import Mettapedia.Algorithms.NQueensSummary
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Card

/-!
# Which boards does the queens search enumerate?

A row is a list position. The specification quantifies over pairs of rows,
independently of search order, recursion and the choice of safety test.
The solution set forgets multiplicity, so we prove uniqueness separately.
-/

@[expose] public section

namespace Mettapedia.Algorithms.NQueensSummary

set_option autoImplicit false

def Separated (board : List Int) : Prop :=
  ∀ (i j : Nat) (hi : i < board.length) (hj : j < board.length), i < j →
    board[i] ≠ board[j] ∧ |board[i] - board[j]| ≠ (j : Int) - i

def solutions (n : Nat) : Set (List Int) :=
  {b | b.length = n ∧ (∀ c ∈ b, 1 ≤ c ∧ c ≤ (n : Int)) ∧ Separated b}

private theorem distance_iff (c : Int) (xs : List Int) (d : Nat) :
    AbsScanSafe c xs d ↔ ∀ (i : Nat) (hi : i < xs.length),
      c ≠ xs[i] ∧ |c - xs[i]| ≠ (d : Int) + i := by
  induction xs generalizing d with
  | nil => simp [AbsScanSafe]
  | cons a xs ih =>
    rw [AbsScanSafe, ih]
    constructor
    · rintro ⟨col, diag, tail⟩ (_ | i) hi
      · simpa using And.intro col diag
      · simp only [List.getElem_cons_succ]
        rw [show (d : Int) + (↑(i+1) : Int) = ↑(d+1) + (i : Int) by omega]
        exact tail i (by simpa using hi)
    · intro h
      have head := h 0 (by simp)
      simp at head
      refine ⟨head.1, head.2, fun i hi => ?_⟩
      have atNext := h (i+1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at atNext
      rw [show (↑(d+1) : Int) + i = (d : Int) + ↑(i+1) by omega]
      exact atNext

theorem separated_cons_iff (c : Int) (xs : List Int) :
    Separated (c :: xs) ↔ ScanSafe c xs 1 ∧ Separated xs := by
  rw [← absScanSafe_iff, distance_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      have head := h 0 (i+1) (by simp) (by simpa using hi) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at head
      rw [show (↑(1 : Nat) : Int) + i = ↑(i+1) - (↑(0 : Nat) : Int) by omega]
      exact head
    · intro i j hi hj lt
      have tail := h (i+1) (j+1) (by simpa using hi) (by simpa using hj) (by omega)
      simp only [List.getElem_cons_succ] at tail
      rw [show (j : Int) - i = ↑(j+1) - (↑(i+1) : Int) by omega]
      exact tail
  · rintro ⟨head, tail⟩ (_ | i) (_ | j) hi hj lt
    · omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [show (↑(j+1) : Int) - (↑(0 : Nat) : Int) = ↑(1 : Nat) + (j : Int) by omega]
      exact head j (by simpa using hj)
    · omega
    · simp only [List.getElem_cons_succ]
      rw [show (↑(j+1) : Int) - ↑(i+1) = (j : Int) - i by omega]
      exact tail i j (by simpa using hi) (by simpa using hj) (by omega)

/-- The order of the positive columns chosen by counting down from n. -/
def columnsFor (n : Nat) : List Int :=
  ((List.range n).map fun i : Nat => (i : Int) + 1).reverse

theorem mem_columnsFor {n : Nat} {c : Int} :
    c ∈ columnsFor n ↔ 1 ≤ c ∧ c ≤ (n : Int) := by
  simp only [columnsFor, List.mem_reverse, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨(c-1).toNat, by omega, by omega⟩

private def Legal (n : Nat) (xs : List Int) : Prop :=
  (∀ c ∈ xs, 1 ≤ c ∧ c ≤ (n : Int)) ∧ Separated xs

private theorem extend_iff {n : Nat} {xs : List Int} {c : Int} :
    Legal n (c :: xs) ↔ c ∈ scanChoices (columnsFor n) xs ∧ Legal n xs := by
  simp only [Legal, List.forall_mem_cons, separated_cons_iff, scanChoices, List.mem_filter,
    mem_columnsFor, scanGuard_eq_decide, decide_eq_true_eq]
  tauto

private theorem legal_tail {n : Nat} (pre : List Int) {xs : List Int} :
    Legal n (pre ++ xs) → Legal n xs := by
  induction pre with
  | nil => exact id
  | cons _ _ ih => exact fun h => ih (extend_iff.mp h).2

/-- Each continuation fills exactly the remaining rows. Conversely every
legal completion has a first move that the filter must admit. -/
private theorem completion_iff (n k : Nat) (xs board : List Int) (valid : Legal n xs) :
    board ∈ enumerateScan (columnsFor n) k xs ↔
      Legal n board ∧ ∃ more : List Int, more.length = k ∧ board = more.reverse ++ xs := by
  induction k generalizing xs with
  | zero =>
    simp only [enumerateScan, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨valid, [], rfl, rfl⟩
    · rintro ⟨_, _, rfl, rfl⟩
      rfl
  | succ k ih =>
    rw [enumerateScan, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, rest⟩
      obtain ⟨legal, more, len, rfl⟩ := (ih _ (extend_iff.mpr ⟨hc, valid⟩)).mp rest
      exact ⟨legal, c :: more, by simp [len], by simp⟩
    · rintro ⟨legal, _ | ⟨c, more⟩, len, rfl⟩
      · simp at len
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at legal
      have valid' := legal_tail _ legal
      exact ⟨c, (extend_iff.mp valid').1, (ih _ valid').mpr
        ⟨by simpa using legal, more, by simpa using len, by simp⟩⟩

private theorem unique_completions (n k : Nat) (xs : List Int) (valid : Legal n xs) :
    (enumerateScan (columnsFor n) k xs).Nodup := by
  induction k generalizing xs with
  | zero => simp [enumerateScan]
  | succ k ih =>
    rw [enumerateScan, List.nodup_flatMap]
    have unique : (columnsFor n).Nodup :=
      List.nodup_reverse.mpr (List.nodup_range.map (by intro i j h; dsimp at h; omega))
    constructor
    · exact fun c hc => ih _ (extend_iff.mpr ⟨hc, valid⟩)
    · apply List.Pairwise.imp_of_mem _ (unique.filter (fun c => scanGuard c xs 1))
      intro a b ha hb different
      apply List.disjoint_left.mpr
      intro board left right
      obtain ⟨_, u, hu, h₁⟩ :=
        (completion_iff n k (a :: xs) board (extend_iff.mpr ⟨ha, valid⟩)).mp left
      obtain ⟨_, v, hv, h₂⟩ :=
        (completion_iff n k (b :: xs) board (extend_iff.mpr ⟨hb, valid⟩)).mp right
      have h := List.append_inj_right (h₁.symm.trans h₂) (by simp [hu, hv])
      exact different (List.cons.inj h).1

private theorem legal_empty (n : Nat) : Legal n [] := by simp [Legal, Separated]

theorem search_iff (n : Nat) (board : List Int) :
    board ∈ enumerateScan (columnsFor n) n [] ↔ board ∈ solutions n := by
  rw [completion_iff n n [] board (legal_empty n)]
  constructor
  · rintro ⟨legal, more, len, rfl⟩
    exact ⟨by simp [len], legal⟩
  · rintro ⟨len, legal⟩
    exact ⟨legal, board.reverse, by simp [len], by simp⟩

/-- Both search methods enumerate the complete solution set once each. -/
theorem queens_exactly_once (n : Nat) :
    (enumerateScan (columnsFor n) n []).Nodup ∧
    (enumerateSummary (columnsFor n) n [] empty).Nodup ∧
    ∀ board, board ∈ enumerateSummary (columnsFor n) n [] empty ↔ board ∈ solutions n := by
  have same := enumeration_equal (columnsFor n) n []
  change _ = enumerateSummary _ _ _ empty at same
  rw [← same]
  exact ⟨unique_completions n n [] (legal_empty n), unique_completions n n [] (legal_empty n),
    search_iff n⟩

theorem solution_count (n : Nat) :
    (solutions n).ncard = (enumerateScan (columnsFor n) n []).length := by
  have support : ((enumerateScan (columnsFor n) n []).toFinset : Set (List Int)) =
      solutions n := by
    ext board
    exact List.mem_toFinset.trans (search_iff n board)
  rw [← support, Set.ncard_coe_finset, List.toFinset_card_of_nodup (queens_exactly_once n).1]

set_option maxHeartbeats 1600000 in
/-- Kernel reduction of the finite search counts the boards satisfying
the independent row-pair specification. -/
theorem eight_queens : (solutions 8).ncard = 92 := by
  rw [solution_count]
  decide +kernel

end Mettapedia.Algorithms.NQueensSummary
