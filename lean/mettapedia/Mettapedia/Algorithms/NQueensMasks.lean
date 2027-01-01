module

public import Mettapedia.Algorithms.NQueensSolutions
public import Mettapedia.Algorithms.FiniteScan

/-!
# Finite sets of threatened lines as three natural numbers

Column and sum keys are nonnegative. Difference keys can be negative,
so store column − row at bit column − row + n. The width is unbounded.
A change of representation may neither sort nor deduplicate answers.
-/

@[expose] public section

namespace Mettapedia.Algorithms.NQueensSummary.Masks

set_option autoImplicit false

open Mettapedia.Algorithms.FiniteScan

/-- Project the occupied lines onto the particular row being queried. -/
def threats (x : Int) (d : Nat) : Finset Int := {x, x + d, x - d}

def attacked (xs : List Int) (d : Nat) : Finset Int :=
  keys threats (fun _ i => i + 1) xs d

theorem clear_iff_safe (q : Int) (xs : List Int) (d : Nat) :
    q ∉ attacked xs d ↔ ScanSafe q xs d := by
  induction xs generalizing d with
  | nil => simp [attacked, keys, ScanSafe]
  | cons x xs ih =>
    change q ∉ threats x d ∪ attacked xs (d + 1) ↔ _
    have up : q = x + d ↔ q - x = (d : Int) := by omega
    have down : q = x - d ↔ x - q = (d : Int) := by omega
    simp only [Finset.mem_union, not_or, ih, threats, Finset.mem_insert,
      Finset.mem_singleton, ScanSafe, up, down, and_assoc]

theorem threats_fit {n d : Nat} {xs : List Int}
    (cols : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) (depth : xs.length + d ≤ n + 1) :
    Fits (1 - n) (3 * n) (attacked xs d) := by
  induction xs generalizing d with
  | nil => simp [Fits, attacked, keys]
  | cons x xs ih =>
    have col := cols x (by simp)
    simp only [List.length_cons] at depth
    intro q hq
    change q ∈ threats x d ∪ attacked xs (d + 1) at hq
    rcases Finset.mem_union.mp hq with h | h
    · simp only [threats, Finset.mem_insert, Finset.mem_singleton] at h
      omega
    · exact ih (fun y hy => cols y (List.mem_cons_of_mem _ hy)) (by omega) q h

/-- In contrast to the three sets threaded across the board, a single
mask can serve all choices at a given row. It needs no bound on queries. -/
theorem row_index {n : Nat} {xs : List Int}
    (cols : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) (depth : xs.length ≤ n) :
    ∃ mask < 2 ^ (3 * n), ∀ cs : List Int,
      scanChoices cs xs = cs.filter (fun q => !member (1 - n) (3 * n) mask q) := by
  obtain ⟨m, hm, exactKeys⟩ := (encodable _ _ _).mp
    (threats_fit (d := 1) cols (by omega))
  refine ⟨m, hm, fun cs => List.filter_congr fun q _ => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [scanGuard_eq_decide, decide_eq_true_eq, ← clear_iff_safe, ← exactKeys]
  simp

/-- Without the offset, the diagonals through (row 2, column 1)
and (row 2, column 2) would be assigned the same bit. -/
theorem unshifted_collision (size : Nat) (h : 2 < size) :
    bit (1 - 2) = bit (2 - 2) ∧ bit (1 - 2 + size) ≠ bit (2 - 2 + size) := by
  refine ⟨by decide, ?_⟩
  intro eq
  have seen := congrArg (fun mask : Nat => mask.testBit (1 - 2 + (size : Int)).toNat) eq
  simp only [bit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq,
    decide_true, eq_comm (a := true)] at seen
  omega

structure Board where
  columns : Nat
  sums : Nat
  differences : Nat

def Represents (n : Nat) (b : Board) (s : Summary) : Prop :=
  Stores b.columns 0 s.columns ∧ Stores b.sums 0 s.sumDiagonals ∧
  Stores b.differences n s.differenceDiagonals

def place (n : Nat) (b : Board) (row col : Int) : Board :=
  ⟨b.columns ||| bit col, b.sums ||| bit (col + row),
    b.differences ||| bit (col - row + n)⟩

def safe (n : Nat) (b : Board) (row col : Int) : Bool :=
  decide (b.columns &&& bit col = 0 ∧ b.sums &&& bit (col + row) = 0 ∧
    b.differences &&& bit (col - row + n) = 0)

variable {n row : Nat} {col : Int} {b : Board} {s : Summary}

theorem placed (h : Represents n b s) (room : row < n) (pos : 1 ≤ col) :
    Represents n (place n b row col) (insert row col s) := by
  obtain ⟨c, u, d⟩ := h
  exact ⟨by simpa [place, insert] using c.add (x := col) (by omega),
    by simpa [place, insert] using u.add (x := col + row) (by omega),
    d.add (x := col - row) (by omega)⟩

theorem safe_iff (h : Represents n b s) (room : row < n) (pos : 1 ≤ col) :
    safe n b row col = true ↔ AllowedAt row col s := by
  obtain ⟨c, u, d⟩ := h
  have up : 0 ≤ col + row := by omega
  have down : 0 ≤ col - row + n := by omega
  simp [safe, clear_iff, AllowedAt, c col, u (col + row), d (col - row),
    up, down, show 0 ≤ col by omega]

def search (n : Nat) (candidates : List Int) : Nat → List Int → Board → List (List Int)
  | 0, xs, _ => [xs]
  | k + 1, xs, board =>
      (candidates.filter (safe n board xs.length)).flatMap fun c =>
        search n candidates k (c :: xs) (place n board xs.length c)

/-- Even when candidates repeat, every occurrence keeps its position. -/
theorem search_eq {candidates xs : List Int} {k : Nat}
    (pos : ∀ i ∈ candidates, 1 ≤ i) (room : xs.length + k ≤ n)
    (h : Represents n b s) :
    search n candidates k xs b = enumerateSummary candidates k xs s := by
  induction k generalizing b s xs with
  | zero => rfl
  | succ k ih =>
    have fits : xs.length < n := by omega
    have choices : candidates.filter (safe n b xs.length) =
        summaryChoices candidates xs.length s := by
      apply List.filter_congr
      intro i hi
      apply Bool.eq_iff_iff.mpr
      rw [safe_iff h fits (pos i hi), decide_eq_true_eq]
    rw [search, enumerateSummary, choices]
    apply List.flatMap_congr
    intro i hi
    have member := (List.mem_filter.mp hi).1
    exact ih (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using room)
      (placed h fits (pos i member))

theorem all_boards (n : Nat) :
    search n (columnsFor n) n [] ⟨0, 0, 0⟩ = enumerateScan (columnsFor n) n [] := by
  rw [enumeration_equal]
  apply search_eq (fun _ hi => (mem_columnsFor.mp hi).1) (by simp)
  simp [Represents, Stores, ofPlaced, summarize, empty]

theorem exactly_once (n : Nat) :
    (search n (columnsFor n) n [] ⟨0, 0, 0⟩).Nodup ∧
      ∀ board, board ∈ search n (columnsFor n) n [] ⟨0, 0, 0⟩ ↔ board ∈ solutions n := by
  rw [all_boards]
  exact ⟨(queens_exactly_once n).1, search_iff n⟩

theorem eight :
    (search 8 (columnsFor 8) 8 [] ⟨0, 0, 0⟩).length = 92 := by
  rw [all_boards, ← solution_count, eight_queens]

/-! ## Testing existence with whole rows of bits

This observer ignores order and repetition. Shift the diagonal masks
to the row being asked about and visit only available columns. Stop
at the first possible completion. The enumeration above remains the
comparison for the full list.
-/

def columns : List Int → Nat
  | [] => 0
  | c :: tail => columns tail ||| bit c

theorem member {cs : List Int} (pos : ∀ c ∈ cs, 1 ≤ c) (i : Nat) :
    (columns cs).testBit i = true ↔ (i : Int) ∈ cs := by
  induction cs with
  | nil => simp [columns]
  | cons c tail ih =>
    obtain ⟨hc, rest⟩ := List.forall_mem_cons.mp pos
    have eq : c.toNat = i ↔ (i : Int) = c := by omega
    simp [columns, bit, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih rest, eq, or_comm]

def pack (n : Nat) : List Int → Board
  | [] => ⟨0, 0, 0⟩
  | c :: xs => place n (pack n xs) xs.length c

theorem represents_pack {xs : List Int} (pos : ∀ c ∈ xs, 1 ≤ c) (room : xs.length ≤ n) :
    Represents n (pack n xs) (ofPlaced xs) := by
  induction xs with
  | nil => simp [pack, Represents, Stores, ofPlaced, summarize, empty]
  | cons c xs ih =>
    obtain ⟨hc, rest⟩ := List.forall_mem_cons.mp pos
    rw [pack, ofPlaced_cons]
    exact placed (ih rest (Nat.le_of_succ_le room)) room hc

def free (menu : Nat) (b : Board) (row left : Nat) :=
  menu ^^^ (menu &&& (b.columns ||| (b.sums >>> row) ||| (b.differences >>> left)))

theorem free_iff {cs : List Int} (pos : ∀ c ∈ cs, 1 ≤ c) (left i : Nat) :
    (free (columns cs) b row left).testBit i = true ↔
      (i : Int) ∈ cs ∧ safe (row + left) b row i = true := by
  have up : ((i : Int) + row).toNat = row + i := by omega
  have down : ((i : Int) - row + ↑(row + left : Nat)).toNat = left + i := by omega
  rw [← member pos]
  simp only [free, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    safe, decide_eq_true_eq, clear_iff, up, down, Int.toNat_natCast]
  cases (columns cs).testBit i <;> cases b.columns.testBit i <;>
    cases b.sums.testBit (row + i) <;> cases b.differences.testBit (left + i) <;> decide

private theorem drop_lt {m : Nat} (h : m ≠ 0) : m % 2 ^ m.log2 < m :=
  lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.log2_self_le h)

def anyBit (test : Nat → Bool) (m : Nat) : Bool :=
  if h : m = 0 then false
  else test m.log2 || anyBit test (m % 2 ^ m.log2)
termination_by m
decreasing_by exact drop_lt h

theorem anyBit_iff (test : Nat → Bool) (m : Nat) :
    anyBit test m = true ↔ ∃ i, m.testBit i = true ∧ test i = true := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [anyBit]
    by_cases zero : m = 0
    · simp [zero]
    rw [dite_eq_right zero, Bool.or_eq_true, ih _ (drop_lt zero)]
    constructor
    · rintro (yes | ⟨i, inside, yes⟩)
      · exact ⟨_, Nat.testBit_log2 zero, yes⟩
      · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at inside
        exact ⟨i, inside.2, yes⟩
    · rintro ⟨i, on, yes⟩
      by_cases last : i = m.log2
      · exact .inl (last ▸ yes)
      have below : i < m.log2 := by
        by_contra! h
        have high := (Nat.log2_lt zero).mp (show m.log2 < i by omega)
        exact Bool.false_ne_true ((Nat.testBit_lt_two_pow high).symm.trans on)
      exact .inr ⟨i, by simp [Nat.testBit_mod_two_pow, below, on], yes⟩

def extendable (menu : Nat) : Nat → Nat → Board → Bool
  | _, 0, _ => true
  | row, k+1, b =>
    anyBit (fun i => extendable menu (row+1) k (place (row+(k+1)) b row i))
      (free menu b row (k+1))

theorem extendable_iff {cs : List Int} (pos : ∀ c ∈ cs, 1 ≤ c) (k : Nat) (xs : List Int)
    (b : Board) :
    extendable (columns cs) xs.length k b = true ↔
      ∃ ys, ys ∈ search (xs.length + k) cs k xs b := by
  induction k generalizing b xs with
  | zero => simp [extendable, search]
  | succ k ih =>
    rw [extendable, anyBit_iff, search]
    constructor
    · rintro ⟨i, allowed, deeper⟩
      obtain ⟨mem, ok⟩ := (free_iff pos _ _).mp allowed
      obtain ⟨ys, found⟩ := (ih ((i : Int) :: xs) _).mp deeper
      have len : ((i : Int) :: xs).length + k = xs.length + (k+1) := by simp; omega
      rw [len] at found
      exact ⟨ys, List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨mem,ok⟩, found⟩⟩
    · rintro ⟨ys, found⟩
      obtain ⟨c, allowed, deeper⟩ := List.mem_flatMap.mp found
      have hc := pos c (List.mem_filter.mp allowed).1
      have eq : (c.toNat : Int) = c := by omega
      refine ⟨c.toNat, (free_iff pos _ _).mpr ?_, ?_⟩
      · rw [eq]
        exact List.mem_filter.mp allowed
      · rw [eq]
        apply (ih (c :: xs) _).mpr
        have len : (c :: xs).length + k = xs.length + (k+1) := by simp; omega
        rw [len]
        exact ⟨ys, deeper⟩

theorem from_board {cs xs : List Int} (pos : ∀ c ∈ cs, 1 ≤ c) (prior : ∀ c ∈ xs, 1 ≤ c)
    (k : Nat) :
    extendable (columns cs) xs.length k (pack (xs.length + k) xs) = true ↔
      ∃ ys, ys ∈ enumerateScan cs k xs := by
  rw [extendable_iff pos, search_eq pos le_rfl (represents_pack prior (by omega)), enumeration_equal]

#print axioms free_iff
#print axioms anyBit_iff
#print axioms from_board

end Mettapedia.Algorithms.NQueensSummary.Masks
