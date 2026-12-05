module

public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Iterate

/-!
# Tabulating a cell in a one-dimensional cellular automaton

The local rule determines one update from three neighboring cells. Two
executors compute the same cell in the same synchronous evolution. The
recursive executor recomputes overlapping dependencies. The tabulated
executor computes each cell of a finite row once, then computes the next
row from that snapshot.

The counters charge applications of the local rule. For one cell after
`time` ticks, the recursive executor uses `(3 ^ time - 1) / 2` applications
and tabulation uses `time * time`. Cells of the initial row are given inputs.
The count measures this pair of algorithms for any local rule of radius one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.CellularAutomata

universe u

abbrev Row (α : Type u) := Int → α
abbrev LocalRule (α : Type u) := α → α → α → α

variable {α : Type u}

/-- Every updated cell reads its three neighbors in the preceding row. -/
def tick (rule : LocalRule α) (row : Row α) : Row α :=
  fun i => rule (row (i - 1)) (row i) (row (i + 1))

def generation (rule : LocalRule α) (initial : Row α) (time : Nat) : Row α :=
  (tick rule)^[time] initial

/-- A recursive evaluation, with one charge per application of the local
rule. Overlapping recursive calls are evaluated independently. -/
def recursive (rule : LocalRule α) (initial : Row α) : Nat → Int → α × Nat
  | 0, i => (initial i, 0)
  | time + 1, i =>
      let left := recursive rule initial time (i - 1)
      let middle := recursive rule initial time i
      let right := recursive rule initial time (i + 1)
      (rule left.1 middle.1 right.1, left.2 + middle.2 + right.2 + 1)

theorem recursive_correct (rule : LocalRule α) (initial : Row α) (time : Nat) (i : Int) :
    (recursive rule initial time i).1 = generation rule initial time i := by
  induction time generalizing i with
  | zero => rfl
  | succ time ih =>
      simp only [recursive, ih, generation, Function.iterate_succ_apply', tick]

private theorem recursive_count (rule : LocalRule α) (initial : Row α) (time : Nat) (i : Int) :
    2 * (recursive rule initial time i).2 + 1 = 3 ^ time := by
  induction time generalizing i with
  | zero => rfl
  | succ time ih =>
      have left := ih (i - 1)
      have middle := ih i
      have right := ih (i + 1)
      simp only [recursive, Nat.pow_succ]
      omega

theorem recursive_applications (rule : LocalRule α) (initial : Row α) (time : Nat) (i : Int) :
    (recursive rule initial time i).2 = (3 ^ time - 1) / 2 := by
  have count := recursive_count rule initial time i
  omega

/-- Start at a given coordinate and read a finite row left to right. -/
def window (row : Row α) (left : Int) (width : Nat) : List α :=
  List.ofFn fun offset : Fin width => row (left + (offset.val : Int))

def neighborhoods (cells : List α) : List (α × α × α) :=
  cells.zip ((cells.drop 1).zip (cells.drop 2))

@[simp] theorem neighborhoods_length (cells : List α) :
    (neighborhoods cells).length = cells.length - 2 := by
  simp only [neighborhoods, List.length_zip, List.length_drop]
  omega

/-- A finite row supplies the updated cells strictly inside its ends. -/
def sweep (rule : LocalRule α) (cells : List α) : List α :=
  (neighborhoods cells).map fun (a, b, c) => rule a b c

private theorem sweep_window (rule : LocalRule α) (row : Row α) (left : Int) (width : Nat) :
    sweep rule (window row left (width + 2)) = window (tick rule row) (left + 1) width := by
  apply List.ext_getElem
  · simp [sweep, window]
  · intro j leftBound rightBound
    simp only [sweep, neighborhoods, List.getElem_map, List.getElem_zip, List.getElem_drop,
      window, List.getElem_ofFn, tick]
    congr 2 <;> omega

/-- Tabulate successive rows of the dependency region. Every neighborhood
receives one rule application, and all later lookups use the resulting row. -/
def tabulate (rule : LocalRule α) : Nat → List α → List α × Nat
  | 0, cells => (cells, 0)
  | time + 1, cells =>
      let next := sweep rule cells
      let result := tabulate rule time next
      (result.1, next.length + result.2)

/-- A radius-one dependency cone at time `time` starts with exactly
`2 * time + 1` cells. -/
def tabulateCell (rule : LocalRule α) (initial : Row α) (time : Nat) (i : Int) :
    List α × Nat :=
  tabulate rule time (window initial (i - (time : Int)) (2 * time + 1))

theorem tabulateCell_correct (rule : LocalRule α) (initial : Row α) (time : Nat) (i : Int) :
    tabulateCell rule initial time i = ([generation rule initial time i], time * time) := by
  induction time generalizing initial i with
  | zero => simp [tabulateCell, tabulate, window, generation, List.ofFn_succ]
  | succ time ih =>
      have width : 2 * (time + 1) + 1 = (2 * time + 1) + 2 := by omega
      have left : i - ((time + 1 : Nat) : Int) + 1 = i - (time : Int) := by omega
      have next := ih (tick rule initial) i
      rw [tabulateCell] at next
      rw [tabulateCell, tabulate, width, sweep_window, left, next]
      have sum : (2 * time + 1) + time * time = (time + 1) * (time + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      simp [window, generation, Function.iterate_succ_apply, sum]

/-- Repeated dependencies strictly increase the rule applications of the
recursive executor once the cone spans at least three ticks. -/
theorem tabulation_saves_applications (rule : LocalRule α) (initial : Row α) (time : Nat) (i : Int)
    (three : 3 ≤ time) :
    (tabulateCell rule initial time i).2 < (recursive rule initial time i).2 := by
  have compare : 2 * (time * time) + 1 < 3 ^ time := by
    induction time with
    | zero => omega
    | succ time ih =>
        by_cases small : time < 3
        · have two : time = 2 := by omega
          subst time
          decide
        · have previous := ih (by omega)
          have lower : time ≤ time * time := by
            simpa using Nat.mul_le_mul_right time (show 1 ≤ time by omega)
          simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
  rw [tabulateCell_correct]
  have count := recursive_count rule initial time i
  omega

/-- The tabulated executor needs only the cells of the given initial window.
Agreement there allows reuse across otherwise different input rows. -/
theorem generation_eq_of_window_eq (rule : LocalRule α) {initial other : Row α} (time : Nat) (i : Int)
    (agrees : window initial (i - (time : Int)) (2 * time + 1) =
      window other (i - (time : Int)) (2 * time + 1)) :
    generation rule initial time i = generation rule other time i := by
  have same : tabulateCell rule initial time i = tabulateCell rule other time i :=
    congrArg (tabulate rule time) agrees
  rw [tabulateCell_correct, tabulateCell_correct] at same
  exact List.singleton_inj.mp (congrArg Prod.fst same)

/-- The eight entries of Wolfram's Rule 110, ordered by the neighborhood. -/
def rule110 : LocalRule Bool
  | false, false, false => false
  | false, false, true => true
  | false, true, false => true
  | false, true, true => true
  | true, false, false => false
  | true, false, true => true
  | true, true, false => true
  | true, true, true => false

def adjacentOnes : Row Bool := fun i => i == 0 || i == 1

theorem rule110_tabulation_example :
    recursive rule110 adjacentOnes 5 0 = (true, 121) ∧
      tabulateCell rule110 adjacentOnes 5 0 = ([true], 25) := by decide +kernel

/-- Updating one cell in place changes which row subsequent readers see. -/
def overwrite (rule : LocalRule α) (row : Row α) (atIndex : Int) : Row α :=
  fun i => if i = atIndex then tick rule row i else row i

theorem rule110_snapshot_matters :
    tick rule110 adjacentOnes 0 = true ∧
      overwrite rule110 (overwrite rule110 adjacentOnes (-1)) 0 0 = false := by decide +kernel

/-- A stored value keyed by position alone cannot answer all generations. -/
theorem rule110_position_only_unsound :
    ¬ ∃ table : Row Bool, ∀ time i, table i = generation rule110 adjacentOnes time i := by
  rintro ⟨table, agrees⟩
  have before : generation rule110 adjacentOnes 0 (-1) = false := by decide +kernel
  have after : generation rule110 adjacentOnes 1 (-1) = true := by decide +kernel
  have same := (agrees 0 (-1)).symm.trans (agrees 1 (-1))
  rw [before, after] at same
  cases same

end Mettapedia.Computability.CellularAutomata
