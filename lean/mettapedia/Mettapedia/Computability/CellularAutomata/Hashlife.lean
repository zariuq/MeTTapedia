module

public import Mettapedia.Computability.CellularAutomata
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Memoizing a cellular automaton by blocks, in the manner of Gosper's Hashlife

A finite row of cells determines the cells strictly inside it one tick later (`sweep`), and `t` ticks later
the cells `t` from either end (`advance`, the first component of main8's `tabulate`). This is a function of
the block's cells alone (`advance_window`: it is `generation` of every row that agrees with the block), so a
table keyed by blocks is sound wherever it holds the advance: purity is a theorem here, not an assumption.

## The recursion

A block of level `k + 1` has `2 ^ (k + 2)` cells; its **centre** is its middle `2 ^ (k + 1)` cells `2 ^ k`
ticks ahead. `hashlife` computes it from three overlapping blocks of level `k`, then two more from their
centres: five calls on half-width blocks (`hashlife_eq`: it is `advance (2 ^ k)`). This rests on the advance
commuting with taking and dropping cells (`advance_take`, `advance_drop`) and composing (`advance_add`).

## Memoization

`hashlifeMemo` looks up a table before every recursive computation. **A sound table changes no result**
(`hashlifeMemo_eq`): soundness asks only that each entry is the advance of its key (`SoundMemo`).

## Controls

* **The key must be the whole block** (`centre_key_unsound`): two Rule 110 blocks with the same middle and
  different centres a tick ahead. main8's `rule110_position_only_unsound` is the case of keys by position.
* **Without repeats the recursion costs more than tabulation** (`hashlife_applications`,
  `tabulate_applications`): `2 * 5 ^ k` applications of the local rule against the `3 * 4 ^ k - 2 ^ k` of
  the sweeps (`hashlife_costs_more_without_repeats`, at the fourth level). The table pays only where blocks
  repeat.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.CellularAutomata

universe u

variable {α : Type u} (rule : LocalRule α)

/-! ## The advance of a block -/

/-- **The advance of a block**: its cells `t` from either end, `t` ticks ahead. -/
def advance (t : ℕ) (cells : List α) : List α := (tabulate rule t cells).1

theorem advance_zero (cells : List α) : advance rule 0 cells = cells := rfl

theorem advance_succ (t : ℕ) (cells : List α) : advance rule (t + 1) cells = advance rule t (sweep rule cells) := rfl

theorem advance_add (s t : ℕ) (cells : List α) : advance rule (s + t) cells = advance rule t (advance rule s cells) := by
  induction s generalizing cells with
  | zero => simp [advance_zero]
  | succ s ih => rw [show s + 1 + t = (s + t) + 1 by omega, advance_succ, ih, advance_succ]

theorem getElem_neighborhoods (cells : List α) (i : ℕ) (inside : i < (neighborhoods cells).length) :
    (neighborhoods cells)[i] = (cells[i]'(by simp at inside; omega), cells[i + 1]'(by simp at inside; omega),
      cells[i + 2]'(by simp at inside; omega)) := by
  simp [neighborhoods, List.getElem_zip, List.getElem_drop, Nat.add_comm]

@[simp] theorem sweep_length (cells : List α) : (sweep rule cells).length = cells.length - 2 := by
  simp [sweep]

theorem getElem_sweep (cells : List α) (i : ℕ) (inside : i < (sweep rule cells).length) :
    (sweep rule cells)[i] = rule (cells[i]'(by simp at inside; omega)) (cells[i + 1]'(by simp at inside; omega))
      (cells[i + 2]'(by simp at inside; omega)) := by
  simp only [sweep, List.getElem_map]
  rw [getElem_neighborhoods]

/-- **Sweeping commutes with dropping cells.** -/
theorem sweep_drop (a : ℕ) (cells : List α) : sweep rule (cells.drop a) = (sweep rule cells).drop a := by
  apply List.ext_getElem
  · simp
    omega
  · intro i first second
    simp only [List.getElem_drop, getElem_sweep, Nat.add_assoc]

/-- **Sweeping commutes with taking cells**, two more before than after. -/
theorem sweep_take (w : ℕ) (cells : List α) : sweep rule (cells.take (w + 2)) = (sweep rule cells).take w := by
  apply List.ext_getElem
  · simp
    omega
  · intro i first second
    simp only [List.getElem_take, getElem_sweep]

@[simp] theorem advance_length (t : ℕ) (cells : List α) : (advance rule t cells).length = cells.length - 2 * t := by
  induction t generalizing cells with
  | zero => rfl
  | succ t ih =>
      rw [advance_succ, ih, sweep_length]
      omega

theorem advance_drop (t a : ℕ) (cells : List α) : advance rule t (cells.drop a) = (advance rule t cells).drop a := by
  induction t generalizing cells with
  | zero => rfl
  | succ t ih => rw [advance_succ, sweep_drop, ih, advance_succ]

theorem advance_take (t w : ℕ) (cells : List α) :
    advance rule t (cells.take (w + 2 * t)) = (advance rule t cells).take w := by
  induction t generalizing cells with
  | zero => rfl
  | succ t ih =>
      rw [advance_succ, show w + 2 * (t + 1) = (w + 2 * t) + 2 by omega, sweep_take, ih, advance_succ]

/-- **The advance of a block is `generation` of every row that agrees with it**: purity. -/
theorem advance_window (row : Row α) (left : ℤ) (width t : ℕ) :
    advance rule t (window row (left - t) (width + 2 * t)) = window (generation rule row t) left width := by
  induction t generalizing row left with
  | zero => simp [advance_zero, generation]
  | succ t ih =>
      have sweepWindow : sweep rule (window row (left - (t + 1 : ℕ)) ((width + 2 * t) + 2)) =
          window (tick rule row) (left - t) (width + 2 * t) := by
        apply List.ext_getElem
        · simp [window]
        · intro j first second
          rw [getElem_sweep]
          simp only [window, List.getElem_ofFn, tick]
          congr 1 <;> congr 1 <;> omega
      rw [advance_succ, show width + 2 * (t + 1) = (width + 2 * t) + 2 by omega, sweepWindow, ih]
      simp [generation, Function.iterate_succ_apply]

/-! ## The recursion of Hashlife -/

/-- **Hashlife on a line**: at level `k + 1`, a block of `2 ^ (k + 2)` cells to its centre `2 ^ k` ticks ahead,
from three overlapping blocks of level `k` and two of their centres. -/
def hashlife : ℕ → List α → List α
  | 0, block => advance rule 1 block
  | k + 1, block =>
      let q := 2 ^ (k + 1)
      let first := hashlife k (block.take (2 * q))
      let middle := hashlife k ((block.drop q).take (2 * q))
      let last := hashlife k (block.drop (2 * q))
      hashlife k (first ++ middle) ++ hashlife k (middle ++ last)

/-- The centres of overlapping blocks, joined. -/
theorem take_append_drop_take (A : List α) (q : ℕ) : A.take q ++ (A.drop q).take q = A.take (2 * q) := by
  rw [show 2 * q = q + q by omega, List.take_add]

/-- **Hashlife computes the advance.** -/
theorem hashlife_eq : ∀ (k : ℕ) (block : List α), block.length = 2 ^ (k + 2) →
    hashlife rule k block = advance rule (2 ^ k) block
  | 0, block, _ => rfl
  | k + 1, block, length => by
      set q := 2 ^ (k + 1) with hq
      set t := 2 ^ k with ht
      have qt : q = 2 * t := by rw [hq, ht, pow_succ]; ring
      have blockLength : block.length = 4 * q := by rw [length, hq]; ring_nf
      set A := advance rule t block with hA
      have ALength : A.length = 3 * q := by rw [hA, advance_length]; omega
      have sub : ∀ l : List α, l.length = 2 * q → hashlife rule k l = advance rule t l := fun l hl =>
        hashlife_eq k l (by rw [hl, hq]; ring_nf)
      have firstEq : hashlife rule k (block.take (2 * q)) = A.take q := by
        rw [sub _ (by simp only [List.length_take, blockLength]; omega), show 2 * q = q + 2 * t by omega, advance_take]
      have middleEq : hashlife rule k ((block.drop q).take (2 * q)) = (A.drop q).take q := by
        rw [sub _ (by simp only [List.length_take, List.length_drop, blockLength]; omega), show 2 * q = q + 2 * t by omega, advance_take, advance_drop]
      have lastEq : hashlife rule k (block.drop (2 * q)) = A.drop (2 * q) := by
        rw [sub _ (by simp only [List.length_drop, blockLength]; omega), advance_drop]
      have left : A.take q ++ (A.drop q).take q = A.take (2 * q) := take_append_drop_take A q
      have right : (A.drop q).take q ++ A.drop (2 * q) = A.drop q := by
        rw [show 2 * q = q + q by omega, ← List.drop_drop, List.take_append_drop]
      show hashlife rule k (hashlife rule k (block.take (2 * q)) ++ hashlife rule k ((block.drop q).take (2 * q))) ++
          hashlife rule k (hashlife rule k ((block.drop q).take (2 * q)) ++ hashlife rule k (block.drop (2 * q))) = _
      rw [firstEq, middleEq, lastEq, left, right, sub _ (by simp only [List.length_take, ALength]; omega),
        sub _ (by simp only [List.length_drop, ALength]; omega), show 2 * q = q + 2 * t by omega, advance_take, advance_drop,
        List.take_append_drop, ← advance_add, show t + t = 2 ^ (k + 1) by rw [ht, pow_succ]; ring]

/-! ## Memoization -/

/-- **A sound table**: every entry at a level is the advance of its key. -/
def SoundMemo (memo : ℕ → List α → Option (List α)) : Prop :=
  ∀ k block result, memo k block = some result → result = advance rule (2 ^ k) block

/-- **Hashlife with a table**: look up the block before computing it. -/
def hashlifeMemo (memo : ℕ → List α → Option (List α)) : ℕ → List α → List α
  | 0, block => (memo 0 block).getD (advance rule 1 block)
  | k + 1, block =>
      (memo (k + 1) block).getD
        (let q := 2 ^ (k + 1)
        let first := hashlifeMemo memo k (block.take (2 * q))
        let middle := hashlifeMemo memo k ((block.drop q).take (2 * q))
        let last := hashlifeMemo memo k (block.drop (2 * q))
        hashlifeMemo memo k (first ++ middle) ++ hashlifeMemo memo k (middle ++ last))

/-- **A sound table changes no result.** -/
theorem hashlifeMemo_eq {memo : ℕ → List α → Option (List α)} (sound : SoundMemo rule memo) :
    ∀ (k : ℕ) (block : List α), block.length = 2 ^ (k + 2) → hashlifeMemo rule memo k block = hashlife rule k block
  | 0, block, _ => by
      unfold hashlifeMemo hashlife
      cases found : memo 0 block with
      | none => rfl
      | some result => exact sound 0 block result found
  | k + 1, block, length => by
      have recurse : ∀ l : List α, l.length = 2 ^ (k + 2) → hashlifeMemo rule memo k l = hashlife rule k l :=
        fun l hl => hashlifeMemo_eq sound k l hl
      have recursive : hashlifeMemo rule memo (k + 1) block = hashlife rule (k + 1) block := by
        unfold hashlifeMemo
        cases found : memo (k + 1) block with
        | some result =>
            rw [Option.getD_some, sound _ block result found, ← hashlife_eq rule (k + 1) block length]
        | none =>
            rw [Option.getD_none]
            have blockLength : block.length = 4 * 2 ^ (k + 1) := by rw [length, pow_succ, pow_succ]; ring
            have twoQ : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by rw [pow_succ 2 (k + 1)]; ring
            have firstL : (block.take (2 * 2 ^ (k + 1))).length = 2 ^ (k + 2) := by simp only [List.length_take, blockLength]; omega
            have middleL : ((block.drop (2 ^ (k + 1))).take (2 * 2 ^ (k + 1))).length = 2 ^ (k + 2) := by
              simp [blockLength]; omega
            have lastL : (block.drop (2 * 2 ^ (k + 1))).length = 2 ^ (k + 2) := by simp only [List.length_drop, blockLength]; omega
            have centre : ∀ l : List α, l.length = 2 ^ (k + 2) → (hashlife rule k l).length = 2 ^ (k + 1) := by
              intro l hl
              rw [hashlife_eq rule k l hl, advance_length, hl, pow_succ 2 (k + 1), pow_succ 2 k]
              omega
            show hashlifeMemo rule memo k (hashlifeMemo rule memo k _ ++ hashlifeMemo rule memo k _) ++
              hashlifeMemo rule memo k (hashlifeMemo rule memo k _ ++ hashlifeMemo rule memo k _) =
              hashlife rule k (hashlife rule k _ ++ hashlife rule k _) ++
                hashlife rule k (hashlife rule k _ ++ hashlife rule k _)
            rw [recurse _ firstL, recurse _ middleL, recurse _ lastL,
              recurse _ (by rw [List.length_append, centre _ firstL, centre _ middleL]; omega),
              recurse _ (by rw [List.length_append, centre _ middleL, centre _ lastL]; omega)]
      exact recursive

/-- **With a sound table, Hashlife computes the advance**, which is `generation` (`advance_window`). -/
theorem hashlifeMemo_correct {memo : ℕ → List α → Option (List α)} (sound : SoundMemo rule memo) (k : ℕ)
    (block : List α) (length : block.length = 2 ^ (k + 2)) :
    hashlifeMemo rule memo k block = advance rule (2 ^ k) block := by
  rw [hashlifeMemo_eq rule sound k block length, hashlife_eq rule k block length]

/-- The empty table is sound. -/
theorem soundMemo_none : SoundMemo rule fun _ _ => none := fun _ _ _ found => by cases found

/-- A table of advances is sound. -/
theorem soundMemo_advance (keys : ℕ → List α → Bool) :
    SoundMemo rule fun k block => if keys k block then some (advance rule (2 ^ k) block) else none := by
  intro k block result found
  dsimp only at found
  by_cases chosen : keys k block = true
  · simp only [chosen, ↓reduceIte, Option.some.injEq] at found
    exact found.symm
  · simp [chosen] at found

/-! ## Controls and counts -/

/-- **A key that is only the middle of the block is unsound**: two blocks with one middle and different
centres a tick ahead. -/
theorem centre_key_unsound :
    ([false, false, false, false].drop 1).take 2 = ([false, false, false, true].drop 1).take 2 ∧
      advance rule110 1 [false, false, false, false] ≠ advance rule110 1 [false, false, false, true] := by
  decide

/-- Hashlife of Rule 110 on a block of eight cells, against its advance. -/
theorem rule110_hashlife_example :
    hashlife rule110 1 [false, false, true, true, false, true, true, true] =
      advance rule110 2 [false, false, true, true, false, true, true, true] := by decide

/-- **Applications of the local rule by the recursion without a table**: two at the first level, five times
as many at each level above. -/
def hashlifeApplications : ℕ → ℕ
  | 0 => 2
  | k + 1 => 5 * hashlifeApplications k

theorem hashlife_applications (k : ℕ) : hashlifeApplications k = 2 * 5 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hashlifeApplications, ih, pow_succ]; ring

/-- **Applications by tabulation**: one per cell of each sweep. -/
theorem tabulate_applications (t : ℕ) (cells : List α) :
    (tabulate rule t cells).2 = ∑ s ∈ Finset.range t, (cells.length - 2 * (s + 1)) := by
  induction t generalizing cells with
  | zero => rfl
  | succ t ih =>
      show (sweep rule cells).length + (tabulate rule t (sweep rule cells)).2 = _
      rw [ih, sweep_length, Finset.sum_range_succ', add_comm]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by omega

/-- **Without repeats the recursion costs more than tabulation**: at the fourth level, `2 * 5 ^ 3 = 250`
applications of the local rule against the `184` of the sweeps of a block of `32` cells for `8` ticks. -/
theorem hashlife_costs_more_without_repeats (block : List α) (length : block.length = 32) :
    hashlifeApplications 3 = 250 ∧ (tabulate rule 8 block).2 = 184 := by
  refine ⟨rfl, ?_⟩
  rw [tabulate_applications, length]
  decide

#print axioms advance_window
#print axioms hashlife_eq
#print axioms hashlifeMemo_eq
#print axioms hashlifeMemo_correct
#print axioms centre_key_unsound
#print axioms rule110_hashlife_example
#print axioms hashlife_applications
#print axioms tabulate_applications
#print axioms hashlife_costs_more_without_repeats

end Mettapedia.Computability.CellularAutomata
