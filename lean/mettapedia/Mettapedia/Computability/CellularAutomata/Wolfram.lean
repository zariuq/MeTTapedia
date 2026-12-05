module

public import Mettapedia.Computability.CellularAutomata.Hashlife
public import Mettapedia.Computability.CellularAutomata.Ring
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Three more elementary automata: Rule 90, Rule 184, Rule 30

Each rule of radius one over `Bool` has its Wolfram code (`wolframCode`): the eight results read as a binary
number, neighbourhood `l c r` at bit `4 l + 2 c + r`. Each automaton here has one theorem of its own.

* **Rule 90 is additive** (`rule90_additive`): generations of the exclusive or of two rows are the exclusive
  or of their generations. From one live cell it is **Pascal's triangle mod 2** (`rule90_pascal`): at
  generation `t` the cell `2 k - t` is the parity of `t choose k`, and every other cell is dead
  (`rule90_parity`, `rule90_cone`).
* **Rule 184 conserves particles** (`rule184_conserves`): on every ring a step keeps the number of live
  cells; a car moves right into an empty cell and waits behind another.
* **Rule 30 compresses badly**: from one live cell, generations `0` to `12` on `25` cells hold `35` distinct
  blocks of eight cells at the offsets of Hashlife's second level, against `13` for Rule 90
  (`rule30_keys`). A table keyed by blocks (`Hashlife`) is sound for both (`hashlifeMemo_correct`); it pays
  only where keys repeat. Rule 30 is not additive (`rule30_not_additive`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.CellularAutomata

/-! ## Wolfram codes -/

/-- **The Wolfram code** of a rule of radius one over `Bool`. -/
def wolframCode (rule : LocalRule Bool) : ℕ :=
  (([false, true] : List Bool).flatMap fun l => ([false, true] : List Bool).flatMap fun c =>
    ([false, true] : List Bool).map fun r =>
      if rule l c r then 2 ^ ((if l then 4 else 0) + (if c then 2 else 0) + (if r then 1 else 0)) else 0).sum

/-- **Rule 90**: the exclusive or of the two neighbours. -/
def rule90 : LocalRule Bool := fun l _ r => xor l r

/-- **Rule 184**: a car stays when the cell ahead is taken; an empty cell takes the car behind it. -/
def rule184 : LocalRule Bool := fun l c r => if c then r else l

/-- **Rule 30**: the left neighbour, exclusive or the centre or the right neighbour. -/
def rule30 : LocalRule Bool := fun l c r => xor l (c || r)

theorem wolfram_codes : wolframCode rule110 = 110 ∧ wolframCode rule90 = 90 ∧ wolframCode rule184 = 184 ∧
    wolframCode rule30 = 30 := by decide

/-- One live cell at the origin. -/
def seed : Row Bool := fun i => decide (i = 0)

theorem generation_succ_apply (rule : LocalRule Bool) (row : Row Bool) (t : ℕ) (i : ℤ) :
    generation rule row (t + 1) i =
      rule (generation rule row t (i - 1)) (generation rule row t i) (generation rule row t (i + 1)) := by
  show (tick rule)^[t + 1] row i = _
  rw [Function.iterate_succ_apply']
  rfl

/-! ## Rule 90 -/

/-- **Rule 90 is additive.** -/
theorem rule90_additive (a b : Row Bool) (t : ℕ) :
    generation rule90 (fun i => xor (a i) (b i)) t = fun i => xor (generation rule90 a t i) (generation rule90 b t i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext i
      rw [generation_succ_apply, generation_succ_apply, generation_succ_apply, ih]
      simp only [rule90]
      cases generation rule90 a t (i - 1) <;> cases generation rule90 a t (i + 1) <;>
        cases generation rule90 b t (i - 1) <;> cases generation rule90 b t (i + 1) <;> rfl

/-- **Outside the light cone every cell is dead.** -/
theorem rule90_cone (t : ℕ) (i : ℤ) (outside : i < -(t : ℤ) ∨ (t : ℤ) < i) : generation rule90 seed t i = false := by
  induction t generalizing i with
  | zero =>
      show seed i = false
      simp only [seed, decide_eq_false_iff_not]
      omega
  | succ t ih =>
      rw [generation_succ_apply]
      simp only [rule90]
      rw [ih (i - 1) (by omega), ih (i + 1) (by omega)]
      rfl

/-- **Cells of the other parity are dead.** -/
theorem rule90_parity (t : ℕ) (i : ℤ) (odd : (t + i) % 2 = 1) : generation rule90 seed t i = false := by
  induction t generalizing i with
  | zero =>
      show seed i = false
      simp only [seed, decide_eq_false_iff_not]
      omega
  | succ t ih =>
      rw [generation_succ_apply]
      simp only [rule90]
      rw [ih (i - 1) (by omega), ih (i + 1) (by omega)]
      rfl

/-- **Rule 90 from one live cell is Pascal's triangle mod 2.** -/
theorem rule90_pascal (t k : ℕ) : generation rule90 seed t (2 * (k : ℤ) - t) = Nat.bodd (Nat.choose t k) := by
  induction t generalizing k with
  | zero =>
      show seed (2 * (k : ℤ) - 0) = _
      cases k with
      | zero => rfl
      | succ k => simp [seed]; omega
  | succ t ih =>
      rw [generation_succ_apply]
      simp only [rule90]
      cases k with
      | zero =>
          rw [rule90_cone t _ (Or.inl (by push_cast; omega))]
          have edge := ih 0
          simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.choose_zero_right] at edge
          rw [show 2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) by push_cast; ring, edge]
          simp
      | succ k =>
          have left := ih k
          have right := ih (k + 1)
          rw [show 2 * ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - t by push_cast; ring,
            show 2 * ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = 2 * ((k + 1 : ℕ) : ℤ) - t by push_cast; ring,
            left, right, Nat.choose_succ_succ, Nat.bodd_add]

/-! ## Rule 184 -/

/-- Sums over a ring do not see a shift. -/
theorem sum_shift {n : ℕ} [NeZero n] (g : ZMod n → ℤ) : ∑ j, g (j - 1) = ∑ j, g j :=
  (Equiv.subRight (1 : ZMod n)).sum_comp g

/-- **Rule 184 conserves particles**: a step keeps the number of live cells of every ring. -/
theorem rule184_conserves {n : ℕ} [NeZero n] (ring : ZMod n → Bool) :
    (Finset.univ.filter fun j => ringTick rule184 ring j = true).card =
      (Finset.univ.filter fun j => ring j = true).card := by
  let f : ZMod n → ℤ := fun j => if ring j = true then 1 else 0
  have cell : ∀ j, (if ringTick rule184 ring j = true then (1 : ℤ) else 0) =
      f j * f (j + 1) + f (j - 1) - f j * f (j - 1) := by
    intro j
    rw [ringTick_apply]
    simp only [rule184, f]
    cases ring j <;> cases ring (j + 1) <;> cases ring (j - 1) <;> simp
  have shifted : ∑ j, f j * f (j + 1) = ∑ j, f j * f (j - 1) := by
    rw [← sum_shift fun j => f j * f (j + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_add_cancel, mul_comm]
  have total : ∑ j, (if ringTick rule184 ring j = true then (1 : ℤ) else 0) = ∑ j, f j := by
    simp only [cell, Finset.sum_sub_distrib, Finset.sum_add_distrib, shifted, sum_shift f]
    ring
  have asInt : ((Finset.univ.filter fun j => ringTick rule184 ring j = true).card : ℤ) =
      ((Finset.univ.filter fun j => ring j = true).card : ℤ) := by
    rw [Finset.card_filter, Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact total
  exact_mod_cast asInt

/-- Traffic on eight cells: four cars, and four after a step. -/
theorem rule184_example :
    ((List.finRange 8).filter fun j => ringTick rule184 (fun k : ZMod 8 => decide (k.val ∈ [0, 1, 2, 5])) j).length = 4 := by
  decide +kernel

/-! ## Rule 30 -/

/-- **Rule 30 is not additive**: one live cell beside another does not evolve as the two apart. -/
theorem rule30_not_additive :
    tick rule30 (fun i => xor (decide (i = 0)) (decide (i = 1))) 0 ≠
      xor (tick rule30 (fun i => decide (i = 0)) 0) (tick rule30 (fun i => decide (i = 1)) 0) := by
  decide

/-- The cells `-R` to `R` at generation `t`, from one live cell, by tabulation. -/
def lightRow (rule : LocalRule Bool) (R t : ℕ) : List Bool :=
  advance rule t (window seed (-(R : ℤ) - t) ((2 * R + 1) + 2 * t))

theorem lightRow_eq (rule : LocalRule Bool) (R t : ℕ) :
    lightRow rule R t = window (generation rule seed t) (-(R : ℤ)) (2 * R + 1) :=
  advance_window rule seed (-(R : ℤ)) (2 * R + 1) t

/-- **The keys of Hashlife's second level**: the distinct blocks of eight cells at offsets `0, 4, 8, …` of the
generations `0` to `T` of the cells `-R` to `R`. -/
def levelTwoKeys (rule : LocalRule Bool) (T R : ℕ) : List (List Bool) :=
  ((List.range (T + 1)).flatMap fun t =>
    (List.range ((2 * R + 1 - 8) / 4 + 1)).map fun m => ((lightRow rule R t).drop (4 * m)).take 8).dedup

/-- **Rule 30 against Rule 90**: thirty-five keys against thirteen. -/
theorem rule30_keys : (levelTwoKeys rule30 12 12).length = 35 ∧ (levelTwoKeys rule90 12 12).length = 13 := by
  decide +kernel

#print axioms wolfram_codes
#print axioms rule90_additive
#print axioms rule90_cone
#print axioms rule90_parity
#print axioms rule90_pascal
#print axioms rule184_conserves
#print axioms rule184_example
#print axioms rule30_not_additive
#print axioms lightRow_eq
#print axioms rule30_keys

end Mettapedia.Computability.CellularAutomata
