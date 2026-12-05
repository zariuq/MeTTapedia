module

public import Mettapedia.Computability.CellularAutomata
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic

/-!
# The ring of `n` cells is the line with period `n`

A ring of `n` cells is indexed by `ZMod n`. A row of the line with period `n` and a row of the
ring determine each other (`periodicEquiv`): the ring reads the line at the representatives
`ZMod.cast` (`ringOf`), and the line reads each cell's residue (`lineOf`).

Every step of the ring is the step of the line read through this correspondence: `ringTick` is
`tick` transported, and `ringGeneration` is `generation` transported, so neither is a second
definition of the automaton. Each updated cell of the ring reads the cells before and after it,
modulo `n` (`ringTick_apply`), and generations of the ring are iterates of its step
(`ringGeneration_eq_iterate`).

**A row of period `n` evolves under `generation` exactly as the `n`-ring does**
(`generation_eq_lineOf`, `periodicEquiv_generation`).

For `n = 0`, `ZMod 0` is `ℤ` and every row has period `0`: the ring of size zero is the line.

Examples: Rule 110 on the ring of eight cells from one live cell, generations `0` to `4`
(`rule110_ring8`); a row without positive period (`adjacentOnes_not_periodic`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.CellularAutomata

universe u

variable {α : Type u}

/-! ## Periodic rows -/

section Periodic

variable (rule : LocalRule α) {n : ℕ}

/-- **The step keeps a period.** -/
theorem tick_periodic {row : Row α} (periodic : Function.Periodic row (n : ℤ)) :
    Function.Periodic (tick rule row) (n : ℤ) := by
  intro i
  show rule (row (i + n - 1)) (row (i + n)) (row (i + n + 1)) =
    rule (row (i - 1)) (row i) (row (i + 1))
  rw [show i + (n : ℤ) - 1 = (i - 1) + n by omega, show i + (n : ℤ) + 1 = (i + 1) + n by omega,
    periodic, periodic, periodic]

/-- **Every generation keeps a period.** -/
theorem generation_periodic {row : Row α} (periodic : Function.Periodic row (n : ℤ)) (time : ℕ) :
    Function.Periodic (generation rule row time) (n : ℤ) := by
  induction time with
  | zero => exact periodic
  | succ time ih =>
      show Function.Periodic ((tick rule)^[time + 1] row) (n : ℤ)
      rw [Function.iterate_succ_apply']
      exact tick_periodic rule ih

end Periodic

/-! ## The ring and the periodic line -/

section Ring

variable {n : ℕ}

/-- **The ring of a row**: each residue reads the row at its representative. -/
def ringOf (n : ℕ) (row : Row α) : ZMod n → α := fun k => row (k.cast : ℤ)

/-- **The line of a ring**: each cell reads its residue. -/
def lineOf (ring : ZMod n → α) : Row α := fun i => ring (i : ZMod n)

/-- The line of a ring has period `n`. -/
theorem lineOf_periodic (ring : ZMod n → α) : Function.Periodic (lineOf ring) (n : ℤ) := by
  intro i
  simp [lineOf]

theorem ringOf_lineOf (ring : ZMod n → α) : ringOf n (lineOf ring) = ring := by
  funext k
  simp [ringOf, lineOf]

/-- A row of period `n` is the line of its ring. -/
theorem lineOf_ringOf {row : Row α} (periodic : Function.Periodic row (n : ℤ)) :
    lineOf (ringOf n row) = row := by
  funext i
  show row (((i : ZMod n).cast : ℤ)) = row i
  obtain ⟨m, difference⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i ((i : ZMod n).cast) n).mp
    (ZMod.intCast_zmod_cast (i : ZMod n)).symm
  have representative : (((i : ZMod n).cast : ℤ)) = i + m * n := by
    rw [mul_comm]
    exact sub_eq_iff_eq_add'.mp difference
  rw [representative]
  exact periodic.int_mul m i

/-- **Rows of period `n` are rows of the `n`-ring.** -/
def periodicEquiv (n : ℕ) : {row : Row α // Function.Periodic row (n : ℤ)} ≃ (ZMod n → α) where
  toFun row := ringOf n row.1
  invFun ring := ⟨lineOf ring, lineOf_periodic ring⟩
  left_inv row := Subtype.ext (lineOf_ringOf row.2)
  right_inv ring := ringOf_lineOf ring

/-! ## The step of the ring is the step of the line -/

variable (rule : LocalRule α)

/-- **The step of the ring**: the step of the line, read through the periodic row. -/
def ringTick (ring : ZMod n → α) : ZMod n → α := ringOf n (tick rule (lineOf ring))

/-- **Generations of the ring**: generations of the line, read through the periodic row. -/
def ringGeneration (ring : ZMod n → α) (time : ℕ) : ZMod n → α :=
  ringOf n (generation rule (lineOf ring) time)

theorem lineOf_ringTick (ring : ZMod n → α) : lineOf (ringTick rule ring) = tick rule (lineOf ring) :=
  lineOf_ringOf (tick_periodic rule (lineOf_periodic ring))

theorem lineOf_ringGeneration (ring : ZMod n → α) (time : ℕ) :
    lineOf (ringGeneration rule ring time) = generation rule (lineOf ring) time :=
  lineOf_ringOf (generation_periodic rule (lineOf_periodic ring) time)

/-- **Every updated cell of the ring reads its neighbours modulo `n`.** -/
theorem ringTick_apply (ring : ZMod n → α) (k : ZMod n) :
    ringTick rule ring k = rule (ring (k - 1)) (ring k) (ring (k + 1)) := by
  simp [ringTick, ringOf, tick, lineOf]

theorem ringGeneration_zero (ring : ZMod n → α) : ringGeneration rule ring 0 = ring :=
  ringOf_lineOf ring

theorem ringGeneration_succ (ring : ZMod n → α) (time : ℕ) :
    ringGeneration rule ring (time + 1) = ringTick rule (ringGeneration rule ring time) := by
  show ringOf n ((tick rule)^[time + 1] (lineOf ring)) =
    ringOf n (tick rule (lineOf (ringGeneration rule ring time)))
  rw [Function.iterate_succ_apply', lineOf_ringGeneration]
  rfl

/-- Generations of the ring are iterates of its step. -/
theorem ringGeneration_eq_iterate (ring : ZMod n → α) (time : ℕ) :
    ringGeneration rule ring time = (ringTick rule)^[time] ring := by
  induction time with
  | zero => exact ringGeneration_zero rule ring
  | succ time ih => rw [ringGeneration_succ, ih, Function.iterate_succ_apply']

/-- **A cell of the next generation of the ring**, from three cells of the generation before. -/
theorem ringGeneration_succ_apply (ring : ZMod n → α) (time : ℕ) (k : ZMod n) :
    ringGeneration rule ring (time + 1) k =
      rule (ringGeneration rule ring time (k - 1)) (ringGeneration rule ring time k)
        (ringGeneration rule ring time (k + 1)) := by
  rw [ringGeneration_succ, ringTick_apply]

/-- **A row of period `n` evolves under `generation` exactly as the `n`-ring.** -/
theorem generation_eq_lineOf {row : Row α} (periodic : Function.Periodic row (n : ℤ)) (time : ℕ) :
    generation rule row time = lineOf (ringGeneration rule (ringOf n row) time) := by
  rw [lineOf_ringGeneration, lineOf_ringOf periodic]

/-- The same, through the correspondence of rows. -/
theorem periodicEquiv_generation (row : {row : Row α // Function.Periodic row (n : ℤ)}) (time : ℕ) :
    periodicEquiv n ⟨generation rule row.1 time, generation_periodic rule row.2 time⟩ =
      ringGeneration rule (periodicEquiv n row) time := by
  show ringOf n (generation rule row.1 time) = ringOf n (generation rule (lineOf (ringOf n row.1)) time)
  rw [lineOf_ringOf row.2]

end Ring

/-! ## Examples -/

/-- Every row has period `0`: the ring of size zero is the line. -/
theorem periodic_zero (row : Row α) : Function.Periodic row ((0 : ℕ) : ℤ) := fun i => by simp

/-- **No positive period**: two live cells beside each other on a dead line. -/
theorem adjacentOnes_not_periodic {n : ℕ} (positive : 0 < n) :
    ¬ Function.Periodic adjacentOnes (n : ℤ) := by
  intro periodic
  by_cases one : n = 1
  · subst one
    have same := periodic 1
    revert same
    decide
  · have same := periodic 0
    simp only [adjacentOnes, zero_add] at same
    simp at same
    omega

/-- One live cell, the last of eight. -/
def lastOfEight : ZMod 8 → Bool := fun k => k == 7

/-- **Rule 110 on the ring of eight cells**, generations `0` to `4`, from one live cell. -/
theorem rule110_ring8 :
    ((List.range 5).map fun time =>
        ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).map (ringGeneration rule110 lastOfEight time)) =
      [[false, false, false, false, false, false, false, true],
       [false, false, false, false, false, false, true, true],
       [false, false, false, false, false, true, true, true],
       [false, false, false, false, true, true, false, true],
       [false, false, false, true, true, true, true, true]] := by
  decide +kernel

#print axioms periodicEquiv
#print axioms ringTick_apply
#print axioms ringGeneration_eq_iterate
#print axioms ringGeneration_succ_apply
#print axioms generation_eq_lineOf
#print axioms periodicEquiv_generation
#print axioms adjacentOnes_not_periodic
#print axioms rule110_ring8

end Mettapedia.Computability.CellularAutomata
