module

public import Mettapedia.Machines.SurvivorBudget

/-!
# Signed stack pressure and a reserved recovery allowance

A pressure request needs both a low free balance and growth above
a signed affine threshold. Only measurements and sizes fit a machine
word. The product and the sum need not fit. The recovery allowance
can reduce a grant but cannot enlarge it or consume its entry floor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Machines.StackPressure
open SurvivorBudget

def above (bound used last low : Nat) : Int → Prop
  | .ofNat n => used > saturatingAdd bound (saturatingProduct bound n last) low
  | .negSucc n => used > low ∨ last > (low - used) / (n+1)

theorem positive (bound used last low scale : Nat) (fits : used ≤ bound) :
    above bound used last low scale ↔ used > scale * last + low := by
  change used > saturatingAdd bound (saturatingProduct bound scale last) low ↔ _
  unfold saturatingAdd saturatingProduct
  omega

theorem negative (bound used last low scale : Nat) :
    above bound used last low (.negSucc scale) ↔ used + last * (scale+1) > low := by
  have div : last > (low - used) / (scale+1) ↔ low - used < last * (scale+1) := by
    rw [gt_iff_lt, ← not_le, Nat.le_div_iff_mul_le (by omega), not_le]
  rw [above, div]
  omega

theorem above_iff (bound used last low : Nat) (factor : Int) (fits : used ≤ bound) :
    above bound used last low factor ↔ (used : Int) > factor * last + low := by
  cases factor with
  | ofNat n =>
    change above bound used last low (n : Int) ↔ (used : Int) > (n : Int) * last + low
    rw [positive bound used last low n fits]
    exact_mod_cast Iff.rfl
  | negSucc n =>
    rw [negative, Int.negSucc_eq, neg_mul, mul_comm ((n : Int) + 1)]
    rw [show (last : Int) * (n + 1 : Int) = ((last * (n+1) : Nat) : Int) by push_cast; rfl]
    omega

def pressure (bound used capacity last free spare low : Nat) (factor : Int) : Prop :=
  (used > capacity ∨ saturatingAdd bound free spare > capacity - used) ∧
  above bound used last low factor

/-- Only usage above the retained amount can request a new collection.
That positive usage makes the free balance strictly smaller than the
largest word, even if the two parts of the reserve sum beyond it. -/
theorem pressure_iff (bound used capacity last free spare low : Nat) (factor : Int)
    (room : capacity ≤ bound) (fits : used ≤ bound) (grew : last < used) :
    pressure bound used capacity last free spare low factor ↔
      used + free + spare > capacity ∧ (used : Int) > factor * last + low := by
  rw [pressure, above_iff bound used last low factor fits]
  unfold saturatingAdd
  omega

def grant (request floor reserve : Nat) : Nat :=
  if request ≤ floor then request
  else if request - floor > reserve then request - reserve else floor

theorem grant_eq (request floor reserve : Nat) :
    grant request floor reserve = request - min reserve (request - floor) := by
  unfold grant
  split_ifs <;> omega

theorem bounded (request floor reserve : Nat) :
    min request floor ≤ grant request floor reserve ∧ grant request floor reserve ≤ request := by
  rw [grant_eq]
  omega

theorem bounded_reserve (bound request floor cells width : Nat) (fits : request ≤ bound) :
    grant request floor (saturatingProduct bound cells width) =
      grant request floor (cells * width) := by
  rw [grant_eq, grant_eq]
  unfold saturatingProduct
  omega

theorem boundary :
    ¬ pressure 32 18 30 8 13 0 2 2 ∧
    ¬ pressure 32 19 30 8 11 0 2 2 ∧
    pressure 32 19 30 8 12 0 2 2 ∧
    pressure 32 19 30 8 12 0 25 (-1) := by
  rw [show (-1 : Int) = Int.negSucc 0 from rfl]
  simp [pressure, above, saturatingAdd, saturatingProduct]

end Mettapedia.Machines.StackPressure
