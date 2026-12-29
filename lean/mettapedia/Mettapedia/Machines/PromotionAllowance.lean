module

public import Mathlib.Data.List.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Reserving space for the next evacuation

A retained region is part of the footprint even on a minor pass.
Its old prefix need not be paid for twice when the next pass can
keep that prefix. Readers add an allowance for the recently rebuilt
part, including their marks. Independently forced collections, the
root scan surcharge, allocator slack and a user stack limit are
separate from this accounting.

The cost bound counts bytes visited in a region left untouched or
evacuated according to plan. For an unexpected full pass it explicitly
charges the previously exempt prefix. It makes no claim about RSS.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PromotionAllowance

structure Phase where
  prior : Nat
  fresh : Nat
  keep : Bool
  waiting : Bool

namespace Phase

def held (p : Phase) := p.prior + p.fresh
def movable (p : Phase) := if p.keep then p.fresh else p.held
def readers (p : Phase) := if p.waiting then p.fresh else 0
def threshold (p : Phase) := p.held + p.movable + p.readers

/-- An older policy charged all held bytes for each part of the
allowance. -/
def whole (p : Phase) := if p.waiting then 3 * p.held else 2 * p.held

theorem savings (p : Phase) :
    p.threshold + (if p.keep then p.prior else 0) +
      (if p.waiting then p.prior else 0) = p.whole := by
  unfold threshold whole readers movable held
  split_ifs <;> omega

theorem bounded (p : Phase) : p.held ≤ p.threshold ∧ p.threshold ≤ p.whole := by
  have := p.savings
  unfold threshold at *
  omega

/-- This threshold is the least that covers the retained footprint,
all planned copy sizes and the reader allowance simultaneously. -/
theorem least (p : Phase) (t : Nat) :
    p.threshold ≤ t ↔
      ∀ n ≤ p.movable, ∀ extra ≤ p.readers, p.held + n + extra ≤ t := by
  unfold threshold
  constructor
  · intro h n hn extra he
    omega
  · exact fun h => h _ (Nat.le_refl _) _ (Nat.le_refl _)

/-- Subtraction must occur before saturation. -/
theorem capped (p : Phase) (cap : Nat) :
    min cap (p.held + min cap (p.movable + p.readers)) = min cap p.threshold := by
  unfold threshold
  omega

theorem at_full (p : Phase) (switch : p.keep = false) :
    2 * p.held ≤ p.threshold := by
  simp only [threshold, movable, switch, Bool.false_eq_true, ite_false]
  omega

end Phase

/-- Each observation names a complete interval. The copy may
evacuate part or all of the retained region. -/
structure Interval where
  plan : Phase
  allocated : Nat
  oldVisited : Nat
  newVisited : Nat
  forced : Bool

namespace Interval

def Admitted (x : Interval) : Prop :=
  x.plan.threshold ≤ x.plan.held + x.allocated ∧
  x.newVisited ≤ x.allocated ∧
  x.oldVisited ≤ (if x.forced then x.plan.held else x.plan.movable)

def work (x : Interval) := x.oldVisited + x.newVisited + x.plan.readers
def excess (x : Interval) := if x.forced && x.plan.keep then x.plan.prior else 0

theorem interval_bound (x : Interval) (h : x.Admitted) :
    x.work ≤ 2 * x.allocated + x.excess := by
  rcases h with ⟨room,young,old⟩
  unfold work excess
  unfold Phase.threshold at room
  cases a : x.forced <;> cases b : x.plan.keep <;>
    simp only [a,b,Phase.movable, Phase.held, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ite_false, ite_true] at * <;> omega

theorem trace_bound (xs : List Interval) (ok : ∀ x ∈ xs, x.Admitted) :
    (xs.map work).sum ≤ 2 * (xs.map allocated).sum + (xs.map excess).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := x.interval_bound (ok x (by simp))
    have tail := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    omega

end Interval

theorem doubling (occupied last : Nat) :
    occupied / 2 < last ↔ occupied < 2 * last := by omega

theorem crossing_needs_the_old_prefix :
    (Phase.mk 100 60 true true).threshold = 280 ∧
    (Phase.mk 100 60 false true).threshold = 380 := by decide

theorem force_is_not_paid_by_the_minor_allowance :
    let x := Interval.mk ⟨100,3,true,false⟩ 3 103 3 true
    x.Admitted ∧ 2 * x.allocated < x.work := by
  simp [Interval.Admitted, Interval.work, Phase.threshold, Phase.held,
    Phase.movable, Phase.readers]

theorem saturating_before_subtraction_can_lose_space :
    min 255 (2 * 180) - 100 < min 255 (Phase.mk 100 80 true false).threshold := by
  decide

end Mettapedia.Machines.PromotionAllowance
