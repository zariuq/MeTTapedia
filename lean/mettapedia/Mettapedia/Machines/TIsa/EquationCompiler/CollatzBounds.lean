module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzWalk

/-!
# Exact handoff and accounting for Collatz

The odd branch uses two checked operations. A guard for the final
affine expression alone would miss one negative input. At a handoff,
one fewer payment exposes the original state of the faulting turn.

On a successful run the number of paid turns counts both the Collatz
steps and the changes of starting index, plus the final limit test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz

open PreparedWordGuards (Fits)

def largest : Int := 2^63 - 1
def tripleLimit : Int := largest / 3

theorem inc_iff {x : Int} (ok : Within x) : Within (x+1) ↔ x ≠ largest := by
  unfold Within Fits largest at *
  omega

theorem triple_iff (x : Int) :
    Within (3*x) ∧ Within (3*x+1) ↔ -tripleLimit ≤ x ∧ x ≤ tripleLimit := by
  unfold Within Fits tripleLimit largest
  omega

def Unsafe (s : Inputs Int) : Prop :=
  s 0 ≠ s 1 ∧
    if s 2 = 1 then s 0 = largest
    else s 3 = largest ∨ s 2 % 2 ≠ 0 ∧ (s 2 < -tripleLimit ∨ tripleLimit < s 2)

theorem unsafe_iff {s : Inputs Int} (ok : Representable s) :
    walk s = .elsewhere ↔ Unsafe s := by
  simp only [walk, Unsafe, ← and_assoc, triple_iff, inc_iff (ok 0), inc_iff (ok 3)]
  split_ifs <;> simp <;> omega

theorem toll {s t : Inputs Int} (step : walk s = .again t) :
    t 1 = s 1 ∧ t 0 + t 3 = s 0 + s 3 + 1 ∧ s 0 ≤ t 0 ∧ s 3 ≤ t 3 := by
  unfold walk at step
  dsimp only at step
  split_ifs at step <;> cases step
  · change s 1 = s 1 ∧ s 0 + 1 + s 3 = _ ∧ s 0 ≤ s 0 + 1 ∧ s 3 ≤ s 3
    omega
  all_goals
    change s 1 = s 1 ∧ s 0 + (s 3 + 1) = _ ∧ s 0 ≤ s 0 ∧ s 3 ≤ s 3 + 1
    omega

theorem answer_iff {s : Inputs Int} {v : Int} :
    walk s = .answer v ↔ s 0 = s 1 ∧ s 3 = v := by
  unfold walk
  dsimp only
  split_ifs <;> simp_all

theorem paused {s t : Inputs Int} {budget : Nat} (ok : Representable s)
    (stop : (calls walk budget s).stop = .pause t) :
    Representable t ∧ t 1 = s 1 ∧ t 0 + t 3 = s 0 + s 3 + budget ∧ s 0 ≤ t 0 ∧ s 3 ≤ t 3 := by
  induction budget generalizing s with
  | zero =>
    cases stop
    exact ⟨ok, rfl, by simp, le_rfl, le_rfl⟩
  | succ b ih =>
    rw [calls] at stop
    cases h : walk s with
    | answer | elsewhere => simp [h] at stop
    | again u =>
      simp only [h, Report.charge] at stop
      obtain ⟨good, same, cost, index, count⟩ := ih (preserved ok h) stop
      obtain ⟨kept, unit, advance, progress⟩ := toll h
      exact ⟨good, same.trans kept, by omega, advance.trans index, progress.trans count⟩

theorem handoff_iff {s t : Inputs Int} {budget k : Nat} (ok : Representable s) :
    calls walk budget s = ⟨k+1, .returnToSource t⟩ ↔
      k < budget ∧ calls walk k s = ⟨k, .pause t⟩ ∧ Unsafe t := by
  constructor
  · intro back
    have pay := paid walk s budget
    have facts := recover (congrArg Report.stop back)
    rw [back] at pay facts
    change k + 1 ≤ budget at pay
    obtain ⟨_, prior, failed⟩ := facts
    change calls walk k s = ⟨k,.pause t⟩ at prior
    have safe := (paused ok (congrArg Report.stop prior)).1
    exact ⟨pay, prior, (unsafe_iff safe).mp failed⟩
  · rintro ⟨enough, prior, fault⟩
    have safe := (paused ok (congrArg Report.stop prior)).1
    rw [show budget = k + (budget - (k+1) + 1) by omega, ← grants, prior]
    simp only [resume, calls, (unsafe_iff safe).mpr fault, Report.charge]

theorem answered {s : Inputs Int} {budget : Nat} {v : Int}
    (stop : (calls walk budget s).stop = .answer v) :
    s 0 ≤ s 1 ∧ s 3 ≤ v ∧ s 1 + v + 1 = s 0 + s 3 + (calls walk budget s).spent := by
  induction budget generalizing s with
  | zero => cases stop
  | succ b ih =>
    rw [calls] at stop ⊢
    cases h : walk s with
    | elsewhere => simp [h] at stop
    | answer a =>
      simp only [h, Stop.answer.injEq] at stop
      obtain ⟨done, value⟩ := answer_iff.mp h
      dsimp only
      omega
    | again u =>
      simp only [h, Report.charge] at stop
      obtain ⟨limit, total, cost⟩ := ih stop
      obtain ⟨kept, unit, advance, progress⟩ := toll h
      simp only [Report.charge]
      omega

/-- This starts at one and stops before the exclusive limit. -/
def benchmark := args (1 : Int) 3000000 1 0

theorem benchmark_cost {budget : Nat} {v : Int}
    (stop : (calls walk budget benchmark).stop = .answer v) :
    0 ≤ v ∧ (calls walk budget benchmark).spent = 3000000 + v.toNat := by
  obtain ⟨_, nonneg, cost⟩ := answered stop
  change 0 ≤ v at nonneg
  change 3000000 + v + 1 = 1 + 0 + (calls walk budget benchmark).spent at cost
  omega

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz
