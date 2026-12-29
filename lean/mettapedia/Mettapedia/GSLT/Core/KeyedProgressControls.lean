module

public import Mettapedia.GSLT.Core.KeyedProgress

/-!
# Controls for scheduling the same work in different orders

With jobs of lengths 3, 1, 1 and two workers, starting the two short
jobs misses the optimal deadline. Starting only the long job, even
though it leaves a worker idle, can still be optimal.

Each move can publish either Boolean. All legal answers are retained.
Exact completion time alone says nothing about which answer prevails.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation.Keyed.Controls

open Mettapedia.Logic.Relation
open KeyedCapacity

inductive Job
  | long | left | right
  deriving DecidableEq

open Job

def keys : Finset Job := {long,left,right}
def cost : Job → ℕ
  | long => 3
  | _ => 1

theorem support : Supported keys cost := by
  intro i outside
  cases i <;> simp [keys] at outside

theorem serial : makespan keys 1 cost = 5 := by decide
theorem pair : makespan keys 2 cost = 3 := by decide
theorem extra_workers : makespan keys 12 cost = 3 := by decide
theorem total_dominates : makespan keys 2 (fun _ => 2) = 3 := by decide
theorem zero_workers : ¬ Fits keys 0 100 cost := by decide
theorem empty_round : ¬ Allowed 2 cost ∅ := by decide
theorem too_wide : ¬ Allowed 2 cost keys := by decide

theorem both_short_legal : Allowed 2 cost {left,right} := by decide

theorem both_short_late :
    ¬ ∃ rest, Plan 2 cost ({left,right} :: rest) ∧ ({left,right} :: rest).length ≤ 3 := by
  rw [← first_iff (k := 2) support both_short_legal]
  decide

theorem long_alone :
    ∃ rest, Plan 2 cost ({long} :: rest) ∧ ({long} :: rest).length ≤ 3 :=
  (first_iff (w := 2) (k := 2) (selected := {long}) support (by decide)).mp (by decide)

theorem either_short :
    ∀ j, j ≠ long → ∃ rest, Plan 2 cost ({long,j} :: rest) ∧ ({long,j} :: rest).length ≤ 3 := by
  intro j other
  cases j with
  | long => exact (other rfl).elim
  | left => exact (first_iff (w := 2) (k := 2) (selected := {long,left})
      support (by decide)).mp (by decide)
  | right => exact (first_iff (w := 2) (k := 2) (selected := {long,right})
      support (by decide)).mp (by decide)

abbrev Cell (_ : Job) := ℕ × Bool

def action (_ : Job) (x y : ℕ × Bool) : Prop := x.1 = y.1 + 1
def ready (_ : Job) (x : ℕ × Bool) : Prop := x.1 = 0
def initial (i : Job) : Cell i := (cost i, false)

theorem local_time (i : Job) (n : ℕ) (b : Bool) :
    FinishesIn (action i) (ready i) n (n,b) := by
  induction n generalizing b with
  | zero =>
    refine .stop ?_ rfl
    intro y e
    exact Nat.zero_ne_add_one _ e
  | succ n ih =>
    refine .move ⟨(n,true),rfl⟩ ?_
    rintro ⟨k,answer⟩ e
    change n+1 = k+1 at e
    cases Nat.succ.inj e
    exact ih answer

theorem profile : Profile (Cell := Cell) action ready cost initial :=
  fun i => local_time i (cost i) false

/-- All feasible sequences of choices still finish on the third round. -/
theorem every_optimal_schedule :
    FinishesIn (scheduled (Cell := Cell) action keys 2)
      (fun state => completed (Cell := Cell) action ready state.cells)
      3 ⟨3,cost,initial⟩ := by
  have result := scheduled_optimal (w := 2) support profile (by decide)
  rwa [pair] at result

/-- Even a scheduler that knows the future cannot finish in two rounds. -/
theorem no_shorter_run (t : ∀ i, Cell i) {k : ℕ} (faster : k < 3) :
    ¬ IndependentNormalization.Normalizes (parallel (Cell := Cell) action 2) initial k t := by
  intro path
  have bound := profile.lower support (by decide) path
  exact Nat.not_lt_of_ge bound (pair.symm ▸ faster)

theorem final_choice :
    FinishesIn (action left) (ready left) 1 (1,true) ∧
    ∃ a b, a ≠ b ∧ IndependentNormalization.Normalizes (action left) (1,true) 1 a ∧
                     IndependentNormalization.Normalizes (action left) (1,true) 1 b := by
  refine ⟨local_time left 1 true,(0,true),(0,false),by decide,?_,?_⟩
  · exact .move (y := (0,true)) rfl (.stop fun _ h => Nat.zero_ne_add_one _ h)
  · exact .move (y := (0,false)) rfl (.stop fun _ h => Nat.zero_ne_add_one _ h)

end Mettapedia.GSLT.InevitableObservation.Keyed.Controls
