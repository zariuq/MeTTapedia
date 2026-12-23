module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementComparison
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementScope

/-!
# Comparing two repeating monitors on the installed retry process

One monitor retains an extra reflexivity every other time. After a
revision this agrees with the plain monitor. Another monitor doubles
the number of retries every other time. That disagreement survives.
A one-shot alarm followed by comparisons forever fails admission.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Audit.Monitors

open Signal (machine retrying arrival)

def step := Path.single retrying.val retrying.property
def note (n : ℕ) := Path.single (A := machine.stage) (record n) (legal n)
def plain := step.join (note 0) rfl
def marked := step.join (note 1) rfl
def twice := step.join marked rfl

def baseline : Generator machine Bool := ⟨false,Bool.not,fun _ => plain⟩
def stamped : Generator machine Bool := ⟨false,Bool.not,fun _ => marked⟩
def richer : Generator machine Bool := ⟨false,Bool.not,fun i => if i then marked else plain⟩
def extra : Generator machine Bool := ⟨false,Bool.not,fun i => if i then twice else plain⟩
def dies : Generator machine Bool := ⟨false,fun _ => true,fun i => if i then note 1 else plain⟩
def disconnected : Generator machine Bool :=
  ⟨false,Bool.not,fun i => if i then Path.single arrival.val arrival.property else plain⟩

def letters := insert retrying.val (alphabet 1)

set_option maxHeartbeats 2400000 in
theorem entered : baseline.accepts reduction letters ∧ richer.accepts reduction letters ∧
    extra.accepts reduction letters := by
  apply of_decide_eq_true
  kernel_reflexivity

set_option maxHeartbeats 2400000 in
theorem refused :
    ¬dies.accepts reduction letters ∧ ¬disconnected.Joins ∧
    ¬richer.accepts reduction (insert retrying.val (alphabet 0)) := by
  apply of_decide_eq_true
  kernel_reflexivity

def unstable : Finset Command := {retrying.val,record 1}

/- The advertised alphabet covers every block, yet it is missing the
first revised command. The larger alphabet passes on the same table. -/
set_option maxHeartbeats 2400000 in
theorem closure :
    (∀ i, ∀ c ∈ (stamped.block i).steps, c ∈ unstable) ∧
    ¬stamped.accepts reduction unstable ∧ stamped.accepts reduction letters := by
  apply of_decide_eq_true
  kernel_reflexivity

set_option maxHeartbeats 2400000 in
theorem tests : baseline.compare richer reduction letters = (none,4) ∧
    baseline.compare extra reduction letters = (some 1,2) := by
  apply of_decide_eq_true
  kernel_reflexivity

def always := baseline.unfoldRun reduction letters entered.1
def redundant := richer.unfoldRun reduction letters entered.2.1
def double := extra.unfoldRun reduction letters entered.2.2

theorem same : stream_strict.pack reduction.series 0 {always} =
    stream_strict.pack reduction.series 0 {redundant} :=
  (baseline.correct richer reduction letters entered.1 entered.2.1).mp
    (congrArg Prod.fst tests.1)

theorem different : stream_strict.pack reduction.series 0 {always} ≠
    stream_strict.pack reduction.series 0 {double} := by
  intro eq
  have none := (baseline.correct extra reduction letters entered.1 entered.2.2).mpr eq
  rw [tests.2] at none
  contradiction

end Audit.Monitors

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
