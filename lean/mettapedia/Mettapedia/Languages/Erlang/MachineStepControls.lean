module

public import Mettapedia.Languages.Erlang.MachineSteps

/-!
# Controls for the step rules

One program, its steps derived by the step rules: a step to the next state, the evaluation order (the function before
its arguments, fields left to right), an internal error, and a halted state that no rule steps.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.MachineStepControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open Mettapedia.Languages.Erlang.MachineJudgments
open TermEncoding

/-- `{1, F(2)}` with `F` the variable at 0: code 0 is the tuple, 1 and 3 the literals, 2 the application. -/
def program : Program :=
  ⟨#[.tuple [1, 2], .literal (.integer 1), .apply 4 [3], .literal (.integer 2), .variable 0], 0⟩

variable {step : Pattern → Pattern → Prop}

/-- Positive: a literal returns its value. -/
theorem literal_returns (closed : StepClosed step) :
    step (runQ (codeArena program.code) (state (.evaluate 1 [] [])))
      (state (.returned [.literal (.integer 1)] [])) :=
  step_next closed program rfl

/-- The fields of a tuple: the first is evaluated, the rest gathered, left to right. -/
theorem fields_left_to_right (closed : StepClosed step) :
    step (runQ (codeArena program.code) (state (.evaluate 0 [] [])))
      (state (.evaluate 1 [] [.gather .tuple [2] [] []])) :=
  step_next closed program rfl

/-- The function of an application is evaluated before its arguments. -/
theorem function_first (closed : StepClosed step) (k : Continuation) :
    step (runQ (codeArena program.code) (state (.evaluate 2 [] k)))
      (state (.evaluate 4 [] (.applyFunction [3] [] :: k))) :=
  step_next closed program rfl

/-- Negative: an unbound variable is an internal error, derived as one. -/
theorem unbound_invalid (closed : StepClosed step) :
    step (runQ (codeArena program.code) (state (.evaluate 4 [] []))) (invalid (.unboundVariable 0)) :=
  step_invalid closed program rfl

/-- Negative: a reference past the code is an internal error. -/
theorem missing_invalid (closed : StepClosed step) :
    step (runQ (codeArena program.code) (state (.evaluate 9 [] []))) (invalid (.missingCode 9)) :=
  step_invalid closed program rfl

/-- Negative: a halted state has no step, and no rule fits it. -/
theorem halted_stopped :
    firstMatch answer runGroup.arms (runQ (codeArena program.code) (state (.halted (.ok [])))) = .exhausted :=
  step_stopped program rfl

end Mettapedia.Languages.Erlang.MachineStepControls

