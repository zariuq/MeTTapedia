module

public import Mettapedia.Machines.TIsa.EntryChargeControls
public import Mettapedia.Machines.TIsa.FrameSelectionControls
public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzControls
public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzReplay

/-!
# Resource bounds for word programs

* `AllowanceHoist.versioned_eq` gives the complete word-machine result
  for both implementations of a counted or early-exit loop.
* `FrameRegisters.preloaded` gives the result for a register bank.
  `FrameRegisters.minimum_iff` characterizes all minimum-cost choices
  for the frame-read metric. `FrameRegisters.penalty` bounds the loss
  from estimating the demand and the charges.
* `EquationCompiler.Collatz.Physical.correct` relates the four-word
  equation to the physical register semantics for every finite allowance.
  `EquationCompiler.Collatz.Trajectory.measured` characterizes a completed
  run at the specified upper bound on the starting indices.
  `Physical.replay` accounts for arbitrary splits of the allowance.

These statements use separate cost models. A receipt accounts for
logical payments. A frame load is a logical word access. Neither one
counts cycles or instruction bytes.
-/
