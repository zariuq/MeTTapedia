module

public import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32CheckpointMatrix

/-! A raw fixture word retains its name, exact bits, and checked finiteness.
The two admissibility proofs are checked for each numeral. -/


@[expose] public section

open Lean Elab Command
open Mettapedia.MachineLearning.NeuralNetworks.CreditTransport

elab "finite_float32_word " name:ident " := " bits:num : command => do
  let declaration ← `(command|
    def $name : Float32CheckpointMatrix.FiniteFloat32Word where
      word := $bits
      word_lt_two_pow_32 := by decide
      exponent_lt_255 := by decide)
  elabCommand declaration
