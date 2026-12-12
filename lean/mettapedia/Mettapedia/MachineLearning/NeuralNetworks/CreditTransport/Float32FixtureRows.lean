module

public import Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32CheckpointMatrix

/-! A fixture row states a raw binary32 word and its exact rational readout.
The word and its decode theorem keep the names used by the replay certificate. -/


@[expose] public section

open Lean Elab Command
open Mettapedia.MachineLearning.NeuralNetworks.CreditTransport

elab "finite_float32_row " name:ident " := " bits:num " decodes " value:term : command => do
  let decoded := mkIdentFrom name (name.getId.appendAfter "_toRat")
  let wordDecl ← `(command|
    def $name : Float32CheckpointMatrix.FiniteFloat32Word where
      word := $bits
      word_lt_two_pow_32 := by norm_num
      exponent_lt_255 := by norm_num [Float32CheckpointMatrix.float32Exponent])
  let decodedDecl ← `(command|
    @[simp] theorem $decoded : ($name).toRat = $value := by
      unfold $name:ident
      norm_num [Float32CheckpointMatrix.FiniteFloat32Word.toRat,
        Float32CheckpointMatrix.float32Exponent, Float32CheckpointMatrix.float32Mantissa])
  elabCommand wordDecl
  elabCommand decodedDecl
