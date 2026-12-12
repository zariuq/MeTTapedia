import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionReplayAllocation

/-! Executable controls for validated read-before-write slot reuse. -/

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open StructuralConversionCode
open StructuralConversionCode.ConversionRow

private def lastReadChain : List (ConversionRow Nat (fun _ => Empty) 2) :=
  [.refl (.var 0), .symm 0, .trans 1 1]

private def emptyRoot {scope : Nat} (code : Empty) : Verdict Nat scope := nomatch code

#guard !(preparePlacement 1 [2, 4, 2] lastReadChain).isSome

#guard (prepareReclaimedPlacement 1 [2, 4, 2] lastReadChain).isSome

#guard decide ((prepareReclaimedPlacement 1 [2, 4, 2] lastReadChain).bind
    (fun p => evaluatePlaced (· = ·) @emptyRoot p.checked) =
      some [some (some (.var 0, .var 0)), none, some (some (.var 0, .var 0))])

-- Keeping the first result as an output makes its slot unavailable for reuse.
#guard !(prepareReclaimedPlacement 1 [0, 2] lastReadChain).isSome

-- A destination slot cannot stand in for an input that has not been produced.
#guard !(prepareReclaimedPlacement 1 [0]
    ([.symm 0] : List (ConversionRow Nat (fun _ => Empty) 2))).isSome
