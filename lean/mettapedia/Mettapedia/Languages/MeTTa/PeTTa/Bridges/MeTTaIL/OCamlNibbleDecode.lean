module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.Word16NibbleExecution

import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.Word16NibbleExecution
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! The full loaded service preserves the shared nibble decoder, including
its raw constructor-valued argument demand.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlNibbleDecode

open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Eval BridgeKit WireKit OCamlControllerSource

theorem nibble_returns (state : State) (digit : Fin 16) :
    PureReturns runtime [] state (apply "gslt:word16:nibble-value" [encoded (Word16NibbleExecution.nibble digit.val)]) state
      (encoded (.application "Some" [.natural digit.val])) := by
  have computed := Word16NibbleExecution.nibble_value_returns state digit
  metta_lift checked ["nibble"] computed

#print axioms nibble_returns

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlNibbleDecode

end
