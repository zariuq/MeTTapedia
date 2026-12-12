module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.Word16NibbleExecution
public import Mettapedia.Languages.MeTTa.PeTTa.BridgeDemand

import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.Word16NibbleExecution
import all Mettapedia.Languages.MeTTa.PeTTa.BridgeDemand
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

/-! Hexadecimal nibble selection composes with the actual evaluated
numeric argument, including captured remainder variables.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.Word16NibbleCall

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Eval BridgeKit WireKit OCamlControllerSource

theorem argument_returns (caller : Subst) (state : State) (argument : Atom) (digit : Fin 16)
    (computed : PureReturns wordLibrary.runtime caller state argument state (number digit.val)) :
    PureReturns wordLibrary.runtime caller state (apply "gslt:word16:nibble" [argument]) state
      (encoded (Word16NibbleExecution.nibble digit.val)) := by
  apply authored_demand_call_returns wordLibrary.runtime caller [] state state state "gslt:word16:nibble"
    [argument] [number digit.val] _ _ (by decide) (by decide) (by decide +kernel) (by decide)
  · exact ArgumentsReturn.evaluated (by decide +kernel) computed (.nil _ _)
  · exact Word16NibbleExecution.nibble_clauses digit
  · exact Word16NibbleExecution.nibble_data state digit.val

#print axioms argument_returns

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.Word16NibbleCall

end
