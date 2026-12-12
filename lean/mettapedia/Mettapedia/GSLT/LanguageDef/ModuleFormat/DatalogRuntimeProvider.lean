module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler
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

/-! The D0 provider's initialization hook for a shared in-process Lean
runtime: lazily created closed constants are forced while every provider's
modules are initialized, before request allocations begin. -/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

@[export cetta_datalog_force_constants_v1]
def forceConstants (word : UInt64) : String :=
  toString (forceIntegerBounds word) ++ forceDecimalCodec word

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

end
