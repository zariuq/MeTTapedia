module

public import Mettapedia.Languages.Lean.Recursion.MeasuredCore
public import Mettapedia.Languages.Lean.Recursion.StructuralCore
public import Mettapedia.Languages.Lean.Recursion.RelationalCore
public import Mettapedia.Languages.Lean.Recursion.Wrappers

public meta import Mettapedia.Languages.Lean.Recursion.MeasuredCore
import all Mettapedia.Languages.Lean.Recursion.MeasuredCore
public meta import Mettapedia.Languages.Lean.Recursion.StructuralCore
import all Mettapedia.Languages.Lean.Recursion.StructuralCore
public meta import Mettapedia.Languages.Lean.Recursion.RelationalCore
import all Mettapedia.Languages.Lean.Recursion.RelationalCore
public meta import Mettapedia.Languages.Lean.Recursion.Wrappers
import all Mettapedia.Languages.Lean.Recursion.Wrappers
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

/-!
# Source functions and their accessible recursion implementations

The nonrecursive wrappers retain their actual conditions, source equations
and calls. Their implementations are the measured and proof-argument
recursors derived in the imported modules.
-/

namespace Mettapedia.Languages.Lean.Recursion.Core

open Wrappers

derive_recursion_wrapper Nat.div using [Nat.div.go] as Div
derive_recursion_wrapper Nat.modCore using [Nat.modCore.go] as ModCore
derive_recursion_wrapper Nat.mod using [Nat.modCore] as Mod
derive_recursion_wrapper Nat.minFac using [Nat.minFacAux] as MinFac

end Mettapedia.Languages.Lean.Recursion.Core

end
