module

public import Mettapedia.Machines.Cursor.KeyFrontNativeFixtures
import all Mettapedia.Machines.Cursor.KeyFrontNativeFixtures
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.ByteArray.Basic
import all Init.Data.BitVec.Basic
import all Init.Data.UInt.Basic

/-! # A removed boundary between adjacent variable bands -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.KeyFrontBoundaryFixtures

open KeyFrontNativeFixtures

def changed : List Nat := labels.filter (· != 1) ++ [9]

theorem changed_observation : changed = [0, 2, 3, 4, 5, 6, 9] := by decide

def line : String := "(rr-held (" ++ String.intercalate " " ((labels.take 1).map toString) ++ ") (" ++
  String.intercalate " " (changed.map toString) ++ ") (" ++
  String.intercalate " " ((labels.drop 1).map toString) ++ "))"

theorem boundary_observation :
    line = "(rr-held (0) (0 2 3 4 5 6 9) (1 2 3 4 5 6))" := by decide

end Mettapedia.Machines.Cursor.KeyFrontBoundaryFixtures
