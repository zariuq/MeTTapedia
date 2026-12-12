module

public import Mettapedia.OSLF.MeTTaIL.Syntax

@[expose] public section

namespace Mettapedia.OSLF.NativeTypes.Structural.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The empty atom valuation shared by the structural and spatial controls. -/
def noAtoms : Nat → Option TypeExpr := fun _ => none

end Mettapedia.OSLF.NativeTypes.Structural.Controls
