module

public import Mettapedia.Ownership.Callbacks
public import Mettapedia.Ownership.Controls.InterfaceRefinement

/-!
# Controls: callbacks

The axiom audit of the named theorems.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Ownership.Callbacks

open Mettapedia.Machines.CMemory.Borrowing

#print axioms open_invocation_agrees

end Mettapedia.Ownership.Callbacks
