module

import Mettapedia.Validation.Lean.NestedRoseControls
public meta import Lean.Elab.Command

/-!
# A nested argument containing a local index

The positive export uses one uniform parameter. The step constructor
below changes that parameter into a genuine index.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedRoseControls

namespace Varying

-- The rejected declaration must not become available to later commands.
local elab "check_in_isolation " d:command : command =>
  Lean.withoutModifyingEnv (Lean.Elab.Command.elabCommand d)

/--
error: (kernel) invalid nested inductive datatype 'List', nested inductive datatypes parameters cannot contain local variables.
-/
#guard_msgs in
check_in_isolation inductive Tm : Nat → Type where
  | leaf (n : Nat) : Tm n
  | node (n : Nat) (children : List (Tm n)) : Tm n
  | step (n : Nat) (child : Tm (Nat.succ n)) : Tm n

run_cmd do
  if (← Lean.getEnv).contains `Mettapedia.Validation.Lean.NestedRoseControls.Varying.Tm then
    Lean.throwError "rejected declaration is still in the environment"

end Varying

end Mettapedia.Validation.Lean.NestedRoseControls
