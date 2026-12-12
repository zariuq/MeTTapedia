module

public import Mettapedia.Machines.OrderedProtocol.Offers

/-!
# Delimited predicate invocation

A predicate has two local exits: a cut abandons its pending alternatives,
and a handled raise abandons the rest of the predicate altogether. Neither
exit unwinds effects in the reached world or prunes the caller's retry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedProtocol.Offers

variable {A B W F P R : Type}

/-- Close the predicate's cut and exception scopes at the caller's retry.
The caller's success continuation is outside both scopes. -/
def withinPredicate (handles : F → Bool) (body : Producer A W F P R) : Producer A W F P R :=
  fun success pending _saved fault pause world =>
    body success pending pending
      (fun reason reached => if handles reason then pending reached else fault reason reached) pause world

theorem within_predicate_raised_of_handled (handles : F → Bool) (reason : F)
    (caught : handles reason = true) :
    withinPredicate handles (raise (A := A) (W := W) (P := P) (R := R) reason) = refuse := by
  funext success pending saved fault pause world
  simp [withinPredicate, raise, refuse, caught]

theorem within_predicate_raised_of_unhandled (handles : F → Bool) (reason : F)
    (uncaught : handles reason = false) :
    withinPredicate handles (raise (A := A) (W := W) (P := P) (R := R) reason) = raise reason := by
  funext success pending saved fault pause world
  simp [withinPredicate, raise, uncaught]

/-- Once a value is yielded, an exception in its consumer goes to the
enclosing handler, even if the predicate would have caught that reason. -/
theorem yielded_consumer_raise_escapes (handles : F → Bool) (value : A) (reason : F) :
    bind (withinPredicate handles (yieldOne (W := W) (P := P) (R := R) value))
      (fun _ => raise (A := B) reason) = raise reason := rfl

end Mettapedia.Machines.OrderedProtocol.Offers
