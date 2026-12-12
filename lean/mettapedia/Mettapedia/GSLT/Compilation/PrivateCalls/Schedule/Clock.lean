module

public import Lean.Elab.Tactic.Omega

/-! # The finite work clock of a compiled private call

The work observation counts successful charges. Denial is sticky while
the allowance stays fixed. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

structure Clock where
  limit : Nat
  spent : Nat
  denied : Bool := false

def Clock.charge (clock : Clock) : Bool × Clock :=
  if clock.denied || clock.spent ≥ clock.limit then
    (false,{clock with denied := true})
  else (true,{clock with spent := clock.spent + 1})

theorem Clock.charge_denied {clock : Clock} (denied : clock.denied = true) :
    clock.charge = (false,clock) := by
  cases clock
  simp_all [Clock.charge]

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
