module

public meta import Mathlib.Computability.TuringMachine.Computable

public meta section

namespace Mettapedia.Tools.IdentityHandoff
open Turing

/- The identity handoff changes only the presentation of the input word.
The original execution witness and its bound are retained. -/
scoped macro "identity_handoff% " run:term:max : term =>
  `((fun {tm : FinTM2} {input : List (tm.Γ tm.k₀)}
      {output : Option (List (tm.Γ tm.k₁))} {time : ℕ}
      (witness : TM2OutputsInTime tm input output time) =>
    (show TM2OutputsInTime tm (input.map (Equiv.refl (tm.Γ tm.k₀))) output time from by
      change TM2OutputsInTime tm (input.map id) output time
      simpa only [List.map_id] using witness)) $run)

end Mettapedia.Tools.IdentityHandoff
