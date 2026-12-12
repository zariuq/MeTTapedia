module

public import Mettapedia.Languages.MeTTa.StoreAndDemand.Demand

/-!
# A completed bag is not first-answer demand

These laws compare consuming a suspended answer with taking an answer
from an already drained finite producer. They do not move required
operand evaluation across the first-answer boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.StoreAndDemand.FirstDemandBuffering

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform

variable {World Answer Observation : Type}

def afterDrain (p : Search World Answer) : Search World Answer :=
  Demand.oncePrepared (fun w => (p w).drain)

theorem first_answers (p : Search World Answer) (start : World) :
    ((afterDrain p start).drain).1 = ((Search.once p start).drain).1 := by
  cases next : p start <;>
    simp [afterDrain,Demand.oncePrepared,Search.once,Search.superpose,next]

/-- For a finite producer with a first answer, buffering also preserves the
observable world exactly when executing the residual work leaves that
observation unchanged. The observation can include the effect history,
not just the final storage. -/
theorem after_drain_exact {p : Search World Answer} {start reached : World}
    {first : Answer} {tail : World → Trace World Answer}
    (observe : World → Observation) (entered : p start = .answer first reached tail) :
    let suspended := (Search.once p start).drain
    let materialized := (afterDrain p start).drain
    (materialized.1,observe materialized.2) = (suspended.1,observe suspended.2) ↔
      observe (tail reached).drain.2 = observe reached := by
  simp [afterDrain,Demand.oncePrepared,Search.once,Search.superpose,entered]

end Mettapedia.Languages.MeTTa.StoreAndDemand.FirstDemandBuffering
