module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Journal
public import Mettapedia.Tools.Formats.GSLT.CallScheduleJournal

/-! # Admission of a call-schedule journal -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

def readJournal (limit work : Nat) (wire : Lean.Json) : Except String (Journal limit work) := do
  checkJournal limit work (← readEvents wire)

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
