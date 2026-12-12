module

public import Lean.Data.Json
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay

/-! # JSON decoding of private-call journals -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

open Lean (Json)

def readTerms (wire : Json) : Except String (List Nat) := do
  (← wire.getArr?).toList.mapM Json.getNat?

def readEvent (wire : Json) : Except String Event := do
  match (← wire.getArr?).toList with
  | [.str "open"] => pure .openTable
  | [.str "request",slot,mode,context,args] =>
    return .request (← slot.getNat?) ⟨← mode.getNat?, ← context.getNat?, ← readTerms args⟩
  | [.str "read",slot,seen] => return .read (← slot.getNat?) (← seen.getNat?)
  | [.str "poll",slot] => return .poll (← slot.getNat?)
  | [.str "drain"] => pure .drain
  | [.str "yield",slot,answer] => return .yield (← slot.getNat?) (← answer.getNat?)
  | [.str "finish",slot,answers] => return .finish (← slot.getNat?) (← readTerms answers)
  | [.str "tick",allowed] => return .tick (← allowed.getBool?)
  | _ => throw "invalid private scheduler event"

def readEvents (wire : Json) : Except String (List Event) := do
  (← wire.getArr?).toList.mapM readEvent

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
