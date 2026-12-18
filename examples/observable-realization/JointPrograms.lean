import Mettapedia.GSLT.Scope.FiniteSharedActions

/-! Three programs over two calibrated observation sites. -/

open Mettapedia.GSLT.Scope.SharedActions Laboratory

def main : IO Unit := do
  for (name, action, expected) in
      [("toggle", toggle, true), ("misroute", misroute, false), ("blocked", blocked, false)] do
    let identified := table lab action
    let works := accepts lab action report
    IO.println s!"{name}: {identified.card} forced pairs; shared implementation: {works}"
    if works != expected then throw (IO.userError s!"unexpected result for {name}")
