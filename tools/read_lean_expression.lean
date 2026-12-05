module

import all Lean.Elab.Idbg

/-! Read full kernel expressions on demand from an indexed artifact bundle.
Lean's expression transport retains binder annotations and universe parameters.
Kernel-irrelevant elaborator metadata is stripped by that transport. -/

open Lean

public def main (args : List String) : IO Unit := do
  let name :: mode :: primary :: extra := args
    | throw <| IO.userError "expected declaration, type/value/both, and artifact paths"
  unless ["type", "value", "both"].contains mode do throw <| IO.userError "invalid expression selection"
  let parts ← readModuleDataParts ((primary :: extra).toArray.map System.FilePath.mk)
  for (part, _) in parts.reverse do
    if let some ci := part.constants.find? (fun c => c.name.toString == name) then
      let mut fields := [("format", Json.str "lean-kernel-expr"), ("name", Json.str name),
                         ("levelParams", Json.arr (ci.levelParams.toArray.map Idbg.nameToJson))]
      if mode != "value" then fields := ("type", Idbg.exprToJson ci.type) :: fields
      if mode != "type" then
        fields := ("value", (ci.value? (allowOpaque := true)).map Idbg.exprToJson |>.getD Json.null) :: fields
      IO.println (Json.mkObj fields).compress
      return
  throw <| IO.userError s!"declaration {name} absent from the recorded parts"
