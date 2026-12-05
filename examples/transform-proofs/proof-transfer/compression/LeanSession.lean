import Lean

open Lean

/-- Each candidate starts from its named checked context. Only an explicit context request
    saves the resulting environment for later independent checks. -/
unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let opts : Options := ({} : Options).setBool `Elab.async false
  let base ← importModules #[{module := `Std}] opts 0 (loadExts := true)
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut contexts : Std.HashMap String Elab.Command.State := {}
  output.putStrLn "@ready"
  output.flush
  repeat
    let command := (← input.getLine).trimAscii.toString
    if command.isEmpty then break
    let key := (← input.getLine).trimAscii.toString
    let path := (← input.getLine).trimAscii.toString
    try
      let state ← if command == "context" then pure (Elab.Command.mkState base {} opts) else
        match command, contexts[key]? with
        | "check", some env => pure env
        | _, _ => throw (IO.userError "unknown Lean context or request")
      let context := Parser.mkInputContext (← IO.FS.readFile path) path
      let processed ← Elab.IO.processCommands context {} state
      let updated := processed.commandState
      let messages := updated.messages
      for msg in messages.toList do
        output.putStrLn (← msg.toString)
      if messages.hasErrors then
        output.putStrLn "@error"
      else
        if command == "context" then contexts := contexts.insert key { updated with messages := {} }
        output.putStrLn "@ok"
    catch ex =>
      output.putStrLn (toString ex)
      output.putStrLn "@error"
    output.flush
