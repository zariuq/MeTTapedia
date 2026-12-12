module

public import Mettapedia.Languages.Lean.FrontendReplay4331
public meta import Mettapedia.Languages.Lean.FrontendReplay4331

/-!
Live qualification of replayed imports and syntax-changing commands. These
are host integration tests, separate from the portable scope theorems.
-/

public meta section

namespace Mettapedia.Languages.Lean.FrontendReplay4331.Controls

open _root_.Lean _root_.Lean.Elab

def fixture : System.FilePath := "Mettapedia/Languages/Lean/FrontendScopeFixture.lean"

def droppedEventRefused (context : Parser.InputContext) (initial : Frontend.State)
    (trace : Trace) (opening : String) : IO Unit := do
  let some index := trace.records.findIdx? (fun record => record.source.startsWith opening)
    | throw (IO.userError ("missing control command: " ++ opening))
  let changed := (trace.records.toList.eraseIdx index).toArray
  let refused ← try
    let _ ← (replayCommands changed { inputCtx := context }).run initial
    pure false
  catch error =>
    unless error.toString.contains "grammar state diverged before byte" do throw error
    pure true
  unless refused do throw (IO.userError ("dropped grammar event was accepted: " ++ opening))

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile fixture
  IO.println "Scope replay control: capture"
  let trace ← capture input `Mettapedia.Languages.Lean.FrontendScopeFixture
  let (context, _, initial) ← initialState input `Mettapedia.Languages.Lean.FrontendScopeFixture
  IO.println "Scope replay control: positive replay"
  let (rows, _) ← (replayCommands trace.records { inputCtx := context }).run initial
  unless rows.size == 26 && rows.size == trace.records.size do
    throw (IO.userError s!"scope fixture command count changed: {rows.size}")
  IO.println "Scope replay control: qualified import flags"
  let headerSource := "module\npublic import Lean\nmeta import Lean\nimport all Lean\npublic meta import Lean\nmeta import all Lean\n"
  let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext headerSource "<module-import-control>")
  requireNoErrors "module import control" messages
  let tokens := (Parser.Module.updateTokens (Parser.getTokenTable initial.commandState.env)).values.toList
  let imports := header.raw[2].getArgs
  unless imports.size == 5 do throw (IO.userError "ordered import occurrence count changed")
  for tree in imports do
    let some start := tree.getPos? | throw (IO.userError "import has no start position")
    let some stop := tree.getTailPos? | throw (IO.userError "import has no stop position")
    let spelling := sourceSlice headerSource start stop
    let row ← compareRecord {
      start := start.byteIdx
      stop := stop.byteIdx
      source := spelling
      tree := tree
      before := Json.null
      after := Json.null
      tokens := tokens }
    let status ← IO.ofExcept (row.getObjVal? "status")
    let count ← IO.ofExcept (row.getObjVal? "candidates")
    unless status == toJson "matched" && count == toJson (1 : Nat) do
      throw (IO.userError ("import flags changed: " ++ spelling))
  let rejected := "public import all Lean"
  let (_, _, badHeader) ← Parser.parseHeader (Parser.mkInputContext ("module\n" ++ rejected) "<bad-import-control>")
  unless badHeader.hasErrors &&
      (Mettapedia.GSLT.Parsing.LeanCommandProfile.parse tokens rejected (3 * rejected.toList.length + 32)).isEmpty do
    throw (IO.userError "ambiguous public and all modifiers were accepted")
  IO.println "Scope replay control: dropped local notation"
  droppedEventRefused context initial trace "local notation"
  IO.println "Scope replay control: dropped scoped activation"
  droppedEventRefused context initial trace "open scoped"
  IO.println "Scope replay agrees; dropping local notation or scoped activation is refused"

end Mettapedia.Languages.Lean.FrontendReplay4331.Controls
