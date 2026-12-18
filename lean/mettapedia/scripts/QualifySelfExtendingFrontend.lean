import Mettapedia.Languages.Lean.SelfExtendingFrontend4331

/-!
Run a self-extending frontend fixture through the native backend and compare
every selected command with Lean. Configuration is supplied by environment:
LEAN_FRONTEND_SOURCE, LEAN_FRONTEND_MODULE, LEAN_FRONTEND_OUT,
LEAN_FRONTEND_WORK, LEAN_FRONTEND_NATIVE_LIBRARY, LEAN_FRONTEND_CETTA_TOOLS,
LEAN_FRONTEND_BACKEND, LEAN_FRONTEND_WORK_LIMIT, LEAN_FRONTEND_REPLAY_DEPTH,
LEAN_FRONTEND_RESULT_LIMIT. The work directory must be fresh for each run.
LEAN_FRONTEND_EXPECT_REFUSAL=true selects a negative fixture ending in term observations.
-/

open Lean
open Mettapedia.GSLT.Parsing

def required (name : String) : IO String := do
  let some value ← IO.getEnv name | throw (IO.userError ("missing configuration: " ++ name))
  return value

def natural (name : String) : IO Nat := do
  let text ← required name
  let some value := text.toNat? | throw (IO.userError ("non-numeric configuration: " ++ name))
  return value

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let config : PresentationNative.Config := {
    script := "scripts/lean_frontend_native.py"
    library := ← required "LEAN_FRONTEND_NATIVE_LIBRARY"
    tools := ← required "LEAN_FRONTEND_CETTA_TOOLS"
    work := ← required "LEAN_FRONTEND_WORK"
    backend := ← required "LEAN_FRONTEND_BACKEND"
    workLimit := ← natural "LEAN_FRONTEND_WORK_LIMIT"
    replayDepth := ← natural "LEAN_FRONTEND_REPLAY_DEPTH"
    resultLimit := ← natural "LEAN_FRONTEND_RESULT_LIMIT" }
  let source ← required "LEAN_FRONTEND_SOURCE"
  let moduleName ← required "LEAN_FRONTEND_MODULE"
  let result ← Mettapedia.Languages.Lean.SelfExtendingFrontend4331.run config moduleName.toName
    (← IO.FS.readFile source) true ((← IO.getEnv "LEAN_FRONTEND_EXPECT_REFUSAL") == some "true")
  let target : System.FilePath := ← required "LEAN_FRONTEND_OUT"
  if let some parent := target.parent then IO.FS.createDirAll parent
  IO.FS.writeFile target (result.pretty ++ "\n")
  IO.println "Self-extending GSLT command stream agrees with Lean"
