import Lake
import Lake.CLI.Build
import Lake.Load.Workspace

open Lake Lean

/-! Query module targets in one Lake workspace with building disabled. -/

def main (args : List String) : IO Unit := do
  let facet ← match args with
    | ["deps"] => pure "deps"
    | ["olean"] => pure "olean"
    | _ => throw (IO.userError "expected the module facet deps or olean")
  let names : List String ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd) >>= fromJson?)
  if names.isEmpty then
    IO.println "{\"complete\":true,\"outputs\":[]}"
    return
  let (elan, some lean, some lake) ← findInstall?
    | throw (IO.userError "Lean and Lake are required")
  let lakeEnv ← (Lake.Env.compute lake lean elan).toIO IO.userError
  let some workspace ← (loadWorkspace { lakeEnv, wsDir := ← IO.currentDir }).toBaseIO
    | throw (IO.userError "Lake workspace load failed")
  -- Keep a result slot for targets that Lake cannot resolve.
  let specs ← names.toArray.mapM fun name => do
    match ← (parseTargetSpecs workspace [s!"+{name}:{facet}"]).toBaseIO with
    | .ok #[spec] => pure (some spec)
    | _ => pure none
  let results ← IO.mkRef (#[] : Array (Option String))
  let complete ← workspace.checkNoBuild do
    let jobs ← specs.mapM fun spec => spec.mapM (·.query .json)
    results.set (← jobs.mapM fun job => do
      let some job := job | return none
      job.wait?)
    return Job.mixArray (jobs.filterMap id)
  let outputs ← results.get
  let packet := Json.mkObj [("complete", toJson (complete && outputs.all Option.isSome)),
    ("outputs", toJson outputs)]
  IO.println packet.compress
