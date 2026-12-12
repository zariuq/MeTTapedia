import Lean

/-! Read the kernel axiom footprints of selected theorems from one import snapshot. -/

open Lean

private structure Request where
  artifacts : NameMap ImportArtifacts
  owner : Name
  declarations : List Name
  sparseCases : Option Bool := none
  definingModulesFrom : Option (Array Import) := none
  deriving FromJson

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a theorem footprint request")
  let request : Request ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  initSearchPath (← findSysroot)
  let sparse := request.sparseCases == some true
  if sparse then
    enableInitializersExecution
  let imports := request.definingModulesFrom.getD #[{ module := request.owner }]
  let environment ← importModules imports {}
    (loadExts := sparse) (arts := request.artifacts)
  if request.definingModulesFrom.isSome then
    let owners := request.declarations.map fun name => do
      let index ← environment.getModuleIdxFor? name
      environment.allImportedModuleNames[index.toNat]?.map Name.toString
    IO.println (toJson owners).compress
    return
  if request.sparseCases == some true then
    let env := environment.setExporting false
    let owner := env.getModuleIdx? request.owner
    let names := request.declarations.filter fun name =>
      owner.isSome && env.getModuleIdxFor? name == owner && (isPrivateName name || name.isInternal) &&
      isSparseCasesOn env name &&
      (env.find? name).any (fun
        | .defnInfo info => info.hints == .abbrev && info.safety == .safe
        | _ => false) &&
      (Compiler.getImplementedBy? env name).isNone && (getExternAttrData? env name).isNone &&
      !(Compiler.CSimp.ext.getState env).map.contains name
    IO.println (toJson names).compress
    return
  let collect : CoreM (List (List String)) := do
    request.declarations.mapM fun name => do
      unless (← getEnv).find? name |>.any (· matches .thmInfo _) do
        throwError "Missing checked theorem {name}"
      return ((← collectAxioms name).toList.map Name.toString).mergeSort (· < ·)
  let options := maxRecDepth.set {} 65536
  let rows ← collect.toIO' { fileName := path, fileMap := default, options }
    { env := environment.setExporting false }
  IO.println (toJson rows).compress
