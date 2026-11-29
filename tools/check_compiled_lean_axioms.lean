import Lean

/-! Audit the theorem declarations in explicitly mapped Lean artifacts.
The artifact map is the one used by the paired source replay. Loading its
environment extensions enables Lean's compiled axiom index. Lean walks
the checked bodies when there is no indexed entry. -/

open Lean

private def standardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

private def audit (declarations : NameMap ConstantInfo) (owner : Name) : CoreM Nat := do
  let env := (← getEnv).setExporting false
  let mut count := 0
  for (_, declaration) in declarations.toList do
    let .thmInfo proof := declaration | continue
    let some (.thmInfo loaded) := env.checked.get.find? proof.name
      | throwError "Theorem {proof.name} is unavailable in the checked environment"
    let loadedFrom := (env.getModuleIdxFor? proof.name).bind fun index =>
      env.allImportedModuleNames[index.toNat]?
    unless loadedFrom == some owner do
      -- Reserved equations can be shared across imports. A shared declaration
      -- must still carry the audited theorem's own type and proof.
      unless proof.levelParams == loaded.levelParams && proof.type.equal loaded.type &&
          proof.value.equal loaded.value do
        throwError "Theorem {proof.name} from {owner} differs from its loaded declaration"
    for dependency in ← collectAxioms proof.name do
      unless standardAxiom dependency do throwError "{proof.name} uses {dependency}"
    count := count + 1
  return count

private def auditModule (mapping : NameMap ImportArtifacts) (env : Environment)
    (moduleName : Name) : IO Unit := do
  let some bundle := mapping.find? moduleName | throw (IO.userError s!"missing module {moduleName}")
  let some primary := bundle.olean? | throw (IO.userError s!"missing artifact for {moduleName}")
  let parts ← readModuleDataParts (bundle.oleanParts false)
  let mut declarations : NameMap ConstantInfo := {}
  for (part, _) in parts do
    for declaration in part.constants do
      declarations := declarations.insert declaration.name declaration
  let opts := maxRecDepth.set (maxHeartbeats.set {} 0) 65536
  let count ← (audit declarations moduleName).toIO'
    { fileName := primary.toString, fileMap := default, options := opts } { env }
  unless 0 < count do throw (IO.userError s!"no compiled theorems in {moduleName}")
  IO.println s!"{moduleName}: {count} compiled theorems use only standard axioms"

unsafe def main (args : List String) : IO Unit := do
  let mapFile :: first :: rest := args | throw (IO.userError "expected an import map and one or more modules")
  let names := (first :: rest).map String.toName
  let mapping : NameMap ImportArtifacts ←
    match Json.parse (← IO.FS.readFile mapFile) >>= fromJson? with
    | .ok mapping => pure mapping
    | .error message => throw (IO.userError message)
  for name in names do
    unless mapping.contains name do throw (IO.userError s!"missing module {name}")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let roots := names.toArray.map fun name => ({ module := name } : Import)
  let env ← importModules roots {} (loadExts := true) (arts := mapping)
  for name in names do
    auditModule mapping env name
