import Lean

/-! Audit the checked declarations in explicitly mapped Lean artifacts.
The artifact map is the one used by the paired source replay. Loading its
environment extensions enables Lean's compiled axiom index. Lean walks
the checked bodies when there is no indexed entry. `--include-definitions`
also audits executable evidence stored as definitions. A `--check-only`
argument verifies that the named artifact has no declarations of its own.
Its imports are loaded only if needed by a module whose declarations are
being audited. -/

open Lean

private def standardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

private def auditedValue (includeDefinitions : Bool) : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => if includeDefinitions then some info.value else none
  | _ => none

private def audit (declarations : NameMap ConstantInfo) (owner : Name)
    (includeDefinitions : Bool) : CoreM Nat := do
  let env := (← getEnv).setExporting false
  let mut count := 0
  for (_, declaration) in declarations.toList do
    let some value := auditedValue includeDefinitions declaration | continue
    let name := declaration.name
    let some loaded := env.checked.get.find? name
      | throwError "Declaration {name} is unavailable in the checked environment"
    let some loadedValue := auditedValue includeDefinitions loaded
      | throwError "Declaration {name} is unavailable in the checked environment"
    let loadedFrom := (env.getModuleIdxFor? name).bind fun index =>
      env.allImportedModuleNames[index.toNat]?
    unless loadedFrom == some owner do
      -- Reserved equations can be shared across imports. A shared declaration
      -- must still carry the audited declaration's own type and value.
      unless declaration.levelParams == loaded.levelParams && declaration.type.equal loaded.type &&
          value.equal loadedValue do
        throwError "Declaration {name} from {owner} differs from its loaded declaration"
    for dependency in ← collectAxioms name do
      unless standardAxiom dependency do throwError "{name} uses {dependency}"
    count := count + 1
  return count

private def auditModule (mapping : NameMap ImportArtifacts) (env : Environment)
    (moduleName : Name) (includeDefinitions checkOnly : Bool) : IO Unit := do
  let some bundle := mapping.find? moduleName | throw (IO.userError s!"missing module {moduleName}")
  let some primary := bundle.olean? | throw (IO.userError s!"missing artifact for {moduleName}")
  let parts ← readModuleDataParts (bundle.oleanParts false)
  let mut declarations : NameMap ConstantInfo := {}
  for (part, _) in parts do
    for declaration in part.constants do
      declarations := declarations.insert declaration.name declaration
  if checkOnly then
    unless declarations.isEmpty do
      throw (IO.userError s!"{moduleName} was marked check-only but has compiled declarations")
    IO.println s!"{moduleName}: check-only module has no compiled declarations"
    return
  let opts := maxRecDepth.set (maxHeartbeats.set {} 0) 65536
  let count ← (audit declarations moduleName includeDefinitions).toIO'
    { fileName := primary.toString, fileMap := default, options := opts } { env }
  let kind := if includeDefinitions then "definitions and theorems" else "theorems"
  unless 0 < count do throw (IO.userError s!"no compiled {kind} in {moduleName}")
  IO.println s!"{moduleName}: {count} compiled {kind} use only standard axioms"

unsafe def main (args : List String) : IO Unit := do
  let mapFile :: first :: rest := args | throw (IO.userError "expected an import map and one or more modules")
  let includeDefinitions := first == "--include-definitions"
  let marker := "--check-only="
  let modules := (if includeDefinitions then rest else first :: rest).map fun argument =>
    let checkOnly := argument.startsWith marker
    let name := if checkOnly then (argument.drop marker.length).toString else argument
    (name.toName, checkOnly)
  if modules.isEmpty then throw (IO.userError "expected one or more modules")
  let mapping : NameMap ImportArtifacts ←
    match Json.parse (← IO.FS.readFile mapFile) >>= fromJson? with
    | .ok mapping => pure mapping
    | .error message => throw (IO.userError message)
  for (name, _) in modules do
    unless mapping.contains name do throw (IO.userError s!"missing module {name}")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let roots := modules.toArray.filterMap fun (name, checkOnly) =>
    if checkOnly then none else some ({ module := name } : Import)
  let env ← importModules roots {} (loadExts := true) (arts := mapping)
  for (name, checkOnly) in modules do
    auditModule mapping env name includeDefinitions checkOnly
