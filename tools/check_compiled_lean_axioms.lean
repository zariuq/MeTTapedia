import Lean

/-! Audit the checked declarations in explicitly mapped Lean artifacts.
The artifact map is the one used by the paired source replay. Loading its
environment extensions enables Lean's compiled axiom index. Lean walks
the checked bodies when there is no indexed entry. `--include-definitions`
also audits executable evidence stored as definitions. A `--check-only`
argument verifies that the named artifact has no declarations of its own.
Its imports are loaded only if needed by a module whose declarations are
being audited. `--report-names` compares Lean's recorded axiom set with
paths through the actual checked declarations for selected exact names. -/

open Lean

private def standardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

private def auditedValue (includeDefinitions : Bool) : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => if includeDefinitions then some info.value else none
  | _ => none

private def declarationEdges (declaration : ConstantInfo) : Array Name :=
  match declaration with
  | .quotInfo _ => #[]
  | .inductInfo info => declaration.type.getUsedConstants ++ info.ctors.toArray
  | _ => declaration.type.getUsedConstants ++
      ((declaration.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]

private def pathTo (parents : NameMap Name) (name : Name) : List String := Id.run do
  let mut path := [name.toString]
  let mut node := name
  while let some parent := parents.find? node do
    path := parent.toString :: path
    node := parent
  return path

/-- Follow every reachable edge even when a mutually recursive family cycles.
    A missing body is not evidence that the route is axiom-free. -/
private def reachableAxioms (env : Environment) (root : Name) :
    Except Name (Array (List String) × Nat) := do
  let constants := env.checked.get
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut parents : NameMap Name := {}
  let mut queue := #[root]
  let mut index := 0
  let mut found : Array (List String) := #[]
  while index < queue.size do
    let name := queue[index]!
    index := index + 1
    let some declaration := constants.find? name | throw name
    if declaration matches .axiomInfo _ then found := found.push (pathTo parents name)
    for next in declarationEdges declaration do
      unless seen.contains next do
        seen := seen.insert next
        parents := parents.insert next name
        queue := queue.push next
  return (found, queue.size)

private unsafe def reportNames (mapping : NameMap ImportArtifacts) (moduleName : String)
    (names : List String) : IO Unit := do
  let owner := moduleName.toName
  unless mapping.contains owner do throw (IO.userError s!"missing module {owner}")
  if names.isEmpty then throw (IO.userError "expected one or more exact declaration names")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := owner }] {} (loadExts := true) (arts := mapping)
  let report : CoreM Unit := do
    let env := (← getEnv).setExporting false
    for text in names do
      let n := text.toName
      unless env.contains n do throwError "Declaration {n} is unavailable"
      let provider := (env.getModuleIdxFor? n).bind fun index =>
        env.allImportedModuleNames[index.toNat]?
      unless provider == some owner do throwError "Declaration {n} is not defined by {owner}"
      let recorded ← collectAxioms n
      let (paths, visited) ← match reachableAxioms env n with
        | .ok result => pure result
        | .error missing => throwError "Incomplete checked dependency walk for {n}: missing {missing}"
      IO.println <| (Json.mkObj [("name", toJson text),
        ("axioms", toJson (recorded.map Name.toString)),
        ("kernel", Json.mkObj [("paths", toJson paths), ("visited", toJson visited)])]).compress
  report.toIO' { fileName := moduleName, fileMap := default } { env }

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
  let mapping : NameMap ImportArtifacts ←
    match Json.parse (← IO.FS.readFile mapFile) >>= fromJson? with
    | .ok mapping => pure mapping
    | .error message => throw (IO.userError message)
  if first == "--report-names" then
    let moduleName :: names := rest | throw (IO.userError "expected a module and declaration names")
    return ← reportNames mapping moduleName names
  let includeDefinitions := first == "--include-definitions"
  let marker := "--check-only="
  let modules := (if includeDefinitions then rest else first :: rest).map fun argument =>
    let checkOnly := argument.startsWith marker
    let name := if checkOnly then (argument.drop marker.length).toString else argument
    (name.toName, checkOnly)
  if modules.isEmpty then throw (IO.userError "expected one or more modules")
  for (name, _) in modules do
    unless mapping.contains name do throw (IO.userError s!"missing module {name}")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let roots := modules.toArray.filterMap fun (name, checkOnly) =>
    if checkOnly then none else some ({ module := name } : Import)
  let env ← importModules roots {} (loadExts := true) (arts := mapping)
  for (name, checkOnly) in modules do
    auditModule mapping env name includeDefinitions checkOnly
