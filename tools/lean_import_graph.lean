module

public import Lean
import Lean.Elab.ParseImportsFast
import Lake.Build.Trace
meta import Lake.Build.Trace
import all Lean.Elab.Idbg

public section

set_option autoImplicit false

open Lean System

/-- Each import is an occurrence: an ordinary and a meta import may name the same module. -/
structure SnapshotImport where
  «module» : String
  order : Nat
  isExported : Bool
  isMeta : Bool
  importAll : Bool
  deriving ToJson

structure SnapshotModule where
  name : String
  relative : String
  object : String
  imports : Array String
  importEdges : Array SnapshotImport
  moduleSystem : Bool
  deriving ToJson

private structure ImportRequest where
  searchPath : String
  sourceOnly : List String
  sources : List String
  /-- Additional roots known from the Lake build receipt. -/
  roots : Option (List String) := none
  objectOverrides : Option (List (String × String)) := none
  /-- During repair planning, report unavailable objects alongside the headers that import them. -/
  reportMissing : Option Bool := none
  deriving FromJson

private def readJsonValue {α : Type} [FromJson α] (encoded : String) : IO α :=
  match Json.parse encoded >>= fromJson? with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def readRequest : List String → IO ImportRequest
  | ["--request", path] => do
    readJsonValue (← IO.FS.readFile path)
  | searchPath :: "--from-source" :: encoded :: sources => do
    return { searchPath, sourceOnly := ← readJsonValue encoded, sources }
  | searchPath :: sources => pure { searchPath, sourceOnly := [], sources }
  | [] => throw (IO.userError "expected an import search path and Lean source files")

/- Keep only the header across reads. Both strings are serialized before the
compacted region is released. The traversal needs the original Name components,
including escaped dots and numeric components, to resolve the next object. -/
@[noinline] private def packHeader (name : Name) (path : FilePath) :
    IO (String × String × CompactedRegion) := do
  let (data, region) ← readModuleData path
  let row : SnapshotModule := {
    name := name.toString
    relative := (modToFilePath (FilePath.mk ".") name "olean").toString
    object := path.toString
    imports := data.imports.map (·.module.toString)
    importEdges := data.imports.mapIdx fun order entry =>
      ⟨entry.module.toString, order, entry.isExported, entry.isMeta, entry.importAll⟩
    moduleSystem := data.isModule }
  return ((toJson row).compress, (Json.arr (data.imports.map (Idbg.nameToJson ·.module))).compress, region)

private def readHeader (name : Name) (path : FilePath) : IO (String × List Name) := do
  let (row, names, region) ← packHeader name path
  unsafe region.free
  let imports ← IO.ofExcept do
    let xs ← (← Json.parse names).getArr?
    xs.toList.mapM Idbg.nameFromJson?
  return (row, imports)

@[noinline] private unsafe def packDirectAliases (path : FilePath) : IO (String × CompactedRegion) := do
  let (data, region) ← readModuleData path
  let entries := (data.entries.find? (fun row => row.1 == aliasExtension.name)).map Prod.snd
  let pairs := entries.getD #[] |>.map fun entry =>
    let (alias, target) : AliasEntry := unsafeCast entry
    Json.arr #[Idbg.nameToJson alias, Idbg.nameToJson target]
  return ((Json.arr pairs).compress, region)

private def readDirectAliases (path : FilePath) : IO Json := do
  let (pairs, region) ← unsafe packDirectAliases path
  unsafe region.free
  IO.ofExcept (Json.parse pairs)

/-- Identify sources that only introduce names through ordinary export commands. -/
private def isExportForwarder (env : Environment) (path : String) : IO Bool := do
  let input := Parser.mkInputContext (← IO.FS.readFile (FilePath.mk path)) path
  let (_, header, messages) ← Parser.parseHeader input
  if messages.hasErrors then return false
  let mut cursor := header
  let mut depth := 0
  let mut hasExport := false
  repeat
    let (command, next, errors) := Parser.parseCommand input { env, options := {} } cursor messages
    if errors.hasErrors then return false
    if command.isOfKind ``Parser.Command.eoi then return hasExport && depth == 0
    if next.pos.byteIdx <= cursor.pos.byteIdx then return false
    if command.isOfKind ``Parser.Command.namespace then
      depth := depth + 1
    else if command.isOfKind ``Parser.Command.end then
      if depth == 0 then return false
      depth := depth - 1
    else if command.isOfKind ``Parser.Command.export then
      hasExport := true
    else if !command.isOfKind ``Parser.Command.moduleDoc then
      return false
    cursor := next
  return false

/-- Read the same import headers and compiled import names that Lean uses. -/
def main (args : List String) : IO Unit := do
  if args == ["--stdin-header"] then
    let header ← Lean.parseImports' (← (← IO.getStdin).readToEnd) "<stdin>"
    IO.println (toJson header).compress
    return
  if args == ["--path-names"] then
    let rows : Array (Array String) ← readJsonValue (← (← IO.getStdin).readToEnd)
    let names := rows.map fun parts => (parts.foldl Name.str .anonymous).toString
    IO.println (toJson names).compress
    return
  if let "--header-ends" :: paths := args then
    let positions ← paths.mapM fun (path : String) => do
      let input := Parser.mkInputContext (← IO.FS.readFile (FilePath.mk path)) path
      let (_, state, messages) ← Parser.parseHeader input
      if messages.hasErrors then
        throw (IO.userError s!"could not parse import header of {path}")
      return state.pos.byteIdx
    IO.println (toJson positions).compress
    return
  if let "--export-forwarders" :: paths := args then
    let env ← mkEmptyEnvironment
    let forwarders ← paths.mapM (isExportForwarder env)
    IO.println (toJson forwarders).compress
    return
  if let "--direct-aliases" :: paths := args then
    let aliases ← paths.mapM (readDirectAliases ∘ FilePath.mk)
    IO.println (toJson aliases).compress
    return
  if let "--lake-source-hashes" :: paths := args then
    let hashes ← paths.mapM fun path => toString <$> Lake.computeTextFileHash (FilePath.mk path)
    IO.println (toJson hashes).compress
    return
  let request ← readRequest args
  let reportMissing := request.reportMissing.getD false
  let sourceOnly := request.sourceOnly.foldl (fun (names : NameSet) name => names.insert name.toName) {}
  let objects := (request.objectOverrides.getD []).foldl (fun (paths : NameMap FilePath) (name, path) =>
    paths.insert name.toName ⟨path⟩) {}
  let roots := if request.searchPath.isEmpty then [] else SearchPath.parse request.searchPath
  searchPathRef.set (roots ++ (← getBuiltinSearchPath (← findSysroot)))
  let mut pending : List (Name × String) := (request.roots.getD []).map (fun n => (n.toName, "requested root"))
  for source in request.sources do
    let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile source) source
    if messages.hasErrors then
      throw (IO.userError s!"could not parse import header of {source}")
    pending := (imports.toList.map fun imported => (imported.module, source)) ++ pending
  let mut modules : Array String := #[]
  let mut missing : Array String := #[]
  let mut visited : NameSet := {}
  while let (name, importer) :: rest := pending do
    pending := rest
    if visited.contains name || sourceOnly.contains name then
      continue
    visited := visited.insert name

    let path ← match objects.find? name with
        | some object => pure object
        | none =>
          if reportMissing then
            let some path ← (← searchPathRef.get).findWithExt "olean" name
              | missing := missing.push name.toString; continue
            pure path
          else
            try findOLean name catch error => throw (IO.userError s!"{importer} imports {name}: {error}")
    if reportMissing && !(← path.pathExists) then
      missing := missing.push name.toString
      continue
    let (row, imports) ← try
      readHeader name path
    catch error =>
      throw (IO.userError s!"{importer} imports {name}: {error}")
    let importerName := name.toString
    pending := (imports.map fun imported => (imported, importerName)) ++ pending
    modules := modules.push row
  let rows := "[" ++ String.intercalate "," modules.toList ++ "]"
  if reportMissing then
    IO.println ("{\"missing\":" ++ (toJson missing).compress ++ ",\"modules\":" ++ rows ++ "}")
  else IO.println rows
