module

public import Lean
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

/-- Read the same import headers and compiled import names that Lean uses. -/
def main (args : List String) : IO Unit := do
  if args == ["--path-names"] then
    let rows : Array (Array String) ← readJsonValue (← (← IO.getStdin).readToEnd)
    let names := rows.map fun parts => (parts.foldl Name.str .anonymous).toString
    IO.println (toJson names).compress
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
