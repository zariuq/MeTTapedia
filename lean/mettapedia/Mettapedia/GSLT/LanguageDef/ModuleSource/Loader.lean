import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Loading .module import graphs

Each import is resolved from its parent's directory first. An optional
list of roots supplies files absent from that directory. The loader
rejects multiple distinct external matches. A diamond shares its
canonical file; a cycle or conflicting module name is an error.

A module term retains its written imports. When distinct parents use
the same spelling for different files, the library supplies linked copies
of dependencies with distinct keys for just those edges.
-/
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
open Lean Elab Command
open Commands

private def metadata? (p : System.FilePath) : IO (Option IO.FS.Metadata) := do
  try return some (← p.metadata)
  catch
    | .noFileOrDirectory .. => return none
    | e => throw e

/-- Distinct search roots may resolve to the same canonical file. Missing
imports go through the ordinary filesystem read with their sibling path. -/
def importPath (parent : System.FilePath) (file : String) (roots : List System.FilePath) : IO System.FilePath := do
  let localPath := parent / file
  if roots.isEmpty || (System.FilePath.mk file).isAbsolute then return localPath
  if (← metadata? localPath).isSome then return localPath
  let mut candidates : Array System.FilePath := #[]
  for r in roots do
    let candidate := r / file
    if let some m ← metadata? candidate then
      if m.type == .file then
        let actual ← IO.FS.realPath candidate
        unless candidates.contains actual do candidates := candidates.push actual
  match candidates.toList with
  | [] => return localPath
  | [actual] => return actual
  | paths => throw (IO.userError s!"ambiguous module import \"{file}\" from {parent}: {", ".intercalate (paths.map (·.toString))}")

private structure Edge where
  file : String
  qualifier : String
  child : Name

private structure Loaded where
  path : String
  id : Name
  imports : List Edge

/-- Already loaded nodes occur before their own dependencies in this list. -/
private def reachable (all : List Loaded) (direct : List Edge) : List Loaded := Id.run do
  let mut needed := direct.map (·.child)
  let mut result := #[]
  for n in all do
    if needed.contains n.id then
      result := result.push n
      needed := n.imports.map (·.child) ++ needed
  return result.toList

/-- Use a prefix disjoint from every written or previously assigned key.
Each update extends the old prefix, keeping earlier strings excluded. -/
private def freshPrefix (links : List Edge) : String :=
  links.foldl (fun p e => if e.file.startsWith p then e.file ++ "/" else p) "@module/"

/-- Ordinary graphs retain the existing library term. Conflicting raw
spellings are resolved using the actual parent edge. Root import keys
remain the ones in the authored module. -/
private def libraryFor (direct : List Edge) (loaded : List Loaded) : CommandElabM (TSyntax `term) := do
  let ns ← getCurrNamespace
  let nodes := reachable loaded direct
  let edges := direct ++ nodes.flatMap (·.imports)
  let mut seen : Std.HashMap String Name := ∅
  let mut clashes : Std.HashSet String := ∅
  for e in edges do
    match seen[e.file]? with
    | some n => if n != e.child then clashes := clashes.insert e.file
    | none => seen := seen.insert e.file e.child
  if clashes.isEmpty then
    return ← moduleLibraryTerm (direct.toArray.map (fun e => (e.file,ns ++ e.child)))
  let pre := freshPrefix edges
  let aliases := nodes.zipIdx.map fun (n,i) => (n.id,pre ++ toString i)
  let keyFor (e : Edge) : CommandElabM String := do
    if !clashes.contains e.file || direct.any (fun d => d.file == e.file && d.child == e.child) then return e.file
    let some k := aliases.lookup e.child | throwError "unresolved module {e.child}"
    return k
  let mut entries := #[]
  let mut emitted : Std.HashSet String := ∅
  for e in edges do
    let key ← keyFor e
    unless emitted.contains key do
      let some node := nodes.find? (·.id == e.child) | throwError "unresolved module {e.child}"
      let raw := mkCIdent (ns ++ node.id ++ `module)
      let mut imports := #[]
      let mut changed := false
      for dep in node.imports do
        let linked ← keyFor dep
        changed := changed || linked != dep.file
        imports := imports.push (← `(term| Mettapedia.GSLT.LanguageDef.ModuleSource.Import.mk $(quote linked) $(quote dep.qualifier)))
      let value ← if changed then
        `(term| ({ $raw with imports := [$imports,*] } : Mettapedia.GSLT.LanguageDef.ModuleSource.Module))
        else `(term| $raw)
      entries := entries.push (← `(term| ($(quote key), $value)))
      emitted := emitted.insert key
  `(term| [$entries,*])

private partial def load (path : System.FilePath) (roots : List System.FilePath)
    (active : List (String × Name)) (loaded : List Loaded) : CommandElabM (Name × List Loaded) := do
  let resolved ← IO.FS.realPath path
  let key := resolved.toString
  if let some n := loaded.find? (·.path == key) then return (n.id,loaded)
  if active.any (·.1 == key) then throwError "cyclic module import: {key}"
  let moduleSyntax ← readModuleSyntax (← IO.FS.readFile resolved) key
  let `(moduleFile| $imports:moduleImport* Module $name:ident { $_theories:moduleTheory* $_:moduleStrategy* $[$_entry:moduleEntry]? }) := moduleSyntax
    | throwError "invalid module declaration in {key}"
  if loaded.any (·.id == name.getId) || active.any (·.2 == name.getId) then
    throwError "conflicting module name {name.getId} in {key}"
  let mut current := loaded
  let mut edges := #[]
  for declaration in imports do
    let `(moduleImport| import $file:str as $qualifier:ident) := declaration
      | throwError "invalid module import in {key}"
    let child ← importPath (resolved.parent.getD ".") file.getString roots
    let (dep,next) ← load child roots ((key,name.getId) :: active) current
    current := next
    edges := edges.push ⟨file.getString,qualifier.getId.toString,dep⟩
  let direct := edges.toList
  elabModuleFile (resolved.fileName.getD key) moduleSyntax (some (← libraryFor direct current))
  return (name.getId,⟨key,name.getId,direct⟩ :: current)

/-- Load the root and its dependencies in the current Lean namespace. -/
def loadTree (path : System.FilePath) (roots : List System.FilePath := []) : CommandElabM Name :=
  Prod.fst <$> load path roots [] []

syntax (name := moduleTreeCommand) "#module_tree " str " as " ident (" using " "[" str,* "]")? : command

@[command_elab moduleTreeCommand] def elabModuleTree : CommandElab := fun stx => do
  let `(command| #module_tree $file:str as $exportId:ident $[using [$roots:str,*]]?) := stx | throwUnsupportedSyntax
  let source := System.FilePath.mk (← getFileName)
  let dir := source.parent.getD "."
  let search := roots.toList.flatMap fun rs => rs.getElems.toList.map (fun p => dir / p.getString)
  let name ← loadTree (dir / file.getString) search
  let currentNamespace ← getCurrNamespace
  for field in [`module, `library, `language, `operations, `lexical, `relations, `strategies, `document] do
    let target := mkIdent (exportId.getId ++ field)
    let value := mkIdent (currentNamespace ++ name ++ field)
    elabCommand (← `(def $target := $value))

end Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
