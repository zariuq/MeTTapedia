import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! File loading reuses the existing module parser and elaborator. Imports are
loaded in dependency order. Cycles and conflicting module names are diagnosed
before a dependent module is elaborated. -/

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

open Lean Elab Command
open Commands

private partial def load (path : System.FilePath) (active : List String)
    (loaded : List (String × Name)) : CommandElabM (Name × List (String × Name)) := do
  let resolved ← IO.FS.realPath path
  let key := resolved.toString
  if let some name := loaded.lookup key then return (name,loaded)
  if active.contains key then throwError "cyclic module import: {key}"
  let moduleSyntax ← readModuleSyntax (← IO.FS.readFile resolved) key
  let `(moduleFile| $imports:moduleImport* Module $name:ident { $_theories:moduleTheory* $[$_entry:moduleEntry]? }) := moduleSyntax
    | throwError "invalid module declaration in {key}"
  if loaded.any (fun entry => entry.2 == name.getId) then
    throwError "conflicting module name {name.getId} in {key}"
  let mut current := loaded
  for declaration in imports do
    let `(moduleImport| import $file:str as $_qualifier:ident) := declaration
      | throwError "invalid module import in {key}"
    let child := resolved.parent.getD "." / file.getString
    let (_, next) ← load child (key :: active) current
    current := next
  elabModuleFile (resolved.fileName.getD key) moduleSyntax
  pure (name.getId,(key,name.getId) :: current)

syntax (name := moduleTreeCommand) "#module_tree " str " as " ident : command

@[command_elab moduleTreeCommand] def elabModuleTree : CommandElab := fun stx => do
  let `(command| #module_tree $file:str as $exportId:ident) := stx | throwUnsupportedSyntax
  let source := System.FilePath.mk (← getFileName)
  let (name,_) ← load (source.parent.getD "." / file.getString) [] []
  let currentNamespace ← getCurrNamespace
  for field in [`module, `library, `language] do
    let target := mkIdent (exportId.getId ++ field)
    let value := mkIdent (currentNamespace ++ name ++ field)
    elabCommand (← `(def $target := $value))

end Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
