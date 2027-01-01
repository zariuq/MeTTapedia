module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
meta import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Reading a chosen theory of a module file

`#module_file` reads the theory that a file selects at its end. A file can contain more: a page about a logic, for
example, selects the logic, and shows in a later theory how it is used.

`#module_theory "F.module" T` reads the theory `T()` of the file in place of the selected one. It defines `T.module`,
the declarations of the theory and of the theories that it extends, and `T.language`, what the loader reads from them.
Both are the same data that `#module_file` would give if the file ended in `theory T()`.
`T.strategies` keeps the file’s local blocks with their original targets.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands

open Lean Elab Command
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

public meta section

/-- The file with `theory T()` as the theory that it selects. -/
private def select (file : TSyntax `moduleFile) (chosen : Ident) : MacroM (TSyntax `moduleFile) := do
  let `(moduleFile| $imports:moduleImport* Module $m:ident { $theories:moduleTheory* $ss:moduleStrategy* $_:moduleEntry }) := file
    | Macro.throwErrorAt file "expected a module that ends with the theory it selects"
  `(moduleFile| $imports:moduleImport* Module $m:ident { $theories:moduleTheory* $ss:moduleStrategy* theory $chosen:ident () })

/-- `#module_theory "F.module" T` defines `T.module` and `T.language`, the theory `T()` of the file. -/
elab "#module_theory " file:str chosen:ident : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let parsed ← ParametricCommands.readSyntax (← IO.FS.readFile path) path.toString
  let (_, data, library) ← ParametricCommands.project (← liftMacroM (select parsed chosen))
  let entry := mkIdent (chosen.getId ++ `module)
  let language := mkIdent (chosen.getId ++ `language)
  Commands.withNestingOf parsed do
    elabCommand (← `(def $entry : ParametricAssembly.Entry ParametricDeclarations.Batch := $data))
  Commands.elabStrategies chosen.getId parsed
  elabCommand (← `(def $language : Except String ParametricDecode.Context :=
    Except.map ParametricAssembly.Export.declarations (ParametricDeclarations.read $library $entry)))

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
