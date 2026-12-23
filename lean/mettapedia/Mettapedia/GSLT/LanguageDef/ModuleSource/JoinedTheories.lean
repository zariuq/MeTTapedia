module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
meta import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Reading a theory together with the theories of the files that it imports

`#module_theory "F.module" T` reads the theory `T()` of a file with the reader for sorts with parameters, which keeps
the judgments and inferences as typed declarations. It refuses two things that the pages about dependent type theory
use:

* the block `Formation { S : j; }`, which records that the judgment `j` states which terms of the sort `S` are well
  formed. It is an annotation: it declares no judgment and no inference;
* a theory of an imported file that is applied to an argument, as in `Structures(lean.LeanExt(lean.Lean()))`. It imports
  closed theories only, such as `lean.Lean()`.

`#joined_theory "F.module" T` reads the same files with the same reader, after two changes of the parsed text. The
theories of the imported files are put before those of the file, where `q.S`, for a file imported as `q`, becomes `S`.
The blocks `Formation` are left out. It defines `T.module` and `T.language`, as `#module_theory` does. Two theories with
one name are refused, so a name means the same theory before and after.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories

open Lean Elab Command
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

public meta section

/-- Whether a block is the annotation `Formation`. -/
private def annotates (s : Syntax) : Bool :=
  match s with
  | `(moduleBlock| Formation { $_:judgmentFormation* }) => true
  | _ => false

/-- The parsed text with `S` for `q.S`, where `q` is the name of an imported file, and without the annotations. -/
private partial def joined (qualifiers : List Name) (s : Syntax) : Syntax :=
  match s with
  | Syntax.node place kind parts =>
    let kept := parts.filter fun part => not (annotates part)
    Syntax.node place kind (kept.map (joined qualifiers))
  | Syntax.ident place raw (Name.str q word) resolved =>
    if qualifiers.contains q then Syntax.ident place raw (Name.mkSimple word) resolved else s
  | _ => s

/-- The theories of a file, after those of the files that it imports. -/
private partial def theories (path : System.FilePath) : CommandElabM (Ident × Array (TSyntax `moduleTheory)) := do
  let parsed ← ParametricCommands.readSyntax (← IO.FS.readFile path) path.toString
  let `(moduleFile| $imports:moduleImport* Module $m:ident { $own:moduleTheory* $_:moduleEntry }) := parsed
    | throwError "expected a module that ends with the theory it selects"
  let mut before := #[]
  let mut qualifiers := []
  for i in imports do
    let `(moduleImport| import $f:str as $q:ident) := i | throwErrorAt i "expected an import"
    before := before ++ (← theories ((path.parent.getD ".") / f.getString)).2
    qualifiers := q.getId :: qualifiers
  return (m, before ++ own.map fun t => ⟨joined qualifiers t.raw⟩)

private def nameOf : TSyntax `moduleTheory → CommandElabM Name
  | `(moduleTheory| Theory $n:ident ($_:moduleParam,*) { $_:moduleExpr }) => return n.getId
  | other => throwErrorAt other "expected a theory"

/-- `#joined_theory "F.module" T` defines `T.module` and `T.language`, the theory `T()` of the file and of the files
that it imports. -/
elab "#joined_theory " file:str chosen:ident : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let (m, all) ← theories path
  let names ← all.mapM nameOf
  unless names.toList.Nodup do throwErrorAt file "two theories have the same name"
  let source ← `(moduleFile| Module $m:ident { $all:moduleTheory* theory $chosen:ident () })
  let (_, data, library) ← ParametricCommands.project source
  let entry := mkIdent (chosen.getId ++ `module)
  let language := mkIdent (chosen.getId ++ `language)
  Commands.withNestingOf source do
    elabCommand (← `(def $entry : ParametricAssembly.Entry ParametricDeclarations.Batch := $data))
  elabCommand (← `(def $language : Except String ParametricDecode.Context :=
    Except.map ParametricAssembly.Export.declarations (ParametricDeclarations.read $library $entry)))

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
