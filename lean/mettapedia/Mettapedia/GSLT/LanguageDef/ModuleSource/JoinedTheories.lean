module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
meta import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Reading a theory together with the theories of the files that it imports

`#module_theory "F.module" T` reads the theory `T()` of a file with the reader for sorts with parameters, which keeps
the judgments and inferences as typed declarations. Some files additionally annotate which
judgments state that a sort is well formed, or apply imported theories to arguments.

`#joined_theory "F.module" T` gathers the imported declarations before reading the selected theory.
A qualified name `q.S` becomes `S` when `q` names an imported file. Two theories with one name
are refused. Formation annotations are left out of the rule projection. As for `#module_theory`,
`T.strategies` records the local declarations of the requested file. An import supplies a theory
without imposing the supplier's search order on its caller.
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
private partial def theories (path : System.FilePath) :
    CommandElabM (Ident × Array (TSyntax `moduleTheory) × Array (TSyntax `moduleStrategy)) := do
  let parsed ← ParametricCommands.readSyntax (← IO.FS.readFile path) path.toString
  let `(moduleFile| $imports:moduleImport* Module $m:ident { $own:moduleTheory* $ss:moduleStrategy* $_:moduleEntry }) :=
      parsed
    | throwError "expected a module that ends with the theory it selects"
  let mut before := #[]
  let mut qualifiers := []
  for i in imports do
    let `(moduleImport| import $f:str as $q:ident) := i | throwErrorAt i "expected an import"
    let (_, imported, _) ← theories ((path.parent.getD ".") / f.getString)
    before := before ++ imported
    qualifiers := q.getId :: qualifiers
  return (m, before ++ own.map (fun t => ⟨joined qualifiers t.raw⟩), ss)

private def nameOf : TSyntax `moduleTheory → CommandElabM Name
  | `(moduleTheory| Theory $n:ident ($_:moduleParam,*) { $_:moduleExpr }) => return n.getId
  | other => throwErrorAt other "expected a theory"

/-- `#joined_theory "F.module" T` defines `T.module` and `T.language`, the theory `T()` of the file and of the files
that it imports. -/
elab "#joined_theory " file:str chosen:ident : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let (m, all, ss) ← theories path
  let names ← all.mapM nameOf
  unless names.toList.Nodup do throwErrorAt file "two theories have the same name"
  let source ← `(moduleFile| Module $m:ident { $all:moduleTheory* $ss:moduleStrategy* theory $chosen:ident () })
  let (_, data, library) ← ParametricCommands.project source
  let entry := mkIdent (chosen.getId ++ `module)
  let language := mkIdent (chosen.getId ++ `language)
  Commands.withNestingOf source do
    elabCommand (← `(def $entry : ParametricAssembly.Entry ParametricDeclarations.Batch := $data))
  Commands.elabStrategies chosen.getId source
  elabCommand (← `(def $language : Except String ParametricDecode.Context :=
    Except.map ParametricAssembly.Export.declarations (ParametricDeclarations.read $library $entry)))

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
