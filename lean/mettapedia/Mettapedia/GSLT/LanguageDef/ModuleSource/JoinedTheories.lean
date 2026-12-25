module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
meta import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Reading a theory together with the theories of the files that it imports

`#module_theory "F.module" T` reads the theory `T()` of a file with the reader for sorts with parameters, which keeps
the judgments and inferences as typed declarations. It refuses three things that the pages of the library use:

* the block `Formation { S : j; }`, which records that the judgment `j` states which terms of the sort `S` are well
  formed. It is an annotation: it declares no judgment and no inference;
* a theory of an imported file that is applied to an argument, as in `Structures(lean.LeanExt(lean.Lean()))`. It imports
  closed theories only, such as `lean.Lean()`;
* the block `Strategy N for T { Given { j(x, _); } … }`, which says how a program asks the judgments of a theory: which
  arguments it knows, whether it wants one answer or all, and how long it follows an inference before it tries the next
  one as well. It can also name the constructors that write numbers and the judgments that a machine answers by its own
  arithmetic. It changes nothing in what can be derived. The words of this block belong to the namespace of this file,
  which is opened with `open scoped` before such a file is read.

`#joined_theory "F.module" T` reads the same files with the same reader, after two changes of the parsed text. The
theories of the imported files are put before those of the file, where `q.S`, for a file imported as `q`, becomes `S`.
The blocks `Formation` and `Strategy` are left out. It defines `T.module` and `T.language`, as `#module_theory` does.
Two theories with one name are refused, so a name means the same theory before and after.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories

open Lean Elab Command
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

/-! ## How a program asks -/

declare_syntax_cat askedArgument
declare_syntax_cat askedRow
scoped syntax ident : askedArgument
scoped syntax "_" : askedArgument
/-- The arguments of a judgment that are known when it is asked. The others are written `_`. -/
scoped syntax ident "(" askedArgument,* ")" ";" : askedRow
scoped syntax &"first" : fallbackWordItem
/-- How long an inference is followed before the next one is tried as well. -/
scoped syntax num : localWordItem

declare_syntax_cat digitForm
declare_syntax_cat computedArgument
declare_syntax_cat computedRow
/-- A constructor that writes numbers, in brackets if it has no argument. -/
scoped syntax "(" ident ")" ";" : digitForm
scoped syntax ident ";" : digitForm
scoped syntax askedArgument : computedArgument
scoped syntax "(" ident ident+ ")" : computedArgument
/-- A judgment about numbers and the operation that answers it. The operation takes the variables of the known
arguments, in the order in which they are written, and finds those that are written `_`. -/
scoped syntax ident "(" computedArgument,* ")" &"by" ident ";" : computedRow
scoped syntax &"Strategy" ident &"for" ident "{" &"Given" "{" askedRow* "}"
  (atomic(&"Digits" "{") digitForm* "}" &"Arithmetic" "{" computedRow* "}")? localWordRow* "}" : moduleStrategy

/-! ## Reading -/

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
  let `(moduleFile| $imports:moduleImport* Module $m:ident { $own:moduleTheory* $_:moduleStrategy* $_:moduleEntry }) :=
      parsed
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
