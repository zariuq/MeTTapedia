import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

/-!
# `.module` text in Lean

The `.module` format is Lean syntax here, as in Adam Dingle's Natural Lean: its declarations are
scoped syntax categories, and a module written in a Lean file, or read from a `.module` file, elaborates
to `ModuleSource.Module` data and to its `LanguageDef`. Rows inside blocks are the rows of
`languageDef!`, written the same way.

- `Module X { … }` in a Lean file defines `X.module`, `X.library`, `X.language` and `X.relations`, the
  signatures inferred for the relations its premises query;
- `#module import "…" as u Module X { … }` does the same for a module with imports;
- `#module_file "path/X.module"` reads a file, `import` lines included, and defines the same;
- `import "UnivAlg.module" as u` makes `u.T` name the theory `T` of the module read from a file
  named `UnivAlg.module`, which must already be defined, by `#module_file` or `#module_tree`; a
  module written in Lean, `Module X { … }`, counts as read from `X.module`.

The words of the format (`Module`, `Theory`, `Types`, …) are not reserved, so names such as
Mathlib's `Module` keep working in files that import this one. A `.module` file is read with the
format's own tokens alone, as its grammar `metta/gslt/module/module_v1.cf` reads it: a word is a
name unless the format reserves it, so words that only Lean reserves, such as `prefix` or `Type`,
are names there.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

open Lean Elab Command Term Meta
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

declare_syntax_cat moduleSortRow
declare_syntax_cat moduleExport
declare_syntax_cat moduleReplacement
declare_syntax_cat moduleEquation
declare_syntax_cat moduleRewrite
declare_syntax_cat moduleBlock
declare_syntax_cat moduleExpr
declare_syntax_cat moduleParam
declare_syntax_cat moduleTheory
declare_syntax_cat moduleImport
declare_syntax_cat moduleEntry
declare_syntax_cat moduleFile
declare_syntax_cat moduleInductiveTerm
declare_syntax_cat moduleInductiveBinder
declare_syntax_cat moduleInductiveConstructor
declare_syntax_cat moduleInductiveFamily

scoped syntax:max ident : moduleInductiveTerm
scoped syntax:max "(" moduleInductiveTerm ")" : moduleInductiveTerm
scoped syntax:70 moduleInductiveTerm:70 moduleInductiveTerm:71 : moduleInductiveTerm
scoped syntax:30 moduleInductiveTerm:31 "->" moduleInductiveTerm:30 : moduleInductiveTerm
scoped syntax ident ":" moduleInductiveTerm : moduleInductiveBinder
scoped syntax ident "(" moduleInductiveBinder,* ")" ":" moduleInductiveTerm ";" : moduleInductiveConstructor
scoped syntax ident "parameters" "(" moduleInductiveBinder,* ")"
  "indices" "(" moduleInductiveBinder,* ")" ":" moduleInductiveTerm
  "{" moduleInductiveConstructor* "}" : moduleInductiveFamily
scoped syntax "Inductives" "{" moduleInductiveFamily* "}" : moduleBlock

scoped syntax ident ";" : moduleExport
scoped syntax ident "=>" ident ";" : moduleExport

scoped syntax ident "=>" langDefTermDecl : moduleReplacement

scoped syntax langDefPattern "==" langDefPattern ";" : moduleEquation
scoped syntax "if" sepBy1(langDefPremise, ",") "then" langDefPattern "==" langDefPattern ";" : moduleEquation

scoped syntax ident ":" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax ident ":" "if" sepBy1(langDefPremise, ",") "then" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax langDefRewriteDecl : moduleRewrite
scoped syntax langDefEquationDecl : moduleEquation

scoped syntax ident ";" : moduleSortRow
scoped syntax ident "=" ident ";" : moduleSortRow

scoped syntax "Types" "{" moduleSortRow* "}" : moduleBlock
scoped syntax "Exports" "{" moduleExport* "}" : moduleBlock
scoped syntax "Terms" "{" langDefTermDecl* "}" : moduleBlock
scoped syntax "Replacements" "{" moduleReplacement* "}" : moduleBlock
scoped syntax "Equations" "{" moduleEquation* "}" : moduleBlock
scoped syntax "Rewrites" "{" moduleRewrite* "}" : moduleBlock

scoped syntax:max ident : moduleExpr
scoped syntax:max ident "(" moduleExpr,* ")" : moduleExpr
scoped syntax:max "{" moduleExpr "}" : moduleExpr
scoped syntax:max "(" moduleExpr ")" : moduleExpr
scoped syntax:max moduleBlock+ : moduleExpr
scoped syntax:50 moduleExpr:50 moduleBlock+ : moduleExpr
scoped syntax:10 moduleExpr:10 " \\/ " moduleExpr:11 : moduleExpr
scoped syntax:0 "let" ident "=" moduleExpr "in" moduleExpr : moduleExpr

scoped syntax ident ":" ident : moduleParam
scoped syntax "Theory" ident "(" moduleParam,* ")" "{" moduleExpr "}" : moduleTheory
scoped syntax "import" str "as" ident : moduleImport
scoped syntax "theory" ident "(" moduleExpr,* ")" : moduleEntry
scoped syntax moduleImport* "Module" ident "{" moduleTheory* (moduleEntry)? "}" : moduleFile

/-! ## From syntax to data -/

private def str (text : String) : Term := ⟨Syntax.mkStrLit text⟩

private def pathOf (qualified : Name) : List String := qualified.components.map (·.toString (escape := false))

private def pathTerm (qualified : Name) : MacroM Term := do
  let parts := (pathOf qualified).map str
  `([$(parts.toArray),*])

private def listTerm (items : Array Term) : MacroM Term := `([$items,*])

/-- The label of a constructor row declared bare, `![bare]` among its words. -/
private def declaredBareLabel : TSyntax `langDefTermDecl → Option String
  | `(langDefTermDecl| $label:str . $_:langDefTermParam,* |- $_:langDefSyntaxAtom* : $_:ident
      ![ $words:ident,* $[$_:str]? ] ;) =>
      if words.getElems.any (·.getId.toString == "bare") then some label.getString else none
  | `(langDefTermDecl| $label:ident . $_:langDefTermParam,* |- $_:langDefSyntaxAtom* : $_:ident
      ![ $words:ident,* $[$_:str]? ] ;) =>
      if words.getElems.any (·.getId.toString == "bare") then some (label.getId.toString (escape := false)) else none
  | _ => none

/-- The rows of one fragment, through `languageDef!`. -/
private def fragment (termRows : Array (TSyntax `langDefTermDecl)) (equationRows : Array (TSyntax `langDefEquationDecl))
    (rewriteRows : Array (TSyntax `langDefRewriteDecl)) : MacroM Term :=
  `(languageDef! {
      name : "fragment"
      types { }
      terms { $termRows:langDefTermDecl* }
      equations { $equationRows:langDefEquationDecl* }
      rewrites { $rewriteRows:langDefRewriteDecl* }
    })

/-- At most this many rows of a block are written in one declaration. -/
def rowsPerPart : Nat := 256

/-- The declaration of the `index`-th part of the module `base`: `base.module.part0`, … -/
def partName (base : Name) (index : Nat) : Name := base ++ `module ++ Name.mkSimple s!"part{index}"

/-- The state of expanding a module. Equations are numbered within their theory (`owner`), `numbered`
so far. With `split`, the rows of a block of more than `rowsPerPart` rows are set aside, in order, as
`parts`: fragments declared on their own, so that each declaration of a large module stays small enough
to compile. -/
structure Expansion where
  base : Name
  split : Bool
  owner : String
  numbered : Nat := 0
  parts : Array Term := #[]

abbrev Expand := StateT Expansion MacroM

private def nextEquation : Expand Ident := do
  let state ← get
  set { state with numbered := state.numbered + 1 }
  pure (mkIdent (Name.mkSimple s!"{state.owner}:equation:{state.numbered}"))

private def equationRow : TSyntax `moduleEquation → Expand (TSyntax `langDefEquationDecl)
  | `(moduleEquation| $left:langDefPattern == $right:langDefPattern ;) => do
      let label ← nextEquation
      `(langDefEquationDecl| $label:ident . |- $left:langDefPattern = $right:langDefPattern ;)
  | `(moduleEquation| if $premises:langDefPremise,* then $left:langDefPattern == $right:langDefPattern ;) => do
      let label ← nextEquation
      `(langDefEquationDecl| $label:ident . $[$premises.getElems:langDefPremise],* |-
          $left:langDefPattern = $right:langDefPattern ;)
  | `(moduleEquation| $row:langDefEquationDecl) => pure row
  | other => Macro.throwErrorAt other "unsupported equation"

private def rewriteRow : TSyntax `moduleRewrite → MacroM (TSyntax `langDefRewriteDecl)
  | `(moduleRewrite| $label:ident : $left:langDefPattern ~> $right:langDefPattern ;) =>
      `(langDefRewriteDecl| $label:ident . |- $left:langDefPattern ~> $right:langDefPattern ;)
  | `(moduleRewrite| $label:ident : if $premises:langDefPremise,* then $left:langDefPattern ~> $right:langDefPattern ;) =>
      `(langDefRewriteDecl| $label:ident . $[$premises.getElems:langDefPremise],* |-
          $left:langDefPattern ~> $right:langDefPattern ;)
  | `(moduleRewrite| $row:langDefRewriteDecl) => pure row
  | other => Macro.throwErrorAt other "unsupported rewrite"

/-- A type row: a sort of the abstract syntax, or a sort with a carrier. The builtin carriers are named as
CeTTa's core names them (`String`, `Int`, `Bool`), the token carriers as `languageDef!` names them. -/
private def sortRow : TSyntax `moduleSortRow → MacroM Term
  | `(moduleSortRow| $sort:ident ;) => `(TypeDecl.mk $(str sort.getId.toString) CarrierKind.ast)
  | `(moduleSortRow| $sort:ident = $carrier:ident ;) => do
      let kind ← match carrier.getId.toString with
        | "String" => `(CarrierKind.builtinString)
        | "Int" => `(CarrierKind.builtinInt)
        | "Bool" => `(CarrierKind.builtinBool)
        | "label" => `(CarrierKind.tokenLabel)
        | "raw" => `(CarrierKind.tokenRaw)
        | "proofTok" => `(CarrierKind.tokenProof)
        | "path" => `(CarrierKind.tokenPath)
        | other => Macro.throwErrorAt carrier s!"the carrier `{other}` needs an explicit interpretation"
      `(TypeDecl.mk $(str sort.getId.toString) $kind)
  | other => Macro.throwErrorAt other "unsupported type row"

private def exportRow : TSyntax `moduleExport → MacroM Term
  | `(moduleExport| $sort:ident ;) => `(ModuleSource.mkExport $(str sort.getId.toString) none)
  | `(moduleExport| $sort:ident => $target:ident ;) =>
      `(ModuleSource.mkExport $(str sort.getId.toString) (some $(str target.getId.toString)))
  | other => Macro.throwErrorAt other "unsupported export"

private def replacementRow : TSyntax `moduleReplacement → MacroM Term
  | `(moduleReplacement| $old:ident => $declaration:langDefTermDecl) => do
      let rows ← fragment #[declaration] #[] #[]
      `(ModuleSource.mkReplacement $(str old.getId.toString) (ModuleSource.singleRule (LanguageDef.terms $rows)))
  | other => Macro.throwErrorAt other "unsupported replacement"

private partial def inductiveTerm : TSyntax `moduleInductiveTerm → MacroM Term
  | `(moduleInductiveTerm| $label:ident) => `(InductiveSyntax.Term.name $(str label.getId.toString))
  | `(moduleInductiveTerm| ($inner:moduleInductiveTerm)) => inductiveTerm inner
  | `(moduleInductiveTerm| $domain:moduleInductiveTerm -> $codomain:moduleInductiveTerm) => do
      `(InductiveSyntax.Term.arrow $(← inductiveTerm domain) $(← inductiveTerm codomain))
  | `(moduleInductiveTerm| $function:moduleInductiveTerm $argument:moduleInductiveTerm) => do
      `(InductiveSyntax.Term.app $(← inductiveTerm function) $(← inductiveTerm argument))
  | other => Macro.throwErrorAt other "unsupported inductive term"

private def inductiveBinder : TSyntax `moduleInductiveBinder → MacroM Term
  | `(moduleInductiveBinder| $label:ident : $type:moduleInductiveTerm) => do
      `(InductiveSyntax.Binder.mk $(str label.getId.toString) $(← inductiveTerm type))
  | other => Macro.throwErrorAt other "unsupported inductive binder"

private def inductiveConstructor : TSyntax `moduleInductiveConstructor → MacroM Term
  | `(moduleInductiveConstructor| $label:ident ($fields:moduleInductiveBinder,*) : $result:moduleInductiveTerm ;) => do
      `(InductiveSyntax.Constructor.mk $(str label.getId.toString)
        $(← listTerm (← fields.getElems.mapM inductiveBinder)) $(← inductiveTerm result))
  | other => Macro.throwErrorAt other "unsupported inductive constructor"

private def inductiveFamily : TSyntax `moduleInductiveFamily → MacroM Term
  | `(moduleInductiveFamily| $label:ident parameters ($params:moduleInductiveBinder,*)
      indices ($ix:moduleInductiveBinder,*) : $sort:moduleInductiveTerm
      { $constructors:moduleInductiveConstructor* }) => do
      `(InductiveSyntax.Family.mk $(str label.getId.toString)
        $(← listTerm (← params.getElems.mapM inductiveBinder))
        $(← listTerm (← ix.getElems.mapM inductiveBinder)) $(← inductiveTerm sort)
        $(← listTerm (← constructors.mapM inductiveConstructor)))
  | other => Macro.throwErrorAt other "unsupported inductive family"

/-- The fragments of a block's rows: one, written in place, or one part for each `rowsPerPart` rows. -/
private def fragmentsOf {α : Type} (rows : Array α) (fragmentOf : Array α → MacroM Term) : Expand (List Term) := do
  if !(← get).split || rows.size ≤ rowsPerPart then return [← fragmentOf rows]
  let mut pieces := #[]
  for index in List.range ((rows.size + rowsPerPart - 1) / rowsPerPart) do
    let built ← fragmentOf (rows.extract (index * rowsPerPart) ((index + 1) * rowsPerPart))
    let state ← get
    pieces := pieces.push (mkIdent (partName state.base state.parts.size) : Term)
    set { state with parts := state.parts.push built }
  return pieces.toList

/-- The rows of the given fragments, with `rows` selecting them from each, in order. -/
private def rowsOf (rows : Ident) : List Term → MacroM Term
  | [] => `([])
  | [only] => `($rows $only)
  | first :: rest => do `($rows $first ++ $(← rowsOf rows rest))

private def blockTerm : TSyntax `moduleBlock → Expand Term
  | `(moduleBlock| Inductives { $families:moduleInductiveFamily* }) => do
      `(Block.inductives $(← listTerm (← families.mapM fun family => (inductiveFamily family : MacroM _))))
  | `(moduleBlock| Types { $rows:moduleSortRow* }) => do
      let declarations ← listTerm (← rows.mapM fun row => (sortRow row : MacroM _))
      `(Block.types $declarations)
  | `(moduleBlock| Exports { $rows:moduleExport* }) => do
      let rows ← listTerm (← rows.mapM fun row => (exportRow row : MacroM _))
      `(Block.exports $rows)
  | `(moduleBlock| Terms { $rows:langDefTermDecl* }) => do
      let built ← rowsOf (mkCIdent ``LanguageDef.terms) (← fragmentsOf rows fun chunk => fragment chunk #[] #[])
      let bare ← listTerm ((rows.filterMap declaredBareLabel).map str)
      `(Block.terms ($built) $bare)
  | `(moduleBlock| Replacements { $rows:moduleReplacement* }) => do
      let rows ← listTerm (← rows.mapM fun row => (replacementRow row : MacroM _))
      `(Block.replacements $rows)
  | `(moduleBlock| Equations { $rows:moduleEquation* }) => do
      let built ← rowsOf (mkCIdent ``LanguageDef.equations)
        (← fragmentsOf (← rows.mapM equationRow) fun chunk => fragment #[] chunk #[])
      `(Block.equations ($built))
  | `(moduleBlock| Rewrites { $rows:moduleRewrite* }) => do
      let built ← rowsOf (mkCIdent ``LanguageDef.rewrites)
        (← fragmentsOf (← rows.mapM fun row => (rewriteRow row : MacroM _)) fun chunk => fragment #[] #[] chunk)
      `(Block.rewrites ($built))
  | other => Macro.throwErrorAt other "unsupported block"

private partial def exprTerm : TSyntax `moduleExpr → Expand Term
  | `(moduleExpr| $ref:ident) =>
      if ref.getId == `Empty then `(Expr.extend none [])
      else `(Expr.ref $(str ref.getId.toString))
  | `(moduleExpr| $target:ident ( $args:moduleExpr,* )) => do
      let args ← listTerm (← args.getElems.mapM exprTerm)
      `(Expr.apply $(← pathTerm target.getId) $args)
  | `(moduleExpr| { $inner:moduleExpr }) => exprTerm inner
  | `(moduleExpr| ( $inner:moduleExpr )) => exprTerm inner
  | `(moduleExpr| $blocks:moduleBlock*) => do
      let blocks ← listTerm (← blocks.mapM blockTerm)
      `(Expr.extend none $blocks)
  | `(moduleExpr| $base:moduleExpr $blocks:moduleBlock*) => do
      let base ← exprTerm base
      let blocks ← listTerm (← blocks.mapM blockTerm)
      `(Expr.extend (some $base) $blocks)
  | `(moduleExpr| $left:moduleExpr \/ $right:moduleExpr) => do
      `(Expr.join $(← exprTerm left) $(← exprTerm right))
  | `(moduleExpr| let $bound:ident = $value:moduleExpr in $body:moduleExpr) => do
      `(Expr.letIn $(str bound.getId.toString) $(← exprTerm value) $(← exprTerm body))
  | other => Macro.throwErrorAt other "unsupported theory expression"

/-- Expand `x` for the theory or entry `owner`, its equations numbered from zero. -/
private def within {α : Type} (owner : String) (x : Expand α) : Expand α := do
  let outer ← get
  set { outer with owner, numbered := 0 }
  let result ← x
  set { (← get) with owner := outer.owner, numbered := outer.numbered }
  pure result

private def theoryTerm : TSyntax `moduleTheory → Expand Term
  | `(moduleTheory| Theory $theoryId:ident ( $params:moduleParam,* ) { $body:moduleExpr }) => do
      let params ← params.getElems.mapM fun param => match param with
        | `(moduleParam| $p:ident : $t:ident) => do
            `(ModuleSource.mkParam $(str p.getId.toString) $(← pathTerm t.getId))
        | other => Macro.throwErrorAt other "unsupported parameter"
      let paramList ← listTerm params
      let body ← within theoryId.getId.toString (exprTerm body)
      `(ModuleSource.mkTheory $(str theoryId.getId.toString) $paramList $body)
  | other => Macro.throwErrorAt other "unsupported theory"

/-- A module file's data, the parts it sets aside when `split` (see `Expansion`), and the files of its
imports. -/
private def moduleTerm (split : Bool) (file : TSyntax `moduleFile) :
    MacroM (Name × Term × Array Term × List String) := do
  match file with
  | `(moduleFile| $imports:moduleImport* Module $moduleId:ident { $theories:moduleTheory* $[$entry:moduleEntry]? }) =>
      let imported ← imports.toList.mapM fun item => match item with
        | `(moduleImport| import $path:str as $qualifier:ident) =>
            pure (path.getString, qualifier.getId.toString)
        | other => Macro.throwErrorAt other "unsupported import"
      let importTerms ← listTerm (← imported.toArray.mapM fun (path, qualifier) =>
        `(ModuleSource.mkImport $(str path) $(str qualifier)))
      let expand : Expand Term := do
        let theoryTerms ← listTerm (← theories.mapM theoryTerm)
        let entryTerm ← match entry with
          | some stx => match stx with
            | `(moduleEntry| theory $target:ident ( $args:moduleExpr,* )) => do
                let args ← within "entry" (args.getElems.mapM exprTerm)
                `(some ($(← pathTerm target.getId), $(← listTerm args)))
            | other => Macro.throwErrorAt other "unsupported entry"
          | none => `(none)
        `(ModuleSource.mkModule $importTerms $(str moduleId.getId.toString) $theoryTerms $entryTerm)
      let (data, state) ← expand.run { base := moduleId.getId, split, owner := "" }
      pure (moduleId.getId, data, state.parts, imported.map (·.1))
  | other => Macro.throwErrorAt other "unsupported module file"

/-- The modules defined so far, each under the name of the file it was read from, and the full
name of its definitions: `(file, X)` for `X.module`, `X.library`, `X.language` and `X.relations`. The latest
definition comes first. -/
initialize moduleFiles : SimplePersistentEnvExtension (String × Name) (List (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun defined entry => entry :: defined
    addImportedFn := fun imported => imported.foldl (fun defined entries => entries.toList.reverse ++ defined) []
  }

/-- The module an import names: the latest one defined from a file with the import's file name. -/
def importedModule (path : String) : CommandElabM Name := do
  let file := (System.FilePath.mk path).fileName.getD path
  match (moduleFiles.getState (← getEnv)).lookup file with
  | some module => pure module
  | none => throwError "import \"{path}\": no module read from a file named {file} is defined"

/-- The nesting depth of a syntax tree. -/
private partial def nesting : Syntax → Nat
  | .node _ _ args => args.foldl (fun deepest arg => max deepest (nesting arg)) 0 + 1
  | _ => 0

/-- Run `x` with a recursion bound proportional to the nesting of `source`. The term elaborator
recurses about twice for each level of a row's syntax, so a deeply nested row needs more than the
default bound; this one allows four levels for each. -/
def withNestingOf {α : Type} (source : Syntax) (x : CommandElabM α) : CommandElabM α := do
  let previous := (← get).maxRecDepth
  let needed := defaultMaxRecDepth + 4 * nesting source
  if previous == 0 || needed ≤ previous then x else
    withScope (fun scope => { scope with opts := maxRecDepth.set scope.opts needed }) do
      modify fun state => { state with maxRecDepth := needed }
      try x finally modify fun state => { state with maxRecDepth := previous }

/-- Define `X.module`, `X.library`, `X.language` and `X.relations` for a parsed module, read from the file named
`file`, and record them under that name for the modules that import it. The rows of a large block
are declared in parts, `X.module.part0`, …, of at most `rowsPerPart` rows. -/
def elabModuleFile (file : String) (source : TSyntax `moduleFile) : CommandElabM Unit := do
  let (base, data, parts, imports) ← liftMacroM (moduleTerm true source)
  let moduleId := mkIdent (base ++ `module)
  let libraryId := mkIdent (base ++ `library)
  let languageId := mkIdent (base ++ `language)
  let relationsId := mkIdent (base ++ `relations)
  let own ← imports.toArray.mapM fun path => do
    let dependency ← importedModule path
    `(term| [($(str path), $(mkCIdent (dependency ++ `module)))] ++ $(mkCIdent (dependency ++ `library)))
  let library ← own.foldlM (fun acc item => `(term| $acc ++ $item)) (← `(term| []))
  withNestingOf source do
    for (part, index) in parts.toList.zipIdx do
      elabCommand (← `(def $(mkIdent (partName base index)) : LanguageDef := $part))
    elabCommand (← `(def $moduleId : ModuleSource.ModuleData := $data))
  elabCommand (← `(def $libraryId : List (String × ModuleSource.ModuleData) := $library))
  elabCommand (← `(def $languageId : Except ModuleSource.Error LanguageDef :=
    ModuleSource.elaborate $libraryId $moduleId))
  elabCommand (← `(def $relationsId : Except ModuleSource.Error (List LogicRelationDecl) :=
    (ModuleSource.elaborateWithLogic $libraryId $moduleId).map fun total => total.2.1.relationDeclarations))
  let defined := (← getCurrNamespace) ++ base
  modifyEnv (moduleFiles.addEntry · (file, defined))

/-- `Module X { … }` directly in a Lean file. -/
scoped syntax (name := moduleCommand) "Module" ident "{" moduleTheory* (moduleEntry)? "}" : command

@[command_elab moduleCommand] def elabModuleCommand : CommandElab := fun stx => do
  match stx with
  | `(Module $moduleId:ident { $theories:moduleTheory* $[$entry:moduleEntry]? }) =>
      elabModuleFile s!"{moduleId.getId}.module"
        (← `(moduleFile| Module $moduleId:ident { $theories:moduleTheory* $[$entry:moduleEntry]? }))
  | _ => throwUnsupportedSyntax

/-- `#module <module file>`: a module with its `import` lines, directly in a Lean file. -/
scoped syntax (name := moduleTextCommand) "#module " moduleFile : command

@[command_elab moduleTextCommand] def elabModuleTextCommand : CommandElab := fun stx => do
  match stx with
  | `(#module $file:moduleFile) => match file with
      | `(moduleFile| $_:moduleImport* Module $moduleId:ident { $_:moduleTheory* $[$_:moduleEntry]? }) =>
          elabModuleFile s!"{moduleId.getId}.module" file
      | _ => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-- Drop `{- … -}` comments, which the format uses and Lean does not. Nested comments nest. -/
partial def stripBlockComments (text : String) : String :=
  let rec go (chars : List Char) (depth : Nat) (delimiter : Option Char) (out : List Char) : List Char :=
    match chars, delimiter with
    | [], _ => out.reverse
    | '\\' :: c :: rest, some '"' => go rest 0 delimiter (c :: '\\' :: out)
    | c :: rest, some last =>
        go rest 0 (if c == last then none else delimiter) (c :: out)
    | '{' :: '-' :: rest, none => go rest (depth + 1) none (if depth == 0 then ' ' :: out else out)
    | '-' :: '}' :: rest, none =>
        if depth > 0 then go rest (depth - 1) none out else go rest 0 none ('}' :: '-' :: out)
    | '-' :: '-' :: rest, none =>
        if depth == 0 then go rest 0 (some '\n') ('-' :: '-' :: out) else go ('-' :: rest) depth none out
    | c :: rest, none =>
        if depth > 0 then go rest depth none (if c == '\n' then c :: out else out)
        else go rest 0 (if c == '«' then some '»' else if c == '"' then some '"' else none) (c :: out)
  String.ofList (go text.toList 0 none [])

/-- The syntax categories of the format: its own, and those of the rows of `languageDef!` it uses. -/
def formatCategories : List Name :=
  [`moduleFile, `moduleImport, `moduleEntry, `moduleTheory, `moduleParam, `moduleExpr, `moduleBlock,
    `moduleSortRow, `moduleExport, `moduleReplacement, `moduleEquation, `moduleRewrite,
    `moduleInductiveFamily, `moduleInductiveConstructor, `moduleInductiveBinder, `moduleInductiveTerm,
    `langDefTermDecl, `langDefTermParam, `langDefTypeExpr, `langDefTypeAtom, `langDefSyntaxAtom,
    `langDefSyntaxOp, `langDefSyntaxOpSource, `langDefRuleItem, `langDefEvalPolicy,
    `langDefEquationDecl, `langDefRewriteDecl, `langDefTypeBinding, `langDefPremise,
    `langDefPattern, `langDefPatternOp, `langDefPatternOpSource, `langDefRestVar]

/-- The tokens of the format: the atoms of the rules of its categories, as declared in `env`. -/
def formatTokens (env : Environment) : Parser.TokenTable := Id.run do
  let categories := (Parser.parserExtension.getState env).categories
  let mut tokens : Parser.TokenTable := {}
  for formatCategory in formatCategories do
    if let some category := Parser.getCategory categories formatCategory then
      let tables := category.tables
      let mut rules := tables.leadingParsers ++ tables.trailingParsers
      for (_, indexed) in tables.leadingTable do rules := indexed ++ rules
      for (_, indexed) in tables.trailingTable do rules := indexed ++ rules
      for (rule, _) in rules do
        for token in rule.info.collectTokens [] do
          tokens := tokens.insert token token
  return tokens

/-- **Read a `.module` text**, with the format's syntax and its tokens alone. Like `open`, it makes
the format's syntax and the row syntax of `languageDef!` available in the rest of the file. -/
def readModuleSyntax (text source : String) : CommandElabM (TSyntax `moduleFile) := do
  activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  let env ← getEnv
  let input := stripBlockComments text
  let context := Parser.mkInputContext input source
  let reader := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl `moduleFile)
  let state := reader.run context { env, options := {} } (formatTokens env) (Parser.mkParserState input)
  if !state.allErrors.isEmpty then
    throwError "{source}: {state.toErrorMsg context}"
  else if !context.atEnd state.pos then
    throwError "{source}: {(state.mkError "end of input").toErrorMsg context}"
  else
    pure ⟨state.stxStack.back⟩

/-- `#module_file "path"`: read a `.module` file and define its module. The path is relative to
the directory of the current Lean file; the modules it imports must be defined before. -/
scoped syntax (name := moduleFileCommand) "#module_file " str : command

@[command_elab moduleFileCommand] def elabModuleFileCommand : CommandElab := fun stx => do
  match stx with
  | `(#module_file $path:str) => do
      let here := (← getFileName)
      let base := (System.FilePath.mk here).parent.getD "."
      let target := base / path.getString
      let source ← readModuleSyntax (← IO.FS.readFile target) target.toString
      elabModuleFile (target.fileName.getD path.getString) source
  | _ => throwUnsupportedSyntax

/-- `#module_roundtrip X`: print `X.module`, read the text back with the same syntax, and check
that the module data is unchanged. -/
scoped syntax (name := moduleRoundtripCommand) "#module_roundtrip " ident : command

/-- **The module a `.module` text reads as**, with the format's syntax, without its imports' modules. -/
unsafe def readModuleText (text : String) (source : String := "<text>") : CommandElabM ModuleSource.ModuleData := do
  let parsed ← try readModuleSyntax text source
    catch failure => throwError m!"{failure.toMessageData}\n{text}"
  let (_, data, _, _) ← liftMacroM (moduleTerm false parsed)
  withNestingOf parsed <| liftTermElabM do
    let term ← elabTermEnsuringType data (some (Lean.mkConst ``ModuleSource.ModuleData))
    synthesizeSyntheticMVarsNoPostponing
    let term ← instantiateMVars term
    Lean.Meta.evalExpr ModuleSource.ModuleData (Lean.mkConst ``ModuleSource.ModuleData) term

@[command_elab moduleRoundtripCommand] unsafe def elabModuleRoundtrip : CommandElab := fun stx => do
  match stx with
  | `(#module_roundtrip $base:ident) => do
      let constant ← liftCoreM (realizeGlobalConstNoOverload (mkIdent (base.getId ++ `module)))
      let original ← liftTermElabM (evalConst ModuleSource.ModuleData constant)
      let text := ModuleSource.Printer.print original
      let reread ← readModuleText text "the printed module"
      if reprStr reread == reprStr original then
        logInfo m!"{base.getId}: printed and read back unchanged ({text.length} characters)"
      else
        throwError "{base.getId}: the module changed in the round trip\n{text}"
  | _ => throwUnsupportedSyntax

end Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
