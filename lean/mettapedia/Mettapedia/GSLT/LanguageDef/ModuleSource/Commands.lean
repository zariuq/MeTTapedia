module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
public import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
public meta import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
public meta import Lean
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands.Questions
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands.Questions
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands.Surface
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands.Surface

/-!
# `.module` text in Lean

The `.module` format is Lean syntax here, as in Adam Dingle's Natural Lean: its declarations are
scoped syntax categories, and a module written in a Lean file, or read from a `.module` file, elaborates
to `ModuleSource.Module` data and to its `LanguageDef.Source`. Rows inside blocks are the rows of
`languageDef!`, written the same way.

- `Module X { … }` in a Lean file defines `X.module` and `X.library`, and the selected entry
  exports `X.language`, `X.operations`, `X.lexical` and its inferred `X.relations`.
  `X.strategies` retains the local blocks and `X.document` pairs them with `X.module`.
  `X.priorities` has the lines which order the operators of its notation;
- `#module import "…" as u Module X { … }` does the same for a module with imports;
- `#module_file "path/X.module"` reads a file, `import` lines included, and defines the same;
- `import "UnivAlg.module" as u` makes `u.T` name the theory `T` of the module read from a file
  named `UnivAlg.module`, which must already be defined, by `#module_file` or `#module_tree`; a
  module written in Lean, `Module X { … }`, counts as read from `X.module`.

The words of the format (`Module`, `Theory`, `Types`, …) are not reserved, so names such as
Mathlib's `Module` keep working in files that import this one. A `.module` file is read with the
format's own tokens alone, as its grammar `metta/gslt/module/module_v1.cf` reads it. Words that only
Lean reserves, such as `prefix` or `Type`, are names there. A word of the format, such as `if` or `in`, is
a name wherever the format cannot continue with that word (`readFormat`).
-/

set_option autoImplicit false

public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

open Lean Elab Command Term Meta
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

declare_syntax_cat moduleSortRow
declare_syntax_cat moduleExport
declare_syntax_cat moduleReplacement
declare_syntax_cat moduleEquation
declare_syntax_cat moduleRewrite
declare_syntax_cat moduleBlock (behavior := both)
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
declare_syntax_cat moduleOperationParam
declare_syntax_cat moduleOperationRow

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

scoped syntax moduleInductiveBinder : moduleOperationParam
scoped syntax ident ":" "[" moduleInductiveBinder,* "]" moduleInductiveTerm : moduleOperationParam
scoped syntax ident "(" moduleOperationParam,* ")" ":" moduleInductiveTerm ";" : moduleOperationRow
scoped syntax &"Operations" "{" moduleOperationRow* "}" : moduleBlock

scoped syntax ident ";" : moduleExport
scoped syntax ident "=>" ident ";" : moduleExport

scoped syntax ident "=>" langDefTermDecl : moduleReplacement

scoped syntax langDefPattern "==" langDefPattern ";" : moduleEquation
scoped syntax "if" sepBy1(langDefPremise, ",") "then" langDefPattern "==" langDefPattern ";" : moduleEquation

scoped syntax ident ":" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax ident ":" "if" sepBy1(langDefPremise, ",") "then" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax ident ":" "let" langDefPattern "~>" langDefPattern "in" langDefPattern "~>" langDefPattern ";" : moduleRewrite
scoped syntax langDefRewriteDecl : moduleRewrite
scoped syntax langDefEquationDecl : moduleEquation

scoped syntax ident ";" : moduleSortRow
scoped syntax ident "=" ident ";" : moduleSortRow

scoped syntax "Types" "{" moduleSortRow* "}" : moduleBlock
scoped syntax "Exports" "{" moduleExport* "}" : moduleBlock
declare_syntax_cat moduleRegexItem
declare_syntax_cat moduleTermRow (behavior := both)
scoped syntax char : moduleRegexItem
scoped syntax str : moduleRegexItem
scoped syntax ident : moduleRegexItem
scoped syntax "(" : moduleRegexItem
scoped syntax ")" : moduleRegexItem
scoped syntax "|" : moduleRegexItem
scoped syntax "-" : moduleRegexItem
scoped syntax "*" : moduleRegexItem
scoped syntax "+" : moduleRegexItem
scoped syntax "?" : moduleRegexItem
scoped syntax "[" : moduleRegexItem
scoped syntax "]" : moduleRegexItem
scoped syntax "{" : moduleRegexItem
scoped syntax "}" : moduleRegexItem
scoped syntax "[" ident "]" : langDefRuleItem
declare_syntax_cat modulePriorityName
declare_syntax_cat modulePriorityGroup (behavior := both)
scoped syntax ident : modulePriorityName
scoped syntax str : modulePriorityName
scoped syntax modulePriorityName,+ : modulePriorityGroup
scoped syntax &"left" modulePriorityName,+ : modulePriorityGroup
scoped syntax &"right" modulePriorityName,+ : modulePriorityGroup
scoped syntax langDefTermDecl : moduleTermRow
scoped syntax &"priorities" modulePriorityGroup (">" modulePriorityGroup)* ";" : moduleTermRow
scoped syntax &"comment" str ";" : moduleTermRow
scoped syntax &"comment" str str ";" : moduleTermRow
scoped syntax &"token" ident moduleRegexItem+ ";" : moduleTermRow
scoped syntax &"separator" ident str ";" : moduleTermRow
scoped syntax &"separator" &"nonempty" ident str ";" : moduleTermRow
scoped syntax &"terminator" ident str ";" : moduleTermRow
scoped syntax &"terminator" &"nonempty" ident str ";" : moduleTermRow
scoped syntax &"coercions" ident num ";" : moduleTermRow
scoped syntax &"layout" &"toplevel" ";" : moduleTermRow
scoped syntax &"layout" str,+ ";" : moduleTermRow
scoped syntax &"layout" &"stop" str,+ ";" : moduleTermRow

scoped syntax "Terms" "{" moduleTermRow* "}" : moduleBlock
scoped syntax "Replacements" "{" moduleReplacement* "}" : moduleBlock
scoped syntax "Equations" "{" moduleEquation* "}" : moduleBlock
scoped syntax "Rewrites" "{" moduleRewrite* "}" : moduleBlock

scoped syntax:max ident : moduleExpr
scoped syntax:max ident "(" moduleExpr,* ")" : moduleExpr
scoped syntax:max "{" moduleExpr "}" : moduleExpr
scoped syntax:max "(" moduleExpr ")" : moduleExpr
scoped syntax:max moduleBlock+ : moduleExpr
scoped syntax:50 moduleExpr:50 moduleBlock+ : moduleExpr
-- As in MJoin, the right operand is a full expression, including a let.
scoped syntax:10 moduleExpr:11 " \\/ " moduleExpr:0 : moduleExpr
scoped syntax:0 "let" ident "=" moduleExpr "in" moduleExpr : moduleExpr

scoped syntax ident ":" ident : moduleParam
scoped syntax "Theory" ident "(" moduleParam,* ")" "{" moduleExpr "}" : moduleTheory
scoped syntax "import" str "as" ident : moduleImport
scoped syntax "theory" ident "(" moduleExpr,* ")" : moduleEntry
declare_syntax_cat strategyWild (behavior := both)
declare_syntax_cat strategyMark (behavior := both)
declare_syntax_cat strategyHead
declare_syntax_cat strategySeq (behavior := both)
declare_syntax_cat localFieldVisit
declare_syntax_cat localWordItem
declare_syntax_cat fallbackWordItem (behavior := both)
declare_syntax_cat localWordRow
declare_syntax_cat strategyContext
declare_syntax_cat moduleStrategy (behavior := both)
scoped syntax &"Value" : strategyWild
scoped syntax "_" : strategyWild
scoped syntax "_" : strategyMark
public meta section

def focusHole := leading_parser Parser.symbol "■"
scoped syntax (name := moduleFocusHole) focusHole : strategyMark
scoped syntax &"Value" : strategyMark
scoped syntax ident ";" : strategyHead
scoped syntax ident "(" sepBy1(strategyWild, ",") ")" ";" : strategyHead
scoped syntax &"seq" ident "(" ident,* ")" ";" : strategySeq
scoped syntax ident "(" strategyMark,* ")" ";" : strategyContext
scoped syntax &"Strategy" ident &"for" ident "{" &"Value" "{" strategyHead* "}" &"Eval" "{" strategySeq* "}" "}" : moduleStrategy
scoped syntax &"Strategy" ident &"for" ident "{" &"Value" "{" strategyHead* "}" &"Focus" "{" strategyContext* "}" "}" : moduleStrategy
scoped syntax ident ("@" ident)? : localFieldVisit
scoped syntax &"root" : localWordItem
scoped syntax localFieldVisit : localWordItem
scoped syntax localFieldVisit &"when" ident &"is" ident : localWordItem
scoped syntax localFieldVisit &"unless" ident &"is" ident : localWordItem
scoped syntax &"root" : fallbackWordItem
scoped syntax &"demanded" : fallbackWordItem
scoped syntax &"demanded" "(" &"root" ")" : fallbackWordItem
scoped syntax ident ":" localWordItem,* ";" : localWordRow
scoped syntax "*" ":" fallbackWordItem,* ";" : localWordRow
scoped syntax &"Strategy" ident &"for" ident "{" localWordRow* "}" : moduleStrategy
scoped syntax &"Strategy" ident &"for" ident "{" &"Value" "{" strategyHead* "}" localWordRow* "}" : moduleStrategy
scoped syntax &"Strategy" ident &"for" ident "{" questionPlan "}" : moduleStrategy
scoped syntax moduleImport* "Module" ident "{" moduleTheory* moduleStrategy* (moduleEntry)? "}" : moduleFile

/-! ## From syntax to data -/

private def str (text : String) : Term := ⟨Syntax.mkStrLit text⟩

private def pathOf (qualified : Name) : List String := qualified.components.map (·.toString (escape := false))

private def pathTerm (qualified : Name) : MacroM Term := do
  let parts := (pathOf qualified).map str
  `([$(parts.toArray),*])

private def listTerm (items : Array Term) : MacroM Term := `([$items,*])

private def strategyId (id : Ident) : Term := str (id.getId.toString (escape := false))

private def strategyHeadTerm : TSyntax `strategyHead → MacroM Term
  | `(strategyHead| $n:ident ;) => `(($(strategyId n), []))
  | `(strategyHead| $n:ident ($args:strategyWild,*) ;) => do
    let marks ← args.getElems.mapM fun arg => match arg.raw[0] with
      | .atom _ "Value" => `(true)
      | .atom _ "_" => `(false)
      | _ => Macro.throwErrorAt arg "expected Value or _ in a value pattern"
    `(($(strategyId n), $(← listTerm marks)))
  | stx => Macro.throwErrorAt stx "expected a value constructor"

private def visitTerms : TSyntax `localFieldVisit → MacroM (Term × Term)
  | `(localFieldVisit| $key:ident @ $sub:ident) => return (strategyId key,← `(some $(strategyId sub)))
  | `(localFieldVisit| $key:ident) => return (strategyId key,← `(none))
  | bad => Macro.throwErrorAt bad "expected a field and optional subsidiary strategy"

private def wordItemTerm : TSyntax `localWordItem → MacroM Term
  | `(localWordItem| root) => `(Control.LocalStrategy.Item.root)
  | `(localWordItem| $v:localFieldVisit) => do
    let (key,sub) ← visitTerms v
    `(Control.LocalStrategy.Item.field $key $sub)
  | `(localWordItem| $v:localFieldVisit when $f:ident is $h:ident) => do
    let (key,sub) ← visitTerms v
    `(Control.LocalStrategy.Item.guarded ⟨$(strategyId f),$(strategyId h),true⟩ $key $sub)
  | `(localWordItem| $v:localFieldVisit unless $f:ident is $h:ident) => do
    let (key,sub) ← visitTerms v
    `(Control.LocalStrategy.Item.guarded ⟨$(strategyId f),$(strategyId h),false⟩ $key $sub)
  | bad => Macro.throwErrorAt bad "expected a root attempt or field visit"

private def wordRowTerm : TSyntax `localWordRow → MacroM Term
  | `(localWordRow| $head:ident : $items:localWordItem,* ;) => do
    `(($(strategyId head), $(← listTerm (← items.getElems.mapM wordItemTerm))))
  | bad => Macro.throwErrorAt bad "expected a constructor and its local strategy"

private def fallbackItemTerm : TSyntax `fallbackWordItem → MacroM Term
  | `(fallbackWordItem| root) => `(Control.LocalStrategy.FallbackItem.root)
  | `(fallbackWordItem| demanded) => `(Control.LocalStrategy.FallbackItem.demanded false)
  | `(fallbackWordItem| demanded(root)) => `(Control.LocalStrategy.FallbackItem.demanded true)
  | bad => Macro.throwErrorAt bad "expected root, demanded or demanded(root)"

private def wordTerms (entries : Array (TSyntax `localWordRow)) : MacroM (Term × Term) := do
  let mut rows := #[]
  let mut fallback := none
  for entry in entries do
    match entry with
    | `(localWordRow| * : $items:fallbackWordItem,* ;) =>
      if fallback.isSome then Macro.throwErrorAt entry "a strategy may have only one fallback word"
      fallback := some (← listTerm (← items.getElems.mapM fallbackItemTerm))
    | _ => rows := rows.push (← wordRowTerm entry)
  let fallbackTerm ← match fallback with
    | none => `(none)
    | some items => `(some $items)
  return (← listTerm rows, fallbackTerm)

private def strategyTerm : TSyntax `moduleStrategy → MacroM Term
  | `(moduleStrategy| Strategy $n:ident for $target:ident { $p:questionPlan }) => do
    `(Control.AuthoredEvaluation.Named.StrategyBlock.structural $(strategyId n) $(strategyId target) []
      (.questions $(← questionTerm p)))
  | `(moduleStrategy| Strategy $n:ident for $target:ident { $rs:localWordRow* }) => do
    let (rows,fallback) ← wordTerms rs
    `(Control.AuthoredEvaluation.Named.StrategyBlock.structural $(strategyId n) $(strategyId target) []
      (.words .normalForm $rows $fallback))
  | `(moduleStrategy| Strategy $n:ident for $target:ident { Value { $vs:strategyHead* } $rs:localWordRow* }) => do
    let (rows,fallback) ← wordTerms rs
    `(Control.AuthoredEvaluation.Named.StrategyBlock.structural $(strategyId n) $(strategyId target)
      $(← listTerm (← vs.mapM strategyHeadTerm)) (.words .declaredValue $rows $fallback))
  | `(moduleStrategy| Strategy $n:ident for $target:ident { Value { $vs:strategyHead* } Eval { $rs:strategySeq* } }) => do
    let values ← listTerm (← vs.mapM strategyHeadTerm)
    let rows ← rs.mapM fun row => match row with
      | `(strategySeq| seq $h:ident ($fs:ident,*) ;) => do
        `(($(strategyId h), $(← listTerm (fs.getElems.map strategyId))))
      | stx => Macro.throwErrorAt stx "expected an ordered constructor directive"
    `(Control.AuthoredEvaluation.Named.StrategyBlock.ofPatterns
       $(strategyId n) $(strategyId target) $values (.seq $(← listTerm rows)))
  | `(moduleStrategy| Strategy $n:ident for $target:ident { Value { $vs:strategyHead* } Focus { $rs:strategyContext* } }) => do
    let values ← listTerm (← vs.mapM strategyHeadTerm)
    let rows ← rs.mapM fun row => match row with
      | `(strategyContext| $h:ident ($ms:strategyMark,*) ;) => do
        let marks ← ms.getElems.mapM fun mark => do
          if mark.raw.isOfKind ``moduleFocusHole then return ← `(Control.AuthoredEvaluation.Focus.Mark.hole)
          match mark.raw[0] with
          | .atom _ "_" => `(Control.AuthoredEvaluation.Focus.Mark.wildcard)
          | .atom _ "Value" => `(Control.AuthoredEvaluation.Focus.Mark.value)
          | _ => Macro.throwErrorAt mark "expected a hole, Value or wildcard"
        `(($(strategyId h), $(← listTerm marks)))
      | stx => Macro.throwErrorAt stx "expected a focus context"
    `(Control.AuthoredEvaluation.Named.StrategyBlock.ofPatterns $(strategyId n) $(strategyId target) $values (.focus $(← listTerm rows)))
  | stx => Macro.throwErrorAt stx "expected a Strategy declaration"

/-- Every projection of a source file has the same local strategies. Neither
choosing its entry nor supplying its imports changes the order or the targets. -/
def strategyTerms (file : TSyntax `moduleFile) : MacroM Term := do
  let `(moduleFile| $_:moduleImport* Module $_:ident {
      $_:moduleTheory* $ss:moduleStrategy* $[$_:moduleEntry]? }) := file
    | Macro.throwErrorAt file "expected a module file"
  listTerm (← ss.mapM strategyTerm)

/-- Expose the local declarations even when the theory has parameterized sorts. -/
def elabStrategies (base : Name) (file : TSyntax `moduleFile) : CommandElabM Unit := do
  let blocks ← liftMacroM (strategyTerms file)
  elabCommand (← `(def $(mkIdent (base ++ `strategies)) :
    List Control.AuthoredEvaluation.Named.StrategyBlock := $blocks))

/-- The label of a constructor row declared bare, `![bare]` among its words. -/
private def declaredBareLabel : TSyntax `langDefTermDecl → Option String
  | `(langDefTermDecl| $label:str . $_:langDefTermParam,* |- $_:langDefSyntaxAtom* : $_:ident
      ![ $words:ident,* $[$_:str]? ] ;) =>
      if words.getElems.any (·.getId.toString == "bare") then some (Pattern.literalHead label.getString) else none
  | `(langDefTermDecl| $label:ident . $_:langDefTermParam,* |- $_:langDefSyntaxAtom* : $_:ident
      ![ $words:ident,* $[$_:str]? ] ;) =>
      if words.getElems.any (·.getId.toString == "bare") then some (Pattern.literalHead (label.getId.toString (escape := false))) else none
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
  | `(moduleRewrite| $label:ident : let $source:langDefPattern ~> $target:langDefPattern in
      $left:langDefPattern ~> $right:langDefPattern ;) => do
      let premise ← `(langDefPremise| $source:langDefPattern ~> $target:langDefPattern)
      `(langDefRewriteDecl| $label:ident . $premise:langDefPremise |- $left:langDefPattern ~> $right:langDefPattern ;)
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

def exportSyntax : TSyntax `moduleExport → MacroM Term
  | `(moduleExport| $sort:ident ;) => `(ModuleSource.mkExport $(str sort.getId.toString) none)
  | `(moduleExport| $sort:ident => $target:ident ;) =>
      `(ModuleSource.mkExport $(str sort.getId.toString) (some $(str target.getId.toString)))
  | other => Macro.throwErrorAt other "unsupported export"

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

private def operationParam : TSyntax `moduleOperationParam → MacroM Term
  | `(moduleOperationParam| $b:moduleInductiveBinder) => do
    let binder ← inductiveBinder b
    `(let parameter : InductiveSyntax.Binder := $binder
      ContextualOperationDeclarations.Argument.mk parameter.name [] parameter.type)
  | `(moduleOperationParam| $label:ident : [ $locals:moduleInductiveBinder,* ] $result:moduleInductiveTerm) => do
    `(ContextualOperationDeclarations.Argument.mk $(str label.getId.toString)
      $(← listTerm (← locals.getElems.mapM inductiveBinder)) $(← inductiveTerm result))
  | other => Macro.throwErrorAt other "expected an operation argument"

private def operationRow : TSyntax `moduleOperationRow → MacroM Term
  | `(moduleOperationRow| $label:ident ($args:moduleOperationParam,*) : $result:moduleInductiveTerm ;) => do
    `(ContextualOperationDeclarations.Operation.mk $(str label.getId.toString)
      $(← listTerm (← args.getElems.mapM operationParam)) $(← inductiveTerm result))
  | other => Macro.throwErrorAt other "expected an operation declaration"

/-- The declarations of an Operations block, shared by modules and standalone operation text. -/
def operationRows : TSyntax `moduleBlock → MacroM Term
  | `(moduleBlock| Operations { $rows:moduleOperationRow* }) => do
    `(($(← listTerm (← rows.mapM operationRow)) : List ContextualOperationDeclarations.Operation))
  | other => Macro.throwErrorAt other "expected an Operations block"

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

private def regexTerm : TSyntax `moduleRegexItem → MacroM Term
  | `(moduleRegexItem| $c:char) => do
      let some scalar := c.raw.isCharLit? | Macro.throwErrorAt c "invalid character literal"
      `(PresentationRows.RegexItem.character $(quote scalar))
  | `(moduleRegexItem| $t:str) => `(PresentationRows.RegexItem.stringLit $t)
  | `(moduleRegexItem| $n:ident) => `(PresentationRows.RegexItem.name $(str (n.getId.toString (escape := false))))
  | other =>
      match other.raw[0] with
      | .atom _ op => `(PresentationRows.RegexItem.punctuation $(str op))
      | _ => Macro.throwErrorAt other "expected regular-expression punctuation"

private def partTerm : TSyntax `langDefRuleItem → MacroM Term
  | `(langDefRuleItem| $v:str) => `(PresentationRows.Part.literal $v)
  | `(langDefRuleItem| $c:ident) => `(PresentationRows.Part.category $(str (c.getId.toString (escape := false))))
  | `(langDefRuleItem| [ $c:ident ]) => `(PresentationRows.Part.listCategory $(str (c.getId.toString (escape := false))))
  | other => Macro.throwErrorAt other "expected a production item"

/-- An operator in a priorities line has the label of the constructor, however either is written. -/
private def priorityName : TSyntax `modulePriorityName → MacroM Term
  | `(modulePriorityName| $n:ident) => return str (Pattern.literalHead (n.getId.toString (escape := false)))
  | `(modulePriorityName| $n:str) => return str (Pattern.literalHead n.getString)
  | other => Macro.throwErrorAt other "expected a constructor"

private def priorityGroup : TSyntax `modulePriorityGroup → MacroM Term
  | `(modulePriorityGroup| left $names:modulePriorityName,*) => do
      `(PriorityOrder.Group.mk (some .left) $(← listTerm (← names.getElems.mapM priorityName)))
  | `(modulePriorityGroup| right $names:modulePriorityName,*) => do
      `(PriorityOrder.Group.mk (some .right) $(← listTerm (← names.getElems.mapM priorityName)))
  | `(modulePriorityGroup| $names:modulePriorityName,*) => do
      `(PriorityOrder.Group.mk none $(← listTerm (← names.getElems.mapM priorityName)))
  | other => Macro.throwErrorAt other "expected the operators of one level"

private def priorities? : TSyntax `moduleTermRow → Option (MacroM Term)
  | `(moduleTermRow| priorities $first:modulePriorityGroup $[> $rest:modulePriorityGroup]* ;) =>
      some do listTerm (← (#[first] ++ rest).mapM priorityGroup)
  | _ => none

private def ordinaryTerm? : TSyntax `moduleTermRow → Option (TSyntax `langDefTermDecl)
  | `(moduleTermRow| $r:langDefTermDecl) =>
    match r with
    | `(langDefTermDecl| $_:ident . $_:ident ::= $parts:langDefRuleItem* ;) =>
      if parts.any (fun item => match item with | `(langDefRuleItem| [ $_:ident ]) => true | _ => false) then none else some r
    | _ => some r
  | _ => none

private def presentationRow (row : TSyntax `moduleTermRow) : MacroM Term := do
  if let some line := priorities? row then return ← `(PresentationRows.Row.priorities $(← line))
  match row with
  | `(moduleTermRow| $r:langDefTermDecl) => do
    match r with
    | `(langDefTermDecl| $l:ident . $c:ident ::= $items:langDefRuleItem* ;) =>
      `(PresentationRows.Row.production $(str (Pattern.literalHead (l.getId.toString (escape := false)))) $(str (c.getId.toString (escape := false)))
        $(← listTerm (← items.mapM partTerm)))
    | _ =>
      let built ← fragment #[r] #[] #[]
      `(PresentationRows.Row.constructor (ModuleSource.singleRule (LanguageDef.Source.terms $built)) $(quote (declaredBareLabel r).isSome))
  | `(moduleTermRow| comment $start:str ;) => `(PresentationRows.Row.directive (.comment $start none))
  | `(moduleTermRow| comment $start:str $stop:str ;) => `(PresentationRows.Row.directive (.comment $start (some $stop)))
  | `(moduleTermRow| token $c:ident $items:moduleRegexItem* ;) => do
      `(PresentationRows.Row.directive (.token $(str c.getId.toString) $(← listTerm (← items.mapM regexTerm))))
  | `(moduleTermRow| separator nonempty $c:ident $sep:str ;) => `(PresentationRows.Row.directive (.separator true $(str c.getId.toString) $sep))
  | `(moduleTermRow| separator $c:ident $sep:str ;) => `(PresentationRows.Row.directive (.separator false $(str c.getId.toString) $sep))
  | `(moduleTermRow| terminator nonempty $c:ident $sep:str ;) => `(PresentationRows.Row.directive (.terminator true $(str c.getId.toString) $sep))
  | `(moduleTermRow| terminator $c:ident $sep:str ;) => `(PresentationRows.Row.directive (.terminator false $(str c.getId.toString) $sep))
  | `(moduleTermRow| coercions $c:ident $levels:num ;) => `(PresentationRows.Row.directive (.coercions $(str c.getId.toString) $levels))
  | `(moduleTermRow| layout toplevel ;) => `(PresentationRows.Row.directive .layoutToplevel)
  | `(moduleTermRow| layout stop $words:str,* ;) => do
      `(PresentationRows.Row.directive (.layoutStop [$words,*]))
  | `(moduleTermRow| layout $words:str,* ;) => do
      `(PresentationRows.Row.directive (.layout [$words,*]))
  | other => Macro.throwErrorAt other "unsupported presentation row"

private def replacementRow : TSyntax `moduleReplacement → MacroM Term
  | `(moduleReplacement| $old:ident => $declaration:langDefTermDecl) => do
    let rule ← match declaration with
      | `(langDefTermDecl| $l:ident . $c:ident ::= $items:langDefRuleItem* ;) =>
        `(PresentationRows.production $(str (Pattern.literalHead (l.getId.toString (escape := false)))) $(str (c.getId.toString (escape := false)))
          $(← listTerm (← items.mapM partTerm)))
      | _ => do
        let built ← fragment #[declaration] #[] #[]
        `(ModuleSource.singleRule (LanguageDef.Source.terms $built))
    `(ModuleSource.mkReplacement $(str (Pattern.literalHead old.getId.toString)) $rule)
  | other => Macro.throwErrorAt other "unsupported replacement"

private def blockTerm : TSyntax `moduleBlock → Expand Term
  | block@`(moduleBlock| Operations { $_:moduleOperationRow* }) => do
      `(Block.operations $(← (operationRows block : MacroM _)))
  | `(moduleBlock| Inductives { $families:moduleInductiveFamily* }) => do
      `(Block.inductives $(← listTerm (← families.mapM fun family => (inductiveFamily family : MacroM _))))
  | `(moduleBlock| Types { $rows:moduleSortRow* }) => do
      let declarations ← listTerm (← rows.mapM fun row => (sortRow row : MacroM _))
      `(Block.types $declarations)
  | `(moduleBlock| Exports { $rows:moduleExport* }) => do
      let rows ← listTerm (← rows.mapM fun row => (exportSyntax row : MacroM _))
      `(Block.exports $rows)
  | `(moduleBlock| Terms { $entries:moduleTermRow* }) => do
      let some rows := (entries.filter (priorities? · |>.isNone)).mapM ordinaryTerm? | do
        let parsed ← entries.mapM fun r => (presentationRow r : MacroM _)
        return ← `(Block.presentation $(← listTerm parsed))
      let built ← rowsOf (mkCIdent ``LanguageDef.Source.terms) (← fragmentsOf rows fun chunk => fragment chunk #[] #[])
      let bare ← listTerm ((rows.filterMap declaredBareLabel).map str)
      let lines ← listTerm (← (entries.filterMap priorities?).mapM fun line => (line : MacroM _))
      `(Block.terms ($built) $bare $lines)
  | `(moduleBlock| Replacements { $rows:moduleReplacement* }) => do
      let rows ← listTerm (← rows.mapM fun row => (replacementRow row : MacroM _))
      `(Block.replacements $rows)
  | `(moduleBlock| Equations { $rows:moduleEquation* }) => do
      let built ← rowsOf (mkCIdent ``LanguageDef.Source.equations)
        (← fragmentsOf (← rows.mapM equationRow) fun chunk => fragment #[] chunk #[])
      `(Block.equations ($built))
  | `(moduleBlock| Rewrites { $rows:moduleRewrite* }) => do
      let built ← rowsOf (mkCIdent ``LanguageDef.Source.rewrites)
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
  | `(moduleFile| $imports:moduleImport* Module $moduleId:ident { $theories:moduleTheory* $_:moduleStrategy* $[$entry:moduleEntry]? }) =>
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

/-- The ordinary flat library for a list of resolved direct dependencies. -/
def moduleLibraryTerm (dependencies : Array (String × Name)) : CommandElabM (TSyntax `term) := do
  let own ← dependencies.mapM fun (path,dependency) =>
    `(term| [($(str path), $(mkCIdent (dependency ++ `module)))] ++ $(mkCIdent (dependency ++ `library)))
  own.foldlM (fun acc item => `(term| $acc ++ $item)) (← `(term| []))

/-- Define `X.module`, `X.library`, `X.language`, `X.operations`, `X.lexical`, `X.priorities` and `X.relations` for a parsed module, read from the file named
`file`, and record them under that name for the modules that import it. The rows of a large block
are declared in parts, `X.module.part0`, …, of at most `rowsPerPart` rows. -/
def elabModuleFile (file : String) (source : TSyntax `moduleFile)
    (resolvedLibrary : Option (TSyntax `term) := none) : CommandElabM Unit := do
  let (base, data, parts, imports) ← liftMacroM (moduleTerm true source)
  let moduleId := mkIdent (base ++ `module)
  let strategiesId := mkIdent (base ++ `strategies)
  let documentId := mkIdent (base ++ `document)
  let libraryId := mkIdent (base ++ `library)
  let languageId := mkIdent (base ++ `language)
  let relationsId := mkIdent (base ++ `relations)
  let operationsId := mkIdent (base ++ `operations)
  let lexicalId := mkIdent (base ++ `lexical)
  let prioritiesId := mkIdent (base ++ `priorities)
  let library ← match resolvedLibrary with
    | some ready => pure ready
    | none => do
      let deps ← imports.toArray.mapM fun path => return (path,← importedModule path)
      moduleLibraryTerm deps
  withNestingOf source do
    for (part, index) in parts.toList.zipIdx do
      elabCommand (← `(def $(mkIdent (partName base index)) : LanguageDef.Source := $part))
    elabCommand (← `(def $moduleId : ModuleSource.ModuleData := $data))
  elabStrategies base source
  elabCommand (← `(def $documentId : ModuleSource.Document := ⟨$moduleId,$strategiesId⟩))
  elabCommand (← `(def $libraryId : List (String × ModuleSource.ModuleData) := $library))
  elabCommand (← `(def $languageId : Except ModuleSource.Error LanguageDef.Source :=
    ModuleSource.elaborate $libraryId $moduleId))
  elabCommand (← `(def $operationsId : Except ModuleSource.Error (List ContextualOperationDeclarations.Operation) :=
    ModuleSource.elaborateOperations $libraryId $moduleId))
  elabCommand (← `(def $lexicalId : Except ModuleSource.Error (List PresentationRows.Directive) :=
    ModuleSource.elaborateLexical $libraryId $moduleId))
  elabCommand (← `(def $prioritiesId : Except ModuleSource.Error (PriorityOrder.Declaration String) :=
    ModuleSource.elaboratePriorities $libraryId $moduleId))
  elabCommand (← `(def $relationsId : Except ModuleSource.Error (List LogicRelationDecl) :=
    (ModuleSource.elaborateWithLogic $libraryId $moduleId).map fun total => total.2.1.relationDeclarations))
  let defined := (← getCurrNamespace) ++ base
  modifyEnv (moduleFiles.addEntry · (file, defined))

end

/-- `Module X { … }` directly in a Lean file. -/
scoped syntax (name := moduleCommand) "Module" ident "{" moduleTheory* moduleStrategy* (moduleEntry)? "}" : command

public meta section

@[command_elab moduleCommand] def elabModuleCommand : CommandElab := fun stx => do
  match stx with
  | `(Module $moduleId:ident { $theories:moduleTheory* $strategies:moduleStrategy* $[$entry:moduleEntry]? }) =>
      elabModuleFile s!"{moduleId.getId}.module"
        (← `(moduleFile| Module $moduleId:ident { $theories:moduleTheory* $strategies:moduleStrategy* $[$entry:moduleEntry]? }))
  | _ => throwUnsupportedSyntax

end

/-- `#module <module file>`: a module with its `import` lines, directly in a Lean file. -/
scoped syntax (name := moduleTextCommand) "#module " moduleFile : command

public meta section

@[command_elab moduleTextCommand] def elabModuleTextCommand : CommandElab := fun stx => do
  match stx with
  | `(#module $file:moduleFile) => match file with
      | `(moduleFile| $_:moduleImport* Module $moduleId:ident { $_:moduleTheory* $_:moduleStrategy* $[$_:moduleEntry]? }) =>
          elabModuleFile s!"{moduleId.getId}.module" file
      | _ => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-- **Read a `.module` text**, with the format's syntax and its tokens alone. Like `open`, it makes
the format's syntax and the row syntax of `languageDef!` available in the rest of the file. -/
def readModuleSyntax (text source : String) : CommandElabM (TSyntax `moduleFile) := do
  activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  ofExcept (readFormat (← getEnv) `moduleFile text source)

end

/-- `#module_file "path"`: read a `.module` file and define its module. The path is relative to
the directory of the current Lean file; the modules it imports must be defined before. -/
scoped syntax (name := moduleFileCommand) "#module_file " str : command

public meta section

@[command_elab moduleFileCommand] def elabModuleFileCommand : CommandElab := fun stx => do
  match stx with
  | `(#module_file $path:str) => do
      let here := (← getFileName)
      let base := (System.FilePath.mk here).parent.getD "."
      let target := base / path.getString
      let source ← readModuleSyntax (← IO.FS.readFile target) target.toString
      elabModuleFile (target.fileName.getD path.getString) source
  | _ => throwUnsupportedSyntax

end

/-- Print and reread the entire authored document, including its local strategies. -/
scoped syntax (name := moduleRoundtripCommand) "#module_roundtrip " ident : command

public meta section

/-- Read the declarations of a typed or indexed source without projecting its theories. -/
unsafe def readStrategies (parsed : TSyntax `moduleFile) :
    CommandElabM (List Control.AuthoredEvaluation.Named.StrategyBlock) := do
  let blocks ← liftMacroM (strategyTerms parsed)
  withNestingOf parsed <| liftTermElabM do
    let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``Control.AuthoredEvaluation.Named.StrategyBlock)
    let e ← elabTermEnsuringType blocks (some ty)
    synthesizeSyntheticMVarsNoPostponing
    Meta.evalExpr (List Control.AuthoredEvaluation.Named.StrategyBlock) ty (← instantiateMVars e)

/-- Evaluate a parsed document after extension-specific blocks have been separated. -/
unsafe def readDocumentData (parsed : TSyntax `moduleFile) : CommandElabM ModuleSource.Document := do
  let (_, data, _, _) ← liftMacroM (moduleTerm false parsed)
  let strategies ← liftMacroM (strategyTerms parsed)
  let doc ← `(term| (⟨$data,$strategies⟩ : ModuleSource.Document))
  withNestingOf parsed <| liftTermElabM do
    let term ← elabTermEnsuringType doc (some (Lean.mkConst ``ModuleSource.Document))
    synthesizeSyntheticMVarsNoPostponing
    Lean.Meta.evalExpr ModuleSource.Document (Lean.mkConst ``ModuleSource.Document) (← instantiateMVars term)

/-- Project the theories of a document, independently of any choice of execution. -/
unsafe def readModuleData (parsed : TSyntax `moduleFile) : CommandElabM ModuleSource.ModuleData := do
  return (← readDocumentData parsed).presentation

/-- **The module a `.module` text reads as**, with the format's syntax, without its imports' modules. -/
unsafe def readModuleText (text : String) (source : String := "<text>") : CommandElabM ModuleSource.ModuleData := do
  let parsed ← try readModuleSyntax text source
    catch failure => throwError m!"{failure.toMessageData}\n{text}"
  readModuleData parsed

unsafe def readDocumentText (text : String) (source : String := "<text>") : CommandElabM ModuleSource.Document := do
  readDocumentData (← readModuleSyntax text source)

@[command_elab moduleRoundtripCommand] unsafe def elabModuleRoundtrip : CommandElab := fun stx => do
  match stx with
  | `(#module_roundtrip $base:ident) => do
      let constant ← liftCoreM (realizeGlobalConstNoOverload (mkIdent (base.getId ++ `module)))
      let original ← liftTermElabM
        (Meta.evalExpr ModuleSource.ModuleData (mkConst ``ModuleSource.ModuleData) (mkConst constant))
      let strategyId := (constant.getPrefix ++ `strategies)
      let strategies ← if (← getEnv).contains strategyId then
          let type := mkApp (mkConst ``List [Level.zero])
            (mkConst ``Control.AuthoredEvaluation.Named.StrategyBlock)
          liftTermElabM (Meta.evalExpr (List Control.AuthoredEvaluation.Named.StrategyBlock) type
            (mkConst strategyId))
        else pure []
      let text := ModuleSource.Printer.printDocument ⟨original,strategies⟩
      let reread ← readDocumentText text "the printed module"
      if reread.presentation = original ∧ reread.strategies = strategies then
        logInfo m!"{base.getId}: printed and read back unchanged ({text.length} characters)"
      else
        throwError "{base.getId}: the module changed in the round trip\n{text}"
  | _ => throwUnsupportedSyntax

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
end
