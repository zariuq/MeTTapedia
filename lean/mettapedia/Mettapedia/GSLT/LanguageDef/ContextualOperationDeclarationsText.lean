import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import Batteries.Tactic.OpenPrivate

/-! # Reading an optional Operations document

The declaration, binder and type syntax belongs to a supplement over a
module. Its ordinary parameter follows the module's inductive binder grammar;
`body : [i : Fin n] Nat` adds a local telescope to that parameter.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Text

open Lean Elab Term
open ModuleSource.Commands
open private inductiveTerm inductiveBinder from Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

declare_syntax_cat contextualOperationParam
declare_syntax_cat contextualOperationRow
declare_syntax_cat contextualOperationBlock

scoped syntax moduleInductiveBinder : contextualOperationParam
scoped syntax ident ":" "[" moduleInductiveBinder,* "]" moduleInductiveTerm : contextualOperationParam
scoped syntax ident "(" contextualOperationParam,* ")" ":" moduleInductiveTerm ";" : contextualOperationRow
scoped syntax "Operations" "{" contextualOperationRow* "}" : contextualOperationBlock

private def quoteArgument : TSyntax `contextualOperationParam → MacroM Term
  | `(contextualOperationParam| $b:moduleInductiveBinder) => do
    let binder ← inductiveBinder b
    `(let parameter : ModuleSource.InductiveSyntax.Binder := $binder
      Argument.mk parameter.name [] parameter.type)
  | `(contextualOperationParam| $label:ident : [ $locals:moduleInductiveBinder,* ] $result:moduleInductiveTerm) => do
    let binders ← locals.getElems.mapM inductiveBinder
    `(Argument.mk $(quote label.getId.toString) [$binders,*] $(← inductiveTerm result))
  | stx => Macro.throwErrorAt stx "expected an operation argument"

private def quoteOperation : TSyntax `contextualOperationRow → MacroM Term
  | `(contextualOperationRow| $label:ident ($args:contextualOperationParam,*) : $result:moduleInductiveTerm ;) => do
    let fields ← args.getElems.mapM quoteArgument
    `(Operation.mk $(quote label.getId.toString) [$fields,*] $(← inductiveTerm result))
  | stx => Macro.throwErrorAt stx "expected an operation declaration"

private def quoteBlock : TSyntax `contextualOperationBlock → MacroM Term
  | `(contextualOperationBlock| Operations { $rows:contextualOperationRow* }) => do
    let ops ← rows.mapM quoteOperation
    `(([$ops,*] : List Operation))
  | stx => Macro.throwErrorAt stx "expected an Operations block"

/-- Read the supplementary grammar with the module's lexical policy, including
ordinary identifiers that are keywords in the host Lean parser. -/
def readSource (env : Environment) (text : String) : Except String (TSyntax `contextualOperationBlock) := do
  let input := ModuleSource.Commands.stripBlockComments text
  let context := Parser.mkInputContext input "<Operations>"
  let read := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl `contextualOperationBlock)
  let tokens := ["Operations", "[", "]"].foldl (fun table token => table.insert token token)
    (ModuleSource.Commands.formatTokens env)
  let state := read.run context {env, options := {}} tokens (Parser.mkParserState input)
  if !state.allErrors.isEmpty then throw (state.toErrorMsg context)
  if !context.atEnd state.pos then throw ((state.mkError "end of input").toErrorMsg context)
  return ⟨state.stxStack.back⟩

scoped syntax (name := operationsText) "contextual_operations% " str : term

@[term_elab operationsText] def elabOperationsText : TermElab := fun stx expected => do
  let `(contextual_operations% $source:str) := stx | throwUnsupportedSyntax
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  activateScoped `Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Text
  let parsed ← ofExcept (readSource (← getEnv) source.getString)
  elabTerm (← liftMacroM (quoteBlock parsed)) expected

end Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Text
