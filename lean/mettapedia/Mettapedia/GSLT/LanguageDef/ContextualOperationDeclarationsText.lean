import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Reading an Operations block on its own

A standalone document uses the same block grammar and operation declarations
as the module reader. A parameter such as `body : [i : Fin n] Nat` scopes
the local telescope over the parameter's result sort.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Text

open Lean Elab Term
open ModuleSource.Commands

scoped syntax (name := operationsText) "contextual_operations% " str : term

@[term_elab operationsText] def elabOperationsText : TermElab := fun stx expected => do
  let `(contextual_operations% $source:str) := stx | throwUnsupportedSyntax
  let parsed ← withoutModifyingEnv do
    activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
    activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
    ofExcept (readFormat (← getEnv) `moduleBlock source.getString "<Operations>")
  elabTerm (← liftMacroM (operationRows parsed)) expected

end Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Text
