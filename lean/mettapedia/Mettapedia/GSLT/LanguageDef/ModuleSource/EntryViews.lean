import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Batteries.Tactic.OpenPrivate

/-! # Closed views of module entry evaluation
Quoting proposes the value and fresh-instance counter of an expression.
Each intermediate result needs its own equality with ordinary evaluation.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open Lean Elab Term
open private readDataTerm from Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
deriving instance Repr for Decl
deriving instance Repr for ModuleAlgebra.Entry
deriving instance Repr for Value
deriving instance DecidableEq for Value
scoped syntax (name := valueView) "module_value_state% " term:max : term
@[term_elab valueView] unsafe def elabValueView : TermElab := fun stx expected => do
  let `(module_value_state% $source:term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``Option [Level.zero])
    (mkApp2 (mkConst ``Prod [Level.zero,Level.zero]) (mkConst ``Value) (mkConst ``Nat))
  let expr ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let expr ← instantiateMVars expr
  let value ← Meta.evalExpr (Option (Value × Nat)) type expr
  let some data := value | throwError "module expression did not evaluate"
  elabTerm (← readDataTerm (reprStr data)) expected
end Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
