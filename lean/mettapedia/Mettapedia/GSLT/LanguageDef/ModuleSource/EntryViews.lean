module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews.Instances
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews.Instances
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Lean

/-! # Closed views of module entry evaluation
Quoting proposes the value and fresh-instance counter of an expression.
Each intermediate result needs its own equality with ordinary evaluation.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open Lean Elab Term
@[expose] public section
scoped syntax (name := valueView) "module_value_state% " term:max : term
public meta section
@[term_elab valueView] unsafe def elabValueView : TermElab := fun stx expected => do
  let `(module_value_state% $source:term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``Option [Level.zero])
    (mkApp2 (mkConst ``Prod [Level.zero,Level.zero]) (mkConst ``Value) (mkConst ``Nat))
  let expr ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let expr ← instantiateMVars expr
  let printerSyntax ← `(term| fun (value : Option (Value × Nat)) => value.map reprStr)
  let resultType := mkApp (mkConst ``Option [Level.zero]) (mkConst ``String)
  let printer ← elabTermEnsuringType printerSyntax (← mkArrow type resultType)
  synthesizeSyntheticMVarsNoPostponing
  let printed ← Meta.evalExpr (Option String) resultType (mkApp (← instantiateMVars printer) expr)
  let some text := printed | throwError "module expression did not evaluate"
  ComputedViews.elabPrintedData text expected
end
end
end Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
