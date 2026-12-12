module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Lean

/-! Propose a closed string-list view of computed module data. As with the
existing grammar/profile views, quotation supplies no equality proof or
admission authority; callers must certify the view against the authored data. -/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

open Lean Elab Term

scoped syntax (name := stringsView) "module_strings_view% " term:max : term

public meta section
@[term_elab stringsView] unsafe def elabStringsView : TermElab := fun stx _expected => do
  let `(module_strings_view% $source:term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String))
  let expression ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let expression ← instantiateMVars expression
  let some values ← Meta.evalExpr (Option (List String)) type expression
    | throwError "the requested module string-list value did not decode"
  pure (toExpr values)

end
end Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
end
