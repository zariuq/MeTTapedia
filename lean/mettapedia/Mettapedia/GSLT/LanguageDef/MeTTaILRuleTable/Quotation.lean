module

public meta import Lean.Elab.Term.TermElabM
public import Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable
public meta import Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable
public import Lean.Elab.SyntheticMVars
public meta import Lean.Elab.SyntheticMVars
public import Lean.Meta.Eval
public meta import Lean.Meta.Eval

/-!
# A literal rule table from a closed presentation

Elaboration prepares ordinary constructor data. Consumers check the
resulting table against the rule list before using the replay theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable

open Lean Elab Term Meta

scoped syntax "rule_table% " term : term

elab_rules : term
  | `(rule_table% $rules) => do
    let ruleList := mkApp (mkConst ``List [.zero]) (mkConst ``MeTTaIL.RewriteDecl)
    let source ← elabTermEnsuringType rules ruleList
    synthesizeSyntheticMVarsNoPostponing
    let source ← instantiateMVars source
    let environment ← getEnv
    if source.hasFVar || source.hasMVar || source.hasLevelParam ||
        source.hasSorry || environment.hasUnsafe source then
      throwErrorAt rules "Expected a closed safe rule list"
    let table ← unsafe evalExpr' Table ``Table (mkApp (mkConst ``expected) source)
    return mkApp2 (mkConst ``Table.mk) (toExpr table.branches) (toExpr table.fallback)

end Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable
