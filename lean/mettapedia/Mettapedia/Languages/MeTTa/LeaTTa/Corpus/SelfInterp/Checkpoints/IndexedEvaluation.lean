module

public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Base
public meta import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Base
public import Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable.Quotation
public meta import Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable.Quotation

/-! One checked table of source rule occurrences for the self-interpreter. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp

open MeTTaIL
open Mettapedia.GSLT.LanguageDef
open scoped MeTTaILRuleTable

def ruleTable : MeTTaILRuleTable.Table := rule_table% pMI.rewrites

private theorem table_checked : ruleTable = MeTTaILRuleTable.expected pMI.rewrites := by
  decide +kernel

def evalSelfInterp (fuel : Nat) (source : AST) : AST :=
  MeTTaILRuleTable.evaluate pMI ruleTable fuel source

theorem evalSelfInterp_eq (fuel : Nat) (source : AST) :
    evalSelfInterp fuel source = eval pMI fuel source :=
  MeTTaILRuleTable.evaluate_eq pMI table_checked fuel source

end Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp
