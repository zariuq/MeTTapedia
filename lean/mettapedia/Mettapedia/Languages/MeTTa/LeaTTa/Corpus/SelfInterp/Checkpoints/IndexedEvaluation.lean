import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Base
import Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable.Quotation

/-! One checked table of source rule occurrences for the self-interpreter. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp

open MeTTaIL
open Mettapedia.GSLT.LanguageDef
open scoped MeTTaILRuleTable

private def ruleTable : MeTTaILRuleTable.Table := rule_table% pMI.rewrites

private theorem table_checked : ruleTable = MeTTaILRuleTable.expected pMI.rewrites := by
  decide +kernel

def evalSelfInterp (fuel : Nat) (source : AST) : AST :=
  MeTTaILRuleTable.evaluate pMI ruleTable fuel source

theorem evalSelfInterp_eq (fuel : Nat) (source : AST) :
    evalSelfInterp fuel source = eval pMI fuel source :=
  MeTTaILRuleTable.evaluate_eq pMI table_checked fuel source

end Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp
