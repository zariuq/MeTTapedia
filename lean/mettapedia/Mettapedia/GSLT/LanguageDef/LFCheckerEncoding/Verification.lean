module

public import Mettapedia.GSLT.LanguageDef.LFCheckerEncoding.Program
public import Mettapedia.GSLT.LanguageDef.LFEngineCorrespondence
public import Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable.Quotation
public import Mettapedia.Tools.KernelReflexivity
import all Init.Prelude
meta import Mettapedia.GSLT.LanguageDef.LFCheckerEncoding.Program

@[expose] public section

/-! The LF checker corpus uses one table checked against the authored rules. -/

namespace Mettapedia.GSLT.LanguageDef.LFCheckerEncoding

open MeTTaIL
open Mettapedia.GSLT.LanguageDef.LFEnc
open scoped MeTTaILRuleTable

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def ruleTable : MeTTaILRuleTable.Table := rule_table% pTC.rewrites

private theorem table_checked : ruleTable = MeTTaILRuleTable.expected pTC.rewrites := by
  decide +kernel

/-- Evaluate using the one checked table of original rule occurrences. -/
def evalChecker (fuel : Nat) (source : AST) : AST :=
  MeTTaILRuleTable.evaluate pTC ruleTable fuel source

theorem evalChecker_eq (fuel : Nat) (source : AST) :
    evalChecker fuel source = eval pTC fuel source :=
  MeTTaILRuleTable.evaluate_eq pTC table_checked fuel source

/-! ## Corpus gates through the certified normalizer. -/

theorem intern_rflZ_engine :
    eval pTC 80 (internTerm (App (Con (con0 "rfl")) (Con (con0 "z"))))
      = someT (App (Con nRfl) (Con nZ)) := by
  rw [← evalChecker_eq]
  kernel_reflexivity

theorem sig_rfl_engine :
    eval pTC 80 (sigTCall nRfl) = someT (Pi iNatT (iEqn (Var Z) (Var Z))) := by
  rw [← evalChecker_eq]
  kernel_reflexivity

theorem check_rflZ_direct_engine :
    eval pTC 500 (verdict (checkT checkerFuelA Nil (App (Con nRfl) (Con nZ)) (iEqn iZ iZ)))
      = checkOk := by
  rw [← evalChecker_eq]
  kernel_reflexivity

theorem lfcheck_rflZ_engine :
    eval pTC 1000
      (lfcheck (Mettapedia.GSLT.LanguageDef.LFEngineCorr.encToks LF.cToks1)
        (encTy LFTyping.rflZTy)) = checkOk := by
  rw [← evalChecker_eq]
  kernel_reflexivity

def idProofToks : AST :=
  Cons tLAM (Cons (tId (con0 "h")) (Cons tCOLON
    (Cons (tId (con0 "prf")) (Cons (tId (con0 "A"))
      (Cons tDOT (Cons (tId (con0 "h")) Nil))))))

theorem lfcheck_id_engine :
    eval pTC 2500 (lfcheck idProofToks (encTy LFTyping.idProofTy)) = checkOk := by
  rw [← evalChecker_eq]
  kernel_reflexivity

def mpProofToks : AST :=
  Cons (tId (con0 "mpAB")) (Cons (tId (con0 "hImpAB")) (Cons (tId (con0 "hA")) Nil))

theorem lfcheck_mp_engine :
    eval pTC 2500 (lfcheck mpProofToks (encTy LFTyping.mpProofTy)) = checkOk := by
  rw [← evalChecker_eq]
  kernel_reflexivity

theorem lfcheck_bad_rfl_engine :
    eval pTC 1000
      (lfcheck (Mettapedia.GSLT.LanguageDef.LFEngineCorr.encToks LF.cToks1)
        (encTy LFTyping.badRflTy)) = checkErr (con0 "type-reject") := by
  rw [← evalChecker_eq]
  kernel_reflexivity

theorem lfcheck_bad_parse_engine :
    eval pTC 1000
      (lfcheck (Mettapedia.GSLT.LanguageDef.LFEngineCorr.encToks LF.cToks8)
        (encTy LFTyping.rflZTy)) = checkErr (con0 "paren-malformed") := by
  rw [← evalChecker_eq]
  kernel_reflexivity

theorem lfcheckK_error_engine (A e : AST) :
    eval pTC 1 (lfcheckK A (Err e)) = checkErr e := by
  rfl

end Mettapedia.GSLT.LanguageDef.LFCheckerEncoding
