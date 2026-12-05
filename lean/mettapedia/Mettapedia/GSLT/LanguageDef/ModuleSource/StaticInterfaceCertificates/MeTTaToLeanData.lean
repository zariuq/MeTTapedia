import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LabelRanks
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.Blocks
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option cbv.maxSteps 16000000
set_option maxRecDepth 16384
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.MeTTaToLeanView.Certificate
open Mettapedia.OSLF.MeTTaIL.Syntax
open Blocks
open scoped EntryViews ComputedViews Blocks LabelRanks
attribute [local cbv_eval] FreshJoinCertificate.joinEntries_eq

def allTheories := (theoriesOf Source.library (Source.library.length+1) Source.module).toOption.getD []
theorem opened : theoriesOf Source.library (Source.library.length+1) Source.module = .ok allTheories := by
  apply scope_ok
  decide +kernel
def target := (lookupTheory ⟨allTheories,[]⟩ ["mt","Core"]).toOption.getD fallback
theorem found : lookupTheory ⟨allTheories,[]⟩ ["mt","Core"] = .ok target := by rfl
def row : Theory := MeTTaCore.module.theories[1]?.getD ⟨"",[],.extend none []⟩
def prefixScope := (theoriesOf Source.library Source.library.length
  {MeTTaCore.module with theories := MeTTaCore.module.theories.take 1}).toOption.getD []
def expected : Closure := (lookupTheory ⟨prefixScope,[]⟩ ["prim","Prim"]).toOption.getD fallback
def p : Param := ⟨"p",["prim","Prim"]⟩
theorem made : closure prefixScope "MeTTaCore.Core" row = .ok target := by rfl
theorem formal : lookupTheory ⟨prefixScope,[]⟩ p.theory = .ok expected := by rfl
def input : Expr := .apply ["ln","Syntax"] [.apply ["prim","Prim"] []]
def argument : Value × Nat := module_value_state% ((evalExpr ⟨allTheories,[]⟩ 0 input).run 0).toOption
theorem argumentRead : (evalExpr ⟨allTheories,[]⟩ 0 input).run 0 = .ok argument := by
  apply Blocks.ok_of_option
  decide_cbv
theorem member : argument.1.instanceOf.contains expected.name = true := by decide +kernel

def written : LanguageDef := module_language_view% (some ({LanguageDef.empty "constructor table" with
  «types» := typeRows row
  terms := constructors row} : LanguageDef))
theorem sortsKnown : typeRows row = written.types := by rfl
theorem constructorsKnown : constructors row = written.terms := by rfl
def rs := finalRules row
def names : List String := module_labels% (rs.map (·.name))
theorem namesKnown : rs.map (·.name) = names := by rfl
def afterSorts := FreshJoinCertificate.withTypes argument.2 argument.1 written.types
def before := FreshJoinCertificate.withTerms argument.2 afterSorts written.terms
def allKeys := (((FreshJoinCertificate.keys argument.1 ++ written.types.map FreshJoinCertificate.sortName) ++
  written.terms.map FreshJoinCertificate.termName) ++ names.map FreshJoinCertificate.rewriteName)
private def index : LabelRanks.Table := module_label_ranks% allKeys
theorem distinct : allKeys.Nodup := module_distinct_labels% allKeys using index
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.MeTTaToLeanView.Certificate
