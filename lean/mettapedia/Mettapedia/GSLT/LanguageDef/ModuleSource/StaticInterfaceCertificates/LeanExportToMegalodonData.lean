import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LabelRanks
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.Blocks
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option cbv.maxSteps 16000000
set_option maxRecDepth 16384
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Certificate
open Mettapedia.OSLF.MeTTaIL.Syntax
open Blocks
open scoped EntryViews ComputedViews Blocks LabelRanks
attribute [local cbv_eval] FreshJoinCertificate.joinEntries_eq

def allTheories := (theoriesOf Source.library (Source.library.length+1) Source.module).toOption.getD []
theorem opened : theoriesOf Source.library (Source.library.length+1) Source.module = .ok allTheories := by
  apply scope_ok
  decide +kernel
def target := (lookupTheory ⟨allTheories,[]⟩ ["mgk","Kernel"]).toOption.getD fallback
theorem found : lookupTheory ⟨allTheories,[]⟩ ["mgk","Kernel"] = .ok target := by rfl
def row : Theory := MegalodonKernel.module.theories.head?.getD ⟨"",[],.extend none []⟩
theorem made : closure [] "MegalodonKernel.Kernel" row = .ok target := by rfl
def written : LanguageDef := module_language_view% (some ({LanguageDef.empty "constructor table" with
  «types» := typeRows row
  terms := constructors row} : LanguageDef))
theorem sortsKnown : typeRows row = written.types := by rfl
theorem constructorsKnown : constructors row = written.terms := by rfl
def rs := finalRules row
def names : List String := module_labels% (rs.map (·.name))
theorem namesKnown : rs.map (·.name) = names := by rfl
def afterSorts := FreshJoinCertificate.withTypes 0 empty written.types
def before := FreshJoinCertificate.withTerms 0 afterSorts written.terms
def allKeys := (((FreshJoinCertificate.keys empty ++ written.types.map FreshJoinCertificate.sortName) ++
  written.terms.map FreshJoinCertificate.termName) ++ names.map FreshJoinCertificate.rewriteName)
private def index : LabelRanks.Table := module_label_ranks% allKeys
theorem distinct : allKeys.Nodup := module_distinct_labels% allKeys using index
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Certificate
