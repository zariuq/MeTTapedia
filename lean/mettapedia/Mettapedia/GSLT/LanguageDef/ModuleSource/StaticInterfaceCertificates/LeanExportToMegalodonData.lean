module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LabelRanks
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.Blocks
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LabelRanks
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.Blocks
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages
import all Mettapedia.GSLT.LanguageDef.ModuleSource.FreshJoinCertificate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceProjection
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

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
def target := (lookupTheory ⟨allTheories,[]⟩ ["mgk","Syntax"]).toOption.getD fallback
theorem found : lookupTheory ⟨allTheories,[]⟩ ["mgk","Syntax"] = .ok target := by rfl
def row : Theory := MegalodonTerms.module.theories.head?.getD ⟨"",[],.extend none []⟩
theorem made : closure [] "MegalodonTerms.Syntax" row = .ok target := by rfl
def written : LanguageDef.Source := module_language_view% (some ({LanguageDef.Source.empty "constructor table" with
  «types» := typeRows row
  terms := constructors row} : LanguageDef.Source))
theorem sortsKnown : typeRows row = written.types := by rfl
theorem constructorsKnown : constructors row = written.terms := by rfl
def rs := finalRules row
def names : List String := module_labels% (rs.map (·.name))
theorem namesKnown : rs.map (·.name) = names := by rfl
def afterSorts := FreshJoinCertificate.withTypes 0 empty written.types
def before := FreshJoinCertificate.withTerms 0 afterSorts written.terms
def allKeys := (((FreshJoinCertificate.keys empty ++ written.types.map FreshJoinCertificate.sortName) ++
  written.terms.map FreshJoinCertificate.termName) ++ names.map FreshJoinCertificate.rewriteName)
def index : LabelRanks.Table := module_label_ranks% allKeys
theorem distinct : allKeys.Nodup := module_distinct_labels% allKeys using index
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Certificate

end
