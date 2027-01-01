module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Static signature certificate for LeanExportToMegalodon -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option cbv.maxSteps 16000000
set_option maxRecDepth 16384
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView
open Mettapedia.OSLF.MeTTaIL.Syntax
open Blocks Certificate
open scoped ComputedViews
attribute [local cbv_eval] FreshJoinCertificate.joinEntries_eq
private theorem fresh :
    FreshJoinCertificate.typesFresh 0 empty written.types = true ∧
    FreshJoinCertificate.termsFresh 0 afterSorts written.terms = true ∧
    FreshJoinCertificate.freshRewriteNames 0 before names = true :=
  FreshJoinCertificate.three_blocks 0 empty written.types written.terms names (by rfl) distinct
private theorem prefixRead : [Block.types (typeRows row),Block.terms (constructors row) []].foldlM
    (applyBlock 0) empty = .ok before := by
  rw [sortsKnown,constructorsKnown]
  exact first_blocks fresh.1 fresh.2.1
private theorem headers : FreshJoinCertificate.freshRewrites 0 before rs = true := by
  unfold FreshJoinCertificate.freshRewrites
  rw [namesKnown]
  exact fresh.2.2
private def output := tag "MegalodonTerms.Syntax" (FreshJoinCertificate.withRewrites 0 before rs)
private theorem body_shape : row.body = .extend (some (.extend none []))
    ([Block.types (typeRows row),Block.terms (constructors row) []] ++ [Block.rewrites rs]) := by rfl
private theorem sourceRead :
    applyTheory Source.library Source.module ["mgk","Syntax"] [] = .ok ("MegalodonTerms.Syntax",output) := by
  have finished := after_blocks prefixRead headers
  have body : evalExpr ⟨[],[]⟩ 0 row.body 1 = .ok (FreshJoinCertificate.withRewrites 0 before rs,1) := by
    rw [body_shape]
    exact empty_body finished
  have invoked := closed_call (by rfl : row.params = []) made body
  apply EntryStages.applied_theory Source.library Source.module ["mgk","Syntax"] [] allTheories target output 1 opened found
  exact empty_arguments found invoked
private def supplied : LanguageDef.Source := compactSignature before
private theorem supplied_known : suppliedSignature Source.library Source.module ["mgk","Syntax"] [] = some supplied :=
  signature_of_application Source.library Source.module ["mgk","Syntax"] [] "MegalodonTerms.Syntax" 0 before rs sourceRead rfl rfl

private def required : LanguageDef.Source := module_language_view%
  ((applyTheory Source.library Source.module ["MgSig"] []).toOption.map (fun p => represent p.1 p.2))
private theorem required_known : (applyTheory Source.library Source.module ["MgSig"] []).toOption.map
    (fun p => represent p.1 p.2) = some required := by decide +kernel

def included := (checkApplication Source.library Source.module ["MgSig"] ["mgk","Syntax"] [] []).toOption
private theorem accepted : check required supplied = true := by decide_cbv

theorem checked : included = some true :=
  compare_two Source.library Source.module ["MgSig"] ["mgk","Syntax"] [] [] required supplied
    supplied_known required_known accepted
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView

end
