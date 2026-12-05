import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodonData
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
private def output := tag "MegalodonKernel.Kernel" (FreshJoinCertificate.withRewrites 0 before rs)
private theorem body_shape : row.body = .extend (some (.extend none []))
    ([Block.types (typeRows row),Block.terms (constructors row) []] ++ [Block.rewrites rs]) := by rfl
private theorem sourceRead :
    applyTheory Source.library Source.module ["mgk","Kernel"] [] = .ok ("MegalodonKernel.Kernel",output) := by
  have finished := after_blocks prefixRead headers
  have body : evalExpr ⟨[],[]⟩ 0 row.body 1 = .ok (FreshJoinCertificate.withRewrites 0 before rs,1) := by
    rw [body_shape]
    exact empty_body finished
  have invoked := closed_call (by rfl : row.params = []) made body
  apply EntryStages.applied_theory Source.library Source.module ["mgk","Kernel"] [] allTheories target output 1 opened found
  exact empty_arguments found invoked
private def supplied : LanguageDef := compactSignature before
private theorem supplied_known : suppliedSignature Source.library Source.module ["mgk","Kernel"] [] = some supplied :=
  signature_of_application Source.library Source.module ["mgk","Kernel"] [] "MegalodonKernel.Kernel" 0 before rs sourceRead rfl rfl

private def required : LanguageDef := module_language_view%
  ((applyTheory Source.library Source.module ["MgSig"] []).toOption.map (fun p => represent p.1 p.2))
private theorem required_known : (applyTheory Source.library Source.module ["MgSig"] []).toOption.map
    (fun p => represent p.1 p.2) = some required := by decide +kernel

def included := (checkApplication Source.library Source.module ["MgSig"] ["mgk","Kernel"] [] []).toOption
private theorem accepted : check required supplied = true := by decide_cbv

theorem checked : included = some true :=
  compare_two Source.library Source.module ["MgSig"] ["mgk","Kernel"] [] [] required supplied
    supplied_known required_known accepted
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView
