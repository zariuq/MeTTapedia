module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.MeTTaToLeanData
@[expose] public section

/-! # Static signature certificate for MeTTaToLean -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option cbv.maxSteps 16000000
set_option maxRecDepth 16384
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.MeTTaToLeanView
open Mettapedia.OSLF.MeTTaIL.Syntax
open Blocks Certificate
open scoped ComputedViews
attribute [local cbv_eval] FreshJoinCertificate.joinEntries_eq
private theorem fresh :
    FreshJoinCertificate.typesFresh argument.2 argument.1 written.types = true ∧
    FreshJoinCertificate.termsFresh argument.2 afterSorts written.terms = true ∧
    FreshJoinCertificate.freshRewriteNames argument.2 before names = true :=
  FreshJoinCertificate.three_blocks argument.2 argument.1 written.types written.terms names (by rfl) distinct
private theorem prefixRead : [Block.types (typeRows row),Block.terms (constructors row) []].foldlM
    (applyBlock argument.2) argument.1 = .ok before := by
  rw [sortsKnown,constructorsKnown]
  exact first_blocks fresh.1 fresh.2.1
private theorem headers : FreshJoinCertificate.freshRewrites argument.2 before rs = true := by
  unfold FreshJoinCertificate.freshRewrites
  rw [namesKnown]
  exact fresh.2.2
private def output := tag "MeTTaCore.Core" (FreshJoinCertificate.withRewrites argument.2 before rs)
private theorem body_shape : row.body = .extend (some (.ref p.name))
    ([Block.types (typeRows row),Block.terms (constructors row) []] ++ [Block.rewrites rs]) := by rfl
private theorem bodyDone :
    (evalExpr ⟨prefixScope,[(p.name,argument.1)]⟩ argument.2 row.body).run (argument.2+1) =
      .ok (FreshJoinCertificate.withRewrites argument.2 before rs,argument.2+1) := by
  rw [body_shape]
  exact unary_body (after_blocks prefixRead headers)

private theorem called : (target.run [argument.1]).run argument.2 = .ok (output,argument.2+1) :=
  EntryStages.created_call prefixScope "MeTTaCore.Core" row p expected target argument.1
    (FreshJoinCertificate.withRewrites argument.2 before rs) argument.2 (argument.2+1)
    rfl formal made member bodyDone

private theorem runExpr : (evalExpr ⟨allTheories,[]⟩ 0 (.apply ["mt","Core"] [input])).run 0 = .ok (output,argument.2+1) :=
  (EntryStages.unary_eval ⟨allTheories,[]⟩ 0 0 ["mt","Core"] input argument argumentRead).trans
    (unary_found allTheories ["mt","Core"] target argument output (argument.2+1) found called)

private theorem sourceRead :
    applyTheory Source.library Source.module ["mt","Core"] [input] = .ok ("MeTTaCore.Core",output) :=
  EntryStages.applied_theory Source.library Source.module ["mt","Core"] [input] allTheories target output
    (argument.2+1) opened found runExpr

private def supplied : LanguageDef.Source := compactSignature before
private theorem supplied_known : suppliedSignature Source.library Source.module ["mt","Core"] [input] = some supplied :=
  signature_of_application Source.library Source.module ["mt","Core"] [input] "MeTTaCore.Core" argument.2 before rs sourceRead rfl rfl

private def required : LanguageDef.Source := module_language_view%
  ((applyTheory Source.library Source.module ["CoreLeanSig"] []).toOption.map (fun p => represent p.1 p.2))
private theorem required_known : (applyTheory Source.library Source.module ["CoreLeanSig"] []).toOption.map
    (fun p => represent p.1 p.2) = some required := by decide +kernel

def included := (checkApplication Source.library Source.module ["CoreLeanSig"] ["mt","Core"] [] [.apply ["ln","Syntax"] [.apply ["prim","Prim"] []]]).toOption
private theorem accepted : check required supplied = true := by decide_cbv

theorem checked : included = some true :=
  compare_two Source.library Source.module ["CoreLeanSig"] ["mt","Core"] [] [input] required supplied
    supplied_known required_known accepted
end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.MeTTaToLeanView

end
