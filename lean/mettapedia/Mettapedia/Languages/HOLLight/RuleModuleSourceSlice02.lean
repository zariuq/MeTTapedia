module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 02 (Rows 73–156: Builtin Names, Types & Terms Comparison)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 84 rows in `[73..156]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice02

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice02Idxs : List (Fin hlRows.length) :=
  [hlIdx 73, hlIdx 74, hlIdx 75, hlIdx 76, hlIdx 77, hlIdx 78, hlIdx 79, hlIdx 80, hlIdx 81, hlIdx 82,
   hlIdx 83, hlIdx 84, hlIdx 85, hlIdx 86, hlIdx 87, hlIdx 88, hlIdx 89, hlIdx 90, hlIdx 91, hlIdx 92,
   hlIdx 93, hlIdx 94, hlIdx 95, hlIdx 96, hlIdx 97, hlIdx 98, hlIdx 99, hlIdx 100, hlIdx 101, hlIdx 102,
   hlIdx 103, hlIdx 104, hlIdx 105, hlIdx 106, hlIdx 107, hlIdx 108, hlIdx 109, hlIdx 110, hlIdx 111, hlIdx 112,
   hlIdx 113, hlIdx 114, hlIdx 115, hlIdx 116, hlIdx 117, hlIdx 118, hlIdx 119, hlIdx 120, hlIdx 121, hlIdx 122,
   hlIdx 123, hlIdx 124, hlIdx 125, hlIdx 126, hlIdx 127, hlIdx 128, hlIdx 129, hlIdx 130, hlIdx 131, hlIdx 132,
   hlIdx 133, hlIdx 134, hlIdx 135, hlIdx 136, hlIdx 137, hlIdx 138, hlIdx 139, hlIdx 140, hlIdx 141, hlIdx 142,
   hlIdx 143, hlIdx 144, hlIdx 145, hlIdx 146, hlIdx 147, hlIdx 148, hlIdx 149, hlIdx 150, hlIdx 151, hlIdx 152,
   hlIdx 153, hlIdx 154, hlIdx 155, hlIdx 156]

theorem slice02_rows_sound :
    ∀ i ∈ slice02Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice02Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asNib?_eq_some, HLVal.asNib?_nib,
    HLVal.asByte?_eq_some, HLVal.asByte?_byte,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asTy?_eq_some, HLVal.asTy?_ty,
    HLVal.asTys?_eq_some, HLVal.asTys?_tys,
    HLVal.asFunTy?_eq_some, HLVal.asFunTy?_funTy,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    nmBool, nmFun, nmEq, nmA, nmB, nmSmallA, nmSmallR, nmInd, nmAt,
    nmT, nmAnd, nmImp, nmAll, nmEx, nmF, nmNeg, nmOneOne, nmOnto,
    nmP, nmQ, nmFSmall, nmBigP, nmX, nmTSmall, nmX1, nmX2, nmY, nmG2064, nmG2069,
    boolTy, aty, mkFunTy, destFunTy_two, destFunTy, destFunK,
    cmpType_Tyapp_Tyapp, cmpType, cmpTypeK, cmpTypes_tycons_tycons, cmpTypes, cmpTypesK, tyEq,
    cmpLeaf, cmpLeafK, cmpTerm_Comb_Comb, cmpTerm_Abs_Abs, cmpTerm, cmpTermK, tmEq,
    tmsEq_tmcons_tmcons, tmsEq, tmsEqK
  ]

#print axioms slice02_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice02
