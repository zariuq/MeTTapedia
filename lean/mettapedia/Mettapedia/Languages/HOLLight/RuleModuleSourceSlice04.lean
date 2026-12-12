module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 04 (Rows 243–334: `vsubst`, `inst`, `safe_mk_eq`, `split_eq`, `alphaorder`)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 92 rows in `[243..334]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice04

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice04Idxs : List (Fin hlRows.length) :=
  [hlIdx 243, hlIdx 244, hlIdx 245, hlIdx 246, hlIdx 247, hlIdx 248, hlIdx 249, hlIdx 250, hlIdx 251, hlIdx 252,
   hlIdx 253, hlIdx 254, hlIdx 255, hlIdx 256, hlIdx 257, hlIdx 258, hlIdx 259, hlIdx 260, hlIdx 261, hlIdx 262,
   hlIdx 263, hlIdx 264, hlIdx 265, hlIdx 266, hlIdx 267, hlIdx 268, hlIdx 269, hlIdx 270, hlIdx 271, hlIdx 272,
   hlIdx 273, hlIdx 274, hlIdx 275, hlIdx 276, hlIdx 277, hlIdx 278, hlIdx 279, hlIdx 280, hlIdx 281, hlIdx 282,
   hlIdx 283, hlIdx 284, hlIdx 285, hlIdx 286, hlIdx 287, hlIdx 288, hlIdx 289, hlIdx 290, hlIdx 291, hlIdx 292,
   hlIdx 293, hlIdx 294, hlIdx 295, hlIdx 296, hlIdx 297, hlIdx 298, hlIdx 299, hlIdx 300, hlIdx 301, hlIdx 302,
   hlIdx 303, hlIdx 304, hlIdx 305, hlIdx 306, hlIdx 307, hlIdx 308, hlIdx 309, hlIdx 310, hlIdx 311, hlIdx 312,
   hlIdx 313, hlIdx 314, hlIdx 315, hlIdx 316, hlIdx 317, hlIdx 318, hlIdx 319, hlIdx 320, hlIdx 321, hlIdx 322,
   hlIdx 323, hlIdx 324, hlIdx 325, hlIdx 326, hlIdx 327, hlIdx 328, hlIdx 329, hlIdx 330, hlIdx 331, hlIdx 332,
   hlIdx 333, hlIdx 334]

private theorem ordaSpec_abs_const (env : TmPairs) (v b : HTerm) (n : Str) (ty : HTy) :
    ordaSpec env (.Abs v b) (.Const n ty) = some .gt := by cases v <;> rfl

private theorem ordaSpec_abs_varTerm (env : TmPairs) (v b : HTerm) (n : Str) (ty : HTy) :
    ordaSpec env (.Abs v b) (.Var n ty) = some .gt := by cases v <;> rfl

private theorem ordaSpec_abs_comb (env : TmPairs) (v b f x : HTerm) :
    ordaSpec env (.Abs v b) (.Comb f x) = some .gt := by cases v <;> rfl

theorem slice04_rows_sound :
    ∀ i ∈ slice04Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice04Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asTy?_eq_some, HLVal.asTy?_ty,
    HLVal.asTys?_eq_some, HLVal.asTys?_tys,
    HLVal.asTyPairs?_eq_some, HLVal.asTyPairs?_tyPairs,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    HLVal.asTmPairs?_eq_some, HLVal.asTmPairs?_tmPairs,
    HLVal.asVsR?_eq_some, HLVal.asVsR?_vsR,
    HLVal.asInstR?_eq_some, HLVal.asInstR?_instR,
    HLVal.asSplitEq?_eq_some, HLVal.asSplitEq?_splitEq,
    VsubstSpec, vsubstGood_cons, vsubstGood, vsubstGoodK, vsubstPairGood,
    vsFilter_cons, vsFilter, vsFilterK, vsCapture_cons, vsCapture, vsCaptureK, vsCaptureK2,
    instFrees, safeMkEq?, splitEq_comb_comb_const, splitEq, splitEqK,
    ordaSpec_nil, ordaSpec_comb_of, ordaSpec_abs_var,
    ordaSpec_abs_const, ordaSpec_abs_varTerm, ordaSpec_abs_comb,
    ordaSpec, ordaContK?,
    ordavSpec_cons, ordavSpec, ordavK
  ]

#print axioms slice04_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice04
