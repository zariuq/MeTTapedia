module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 05 (Rows 335–415: Hypothesis Sets, `mk_*`, `REFL`, `TRANS`, `MK_COMB`)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 81 rows in `[335..415]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice05

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice05Idxs : List (Fin hlRows.length) :=
  [hlIdx 335, hlIdx 336, hlIdx 337, hlIdx 338, hlIdx 339, hlIdx 340, hlIdx 341, hlIdx 342, hlIdx 343, hlIdx 344,
   hlIdx 345, hlIdx 346, hlIdx 347, hlIdx 348, hlIdx 349, hlIdx 350, hlIdx 351, hlIdx 352, hlIdx 353, hlIdx 354,
   hlIdx 355, hlIdx 356, hlIdx 357, hlIdx 358, hlIdx 359, hlIdx 360, hlIdx 361, hlIdx 362, hlIdx 363, hlIdx 364,
   hlIdx 365, hlIdx 366, hlIdx 367, hlIdx 368, hlIdx 369, hlIdx 370, hlIdx 371, hlIdx 372, hlIdx 373, hlIdx 374,
   hlIdx 375, hlIdx 376, hlIdx 377, hlIdx 378, hlIdx 379, hlIdx 380, hlIdx 381, hlIdx 382, hlIdx 383, hlIdx 384,
   hlIdx 385, hlIdx 386, hlIdx 387, hlIdx 388, hlIdx 389, hlIdx 390, hlIdx 391, hlIdx 392, hlIdx 393, hlIdx 394,
   hlIdx 395, hlIdx 396, hlIdx 397, hlIdx 398, hlIdx 399, hlIdx 400, hlIdx 401, hlIdx 402, hlIdx 403, hlIdx 404,
   hlIdx 405, hlIdx 406, hlIdx 407, hlIdx 408, hlIdx 409, hlIdx 410, hlIdx 411, hlIdx 412, hlIdx 413, hlIdx 414,
   hlIdx 415]

theorem slice05_rows_sound :
    ∀ i ∈ slice05Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice05Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asTy?_eq_some, HLVal.asTy?_ty,
    HLVal.asTys?_eq_some, HLVal.asTys?_tys,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    HLVal.asThm?_eq_some, HLVal.asThm?_thm,
    HLVal.asThms?_eq_some, HLVal.asThms?_thms,
    HLVal.asTyPairs?_eq_some, HLVal.asTyPairs?_tyPairs,
    HLVal.asTmPairs?_eq_some, HLVal.asTmPairs?_tmPairs,
    HLVal.asFunTy?_eq_some, HLVal.asFunTy?_funTy,
    HLVal.asSplitEq?_eq_some, HLVal.asSplitEq?_splitEq,
    HLVal.asKR?_eq_some, HLVal.asKR?_kr,
    HLVal.asTR?_eq_some, HLVal.asTR?_tr,
    HLVal.asYR?_eq_some, HLVal.asYR?_yr,
    HLVal.asMatchR?_eq_some, HLVal.asMatchR?_matchR,
    HLVal.asOptTy?_eq_some, HLVal.asOptTy?_optTy,
    HLVal.asOptNat?_eq_some, HLVal.asOptNat?_optNat,
    HLVal.asTyCons?_eq_some, HLVal.asTyCons?_tyCons,
    HLVal.asCons?_eq_some, HLVal.asCons?_cons,
    HLVal.asThy?_eq_some, HLVal.asThy?_thy,
    HLVal.asReason?_eq_some, HLVal.asReason?_reason,
    existsAconv_tmcons_of_namedOrder, existsAconv, existsAconvK,
    forallExistsAconv_tmcons, forallExistsAconv, forallExistsAconvK,
    mkType_eq_k, mkType, mkTypeK, mkTypeK2,
    mkConstAt_eq_k, mkConstAt, mkConstK, mkConstK2,
    tyMatch_Tyvar, tyMatch_Tyapp_Tyapp, tyMatch, tyMatchVar, tyMatchVarK, tyMatchApp,
    tyMatchList_tycons_tycons, tyMatchList, tyMatchListK,
    typLookup_cons, typLookup, typLookupK,
    mkComb?_of_typeOf, mkComb?, mkCombK?, mkCombK2, mkAbs
  ]

#print axioms slice05_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice05
