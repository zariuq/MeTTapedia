module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 06 (Rows 416–497: Remaining Primitive Rules & Theory Operations)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 82 rows in `[416..497]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice06

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice06Idxs : List (Fin hlRows.length) :=
  [hlIdx 416, hlIdx 417, hlIdx 418, hlIdx 419, hlIdx 420, hlIdx 421, hlIdx 422, hlIdx 423, hlIdx 424, hlIdx 425,
   hlIdx 426, hlIdx 427, hlIdx 428, hlIdx 429, hlIdx 430, hlIdx 431, hlIdx 432, hlIdx 433, hlIdx 434, hlIdx 435,
   hlIdx 436, hlIdx 437, hlIdx 438, hlIdx 439, hlIdx 440, hlIdx 441, hlIdx 442, hlIdx 443, hlIdx 444, hlIdx 445,
   hlIdx 446, hlIdx 447, hlIdx 448, hlIdx 449, hlIdx 450, hlIdx 451, hlIdx 452, hlIdx 453, hlIdx 454, hlIdx 455,
   hlIdx 456, hlIdx 457, hlIdx 458, hlIdx 459, hlIdx 460, hlIdx 461, hlIdx 462, hlIdx 463, hlIdx 464, hlIdx 465,
   hlIdx 466, hlIdx 467, hlIdx 468, hlIdx 469, hlIdx 470, hlIdx 471, hlIdx 472, hlIdx 473, hlIdx 474, hlIdx 475,
   hlIdx 476, hlIdx 477, hlIdx 478, hlIdx 479, hlIdx 480, hlIdx 481, hlIdx 482, hlIdx 483, hlIdx 484, hlIdx 485,
   hlIdx 486, hlIdx 487, hlIdx 488, hlIdx 489, hlIdx 490, hlIdx 491, hlIdx 492, hlIdx 493, hlIdx 494, hlIdx 495,
   hlIdx 496, hlIdx 497]

theorem slice06_rows_sound :
    ∀ i ∈ slice06Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice06Idxs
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
    HLVal.asSplitEq?_eq_some, HLVal.asSplitEq?_splitEq,
    HLVal.asKR?_eq_some, HLVal.asKR?_kr,
    HLVal.asOptTy?_eq_some, HLVal.asOptTy?_optTy,
    HLVal.asOptNat?_eq_some, HLVal.asOptNat?_optNat,
    HLVal.asTyCons?_eq_some, HLVal.asTyCons?_tyCons,
    HLVal.asCons?_eq_some, HLVal.asCons?_cons,
    HLVal.asThy?_eq_some, HLVal.asThy?_thy,
    HLVal.asThyR?_eq_some, HLVal.asThyR?_thyR,
    HLVal.asThyThmR?_eq_some, HLVal.asThyThmR?_thyThmR,
    HLVal.asTydefR?_eq_some, HLVal.asTydefR?_tydefR,
    HLVal.asReason?_eq_some, HLVal.asReason?_reason,
    initialTheory,
    getTypeArity_cons, getTypeArity, getTypeArityK,
    getConstType_cons, getConstType, getConstTypeK,
    canGetConst_eq_k, canGetConst, canGetConstK,
    newType_eq_k, newType, newTypeK,
    newConstant_eq_k, newConstant, newConstantK,
    newAxiom?_of_typeOf, newAxiom?, newAxiomK,
    newBasicDefinition?_eq_k, newBasicDefinition?, newDefK?, newDefK2?, newDefK3?, newDefK4?,
    newBasicTypeDefinition?_eq_k, newBasicTypeDefinition?,
    tydef1?, tydef2?, tydef3?, tydef4?, tydef5?, tydef5b?, tydef6?
  ]

#print axioms slice06_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice06
