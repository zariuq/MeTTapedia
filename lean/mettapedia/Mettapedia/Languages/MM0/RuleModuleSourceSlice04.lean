module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 04 (Rows 286–380)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 95 rows in `[286..380]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice04

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice04Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 286, mm0Idx 287, mm0Idx 288, mm0Idx 289, mm0Idx 290, mm0Idx 291, mm0Idx 292, mm0Idx 293, mm0Idx 294, mm0Idx 295,
   mm0Idx 296, mm0Idx 297, mm0Idx 298, mm0Idx 299, mm0Idx 300, mm0Idx 301, mm0Idx 302, mm0Idx 303, mm0Idx 304, mm0Idx 305,
   mm0Idx 306, mm0Idx 307, mm0Idx 308, mm0Idx 309, mm0Idx 310, mm0Idx 311, mm0Idx 312, mm0Idx 313, mm0Idx 314, mm0Idx 315,
   mm0Idx 316, mm0Idx 317, mm0Idx 318, mm0Idx 319, mm0Idx 320, mm0Idx 321, mm0Idx 322, mm0Idx 323, mm0Idx 324, mm0Idx 325,
   mm0Idx 326, mm0Idx 327, mm0Idx 328, mm0Idx 329, mm0Idx 330, mm0Idx 331, mm0Idx 332, mm0Idx 333, mm0Idx 334, mm0Idx 335,
   mm0Idx 336, mm0Idx 337, mm0Idx 338, mm0Idx 339, mm0Idx 340, mm0Idx 341, mm0Idx 342, mm0Idx 343, mm0Idx 344, mm0Idx 345,
   mm0Idx 346, mm0Idx 347, mm0Idx 348, mm0Idx 349, mm0Idx 350, mm0Idx 351, mm0Idx 352, mm0Idx 353, mm0Idx 354, mm0Idx 355,
   mm0Idx 356, mm0Idx 357, mm0Idx 358, mm0Idx 359, mm0Idx 360, mm0Idx 361, mm0Idx 362, mm0Idx 363, mm0Idx 364, mm0Idx 365,
   mm0Idx 366, mm0Idx 367, mm0Idx 368, mm0Idx 369, mm0Idx 370, mm0Idx 371, mm0Idx 372, mm0Idx 373, mm0Idx 374, mm0Idx 375,
   mm0Idx 376, mm0Idx 377, mm0Idx 378, mm0Idx 379, mm0Idx 380]

theorem slice04_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice04Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice04Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBuildRes?_eq_some, MM0Val.asBuildRes?_buildRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps,
    MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet, MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth,
    MM0Val.asMbCtx?_eq_some, MM0Val.asMbCtx?_mbCtx, MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr,
    MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbState?_eq_some, MM0Val.asMbState?_mbState, MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asPCmd?_eq_some, MM0Val.asPCmd?_pCmd,
    MM0Val.asPCmdList?_eq_some, MM0Val.asPCmdList?_pCmdList, MM0Val.asPEnv?_eq_some, MM0Val.asPEnv?_pEnv,
    MM0Val.asRefRes?_eq_some, MM0Val.asRefRes?_refRes, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList, MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods,
    MM0Val.asStateRes?_eq_some, MM0Val.asStateRes?_stateRes, MM0Val.asStepOut?_eq_some, MM0Val.asStepOut?_stepOut,
    MM0Val.asTable?_eq_some, MM0Val.asTable?_table, MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry,
    MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry, MM0Val.asThmRunRes?_eq_some, MM0Val.asThmRunRes?_thmRunRes,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asThyRes?_eq_some, MM0Val.asThyRes?_thyRes,
    MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList, MM0Val.asUEnv?_eq_some, MM0Val.asUEnv?_uEnv,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, MM0Val.asUMode?_eq_some, MM0Val.asUMode?_uMode,
    opt_bind_some, opt_obind_some, opt_map_some,
    thyPutHoleFn, thyFillHoleCycFn, thyFillHoleCycSemFn, thyFillHoleKtFn,
    mmbStepProofs?, mmbStepProofsGo?, mmbGoStk?, mmbGoStkStep,
    mmbGoSo?, mmbGoSoStep, mmbTermStepNsFn, mmbTermStepSvFn,
    mmbThmStepNsFn, mmbThmStepSvFn, mmbGoCold?, mmbGoColdStep,
    mmbGoRef?, mmbGoRefStep, mmbGoConvref?, mmbGoConvrefStep,
    mmbGoRefl?, mmbGoReflStep
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice04
