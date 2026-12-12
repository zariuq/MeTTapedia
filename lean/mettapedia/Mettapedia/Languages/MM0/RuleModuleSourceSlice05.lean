module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 05 (Rows 381–476)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 96 rows in `[381..476]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice05

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice05Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 381, mm0Idx 382, mm0Idx 383, mm0Idx 384, mm0Idx 385, mm0Idx 386, mm0Idx 387, mm0Idx 388, mm0Idx 389, mm0Idx 390,
   mm0Idx 391, mm0Idx 392, mm0Idx 393, mm0Idx 394, mm0Idx 395, mm0Idx 396, mm0Idx 397, mm0Idx 398, mm0Idx 399, mm0Idx 400,
   mm0Idx 401, mm0Idx 402, mm0Idx 403, mm0Idx 404, mm0Idx 405, mm0Idx 406, mm0Idx 407, mm0Idx 408, mm0Idx 409, mm0Idx 410,
   mm0Idx 411, mm0Idx 412, mm0Idx 413, mm0Idx 414, mm0Idx 415, mm0Idx 416, mm0Idx 417, mm0Idx 418, mm0Idx 419, mm0Idx 420,
   mm0Idx 421, mm0Idx 422, mm0Idx 423, mm0Idx 424, mm0Idx 425, mm0Idx 426, mm0Idx 427, mm0Idx 428, mm0Idx 429, mm0Idx 430,
   mm0Idx 431, mm0Idx 432, mm0Idx 433, mm0Idx 434, mm0Idx 435, mm0Idx 436, mm0Idx 437, mm0Idx 438, mm0Idx 439, mm0Idx 440,
   mm0Idx 441, mm0Idx 442, mm0Idx 443, mm0Idx 444, mm0Idx 445, mm0Idx 446, mm0Idx 447, mm0Idx 448, mm0Idx 449, mm0Idx 450,
   mm0Idx 451, mm0Idx 452, mm0Idx 453, mm0Idx 454, mm0Idx 455, mm0Idx 456, mm0Idx 457, mm0Idx 458, mm0Idx 459, mm0Idx 460,
   mm0Idx 461, mm0Idx 462, mm0Idx 463, mm0Idx 464, mm0Idx 465, mm0Idx 466, mm0Idx 467, mm0Idx 468, mm0Idx 469, mm0Idx 470,
   mm0Idx 471, mm0Idx 472, mm0Idx 473, mm0Idx 474, mm0Idx 475, mm0Idx 476]

theorem slice05_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice05Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice05Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBuildRes?_eq_some, MM0Val.asBuildRes?_buildRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody,
    MM0Val.asDepRes?_eq_some, MM0Val.asDepRes?_depRes, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asMbCtx?_eq_some, MM0Val.asMbCtx?_mbCtx, MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr,
    MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy, MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList,
    MM0Val.asMode?_eq_some, MM0Val.asMode?_mode, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    MM0Val.asPopRes?_eq_some, MM0Val.asPopRes?_popRes, MM0Val.asRefRes?_eq_some, MM0Val.asRefRes?_refRes,
    MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList, MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry,
    MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, opt_bind_some, opt_obind_some, opt_map_some, mmbCongStep?, mmbCongG?,
    mmbZipCoconv?, mmbPopExprs?, mmbPopExprsGo?, mmbChkRegSortFn,
    mmbChkArgDepFn, mmbChkArgDepGFn, mmbTermBuild?, mmbTermBuildM?,
    mmbTermBuildThm?, mmbTermThm1Fn, mmbTermThm2Fn, mmbChk2argDepsFn,
    mmbChk2argDeps2Fn, mmbChk2argDeps3Fn
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice05
