module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 06 (Rows 477–568)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 92 rows in `[477..568]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice06

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice06Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 477, mm0Idx 478, mm0Idx 479, mm0Idx 480, mm0Idx 481, mm0Idx 482, mm0Idx 483, mm0Idx 484, mm0Idx 485, mm0Idx 486,
   mm0Idx 487, mm0Idx 488, mm0Idx 489, mm0Idx 490, mm0Idx 491, mm0Idx 492, mm0Idx 493, mm0Idx 494, mm0Idx 495, mm0Idx 496,
   mm0Idx 497, mm0Idx 498, mm0Idx 499, mm0Idx 500, mm0Idx 501, mm0Idx 502, mm0Idx 503, mm0Idx 504, mm0Idx 505, mm0Idx 506,
   mm0Idx 507, mm0Idx 508, mm0Idx 509, mm0Idx 510, mm0Idx 511, mm0Idx 512, mm0Idx 513, mm0Idx 514, mm0Idx 515, mm0Idx 516,
   mm0Idx 517, mm0Idx 518, mm0Idx 519, mm0Idx 520, mm0Idx 521, mm0Idx 522, mm0Idx 523, mm0Idx 524, mm0Idx 525, mm0Idx 526,
   mm0Idx 527, mm0Idx 528, mm0Idx 529, mm0Idx 530, mm0Idx 531, mm0Idx 532, mm0Idx 533, mm0Idx 534, mm0Idx 535, mm0Idx 536,
   mm0Idx 537, mm0Idx 538, mm0Idx 539, mm0Idx 540, mm0Idx 541, mm0Idx 542, mm0Idx 543, mm0Idx 544, mm0Idx 545, mm0Idx 546,
   mm0Idx 547, mm0Idx 548, mm0Idx 549, mm0Idx 550, mm0Idx 551, mm0Idx 552, mm0Idx 553, mm0Idx 554, mm0Idx 555, mm0Idx 556,
   mm0Idx 557, mm0Idx 558, mm0Idx 559, mm0Idx 560, mm0Idx 561, mm0Idx 562, mm0Idx 563, mm0Idx 564, mm0Idx 565, mm0Idx 566,
   mm0Idx 567, mm0Idx 568]

theorem slice06_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice06Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice06Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asBoundDep?_eq_some, MM0Val.asBoundDep?_boundDep, MM0Val.asBoundDepList?_eq_some, MM0Val.asBoundDepList?_boundDepList,
    MM0Val.asBuildRes?_eq_some, MM0Val.asBuildRes?_buildRes, MM0Val.asCell?_eq_some, MM0Val.asCell?_cell,
    MM0Val.asCtaBndRes?_eq_some, MM0Val.asCtaBndRes?_ctaBndRes, MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody,
    MM0Val.asDepRes?_eq_some, MM0Val.asDepRes?_depRes, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr, MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList,
    MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie, MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth,
    MM0Val.asMbCtx?_eq_some, MM0Val.asMbCtx?_mbCtx, MM0Val.asMbEnv?_eq_some, MM0Val.asMbEnv?_mbEnv,
    MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr, MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList,
    MM0Val.asMbHoles?_eq_some, MM0Val.asMbHoles?_mbHoles, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbState?_eq_some, MM0Val.asMbState?_mbState, MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy,
    MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList, MM0Val.asMode?_eq_some, MM0Val.asMode?_mode,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asOptNat?_eq_some, MM0Val.asOptNat?_optNat,
    MM0Val.asPolicy?_eq_some, MM0Val.asPolicy?_policy, MM0Val.asPopRes?_eq_some, MM0Val.asPopRes?_popRes,
    MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList, MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asStateRes?_eq_some, MM0Val.asStateRes?_stateRes,
    MM0Val.asTable?_eq_some, MM0Val.asTable?_table, MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry,
    MM0Val.asThmArgsRes?_eq_some, MM0Val.asThmArgsRes?_thmArgsRes, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThmRunRes?_eq_some, MM0Val.asThmRunRes?_thmRunRes, MM0Val.asThy?_eq_some, MM0Val.asThy?_thy,
    MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList, MM0Val.asUEnv?_eq_some, MM0Val.asUEnv?_uEnv,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, MM0Val.asUMode?_eq_some, MM0Val.asUMode?_uMode,
    MM0Val.asUnifyRes?_eq_some, MM0Val.asUnifyRes?_unifyRes, opt_bind_some, opt_obind_some, opt_map_some, mmbTermBld2?, mmbTermDeps?,
    mmbTermBld3Fn, mmbThmTermDeps?, mmbThmTermDeps1?, mmbThmTermDepsGo?,
    mmbThmTermDepsGo2?, mmbThmTermDepsGo2Step, mmbDefDeps?, mmbDefDepsB?,
    mmbDefDepsBStep, mmbDefDepsR?, mmbDefDepsRStep, mmbStripBdlFn,
    mmbStripBdlGFn, mmbStripBdlGStep, mmbAddRetBdlFn, mmbAddRetBdlGFn,
    mmbAddRetBdlGStep, mmbThmRun?, mmbThmRun1?, mmbThmRun1b?,
    mmbThmRun2?, mmbThmRun3Fn, mmbThmRun4Fn, mmbCheckThmArgs?,
    mmbCtaReg?, mmbCtaRegG?, mmbCtaRegGStep, mmbCtaGo?,
    mmbCtaBndStepFn, mmbCtaBndChkFn, mmbCtaBndChk2Fn, mmbCtaBndPutFn,
    mmbCtaBndNext?, mmbCtaBndNextStep, mmbCtaRegChkFn, mmbCtaRegChk2Fn,
    mmbCtaRegPutFn, mmbCtaRegNext?, mmbCtaRegNextStep, mmbAllDisjBdlFn,
    mmbDoDummy?, mmbDoDummyG?
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice06
