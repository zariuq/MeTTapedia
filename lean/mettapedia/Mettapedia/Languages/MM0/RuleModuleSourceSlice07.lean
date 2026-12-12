module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 07 (Rows 569–667)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 99 rows in `[569..667]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice07

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice07Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 569, mm0Idx 570, mm0Idx 571, mm0Idx 572, mm0Idx 573, mm0Idx 574, mm0Idx 575, mm0Idx 576, mm0Idx 577, mm0Idx 578,
   mm0Idx 579, mm0Idx 580, mm0Idx 581, mm0Idx 582, mm0Idx 583, mm0Idx 584, mm0Idx 585, mm0Idx 586, mm0Idx 587, mm0Idx 588,
   mm0Idx 589, mm0Idx 590, mm0Idx 591, mm0Idx 592, mm0Idx 593, mm0Idx 594, mm0Idx 595, mm0Idx 596, mm0Idx 597, mm0Idx 598,
   mm0Idx 599, mm0Idx 600, mm0Idx 601, mm0Idx 602, mm0Idx 603, mm0Idx 604, mm0Idx 605, mm0Idx 606, mm0Idx 607, mm0Idx 608,
   mm0Idx 609, mm0Idx 610, mm0Idx 611, mm0Idx 612, mm0Idx 613, mm0Idx 614, mm0Idx 615, mm0Idx 616, mm0Idx 617, mm0Idx 618,
   mm0Idx 619, mm0Idx 620, mm0Idx 621, mm0Idx 622, mm0Idx 623, mm0Idx 624, mm0Idx 625, mm0Idx 626, mm0Idx 627, mm0Idx 628,
   mm0Idx 629, mm0Idx 630, mm0Idx 631, mm0Idx 632, mm0Idx 633, mm0Idx 634, mm0Idx 635, mm0Idx 636, mm0Idx 637, mm0Idx 638,
   mm0Idx 639, mm0Idx 640, mm0Idx 641, mm0Idx 642, mm0Idx 643, mm0Idx 644, mm0Idx 645, mm0Idx 646, mm0Idx 647, mm0Idx 648,
   mm0Idx 649, mm0Idx 650, mm0Idx 651, mm0Idx 652, mm0Idx 653, mm0Idx 654, mm0Idx 655, mm0Idx 656, mm0Idx 657, mm0Idx 658,
   mm0Idx 659, mm0Idx 660, mm0Idx 661, mm0Idx 662, mm0Idx 663, mm0Idx 664, mm0Idx 665, mm0Idx 666, mm0Idx 667]

theorem slice07_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice07Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice07Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asCell?_eq_some, MM0Val.asCell?_cell,
    MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asHoleRec?_eq_some, MM0Val.asHoleRec?_holeRec, MM0Val.asHoleRecList?_eq_some, MM0Val.asHoleRecList?_holeRecList,
    MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie, MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet,
    MM0Val.asMbCtx?_eq_some, MM0Val.asMbCtx?_mbCtx, MM0Val.asMbEnv?_eq_some, MM0Val.asMbEnv?_mbEnv,
    MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr, MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList,
    MM0Val.asMbHoles?_eq_some, MM0Val.asMbHoles?_mbHoles, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbState?_eq_some, MM0Val.asMbState?_mbState, MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy,
    MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList, MM0Val.asMode?_eq_some, MM0Val.asMode?_mode,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asOptArgs?_eq_some, MM0Val.asOptArgs?_optArgs,
    MM0Val.asPolicy?_eq_some, MM0Val.asPolicy?_policy, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList, MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods,
    MM0Val.asStateRes?_eq_some, MM0Val.asStateRes?_stateRes, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asUAppSave?_eq_some, MM0Val.asUAppSave?_uAppSave,
    MM0Val.asUCmd?_eq_some, MM0Val.asUCmd?_uCmd, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUEnv?_eq_some, MM0Val.asUEnv?_uEnv, MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry,
    MM0Val.asUMode?_eq_some, MM0Val.asUMode?_uMode, MM0Val.asURefRes?_eq_some, MM0Val.asURefRes?_uRefRes,
    MM0Val.asUnifyRes?_eq_some, MM0Val.asUnifyRes?_unifyRes, opt_bind_some, opt_obind_some, opt_map_some, mmbPushSaveDummyFn, mmbDoDummyG?,
    mmbDoHypFn, mmbDoHypGFn, mmbDoSorryFn, mmbDoSorryGFn,
    mmbDoUnfoldFn, mmbDoUnfoldAppFn, mmbDoUnfoldTeFn, mmbDoUnfoldUFn,
    mmbCopyHeapUheapFn_eq, mmbCopyHeapUheapGFn, mmbCopyHeapUheapCFn, mmbCopyArgsUheapFn,
    mmbRunUnifyFn, mmbUEndFn, mmbURefChkFn, mmbURefEqFn,
    mmbURefNextFn, mmbURefNextStep, mmbUTermOkFn, mmbUTermOkStep,
    mmbUAppArgsFn, mmbUAppArgsGFn, mmbUAppSaveFn, mmbUAppSaveGFn,
    mmbUTermsaveContFn
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice07
