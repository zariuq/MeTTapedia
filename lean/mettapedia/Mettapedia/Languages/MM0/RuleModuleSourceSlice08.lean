module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 08 (Rows 668–764)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 97 rows in `[668..764]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice08

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice08Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 668, mm0Idx 669, mm0Idx 670, mm0Idx 671, mm0Idx 672, mm0Idx 673, mm0Idx 674, mm0Idx 675, mm0Idx 676, mm0Idx 677,
   mm0Idx 678, mm0Idx 679, mm0Idx 680, mm0Idx 681, mm0Idx 682, mm0Idx 683, mm0Idx 684, mm0Idx 685, mm0Idx 686, mm0Idx 687,
   mm0Idx 688, mm0Idx 689, mm0Idx 690, mm0Idx 691, mm0Idx 692, mm0Idx 693, mm0Idx 694, mm0Idx 695, mm0Idx 696, mm0Idx 697,
   mm0Idx 698, mm0Idx 699, mm0Idx 700, mm0Idx 701, mm0Idx 702, mm0Idx 703, mm0Idx 704, mm0Idx 705, mm0Idx 706, mm0Idx 707,
   mm0Idx 708, mm0Idx 709, mm0Idx 710, mm0Idx 711, mm0Idx 712, mm0Idx 713, mm0Idx 714, mm0Idx 715, mm0Idx 716, mm0Idx 717,
   mm0Idx 718, mm0Idx 719, mm0Idx 720, mm0Idx 721, mm0Idx 722, mm0Idx 723, mm0Idx 724, mm0Idx 725, mm0Idx 726, mm0Idx 727,
   mm0Idx 728, mm0Idx 729, mm0Idx 730, mm0Idx 731, mm0Idx 732, mm0Idx 733, mm0Idx 734, mm0Idx 735, mm0Idx 736, mm0Idx 737,
   mm0Idx 738, mm0Idx 739, mm0Idx 740, mm0Idx 741, mm0Idx 742, mm0Idx 743, mm0Idx 744, mm0Idx 745, mm0Idx 746, mm0Idx 747,
   mm0Idx 748, mm0Idx 749, mm0Idx 750, mm0Idx 751, mm0Idx 752, mm0Idx 753, mm0Idx 754, mm0Idx 755, mm0Idx 756, mm0Idx 757,
   mm0Idx 758, mm0Idx 759, mm0Idx 760, mm0Idx 761, mm0Idx 762, mm0Idx 763, mm0Idx 764]

theorem slice08_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice08Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice08Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr, MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList,
    MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr, MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList,
    MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList, MM0Val.asOptBinder?_eq_some, MM0Val.asOptBinder?_optBinder,
    MM0Val.asOptExpr?_eq_some, MM0Val.asOptExpr?_optExpr, MM0Val.asSemArgInfo?_eq_some, MM0Val.asSemArgInfo?_semArgInfo,
    MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList, MM0Val.asSemBinder?_eq_some, MM0Val.asSemBinder?_semBinder,
    MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList, MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie,
    MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList, MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods,
    MM0Val.asTable?_eq_some, MM0Val.asTable?_table, MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry,
    MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry, MM0Val.asUAppSave?_eq_some, MM0Val.asUAppSave?_uAppSave,
    MM0Val.asUCmd?_eq_some, MM0Val.asUCmd?_uCmd, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUDummyRes?_eq_some, MM0Val.asUDummyRes?_uDummyRes, MM0Val.asUEnv?_eq_some, MM0Val.asUEnv?_uEnv,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, MM0Val.asUMode?_eq_some, MM0Val.asUMode?_uMode,
    MM0Val.asUnifyRes?_eq_some, MM0Val.asUnifyRes?_unifyRes, opt_bind_some, opt_obind_some, opt_map_some, mmbUTermsaveContFn, mmbUTermsaveContStep,
    mmbRunUnifyFn, mmbUDummyFn, mmbUDummyStep, mmbUDummyChkFn,
    mmbUDummyChk2Fn, mmbUDummyPutFn, mmbUDummyContFn, mmbUDummyContStep,
    mmbUheapDisjFn_eq, mmbUheapDisjGFn, mmbUheapDisjCFn, mmbUHypFn,
    mmbUHypStep, exprEqFn, exprsEqFn, esNth?,
    esAppendFn, esLenEqSbsFn, sbsNth?, sbsAppendFn,
    sbsLenFn, sbsLenGoFn, sbsBoundMask?, sbsOfDummiesFn,
    nlMapVarFn, nlLenEqFn, saisLenEqSbsFn, esLenEqFn,
    sttGetFn, sttPutFn, semTtSnapFn, semTtSnapGoFn_eq,
    semTtSnapGFn
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice08
