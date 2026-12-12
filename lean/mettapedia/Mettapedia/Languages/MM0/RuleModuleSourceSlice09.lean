module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 09 (Rows 765–860)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 96 rows in `[765..860]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice09

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice09Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 765, mm0Idx 766, mm0Idx 767, mm0Idx 768, mm0Idx 769, mm0Idx 770, mm0Idx 771, mm0Idx 772, mm0Idx 773, mm0Idx 774,
   mm0Idx 775, mm0Idx 776, mm0Idx 777, mm0Idx 778, mm0Idx 779, mm0Idx 780, mm0Idx 781, mm0Idx 782, mm0Idx 783, mm0Idx 784,
   mm0Idx 785, mm0Idx 786, mm0Idx 787, mm0Idx 788, mm0Idx 789, mm0Idx 790, mm0Idx 791, mm0Idx 792, mm0Idx 793, mm0Idx 794,
   mm0Idx 795, mm0Idx 796, mm0Idx 797, mm0Idx 798, mm0Idx 799, mm0Idx 800, mm0Idx 801, mm0Idx 802, mm0Idx 803, mm0Idx 804,
   mm0Idx 805, mm0Idx 806, mm0Idx 807, mm0Idx 808, mm0Idx 809, mm0Idx 810, mm0Idx 811, mm0Idx 812, mm0Idx 813, mm0Idx 814,
   mm0Idx 815, mm0Idx 816, mm0Idx 817, mm0Idx 818, mm0Idx 819, mm0Idx 820, mm0Idx 821, mm0Idx 822, mm0Idx 823, mm0Idx 824,
   mm0Idx 825, mm0Idx 826, mm0Idx 827, mm0Idx 828, mm0Idx 829, mm0Idx 830, mm0Idx 831, mm0Idx 832, mm0Idx 833, mm0Idx 834,
   mm0Idx 835, mm0Idx 836, mm0Idx 837, mm0Idx 838, mm0Idx 839, mm0Idx 840, mm0Idx 841, mm0Idx 842, mm0Idx 843, mm0Idx 844,
   mm0Idx 845, mm0Idx 846, mm0Idx 847, mm0Idx 848, mm0Idx 849, mm0Idx 850, mm0Idx 851, mm0Idx 852, mm0Idx 853, mm0Idx 854,
   mm0Idx 855, mm0Idx 856, mm0Idx 857, mm0Idx 858, mm0Idx 859, mm0Idx 860]

theorem slice09_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice09Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice09Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody,
    MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr, MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList,
    MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy, MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList,
    MM0Val.asOptBinder?_eq_some, MM0Val.asOptBinder?_optBinder, MM0Val.asSemArgInfo?_eq_some, MM0Val.asSemArgInfo?_semArgInfo,
    MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList, MM0Val.asSemArgsDepRes?_eq_some, MM0Val.asSemArgsDepRes?_semArgsDepRes,
    MM0Val.asSemBinder?_eq_some, MM0Val.asSemBinder?_semBinder, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSemDepRes?_eq_some, MM0Val.asSemDepRes?_semDepRes, MM0Val.asSemInfosRes?_eq_some, MM0Val.asSemInfosRes?_semInfosRes,
    MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie, MM0Val.asSemTyped?_eq_some, MM0Val.asSemTyped?_semTyped,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, opt_bind_some, opt_obind_some, opt_map_some, semTtSnapCFn, semCheckBinderFn,
    semChkBndCFn, semChkRegGFn, semCheckDummyFn, semChkDumCFn,
    semCheckCtx?, semCheckCtxGo?, semCheckCtxB?, semCheckCtxBStep,
    semCheckCtxR?, semCheckCtxRStep, semCheckDummiesFn, semCheckDummiesGFn,
    semCheckDummiesGStep, semCheckVar?, semCheckVarOb?, semFitsBinderFn,
    semCheckArgsInfo?, semCheckArgsInfoG?, semCheckArgsInfoGo?, semCheckArgsInfoStep?,
    semCheckArgsInfoStepStep, semCheckArgsInfoConsFn, semAppStep?, semAppStepC?,
    semAppStepRFn, semInfer?, semInferM?, semInferTe?,
    semInferTeStep, semInferArgs?, semInferArgsStep, semInferArgsGo?,
    semInferArgsOne?, semInferArgsOneStep, semInferArgsFit?, semInferArgsFitStep,
    semInferRetFn, semInferListM?, semInferList1?, semInferList1Step,
    semInferList2Fn, semCheckStmtInfo?, semCheckStmtInfoGFn, semCheckStmtM?,
    semCheckStmtM1Fn
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice09
