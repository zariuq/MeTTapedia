module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 11 (Rows 957–1051)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 95 rows in `[957..1051]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice11

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice11aIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 957, mm0Idx 958, mm0Idx 959, mm0Idx 960, mm0Idx 961, mm0Idx 962, mm0Idx 963, mm0Idx 964, mm0Idx 965, mm0Idx 966,
   mm0Idx 967, mm0Idx 968, mm0Idx 969, mm0Idx 970, mm0Idx 971, mm0Idx 972, mm0Idx 973, mm0Idx 974, mm0Idx 975, mm0Idx 976,
   mm0Idx 977, mm0Idx 978, mm0Idx 979, mm0Idx 980, mm0Idx 981, mm0Idx 982, mm0Idx 983, mm0Idx 984, mm0Idx 985, mm0Idx 986,
   mm0Idx 987, mm0Idx 988, mm0Idx 989, mm0Idx 990, mm0Idx 991, mm0Idx 992, mm0Idx 993, mm0Idx 994, mm0Idx 995, mm0Idx 996,
   mm0Idx 997, mm0Idx 998, mm0Idx 999, mm0Idx 1000, mm0Idx 1001, mm0Idx 1002, mm0Idx 1003, mm0Idx 1004]

def slice11bIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 1005, mm0Idx 1006,
   mm0Idx 1007, mm0Idx 1008, mm0Idx 1009, mm0Idx 1010, mm0Idx 1011, mm0Idx 1012, mm0Idx 1013, mm0Idx 1014, mm0Idx 1015, mm0Idx 1016,
   mm0Idx 1017, mm0Idx 1018, mm0Idx 1019, mm0Idx 1020, mm0Idx 1021, mm0Idx 1022, mm0Idx 1023, mm0Idx 1024, mm0Idx 1025, mm0Idx 1026,
   mm0Idx 1027, mm0Idx 1028, mm0Idx 1029, mm0Idx 1030, mm0Idx 1031, mm0Idx 1032, mm0Idx 1033, mm0Idx 1034, mm0Idx 1035, mm0Idx 1036,
   mm0Idx 1037, mm0Idx 1038, mm0Idx 1039, mm0Idx 1040, mm0Idx 1041, mm0Idx 1042, mm0Idx 1043, mm0Idx 1044, mm0Idx 1045, mm0Idx 1046,
   mm0Idx 1047, mm0Idx 1048, mm0Idx 1049, mm0Idx 1050, mm0Idx 1051]

def slice11Idxs : List (Fin mm0Rows.length) := slice11aIdxs ++ slice11bIdxs

private theorem slice11a_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice11aIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice11aIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asConv?_eq_some, MM0Val.asConv?_conv,
    MM0Val.asConvList?_eq_some, MM0Val.asConvList?_convList, MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody,
    MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet, MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps,
    MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet, MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth,
    MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot, MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy,
    MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList, MM0Val.asOptExpr?_eq_some, MM0Val.asOptExpr?_optExpr,
    MM0Val.asSemArgInfo?_eq_some, MM0Val.asSemArgInfo?_semArgInfo, MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList,
    MM0Val.asSemArgsDepRes?_eq_some, MM0Val.asSemArgsDepRes?_semArgsDepRes, MM0Val.asSemBinder?_eq_some, MM0Val.asSemBinder?_semBinder,
    MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList, MM0Val.asSemCongRes?_eq_some, MM0Val.asSemCongRes?_semCongRes,
    MM0Val.asSemConvRes?_eq_some, MM0Val.asSemConvRes?_semConvRes, MM0Val.asSemExprRes?_eq_some, MM0Val.asSemExprRes?_semExprRes,
    MM0Val.asSemInfosRes?_eq_some, MM0Val.asSemInfosRes?_semInfosRes, MM0Val.asSemRowRes?_eq_some, MM0Val.asSemRowRes?_semRowRes,
    MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie, MM0Val.asSemTyped?_eq_some, MM0Val.asSemTyped?_semTyped,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, opt_bind_some, opt_obind_some, opt_map_some, semConvCongStep?, semConvCongStepC?,
    semConvCongStepL?, semConvCongStepRFn, semConvUnfoldStep?, semConvUnfoldStepC?,
    semConvUnfoldTe?, semConvUnfold1?, semConvUnfold2?, semConvUnfold3Fn,
    semConvCheck?, semConvCheckM?, semConvCheckReflFn, semConvCheckSymmFn,
    semConvCheckT1?, semConvCheckT1Step, semConvCheckT2Fn, semConvCheckCong?,
    semConvCheckCongStep, semConvCheckCong2Fn, semConvCheckArgsM?, semConvCheckArgs1?,
    semConvCheckArgs1Step, semConvCheckArgs2?, semConvCheckArgs2Step, semConvCheckArgs3?,
    semConvCheckArgs3Step, semConvCheckArgs4Fn, semConvCheckUnf1?, semConvCheckUnf2?,
    semConvCheckUnf3Fn, semConvCheckUnf4Fn
  ]

private theorem slice11b_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice11bIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice11bIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asConv?_eq_some, MM0Val.asConv?_conv,
    MM0Val.asConvList?_eq_some, MM0Val.asConvList?_convList, MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody,
    MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet, MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps,
    MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet, MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth,
    MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot, MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy,
    MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList, MM0Val.asOptExpr?_eq_some, MM0Val.asOptExpr?_optExpr,
    MM0Val.asSemArgInfo?_eq_some, MM0Val.asSemArgInfo?_semArgInfo, MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList,
    MM0Val.asSemArgsDepRes?_eq_some, MM0Val.asSemArgsDepRes?_semArgsDepRes, MM0Val.asSemBinder?_eq_some, MM0Val.asSemBinder?_semBinder,
    MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList, MM0Val.asSemCongRes?_eq_some, MM0Val.asSemCongRes?_semCongRes,
    MM0Val.asSemConvRes?_eq_some, MM0Val.asSemConvRes?_semConvRes, MM0Val.asSemExprRes?_eq_some, MM0Val.asSemExprRes?_semExprRes,
    MM0Val.asSemInfosRes?_eq_some, MM0Val.asSemInfosRes?_semInfosRes, MM0Val.asSemRowRes?_eq_some, MM0Val.asSemRowRes?_semRowRes,
    MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie, MM0Val.asSemTyped?_eq_some, MM0Val.asSemTyped?_semTyped,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, opt_bind_some, opt_obind_some, opt_map_some,
    semConvCheck?, semConvCheckM?, semConvCheckReflFn, semConvCheckSymmFn,
    semConvCheckT1?, semConvCheckT1Step, semConvCheckT2Fn, semConvCheckCong?,
    semConvCheckCongStep, semConvCheckCong2Fn, semConvCheckArgsM?, semConvCheckArgs1?,
    semConvCheckArgs1Step, semConvCheckArgs2?, semConvCheckArgs2Step, semConvCheckArgs3?,
    semConvCheckArgs3Step, semConvCheckArgs4Fn, semConvCheckUnf1?, semConvCheckUnf2?,
    semConvCheckUnf3Fn, semConvCheckUnf4Fn, semCheckClaimFn, semCheckClaimGFn,
    semRowHyp?, semRowHypOeFn, semRowConvStepFn, semRowConvStepGFn,
    semRowThmStep?, semRowThmStepC?, semRowThmStep1?, semRowThmStep2?,
    semMatchHyps?, semMatchHyps1?
  ]

theorem slice11_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice11Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact slice11a_rows_sound i h
  · exact slice11b_rows_sound i h

end Mettapedia.Languages.MM0.RuleModuleSourceSlice11
