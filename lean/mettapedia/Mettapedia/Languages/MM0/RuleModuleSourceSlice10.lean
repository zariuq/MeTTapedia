module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 10 (Rows 861–956)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 96 rows in `[861..956]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice10

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice10aIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 861, mm0Idx 862, mm0Idx 863, mm0Idx 864, mm0Idx 865, mm0Idx 866, mm0Idx 867, mm0Idx 868, mm0Idx 869, mm0Idx 870,
   mm0Idx 871, mm0Idx 872, mm0Idx 873, mm0Idx 874, mm0Idx 875, mm0Idx 876, mm0Idx 877, mm0Idx 878, mm0Idx 879, mm0Idx 880,
   mm0Idx 881, mm0Idx 882, mm0Idx 883, mm0Idx 884, mm0Idx 885, mm0Idx 886, mm0Idx 887, mm0Idx 888, mm0Idx 889, mm0Idx 890,
   mm0Idx 891, mm0Idx 892, mm0Idx 893, mm0Idx 894, mm0Idx 895, mm0Idx 896, mm0Idx 897, mm0Idx 898, mm0Idx 899, mm0Idx 900,
   mm0Idx 901, mm0Idx 902, mm0Idx 903, mm0Idx 904, mm0Idx 905, mm0Idx 906, mm0Idx 907, mm0Idx 908]

def slice10bIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 909, mm0Idx 910,
   mm0Idx 911, mm0Idx 912, mm0Idx 913, mm0Idx 914, mm0Idx 915, mm0Idx 916, mm0Idx 917, mm0Idx 918, mm0Idx 919, mm0Idx 920,
   mm0Idx 921, mm0Idx 922, mm0Idx 923, mm0Idx 924, mm0Idx 925, mm0Idx 926, mm0Idx 927, mm0Idx 928, mm0Idx 929, mm0Idx 930,
   mm0Idx 931, mm0Idx 932, mm0Idx 933, mm0Idx 934, mm0Idx 935, mm0Idx 936, mm0Idx 937, mm0Idx 938, mm0Idx 939, mm0Idx 940,
   mm0Idx 941, mm0Idx 942, mm0Idx 943, mm0Idx 944, mm0Idx 945, mm0Idx 946, mm0Idx 947, mm0Idx 948, mm0Idx 949, mm0Idx 950,
   mm0Idx 951, mm0Idx 952, mm0Idx 953, mm0Idx 954, mm0Idx 955, mm0Idx 956]

def slice10Idxs : List (Fin mm0Rows.length) := slice10aIdxs ++ slice10bIdxs

private theorem slice10a_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice10aIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice10aIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy, MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList,
    MM0Val.asOptBinder?_eq_some, MM0Val.asOptBinder?_optBinder, MM0Val.asOptExpr?_eq_some, MM0Val.asOptExpr?_optExpr,
    MM0Val.asSemArgInfo?_eq_some, MM0Val.asSemArgInfo?_semArgInfo, MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList,
    MM0Val.asSemArgsDepRes?_eq_some, MM0Val.asSemArgsDepRes?_semArgsDepRes, MM0Val.asSemBImg?_eq_some, MM0Val.asSemBImg?_semBImg,
    MM0Val.asSemBImgList?_eq_some, MM0Val.asSemBImgList?_semBImgList, MM0Val.asSemBImgsRes?_eq_some, MM0Val.asSemBImgsRes?_semBImgsRes,
    MM0Val.asSemBinder?_eq_some, MM0Val.asSemBinder?_semBinder, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSemConvRes?_eq_some, MM0Val.asSemConvRes?_semConvRes, MM0Val.asSemDepRes?_eq_some, MM0Val.asSemDepRes?_semDepRes,
    MM0Val.asSemEntry?_eq_some, MM0Val.asSemEntry?_semEntry, MM0Val.asSemEntryList?_eq_some, MM0Val.asSemEntryList?_semEntryList,
    MM0Val.asSemExprRes?_eq_some, MM0Val.asSemExprRes?_semExprRes, MM0Val.asSemExprsRes?_eq_some, MM0Val.asSemExprsRes?_semExprsRes,
    MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie, MM0Val.asSemTyped?_eq_some, MM0Val.asSemTyped?_semTyped,
    MM0Val.asTable?_eq_some, MM0Val.asTable?_table, MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    opt_bind_some, opt_obind_some, opt_map_some,
    semCheckStmtM2Fn, semCheckStmtsM?, semCheckStmtsM1?, semCheckStmtsM1Step,
    semFv?, semFvM?, semFvVar?, semFvTe?,
    semFvTeStep, semFvApp?, semFvAppStep, semFvBimgs?,
    semFvBimgsBnd?, semFvBimgsBndStep, semFvBimgsBnd2?, semFvBimgsBnd2Step,
    semFvBimgsConsFn, semFvBimgsReg?, semFvBimgsRegStep, semFvBimgsReg2?,
    semFvBimgsReg2Step, semFvAfterBimgs?, semFvAfterBimgsStep, semFvAfterRet?,
    semFvAfterRetStep, semFvContribs?, semFvContribsReg?, semFvContribsRegStep,
    semFvContribsFv?, semFvContribsFvStep, semFvFinishFn, semFvSelImgs?,
    semFvSelImgsG?, semFvSelImgsGStep
  ]

private theorem slice10b_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice10bIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice10bIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy, MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList,
    MM0Val.asOptBinder?_eq_some, MM0Val.asOptBinder?_optBinder, MM0Val.asOptExpr?_eq_some, MM0Val.asOptExpr?_optExpr,
    MM0Val.asSemArgInfo?_eq_some, MM0Val.asSemArgInfo?_semArgInfo, MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList,
    MM0Val.asSemArgsDepRes?_eq_some, MM0Val.asSemArgsDepRes?_semArgsDepRes, MM0Val.asSemBImg?_eq_some, MM0Val.asSemBImg?_semBImg,
    MM0Val.asSemBImgList?_eq_some, MM0Val.asSemBImgList?_semBImgList, MM0Val.asSemBImgsRes?_eq_some, MM0Val.asSemBImgsRes?_semBImgsRes,
    MM0Val.asSemBinder?_eq_some, MM0Val.asSemBinder?_semBinder, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSemConvRes?_eq_some, MM0Val.asSemConvRes?_semConvRes, MM0Val.asSemDepRes?_eq_some, MM0Val.asSemDepRes?_semDepRes,
    MM0Val.asSemEntry?_eq_some, MM0Val.asSemEntry?_semEntry, MM0Val.asSemEntryList?_eq_some, MM0Val.asSemEntryList?_semEntryList,
    MM0Val.asSemExprRes?_eq_some, MM0Val.asSemExprRes?_semExprRes, MM0Val.asSemExprsRes?_eq_some, MM0Val.asSemExprsRes?_semExprsRes,
    MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie, MM0Val.asSemTyped?_eq_some, MM0Val.asSemTyped?_semTyped,
    MM0Val.asTable?_eq_some, MM0Val.asTable?_table, MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    opt_bind_some, opt_obind_some, opt_map_some,
    semFvAfterBimgs?, semFvAfterBimgsStep, semFvAfterRet?,
    semFvAfterRetStep, semFvContribs?, semFvContribsReg?, semFvContribsRegStep,
    semFvContribsFv?, semFvContribsFvStep, semFvFinishFn, semFvSelImgs?,
    semFvSelImgsG?, semFvSelImgsGStep, semSubst?, semSubstVarFn,
    semSubstAppFn, semSubstList?, semSubstList1?, semSubstList1Step,
    semSubstList2Fn, semZipEntries?, semDvPair?, semDvPairBndFn,
    semDvPairRegFn, semDvRow?, semDvAll?, semCheckAdmissibleInfos?,
    semCheckAdmissibleInfosDv?, semCheckAdmissibleInfosGFn, semCheckFreshDummies?, semCfdLen?,
    semCfdGo?, semCfdOb?, semCfdObStep, semCfdChk?,
    semCfdChkStep, semConvReflStepFn, semConvSymmStepFn, semConvTransStepFn,
    semConvTransGFn
  ]

theorem slice10_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice10Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact slice10a_rows_sound i h
  · exact slice10b_rows_sound i h

end Mettapedia.Languages.MM0.RuleModuleSourceSlice10
