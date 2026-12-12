module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 12 (Rows 1052–1128)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 77 rows in `[1052..1128]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice12

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice12aIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 1052, mm0Idx 1053, mm0Idx 1054, mm0Idx 1055, mm0Idx 1056, mm0Idx 1057, mm0Idx 1058, mm0Idx 1059, mm0Idx 1060, mm0Idx 1061,
   mm0Idx 1062, mm0Idx 1063, mm0Idx 1064, mm0Idx 1065, mm0Idx 1066, mm0Idx 1067, mm0Idx 1068, mm0Idx 1069, mm0Idx 1070, mm0Idx 1071,
   mm0Idx 1072, mm0Idx 1073, mm0Idx 1074, mm0Idx 1075, mm0Idx 1076, mm0Idx 1077, mm0Idx 1078, mm0Idx 1079, mm0Idx 1080, mm0Idx 1081,
   mm0Idx 1082, mm0Idx 1083, mm0Idx 1084, mm0Idx 1085, mm0Idx 1086, mm0Idx 1087, mm0Idx 1088, mm0Idx 1089, mm0Idx 1090, mm0Idx 1091,
   mm0Idx 1092, mm0Idx 1093, mm0Idx 1094, mm0Idx 1095, mm0Idx 1096, mm0Idx 1097, mm0Idx 1098, mm0Idx 1099, mm0Idx 1100, mm0Idx 1101,
   mm0Idx 1102, mm0Idx 1103, mm0Idx 1104, mm0Idx 1105, mm0Idx 1106, mm0Idx 1107, mm0Idx 1108, mm0Idx 1109, mm0Idx 1110]

def slice12bIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 1111,
   mm0Idx 1112, mm0Idx 1113, mm0Idx 1114, mm0Idx 1115, mm0Idx 1116, mm0Idx 1117, mm0Idx 1118, mm0Idx 1119, mm0Idx 1120, mm0Idx 1121,
   mm0Idx 1122, mm0Idx 1123, mm0Idx 1124, mm0Idx 1125, mm0Idx 1126, mm0Idx 1127, mm0Idx 1128]

def slice12Idxs : List (Fin mm0Rows.length) := slice12aIdxs ++ slice12bIdxs

private theorem slice12a_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice12aIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice12aIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asConv?_eq_some, MM0Val.asConv?_conv,
    MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr, MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList,
    MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie, MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet,
    MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList, MM0Val.asOptExpr?_eq_some, MM0Val.asOptExpr?_optExpr,
    MM0Val.asProofW?_eq_some, MM0Val.asProofW?_proofW, MM0Val.asProofWList?_eq_some, MM0Val.asProofWList?_proofWList,
    MM0Val.asSemArgInfoList?_eq_some, MM0Val.asSemArgInfoList?_semArgInfoList, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSemConvRes?_eq_some, MM0Val.asSemConvRes?_semConvRes, MM0Val.asSemDepRes?_eq_some, MM0Val.asSemDepRes?_semDepRes,
    MM0Val.asSemExprRes?_eq_some, MM0Val.asSemExprRes?_semExprRes, MM0Val.asSemInfosRes?_eq_some, MM0Val.asSemInfosRes?_semInfosRes,
    MM0Val.asSemPwsRes?_eq_some, MM0Val.asSemPwsRes?_semPwsRes, MM0Val.asSemRowRes?_eq_some, MM0Val.asSemRowRes?_semRowRes,
    MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie, MM0Val.asSemTyped?_eq_some, MM0Val.asSemTyped?_semTyped,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asThyRes?_eq_some, MM0Val.asThyRes?_thyRes,
    opt_bind_some, opt_obind_some, opt_map_some,
    semMatchHyps1?, semMatchHyps1Step, semMatchHyps2?, semMatchHyps2Step,
    semRowThmStep3?, semRowThmStep4Fn, semProofCheck?, semProofCheckM?,
    semProofCheckConv1?, semProofCheckConv1Step, semProofCheckConv2Fn, semProofCheckThm1?,
    semProofCheckThm1Step, semProofCheckThm2?, semProofCheckListM?, semProofCheckList1?,
    semProofCheckList1Step, semProofCheckList2Fn, semAdmitSortFn, semCheckTermHdr?,
    semCheckTermHdr1?, semCheckTermHdr2Fn, semAdmitTerm?, semAdmitTermGFn,
    semAdmitDef?, semAdmitDef1?, semAdmitDef2?, semAdmitDef3?,
    semAdmitDef4?, semAdmitDef5Fn, semAdmitDef6Fn, semAdmitAxiom?,
    semAdmitAxiom1?, semAdmitAxiom2?, semAdmitAxiom3Fn, semAdmitAxiomChecked?,
    semAdmitAxiomCheckedGFn
  ]

private theorem slice12b_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice12bIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice12bIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps,
    MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth, MM0Val.asNatList?_eq_some, MM0Val.asNatList?_natList,
    MM0Val.asProofW?_eq_some, MM0Val.asProofW?_proofW, MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList,
    MM0Val.asSemRowRes?_eq_some, MM0Val.asSemRowRes?_semRowRes, MM0Val.asSemTermTrie?_eq_some, MM0Val.asSemTermTrie?_semTermTrie,
    MM0Val.asTable?_eq_some, MM0Val.asTable?_table, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asThyRes?_eq_some, MM0Val.asThyRes?_thyRes,
    SemAdmitThm, SemAdmitThm1, SemAdmitThm2, SemAdmitThm3, SemAdmitThm4, SemAdmitThm5,
    SemAdmitThmChecked, SemAdmitThmChecked1, SemAdmitThmChecked2
  ]

theorem slice12_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice12Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact slice12a_rows_sound i h
  · exact slice12b_rows_sound i h

end Mettapedia.Languages.MM0.RuleModuleSourceSlice12
