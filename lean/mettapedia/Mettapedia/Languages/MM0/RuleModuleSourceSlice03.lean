module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 03 (Rows 191–285)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 95 rows in `[191..285]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice03

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice03Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 191, mm0Idx 192, mm0Idx 193, mm0Idx 194, mm0Idx 195, mm0Idx 196, mm0Idx 197, mm0Idx 198, mm0Idx 199, mm0Idx 200,
   mm0Idx 201, mm0Idx 202, mm0Idx 203, mm0Idx 204, mm0Idx 205, mm0Idx 206, mm0Idx 207, mm0Idx 208, mm0Idx 209, mm0Idx 210,
   mm0Idx 211, mm0Idx 212, mm0Idx 213, mm0Idx 214, mm0Idx 215, mm0Idx 216, mm0Idx 217, mm0Idx 218, mm0Idx 219, mm0Idx 220,
   mm0Idx 221, mm0Idx 222, mm0Idx 223, mm0Idx 224, mm0Idx 225, mm0Idx 226, mm0Idx 227, mm0Idx 228, mm0Idx 229, mm0Idx 230,
   mm0Idx 231, mm0Idx 232, mm0Idx 233, mm0Idx 234, mm0Idx 235, mm0Idx 236, mm0Idx 237, mm0Idx 238, mm0Idx 239, mm0Idx 240,
   mm0Idx 241, mm0Idx 242, mm0Idx 243, mm0Idx 244, mm0Idx 245, mm0Idx 246, mm0Idx 247, mm0Idx 248, mm0Idx 249, mm0Idx 250,
   mm0Idx 251, mm0Idx 252, mm0Idx 253, mm0Idx 254, mm0Idx 255, mm0Idx 256, mm0Idx 257, mm0Idx 258, mm0Idx 259, mm0Idx 260,
   mm0Idx 261, mm0Idx 262, mm0Idx 263, mm0Idx 264, mm0Idx 265, mm0Idx 266, mm0Idx 267, mm0Idx 268, mm0Idx 269, mm0Idx 270,
   mm0Idx 271, mm0Idx 272, mm0Idx 273, mm0Idx 274, mm0Idx 275, mm0Idx 276, mm0Idx 277, mm0Idx 278, mm0Idx 279, mm0Idx 280,
   mm0Idx 281, mm0Idx 282, mm0Idx 283, mm0Idx 284, mm0Idx 285]

theorem slice03_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice03Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice03Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asBoolRes?_eq_some, MM0Val.asBoolRes?_boolRes,
    MM0Val.asCell?_eq_some, MM0Val.asCell?_cell, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asErrKind?_eq_some, MM0Val.asErrKind?_errKind,
    MM0Val.asHoleRecList?_eq_some, MM0Val.asHoleRecList?_holeRecList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet, MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth,
    MM0Val.asMbCtx?_eq_some, MM0Val.asMbCtx?_mbCtx, MM0Val.asMbEnv?_eq_some, MM0Val.asMbEnv?_mbEnv,
    MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr, MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList,
    MM0Val.asMbHoles?_eq_some, MM0Val.asMbHoles?_mbHoles, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbState?_eq_some, MM0Val.asMbState?_mbState, MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy,
    MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList, MM0Val.asMode?_eq_some, MM0Val.asMode?_mode,
    MM0Val.asNat?_eq_some, MM0Val.asNat?_nat, MM0Val.asPolicy?_eq_some, MM0Val.asPolicy?_policy,
    MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList, MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods,
    MM0Val.asStateRes?_eq_some, MM0Val.asStateRes?_stateRes, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThy?_eq_some, MM0Val.asThy?_thy, MM0Val.asThyRes?_eq_some, MM0Val.asThyRes?_thyRes,
    MM0Val.asTrie?_eq_some, MM0Val.asTrie?_trie, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUEnv?_eq_some, MM0Val.asUEnv?_uEnv, MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry,
    MM0Val.asUMode?_eq_some, MM0Val.asUMode?_uMode, MM0Val.asUnifyRes?_eq_some, MM0Val.asUnifyRes?_unifyRes,
    opt_bind_some, opt_obind_some, opt_map_some,
    tblGetFn, tblPutFn, tblSetFn, tblNextFn,
    mmbSortExistsFn, mmbSortProvableFn, mmbStmtSortFn, mmbStmtSortGFn,
    mmbTermPrecheckFn, mmbTermPrecheckCapFn, mmbTermPrecheckSortFn, mmbThmPrecheckFn,
    mmbThmPrecheckCapFn, mmbLoadArgs?, mmbLoadArgBound?, mmbLoadArgBoundStep,
    mmbLoadArgReg?, mmbLoadArgRegStep, mmbDefBegin?, mmbDefBeginRet?,
    mmbDefBeginRetGFn, mmbStmtTermPrim?, mmbStmtTermPrimGFn, mmbDefFinishFn,
    mmbDefFinishOffFn, mmbDefFinishValFn, mmbDefFinishUFn, mmbThmBegin?,
    mmbThmFinishFn, mmbThmFinishOffFn, mmbThmFinishValFn, mmbThmFinishUFn,
    mmbFinishFileFn, mmbFinishFileGFn, thyAdmitHoleFn
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice03
