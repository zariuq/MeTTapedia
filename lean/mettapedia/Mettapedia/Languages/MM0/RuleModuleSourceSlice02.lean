module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 02 (Rows 96–190)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 95 rows in `[96..190]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice02

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

def slice02Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 96, mm0Idx 97, mm0Idx 98, mm0Idx 99, mm0Idx 100, mm0Idx 101, mm0Idx 102, mm0Idx 103, mm0Idx 104, mm0Idx 105,
   mm0Idx 106, mm0Idx 107, mm0Idx 108, mm0Idx 109, mm0Idx 110, mm0Idx 111, mm0Idx 112, mm0Idx 113, mm0Idx 114, mm0Idx 115,
   mm0Idx 116, mm0Idx 117, mm0Idx 118, mm0Idx 119, mm0Idx 120, mm0Idx 121, mm0Idx 122, mm0Idx 123, mm0Idx 124, mm0Idx 125,
   mm0Idx 126, mm0Idx 127, mm0Idx 128, mm0Idx 129, mm0Idx 130, mm0Idx 131, mm0Idx 132, mm0Idx 133, mm0Idx 134, mm0Idx 135,
   mm0Idx 136, mm0Idx 137, mm0Idx 138, mm0Idx 139, mm0Idx 140, mm0Idx 141, mm0Idx 142, mm0Idx 143, mm0Idx 144, mm0Idx 145,
   mm0Idx 146, mm0Idx 147, mm0Idx 148, mm0Idx 149, mm0Idx 150, mm0Idx 151, mm0Idx 152, mm0Idx 153, mm0Idx 154, mm0Idx 155,
   mm0Idx 156, mm0Idx 157, mm0Idx 158, mm0Idx 159, mm0Idx 160, mm0Idx 161, mm0Idx 162, mm0Idx 163, mm0Idx 164, mm0Idx 165,
   mm0Idx 166, mm0Idx 167, mm0Idx 168, mm0Idx 169, mm0Idx 170, mm0Idx 171, mm0Idx 172, mm0Idx 173, mm0Idx 174, mm0Idx 175,
   mm0Idx 176, mm0Idx 177, mm0Idx 178, mm0Idx 179, mm0Idx 180, mm0Idx 181, mm0Idx 182, mm0Idx 183, mm0Idx 184, mm0Idx 185,
   mm0Idx 186, mm0Idx 187, mm0Idx 188, mm0Idx 189, mm0Idx 190]

private theorem slice02_103_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule (mm0Idx 103)) := by
  discharge_row_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet,
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool,
    nsUnion_eq_1
  ]

private theorem slice02_115_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule (mm0Idx 115)) := by
  discharge_row_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet,
    depsUnionFn
  ]

private def slice02RestIdxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 96, mm0Idx 97, mm0Idx 98, mm0Idx 99, mm0Idx 100, mm0Idx 101, mm0Idx 102, mm0Idx 104, mm0Idx 105,
   mm0Idx 106, mm0Idx 107, mm0Idx 108, mm0Idx 109, mm0Idx 110, mm0Idx 111, mm0Idx 112, mm0Idx 113, mm0Idx 114,
   mm0Idx 116, mm0Idx 117, mm0Idx 118, mm0Idx 119, mm0Idx 120, mm0Idx 121, mm0Idx 122, mm0Idx 123, mm0Idx 124, mm0Idx 125,
   mm0Idx 126, mm0Idx 127, mm0Idx 128, mm0Idx 129, mm0Idx 130, mm0Idx 131, mm0Idx 132, mm0Idx 133, mm0Idx 134, mm0Idx 135,
   mm0Idx 136, mm0Idx 137, mm0Idx 138, mm0Idx 139, mm0Idx 140, mm0Idx 141, mm0Idx 142, mm0Idx 143, mm0Idx 144, mm0Idx 145,
   mm0Idx 146, mm0Idx 147, mm0Idx 148, mm0Idx 149, mm0Idx 150, mm0Idx 151, mm0Idx 152, mm0Idx 153, mm0Idx 154, mm0Idx 155,
   mm0Idx 156, mm0Idx 157, mm0Idx 158, mm0Idx 159, mm0Idx 160, mm0Idx 161, mm0Idx 162, mm0Idx 163, mm0Idx 164, mm0Idx 165,
   mm0Idx 166, mm0Idx 167, mm0Idx 168, mm0Idx 169, mm0Idx 170, mm0Idx 171, mm0Idx 172, mm0Idx 173, mm0Idx 174, mm0Idx 175,
   mm0Idx 176, mm0Idx 177, mm0Idx 178, mm0Idx 179, mm0Idx 180, mm0Idx 181, mm0Idx 182, mm0Idx 183, mm0Idx 184, mm0Idx 185,
   mm0Idx 186, mm0Idx 187, mm0Idx 188, mm0Idx 189, mm0Idx 190]

private theorem slice02_rest_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice02RestIdxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice02RestIdxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBool?_eq_some, MM0Val.asBool?_bool, MM0Val.asCell?_eq_some, MM0Val.asCell?_cell,
    MM0Val.asDefBody?_eq_some, MM0Val.asDefBody?_defBody, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asDeps?_eq_some, MM0Val.asDeps?_deps, MM0Val.asExpr?_eq_some, MM0Val.asExpr?_expr,
    MM0Val.asExprList?_eq_some, MM0Val.asExprList?_exprList, MM0Val.asHoleTrie?_eq_some, MM0Val.asHoleTrie?_holeTrie,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet, MM0Val.asKnownAuth?_eq_some, MM0Val.asKnownAuth?_knownAuth,
    MM0Val.asMbCtx?_eq_some, MM0Val.asMbCtx?_mbCtx, MM0Val.asMbEnv?_eq_some, MM0Val.asMbEnv?_mbEnv,
    MM0Val.asMbExpr?_eq_some, MM0Val.asMbExpr?_mbExpr, MM0Val.asMbExprList?_eq_some, MM0Val.asMbExprList?_mbExprList,
    MM0Val.asMbHoles?_eq_some, MM0Val.asMbHoles?_mbHoles, MM0Val.asMbSlot?_eq_some, MM0Val.asMbSlot?_mbSlot,
    MM0Val.asMbTy?_eq_some, MM0Val.asMbTy?_mbTy, MM0Val.asMbTyList?_eq_some, MM0Val.asMbTyList?_mbTyList,
    MM0Val.asMode?_eq_some, MM0Val.asMode?_mode, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    MM0Val.asOptNat?_eq_some, MM0Val.asOptNat?_optNat, MM0Val.asPolicy?_eq_some, MM0Val.asPolicy?_policy,
    MM0Val.asSemBinderList?_eq_some, MM0Val.asSemBinderList?_semBinderList, MM0Val.asSlotList?_eq_some, MM0Val.asSlotList?_slotList,
    MM0Val.asSortMods?_eq_some, MM0Val.asSortMods?_sortMods, MM0Val.asTable?_eq_some, MM0Val.asTable?_table,
    MM0Val.asTermEntry?_eq_some, MM0Val.asTermEntry?_termEntry, MM0Val.asThmEntry?_eq_some, MM0Val.asThmEntry?_thmEntry,
    MM0Val.asThmMeta?_eq_some, MM0Val.asThmMeta?_thmMeta, MM0Val.asThy?_eq_some, MM0Val.asThy?_thy,
    MM0Val.asTrie?_eq_some, MM0Val.asTrie?_trie, MM0Val.asUCmdList?_eq_some, MM0Val.asUCmdList?_uCmdList,
    MM0Val.asUHeapEntry?_eq_some, MM0Val.asUHeapEntry?_uHeapEntry, opt_bind_some, opt_obind_some, opt_map_some, nsHasFn_nil, nsHasFn_z,
    nsHasFn_b0, nsHasFn_b1, nsSingle,
    nsUnion1Fn, nsUnion2Fn, nsUnion3Fn, nsUnionGoFn,
    depsEmptyFn, depsEqFn,
    htGetFn, htPutFn, thyEmptyFn, mmbCtxStFn,
    mmbCtxTtFn, mmbCtxModeFn, mmbTeNargsFn, mmbKeNargsFn,
    mtsLenFn, mtsLenGoFn, mbAllocFn, mbBoundFn,
    mbSortFn, mbDepsFn, mbSameFn, mbSortsCompatFn,
    mbePushArgsFn, slsRevOntoFn, trieGetFn, trieSetFn,
    tblEmptyFn
  ]

theorem slice02_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice02Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  intro i hi
  by_cases h103 : i = mm0Idx 103
  · subst h103; exact slice02_103_sound
  · by_cases h115 : i = mm0Idx 115
    · subst h115; exact slice02_115_sound
    · apply slice02_rest_sound
      simp only [slice02Idxs, slice02RestIdxs, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h103 | exact absurd rfl h115 | simp

end Mettapedia.Languages.MM0.RuleModuleSourceSlice02
