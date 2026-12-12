module

public import Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
public import Mettapedia.Languages.MM0.RuleModuleSourceSemDefs

/-!
# Complete 386-Head Soundness Specification (`MM0HeadSound`) for `MM0Kernel.module`

Assembles the single-column head-indexed soundness predicate `MM0HeadSound` covering
**all 386 judgment heads** of `MM0Kernel.module` with exact mathematical specifications
and a **`| _, _, _ => False`** catch-all (zero heads fall through to `True`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceDefs

open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs

/-- Complete 386-head soundness specification for `MM0Kernel.module` (1-column `String` dispatch,
ending in `| _, _, _ => False` with zero `True` fallbacks). -/
def MM0HeadSound : String → List MM0Val → Option MM0Val → Prop
  | "bool.not", vs, ow => ∀ x1, vs = [.bool x1] → ow = some (.bool (boolNotFn x1))
  | "bool.and", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.bool (boolAndFn x1 x2))
  | "bool.or", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.bool (boolOrFn x1 x2))
  | "bool.eq", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.bool (boolEqFn x1 x2))
  | "cmp.is-lt", vs, ow => ∀ x1, vs = [.cmp x1] → ow = some (.bool (cmpIsLt x1))
  | "cmp.is-eq", vs, ow => ∀ x1, vs = [.cmp x1] → ow = some (.bool (cmpIsEq x1))
  | "nat.inc", vs, ow => ∀ x1, vs = [.nat x1] → ow = some (.nat (natIncFn x1))
  | "nat.pred", vs, ow => ∀ x1, vs = [.nat x1] → ∃ r, ow = some (.nat r) ∧ natPred? x1 = some r
  | "nat.add", vs, ow => ∀ x1 x2, vs = [.nat x1, .nat x2] → ow = some (.nat (natAddFn x1 x2))
  | "nat.add.c", vs, ow => ∀ x1 x2, vs = [.nat x1, .nat x2] → ow = some (.nat (natAddCFn x1 x2))
  | "nat.cmp", vs, ow => ∀ x1 x2, vs = [.nat x1, .nat x2] → ow = some (.cmp (natCmpFn x1 x2))
  | "nat.cmp.go", vs, ow => ∀ x1 x2 x3, vs = [.nat x1, .nat x2, .cmp x3] → ow = some (.cmp (natCmpGoFn x1 x2 x3))
  | "nat.eq", vs, ow => ∀ x1 x2, vs = [.nat x1, .nat x2] → ow = some (.bool (natEqFn x1 x2))
  | "nat.lt", vs, ow => ∀ x1 x2, vs = [.nat x1, .nat x2] → ow = some (.bool (natLtFn x1 x2))
  | "ds.push", vs, ow => ∀ x1 x2, vs = [.bit x1, .depSet x2] → ow = some (.depSet (dsPushFn x1 x2))
  | "bit.or", vs, ow => ∀ x1 x2, vs = [.bit x1, .bit x2] → ow = some (.bit (bitOrFn x1 x2))
  | "bit.and", vs, ow => ∀ x1 x2, vs = [.bit x1, .bit x2] → ow = some (.bit (bitAndFn x1 x2))
  | "bit.andnot", vs, ow => ∀ x1 x2, vs = [.bit x1, .bit x2] → ow = some (.bit (bitAndnotFn x1 x2))
  | "ds.or", vs, ow => ∀ x1 x2, vs = [.depSet x1, .depSet x2] → ow = some (.depSet (dsOrFn x1 x2))
  | "ds.and", vs, ow => ∀ x1 x2, vs = [.depSet x1, .depSet x2] → ow = some (.depSet (dsAndFn x1 x2))
  | "ds.andnot", vs, ow => ∀ x1 x2, vs = [.depSet x1, .depSet x2] → ow = some (.depSet (dsAndnotFn x1 x2))
  | "ds.eq", vs, ow => ∀ x1 x2, vs = [.depSet x1, .depSet x2] → ow = some (.bool (dsEqFn x1 x2))
  | "ds.is-zero", vs, ow => ∀ x1, vs = [.depSet x1] → ow = some (.bool (dsIsZeroFn x1))
  | "ds.disjoint", vs, ow => ∀ x1 x2, vs = [.depSet x1, .depSet x2] → ow = some (.bool (dsDisjointFn x1 x2))
  | "ds.subset", vs, ow => ∀ x1 x2, vs = [.depSet x1, .depSet x2] → ow = some (.bool (dsSubsetFn x1 x2))
  | "ds.single", vs, ow => ∀ x1, vs = [.nat x1] → ∃ r, ow = some (.depSet r) ∧ dsSingle? x1 = some r
  | "ds.mask", vs, ow => ∀ x1, vs = [.nat x1] → ∃ r, ow = some (.depSet r) ∧ dsMask? x1 = some r
  | "ds.below", vs, ow => ∀ x1 x2, vs = [.depSet x1, .nat x2] → ∃ r, ow = some (.bool r) ∧ dsBelow? x1 x2 = some r
  | "ns.eq", vs, ow => ∀ x1 x2, vs = [.idSet x1, .idSet x2] → ow = some (.bool (nsEqFn x1 x2))
  | "ns.has", vs, ow => ∀ x1 x2, vs = [.idSet x1, .nat x2] → ow = some (.bool (nsHasFn x1 x2))
  | "ns.single", vs, ow => ∀ x1, vs = [.nat x1] → ow = some (.idSet (nsSingle x1))
  | "ns.union", vs, ow => ∀ x1 x2, vs = [.idSet x1, .idSet x2] → ow = some (.idSet (nsUnion x1 x2))
  | "ns.union.1", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .idSet x2, .idSet x3] → ow = some (.idSet (nsUnion1Fn x1 x2 x3))
  | "ns.union.2", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .idSet x2, .idSet x3] → ow = some (.idSet (nsUnion2Fn x1 x2 x3))
  | "ns.union.3", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .idSet x2, .idSet x3] → ow = some (.idSet (nsUnion3Fn x1 x2 x3))
  | "ns.union.go", vs, ow => ∀ x1 x2, vs = [.idSet x1, .idSet x2] → ow = some (.idSet (nsUnionGoFn x1 x2))
  | "deps.empty", vs, ow => vs = [] → ow = some (.deps depsEmptyFn)
  | "deps.eq", vs, ow => ∀ x1 x2, vs = [.deps x1, .deps x2] → ow = some (.bool (depsEqFn x1 x2))
  | "deps.union", vs, ow => ∀ x1 x2, vs = [.deps x1, .deps x2] → ow = some (.deps (depsUnionFn x1 x2))
  | "deps.resolve", vs, ow => ∀ x1 x2, vs = [.holeTrie x1, .deps x2] → ∃ r, ow = some (.deps r) ∧ DepsResolve x1 x2 r
  | "ns.resolve", vs, ow => ∀ x1 x2 x3, vs = [.holeTrie x1, .holeTrie x2, .idSet x3] → ∃ r, ow = some (.deps r) ∧ NsResolve x1 x2 x3 r
  | "ns.resolve.here", vs, ow => ∀ x1 x2 x3, vs = [.holeTrie x1, .bool x2, .thmEntry x3] → ∃ r, ow = some (.deps r) ∧ NsResolveHere x1 x2 x3 r
  | "ht.get", vs, ow => ∀ x1 x2, vs = [.holeTrie x1, .nat x2] → ow = some (.thmEntry (htGetFn x1 x2))
  | "ht.put", vs, ow => ∀ x1 x2 x3, vs = [.holeTrie x1, .nat x2, .thmEntry x3] → ow = some (.holeTrie (htPutFn x1 x2 x3))
  | "thy.empty", vs, ow => vs = [] → ow = some (.thy thyEmptyFn)
  | "thy.thm-meta", vs, ow => ∀ x1 x2, vs = [.thy x1, .nat x2] → ∃ r, ow = some (.thmMeta r) ∧ ThyThmMeta x1 x2 r
  | "thy.thm-meta.c", vs, ow => ∀ x1 x2 x3, vs = [.holeTrie x1, .nat x2, .cell x3] → ∃ r, ow = some (.thmMeta r) ∧ ThyThmMetaC x1 x2 x3 r
  | "thy.thm-meta.e", vs, ow => ∀ x1 x2, vs = [.holeTrie x1, .thmEntry x2] → ∃ r, ow = some (.thmMeta r) ∧ ThyThmMetaE x1 x2 r
  | "mmb.ctx-st", vs, ow => ∀ x1, vs = [.mbCtx x1] → ow = some (.table (mmbCtxStFn x1))
  | "mmb.ctx-tt", vs, ow => ∀ x1, vs = [.mbCtx x1] → ow = some (.table (mmbCtxTtFn x1))
  | "mmb.ctx-mode", vs, ow => ∀ x1, vs = [.mbCtx x1] → ow = some (.mode (mmbCtxModeFn x1))
  | "mmb.te-nargs", vs, ow => ∀ x1, vs = [.termEntry x1] → ow = some (.nat (mmbTeNargsFn x1))
  | "mmb.ke-nargs", vs, ow => ∀ x1, vs = [.thmEntry x1] → ow = some (.optNat (mmbKeNargsFn x1))
  | "mts.len", vs, ow => ∀ x1, vs = [.mbTyList x1] → ow = some (.nat (mtsLenFn x1))
  | "mts.len.go", vs, ow => ∀ x1 x2, vs = [.mbTyList x1, .nat x2] → ow = some (.nat (mtsLenGoFn x1 x2))
  | "mb.alloc", vs, ow => ∀ x1, vs = [.mbExpr x1] → ow = some (.nat (mbAllocFn x1))
  | "mb.bound", vs, ow => ∀ x1, vs = [.mbExpr x1] → ow = some (.bool (mbBoundFn x1))
  | "mb.sort", vs, ow => ∀ x1, vs = [.mbExpr x1] → ow = some (.nat (mbSortFn x1))
  | "mb.deps", vs, ow => ∀ x1, vs = [.mbExpr x1] → ow = some (.depSet (mbDepsFn x1))
  | "mb.same", vs, ow => ∀ x1 x2, vs = [.mbExpr x1, .mbExpr x2] → ow = some (.bool (mbSameFn x1 x2))
  | "mb.sorts-compat", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .nat x2, .bool x3, .nat x4] → ow = some (.bool (mbSortsCompatFn x1 x2 x3 x4))
  | "mbe.push-args", vs, ow => ∀ x1 x2, vs = [.mbExprList x1, .mbExprList x2] → ow = some (.mbExprList (mbePushArgsFn x1 x2))
  | "sls.rev-onto", vs, ow => ∀ x1 x2, vs = [.slotList x1, .slotList x2] → ow = some (.slotList (slsRevOntoFn x1 x2))
  | "trie.get", vs, ow => ∀ x1 x2, vs = [.trie x1, .nat x2] → ow = some (.cell (trieGetFn x1 x2))
  | "trie.set", vs, ow => ∀ x1 x2 x3, vs = [.trie x1, .nat x2, .cell x3] → ow = some (.trie (trieSetFn x1 x2 x3))
  | "tbl.empty", vs, ow => vs = [] → ow = some (.table tblEmptyFn)
  | "tbl.get", vs, ow => ∀ x1 x2, vs = [.table x1, .nat x2] → ow = some (.cell (tblGetFn x1 x2))
  | "tbl.put", vs, ow => ∀ x1 x2, vs = [.table x1, .cell x2] → ow = some (.table (tblPutFn x1 x2))
  | "tbl.set", vs, ow => ∀ x1 x2 x3, vs = [.table x1, .nat x2, .cell x3] → ow = some (.table (tblSetFn x1 x2 x3))
  | "tbl.next", vs, ow => ∀ x1, vs = [.table x1] → ow = some (.nat (tblNextFn x1))
  | "mmb.sort-exists", vs, ow => ∀ x1, vs = [.cell x1] → ow = some (.bool (mmbSortExistsFn x1))
  | "mmb.sort-provable", vs, ow => ∀ x1, vs = [.cell x1] → ow = some (.bool (mmbSortProvableFn x1))
  | "mmb.stmt-sort", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thy x1, .nat x2, .nat x3, .nat x4, .sortMods x5] → ow = some (.thyRes (mmbStmtSortFn x1 x2 x3 x4 x5))
  | "mmb.stmt-sort.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .bool x2, .thy x3, .sortMods x4] → ow = some (.thyRes (mmbStmtSortGFn x1 x2 x3 x4))
  | "mmb.term-precheck", vs, ow => ∀ x1 x2 x3, vs = [.thy x1, .nat x2, .nat x3] → ow = some (.boolRes (mmbTermPrecheckFn x1 x2 x3))
  | "mmb.term-precheck.cap", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .table x2, .nat x3] → ow = some (.boolRes (mmbTermPrecheckCapFn x1 x2 x3))
  | "mmb.term-precheck.sort", vs, ow => ∀ x1, vs = [.cell x1] → ow = some (.boolRes (mmbTermPrecheckSortFn x1))
  | "mmb.thm-precheck", vs, ow => ∀ x1 x2, vs = [.thy x1, .nat x2] → ow = some (.boolRes (mmbThmPrecheckFn x1 x2))
  | "mmb.thm-precheck.cap", vs, ow => ∀ x1, vs = [.bool x1] → ow = some (.boolRes (mmbThmPrecheckCapFn x1))
  | "mmb.load-args", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.table x1, .mbTyList x2, .nat x3, .nat x4, .nat x5, .table x6, .mbEnv x7, .nat x8] → ∃ r, ow = some (.stateRes r) ∧ mmbLoadArgs? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "mmb.load-arg.bound", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13, vs = [.cell x1, .bool x2, .bool x3, .nat x4, .depSet x5, .mbTyList x6, .table x7, .nat x8, .nat x9, .nat x10, .table x11, .mbEnv x12, .nat x13] → ∃ r, ow = some (.stateRes r) ∧ mmbLoadArgBound? x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 = some r
  | "mmb.load-arg.reg", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, vs = [.bool x1, .bool x2, .nat x3, .depSet x4, .mbTyList x5, .table x6, .nat x7, .nat x8, .nat x9, .table x10, .mbEnv x11, .nat x12] → ∃ r, ow = some (.stateRes r) ∧ mmbLoadArgReg? x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 = some r
  | "mmb.def-begin", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thy x1, .policy x2, .nat x3, .mbTyList x4, .mbTy x5] → ∃ r, ow = some (.stateRes r) ∧ mmbDefBegin? x1 x2 x3 x4 x5 = some r
  | "mmb.def-begin.ret", vs, ow => ∀ x1 x2 x3, vs = [.stateRes x1, .nat x2, .mbTy x3] → ∃ r, ow = some (.stateRes r) ∧ mmbDefBeginRet? x1 x2 x3 = some r
  | "mmb.def-begin.ret.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .bool x2, .mbState x3] → ow = some (.stateRes (mmbDefBeginRetGFn x1 x2 x3))
  | "mmb.stmt-term-prim", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.thy x1, .nat x2, .nat x3, .bool x4, .nat x5, .mbTyList x6, .mbTy x7] → ∃ r, ow = some (.thyRes r) ∧ mmbStmtTermPrim? x1 x2 x3 x4 x5 x6 x7 = some r
  | "mmb.stmt-term-prim.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.stateRes x1, .bool x2, .bool x3, .mbTyList x4, .mbTy x5] → ow = some (.thyRes (mmbStmtTermPrimGFn x1 x2 x3 x4 x5))
  | "mmb.def-finish", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.mbState x1, .nat x2, .nat x3, .bool x4, .nat x5, .mbTyList x6, .mbTy x7, .uCmdList x8] → ow = some (.thyRes (mmbDefFinishFn x1 x2 x3 x4 x5 x6 x7 x8))
  | "mmb.def-finish.off", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.bool x1, .mbState x2, .bool x3, .mbTyList x4, .mbTy x5, .uCmdList x6] → ow = some (.thyRes (mmbDefFinishOffFn x1 x2 x3 x4 x5 x6))
  | "mmb.def-finish.val", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .bool x2, .mbExpr x3, .mbState x4, .bool x5, .mbTyList x6, .mbTy x7, .uCmdList x8] → ow = some (.thyRes (mmbDefFinishValFn x1 x2 x3 x4 x5 x6 x7 x8))
  | "mmb.def-finish.u", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.unifyRes x1, .thy x2, .nat x3, .mbTy x4, .mbTyList x5, .uCmdList x6, .bool x7] → ow = some (.thyRes (mmbDefFinishUFn x1 x2 x3 x4 x5 x6 x7))
  | "mmb.thm-begin", vs, ow => ∀ x1 x2 x3 x4, vs = [.thy x1, .policy x2, .mbTyList x3, .nat x4] → ∃ r, ow = some (.stateRes r) ∧ mmbThmBegin? x1 x2 x3 x4 = some r
  | "mmb.thm-finish", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.mbState x1, .nat x2, .nat x3, .bool x4, .bool x5, .bool x6, .mbTyList x7, .uCmdList x8] → ow = some (.thyRes (mmbThmFinishFn x1 x2 x3 x4 x5 x6 x7 x8))
  | "mmb.thm-finish.off", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.bool x1, .mbState x2, .bool x3, .bool x4, .bool x5, .mbTyList x6, .uCmdList x7] → ow = some (.thyRes (mmbThmFinishOffFn x1 x2 x3 x4 x5 x6 x7))
  | "mmb.thm-finish.val", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .mbExpr x2, .deps x3, .mbState x4, .bool x5, .bool x6, .mbTyList x7, .uCmdList x8] → ow = some (.thyRes (mmbThmFinishValFn x1 x2 x3 x4 x5 x6 x7 x8))
  | "mmb.thm-finish.u", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.unifyRes x1, .thy x2, .nat x3, .mbTyList x4, .uCmdList x5, .bool x6, .bool x7, .deps x8, .holeRecList x9] → ow = some (.thyRes (mmbThmFinishUFn x1 x2 x3 x4 x5 x6 x7 x8 x9))
  | "mmb.finish-file", vs, ow => ∀ x1 x2 x3 x4, vs = [.thy x1, .nat x2, .nat x3, .nat x4] → ow = some (.boolRes (mmbFinishFileFn x1 x2 x3 x4))
  | "mmb.finish-file.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .bool x2, .bool x3] → ow = some (.boolRes (mmbFinishFileGFn x1 x2 x3))
  | "thy.admit-hole", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thy x1, .nat x2, .mbTyList x3, .uCmdList x4, .bool x5] → ow = some (.thyRes (thyAdmitHoleFn x1 x2 x3 x4 x5))
  | "thy.put-hole", vs, ow => ∀ x1 x2, vs = [.thy x1, .nat x2] → ow = some (.thy (thyPutHoleFn x1 x2))
  | "thy.fill-hole", vs, ow => ∀ x1 x2 x3, vs = [.thy x1, .nat x2, .deps x3] → ∃ r, ow = some (.thyRes r) ∧ ThyFillHole x1 x2 x3 r
  | "thy.fill-hole.e", vs, ow => ∀ x1 x2 x3 x4, vs = [.thy x1, .nat x2, .thmEntry x3, .deps x4] → ∃ r, ow = some (.thyRes r) ∧ ThyFillHoleE x1 x2 x3 x4 r
  | "thy.fill-hole.cyc", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .thy x2, .nat x3, .nat x4, .mbTyList x5, .uCmdList x6, .deps x7, .bool x8] → ow = some (.thyRes (thyFillHoleCycFn x1 x2 x3 x4 x5 x6 x7 x8))
  | "thy.fill-hole.cyc-sem", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .thy x2, .nat x3, .semBinderList x4, .exprList x5, .expr x6, .deps x7, .bool x8] → ow = some (.thyRes (thyFillHoleCycSemFn x1 x2 x3 x4 x5 x6 x7 x8))
  | "thy.fill-hole.kt", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .table x2, .nat x3, .thmEntry x4] → ow = some (.table (thyFillHoleKtFn x1 x2 x3 x4))
  | "mmb.step-proofs", vs, ow => ∀ x1 x2, vs = [.stateRes x1, .pCmdList x2] → ∃ r, ow = some (.stateRes r) ∧ mmbStepProofs? x1 x2 = some r
  | "mmb.step-proofs.go", vs, ow => ∀ x1 x2 x3 x4, vs = [.pCmdList x1, .slotList x2, .table x3, .pEnv x4] → ∃ r, ow = some (.stateRes r) ∧ mmbStepProofsGo? x1 x2 x3 x4 = some r
  | "mmb.go.stk", vs, ow => ∀ x1 x2 x3 x4, vs = [.refRes x1, .pCmdList x2, .table x3, .pEnv x4] → ∃ r, ow = some (.stateRes r) ∧ mmbGoStk? x1 x2 x3 x4 = some r
  | "mmb.go.so", vs, ow => ∀ x1 x2, vs = [.stepOut x1, .pCmdList x2] → ∃ r, ow = some (.stateRes r) ∧ mmbGoSo? x1 x2 = some r
  | "mmb.term.step-ns", vs, ow => ∀ x1 x2 x3 x4, vs = [.buildRes x1, .table x2, .table x3, .mbCtx x4] → ow = some (.stepOut (mmbTermStepNsFn x1 x2 x3 x4))
  | "mmb.term.step-sv", vs, ow => ∀ x1 x2 x3 x4, vs = [.buildRes x1, .table x2, .table x3, .mbCtx x4] → ow = some (.stepOut (mmbTermStepSvFn x1 x2 x3 x4))
  | "mmb.thm.step-ns", vs, ow => ∀ x1 x2 x3 x4, vs = [.thmRunRes x1, .table x2, .nat x3, .mbCtx x4] → ow = some (.stepOut (mmbThmStepNsFn x1 x2 x3 x4))
  | "mmb.thm.step-sv", vs, ow => ∀ x1 x2 x3 x4, vs = [.thmRunRes x1, .table x2, .nat x3, .mbCtx x4] → ow = some (.stepOut (mmbThmStepSvFn x1 x2 x3 x4))
  | "mmb.go.cold", vs, ow => ∀ x1 x2, vs = [.stateRes x1, .pCmdList x2] → ∃ r, ow = some (.stateRes r) ∧ mmbGoCold? x1 x2 = some r
  | "mmb.go.ref", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .pCmdList x2, .slotList x3, .table x4, .pEnv x5] → ∃ r, ow = some (.stateRes r) ∧ mmbGoRef? x1 x2 x3 x4 x5 = some r
  | "mmb.go.convref", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .pCmdList x2, .slotList x3, .table x4, .pEnv x5] → ∃ r, ow = some (.stateRes r) ∧ mmbGoConvref? x1 x2 x3 x4 x5 = some r
  | "mmb.go.refl", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .pCmdList x2, .slotList x3, .table x4, .pEnv x5] → ∃ r, ow = some (.stateRes r) ∧ mmbGoRefl? x1 x2 x3 x4 x5 = some r
  | "mmb.cong.step", vs, ow => ∀ x1, vs = [.slotList x1] → ∃ r, ow = some (.refRes r) ∧ mmbCongStep? x1 = some r
  | "mmb.cong.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .mbExprList x2, .mbExprList x3, .slotList x4] → ∃ r, ow = some (.refRes r) ∧ mmbCongG? x1 x2 x3 x4 = some r
  | "mmb.zip-coconv", vs, ow => ∀ x1 x2 x3, vs = [.mbExprList x1, .mbExprList x2, .slotList x3] → ∃ r, ow = some (.slotList r) ∧ mmbZipCoconv? x1 x2 x3 = some r
  | "mmb.pop-exprs", vs, ow => ∀ x1 x2, vs = [.nat x1, .slotList x2] → ∃ r, ow = some (.popRes r) ∧ mmbPopExprs? x1 x2 = some r
  | "mmb.pop-exprs.go", vs, ow => ∀ x1 x2 x3, vs = [.nat x1, .slotList x2, .mbExprList x3] → ∃ r, ow = some (.popRes r) ∧ mmbPopExprsGo? x1 x2 x3 = some r
  | "mmb.chk-reg-sort", vs, ow => ∀ x1 x2, vs = [.mbExpr x1, .nat x2] → ow = some (.bool (mmbChkRegSortFn x1 x2))
  | "mmb.chk-arg-dep", vs, ow => ∀ x1 x2 x3, vs = [.mbExpr x1, .bool x2, .nat x3] → ow = some (.depRes (mmbChkArgDepFn x1 x2 x3))
  | "mmb.chk-arg-dep.g", vs, ow => ∀ x1 x2, vs = [.bool x1, .depSet x2] → ow = some (.depRes (mmbChkArgDepGFn x1 x2))
  | "mmb.term.build", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .nat x2, .slotList x3, .nat x4, .mbCtx x5] → ∃ r, ow = some (.buildRes r) ∧ mmbTermBuild? x1 x2 x3 x4 x5 = some r
  | "mmb.term.build-m", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.mode x1, .termEntry x2, .nat x3, .slotList x4, .nat x5] → ∃ r, ow = some (.buildRes r) ∧ mmbTermBuildM? x1 x2 x3 x4 x5 = some r
  | "mmb.term.build-thm", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.nat x1, .termEntry x2, .nat x3, .slotList x4, .nat x5] → ∃ r, ow = some (.buildRes r) ∧ mmbTermBuildThm? x1 x2 x3 x4 x5 = some r
  | "mmb.term.thm1", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.depRes x1, .nat x2, .mbExpr x3, .slotList x4, .nat x5, .nat x6] → ow = some (.buildRes (mmbTermThm1Fn x1 x2 x3 x4 x5 x6))
  | "mmb.term.thm2", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.depRes x1, .nat x2, .mbExprList x3, .slotList x4, .nat x5, .nat x6] → ow = some (.buildRes (mmbTermThm2Fn x1 x2 x3 x4 x5 x6))
  | "mmb.chk-2arg-deps", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.mbExpr x1, .bool x2, .nat x3, .mbExpr x4, .bool x5, .nat x6] → ow = some (.depRes (mmbChk2argDepsFn x1 x2 x3 x4 x5 x6))
  | "mmb.chk-2arg-deps.2", vs, ow => ∀ x1 x2 x3 x4, vs = [.depRes x1, .mbExpr x2, .bool x3, .nat x4] → ow = some (.depRes (mmbChk2argDeps2Fn x1 x2 x3 x4))
  | "mmb.chk-2arg-deps.3", vs, ow => ∀ x1 x2, vs = [.depRes x1, .depSet x2] → ow = some (.depRes (mmbChk2argDeps3Fn x1 x2))
  | "mmb.term.bld2", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.popRes x1, .nat x2, .nat x3, .mode x4, .termEntry x5] → ∃ r, ow = some (.buildRes r) ∧ mmbTermBld2? x1 x2 x3 x4 x5 = some r
  | "mmb.term.deps", vs, ow => ∀ x1 x2 x3 x4, vs = [.mode x1, .mbExprList x2, .mbTyList x3, .mbTy x4] → ∃ r, ow = some (.depRes r) ∧ mmbTermDeps? x1 x2 x3 x4 = some r
  | "mmb.term.bld3", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.depRes x1, .nat x2, .mbExprList x3, .slotList x4, .nat x5, .mbTy x6] → ow = some (.buildRes (mmbTermBld3Fn x1 x2 x3 x4 x5 x6))
  | "mmb.thm-term-deps", vs, ow => ∀ x1 x2, vs = [.mbExprList x1, .mbTyList x2] → ∃ r, ow = some (.depRes r) ∧ mmbThmTermDeps? x1 x2 = some r
  | "mmb.thm-term-deps.1", vs, ow => ∀ x1 x2 x3, vs = [.depRes x1, .mbExprList x2, .mbTyList x3] → ∃ r, ow = some (.depRes r) ∧ mmbThmTermDeps1? x1 x2 x3 = some r
  | "mmb.thm-term-deps.go", vs, ow => ∀ x1 x2 x3, vs = [.mbExprList x1, .mbTyList x2, .depSet x3] → ∃ r, ow = some (.depRes r) ∧ mmbThmTermDepsGo? x1 x2 x3 = some r
  | "mmb.thm-term-deps.go2", vs, ow => ∀ x1 x2 x3 x4, vs = [.depRes x1, .mbExprList x2, .mbTyList x3, .depSet x4] → ∃ r, ow = some (.depRes r) ∧ mmbThmTermDepsGo2? x1 x2 x3 x4 = some r
  | "mmb.def-deps", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.mbExprList x1, .mbTyList x2, .boundDepList x3, .nat x4, .depSet x5, .depSet x6] → ∃ r, ow = some (.depRes r) ∧ mmbDefDeps? x1 x2 x3 x4 x5 x6 = some r
  | "mmb.def-deps.b", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.depRes x1, .mbExprList x2, .mbTyList x3, .boundDepList x4, .nat x5, .depSet x6, .depSet x7] → ∃ r, ow = some (.depRes r) ∧ mmbDefDepsB? x1 x2 x3 x4 x5 x6 x7 = some r
  | "mmb.def-deps.r", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.depRes x1, .depSet x2, .mbExprList x3, .mbTyList x4, .boundDepList x5, .nat x6, .depSet x7, .depSet x8] → ∃ r, ow = some (.depRes r) ∧ mmbDefDepsR? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "mmb.strip-bdl", vs, ow => ∀ x1 x2 x3, vs = [.depSet x1, .depSet x2, .boundDepList x3] → ow = some (.depSet (mmbStripBdlFn x1 x2 x3))
  | "mmb.strip-bdl.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .depSet x2, .depSet x3, .depSet x4, .boundDepList x5] → ow = some (.depSet (mmbStripBdlGFn x1 x2 x3 x4 x5))
  | "mmb.add-ret-bdl", vs, ow => ∀ x1 x2 x3, vs = [.depSet x1, .depSet x2, .boundDepList x3] → ow = some (.depSet (mmbAddRetBdlFn x1 x2 x3))
  | "mmb.add-ret-bdl.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .depSet x2, .depSet x3, .depSet x4, .boundDepList x5] → ow = some (.depSet (mmbAddRetBdlGFn x1 x2 x3 x4 x5))
  | "mmb.thm.run", vs, ow => ∀ x1 x2 x3 x4, vs = [.nat x1, .slotList x2, .table x3, .mbCtx x4] → ∃ r, ow = some (.thmRunRes r) ∧ mmbThmRun? x1 x2 x3 x4 = some r
  | "mmb.thm.run1", vs, ow => ∀ x1 x2 x3 x4, vs = [.cell x1, .slotList x2, .table x3, .mbExprList x4] → ∃ r, ow = some (.thmRunRes r) ∧ mmbThmRun1? x1 x2 x3 x4 = some r
  | "mmb.thm.run1b", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.optNat x1, .thmEntry x2, .slotList x3, .table x4, .mbExprList x5] → ∃ r, ow = some (.thmRunRes r) ∧ mmbThmRun1b? x1 x2 x3 x4 x5 = some r
  | "mmb.thm.run2", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.popRes x1, .mbExpr x2, .table x3, .mbExprList x4, .thmEntry x5] → ∃ r, ow = some (.thmRunRes r) ∧ mmbThmRun2? x1 x2 x3 x4 x5 = some r
  | "mmb.thm.run3", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.thmArgsRes x1, .mbExpr x2, .slotList x3, .mbExprList x4, .uCmdList x5, .deps x6] → ow = some (.thmRunRes (mmbThmRun3Fn x1 x2 x3 x4 x5 x6))
  | "mmb.thm.run4", vs, ow => ∀ x1 x2, vs = [.unifyRes x1, .mbExpr x2] → ow = some (.thmRunRes (mmbThmRun4Fn x1 x2))
  | "mmb.check-thm-args", vs, ow => ∀ x1 x2 x3, vs = [.mbExprList x1, .mbTyList x2, .table x3] → ∃ r, ow = some (.thmArgsRes r) ∧ mmbCheckThmArgs? x1 x2 x3 = some r
  | "mmb.cta.reg", vs, ow => ∀ x1 x2 x3 x4, vs = [.mbExprList x1, .mbTyList x2, .table x3, .nat x4] → ∃ r, ow = some (.thmArgsRes r) ∧ mmbCtaReg? x1 x2 x3 x4 = some r
  | "mmb.cta.reg.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .mbExprList x2, .mbTyList x3, .table x4, .nat x5] → ∃ r, ow = some (.thmArgsRes r) ∧ mmbCtaRegG? x1 x2 x3 x4 x5 = some r
  | "mmb.cta.go", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.mbExprList x1, .mbTyList x2, .boundDepList x3, .nat x4, .table x5, .nat x6] → ∃ r, ow = some (.thmArgsRes r) ∧ mmbCtaGo? x1 x2 x3 x4 x5 x6 = some r
  | "mmb.cta.bnd-step", vs, ow => ∀ x1 x2 x3 x4, vs = [.mbExpr x1, .nat x2, .table x3, .nat x4] → ow = some (.ctaBndRes (mmbCtaBndStepFn x1 x2 x3 x4))
  | "mmb.cta.bnd-chk", vs, ow => ∀ x1 x2 x3 x4, vs = [.mbExpr x1, .nat x2, .table x3, .nat x4] → ow = some (.depRes (mmbCtaBndChkFn x1 x2 x3 x4))
  | "mmb.cta.bnd-chk2", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .bool x2, .depSet x3] → ow = some (.depRes (mmbCtaBndChk2Fn x1 x2 x3))
  | "mmb.cta.bnd-put", vs, ow => ∀ x1 x2 x3 x4, vs = [.depRes x1, .mbExpr x2, .table x3, .nat x4] → ow = some (.ctaBndRes (mmbCtaBndPutFn x1 x2 x3 x4))
  | "mmb.cta.bnd-next", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.ctaBndRes x1, .mbExprList x2, .mbTyList x3, .boundDepList x4, .nat x5] → ∃ r, ow = some (.thmArgsRes r) ∧ mmbCtaBndNext? x1 x2 x3 x4 x5 = some r
  | "mmb.cta.reg-chk", vs, ow => ∀ x1 x2 x3 x4, vs = [.mbExpr x1, .nat x2, .depSet x3, .boundDepList x4] → ow = some (.boolRes (mmbCtaRegChkFn x1 x2 x3 x4))
  | "mmb.cta.reg-chk2", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.boolRes (mmbCtaRegChk2Fn x1 x2))
  | "mmb.cta.reg-put", vs, ow => ∀ x1 x2 x3 x4, vs = [.boolRes x1, .mbExpr x2, .table x3, .nat x4] → ow = some (.thmArgsRes (mmbCtaRegPutFn x1 x2 x3 x4))
  | "mmb.cta.reg-next", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thmArgsRes x1, .mbExprList x2, .mbTyList x3, .boundDepList x4, .nat x5] → ∃ r, ow = some (.thmArgsRes r) ∧ mmbCtaRegNext? x1 x2 x3 x4 x5 = some r
  | "mmb.all-disj-bdl", vs, ow => ∀ x1 x2 x3, vs = [.depSet x1, .depSet x2, .boundDepList x3] → ow = some (.bool (mmbAllDisjBdlFn x1 x2 x3))
  | "mmb.do-dummy", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.nat x1, .slotList x2, .table x3, .nat x4, .table x5, .mbCtx x6] → ∃ r, ow = some (.stateRes r) ∧ mmbDoDummy? x1 x2 x3 x4 x5 x6 = some r
  | "mmb.do-dummy.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.cell x1, .bool x2, .nat x3, .mbState x4] → ∃ r, ow = some (.stateRes r) ∧ mmbDoDummyG? x1 x2 x3 x4 = some r
  | "mmb.push-save-dummy", vs, ow => ∀ x1 x2, vs = [.mbExpr x1, .mbState x2] → ow = some (.stateRes (mmbPushSaveDummyFn x1 x2))
  | "mmb.do-hyp", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.slotList x1, .table x2, .nat x3, .table x4, .mbCtx x5] → ow = some (.stateRes (mmbDoHypFn x1 x2 x3 x4 x5))
  | "mmb.do-hyp.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .mbExpr x2, .mbState x3] → ow = some (.stateRes (mmbDoHypGFn x1 x2 x3))
  | "mmb.do-sorry", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.slotList x1, .table x2, .nat x3, .table x4, .mbCtx x5] → ow = some (.stateRes (mmbDoSorryFn x1 x2 x3 x4 x5))
  | "mmb.do-sorry.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .mbExpr x2, .mbState x3] → ow = some (.stateRes (mmbDoSorryGFn x1 x2 x3))
  | "mmb.do-unfold", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.slotList x1, .table x2, .nat x3, .table x4, .mbCtx x5] → ow = some (.stateRes (mmbDoUnfoldFn x1 x2 x3 x4 x5))
  | "mmb.do-unfold.app", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.mbExpr x1, .mbExpr x2, .mbExpr x3, .slotList x4, .mbState x5] → ow = some (.stateRes (mmbDoUnfoldAppFn x1 x2 x3 x4 x5))
  | "mmb.do-unfold.te", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.cell x1, .mbExprList x2, .mbExpr x3, .mbExpr x4, .slotList x5, .mbState x6] → ow = some (.stateRes (mmbDoUnfoldTeFn x1 x2 x3 x4 x5 x6))
  | "mmb.do-unfold.u", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.unifyRes x1, .mbExpr x2, .mbExpr x3, .slotList x4, .mbState x5] → ow = some (.stateRes (mmbDoUnfoldUFn x1 x2 x3 x4 x5))
  | "mmb.copy-heap-uheap", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .table x2, .nat x3, .nat x4] → ow = some (.table (mmbCopyHeapUheapFn x1 x2 x3 x4))
  | "mmb.copy-heap-uheap.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .table x2, .table x3, .nat x4, .nat x5] → ow = some (.table (mmbCopyHeapUheapGFn x1 x2 x3 x4 x5))
  | "mmb.copy-heap-uheap.c", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .table x2, .table x3, .nat x4, .nat x5] → ow = some (.table (mmbCopyHeapUheapCFn x1 x2 x3 x4 x5))
  | "mmb.copy-args-uheap", vs, ow => ∀ x1 x2 x3, vs = [.mbExprList x1, .table x2, .nat x3] → ow = some (.table (mmbCopyArgsUheapFn x1 x2 x3))
  | "mmb.run-unify", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.uCmdList x1, .mbExprList x2, .table x3, .nat x4, .uEnv x5] → ow = some (.unifyRes (mmbRunUnifyFn x1 x2 x3 x4 x5))
  | "mmb.u-end", vs, ow => ∀ x1 x2 x3, vs = [.uEnv x1, .mbExprList x2, .table x3] → ow = some (.unifyRes (mmbUEndFn x1 x2 x3))
  | "mmb.u-ref.chk", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .cell x2, .mbExpr x3] → ow = some (.uRefRes (mmbURefChkFn x1 x2 x3))
  | "mmb.u-ref.eq", vs, ow => ∀ x1, vs = [.bool x1] → ow = some (.uRefRes (mmbURefEqFn x1))
  | "mmb.u-ref.next", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.uRefRes x1, .uCmdList x2, .mbExprList x3, .table x4, .nat x5, .uEnv x6] → ow = some (.unifyRes (mmbURefNextFn x1 x2 x3 x4 x5 x6))
  | "mmb.u-term.ok", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.bool x1, .uCmdList x2, .mbExprList x3, .table x4, .nat x5, .uEnv x6] → ow = some (.unifyRes (mmbUTermOkFn x1 x2 x3 x4 x5 x6))
  | "mmb.u-app-args", vs, ow => ∀ x1 x2, vs = [.mbExpr x1, .nat x2] → ow = some (.optArgs (mmbUAppArgsFn x1 x2))
  | "mmb.u-app-args.g", vs, ow => ∀ x1 x2, vs = [.bool x1, .mbExprList x2] → ow = some (.optArgs (mmbUAppArgsGFn x1 x2))
  | "mmb.u-app-save", vs, ow => ∀ x1 x2 x3 x4, vs = [.mbExpr x1, .nat x2, .table x3, .nat x4] → ow = some (.uAppSave (mmbUAppSaveFn x1 x2 x3 x4))
  | "mmb.u-app-save.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.optArgs x1, .mbExpr x2, .table x3, .nat x4] → ow = some (.uAppSave (mmbUAppSaveGFn x1 x2 x3 x4))
  | "mmb.u-termsave.cont", vs, ow => ∀ x1 x2 x3 x4, vs = [.uAppSave x1, .uCmdList x2, .mbExprList x3, .uEnv x4] → ow = some (.unifyRes (mmbUTermsaveContFn x1 x2 x3 x4))
  | "mmb.u-dummy", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.uEnv x1, .nat x2, .uCmdList x3, .mbExprList x4, .table x5, .nat x6] → ow = some (.unifyRes (mmbUDummyFn x1 x2 x3 x4 x5 x6))
  | "mmb.u-dummy.chk", vs, ow => ∀ x1 x2 x3 x4, vs = [.nat x1, .mbExpr x2, .table x3, .nat x4] → ow = some (.boolRes (mmbUDummyChkFn x1 x2 x3 x4))
  | "mmb.u-dummy.chk2", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.boolRes (mmbUDummyChk2Fn x1 x2))
  | "mmb.u-dummy.put", vs, ow => ∀ x1 x2 x3 x4, vs = [.boolRes x1, .mbExpr x2, .table x3, .nat x4] → ow = some (.uDummyRes (mmbUDummyPutFn x1 x2 x3 x4))
  | "mmb.u-dummy.cont", vs, ow => ∀ x1 x2 x3 x4, vs = [.uDummyRes x1, .uCmdList x2, .mbExprList x3, .uEnv x4] → ow = some (.unifyRes (mmbUDummyContFn x1 x2 x3 x4))
  | "mmb.uheap-disj", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .nat x2, .nat x3, .depSet x4] → ow = some (.bool (mmbUheapDisjFn x1 x2 x3 x4))
  | "mmb.uheap-disj.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .table x2, .nat x3, .nat x4, .depSet x5] → ow = some (.bool (mmbUheapDisjGFn x1 x2 x3 x4 x5))
  | "mmb.uheap-disj.c", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .table x2, .nat x3, .nat x4, .depSet x5] → ow = some (.bool (mmbUheapDisjCFn x1 x2 x3 x4 x5))
  | "mmb.u-hyp", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.uEnv x1, .uCmdList x2, .mbExprList x3, .table x4, .nat x5] → ow = some (.unifyRes (mmbUHypFn x1 x2 x3 x4 x5))
  | "expr.eq", vs, ow => ∀ x1 x2, vs = [.expr x1, .expr x2] → ow = some (.bool (exprEqFn x1 x2))
  | "exprs.eq", vs, ow => ∀ x1 x2, vs = [.exprList x1, .exprList x2] → ow = some (.bool (exprsEqFn x1 x2))
  | "es.nth", vs, ow => ∀ x1 x2, vs = [.exprList x1, .nat x2] → ∃ r, ow = some (.optExpr r) ∧ esNth? x1 x2 = some r
  | "es.append", vs, ow => ∀ x1 x2, vs = [.exprList x1, .exprList x2] → ow = some (.exprList (esAppendFn x1 x2))
  | "es.len-eq-sbs", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .exprList x2] → ow = some (.bool (esLenEqSbsFn x1 x2))
  | "sbs.nth", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .nat x2] → ∃ r, ow = some (.optBinder r) ∧ sbsNth? x1 x2 = some r
  | "sbs.append", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .semBinderList x2] → ow = some (.semBinderList (sbsAppendFn x1 x2))
  | "sbs.len", vs, ow => ∀ x1, vs = [.semBinderList x1] → ow = some (.nat (sbsLenFn x1))
  | "sbs.len.go", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .nat x2] → ow = some (.nat (sbsLenGoFn x1 x2))
  | "sbs.bound-mask", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .nat x2] → ∃ r, ow = some (.depSet r) ∧ sbsBoundMask? x1 x2 = some r
  | "sbs.of-dummies", vs, ow => ∀ x1, vs = [.natList x1] → ow = some (.semBinderList (sbsOfDummiesFn x1))
  | "nl.map-var", vs, ow => ∀ x1, vs = [.natList x1] → ow = some (.exprList (nlMapVarFn x1))
  | "nl.len-eq", vs, ow => ∀ x1 x2, vs = [.natList x1, .natList x2] → ow = some (.bool (nlLenEqFn x1 x2))
  | "sais.len-eq-sbs", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .semArgInfoList x2] → ow = some (.bool (saisLenEqSbsFn x1 x2))
  | "es.len-eq", vs, ow => ∀ x1 x2, vs = [.exprList x1, .exprList x2] → ow = some (.bool (esLenEqFn x1 x2))
  | "stt.get", vs, ow => ∀ x1 x2, vs = [.semTermTrie x1, .nat x2] → ow = some (.termEntry (sttGetFn x1 x2))
  | "stt.put", vs, ow => ∀ x1 x2 x3, vs = [.semTermTrie x1, .nat x2, .termEntry x3] → ow = some (.semTermTrie (sttPutFn x1 x2 x3))
  | "sem.tt-snap", vs, ow => ∀ x1, vs = [.table x1] → ow = some (.semTermTrie (semTtSnapFn x1))
  | "sem.tt-snap.go", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .nat x2, .nat x3, .semTermTrie x4] → ow = some (.semTermTrie (semTtSnapGoFn x1 x2 x3 x4))
  | "sem.tt-snap.g", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .table x2, .nat x3, .nat x4, .semTermTrie x5] → ow = some (.semTermTrie (semTtSnapGFn x1 x2 x3 x4 x5))
  | "sem.tt-snap.c", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .table x2, .nat x3, .nat x4, .semTermTrie x5] → ow = some (.semTermTrie (semTtSnapCFn x1 x2 x3 x4 x5))
  | "sem.check-binder", vs, ow => ∀ x1 x2 x3, vs = [.table x1, .depSet x2, .semBinder x3] → ow = some (.boolRes (semCheckBinderFn x1 x2 x3))
  | "sem.chk-bnd.c", vs, ow => ∀ x1, vs = [.cell x1] → ow = some (.boolRes (semChkBndCFn x1))
  | "sem.chk-reg.g", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.boolRes (semChkRegGFn x1 x2))
  | "sem.check-dummy", vs, ow => ∀ x1 x2, vs = [.table x1, .nat x2] → ow = some (.boolRes (semCheckDummyFn x1 x2))
  | "sem.chk-dum.c", vs, ow => ∀ x1, vs = [.cell x1] → ow = some (.boolRes (semChkDumCFn x1))
  | "sem.check-ctx", vs, ow => ∀ x1 x2, vs = [.table x1, .semBinderList x2] → ∃ r, ow = some (.boolRes r) ∧ semCheckCtx? x1 x2 = some r
  | "sem.check-ctx.go", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .depSet x2, .nat x3, .semBinderList x4] → ∃ r, ow = some (.boolRes r) ∧ semCheckCtxGo? x1 x2 x3 x4 = some r
  | "sem.check-ctx.b", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.boolRes x1, .table x2, .depSet x3, .nat x4, .semBinderList x5] → ∃ r, ow = some (.boolRes r) ∧ semCheckCtxB? x1 x2 x3 x4 x5 = some r
  | "sem.check-ctx.r", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.boolRes x1, .table x2, .depSet x3, .nat x4, .semBinderList x5] → ∃ r, ow = some (.boolRes r) ∧ semCheckCtxR? x1 x2 x3 x4 x5 = some r
  | "sem.check-dummies", vs, ow => ∀ x1 x2, vs = [.table x1, .natList x2] → ow = some (.boolRes (semCheckDummiesFn x1 x2))
  | "sem.check-dummies.g", vs, ow => ∀ x1 x2 x3, vs = [.boolRes x1, .table x2, .natList x3] → ow = some (.boolRes (semCheckDummiesGFn x1 x2 x3))
  | "sem.check-var", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .nat x2] → ∃ r, ow = some (.semTyped r) ∧ semCheckVar? x1 x2 = some r
  | "sem.check-var.ob", vs, ow => ∀ x1 x2, vs = [.optBinder x1, .nat x2] → ∃ r, ow = some (.semTyped r) ∧ semCheckVarOb? x1 x2 = some r
  | "sem.fits-binder", vs, ow => ∀ x1 x2, vs = [.semBinder x1, .semArgInfo x2] → ow = some (.bool (semFitsBinderFn x1 x2))
  | "sem.check-args-info", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .semArgInfoList x2] → ∃ r, ow = some (.semArgsDepRes r) ∧ semCheckArgsInfo? x1 x2 = some r
  | "sem.check-args-info.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .semBinderList x2, .semArgInfoList x3] → ∃ r, ow = some (.semArgsDepRes r) ∧ semCheckArgsInfoG? x1 x2 x3 = some r
  | "sem.check-args-info.go", vs, ow => ∀ x1 x2 x3, vs = [.semBinderList x1, .semArgInfoList x2, .depSet x3] → ∃ r, ow = some (.semArgsDepRes r) ∧ semCheckArgsInfoGo? x1 x2 x3 = some r
  | "sem.check-args-info.step", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.bool x1, .expr x2, .depSet x3, .semBinderList x4, .semArgInfoList x5, .depSet x6] → ∃ r, ow = some (.semArgsDepRes r) ∧ semCheckArgsInfoStep? x1 x2 x3 x4 x5 x6 = some r
  | "sem.check-args-info.cons", vs, ow => ∀ x1 x2, vs = [.expr x1, .semArgsDepRes x2] → ow = some (.semArgsDepRes (semCheckArgsInfoConsFn x1 x2))
  | "sem.app-step", vs, ow => ∀ x1 x2 x3, vs = [.table x1, .nat x2, .semArgInfoList x3] → ∃ r, ow = some (.semTyped r) ∧ semAppStep? x1 x2 x3 = some r
  | "sem.app-step.c", vs, ow => ∀ x1 x2, vs = [.cell x1, .semArgInfoList x2] → ∃ r, ow = some (.semTyped r) ∧ semAppStepC? x1 x2 = some r
  | "sem.app-step.r", vs, ow => ∀ x1 x2, vs = [.semArgsDepRes x1, .nat x2] → ow = some (.semTyped (semAppStepRFn x1 x2))
  | "sem.infer", vs, ow => ∀ x1 x2 x3, vs = [.thy x1, .semBinderList x2, .expr x3] → ∃ r, ow = some (.semTyped r) ∧ semInfer? x1 x2 x3 = some r
  | "sem.infer.m", vs, ow => ∀ x1 x2 x3, vs = [.semTermTrie x1, .semBinderList x2, .expr x3] → ∃ r, ow = some (.semTyped r) ∧ semInferM? x1 x2 x3 = some r
  | "sem.infer.te", vs, ow => ∀ x1 x2 x3 x4, vs = [.termEntry x1, .semTermTrie x2, .semBinderList x3, .exprList x4] → ∃ r, ow = some (.semTyped r) ∧ semInferTe? x1 x2 x3 x4 = some r
  | "sem.infer.args", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.bool x1, .semBinderList x2, .nat x3, .semTermTrie x4, .semBinderList x5, .exprList x6] → ∃ r, ow = some (.semTyped r) ∧ semInferArgs? x1 x2 x3 x4 x5 x6 = some r
  | "sem.infer.args.go", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.semBinderList x1, .exprList x2, .semTermTrie x3, .semBinderList x4, .depSet x5] → ∃ r, ow = some (.semDepRes r) ∧ semInferArgsGo? x1 x2 x3 x4 x5 = some r
  | "sem.infer.args.one", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.semTyped x1, .semBinder x2, .expr x3, .semBinderList x4, .exprList x5, .semTermTrie x6, .semBinderList x7, .depSet x8] → ∃ r, ow = some (.semDepRes r) ∧ semInferArgsOne? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.infer.args.fit", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.bool x1, .depSet x2, .semBinderList x3, .exprList x4, .semTermTrie x5, .semBinderList x6, .depSet x7] → ∃ r, ow = some (.semDepRes r) ∧ semInferArgsFit? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.infer.ret", vs, ow => ∀ x1 x2, vs = [.semDepRes x1, .nat x2] → ow = some (.semTyped (semInferRetFn x1 x2))
  | "sem.infer-list.m", vs, ow => ∀ x1 x2 x3, vs = [.semTermTrie x1, .semBinderList x2, .exprList x3] → ∃ r, ow = some (.semInfosRes r) ∧ semInferListM? x1 x2 x3 = some r
  | "sem.infer-list.1", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.semTyped x1, .expr x2, .exprList x3, .semTermTrie x4, .semBinderList x5] → ∃ r, ow = some (.semInfosRes r) ∧ semInferList1? x1 x2 x3 x4 x5 = some r
  | "sem.infer-list.2", vs, ow => ∀ x1 x2, vs = [.semArgInfo x1, .semInfosRes x2] → ow = some (.semInfosRes (semInferList2Fn x1 x2))
  | "sem.check-stmt-info", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .nat x2, .nat x3, .depSet x4] → ∃ r, ow = some (.boolRes r) ∧ semCheckStmtInfo? x1 x2 x3 x4 = some r
  | "sem.check-stmt-info.g", vs, ow => ∀ x1 x2, vs = [.bool x1, .bool x2] → ow = some (.boolRes (semCheckStmtInfoGFn x1 x2))
  | "sem.check-stmt.m", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .semTermTrie x2, .semBinderList x3, .expr x4] → ∃ r, ow = some (.boolRes r) ∧ semCheckStmtM? x1 x2 x3 x4 = some r
  | "sem.check-stmt.m1", vs, ow => ∀ x1 x2, vs = [.table x1, .semTyped x2] → ow = some (.boolRes (semCheckStmtM1Fn x1 x2))
  | "sem.check-stmt.m2", vs, ow => ∀ x1, vs = [.bool x1] → ow = some (.boolRes (semCheckStmtM2Fn x1))
  | "sem.check-stmts.m", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .semTermTrie x2, .semBinderList x3, .exprList x4] → ∃ r, ow = some (.boolRes r) ∧ semCheckStmtsM? x1 x2 x3 x4 = some r
  | "sem.check-stmts.m1", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.boolRes x1, .table x2, .semTermTrie x3, .semBinderList x4, .exprList x5] → ∃ r, ow = some (.boolRes r) ∧ semCheckStmtsM1? x1 x2 x3 x4 x5 = some r
  | "sem.fv", vs, ow => ∀ x1 x2 x3, vs = [.thy x1, .semBinderList x2, .expr x3] → ∃ r, ow = some (.semDepRes r) ∧ semFv? x1 x2 x3 = some r
  | "sem.fv.m", vs, ow => ∀ x1 x2 x3, vs = [.semTermTrie x1, .semBinderList x2, .expr x3] → ∃ r, ow = some (.semDepRes r) ∧ semFvM? x1 x2 x3 = some r
  | "sem.fv.var", vs, ow => ∀ x1 x2, vs = [.optBinder x1, .nat x2] → ∃ r, ow = some (.semDepRes r) ∧ semFvVar? x1 x2 = some r
  | "sem.fv.te", vs, ow => ∀ x1 x2 x3 x4, vs = [.termEntry x1, .semTermTrie x2, .semBinderList x3, .exprList x4] → ∃ r, ow = some (.semDepRes r) ∧ semFvTe? x1 x2 x3 x4 = some r
  | "sem.fv.app", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.bool x1, .semBinderList x2, .depSet x3, .semTermTrie x4, .semBinderList x5, .exprList x6] → ∃ r, ow = some (.semDepRes r) ∧ semFvApp? x1 x2 x3 x4 x5 x6 = some r
  | "sem.fv.bimgs", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semBinderList x1, .exprList x2, .semTermTrie x3, .semBinderList x4, .nat x5, .depSet x6] → ∃ r, ow = some (.semBImgsRes r) ∧ semFvBimgs? x1 x2 x3 x4 x5 x6 = some r
  | "sem.fv.bimgs.bnd", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.optBinder x1, .nat x2, .nat x3, .semBinderList x4, .exprList x5, .semTermTrie x6, .semBinderList x7, .nat x8, .depSet x9] → ∃ r, ow = some (.semBImgsRes r) ∧ semFvBimgsBnd? x1 x2 x3 x4 x5 x6 x7 x8 x9 = some r
  | "sem.fv.bimgs.bnd2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .nat x2, .nat x3, .semBinderList x4, .exprList x5, .semTermTrie x6, .semBinderList x7, .depSet x8] → ∃ r, ow = some (.semBImgsRes r) ∧ semFvBimgsBnd2? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.fv.bimgs.cons", vs, ow => ∀ x1 x2 x3, vs = [.nat x1, .nat x2, .semBImgsRes x3] → ow = some (.semBImgsRes (semFvBimgsConsFn x1 x2 x3))
  | "sem.fv.bimgs.reg", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.semTyped x1, .nat x2, .semBinderList x3, .exprList x4, .semTermTrie x5, .semBinderList x6, .nat x7, .depSet x8] → ∃ r, ow = some (.semBImgsRes r) ∧ semFvBimgsReg? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.fv.bimgs.reg2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.bool x1, .semBinderList x2, .exprList x3, .semTermTrie x4, .semBinderList x5, .nat x6, .depSet x7] → ∃ r, ow = some (.semBImgsRes r) ∧ semFvBimgsReg2? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.fv.after-bimgs", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semBImgsRes x1, .semBinderList x2, .exprList x3, .depSet x4, .semTermTrie x5, .semBinderList x6] → ∃ r, ow = some (.semDepRes r) ∧ semFvAfterBimgs? x1 x2 x3 x4 x5 x6 = some r
  | "sem.fv.after-ret", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .semBinderList x2, .exprList x3, .semBImgList x4, .depSet x5, .depSet x6, .semTermTrie x7, .semBinderList x8] → ∃ r, ow = some (.semDepRes r) ∧ semFvAfterRet? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.fv.contribs", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.semBinderList x1, .exprList x2, .semBImgList x3, .depSet x4, .semTermTrie x5, .semBinderList x6, .depSet x7] → ∃ r, ow = some (.semDepRes r) ∧ semFvContribs? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.fv.contribs.reg", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, vs = [.bool x1, .depSet x2, .expr x3, .semBinderList x4, .exprList x5, .semBImgList x6, .depSet x7, .semTermTrie x8, .semBinderList x9, .depSet x10] → ∃ r, ow = some (.semDepRes r) ∧ semFvContribsReg? x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 = some r
  | "sem.fv.contribs.fv", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.semDepRes x1, .depSet x2, .semBinderList x3, .exprList x4, .semBImgList x5, .depSet x6, .semTermTrie x7, .semBinderList x8, .depSet x9] → ∃ r, ow = some (.semDepRes r) ∧ semFvContribsFv? x1 x2 x3 x4 x5 x6 x7 x8 x9 = some r
  | "sem.fv.finish", vs, ow => ∀ x1 x2, vs = [.semDepRes x1, .depSet x2] → ow = some (.semDepRes (semFvFinishFn x1 x2))
  | "sem.fv.sel-imgs", vs, ow => ∀ x1 x2, vs = [.depSet x1, .semBImgList x2] → ∃ r, ow = some (.depSet r) ∧ semFvSelImgs? x1 x2 = some r
  | "sem.fv.sel-imgs.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .nat x2, .depSet x3, .semBImgList x4] → ∃ r, ow = some (.depSet r) ∧ semFvSelImgsG? x1 x2 x3 x4 = some r
  | "sem.subst", vs, ow => ∀ x1 x2, vs = [.exprList x1, .expr x2] → ∃ r, ow = some (.semExprRes r) ∧ semSubst? x1 x2 = some r
  | "sem.subst.var", vs, ow => ∀ x1, vs = [.optExpr x1] → ow = some (.semExprRes (semSubstVarFn x1))
  | "sem.subst.app", vs, ow => ∀ x1 x2, vs = [.nat x1, .semExprsRes x2] → ow = some (.semExprRes (semSubstAppFn x1 x2))
  | "sem.subst.list", vs, ow => ∀ x1 x2, vs = [.exprList x1, .exprList x2] → ∃ r, ow = some (.semExprsRes r) ∧ semSubstList? x1 x2 = some r
  | "sem.subst.list1", vs, ow => ∀ x1 x2 x3, vs = [.semExprRes x1, .exprList x2, .exprList x3] → ∃ r, ow = some (.semExprsRes r) ∧ semSubstList1? x1 x2 x3 = some r
  | "sem.subst.list2", vs, ow => ∀ x1 x2, vs = [.expr x1, .semExprsRes x2] → ow = some (.semExprsRes (semSubstList2Fn x1 x2))
  | "sem.zip-entries", vs, ow => ∀ x1 x2 x3, vs = [.semBinderList x1, .semArgInfoList x2, .nat x3] → ∃ r, ow = some (.semEntryList r) ∧ semZipEntries? x1 x2 x3 = some r
  | "sem.dv-pair", vs, ow => ∀ x1 x2 x3, vs = [.nat x1, .depSet x2, .semEntry x3] → ∃ r, ow = some (.bool r) ∧ semDvPair? x1 x2 x3 = some r
  | "sem.dv-pair.bnd", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .depSet x2, .depSet x3] → ow = some (.bool (semDvPairBndFn x1 x2 x3))
  | "sem.dv-pair.reg", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .depSet x2, .depSet x3] → ow = some (.bool (semDvPairRegFn x1 x2 x3))
  | "sem.dv-row", vs, ow => ∀ x1 x2 x3, vs = [.nat x1, .depSet x2, .semEntryList x3] → ∃ r, ow = some (.bool r) ∧ semDvRow? x1 x2 x3 = some r
  | "sem.dv-all", vs, ow => ∀ x1 x2, vs = [.semEntryList x1, .semEntryList x2] → ∃ r, ow = some (.bool r) ∧ semDvAll? x1 x2 = some r
  | "sem.check-admissible-infos", vs, ow => ∀ x1 x2, vs = [.semBinderList x1, .semArgInfoList x2] → ∃ r, ow = some (.semArgsDepRes r) ∧ semCheckAdmissibleInfos? x1 x2 = some r
  | "sem.check-admissible-infos.dv", vs, ow => ∀ x1 x2 x3, vs = [.semArgsDepRes x1, .semBinderList x2, .semArgInfoList x3] → ∃ r, ow = some (.semArgsDepRes r) ∧ semCheckAdmissibleInfosDv? x1 x2 x3 = some r
  | "sem.check-admissible-infos.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .depSet x2, .exprList x3] → ow = some (.semArgsDepRes (semCheckAdmissibleInfosGFn x1 x2 x3))
  | "sem.check-fresh-dummies", vs, ow => ∀ x1 x2 x3 x4, vs = [.semBinderList x1, .natList x2, .natList x3, .depSet x4] → ∃ r, ow = some (.boolRes r) ∧ semCheckFreshDummies? x1 x2 x3 x4 = some r
  | "sem.cfd.len", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.bool x1, .semBinderList x2, .natList x3, .natList x4, .depSet x5] → ∃ r, ow = some (.boolRes r) ∧ semCfdLen? x1 x2 x3 x4 x5 = some r
  | "sem.cfd.go", vs, ow => ∀ x1 x2 x3 x4, vs = [.semBinderList x1, .natList x2, .natList x3, .depSet x4] → ∃ r, ow = some (.boolRes r) ∧ semCfdGo? x1 x2 x3 x4 = some r
  | "sem.cfd.ob", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.optBinder x1, .nat x2, .nat x3, .semBinderList x4, .natList x5, .natList x6, .depSet x7] → ∃ r, ow = some (.boolRes r) ∧ semCfdOb? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.cfd.chk", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.bool x1, .bool x2, .depSet x3, .semBinderList x4, .natList x5, .natList x6, .depSet x7] → ∃ r, ow = some (.boolRes r) ∧ semCfdChk? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.conv-refl-step", vs, ow => ∀ x1 x2, vs = [.expr x1, .nat x2] → ow = some (.semConvRes (semConvReflStepFn x1 x2))
  | "sem.conv-symm-step", vs, ow => ∀ x1 x2 x3, vs = [.expr x1, .expr x2, .nat x3] → ow = some (.semConvRes (semConvSymmStepFn x1 x2 x3))
  | "sem.conv-trans-step", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.expr x1, .expr x2, .nat x3, .expr x4, .expr x5, .nat x6] → ow = some (.semConvRes (semConvTransStepFn x1 x2 x3 x4 x5 x6))
  | "sem.conv-trans.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .expr x2, .expr x3, .nat x4] → ow = some (.semConvRes (semConvTransGFn x1 x2 x3 x4))
  | "sem.conv-cong-step", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .nat x2, .semArgInfoList x3, .semArgInfoList x4] → ∃ r, ow = some (.semConvRes r) ∧ semConvCongStep? x1 x2 x3 x4 = some r
  | "sem.conv-cong-step.c", vs, ow => ∀ x1 x2 x3 x4, vs = [.cell x1, .nat x2, .semArgInfoList x3, .semArgInfoList x4] → ∃ r, ow = some (.semConvRes r) ∧ semConvCongStepC? x1 x2 x3 x4 = some r
  | "sem.conv-cong-step.l", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.semArgsDepRes x1, .semBinderList x2, .nat x3, .nat x4, .semArgInfoList x5] → ∃ r, ow = some (.semConvRes r) ∧ semConvCongStepL? x1 x2 x3 x4 x5 = some r
  | "sem.conv-cong-step.r", vs, ow => ∀ x1 x2 x3 x4, vs = [.semArgsDepRes x1, .nat x2, .exprList x3, .nat x4] → ow = some (.semConvRes (semConvCongStepRFn x1 x2 x3 x4))
  | "sem.conv-unfold-step", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.table x1, .semBinderList x2, .nat x3, .semArgInfoList x4, .natList x5] → ∃ r, ow = some (.semConvRes r) ∧ semConvUnfoldStep? x1 x2 x3 x4 x5 = some r
  | "sem.conv-unfold-step.c", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .semBinderList x2, .nat x3, .semArgInfoList x4, .natList x5] → ∃ r, ow = some (.semConvRes r) ∧ semConvUnfoldStepC? x1 x2 x3 x4 x5 = some r
  | "sem.conv-unfold.te", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.termEntry x1, .semBinderList x2, .nat x3, .semArgInfoList x4, .natList x5] → ∃ r, ow = some (.semConvRes r) ∧ semConvUnfoldTe? x1 x2 x3 x4 x5 = some r
  | "sem.conv-unfold.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.semArgsDepRes x1, .semBinderList x2, .nat x3, .nat x4, .natList x5, .expr x6, .natList x7] → ∃ r, ow = some (.semConvRes r) ∧ semConvUnfold1? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.conv-unfold.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.boolRes x1, .nat x2, .nat x3, .exprList x4, .expr x5, .natList x6] → ∃ r, ow = some (.semConvRes r) ∧ semConvUnfold2? x1 x2 x3 x4 x5 x6 = some r
  | "sem.conv-unfold.3", vs, ow => ∀ x1 x2 x3 x4, vs = [.semExprRes x1, .nat x2, .nat x3, .exprList x4] → ow = some (.semConvRes (semConvUnfold3Fn x1 x2 x3 x4))
  | "sem.conv-check", vs, ow => ∀ x1 x2 x3, vs = [.thy x1, .semBinderList x2, .conv x3] → ∃ r, ow = some (.semConvRes r) ∧ semConvCheck? x1 x2 x3 = some r
  | "sem.conv-check.m", vs, ow => ∀ x1 x2 x3, vs = [.semTermTrie x1, .semBinderList x2, .conv x3] → ∃ r, ow = some (.semConvRes r) ∧ semConvCheckM? x1 x2 x3 = some r
  | "sem.conv-check.refl", vs, ow => ∀ x1 x2, vs = [.expr x1, .semTyped x2] → ow = some (.semConvRes (semConvCheckReflFn x1 x2))
  | "sem.conv-check.symm", vs, ow => ∀ x1, vs = [.semConvRes x1] → ow = some (.semConvRes (semConvCheckSymmFn x1))
  | "sem.conv-check.t1", vs, ow => ∀ x1 x2 x3 x4, vs = [.semConvRes x1, .semTermTrie x2, .semBinderList x3, .conv x4] → ∃ r, ow = some (.semConvRes r) ∧ semConvCheckT1? x1 x2 x3 x4 = some r
  | "sem.conv-check.t2", vs, ow => ∀ x1 x2 x3 x4, vs = [.expr x1, .expr x2, .nat x3, .semConvRes x4] → ow = some (.semConvRes (semConvCheckT2Fn x1 x2 x3 x4))
  | "sem.conv-check.cong", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.termEntry x1, .nat x2, .semTermTrie x3, .semBinderList x4, .convList x5] → ∃ r, ow = some (.semConvRes r) ∧ semConvCheckCong? x1 x2 x3 x4 x5 = some r
  | "sem.conv-check.cong2", vs, ow => ∀ x1 x2 x3, vs = [.semCongRes x1, .nat x2, .nat x3] → ow = some (.semConvRes (semConvCheckCong2Fn x1 x2 x3))
  | "sem.conv-check-args.m", vs, ow => ∀ x1 x2 x3 x4, vs = [.semTermTrie x1, .semBinderList x2, .convList x3, .semBinderList x4] → ∃ r, ow = some (.semCongRes r) ∧ semConvCheckArgsM? x1 x2 x3 x4 = some r
  | "sem.conv-check-args.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semConvRes x1, .semBinder x2, .convList x3, .semBinderList x4, .semTermTrie x5, .semBinderList x6] → ∃ r, ow = some (.semCongRes r) ∧ semConvCheckArgs1? x1 x2 x3 x4 x5 x6 = some r
  | "sem.conv-check-args.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, vs = [.expr x1, .expr x2, .nat x3, .semTyped x4, .semTyped x5, .semBinder x6, .convList x7, .semBinderList x8, .semTermTrie x9, .semBinderList x10] → ∃ r, ow = some (.semCongRes r) ∧ semConvCheckArgs2? x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 = some r
  | "sem.conv-check-args.3", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.bool x1, .expr x2, .expr x3, .convList x4, .semBinderList x5, .semTermTrie x6, .semBinderList x7] → ∃ r, ow = some (.semCongRes r) ∧ semConvCheckArgs3? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.conv-check-args.4", vs, ow => ∀ x1 x2 x3, vs = [.expr x1, .expr x2, .semCongRes x3] → ow = some (.semCongRes (semConvCheckArgs4Fn x1 x2 x3))
  | "sem.conv-check.unf1", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semInfosRes x1, .termEntry x2, .semTermTrie x3, .semBinderList x4, .nat x5, .natList x6] → ∃ r, ow = some (.semConvRes r) ∧ semConvCheckUnf1? x1 x2 x3 x4 x5 x6 = some r
  | "sem.conv-check.unf2", vs, ow => ∀ x1 x2 x3, vs = [.semConvRes x1, .semTermTrie x2, .semBinderList x3] → ∃ r, ow = some (.semConvRes r) ∧ semConvCheckUnf2? x1 x2 x3 = some r
  | "sem.conv-check.unf3", vs, ow => ∀ x1 x2 x3 x4, vs = [.expr x1, .expr x2, .nat x3, .semTyped x4] → ow = some (.semConvRes (semConvCheckUnf3Fn x1 x2 x3 x4))
  | "sem.conv-check.unf4", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .expr x2, .expr x3, .nat x4] → ow = some (.semConvRes (semConvCheckUnf4Fn x1 x2 x3 x4))
  | "sem.check-claim", vs, ow => ∀ x1 x2 x3, vs = [.expr x1, .optExpr x2, .deps x3] → ow = some (.semRowRes (semCheckClaimFn x1 x2 x3))
  | "sem.check-claim.g", vs, ow => ∀ x1 x2 x3, vs = [.bool x1, .expr x2, .deps x3] → ow = some (.semRowRes (semCheckClaimGFn x1 x2 x3))
  | "sem.row-hyp", vs, ow => ∀ x1 x2 x3, vs = [.exprList x1, .nat x2, .optExpr x3] → ∃ r, ow = some (.semRowRes r) ∧ semRowHyp? x1 x2 x3 = some r
  | "sem.row-hyp.oe", vs, ow => ∀ x1 x2, vs = [.optExpr x1, .optExpr x2] → ow = some (.semRowRes (semRowHypOeFn x1 x2))
  | "sem.row-conv-step", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.expr x1, .expr x2, .expr x3, .deps x4, .optExpr x5] → ow = some (.semRowRes (semRowConvStepFn x1 x2 x3 x4 x5))
  | "sem.row-conv-step.g", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .expr x2, .deps x3, .optExpr x4] → ow = some (.semRowRes (semRowConvStepGFn x1 x2 x3 x4))
  | "sem.row-thm-step", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.table x1, .nat x2, .semArgInfoList x3, .exprList x4, .deps x5, .optExpr x6] → ∃ r, ow = some (.semRowRes r) ∧ semRowThmStep? x1 x2 x3 x4 x5 x6 = some r
  | "sem.row-thm-step.c", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.cell x1, .semArgInfoList x2, .exprList x3, .deps x4, .optExpr x5] → ∃ r, ow = some (.semRowRes r) ∧ semRowThmStepC? x1 x2 x3 x4 x5 = some r
  | "sem.row-thm-step.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.semArgsDepRes x1, .exprList x2, .expr x3, .deps x4, .exprList x5, .deps x6, .optExpr x7] → ∃ r, ow = some (.semRowRes r) ∧ semRowThmStep1? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.row-thm-step.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .exprList x2, .exprList x3, .expr x4, .deps x5, .exprList x6, .deps x7, .optExpr x8] → ∃ r, ow = some (.semRowRes r) ∧ semRowThmStep2? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.match-hyps", vs, ow => ∀ x1 x2 x3, vs = [.exprList x1, .exprList x2, .exprList x3] → ∃ r, ow = some (.boolRes r) ∧ semMatchHyps? x1 x2 x3 = some r
  | "sem.match-hyps.1", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.semExprRes x1, .expr x2, .exprList x3, .exprList x4, .exprList x5] → ∃ r, ow = some (.boolRes r) ∧ semMatchHyps1? x1 x2 x3 x4 x5 = some r
  | "sem.match-hyps.2", vs, ow => ∀ x1 x2 x3 x4, vs = [.bool x1, .exprList x2, .exprList x3, .exprList x4] → ∃ r, ow = some (.boolRes r) ∧ semMatchHyps2? x1 x2 x3 x4 = some r
  | "sem.row-thm-step.3", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.boolRes x1, .exprList x2, .expr x3, .deps x4, .optExpr x5] → ∃ r, ow = some (.semRowRes r) ∧ semRowThmStep3? x1 x2 x3 x4 x5 = some r
  | "sem.row-thm-step.4", vs, ow => ∀ x1 x2 x3, vs = [.semExprRes x1, .deps x2, .optExpr x3] → ow = some (.semRowRes (semRowThmStep4Fn x1 x2 x3))
  | "sem.proof-check", vs, ow => ∀ x1 x2 x3 x4, vs = [.thy x1, .semBinderList x2, .exprList x3, .proofW x4] → ∃ r, ow = some (.semRowRes r) ∧ semProofCheck? x1 x2 x3 x4 = some r
  | "sem.proof-check.m", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.semTermTrie x1, .table x2, .semBinderList x3, .exprList x4, .proofW x5] → ∃ r, ow = some (.semRowRes r) ∧ semProofCheckM? x1 x2 x3 x4 x5 = some r
  | "sem.proof-check.conv1", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semConvRes x1, .semTermTrie x2, .table x3, .semBinderList x4, .exprList x5, .proofW x6] → ∃ r, ow = some (.semRowRes r) ∧ semProofCheckConv1? x1 x2 x3 x4 x5 x6 = some r
  | "sem.proof-check.conv2", vs, ow => ∀ x1 x2 x3, vs = [.expr x1, .expr x2, .semRowRes x3] → ow = some (.semRowRes (semProofCheckConv2Fn x1 x2 x3))
  | "sem.proof-check.thm1", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.semInfosRes x1, .semTermTrie x2, .table x3, .semBinderList x4, .exprList x5, .nat x6, .proofWList x7] → ∃ r, ow = some (.semRowRes r) ∧ semProofCheckThm1? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.proof-check.thm2", vs, ow => ∀ x1 x2 x3 x4, vs = [.semPwsRes x1, .table x2, .nat x3, .semArgInfoList x4] → ∃ r, ow = some (.semRowRes r) ∧ semProofCheckThm2? x1 x2 x3 x4 = some r
  | "sem.proof-check-list.m", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.semTermTrie x1, .table x2, .semBinderList x3, .exprList x4, .proofWList x5] → ∃ r, ow = some (.semPwsRes r) ∧ semProofCheckListM? x1 x2 x3 x4 x5 = some r
  | "sem.proof-check-list.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semRowRes x1, .semTermTrie x2, .table x3, .semBinderList x4, .exprList x5, .proofWList x6] → ∃ r, ow = some (.semPwsRes r) ∧ semProofCheckList1? x1 x2 x3 x4 x5 x6 = some r
  | "sem.proof-check-list.2", vs, ow => ∀ x1 x2 x3, vs = [.expr x1, .deps x2, .semPwsRes x3] → ow = some (.semPwsRes (semProofCheckList2Fn x1 x2 x3))
  | "sem.admit-sort", vs, ow => ∀ x1 x2, vs = [.thy x1, .sortMods x2] → ow = some (.thyRes (semAdmitSortFn x1 x2))
  | "sem.check-term-hdr", vs, ow => ∀ x1 x2 x3 x4, vs = [.table x1, .semBinderList x2, .nat x3, .depSet x4] → ∃ r, ow = some (.boolRes r) ∧ semCheckTermHdr? x1 x2 x3 x4 = some r
  | "sem.check-term-hdr.1", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.boolRes x1, .table x2, .semBinderList x3, .nat x4, .depSet x5] → ∃ r, ow = some (.boolRes r) ∧ semCheckTermHdr1? x1 x2 x3 x4 x5 = some r
  | "sem.check-term-hdr.2", vs, ow => ∀ x1 x2, vs = [.boolRes x1, .bool x2] → ow = some (.boolRes (semCheckTermHdr2Fn x1 x2))
  | "sem.admit-term", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thy x1, .semBinderList x2, .nat x3, .depSet x4, .bool x5] → ∃ r, ow = some (.thyRes r) ∧ semAdmitTerm? x1 x2 x3 x4 x5 = some r
  | "sem.admit-term.g", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.boolRes x1, .thy x2, .semBinderList x3, .nat x4, .depSet x5, .bool x6] → ow = some (.thyRes (semAdmitTermGFn x1 x2 x3 x4 x5 x6))
  | "sem.admit-def", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.thy x1, .semBinderList x2, .nat x3, .depSet x4, .natList x5, .expr x6, .bool x7] → ∃ r, ow = some (.thyRes r) ∧ semAdmitDef? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.admit-def.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.boolRes x1, .thy x2, .semBinderList x3, .nat x4, .depSet x5, .natList x6, .expr x7, .bool x8] → ∃ r, ow = some (.thyRes r) ∧ semAdmitDef1? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.admit-def.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.boolRes x1, .thy x2, .semBinderList x3, .nat x4, .depSet x5, .natList x6, .expr x7, .bool x8] → ∃ r, ow = some (.thyRes r) ∧ semAdmitDef2? x1 x2 x3 x4 x5 x6 x7 x8 = some r
  | "sem.admit-def.3", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, vs = [.semTyped x1, .semTermTrie x2, .semBinderList x3, .thy x4, .semBinderList x5, .nat x6, .depSet x7, .natList x8, .expr x9, .bool x10] → ∃ r, ow = some (.thyRes r) ∧ semAdmitDef3? x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 = some r
  | "sem.admit-def.4", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, vs = [.bool x1, .semTermTrie x2, .semBinderList x3, .thy x4, .semBinderList x5, .nat x6, .depSet x7, .natList x8, .expr x9, .bool x10] → ∃ r, ow = some (.thyRes r) ∧ semAdmitDef4? x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 = some r
  | "sem.admit-def.5", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.semDepRes x1, .thy x2, .semBinderList x3, .nat x4, .depSet x5, .natList x6, .expr x7, .bool x8] → ow = some (.thyRes (semAdmitDef5Fn x1 x2 x3 x4 x5 x6 x7 x8))
  | "sem.admit-def.6", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.bool x1, .thy x2, .semBinderList x3, .nat x4, .depSet x5, .natList x6, .expr x7, .bool x8] → ow = some (.thyRes (semAdmitDef6Fn x1 x2 x3 x4 x5 x6 x7 x8))
  | "sem.admit-axiom", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thy x1, .semBinderList x2, .exprList x3, .expr x4, .bool x5] → ∃ r, ow = some (.thyRes r) ∧ semAdmitAxiom? x1 x2 x3 x4 x5 = some r
  | "sem.admit-axiom.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.boolRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .bool x6] → ∃ r, ow = some (.thyRes r) ∧ semAdmitAxiom1? x1 x2 x3 x4 x5 x6 = some r
  | "sem.admit-axiom.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.boolRes x1, .semTermTrie x2, .thy x3, .semBinderList x4, .exprList x5, .expr x6, .bool x7] → ∃ r, ow = some (.thyRes r) ∧ semAdmitAxiom2? x1 x2 x3 x4 x5 x6 x7 = some r
  | "sem.admit-axiom.3", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.boolRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .bool x6] → ow = some (.thyRes (semAdmitAxiom3Fn x1 x2 x3 x4 x5 x6))
  | "sem.admit-axiom-checked", vs, ow => ∀ x1 x2 x3 x4 x5, vs = [.thy x1, .semBinderList x2, .exprList x3, .expr x4, .bool x5] → ∃ r, ow = some (.thyRes r) ∧ semAdmitAxiomChecked? x1 x2 x3 x4 x5 = some r
  | "sem.admit-axiom-checked.g", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.boolRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .bool x6] → ow = some (.thyRes (semAdmitAxiomCheckedGFn x1 x2 x3 x4 x5 x6))
  | "sem.admit-thm", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.thy x1, .semBinderList x2, .exprList x3, .expr x4, .natList x5, .proofW x6, .bool x7] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm x1 x2 x3 x4 x5 x6 x7 r
  | "sem.admit-thm.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.boolRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .natList x6, .proofW x7, .bool x8] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm1 x1 x2 x3 x4 x5 x6 x7 x8 r
  | "sem.admit-thm.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.boolRes x1, .semTermTrie x2, .thy x3, .semBinderList x4, .exprList x5, .expr x6, .natList x7, .proofW x8, .bool x9] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm2 x1 x2 x3 x4 x5 x6 x7 x8 x9 r
  | "sem.admit-thm.3", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.boolRes x1, .semTermTrie x2, .thy x3, .semBinderList x4, .exprList x5, .expr x6, .natList x7, .proofW x8, .bool x9] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm3 x1 x2 x3 x4 x5 x6 x7 x8 x9 r
  | "sem.admit-thm.4", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.boolRes x1, .semTermTrie x2, .thy x3, .semBinderList x4, .exprList x5, .expr x6, .natList x7, .proofW x8, .bool x9] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm4 x1 x2 x3 x4 x5 x6 x7 x8 x9 r
  | "sem.admit-thm.5", vs, ow => ∀ x1 x2 x3 x4 x5 x6, vs = [.semRowRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .bool x6] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm5 x1 x2 x3 x4 x5 x6 r
  | "sem.admit-thm.6", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7, vs = [.bool x1, .deps x2, .thy x3, .semBinderList x4, .exprList x5, .expr x6, .bool x7] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThm6 x1 x2 x3 x4 x5 x6 x7 r
  | "sem.admit-thm-checked", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.thy x1, .semBinderList x2, .exprList x3, .expr x4, .natList x5, .expr x6, .deps x7, .bool x8] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThmChecked x1 x2 x3 x4 x5 x6 x7 x8 r
  | "sem.admit-thm-checked.1", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9, vs = [.boolRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .natList x6, .expr x7, .deps x8, .bool x9] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThmChecked1 x1 x2 x3 x4 x5 x6 x7 x8 x9 r
  | "sem.admit-thm-checked.2", vs, ow => ∀ x1 x2 x3 x4 x5 x6 x7 x8, vs = [.boolRes x1, .thy x2, .semBinderList x3, .exprList x4, .expr x5, .expr x6, .deps x7, .bool x8] → ∃ r, ow = some (.thyRes r) ∧ SemAdmitThmChecked2 x1 x2 x3 x4 x5 x6 x7 x8 r
  | _, _, _ => False

theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
theorem opt_obind_some {α β : Type} (x : α) (f : α → Option β) : Option.bind (some x) f = f x := rfl
theorem opt_map_some {α β : Type} (x : α) (f : α → β) : Option.map f (some x) = some (f x) := rfl

end Mettapedia.Languages.MM0.RuleModuleSourceDefs
