module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 05 (Rows 366–447: typing, conversion, `TmList`, `pf.ref`, `thm.check`, `prims.nth`, `ds.term/known`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 82 rows in `[366..447]` of
`MegalodonKernel.module`, read directly from `#module_file`, polymorphic over any host relation
`Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice05

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice05aIdxs : List (Fin mgRows.length) :=
  [mgIdx 366, mgIdx 367, mgIdx 368, mgIdx 369,
   mgIdx 370, mgIdx 371, mgIdx 372, mgIdx 373, mgIdx 374, mgIdx 375, mgIdx 376, mgIdx 377, mgIdx 378, mgIdx 379,
   mgIdx 380, mgIdx 381, mgIdx 382, mgIdx 383, mgIdx 384, mgIdx 385, mgIdx 386, mgIdx 387, mgIdx 388, mgIdx 389,
   mgIdx 390, mgIdx 391, mgIdx 392, mgIdx 393, mgIdx 394, mgIdx 395, mgIdx 396, mgIdx 397, mgIdx 398, mgIdx 399,
   mgIdx 400, mgIdx 401, mgIdx 402, mgIdx 403, mgIdx 404, mgIdx 405, mgIdx 406, mgIdx 407, mgIdx 408, mgIdx 409,
   mgIdx 410, mgIdx 411, mgIdx 412, mgIdx 413, mgIdx 414, mgIdx 415, mgIdx 416, mgIdx 417, mgIdx 418, mgIdx 419,
   mgIdx 420, mgIdx 422, mgIdx 423, mgIdx 424]

def slice05_421Idx : List (Fin mgRows.length) := [mgIdx 421]

def slice05bIdxs : List (Fin mgRows.length) :=
  [mgIdx 425, mgIdx 426, mgIdx 427]

def slice05cIdxs : List (Fin mgRows.length) :=
  [mgIdx 428, mgIdx 429,
   mgIdx 430, mgIdx 431, mgIdx 432, mgIdx 433, mgIdx 434, mgIdx 435, mgIdx 436, mgIdx 437]

def slice05dIdxs : List (Fin mgRows.length) :=
  [mgIdx 438, mgIdx 439,
   mgIdx 440, mgIdx 441, mgIdx 442, mgIdx 443, mgIdx 444, mgIdx 445, mgIdx 446, mgIdx 447]

def slice05Idxs : List (Fin mgRows.length) :=
  slice05aIdxs ++ slice05_421Idx ++ slice05bIdxs ++ slice05cIdxs ++ slice05dIdxs

private theorem slice05a_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice05aIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice05aIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asYes?_eq_some, MgVal.asYes?_yes,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asPf?_eq_some, MgVal.asPf?_pf,
    MgVal.asTpList?_eq_some, MgVal.asTpList?_tpList,
    MgVal.asTmList?_eq_some, MgVal.asTmList?_tmList,
    MgVal.asCtx?_eq_some, MgVal.asCtx?_ctx,
    MgVal.asPrimEntry?_eq_some, MgVal.asPrimEntry?_primEntry,
    MgVal.asPrims?_eq_some, MgVal.asPrims?_prims,
    MgVal.asThy?_eq_some, MgVal.asThy?_thy,
    MgVal.asTermEntry?_eq_some, MgVal.asTermEntry?_termEntry,
    MgVal.asKnownEntry?_eq_some, MgVal.asKnownEntry?_knownEntry,
    tmClosed_iff, boolAnd_ofBool_iff, t_eq_ofBool_iff,
    tmsClosedFn, tmsProtFn, pfProt, ctxSafeFn, ofBool,
    PfCheckRefThy, ThmCheckThy
  ]

private theorem slice05b_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice05bIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice05bIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asNames?_eq_some, MgVal.asNames?_names,
    MgVal.asPrimEntry?_eq_some, MgVal.asPrimEntry?_primEntry,
    MgVal.asPrims?_eq_some, MgVal.asPrims?_prims,
    MgVal.asDecls?_eq_some, MgVal.asDecls?_decls,
    MgVal.asSels?_eq_some, MgVal.asSels?_sels,
    MgVal.asThy?_eq_some, MgVal.asThy?_thy,
    MgVal.asTermEntry?_eq_some, MgVal.asTermEntry?_termEntry,
    MgVal.asKnownEntry?_eq_some, MgVal.asKnownEntry?_knownEntry,
    primsNth_iff, dsTerm_iff, thyPrimFn, thyTermFn, thyKnownFn
  ]

private theorem slice05c_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice05cIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice05cIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asDecl?_eq_some, MgVal.asDecl?_decl,
    MgVal.asDecls?_eq_some, MgVal.asDecls?_decls,
    MgVal.asTermEntry?_eq_some, MgVal.asTermEntry?_termEntry
  ]

private theorem nameEq_f_eq_false {a b : Name} : NameEq a b .f ↔ (a = b) = False := by
  rw [nameEq_f_iff]
  exact ⟨fun h => eq_false h, fun h he => h ▸ he⟩

private theorem slice05d_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice05dIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice05dIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asDecl?_eq_some, MgVal.asDecl?_decl,
    MgVal.asDecls?_eq_some, MgVal.asDecls?_decls,
    MgVal.asKnownEntry?_eq_some, MgVal.asKnownEntry?_knownEntry,
    nameEq_t_iff, nameEq_f_eq_false, dsKnownFn, ite_true, ite_false
  ]

private theorem mgRule_421_eq : mgRule (mgIdx 421) =
    { lhs := mkApp "thm.check" [.var 0, .var 1, .var 2]
      premises :=
        [.call (mkApp "tm.prot" [.var 1]) (mkApp "bool.t" []),
         .call (mkApp "pf.prot" [.var 2]) (mkApp "bool.t" []),
         .call (mkApp "tm.isprop" [.var 0, mkApp "nat.z" [], mkApp "tps.nil" [], .var 1])
           (mkApp "yes" []),
         .call (mkApp "tm.norm" [.var 0, .var 1]) (.var 3),
         .call (mkApp "pf.ref"
           [.var 0, mkApp "ctx" [mkApp "nat.z" [], mkApp "tps.nil" [], mkApp "tms.nil" []], .var 2])
           (.var 3)]
      rhs := mkApp "yes" [] } := rfl

private theorem slice05_421_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    RowSound mgEvalCon MgHeadSound Rel (mgRule (mgIdx 421)) := by
  rw [mgRule_421_eq]
  intro θ hcalls _
  rw [applyTerm_mkApp, callSound_mkApp_iff]
  intro vs hseq t p e hvs
  subst hvs
  simp only [List.map, sequenceOption_cons_eq_some, sequenceOption_nil, Option.some.injEq] at hseq
  rcases hseq with ⟨_, _, ht, ⟨_, _, hp, ⟨_, _, he, hnil, rfl⟩, rfl⟩, hlist⟩
  cases hnil
  cases hlist
  have hc0 := hcalls (mkApp "tm.prot" [.var 1]) (mkApp "bool.t" []) (by simp)
  rw [applyTerm_mkApp, callSound_mkApp_iff] at hc0
  have hprotP : tmProt p = true := by
    have h0 := hc0 [.tm p]
      (by simp only [List.map, hp, sequenceOption_cons_some, sequenceOption_nil]; rfl) p rfl
    have hbt : evalTerm mgEvalCon (θ.applyTerm (mkApp "bool.t" [])) = some (.bool .t) := by
      simp only [applyTerm_mkApp, List.map, evalTerm_mkApp, sequenceOption_nil]; rfl
    rw [hbt, Option.some.injEq, MgVal.bool.injEq] at h0
    exact t_eq_ofBool_iff.mp h0
  have hc1 := hcalls (mkApp "pf.prot" [.var 2]) (mkApp "bool.t" []) (by simp)
  rw [applyTerm_mkApp, callSound_mkApp_iff] at hc1
  have hprotE : pfProt e = true := by
    have h1 := hc1 [.pf e]
      (by simp only [List.map, he, sequenceOption_cons_some, sequenceOption_nil]; rfl) e rfl
    have hbt : evalTerm mgEvalCon (θ.applyTerm (mkApp "bool.t" [])) = some (.bool .t) := by
      simp only [applyTerm_mkApp, List.map, evalTerm_mkApp, sequenceOption_nil]; rfl
    rw [hbt, Option.some.injEq, MgVal.bool.injEq] at h1
    exact t_eq_ofBool_iff.mp h1
  have hc2 := hcalls
    (mkApp "tm.isprop" [.var 0, mkApp "nat.z" [], mkApp "tps.nil" [], .var 1])
    (mkApp "yes" []) (by simp)
  rw [applyTerm_mkApp, callSound_mkApp_iff] at hc2
  have hpropP : TmIsPropThy t .z .nil p := by
    have hz : evalTerm mgEvalCon (θ.applyTerm (mkApp "nat.z" [])) = some (.nat .z) := by
      simp only [applyTerm_mkApp, List.map, evalTerm_mkApp, sequenceOption_nil]; rfl
    have htps : evalTerm mgEvalCon (θ.applyTerm (mkApp "tps.nil" [])) = some (.tpList .nil) := by
      simp only [applyTerm_mkApp, List.map, evalTerm_mkApp, sequenceOption_nil]; rfl
    exact (hc2 [.thy t, .nat .z, .tpList .nil, .tm p]
      (by simp only [List.map, ht, hz, htps, hp, sequenceOption_cons_some, sequenceOption_nil]; rfl)
      t .z .nil p rfl).2
  have hc3 := hcalls (mkApp "tm.norm" [.var 0, .var 1]) (.var 3) (by simp)
  rw [applyTerm_mkApp, callSound_mkApp_iff] at hc3
  obtain ⟨q, hq, hnorm⟩ := hc3 [.thy t, .tm p]
    (by simp only [List.map, ht, hp, sequenceOption_cons_some, sequenceOption_nil]; rfl) t p rfl
  have hc4 := hcalls
    (mkApp "pf.ref"
      [.var 0, mkApp "ctx" [mkApp "nat.z" [], mkApp "tps.nil" [], mkApp "tms.nil" []], .var 2])
    (.var 3) (by simp)
  rw [applyTerm_mkApp, callSound_mkApp_iff] at hc4
  have hctx : evalTerm mgEvalCon
      (θ.applyTerm (mkApp "ctx" [mkApp "nat.z" [], mkApp "tps.nil" [], mkApp "tms.nil" []])) =
      some (.ctx (.ctx .z .nil .nil)) := by
    simp only [applyTerm_mkApp, List.map, evalTerm_mkApp, sequenceOption_nil]; rfl
  obtain ⟨q', hq', href⟩ := hc4 [.thy t, .ctx (.ctx .z .nil .nil), .pf e]
    (by simp only [List.map, ht, hctx, he, sequenceOption_cons_some, sequenceOption_nil]; rfl)
    t (.ctx .z .nil .nil) e rfl
  rw [hq, Option.some.injEq, MgVal.tm.injEq] at hq'
  subst hq'
  refine ⟨?_, hprotP, hprotE, hpropP, q, hnorm, href⟩
  simp only [applyTerm_mkApp, List.map, evalTerm_mkApp, sequenceOption_nil]; rfl

theorem slice05_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice05Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  intro i hi
  simp only [slice05Idxs, slice05_421Idx, List.mem_append, List.mem_singleton] at hi
  rcases hi with (((h | rfl) | h) | h) | h
  · exact slice05a_rows_sound i h
  · exact slice05_421_sound
  · exact slice05b_rows_sound i h
  · exact slice05c_rows_sound i h
  · exact slice05d_rows_sound i h

#print axioms slice05_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice05
