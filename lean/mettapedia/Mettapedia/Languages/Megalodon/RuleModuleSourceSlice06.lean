module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 06 (Rows 448–532: list freshness/admission incl. `ADMIT-DEF-REALIZE`, tries `tt`/`kt`, `NameSet`, `deps.union`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 85 rows in `[448..532]` of
`MegalodonKernel.module`, including row #478 (`ADMIT-DEF-REALIZE`, which contains the `"identity"`
relation query and the unindexed reachability guard `tm.reaches.ds`), polymorphic over any host
relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice06

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard
open Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice06aIdxs : List (Fin mgRows.length) :=
  [mgIdx 448, mgIdx 449,
   mgIdx 450, mgIdx 451, mgIdx 452, mgIdx 453, mgIdx 454, mgIdx 455, mgIdx 456, mgIdx 457, mgIdx 458, mgIdx 459,
   mgIdx 460, mgIdx 461, mgIdx 462, mgIdx 463]

def slice06bIdxs : List (Fin mgRows.length) :=
  [mgIdx 464, mgIdx 465, mgIdx 466, mgIdx 467, mgIdx 468, mgIdx 469,
   mgIdx 470, mgIdx 471, mgIdx 472, mgIdx 473, mgIdx 474, mgIdx 475, mgIdx 476, mgIdx 477, mgIdx 478, mgIdx 479,
   mgIdx 480, mgIdx 481, mgIdx 482, mgIdx 483, mgIdx 484, mgIdx 485, mgIdx 486, mgIdx 487, mgIdx 488, mgIdx 489,
   mgIdx 490, mgIdx 491, mgIdx 492, mgIdx 493, mgIdx 494, mgIdx 495, mgIdx 496, mgIdx 497, mgIdx 498, mgIdx 499,
   mgIdx 500, mgIdx 501, mgIdx 502, mgIdx 503, mgIdx 504, mgIdx 505, mgIdx 506, mgIdx 507, mgIdx 508, mgIdx 509,
   mgIdx 510, mgIdx 511, mgIdx 512, mgIdx 513, mgIdx 514, mgIdx 515, mgIdx 516, mgIdx 517, mgIdx 518, mgIdx 519,
   mgIdx 520, mgIdx 521, mgIdx 522, mgIdx 523, mgIdx 524, mgIdx 525, mgIdx 526, mgIdx 527, mgIdx 528, mgIdx 529,
   mgIdx 530, mgIdx 531]

def slice06cIdxs : List (Fin mgRows.length) :=
  [mgIdx 532]

def slice06Idxs : List (Fin mgRows.length) :=
  slice06aIdxs ++ slice06bIdxs ++ slice06cIdxs

private theorem slice06a_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice06aIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice06aIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asNames?_eq_some, MgVal.asNames?_names,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asPrims?_eq_some, MgVal.asPrims?_prims,
    MgVal.asDecl?_eq_some, MgVal.asDecl?_decl,
    MgVal.asDecls?_eq_some, MgVal.asDecls?_decls,
    MgVal.asSels?_eq_some, MgVal.asSels?_sels,
    MgVal.asThy?_eq_some, MgVal.asThy?_thy,
    nameEq_ofBool_iff, boolOr_ofBool_iff, boolNot_ofBool_iff,
    dsHasTermFn, dsHasKnownFn, thyFreshTermFn, thyFreshKnownFn, ofBool
  ]

private theorem nameEq_f_eq_false {a b : Name} : NameEq a b .f ↔ (a = b) = False := by
  rw [nameEq_f_iff]
  exact ⟨fun h => eq_false h, fun h he => h ▸ he⟩

private theorem slice06b_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice06bIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice06bIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asYes?_eq_some, MgVal.asYes?_yes,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asNames?_eq_some, MgVal.asNames?_names,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asPf?_eq_some, MgVal.asPf?_pf,
    MgVal.asTpList?_eq_some, MgVal.asTpList?_tpList,
    MgVal.asPrims?_eq_some, MgVal.asPrims?_prims,
    MgVal.asDecl?_eq_some, MgVal.asDecl?_decl,
    MgVal.asDecls?_eq_some, MgVal.asDecls?_decls,
    MgVal.asSel?_eq_some, MgVal.asSel?_sel,
    MgVal.asSels?_eq_some, MgVal.asSels?_sels,
    MgVal.asThy?_eq_some, MgVal.asThy?_thy,
    MgVal.asTermEntry?_eq_some, MgVal.asTermEntry?_termEntry,
    MgVal.asKnownEntry?_eq_some, MgVal.asKnownEntry?_knownEntry,
    MgVal.asSelEntry?_eq_some, MgVal.asSelEntry?_selEntry,
    MgVal.asKnownAuth?_eq_some, MgVal.asKnownAuth?_knownAuth,
    MgVal.asNameSet?_eq_some, MgVal.asNameSet?_nameSet,
    MgVal.asDeps?_eq_some, MgVal.asDeps?_deps,
    MgVal.asKnownMeta?_eq_some, MgVal.asKnownMeta?_knownMeta,
    MgVal.asTermTrie?_eq_some, MgVal.asTermTrie?_termTrie,
    MgVal.asKnownTrie?_eq_some, MgVal.asKnownTrie?_knownTrie,
    MgVal.asTermRanked?_eq_some, MgVal.asTermRanked?_termRanked,
    nameEq_t_iff, nameEq_f_eq_false, t_eq_ofBool_iff, f_eq_ofBool_iff,
    ite_true, ite_false, ssParamFn, ssKnownFn,
    ttPutFn, ktGetEntryFn, ktEntryMetaFn, ktGetMetaFn, ktPutMetaFn, depsEmpty
  ]

private theorem slice06c_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice06cIdxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice06cIdxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNameSet?_eq_some, MgVal.asNameSet?_nameSet,
    MgVal.asDeps?_eq_some, MgVal.asDeps?_deps,
    mgUnion_iff, depsUnionFn
  ]

theorem slice06_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice06Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  intro i hi
  simp only [slice06Idxs, List.mem_append] at hi
  rcases hi with (h | h) | h
  · exact slice06a_rows_sound i h
  · exact slice06b_rows_sound i h
  · exact slice06c_rows_sound i h

#print axioms slice06_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice06
