module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 09 (Rows 711–772: `conv.neu.diff/pick`, `conv.sp`, `whnf.head`, `pf.lazy`, `thm.check.lazy`, indexed `thy.*`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 62 rows in `[711..772]` of
`MegalodonKernel.module`, including row #765 (`ADMIT-DEF-REALIZE-IDX` with `"identity"` query and
`tm.reaches.tt` reachability guard) and row #768 (`FILL-HOLE-IDX`), polymorphic over any host
relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice09

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice09Idxs : List (Fin mgRows.length) :=
  [mgIdx 711, mgIdx 712, mgIdx 713, mgIdx 714, mgIdx 715, mgIdx 716, mgIdx 717, mgIdx 718, mgIdx 719,
   mgIdx 720, mgIdx 721, mgIdx 722, mgIdx 723, mgIdx 724, mgIdx 725, mgIdx 726, mgIdx 727, mgIdx 728, mgIdx 729,
   mgIdx 730, mgIdx 731, mgIdx 732, mgIdx 733, mgIdx 734, mgIdx 735, mgIdx 736, mgIdx 737, mgIdx 738, mgIdx 739,
   mgIdx 740, mgIdx 741, mgIdx 742, mgIdx 743, mgIdx 744, mgIdx 745, mgIdx 746, mgIdx 747, mgIdx 748, mgIdx 749,
   mgIdx 750, mgIdx 751, mgIdx 752, mgIdx 753, mgIdx 754, mgIdx 755, mgIdx 756, mgIdx 757, mgIdx 758, mgIdx 759,
   mgIdx 760, mgIdx 761, mgIdx 762, mgIdx 763, mgIdx 764, mgIdx 765, mgIdx 766, mgIdx 767, mgIdx 768, mgIdx 769,
   mgIdx 770, mgIdx 771, mgIdx 772]

theorem slice09_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice09Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice09Idxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asCmp?_eq_some, MgVal.asCmp?_cmp,
    MgVal.asYes?_eq_some, MgVal.asYes?_yes,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asNames?_eq_some, MgVal.asNames?_names,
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
    MgVal.asSelEntry?_eq_some, MgVal.asSelEntry?_selEntry,
    MgVal.asKnownAuth?_eq_some, MgVal.asKnownAuth?_knownAuth,
    MgVal.asNameSet?_eq_some, MgVal.asNameSet?_nameSet,
    MgVal.asDeps?_eq_some, MgVal.asDeps?_deps,
    MgVal.asKnownMeta?_eq_some, MgVal.asKnownMeta?_knownMeta,
    MgVal.asTermTrie?_eq_some, MgVal.asTermTrie?_termTrie,
    MgVal.asKnownTrie?_eq_some, MgVal.asKnownTrie?_knownTrie,
    MgVal.asSelTrie?_eq_some, MgVal.asSelTrie?_selTrie,
    MgVal.asTermEnv?_eq_some, MgVal.asTermEnv?_termEnv,
    MgVal.asTermRanked?_eq_some, MgVal.asTermRanked?_termRanked,
    MgVal.asSpArg?_eq_some, MgVal.asSpArg?_spArg,
    MgVal.asSpine?_eq_some, MgVal.asSpine?_spine,
    MgVal.asWhnf?_eq_some, MgVal.asWhnf?_whnf,
    MgVal.asWhClass?_eq_some, MgVal.asWhClass?_whClass,
    t_eq_ofBool_iff, f_eq_ofBool_iff,
    primsNth_iff, ttGet_iff, boolOr_ofBool_iff, boolNot_ofBool_iff,
    thyPrimFn, thyTermFn, thyKnownFn, thyFreshTermFn, thyFreshKnownFn,
    teHasFn, keHasFn, ofBool
  ]

#print axioms slice09_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice09
