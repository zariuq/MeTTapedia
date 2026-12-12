module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 07 (Rows 533–628: `pf.deps`, `ns/deps/km.resolve`, `st.*`, `te/ke.has`, env delta/infer, spines, `whnf.peel`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 96 rows in `[533..628]` of
`MegalodonKernel.module`, read directly from `#module_file`, polymorphic over any host relation
`Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice07

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice07Idxs : List (Fin mgRows.length) :=
  [mgIdx 533, mgIdx 534, mgIdx 535, mgIdx 536, mgIdx 537, mgIdx 538, mgIdx 539,
   mgIdx 540, mgIdx 541, mgIdx 542, mgIdx 543, mgIdx 544, mgIdx 545, mgIdx 546, mgIdx 547, mgIdx 548, mgIdx 549,
   mgIdx 550, mgIdx 551, mgIdx 552, mgIdx 553, mgIdx 554, mgIdx 555, mgIdx 556, mgIdx 557, mgIdx 558, mgIdx 559,
   mgIdx 560, mgIdx 561, mgIdx 562, mgIdx 563, mgIdx 564, mgIdx 565, mgIdx 566, mgIdx 567, mgIdx 568, mgIdx 569,
   mgIdx 570, mgIdx 571, mgIdx 572, mgIdx 573, mgIdx 574, mgIdx 575, mgIdx 576, mgIdx 577, mgIdx 578, mgIdx 579,
   mgIdx 580, mgIdx 581, mgIdx 582, mgIdx 583, mgIdx 584, mgIdx 585, mgIdx 586, mgIdx 587, mgIdx 588, mgIdx 589,
   mgIdx 590, mgIdx 591, mgIdx 592, mgIdx 593, mgIdx 594, mgIdx 595, mgIdx 596, mgIdx 597, mgIdx 598, mgIdx 599,
   mgIdx 600, mgIdx 601, mgIdx 602, mgIdx 603, mgIdx 604, mgIdx 605, mgIdx 606, mgIdx 607, mgIdx 608, mgIdx 609,
   mgIdx 610, mgIdx 611, mgIdx 612, mgIdx 613, mgIdx 614, mgIdx 615, mgIdx 616, mgIdx 617, mgIdx 618, mgIdx 619,
   mgIdx 620, mgIdx 621, mgIdx 622, mgIdx 623, mgIdx 624, mgIdx 625, mgIdx 626, mgIdx 627, mgIdx 628]

theorem slice07_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice07Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice07Idxs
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
    MgVal.asPrimEntry?_eq_some, MgVal.asPrimEntry?_primEntry,
    MgVal.asPrims?_eq_some, MgVal.asPrims?_prims,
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
    MgVal.asSpArg?_eq_some, MgVal.asSpArg?_spArg,
    MgVal.asSpine?_eq_some, MgVal.asSpine?_spine,
    MgVal.asWhnf?_eq_some, MgVal.asWhnf?_whnf,
    depsEmpty, mgUnion_iff, stGetFn, stPutFn, teHasFn, keHasFn, ofBool
  ]

#print axioms slice07_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice07
