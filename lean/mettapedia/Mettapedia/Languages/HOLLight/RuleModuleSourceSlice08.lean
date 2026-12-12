module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 08 (Rows 569–655: Tries, Tables, Validation, Operand Getters/Putters)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 87 rows in `[569..655]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice08

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice08Idxs : List (Fin hlRows.length) :=
  [hlIdx 569, hlIdx 570, hlIdx 571, hlIdx 572, hlIdx 573, hlIdx 574, hlIdx 575, hlIdx 576, hlIdx 577, hlIdx 578,
   hlIdx 579, hlIdx 580, hlIdx 581, hlIdx 582, hlIdx 583, hlIdx 584, hlIdx 585, hlIdx 586, hlIdx 587, hlIdx 588,
   hlIdx 589, hlIdx 590, hlIdx 591, hlIdx 592, hlIdx 593, hlIdx 594, hlIdx 595, hlIdx 596, hlIdx 597, hlIdx 598,
   hlIdx 599, hlIdx 600, hlIdx 601, hlIdx 602, hlIdx 603, hlIdx 604, hlIdx 605, hlIdx 606, hlIdx 607, hlIdx 608,
   hlIdx 609, hlIdx 610, hlIdx 611, hlIdx 612, hlIdx 613, hlIdx 614, hlIdx 615, hlIdx 616, hlIdx 617, hlIdx 618,
   hlIdx 619, hlIdx 620, hlIdx 621, hlIdx 622, hlIdx 623, hlIdx 624, hlIdx 625, hlIdx 626, hlIdx 627, hlIdx 628,
   hlIdx 629, hlIdx 630, hlIdx 631, hlIdx 632, hlIdx 633, hlIdx 634, hlIdx 635, hlIdx 636, hlIdx 637, hlIdx 638,
   hlIdx 639, hlIdx 640, hlIdx 641, hlIdx 642, hlIdx 643, hlIdx 644, hlIdx 645, hlIdx 646, hlIdx 647, hlIdx 648,
   hlIdx 649, hlIdx 650, hlIdx 651, hlIdx 652, hlIdx 653, hlIdx 654, hlIdx 655]

theorem slice08_rows_sound :
    ∀ i ∈ slice08Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice08Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asIds?_eq_some, HLVal.asIds?_ids,
    HLVal.asIdPairs?_eq_some, HLVal.asIdPairs?_idPairs,
    HLVal.asTy?_eq_some, HLVal.asTy?_ty,
    HLVal.asTys?_eq_some, HLVal.asTys?_tys,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    HLVal.asThm?_eq_some, HLVal.asThm?_thm,
    HLVal.asThms?_eq_some, HLVal.asThms?_thms,
    HLVal.asTyPairs?_eq_some, HLVal.asTyPairs?_tyPairs,
    HLVal.asTmPairs?_eq_some, HLVal.asTmPairs?_tmPairs,
    HLVal.asThy?_eq_some, HLVal.asThy?_thy,
    HLVal.asReason?_eq_some, HLVal.asReason?_reason,
    HLVal.asPolicy?_eq_some, HLVal.asPolicy?_policy,
    HLVal.asMode?_eq_some, HLVal.asMode?_mode,
    HLVal.asStd?_eq_some, HLVal.asStd?_std,
    HLVal.asObj?_eq_some, HLVal.asObj?_obj,
    HLVal.asCell?_eq_some, HLVal.asCell?_cell,
    HLVal.asTrie?_eq_some, HLVal.asTrie?_trie,
    HLVal.asTable?_eq_some, HLVal.asTable?_table,
    HLVal.asTables?_eq_some, HLVal.asTables?_tables,
    HLVal.asLabels?_eq_some, HLVal.asLabels?_labels,
    HLVal.asBook?_eq_some, HLVal.asBook?_book,
    HLVal.asKern?_eq_some, HLVal.asKern?_kern,
    HLVal.asReplay?_eq_some, HLVal.asReplay?_replay,
    HLVal.asRecord?_eq_some, HLVal.asRecord?_record,
    HLVal.asValidity?_eq_some, HLVal.asValidity?_validity,
    trieGet, trieSet, tableGet, tablePut, tableSet, emptyTable, initialReplay,
    vSeq, vName_eq_k, vName, vNameK, vUse_eq_k, vUse, vUseK,
    vDrop_eq_k, vDrop, vDropK, vUses, vPairs, validate,
    getName?, getType?, getTerm?, getThmObj?_eq_some_thm, getThm?,
    getTypes?, getTerms?, getTyPairs?, getTmPairs?,
    putType, putTerm, putThm
  ]

#print axioms slice08_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice08
