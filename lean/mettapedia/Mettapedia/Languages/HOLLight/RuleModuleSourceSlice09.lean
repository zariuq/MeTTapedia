module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 09 (Rows 656–734: Record Execution, Expectations, Commit)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 79 rows in `[656..734]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice09

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice09aIdxs : List (Fin hlRows.length) :=
  [hlIdx 656, hlIdx 657, hlIdx 658, hlIdx 659, hlIdx 660, hlIdx 661, hlIdx 662, hlIdx 663, hlIdx 664, hlIdx 665,
   hlIdx 666, hlIdx 667, hlIdx 668, hlIdx 669, hlIdx 670, hlIdx 671, hlIdx 672, hlIdx 673, hlIdx 674, hlIdx 675,
   hlIdx 676, hlIdx 677, hlIdx 678, hlIdx 679, hlIdx 680, hlIdx 681, hlIdx 682, hlIdx 683, hlIdx 684, hlIdx 685,
   hlIdx 686, hlIdx 687, hlIdx 688, hlIdx 689, hlIdx 690, hlIdx 691, hlIdx 692, hlIdx 693, hlIdx 694, hlIdx 695]

def slice09bIdxs : List (Fin hlRows.length) :=
  [hlIdx 696, hlIdx 697, hlIdx 698, hlIdx 699, hlIdx 700, hlIdx 701, hlIdx 702, hlIdx 703, hlIdx 704, hlIdx 705,
   hlIdx 706, hlIdx 707, hlIdx 708, hlIdx 709, hlIdx 710, hlIdx 711, hlIdx 712, hlIdx 713, hlIdx 714, hlIdx 715,
   hlIdx 716, hlIdx 717, hlIdx 718, hlIdx 719, hlIdx 720, hlIdx 721, hlIdx 722, hlIdx 723, hlIdx 724, hlIdx 725,
   hlIdx 726, hlIdx 727, hlIdx 728, hlIdx 729, hlIdx 730, hlIdx 731, hlIdx 732, hlIdx 733, hlIdx 734]

def slice09Idxs : List (Fin hlRows.length) := slice09aIdxs ++ slice09bIdxs

private theorem expectAxiomsK_cmpNat_eq (d hs : Ids) :
    expectAxiomsK (cmpNat (idsCount d) (idsCount hs)) d hs = expectAxioms d hs :=
  (expectAxioms_eq_k d hs).symm

private theorem slice09a_rows_sound :
    ∀ i ∈ slice09aIdxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice09aIdxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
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
    HLVal.asKR?_eq_some, HLVal.asKR?_kr,
    HLVal.asTR?_eq_some, HLVal.asTR?_tr,
    HLVal.asYR?_eq_some, HLVal.asYR?_yr,
    HLVal.asThy?_eq_some, HLVal.asThy?_thy,
    HLVal.asThyR?_eq_some, HLVal.asThyR?_thyR,
    HLVal.asThyThmR?_eq_some, HLVal.asThyThmR?_thyThmR,
    HLVal.asReason?_eq_some, HLVal.asReason?_reason,
    HLVal.asStatus?_eq_some, HLVal.asStatus?_status,
    HLVal.asPolicy?_eq_some, HLVal.asPolicy?_policy,
    HLVal.asMode?_eq_some, HLVal.asMode?_mode,
    HLVal.asStd?_eq_some, HLVal.asStd?_std,
    HLVal.asObj?_eq_some, HLVal.asObj?_obj,
    HLVal.asCell?_eq_some, HLVal.asCell?_cell,
    HLVal.asTable?_eq_some, HLVal.asTable?_table,
    HLVal.asTables?_eq_some, HLVal.asTables?_tables,
    HLVal.asBook?_eq_some, HLVal.asBook?_book,
    HLVal.asKern?_eq_some, HLVal.asKern?_kern,
    HLVal.asReplay?_eq_some, HLVal.asReplay?_replay,
    HLVal.asRecord?_eq_some, HLVal.asRecord?_record,
    HLVal.asExec?_eq_some, HLVal.asExec?_exec,
    execTy, execTm, execKr, getThmObj?_eq_some_thm
  ]

private theorem slice09b_rows_sound :
    ∀ i ∈ slice09bIdxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice09bIdxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asIds?_eq_some, HLVal.asIds?_ids,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    HLVal.asThm?_eq_some, HLVal.asThm?_thm,
    HLVal.asThms?_eq_some, HLVal.asThms?_thms,
    HLVal.asThy?_eq_some, HLVal.asThy?_thy,
    HLVal.asThyThmR?_eq_some, HLVal.asThyThmR?_thyThmR,
    HLVal.asTydefR?_eq_some, HLVal.asTydefR?_tydefR,
    HLVal.asReason?_eq_some, HLVal.asReason?_reason,
    HLVal.asStatus?_eq_some, HLVal.asStatus?_status,
    HLVal.asPolicy?_eq_some, HLVal.asPolicy?_policy,
    HLVal.asMode?_eq_some, HLVal.asMode?_mode,
    HLVal.asStd?_eq_some, HLVal.asStd?_std,
    HLVal.asObj?_eq_some, HLVal.asObj?_obj,
    HLVal.asCell?_eq_some, HLVal.asCell?_cell,
    HLVal.asTable?_eq_some, HLVal.asTable?_table,
    HLVal.asTables?_eq_some, HLVal.asTables?_tables,
    HLVal.asLabels?_eq_some, HLVal.asLabels?_labels,
    HLVal.asBook?_eq_some, HLVal.asBook?_book,
    HLVal.asKern?_eq_some, HLVal.asKern?_kern,
    HLVal.asReplay?_eq_some, HLVal.asReplay?_replay,
    HLVal.asRecord?_eq_some, HLVal.asRecord?_record,
    HLVal.asExec?_eq_some, HLVal.asExec?_exec,
    HLVal.asOut?_eq_some, HLVal.asOut?_out,
    execCheck, getThmObj?_eq_some_thm,
    expectAlpha_of_namedOrder, expectAlpha, expectAlphaK,
    expectAxiomsK_cmpNat_eq, expectAxiomsK,
    commitOk, commitFailed, putFailed
  ]

theorem slice09_rows_sound :
    ∀ i ∈ slice09Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  intro i hi
  simp only [slice09Idxs, List.mem_append] at hi
  rcases hi with ha | hb
  · exact slice09a_rows_sound i ha
  · exact slice09b_rows_sound i hb

#print axioms slice09_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice09
