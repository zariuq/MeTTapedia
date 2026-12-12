module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 10 (Rows 735–791: `rec-out`, `step`, `run`, `finish`, `check`)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 57 rows in `[735..791]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice10

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice10Idxs : List (Fin hlRows.length) :=
  [hlIdx 735, hlIdx 736, hlIdx 737, hlIdx 738, hlIdx 739, hlIdx 740, hlIdx 741, hlIdx 742, hlIdx 743, hlIdx 744,
   hlIdx 745, hlIdx 746, hlIdx 747, hlIdx 748, hlIdx 749, hlIdx 750, hlIdx 751, hlIdx 752, hlIdx 753, hlIdx 754,
   hlIdx 755, hlIdx 756, hlIdx 757, hlIdx 758, hlIdx 759, hlIdx 760, hlIdx 761, hlIdx 762, hlIdx 763, hlIdx 764,
   hlIdx 765, hlIdx 766, hlIdx 767, hlIdx 768, hlIdx 769, hlIdx 770, hlIdx 771, hlIdx 772, hlIdx 773, hlIdx 774,
   hlIdx 775, hlIdx 776, hlIdx 777, hlIdx 778, hlIdx 779, hlIdx 780, hlIdx 781, hlIdx 782, hlIdx 783, hlIdx 784,
   hlIdx 785, hlIdx 786, hlIdx 787, hlIdx 788, hlIdx 789, hlIdx 790, hlIdx 791]

theorem slice10_rows_sound :
    ∀ i ∈ slice10Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice10Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asIds?_eq_some, HLVal.asIds?_ids,
    HLVal.asIdPairs?_eq_some, HLVal.asIdPairs?_idPairs,
    HLVal.asThm?_eq_some, HLVal.asThm?_thm,
    HLVal.asThms?_eq_some, HLVal.asThms?_thms,
    HLVal.asReason?_eq_some, HLVal.asReason?_reason,
    HLVal.asStatus?_eq_some, HLVal.asStatus?_status,
    HLVal.asPolicy?_eq_some, HLVal.asPolicy?_policy,
    HLVal.asMode?_eq_some, HLVal.asMode?_mode,
    HLVal.asTables?_eq_some, HLVal.asTables?_tables,
    HLVal.asLabels?_eq_some, HLVal.asLabels?_labels,
    HLVal.asBook?_eq_some, HLVal.asBook?_book,
    HLVal.asKern?_eq_some, HLVal.asKern?_kern,
    HLVal.asReplay?_eq_some, HLVal.asReplay?_replay,
    HLVal.asRecord?_eq_some, HLVal.asRecord?_record,
    HLVal.asRecords?_eq_some, HLVal.asRecords?_records,
    HLVal.asHeader?_eq_some, HLVal.asHeader?_header,
    HLVal.asTerminal?_eq_some, HLVal.asTerminal?_terminal,
    HLVal.asDecoded?_eq_some, HLVal.asDecoded?_decoded,
    HLVal.asVerdict?_eq_some, HLVal.asVerdict?_verdict,
    HLVal.asStep?_eq_some, HLVal.asStep?_step,
    HLVal.asValidity?_eq_some, HLVal.asValidity?_validity,
    HLVal.asExec?_eq_some, HLVal.asExec?_exec,
    HLVal.asOut?_eq_some, HLVal.asOut?_out,
    recOut, finish_eq_k, finish, finishK, thmsRev
  ]

#print axioms slice10_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice10
