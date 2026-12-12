module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 01 (Rows 0–72: Data, Strings, Numerals, ID Sets)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 73 rows in `[0..72]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice01

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice01Idxs : List (Fin hlRows.length) :=
  [hlIdx 0, hlIdx 1, hlIdx 2, hlIdx 3, hlIdx 4, hlIdx 5, hlIdx 6, hlIdx 7, hlIdx 8, hlIdx 9,
   hlIdx 10, hlIdx 11, hlIdx 12, hlIdx 13, hlIdx 14, hlIdx 15, hlIdx 16, hlIdx 17, hlIdx 18, hlIdx 19,
   hlIdx 20, hlIdx 21, hlIdx 22, hlIdx 23, hlIdx 24, hlIdx 25, hlIdx 26, hlIdx 27, hlIdx 28, hlIdx 29,
   hlIdx 30, hlIdx 31, hlIdx 32, hlIdx 33, hlIdx 34, hlIdx 35, hlIdx 36, hlIdx 37, hlIdx 38, hlIdx 39,
   hlIdx 40, hlIdx 41, hlIdx 42, hlIdx 43, hlIdx 44, hlIdx 45, hlIdx 46, hlIdx 47, hlIdx 48, hlIdx 49,
   hlIdx 50, hlIdx 51, hlIdx 52, hlIdx 53, hlIdx 54, hlIdx 55, hlIdx 56, hlIdx 57, hlIdx 58, hlIdx 59,
   hlIdx 60, hlIdx 61, hlIdx 62, hlIdx 63, hlIdx 64, hlIdx 65, hlIdx 66, hlIdx 67, hlIdx 68, hlIdx 69,
   hlIdx 70, hlIdx 71, hlIdx 72]

theorem slice01_rows_sound :
    ∀ i ∈ slice01Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice01Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asNib?_eq_some, HLVal.asNib?_nib,
    HLVal.asBits4?_eq_some, HLVal.asBits4?_bits4,
    HLVal.asByte?_eq_some, HLVal.asByte?_byte,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asStrs?_eq_some, HLVal.asStrs?_strs,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asIds?_eq_some, HLVal.asIds?_ids,
    flNot, Ord.then, RuleModulePrimitives.ordIsEq, cmpFlag, nibBits, cmpNib, cmpByte,
    cmpStr_ncons_ncons, cmpStrK_cases, cmpStr, cmpStrK, strEq, strPrime,
    ssMem_cons, ssMem, ssMemK, natInc, cmpNat,
    idsMerge_cons_cons, idsMerge, idsMergeK, idsSet, idsCount,
    idsEq_cons_cons, idsEq, idsEqK
  ]

#print axioms slice01_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice01

end
