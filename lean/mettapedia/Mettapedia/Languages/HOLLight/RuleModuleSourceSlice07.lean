module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 07 (Rows 498–568: Policy & Standard-Theory Certification)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 71 rows in `[498..568]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice07

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice07Idxs : List (Fin hlRows.length) :=
  [hlIdx 498, hlIdx 499, hlIdx 500, hlIdx 501, hlIdx 502, hlIdx 503, hlIdx 504, hlIdx 505, hlIdx 506, hlIdx 507,
   hlIdx 508, hlIdx 509, hlIdx 510, hlIdx 511, hlIdx 512, hlIdx 513, hlIdx 514, hlIdx 515, hlIdx 516, hlIdx 517,
   hlIdx 518, hlIdx 519, hlIdx 520, hlIdx 521, hlIdx 522, hlIdx 523, hlIdx 524, hlIdx 525, hlIdx 526, hlIdx 527,
   hlIdx 528, hlIdx 529, hlIdx 530, hlIdx 531, hlIdx 532, hlIdx 533, hlIdx 534, hlIdx 535, hlIdx 536, hlIdx 537,
   hlIdx 538, hlIdx 539, hlIdx 540, hlIdx 541, hlIdx 542, hlIdx 543, hlIdx 544, hlIdx 545, hlIdx 546, hlIdx 547,
   hlIdx 548, hlIdx 549, hlIdx 550, hlIdx 551, hlIdx 552, hlIdx 553, hlIdx 554, hlIdx 555, hlIdx 556, hlIdx 557,
   hlIdx 558, hlIdx 559, hlIdx 560, hlIdx 561, hlIdx 562, hlIdx 563, hlIdx 564, hlIdx 565, hlIdx 566, hlIdx 567,
   hlIdx 568]

theorem slice07_rows_sound :
    ∀ i ∈ slice07Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice07Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asStrs?_eq_some, HLVal.asStrs?_strs,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asTy?_eq_some, HLVal.asTy?_ty,
    HLVal.asTys?_eq_some, HLVal.asTys?_tys,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    HLVal.asSplitEq?_eq_some, HLVal.asSplitEq?_splitEq,
    HLVal.asPolicy?_eq_some, HLVal.asPolicy?_policy,
    HLVal.asStd?_eq_some, HLVal.asStd?_std,
    HLVal.asStdDef?_eq_some, HLVal.asStdDef?_stdDef,
    HLVal.asStdDefs?_eq_some, HLVal.asStdDefs?_stdDefs,
    flOr, flAnd, policyMax, policyRank, policyOfNat?,
    initialStd, stdDefs_eq_list, stdDefT, stdDefAnd, stdDefImp, stdDefAll, stdDefEx,
    stdDefF, stdDefNeg, stdDefOneOne, stdDefOnto,
    stdAxioms_eq_tms, stdEta, stdSelect, stdInfinity, stdChoiceType, mkEqDirect',
    safeMkEq?_stdT, safeMkEq?_stdAnd, safeMkEq?_stdImp, safeMkEq?_stdAll,
    safeMkEq?_stdOneOne1, safeMkEq?_stdOneOne2, safeMkEq?_stdOnto, safeMkEq?_stdEta,
    typeStd_Tyapp, typeStd, typeStdK,
    typesStd_tycons, typesStd, typesStdK,
    termStd_Const, termStd_Comb, termStd_Abs, termStd, termStdK,
    stdAfterNewType_eq_k, stdAfterNewType, stdAddTypeK,
    stdAfterNewConstant_eq_k, stdAfterNewConstant, stdAddConstK,
    stdAfterNewDefinition_eq_k, stdAfterNewDefinition, stdDefCheck,
    stdDefLookup_cons, stdDefLookup, stdDefLookupK_yes_of_namedOrder, stdDefLookupK, stdDefMatchK,
    stdAxiom, stdAxiomAux_tmcons_of_namedOrder, stdAxiomAux, stdAxiomK2
  ]

#print axioms slice07_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice07
