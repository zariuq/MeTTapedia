module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 03 (Rows 157–242: Lists, Type Subst, `type_of`, Free Vars, `variant`)

Discharges `RowSound hlEvalCon HLHeadSound ∅ (hlRule i)` for all 86 rows in `[157..242]` of
`HOLLightKernel.module`, read directly from `#module_file`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSlice03

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs

def slice03Idxs : List (Fin hlRows.length) :=
  [hlIdx 157, hlIdx 158, hlIdx 159, hlIdx 160, hlIdx 161, hlIdx 162, hlIdx 163, hlIdx 164, hlIdx 165, hlIdx 166,
   hlIdx 167, hlIdx 168, hlIdx 169, hlIdx 170, hlIdx 171, hlIdx 172, hlIdx 173, hlIdx 174, hlIdx 175, hlIdx 176,
   hlIdx 177, hlIdx 178, hlIdx 179, hlIdx 180, hlIdx 181, hlIdx 182, hlIdx 183, hlIdx 184, hlIdx 185, hlIdx 186,
   hlIdx 187, hlIdx 188, hlIdx 189, hlIdx 190, hlIdx 191, hlIdx 192, hlIdx 193, hlIdx 194, hlIdx 195, hlIdx 196,
   hlIdx 197, hlIdx 198, hlIdx 199, hlIdx 200, hlIdx 201, hlIdx 202, hlIdx 203, hlIdx 204, hlIdx 205, hlIdx 206,
   hlIdx 207, hlIdx 208, hlIdx 209, hlIdx 210, hlIdx 211, hlIdx 212, hlIdx 213, hlIdx 214, hlIdx 215, hlIdx 216,
   hlIdx 217, hlIdx 218, hlIdx 219, hlIdx 220, hlIdx 221, hlIdx 222, hlIdx 223, hlIdx 224, hlIdx 225, hlIdx 226,
   hlIdx 227, hlIdx 228, hlIdx 229, hlIdx 230, hlIdx 231, hlIdx 232, hlIdx 233, hlIdx 234, hlIdx 235, hlIdx 236,
   hlIdx 237, hlIdx 238, hlIdx 239, hlIdx 240, hlIdx 241, hlIdx 242]

theorem slice03_rows_sound :
    ∀ i ∈ slice03Idxs, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  unfold slice03Idxs
  discharge_rows_sound hlEvalCon HLHeadSound with [
    HLVal.asFlag?_eq_some, HLVal.asFlag?_flag,
    HLVal.asOrd?_eq_some, HLVal.asOrd?_ord,
    HLVal.asStr?_eq_some, HLVal.asStr?_str,
    HLVal.asBNat?_eq_some, HLVal.asBNat?_bnat,
    HLVal.asTy?_eq_some, HLVal.asTy?_ty,
    HLVal.asTys?_eq_some, HLVal.asTys?_tys,
    HLVal.asTyPairs?_eq_some, HLVal.asTyPairs?_tyPairs,
    HLVal.asTm?_eq_some, HLVal.asTm?_tm,
    HLVal.asTms?_eq_some, HLVal.asTms?_tms,
    HLVal.asTmPairs?_eq_some, HLVal.asTmPairs?_tmPairs,
    HLVal.asFunTy?_eq_some, HLVal.asFunTy?_funTy,
    tyMem_tycons, tyMem, tyMemK, tyInsert_eq_k, tyInsert, tyInsertK, tyUnion,
    tySubset_tycons, tySubset, tySubsetK, tySort, tySortInsert_tycons, tySortInsert, tySortInsertK,
    tyLength, tyvars, tyvarsList,
    typRevAssocD_cons, typRevAssocD, typRevAssocDK, typeSubst, typeSubstList,
    tmMem_tmcons, tmMem, tmMemK, tmInsert_eq_k, tmInsert, tmInsertK, tmUnion,
    tmSubtract_tmcons, tmSubtract, tmSubtractK, tmpRevAssocD_cons, tmpRevAssocD, tmpRevAssocDK,
    typeOf?, frees, freesl, freesin_comb, freesin, freesinK,
    vfreeIn_abs, vfreeIn_comb, vfreeIn, vfreeInAbsK, vfreeInCombK,
    existsVfreeIn_tmcons, existsVfreeIn, existsVfreeInK, typeVarsInTerm
  ]

#print axioms slice03_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourceSlice03
