module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceBase
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# HOL Light Source-Bound Pilot — Slice 1 (64 Rows)

Proves `RowSound pilotEvalCon PilotHeadSound ∅ (hlRule i)` for all 64 rows in `pilotSlice1Idxs`
directly from the `#module_file`-loaded `HOLLightKernel.module` (data primitives, string/nat
operations, core names, type constructors, function destruction, type comparison & equality).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourcePilotSlice1

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleSourceBase

/-- All 64 rows of Slice 1 discharged automatically by `discharge_rows_sound`. -/
theorem pilotSlice1_rows_sound :
    ∀ i ∈ pilotSlice1Idxs, RowSound pilotEvalCon PilotHeadSound ∅ (hlRule i) := by
  dsimp only [pilotSlice1Idxs]
  discharge_rows_sound pilotEvalCon PilotHeadSound with [
    PilotVal.asFlag?_eq_some, PilotVal.asOrd?_eq_some, PilotVal.asNib?_eq_some,
    PilotVal.asBits4?_eq_some, PilotVal.asByte?_eq_some, PilotVal.asStr?_eq_some,
    PilotVal.asBNat?_eq_some, PilotVal.asTy?_eq_some, PilotVal.asTys?_eq_some,
    PilotVal.asFunTy?_eq_some, PilotVal.asTm?_eq_some, PilotVal.asTms?_eq_some,
    PilotVal.asFlag?_flag, PilotVal.asOrd?_ord, PilotVal.asNib?_nib,
    PilotVal.asBits4?_bits4, PilotVal.asByte?_byte, PilotVal.asStr?_str,
    PilotVal.asBNat?_bnat, PilotVal.asTy?_ty, PilotVal.asTys?_tys,
    PilotVal.asFunTy?_funTy, PilotVal.asTm?_tm, PilotVal.asTms?_tms,
    PilotVal.flag.injEq, PilotVal.ord.injEq, PilotVal.nib.injEq,
    PilotVal.bits4.injEq, PilotVal.byte.injEq, PilotVal.str.injEq,
    PilotVal.bnat.injEq, PilotVal.ty.injEq, PilotVal.tys.injEq,
    PilotVal.funTy.injEq, PilotVal.tm.injEq, PilotVal.tms.injEq,
    Bits4.bits4.injEq, Byte.byte.injEq, Str.ncons.injEq,
    BNat.nb0.injEq, BNat.nb1.injEq,
    Ty.Tyvar.injEq, Ty.Tyapp.injEq, Tys.tycons.injEq,
    FunTy.funParts.injEq,
    Ord.then, ordIsEq, cmpFlag, nibBits, cmpNib, cmpByte,
    cmpStr, cmpStrK, cmpStr_ncons_ncons, strEq, natInc,
    nmBool, nmFun, nmA, boolTy, aty, mkFunTy,
    destFunTy, destFunK, destFunTy_two,
    cmpType, cmpTypeK, cmpType_Tyapp_Tyapp,
    cmpTypes, cmpTypesK, cmpTypes_tycons_tycons, tyEq
  ]

#print axioms pilotSlice1_rows_sound

end Mettapedia.Languages.HOLLight.RuleModuleSourcePilotSlice1
