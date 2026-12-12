module

public import Mettapedia.Languages.MM0.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 01 (Rows 0–95)

Discharges `RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i)` for all 96 rows in `[0..95]`
of `MM0Kernel.module`, read directly from `#module_file`, polymorphic over any host relation `Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSlice01

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
open Mettapedia.Languages.MM0.RuleModuleSourceDefs

private theorem dsSingleZeroRead : dsSingle? .z = some (.bit .b1 .z) := by
  rw [dsSingle?]

private theorem dsSingleB0Read (n : MM0Nat) :
    dsSingle? (.b0 n) = (natPred? (.b0 n)).bind (fun pk => (dsSingle? pk).map (dsPushFn .b0)) := by
  conv_lhs => rw [dsSingle?]
  split <;> rename_i h <;> simp only [h, Option.bind_none, Option.bind_some]

private theorem dsSingleB1Read (n : MM0Nat) :
    dsSingle? (.b1 n) = (natPred? (.b1 n)).bind (fun pk => (dsSingle? pk).map (dsPushFn .b0)) := by
  conv_lhs => rw [dsSingle?]
  split <;> rename_i h <;> simp only [h, Option.bind_none, Option.bind_some]

private theorem dsMaskZeroRead : dsMask? .z = some .z := by
  rw [dsMask?]

private theorem dsMaskB0Read (n : MM0Nat) :
    dsMask? (.b0 n) = (natPred? (.b0 n)).bind (fun pk => (dsMask? pk).map (dsPushFn .b1)) := by
  conv_lhs => rw [dsMask?]
  split <;> rename_i h <;> simp only [h, Option.bind_none, Option.bind_some]

private theorem dsMaskB1Read (n : MM0Nat) :
    dsMask? (.b1 n) = (natPred? (.b1 n)).bind (fun pk => (dsMask? pk).map (dsPushFn .b1)) := by
  conv_lhs => rw [dsMask?]
  split <;> rename_i h <;> simp only [h, Option.bind_none, Option.bind_some]

def slice01Idxs : List (Fin mm0Rows.length) :=
  [
   mm0Idx 0, mm0Idx 1, mm0Idx 2, mm0Idx 3, mm0Idx 4, mm0Idx 5, mm0Idx 6, mm0Idx 7, mm0Idx 8, mm0Idx 9,
   mm0Idx 10, mm0Idx 11, mm0Idx 12, mm0Idx 13, mm0Idx 14, mm0Idx 15, mm0Idx 16, mm0Idx 17, mm0Idx 18, mm0Idx 19,
   mm0Idx 20, mm0Idx 21, mm0Idx 22, mm0Idx 23, mm0Idx 24, mm0Idx 25, mm0Idx 26, mm0Idx 27, mm0Idx 28, mm0Idx 29,
   mm0Idx 30, mm0Idx 31, mm0Idx 32, mm0Idx 33, mm0Idx 34, mm0Idx 35, mm0Idx 36, mm0Idx 37, mm0Idx 38, mm0Idx 39,
   mm0Idx 40, mm0Idx 41, mm0Idx 42, mm0Idx 43, mm0Idx 44, mm0Idx 45, mm0Idx 46, mm0Idx 47, mm0Idx 48, mm0Idx 49,
   mm0Idx 50, mm0Idx 51, mm0Idx 52, mm0Idx 53, mm0Idx 54, mm0Idx 55, mm0Idx 56, mm0Idx 57, mm0Idx 58, mm0Idx 59,
   mm0Idx 60, mm0Idx 61, mm0Idx 62, mm0Idx 63, mm0Idx 64, mm0Idx 65, mm0Idx 66, mm0Idx 67, mm0Idx 68, mm0Idx 69,
   mm0Idx 70, mm0Idx 71, mm0Idx 72, mm0Idx 73, mm0Idx 74, mm0Idx 75, mm0Idx 76, mm0Idx 77, mm0Idx 78, mm0Idx 79,
   mm0Idx 80, mm0Idx 81, mm0Idx 82, mm0Idx 83, mm0Idx 84, mm0Idx 85, mm0Idx 86, mm0Idx 87, mm0Idx 88, mm0Idx 89,
   mm0Idx 90, mm0Idx 91, mm0Idx 92, mm0Idx 93, mm0Idx 94, mm0Idx 95]

theorem slice01_rows_sound {Rel : Set (FAtom (Fin mm0Rows.length))} :
    ∀ i ∈ slice01Idxs, RowSound mm0EvalCon MM0HeadSound Rel (mm0Rule i) := by
  unfold slice01Idxs
  discharge_rows_sound mm0EvalCon MM0HeadSound with [
    MM0Val.asBit?_eq_some, MM0Val.asBit?_bit, MM0Val.asBool?_eq_some, MM0Val.asBool?_bool,
    MM0Val.asCmp?_eq_some, MM0Val.asCmp?_cmp, MM0Val.asDepSet?_eq_some, MM0Val.asDepSet?_depSet,
    MM0Val.asIdSet?_eq_some, MM0Val.asIdSet?_idSet, MM0Val.asNat?_eq_some, MM0Val.asNat?_nat,
    opt_bind_some, opt_obind_some, opt_map_some,
    boolNotFn, boolAndFn, boolOrFn, boolEqFn,
    cmpIsLt, cmpIsEq, natIncFn, natPred?,
    natAddFn, natAddCFn, natCmpFn, natCmpGoFn,
    natEqFn, natLtFn, dsPushFn, bitOrFn,
    bitAndFn, bitAndnotFn, dsOrFn, dsAndFn,
    dsAndnotFn, dsEqFn, dsIsZeroFn, dsDisjointFn,
    dsSubsetFn, dsSingleZeroRead, dsSingleB0Read, dsSingleB1Read,
    dsMaskZeroRead, dsMaskB0Read, dsMaskB1Read, dsBelow?, Option.bind_none,
    nsEqFn
  ]

end Mettapedia.Languages.MM0.RuleModuleSourceSlice01

end
