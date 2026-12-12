module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 01 (Rows 0–90: Nat, Bool, Name, Names, Tp, TpList)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 91 rows in `[0..90]` of
`MegalodonKernel.module`, read directly from `#module_file`, polymorphic over any host relation
`Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice01

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice01Idxs : List (Fin mgRows.length) :=
  [mgIdx 0, mgIdx 1, mgIdx 2, mgIdx 3, mgIdx 4, mgIdx 5, mgIdx 6, mgIdx 7, mgIdx 8, mgIdx 9,
   mgIdx 10, mgIdx 11, mgIdx 12, mgIdx 13, mgIdx 14, mgIdx 15, mgIdx 16, mgIdx 17, mgIdx 18, mgIdx 19,
   mgIdx 20, mgIdx 21, mgIdx 22, mgIdx 23, mgIdx 24, mgIdx 25, mgIdx 26, mgIdx 27, mgIdx 28, mgIdx 29,
   mgIdx 30, mgIdx 31, mgIdx 32, mgIdx 33, mgIdx 34, mgIdx 35, mgIdx 36, mgIdx 37, mgIdx 38, mgIdx 39,
   mgIdx 40, mgIdx 41, mgIdx 42, mgIdx 43, mgIdx 44, mgIdx 45, mgIdx 46, mgIdx 47, mgIdx 48, mgIdx 49,
   mgIdx 50, mgIdx 51, mgIdx 52, mgIdx 53, mgIdx 54, mgIdx 55, mgIdx 56, mgIdx 57, mgIdx 58, mgIdx 59,
   mgIdx 60, mgIdx 61, mgIdx 62, mgIdx 63, mgIdx 64, mgIdx 65, mgIdx 66, mgIdx 67, mgIdx 68, mgIdx 69,
   mgIdx 70, mgIdx 71, mgIdx 72, mgIdx 73, mgIdx 74, mgIdx 75, mgIdx 76, mgIdx 77, mgIdx 78, mgIdx 79,
   mgIdx 80, mgIdx 81, mgIdx 82, mgIdx 83, mgIdx 84, mgIdx 85, mgIdx 86, mgIdx 87, mgIdx 88, mgIdx 89,
   mgIdx 90]

private theorem nameEq_f_beq {a b : Name} : NameEq a b .f ↔ (a == b) = false := by
  rw [nameEq_f_iff, beq_eq_false_iff_ne]

theorem slice01_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice01Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice01Idxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asCmp?_eq_some, MgVal.asCmp?_cmp,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asNames?_eq_some, MgVal.asNames?_names,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTpList?_eq_some, MgVal.asTpList?_tpList,
    nameEq_t_iff, nameEq_f_beq,
    namesHasFn, ofBool, beq_self_eq_true, Bool.true_or, Bool.false_or,
    tpsLenUNat
  ]

#print axioms slice01_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice01

end
