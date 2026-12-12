module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 02 (Rows 91–186: `tm.fv`, shifting, lowering, instantiation, `tm.free`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 96 rows in `[91..186]` of
`MegalodonKernel.module`, read directly from `#module_file`, polymorphic over any host relation
`Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice02

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice02Idxs : List (Fin mgRows.length) :=
  [mgIdx 91, mgIdx 92, mgIdx 93, mgIdx 94, mgIdx 95, mgIdx 96, mgIdx 97, mgIdx 98, mgIdx 99,
   mgIdx 100, mgIdx 101, mgIdx 102, mgIdx 103, mgIdx 104, mgIdx 105, mgIdx 106, mgIdx 107, mgIdx 108, mgIdx 109,
   mgIdx 110, mgIdx 111, mgIdx 112, mgIdx 113, mgIdx 114, mgIdx 115, mgIdx 116, mgIdx 117, mgIdx 118, mgIdx 119,
   mgIdx 120, mgIdx 121, mgIdx 122, mgIdx 123, mgIdx 124, mgIdx 125, mgIdx 126, mgIdx 127, mgIdx 128, mgIdx 129,
   mgIdx 130, mgIdx 131, mgIdx 132, mgIdx 133, mgIdx 134, mgIdx 135, mgIdx 136, mgIdx 137, mgIdx 138, mgIdx 139,
   mgIdx 140, mgIdx 141, mgIdx 142, mgIdx 143, mgIdx 144, mgIdx 145, mgIdx 146, mgIdx 147, mgIdx 148, mgIdx 149,
   mgIdx 150, mgIdx 151, mgIdx 152, mgIdx 153, mgIdx 154, mgIdx 155, mgIdx 156, mgIdx 157, mgIdx 158, mgIdx 159,
   mgIdx 160, mgIdx 161, mgIdx 162, mgIdx 163, mgIdx 164, mgIdx 165, mgIdx 166, mgIdx 167, mgIdx 168, mgIdx 169,
   mgIdx 170, mgIdx 171, mgIdx 172, mgIdx 173, mgIdx 174, mgIdx 175, mgIdx 176, mgIdx 177, mgIdx 178, mgIdx 179,
   mgIdx 180, mgIdx 181, mgIdx 182, mgIdx 183, mgIdx 184, mgIdx 185, mgIdx 186]

theorem slice02_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice02Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice02Idxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asCmp?_eq_some, MgVal.asCmp?_cmp,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm
  ]

#print axioms slice02_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice02
