module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 04 (Rows 282–365: `tm.nf`, `nf.*`, `tm.delta`, `delta.named`, `tm.norm`, `tm.normalize`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 84 rows in `[282..365]` of
`MegalodonKernel.module`, read directly from `#module_file`, polymorphic over any host relation
`Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice04

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice04Idxs : List (Fin mgRows.length) :=
  [mgIdx 282, mgIdx 283, mgIdx 284, mgIdx 285, mgIdx 286, mgIdx 287, mgIdx 288, mgIdx 289,
   mgIdx 290, mgIdx 291, mgIdx 292, mgIdx 293, mgIdx 294, mgIdx 295, mgIdx 296, mgIdx 297, mgIdx 298, mgIdx 299,
   mgIdx 300, mgIdx 301, mgIdx 302, mgIdx 303, mgIdx 304, mgIdx 305, mgIdx 306, mgIdx 307, mgIdx 308, mgIdx 309,
   mgIdx 310, mgIdx 311, mgIdx 312, mgIdx 313, mgIdx 314, mgIdx 315, mgIdx 316, mgIdx 317, mgIdx 318, mgIdx 319,
   mgIdx 320, mgIdx 321, mgIdx 322, mgIdx 323, mgIdx 324, mgIdx 325, mgIdx 326, mgIdx 327, mgIdx 328, mgIdx 329,
   mgIdx 330, mgIdx 331, mgIdx 332, mgIdx 333, mgIdx 334, mgIdx 335, mgIdx 336, mgIdx 337, mgIdx 338, mgIdx 339,
   mgIdx 340, mgIdx 341, mgIdx 342, mgIdx 343, mgIdx 344, mgIdx 345, mgIdx 346, mgIdx 347, mgIdx 348, mgIdx 349,
   mgIdx 350, mgIdx 351, mgIdx 352, mgIdx 353, mgIdx 354, mgIdx 355, mgIdx 356, mgIdx 357, mgIdx 358, mgIdx 359,
   mgIdx 360, mgIdx 361, mgIdx 362, mgIdx 363, mgIdx 364, mgIdx 365]

theorem slice04_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice04Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice04Idxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asThy?_eq_some, MgVal.asThy?_thy,
    MgVal.asTermEntry?_eq_some, MgVal.asTermEntry?_termEntry,
    t_eq_ofBool_iff
  ]

#print axioms slice04_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice04
