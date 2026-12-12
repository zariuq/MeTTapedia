module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 03 (Rows 187–281: `tm.tfree`, `tm.closed`, `tm.prot`, reachability guards, `tm.tag`, `tm.eq`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 95 rows in `[187..281]` of
`MegalodonKernel.module`, including all 42 `tm.reaches.ds*` / `tm.reaches.tt*` / `reach.bool`
clauses backed directly by `KernelReachabilityAndPrims.ChecksDS` and
`IndexedReachabilityGuard.Checks`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice03

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard
open Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice03Idxs : List (Fin mgRows.length) :=
  [mgIdx 187, mgIdx 188, mgIdx 189,
   mgIdx 190, mgIdx 191, mgIdx 192, mgIdx 193, mgIdx 194, mgIdx 195, mgIdx 196, mgIdx 197, mgIdx 198, mgIdx 199,
   mgIdx 200, mgIdx 201, mgIdx 202, mgIdx 203, mgIdx 204, mgIdx 205, mgIdx 206, mgIdx 207, mgIdx 208, mgIdx 209,
   mgIdx 210, mgIdx 211, mgIdx 212, mgIdx 213, mgIdx 214, mgIdx 215, mgIdx 216, mgIdx 217, mgIdx 218, mgIdx 219,
   mgIdx 220, mgIdx 221, mgIdx 222, mgIdx 223, mgIdx 224, mgIdx 225, mgIdx 226, mgIdx 227, mgIdx 228, mgIdx 229,
   mgIdx 230, mgIdx 231, mgIdx 232, mgIdx 233, mgIdx 234, mgIdx 235, mgIdx 236, mgIdx 237, mgIdx 238, mgIdx 239,
   mgIdx 240, mgIdx 241, mgIdx 242, mgIdx 243, mgIdx 244, mgIdx 245, mgIdx 246, mgIdx 247, mgIdx 248, mgIdx 249,
   mgIdx 250, mgIdx 251, mgIdx 252, mgIdx 253, mgIdx 254, mgIdx 255, mgIdx 256, mgIdx 257, mgIdx 258, mgIdx 259,
   mgIdx 260, mgIdx 261, mgIdx 262, mgIdx 263, mgIdx 264, mgIdx 265, mgIdx 266, mgIdx 267, mgIdx 268, mgIdx 269,
   mgIdx 270, mgIdx 271, mgIdx 272, mgIdx 273, mgIdx 274, mgIdx 275, mgIdx 276, mgIdx 277, mgIdx 278, mgIdx 279,
   mgIdx 280, mgIdx 281]

theorem slice03_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice03Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice03Idxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asCmp?_eq_some, MgVal.asCmp?_cmp,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asDecls?_eq_some, MgVal.asDecls?_decls,
    MgVal.asNameSet?_eq_some, MgVal.asNameSet?_nameSet,
    MgVal.asTermEntry?_eq_some, MgVal.asTermEntry?_termEntry,
    MgVal.asTermTrie?_eq_some, MgVal.asTermTrie?_termTrie,
    MgVal.asReachRes?_eq_some, MgVal.asReachRes?_reachRes,
    tmClosed_z_iff, boolAnd_ofBool_iff, tmProt, ofBool
  ]

#print axioms slice03_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice03
