module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridgeTactic

@[expose] public section

/-!
# Source-Bound Soundness — Slice 08 (Rows 629–710: `wh.class`, `tm.def-info`, `conv.lazy`, `conv.cls`, `conv.unfold`, `conv.neu.same`)

Discharges `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for all 82 rows in `[629..710]` of
`MegalodonKernel.module`, read directly from `#module_file`, polymorphic over any host relation
`Rel`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSlice08

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

def slice08Idxs : List (Fin mgRows.length) :=
  [mgIdx 629,
   mgIdx 630, mgIdx 631, mgIdx 632, mgIdx 633, mgIdx 634, mgIdx 635, mgIdx 636, mgIdx 637, mgIdx 638, mgIdx 639,
   mgIdx 640, mgIdx 641, mgIdx 642, mgIdx 643, mgIdx 644, mgIdx 645, mgIdx 646, mgIdx 647, mgIdx 648, mgIdx 649,
   mgIdx 650, mgIdx 651, mgIdx 652, mgIdx 653, mgIdx 654, mgIdx 655, mgIdx 656, mgIdx 657, mgIdx 658, mgIdx 659,
   mgIdx 660, mgIdx 661, mgIdx 662, mgIdx 663, mgIdx 664, mgIdx 665, mgIdx 666, mgIdx 667, mgIdx 668, mgIdx 669,
   mgIdx 670, mgIdx 671, mgIdx 672, mgIdx 673, mgIdx 674, mgIdx 675, mgIdx 676, mgIdx 677, mgIdx 678, mgIdx 679,
   mgIdx 680, mgIdx 681, mgIdx 682, mgIdx 683, mgIdx 684, mgIdx 685, mgIdx 686, mgIdx 687, mgIdx 688, mgIdx 689,
   mgIdx 690, mgIdx 691, mgIdx 692, mgIdx 693, mgIdx 694, mgIdx 695, mgIdx 696, mgIdx 697, mgIdx 698, mgIdx 699,
   mgIdx 700, mgIdx 701, mgIdx 702, mgIdx 703, mgIdx 704, mgIdx 705, mgIdx 706, mgIdx 707, mgIdx 708, mgIdx 709,
   mgIdx 710]

theorem slice08_rows_sound {Rel : Set (FAtom (Fin mgRows.length))} :
    ∀ i ∈ slice08Idxs, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  unfold slice08Idxs
  discharge_rows_sound mgEvalCon MgHeadSound with [
    MgVal.asNat?_eq_some, MgVal.asNat?_nat,
    MgVal.asBool?_eq_some, MgVal.asBool?_bool,
    MgVal.asName?_eq_some, MgVal.asName?_name,
    MgVal.asTp?_eq_some, MgVal.asTp?_tp,
    MgVal.asTm?_eq_some, MgVal.asTm?_tm,
    MgVal.asTermTrie?_eq_some, MgVal.asTermTrie?_termTrie,
    MgVal.asTermRanked?_eq_some, MgVal.asTermRanked?_termRanked,
    MgVal.asSpArg?_eq_some, MgVal.asSpArg?_spArg,
    MgVal.asSpine?_eq_some, MgVal.asSpine?_spine,
    MgVal.asWhnf?_eq_some, MgVal.asWhnf?_whnf,
    MgVal.asWhClass?_eq_some, MgVal.asWhClass?_whClass
  ]

#print axioms slice08_rows_sound

end Mettapedia.Languages.Megalodon.RuleModuleSourceSlice08
