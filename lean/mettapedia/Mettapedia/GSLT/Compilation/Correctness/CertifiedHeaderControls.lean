module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedHeaderAlignment
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedScopes
public import Mettapedia.Tools.KernelReflexivity
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# An admitted fixed row whose explicit index disagrees with its header

The function argument returns Tag Zero for every bound i. This
checks at the fixed sort Πi : Nat, TagValue Zero. Substitution of
the actual first argument into the declared telescope instead yields
Πi : Nat, TagValue (Succ Zero). The first discrepancy can occur
after an agreeing row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.FixedHeader

open DependentJudgments.Headers
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Call)
open Mettapedia.OSLF.MeTTaIL Syntax
open TypedRows (fields AtHeader mismatch)

def literal : Call :=
  ⟨"mark",[.apply "Succ" [.apply "Zero" []],
    .lambda (some "i") (.apply "Tag" [.apply "Zero" []])]⟩

def row := Rows.outer (Rows.succ Rows.zero) (Rows.tag Rows.zero)
def previous := Rows.outer Rows.zero (Rows.tag Rows.zero)
def header := Rows.outerKey Rows.zero

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem decoded :
    DependentJudgments.readCall Rows.entry (Rows.domain false) (n := 0)
      (fun _ => none) literal = some row := by
  have observed : (DependentJudgments.readCall Rows.entry (Rows.domain false) (n := 0)
      (fun _ => none) literal).map DependentJudgments.Call.key =
      some (DependentJudgments.Call.key row) := by kernel_reflexivity
  obtain ⟨x,seen,eq⟩ := Option.map_eq_some_iff.mp observed
  rw [DependentJudgments.Call.key_injective eq] at seen
  exact seen

theorem raw : AtHeader Rows.entry .nil header row := by
  refine ⟨rfl,rfl,Rows.good ?_⟩
  kernel_reflexivity

theorem accepted : AtHeader Rows.entry .nil header previous := by
  refine ⟨rfl,rfl,Rows.good ?_⟩
  kernel_reflexivity

theorem discrepancy :
    (∀ q ∈ [previous,row], AtHeader Rows.entry .nil header q) ∧
    mismatch header [previous] = none ∧ mismatch header [row] = some 0 ∧
    mismatch header [previous,row] = some 1 ∧ DependentJudgments.Headers.key row ≠ header ∧
    empty (Rows.advance false) row.index header.2 = some Rows.atSucc ∧
    DependentJudgments.Headers.key ((Rows.advance false).call row) ≠ Rows.atSucc := by
  refine ⟨List.forall_mem_cons.mpr ⟨accepted,List.forall_mem_singleton.mpr raw⟩,
    ?_,?_,?_,Rows.mismatched⟩ <;> kernel_reflexivity

theorem no_common_target :
    ¬ ∃ k, empty (Rows.advance false) row.index header.2 = some k ∧
      DependentJudgments.Headers.key ((Rows.advance false).call row) = k := by
  rintro ⟨k,fromHeader,fromFields⟩
  obtain ⟨_,expected,diff⟩ := Rows.mismatched
  exact diff (fromFields.trans (Option.some.inj (fromHeader.symm.trans expected)))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.FixedHeader
