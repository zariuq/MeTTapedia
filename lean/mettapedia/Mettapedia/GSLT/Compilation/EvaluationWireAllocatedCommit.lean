module

public import Mettapedia.GSLT.Compilation.EvaluationWireExecutableInstallation
public import Mettapedia.GSLT.Compilation.EvaluationWireHeapReadback

import all Mettapedia.GSLT.Compilation.EvaluationWireExecutableInstallation
import all Mettapedia.GSLT.Compilation.EvaluationWireHeapReadback
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Executing an issued wire receipt without a preinstalled answer

Commit validates the receipt and write authority before allocating its
answer. The verified allocator supplies a real existing or freshly appended
handle. Only the subsequent path copy changes a live occurrence.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree encode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open EvaluationStoredEquation (Snapshot Receipt Use)
variable {O : Type} [DecidableEq O] {m : Machine}

private theorem stage_store (snap : Snapshot O m.language) (w : World O) (v : Tree) :
    sourceStore snap (stageValue w v).1 = sourceStore snap w := by
  unfold sourceStore
  have roots : (stageValue w v).1.roots = w.roots := rfl
  simp only [roots,stageValue_sees]

@[simp] theorem stage_issue (snap : Snapshot O m.language) (w : World O) (v : Tree) (o : O) :
    issueAt m snap (stageValue w v).1 o = issueAt m snap w o := by
  simp only [issueAt,stageValue_sees,stage_store]

/-- Every input has a terminating check-and-stage operation. A rejected
receipt or denied write returns before interning the proposed answer. -/
def commitAllocated? (m : Machine) (snap : Snapshot O m.language) (w : World O) (o : O) (r : Receipt O) (can : Write O → Bool) : Option (World O) := do
  guard (r ∈ issueAt m snap w o ∧ can (physicalWrite r) = true)
  let (next,h) := stageValue w (wire r.answer)
  CheckedWorld.replaceHandle? next o (route r.path) h

theorem commitAllocated_eq (snap : Snapshot O m.language) (w : World O) (o : O) (r : Receipt O) (can : Write O → Bool) :
    let added := stageValue w (wire r.answer)
    commitAllocated? m snap w o r can = commitHandle? m snap added.1 o r added.2 can := by
  intro added
  have apt : added.1.values[added.2]? = some (wire r.answer) := (stageValue_spec w _).2.2.2
  have same : issueAt m snap added.1 o = issueAt m snap w o := stage_issue ..
  unfold commitAllocated? commitHandle?
  simp only [same,apt,guard]
  by_cases ok : r ∈ issueAt m snap w o ∧ can (physicalWrite r) = true <;> simp [ok,added]

/-- No supply of candidate answers, numerals or heap handles is required. -/
theorem allocated_admission (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {snap : Snapshot O m.language} {w : World O} {o : O} {s : Pattern}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    (r : Receipt O) (can : Write O → Bool) :
    (commitAllocated? m snap w o r can).isSome ↔ (∃ i, Use m env snap o s i r) ∧ can (physicalWrite r) = true := by
  let added := stageValue w (wire r.answer)
  have old : added.1.sees o = some (wire s) := (stageValue_sees ..).trans data
  have eq := commitAllocated_eq snap w o r can
  change commitAllocated? m snap w o r can = commitHandle? m snap added.1 o r added.2 can at eq
  rw [eq]
  have exact_ := handle_admission ordinary fo env (w := added.1) (stageValue_holds held _) old apart r added.2 can
  have present : added.1.values[added.2]? = some (wire r.answer) := (stageValue_spec w _).2.2.2
  exact ⟨fun h => ⟨(exact_.mp h).1,(exact_.mp h).2.1⟩,fun h => exact_.mpr ⟨h.1,h.2,present⟩⟩

theorem allocated_fires (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {snap : Snapshot O m.language} {w out : World O} {o : O} {s : Pattern}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    {r : Receipt O} {can : Write O → Bool} (run : commitAllocated? m snap w o r can = some out)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) :
    Changes w o (route r.path) (wire r.answer) out ∧ out.sees o = some (wire r.result) ∧
    (∀ q ≠ o, out.sees q = w.sees q) ∧ Holds snap out ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground)
        (.parts anywhere (ScopedTransferFiring.code (equation r.lhs r.rhs) (wire r.redex) (wire r.answer))) ground
        (worldState w k) (worldState out (k ++ additions r)) can := by
  let added := stageValue w (wire r.answer)
  have old : added.1.sees o = some (wire s) := (stageValue_sees ..).trans data
  have actual := (commitAllocated_eq snap w o r can).symm.trans run
  obtain ⟨step,now,other,keep,target⟩ := handle_fires ordinary fo env (stageValue_holds held _) old apart actual k valid
  refine ⟨stageValue_changes step,now,fun q diff => (other q diff).trans (stageValue_sees ..),keep,?_⟩
  have worlds : worldState added.1 k = worldState w k := by
    have oldLive : added.1.roots.live = w.roots.live := rfl
    simp only [worldState,oldLive,added,stageValue_sees]
  rwa [worlds] at target

/-- The append-only heap splits at the actual staged world. Exact
route-copy cost applies to the second suffix. The first suffix contains
the records newly allocated to represent the replacement value. -/
theorem allocated_records (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {snap : Snapshot O m.language} {w out : World O} {o : O} {s : Pattern}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    {r : Receipt O} {can : Write O → Bool} (run : commitAllocated? m snap w o r can = some out) :
    ∃ valueRecords copiedPath, (stageValue w (wire r.answer)).1.heap = w.heap ++ valueRecords ∧
      out.heap = w.heap ++ valueRecords ++ copiedPath ∧ copiedPath.length = (r.path.map (·+2)).sum ∧
      Containment.appendAll (Containment.build (w.heap ++ valueRecords)) copiedPath =
        (Containment.build out.heap,(copiedPath.map (fun entry => (Containment.ports entry).length)).sum) := by
  let staged := stageValue w (wire r.answer)
  have old : staged.1.sees o = some (wire s) := (stageValue_sees ..).trans data
  have actual := (commitAllocated_eq snap w o r can).symm.trans run
  obtain ⟨suffix,copy,len,index⟩ := handle_allocation ordinary fo env (stageValue_holds held _) old apart actual
  obtain ⟨newRecords,added⟩ := (stageValue_spec w (wire r.answer)).1
  change w.heap ++ newRecords = staged.1.heap at added
  exact ⟨newRecords,suffix,added.symm,by rw [added]; exact copy,len,by rw [added]; exact index⟩

#print axioms allocated_records
#print axioms allocated_admission
#print axioms allocated_fires
end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
