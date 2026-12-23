module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyChecks

/-!
# The two recursive copies have one and the same ancestor

The panel positions are proved against the installed recipient. A
guard position is retained even though no child event is committed
there. The wrong placement that reuses the other guard gives identical
target witnesses and is excluded purely by occurrence coverage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open Native.Copying (Maps Occurs Track)
open Native.Copying renaming Address → Position
open Split.OpenJob (branch_panels box_panels)

abbrev applied := repeated true

def sourcePosition (n : Nat) := Position.nested 0 0 0 (.here 3 n)
def targetPosition (n : Nat) := Position.nested 0 0 0 (.here 9 n)

theorem received : Maps .rows applied Batch.source Split.entry.language
    Batch.target receiver.definition Split.original :=
  (transported true).2 applied List.mem_cons_self

theorem job : Maps .rows applied Batch.source Split.entry.language
    Batch.target receiver.definition Split.joint :=
  received.child (box_panels .source Split.x) (n := 0) rfl (by decide)
    List.mem_cons_self

theorem emitted_at (n m : Nat) (port : (applied.positions 3 4)[m]? = some n) :
    Occurs .rows Batch.source Split.entry.language Split.original (sourcePosition n) ∧
    Track applied (sourcePosition n) (targetPosition m) ∧
    Occurs .rows Batch.target receiver.definition (copied true) (targetPosition m) := by
  obtain ⟨len,origin⟩ := (applied.origin).mp port
  have before := box_panels .source Split.x
  have site := branch_panels .source Split.x
  let row := Split.OpenJob.record .source Split.x
  have h : n < row.length := len
  have hit : row[n]? = some row[n] := List.getElem?_eq_getElem h
  have root := Native.Copying.Order.first (k := applied.copies 0) (n := 0) (by decide)
  refine ⟨.nested before rfl rfl (.here site hit),.nested root (.here origin),?_⟩
  refine Occurs.nested (received.received before) (n := 0) (j := 0)
    (ms := [.step (applied.send Split.joint)]) rfl rfl ?_
  exact .here (job.received site) (Native.Copying.Order.index _ _ hit origin)

theorem unique_source (n m : Nat) (port : (applied.positions 3 4)[m]? = some n)
    (p : Position) (seen : Occurs .rows Batch.source Split.entry.language Split.original p)
    (sent : Track applied p (targetPosition m)) : p = sourcePosition n := by
  obtain ⟨source,track,_⟩ := emitted_at n m port
  exact received.unique seen source sent track

theorem copies (m : Nat) (choice : m = 0 ∨ m = 1) :
    let atSlot := (Native.panels .rows Batch.target receiver.definition (applied.send Split.joint)).bind
      fun t => t.2[m]?
    atSlot = some [.step (applied.send Split.slow)] ∧
    ∀ p : Position, Occurs .rows Batch.source Split.entry.language Split.original p →
      Track applied p (targetPosition m) → p = sourcePosition 0 := by
  have port : (applied.positions 3 4)[m]? = some 0 := by
    rcases choice with rfl | rfl <;> decide +kernel
  exact ⟨job.occurrence (branch_panels .source Split.x) (n := 0)
    (ms := [.step Split.slow]) rfl (applied.origin.mp port).2,unique_source _ _ port⟩

theorem no_cover :
    ¬Native.Copying.Interpretation.Covers .rows (alternative false)
      Batch.source Split.entry.language Split.original := by
  intro total
  have slot := (emitted_at 2 3 (by decide +kernel)).1
  obtain ⟨d,part,used⟩ := total _ slot
  change d ∈ [distorted false,Phase.fromLayout (Split.use .back 3)] at part
  rcases List.mem_cons.mp part with rfl | m
  · have no : ¬ (distorted false).uses (sourcePosition 2) := by unfold sourcePosition;rw [Phase.uses,Phase.uses]; decide +kernel
    exact no used
  · rw [List.mem_singleton.mp m] at used
    have no : ¬ (Phase.fromLayout (Split.use .back 3)).uses (sourcePosition 2) := by
      unfold sourcePosition;rw [Phase.uses,Phase.uses]; decide +kernel
    exact no used

#print axioms emitted_at
#print axioms copies
#print axioms no_cover

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies
