import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedRewrite
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderSharingControls
import Mettapedia.Logic.TierZero.Criteria
import Mettapedia.Logic.TierZero.MetagraphReplay

namespace KernelFormProbe
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

private def a : Record := .leaf [false]
private def b : Record := .leaf [true]
private def heap (right : Nat) : Heap := [a, a, .node [] [0,right], b]
private def atRoot (h : Heap) (root : Nat) : Option Tree := do
  let values ← unfoldRecords h []
  values[root]?
private def sharedEdit (h : Heap) := atRoot (h.set 0 b) 2
private def leftEdit (h : Heap) : Option Tree := do
  let (next,root) ← copy? h 2 [0] 3
  atRoot next root

theorem sameInitial : atRoot (heap 0) 2 = atRoot (heap 1) 2 := rfl
theorem sameLocal : leftEdit (heap 0) = leftEdit (heap 1) ∧
    leftEdit (heap 0) = some (.node [] [.leaf [true], .leaf [false]]) := ⟨rfl,rfl⟩
theorem differentShared :
    sharedEdit (heap 0) = some (.node [] [.leaf [true], .leaf [true]]) ∧
    sharedEdit (heap 1) = some (.node [] [.leaf [true], .leaf [false]]) := ⟨rfl,rfl⟩

/-- Even with root, focus and replacement fixed, there is no value-only
implementation of this explicit shared-node operation on these two heaps. -/
theorem shared_edit_does_not_factor :
    ¬ ∃ act : Option Tree → Option Tree,
        act (atRoot (heap 0) 2) = sharedEdit (heap 0) ∧
        act (atRoot (heap 1) 2) = sharedEdit (heap 1) := by
  rintro ⟨act,h₀,h₁⟩
  have wrong := h₀.symm.trans ((congrArg act sameInitial).trans h₁)
  rw [differentShared.1,differentShared.2] at wrong
  cases wrong

#print axioms shared_edit_does_not_factor
#print axioms BinderHeap.alias_across_binder
#print axioms Mettapedia.Logic.TierZero.MetagraphReplay.projection_triangle
end KernelFormProbe
