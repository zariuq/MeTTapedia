module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootedValues

/-! # Three distinct observations of finite shared atoms
The pair at both ports has either one shared child or two value-equal
children. A further link points to that pair. The source space contains
two occurrences of the further link, not any separate occurrence of its
parts. The replacement leaf is also allocated but not a member.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Controls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression

private instance treeEq : DecidableEq Tree := fun a b => decidable_of_iff
  (FramedTree.encode a = FramedTree.encode b) ⟨fun h => FramedTree.encode_injective h,congrArg _⟩

def shared : Heap := [.leaf [false], .leaf [true], .node [] [0,0], .node [true] [2]]
def splitHeap : Heap := [.leaf [false], .leaf [true], .leaf [false], .node [] [0,2], .node [true] [3]]
def members (root : Nat) : Roots Nat Nat := ⟨{4,7}, fun _ => root⟩

theorem top_and_parts :
    (members 3).multiplicity 0 = 0 ∧ (members 3).multiplicity 2 = 0 ∧
    (members 3).multiplicity 3 = 2 ∧ follow? shared 3 [0] = some 2 ∧
    follow? shared 3 [0,0] = some 0 ∧ follow? shared 3 [0,1] = some 0 := by decide +kernel

theorem same_value_different_identity :
    unfold ⟨[3,3],shared⟩ = unfold ⟨[4,4],splitHeap⟩ ∧
      follow? shared 3 [0,0] = follow? shared 3 [0,1] ∧
      follow? splitHeap 4 [0,0] ≠ follow? splitHeap 4 [0,1] := by exact ⟨rfl,rfl,by decide +kernel⟩

theorem take_not_unlink :
    ((members 3).take 4).multiplicity 3 = 1 ∧ 7 ∈ ((members 3).take 4).live ∧
      follow? shared (((members 3).take 4).target 7) [0,1] = some 0 := by decide +kernel

theorem local_edit :
    let edit := replaceRoot? shared (members 3) 4 [0,0] 1
    edit.map (fun x => (x.1.length, follow? x.1 (x.2.target 4) [0,0],
      follow? x.1 (x.2.target 4) [0,1], follow? x.1 (x.2.target 7) [0,0])) =
    some (6,some 1,some 0,some 0) := by decide +kernel

theorem shared_edit :
    let global := shared.set 0 (.leaf [true])
    let splitGlobal := splitHeap.set 0 (.leaf [true])
    unfold ⟨[3],global⟩ ≠ unfold ⟨[4],splitGlobal⟩ ∧
    unfold ⟨[3],global⟩ ≠ unfold ⟨[3],shared⟩ := by
  let a : Tree := .leaf [false]
  let b : Tree := .leaf [true]
  let wrap (x y : Tree) : Tree := .node [true] [.node [] [x,y]]
  change some [wrap b b] ≠ some [wrap b a] ∧ some [wrap b b] ≠ some [wrap a a]
  simp [wrap,a,b]

theorem overlap_matters :
    let t : Tree := .node [] [.leaf [false]]
    let x : Tree := .leaf [true]
    ((replace? t [0] x).bind (fun v => replace? v [] x)) = some x ∧
      ((replace? t [] x).bind (fun v => replace? v [0] x)) = none := by exact ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Controls
