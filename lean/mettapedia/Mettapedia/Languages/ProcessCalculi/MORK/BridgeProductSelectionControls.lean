module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductSelectionMany

/-!
# Independently necessary conditions for product selection

A prefix key, a path without a value and two children claiming the
same byte have different consequences. The last example isolates the
case where a boundary already represents a complete pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Controls

open Mettapedia.OSLF.PathMap.Trie FTrie

def point (p : List UInt8) : FTrie Unit := .singleton p ()

def first : FTrie Unit := .node none [(1,.node (some ()) [(2,point [])])]

def repeated : FTrie Unit := .node none [(1,point [2]),(1,point [])]

def dangling : FTrie Unit := .node none [(1,.node none [])]

def selectedRows (l r : FTrie Unit) : List (ZipperPolling.Entry Unit) :=
  (stitched l r).entries.filter (complete l r)

theorem internal_key :
    first.Sorted ∧ first.rootVal? = none ∧
    ([1,3],()) ∈ rows first.entries (point [3]).entries ∧
    ([1,3],()) ∉ selectedRows first (point [3]) := by
  refine ⟨?_,rfl,?_,?_⟩
  · simp [first,point,FTrie.singleton,Sorted,childrenSorted]
  · decide +kernel
  · decide +kernel

theorem absent_value :
    dangling.Sorted ∧ dangling.rootVal? = none ∧
    rows dangling.entries (point [3]).entries = [] ∧
    selectedRows dangling (point [3]) = [([1,3],())] := by
  refine ⟨?_,rfl,rfl,?_⟩
  · simp [dangling,Sorted,childrenSorted]
  · decide +kernel

/-- Descending by the bytes of a second occurrence of child 1 will
choose the first child 1. This can change the observed factor. -/
theorem ambiguous_child :
    Leaves repeated ∧ repeated.rootVal? = none ∧ ¬repeated.Sorted ∧
    rows repeated.entries (point [3]).entries = [([1,2,3],()),([1,3],())] ∧
    selectedRows repeated (point [3]) = [([1,2,3],())] := by
  refine ⟨?_,rfl,?_,?_,?_⟩
  · refine .fork ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · apply Leaves.fork
      simp only [List.mem_singleton]
      rintro x rfl
      exact .tip
    · exact .tip
  · simp [repeated,Sorted]
  · decide +kernel
  · decide +kernel

theorem epsilon :
    (Many.table (point [1]) [point []]).entries.filter (Many.accept (point [1]) [point []]) = [] ∧
    selectedRows (point [1]) (point []) = [([1],())] ∧
    Many.tuples (point [1]) [point []] = [([1],())] := by
  decide +kernel

theorem three :
    let a := point [1]
    let b := point [2]
    let c := point [3]
    Many.Ready a [b,c] ∧
    (Many.table a [b,c]).entries.filter (Many.accept a [b,c]) = [([1,2,3],())] := by
  intro a b c
  have ready (i : UInt8) : Leaves (point [i]) ∧ (point [i]).Sorted := by
    constructor
    · apply Leaves.fork
      simp only [List.mem_singleton]
      rintro x rfl
      exact .tip
    · simp [point,FTrie.singleton,Sorted,childrenSorted]
  have ok : Many.Ready a [b,c] :=
    .push (ready 1).1 rfl (ready 1).2 (.push (ready 2).1 rfl (ready 2).2 (.last rfl))
  exact ⟨ok,(Many.complete ok).trans (by rfl)⟩

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Controls
