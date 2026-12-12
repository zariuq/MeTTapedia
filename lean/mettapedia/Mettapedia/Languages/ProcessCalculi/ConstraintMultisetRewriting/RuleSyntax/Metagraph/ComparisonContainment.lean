module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainmentIndex
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonHandleShortcuts

/-! # Containment in a space under an occurrence comparison
Probe all eligible physical records for the requested observer and propagate
their union backwards through the existing parent index. Emit each root
occurrence once in the specified order. Neither a shared parent nor two
paths to it duplicate a root; two occurrences of that parent remain two. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonContainment
open Containment
variable {O : Type} [DecidableEq O]

def many (tab : Index) (seeds : Finset Nat) : Nat → Finset Nat
  | 0 => seeds.filter (· < tab.size)
  | n+1 => let before := many tab seeds n; before ∪ before.biUnion (parents tab)

theorem union_of_layers (tab : Index) (seeds : Finset Nat) (n : Nat) :
    many tab seeds n = seeds.biUnion (fun j => layer tab j n) := by
  induction n with
  | zero =>
    ext i
    simp only [many,layer,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨m,lt⟩; exact ⟨i,m,by simp [lt]⟩
    · rintro ⟨j,m,atJ⟩
      split at atJ
      · rename_i lt; obtain rfl := Finset.mem_singleton.mp atJ; exact ⟨m,lt⟩
      · exact False.elim (Finset.notMem_empty _ atJ)
  | succ n ih =>
    ext i
    simp only [many,ih,layer,Finset.mem_union,Finset.mem_biUnion]
    constructor
    · rintro (⟨j,m,old⟩ | ⟨child,⟨j,m,old⟩,parent⟩)
      · exact ⟨j,m,Or.inl old⟩
      · exact ⟨j,m,Or.inr ⟨child,old,parent⟩⟩
    · rintro ⟨j,m,old | ⟨child,old,parent⟩⟩
      · exact Or.inl ⟨j,m,old⟩
      · exact Or.inr ⟨child,⟨j,m,old⟩,parent⟩

def rootsFor (tab : Index) (roots : Roots O Nat) (seeds : Finset Nat) :=
  roots.live.filter fun o => roots.target o ∈ many tab seeds tab.size

theorem roots_exact (w : World O) (seeds : Finset Nat) (o : O) :
    o ∈ rootsFor (build w.heap) w.roots seeds ↔
      o ∈ w.roots.live ∧ ∃ j ∈ seeds, ∃ p, follow? w.heap (w.roots.target o) p = some j := by
  simp only [rootsFor,Finset.mem_filter,union_of_layers,Finset.mem_biUnion]
  apply and_congr_right
  intro live
  constructor
  · rintro ⟨j,m,hit⟩
    exact ⟨j,m,((containing_exact w j o).mp (Finset.mem_filter.mpr ⟨live,hit⟩)).2⟩
  · rintro ⟨j,m,route⟩
    exact ⟨j,m,(Finset.mem_filter.mp ((containing_exact w j o).mpr ⟨live,route⟩)).2⟩

/-- An index can omit records only if no omitted record matches.
Scanning every record is an eligible implementation of the same observer. -/
def starts (size : Nat) (offer cmp : Nat → Bool) := (Finset.range size).filter fun j => offer j && cmp j

theorem probe_exact (w : World O) (offer cmp : Nat → Bool)
    (covers : ∀ j < w.heap.length, cmp j = true → offer j = true) (order : List O) :
    order.filter (fun o => decide (o ∈ rootsFor (build w.heap) w.roots (starts w.heap.length offer cmp))) =
      order.filter (fun o => decide (o ∈ rootsFor (build w.heap) w.roots ((Finset.range w.heap.length).filter (fun j => cmp j = true)))) := by
  have eq : starts w.heap.length offer cmp = (Finset.range w.heap.length).filter (fun j => cmp j = true) := by
    ext j
    simp only [starts,Finset.mem_filter,Finset.mem_range,Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,covers j h.1 h.2,h.2⟩⟩
  rw [eq]

/-- The first two leaves are presentations of one variable. The final
root contains the same spelling only as its constructor label. -/
def exampleHeap : Heap := [.leaf [],.leaf [true],.leaf [true,true],
  .node [false] [0],.node [false] [1],.node [false] [2],.node [] []]

def exampleRoots (n : Nat) : Roots Nat Nat :=
  ⟨Finset.range n,fun o => ([3,4,4,5,6] : List Nat)[o]?.getD 6⟩

def exampleSelection (n : Nat) (includeAlias : Bool) : List Nat :=
  let ids := if includeAlias then ({0,1} : Finset Nat) else {0}
  (List.range n).filter (fun o => decide (o ∈ rootsFor (build exampleHeap) (exampleRoots n) ids))

theorem alias_changes_containing_occurrences :
    exampleSelection 1 false = [0] ∧ exampleSelection 1 true = [0] ∧
    exampleSelection 5 false = [0] ∧ exampleSelection 5 true = [0,1,2] := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonContainment
