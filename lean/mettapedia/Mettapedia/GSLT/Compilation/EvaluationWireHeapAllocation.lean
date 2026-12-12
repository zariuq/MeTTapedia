module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions

public meta import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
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
public section

/-! # Executable allocation of finite forests into a persistent metagraph heap

Children enter the chronological record heap before their parent. Interning
checks an exact record, including the order of its child handles. The
resulting forest keeps one live occurrence for every input position.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
namespace ForestAllocation
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
open scoped List

/-- Two lists in lockstep. Each record resolves against the preceding
prefix, so a handle read from this heap has its actual decoded value. -/
structure Arena where
  records : Heap
  values : List Tree
  layout : Layout records values

def empty : Arena := ⟨[],[],.empty⟩

structure Added (start : Arena) (value : Tree) where
  arena : Arena
  handle : Nat
  records : start.records <+: arena.records
  values : start.values <+: arena.values
  found : arena.values[handle]? = some value

structure RootsAdded (start : Arena) (trees : List Tree) where
  arena : Arena
  handles : List Nat
  records : start.records <+: arena.records
  values : start.values <+: arena.values
  found : gather arena.values handles = some trees

private theorem retained {α : Type} {xs ys : List α} (prefix_ : xs <+: ys) {i : Nat} {t : α}
    (read : xs[i]? = some t) : ys[i]? = some t := by
  obtain ⟨after_,rfl⟩ := prefix_
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]

/-- Reuse an existing record, or append its already resolved node. -/
def intern (a : Arena) (r : Record) (v : Tree) (valid : resolve a.values r = some v) : Added a v :=
  match found : a.records.idxOf? r with
  | some i =>
    { arena := a, handle := i, records := List.prefix_refl _, values := List.prefix_refl _, found := by
        obtain ⟨inside,same,_⟩ := List.idxOf?_eq_some_iff.mp found
        obtain ⟨t,read,meaning⟩ := a.layout.record (List.getElem?_eq_some_iff.mpr ⟨inside,same⟩)
        exact (Option.some.inj (meaning.symm.trans valid)) ▸ read }
  | none =>
    { arena := ⟨a.records ++ [r],a.values ++ [v],a.layout.push valid⟩, handle := a.values.length,
      records := List.prefix_append _ _, values := List.prefix_append _ _, found := by simp }

mutual
  def allocate (start : Arena) : (t : Tree) → Added start t
    | .leaf bits => intern start (.leaf bits) (.leaf bits) rfl
    | .node tag children =>
      let built := allocateRoots start children
      let last := intern built.arena (.node tag built.handles) (.node tag children) (by simp [resolve,built.found])
      ⟨last.arena,last.handle,built.records.trans last.records,built.values.trans last.values,last.found⟩
  termination_by t => sizeOf t
  def allocateRoots (start : Arena) : (trees : List Tree) → RootsAdded start trees
    | [] => ⟨start,[],List.prefix_refl _,List.prefix_refl _,rfl⟩
    | t :: ts =>
      let first := allocate start t
      let rest := allocateRoots first.arena ts
      ⟨rest.arena,first.handle :: rest.handles,first.records.trans rest.records,first.values.trans rest.values,
        by simp [gather,retained rest.values first.found,rest.found]⟩
  termination_by trees => sizeOf trees
end

/-- An executable forest over the existing compact-DAG format. -/
def forest (trees : List Tree) : Forest :=
  let built := allocateRoots empty trees
  ⟨built.handles,built.arena.records⟩

theorem forest_unfold (trees : List Tree) : Mettapedia.Algorithms.Compression.CompactDag.unfold (forest trees) = some trees := by
  let built := allocateRoots empty trees
  change (unfoldRecords built.arena.records []).bind (fun vs => gather vs built.handles) = _
  rw [built.arena.layout.unfolds]; exact built.found

private theorem read_handle {trees : List Tree} (built : RootsAdded empty trees) {i : Nat} (inside : i < trees.length) :
    built.arena.values[built.handles[i]?.getD 0]? = some trees[i] := by
  have data := gather_port built.found i
  rw [List.getElem?_eq_getElem inside] at data
  cases h : built.handles[i]? with
  | none => rw [h] at data; cases data
  | some index => rw [h] at data; exact data.symm

/-- Root occurrence ordinals have no holes. Their physical handles are
obtained directly from the allocator's return vector. -/
def load (trees : List Tree) : World Nat :=
  let built := allocateRoots empty trees
  let roots : Roots Nat Nat := ⟨Finset.range trees.length,fun i => built.handles[i]?.getD 0⟩
  ⟨built.arena.records,built.arena.values,built.arena.layout,roots, fun _ mem =>
    (List.getElem?_eq_some_iff.mp (read_handle built (Finset.mem_range.mp mem))).1⟩

theorem sees_load (trees : List Tree) (i : Nat) : (load trees).sees i = trees[i]? := by
  by_cases inside : i < trees.length
  · simpa only [load,World.sees,Roots.read,Finset.mem_range,inside,ite_true,List.getElem?_eq_getElem inside] using
      read_handle (allocateRoots empty trees) inside
  · simp [load,World.sees,Roots.read,inside]

#print axioms forest_unfold
#print axioms sees_load
end ForestAllocation
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

end
