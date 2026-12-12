module

public import Mettapedia.GSLT.Compilation.EvaluationWireHeapInterning
public import Mettapedia.GSLT.Compilation.EvaluationWireInstallation

@[expose] public section

/-! # Installing and staging actual wire trees in the persistent heap

A data occurrence follows the declarations. Loading preserves ordinal order
and multiplicity; duplicate values have distinct occurrence coordinates and
the same physical node handle. Staging a later value allocates or reuses its
handle without publishing a new root.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

theorem loadProgram_duplicate (m : Machine) (objects : List Pattern) (i j : Fin m.language.rewrites.length)
    (diff : i ≠ j) (same : equation m.language.rewrites[i].left m.language.rewrites[i].right =
      equation m.language.rewrites[j].left m.language.rewrites[j].right) :
    (directory m).occurrence i ≠ (directory m).occurrence j ∧
      (loadProgram m objects).roots.target i.val = (loadProgram m objects).roots.target j.val := by
  refine ⟨fun eq => diff (Fin.ext eq),?_⟩
  let rows := declarations m ++ objects.map wire
  have within (n : Fin m.language.rewrites.length) : n.val < (declarations m).length := by simp [declarations]
  have room (n : Fin m.language.rewrites.length) : n.val < rows.length := by simp [rows,declarations]; omega
  apply (ForestAllocation.handles_iff (rows := rows) ⟨i.val,room i⟩ ⟨j.val,room j⟩).mpr
  change (declarations m ++ objects.map wire)[i.val]'(room i) = (declarations m ++ objects.map wire)[j.val]'(room j)
  rw [List.getElem_append_left (within i),List.getElem_append_left (within j)]
  simpa only [declarations,List.getElem_map,Fin.getElem_fin] using same

/-- The selected handle holds the offered value, while all original roots
continue to point to their original handles. -/
def stageValue {O : Type} (w : World O) (v : Tree) : World O × Nat :=
  let a : ForestAllocation.Arena := ⟨w.heap,w.values,w.layout⟩
  let res := ForestAllocation.allocate a v
  let world : World O := ⟨res.arena.records,res.arena.values,res.arena.layout,w.roots,
    fun o live => Nat.lt_of_lt_of_le (w.valid o live) res.values.length_le⟩
  (world,res.handle)

theorem stageValue_spec {O : Type} (w : World O) (v : Tree) :
    let (next,h) := stageValue w v
    w.heap <+: next.heap ∧ w.values <+: next.values ∧ next.roots = w.roots ∧ next.values[h]? = some v := by
  let a : ForestAllocation.Arena := ⟨w.heap,w.values,w.layout⟩
  let add := ForestAllocation.allocate a v
  exact ⟨add.records,add.values,rfl,add.found⟩

@[simp] theorem stageValue_sees {O : Type} [DecidableEq O] (w : World O) (v : Tree) (o : O) :
    (stageValue w v).1.sees o = w.sees o := by
  obtain ⟨_,prefix_,_,_⟩ := stageValue_spec w v
  change w.values <+: (stageValue w v).1.values at prefix_
  change (if o ∈ w.roots.live then (stageValue w v).1.values[w.roots.target o]? else none) =
    (if o ∈ w.roots.live then w.values[w.roots.target o]? else none)
  obtain ⟨tail,ext⟩ := prefix_
  by_cases live : o ∈ w.roots.live
  · rw [ite_eq_left live,ite_eq_left live,←ext,List.getElem?_append_left (w.valid o live)]
  · simp [live]

theorem stageValue_holds {O : Type} [DecidableEq O] {m : Machine} {snap : EvaluationStoredEquation.Snapshot O m.language}
    {w : World O} (held : Holds snap w) (v : Tree) : Holds snap (stageValue w v).1 := by
  intro i; rw [stageValue_sees]; exact held i

theorem stageValue_changes {O : Type} [DecidableEq O] {w out : World O} {v u : Tree} {o : O} {p : Path}
    (commit : Changes (stageValue w v).1 o p u out) : Changes w o p u out := by
  obtain ⟨⟨hs,he⟩,⟨vs,ve⟩,roots,_⟩ := stageValue_spec w v
  change w.heap ++ hs = (stageValue w v).1.heap at he
  change w.values ++ vs = (stageValue w v).1.values at ve
  change (stageValue w v).1.roots = w.roots at roots
  obtain ⟨more,added,dst,layout,found,update⟩ := commit
  refine ⟨hs ++ more,vs ++ added,dst,?_,?_,?_⟩
  · simpa only [←List.append_assoc,he,ve] using layout
  · simpa only [←List.append_assoc,ve] using found
  · simpa only [←List.append_assoc,he,roots] using update

#print axioms loadProgram_holds
#print axioms stageValue_changes
end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
