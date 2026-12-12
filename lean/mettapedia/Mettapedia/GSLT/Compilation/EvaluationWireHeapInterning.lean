module

public import Mettapedia.GSLT.Compilation.EvaluationWireHeapAllocation
import all Mettapedia.GSLT.Compilation.EvaluationWireHeapAllocation

@[expose] public section

/-! # Exact structural sharing for the executable metagraph allocator

On a heap with unique decoded values, two records resolving to the same
tree must be identical. Their child addresses are equal at every position.
Interning from the empty heap therefore produces at most one handle per
tree, while loading a forest preserves every root occurrence separately.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ForestAllocation
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag

private theorem same_index {α : Type} {vs : List α} (distinct : vs.Nodup) {i j : Nat} {t : α}
    (a : vs[i]? = some t) (b : vs[j]? = some t) : i = j := by
  obtain ⟨il,read⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨jl,other⟩ := List.getElem?_eq_some_iff.mp b
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp distinct) (a₁ := ⟨i,il⟩) (a₂ := ⟨j,jl⟩) (read.trans other.symm))

private theorem same_children {vs : List Tree} (distinct : vs.Nodup) (left right : List Nat) (ts : List Tree)
    (a : gather vs left = some ts) (b : gather vs right = some ts) : left = right := by
  apply List.ext_getElem
  · exact (gather_length vs ts left a).symm.trans (gather_length vs ts right b)
  · intro j lj rj
    have read := (gather_port a j).symm.trans (gather_port b j)
    rw [List.getElem?_eq_getElem lj,List.getElem?_eq_getElem rj,Option.bind_some,Option.bind_some] at read
    have exists_ : ts[j]?.isSome = true := by
      have bound : j < ts.length := (gather_length vs ts left a).symm ▸ lj
      rw [List.getElem?_eq_getElem bound]; rfl
    cases get : vs[left[j]]? with
    | none =>
      have row := gather_port a j
      simp [List.getElem?_eq_getElem lj,get] at row
      simp [row] at exists_
    | some value => exact same_index distinct get (read.symm.trans get)

private theorem same_record {vs : List Tree} (distinct : vs.Nodup) {a b : Record} {t : Tree}
    (left : resolve vs a = some t) (right : resolve vs b = some t) : a = b := by
  cases a with
  | leaf x =>
    cases b with
    | leaf y => cases left; cases right; rfl
    | node tag ids =>
      obtain ⟨ts,_,eq⟩ := Option.map_eq_some_iff.mp right
      cases left; cases eq
  | node tag ids =>
    obtain ⟨ts,ga,rfl⟩ := Option.map_eq_some_iff.mp left
    cases b with
    | leaf _ => cases right
    | node tg js =>
      obtain ⟨others,gb,eq⟩ := Option.map_eq_some_iff.mp right
      cases eq
      exact congrArg (Record.node _) (same_children distinct ids js _ ga gb)

theorem intern_unique (a : Arena) (r : Record) (v : Tree) (valid : resolve a.values r = some v)
    (unique : a.values.Nodup) : (intern a r v valid).arena.values.Nodup := by
  unfold intern
  split
  · exact unique
  · rename_i absent
    have missing : r ∉ a.records := by simpa [absent] using (List.isNone_idxOf? (l := a.records) (a := r)).symm
    change (a.values ++ [v]).Nodup
    refine List.nodup_append.mpr ⟨unique,List.nodup_singleton _,?_⟩
    rintro old prior _ one rfl
    obtain rfl := List.mem_singleton.mp one
    obtain ⟨i,found⟩ := List.getElem?_of_mem prior
    have il := (List.getElem?_eq_some_iff.mp found).1
    have bound : i < a.records.length := a.layout.length_eq ▸ il
    obtain ⟨t,earlier,decoded⟩ := a.layout.record (List.getElem?_eq_getElem bound)
    have same := same_record unique (decoded.trans (earlier.symm.trans found)) valid
    exact missing (same ▸ List.getElem_mem bound)

mutual
  theorem allocate_unique (a : Arena) (distinct : a.values.Nodup) (t : Tree) : (allocate a t).arena.values.Nodup := by
    cases t with
    | leaf b => rw [allocate]; exact intern_unique a _ _ _ distinct
    | node tag ts =>
      rw [allocate]
      let built := allocateRoots a ts
      exact intern_unique built.arena _ _ _ (allocateRoots_unique a distinct ts)
  termination_by sizeOf t
  theorem allocateRoots_unique (a : Arena) (distinct : a.values.Nodup) (ts : List Tree) : (allocateRoots a ts).arena.values.Nodup := by
    cases ts with
    | nil => rw [allocateRoots]; exact distinct
    | cons t ts => rw [allocateRoots]; exact allocateRoots_unique (allocate a t).arena (allocate_unique a distinct t) ts
  termination_by sizeOf ts
end

/-- Two live input positions have the same physical handle exactly when
their original trees agree. Space membership is still indexed by position. -/
theorem handles_iff {rows : List Tree} (i j : Fin rows.length) :
    (load rows).roots.target i = (load rows).roots.target j ↔ rows[i] = rows[j] := by
  have a : (load rows).values[(load rows).roots.target i]? = some rows[i] := by
    simpa [World.sees,Roots.read,show (i : Nat) ∈ (load rows).roots.live from Finset.mem_range.mpr i.isLt,
      List.getElem?_eq_getElem i.isLt] using sees_load rows i
  have b : (load rows).values[(load rows).roots.target j]? = some rows[j] := by
    simpa [World.sees,Roots.read,show (j : Nat) ∈ (load rows).roots.live from Finset.mem_range.mpr j.isLt,
      List.getElem?_eq_getElem j.isLt] using sees_load rows j
  constructor
  · intro eq; rw [eq] at a; exact Option.some.inj (a.symm.trans b)
  · intro eq; rw [eq] at a
    exact same_index (allocateRoots_unique empty List.nodup_nil rows) a b

#print axioms handles_iff
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ForestAllocation

end
