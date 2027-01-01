module

public import Mettapedia.GSLT.Compilation.Reachability.NativeTypes

/-!
# Counting distinct next states

Occurrences can share an endpoint. The graded modality counts distinct
endpoint classes. A partial list supplies a lower bound. After coverage
its deduplicated length answers every threshold question exactly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)


namespace Catalogue

universe u

variable {K : Type u} {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}
    (C : Catalogue env L K q) {s : Pattern} {l : StepLabel} {budget : ℕ}

private theorem lift_targets (source : IsState s) (xs : List K)
    (reachable : ∀ i ∈ xs, C.move l (C.key s) i) :
    ∃ ys : List Pattern, ys.map C.key = xs ∧
      ∀ y ∈ ys, (referenceStructure env L {equations := q}).step s l y := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons i xs ih =>
    obtain ⟨t,step,key⟩ := (C.at_source l source i).mp (reachable i List.mem_cons_self)
    obtain ⟨ys,e,all⟩ := ih (fun j h => reachable j (List.mem_cons_of_mem _ h))
    exact ⟨t :: ys,by simp [e,key],List.forall_mem_cons.mpr ⟨step,all⟩⟩

variable [DecidableEq K]

/-- Two moves to the same state cannot witness a threshold of two. -/
theorem enough (source : IsState s) {count : ℕ}
    (many : count ≤ (C.next budget l (C.key s)).targets.dedup.length) :
    (referenceStructure env L {equations := q}).sat Env.closed (.atLeast count .forward l .top) s := by
  let keys := (C.next budget l (C.key s)).targets.dedup
  have unique : keys.Nodup := List.nodup_dedup _
  have sub := List.take_sublist count keys
  obtain ⟨ys,e,all⟩ := C.lift_targets (l := l) source (keys.take count)
    (fun j h => (C.valid budget l _).sound j (List.mem_dedup.mp (sub.subset h)))
  refine ⟨ys,?_,?_,fun y h => ⟨all y h,trivial⟩⟩
  · rw [← List.length_map (f := C.key),e,List.length_take]
    exact Nat.min_eq_left many
  · have inj : (ys.map C.key).Nodup := e.symm ▸ unique.sublist sub
    apply (List.pairwise_map.mp inj).imp_of_mem
    intro a b ha hb different same
    exact different ((C.same (all a ha).2.1 (all b hb).2.1).mpr same)

theorem atLeast_iff (source : IsState s)
    (done : (C.next budget l (C.key s)).complete = true) (count : ℕ) :
    (referenceStructure env L {equations := q}).sat Env.closed (.atLeast count .forward l .top) s ↔
      count ≤ (C.next budget l (C.key s)).targets.dedup.length := by
  refine ⟨?_, C.enough source⟩
  rintro ⟨ys,len,different,all⟩
  have distinct : (ys.map C.key).Nodup := by
    apply List.pairwise_map.mpr
    apply different.imp_of_mem
    intro a b ha hb apart same
    have sa : (referenceStructure env L {equations := q}).step s l a := (all a ha).1
    have sb : (referenceStructure env L {equations := q}).step s l b := (all b hb).1
    exact apart ((C.same sa.2.1 sb.2.1).mp same)
  rw [← len,← List.length_map (f := C.key)]
  apply distinct.length_le_of_subset
  intro j hj
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
  exact List.mem_dedup.mpr ((C.valid budget l _).covers done _
    ⟨s,t,rfl,rfl,(all t ht).1⟩)

end Catalogue
end Mettapedia.GSLT.Compilation.Reachability
