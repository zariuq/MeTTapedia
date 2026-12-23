module

public import Mettapedia.SetTheory.Hyperuniverse.AdjoinSelf

/-!
# Separating finite lists of arbitrary compact points

A finite vocabulary need not consist of finite pictures. Avoiding
all the members of every parameter is then impossible (consider the
universe itself). To avoid accidental equality to a new finite set,
it is enough to avoid the members of just those parameters that have
finitely many members.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PointTests

open Set TopologicalSpace
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open PositiveTests

theorem marker (blocked : Set N) (finite : blocked.Finite) :
    ∃ p : Checked, point p ∉ blocked ∧ ¬ member (point p) (point p) := by
  have free : ∃ x : N, x ∉ blocked := by
    by_contra! h
    exact (Set.infinite_univ (α := N)) (finite.subset fun x _ => h x)
  obtain ⟨x,hx⟩ := free
  obtain ⟨n,openAt⟩ := exists_proj_fibre finite.isClosed.isOpen_compl (p := x) hx
  obtain ⟨p,h,bound⟩ := Frontier.finite_bounded_source n (proj n x)
  refine ⟨p,openAt _ h,fun self => Frontier.eventual_bound_precludes_loop bound ?_⟩
  exact (membership_eq_true p p).mp ((Partition.finite_test p p).mpr self)

/-- Members of finitely branching parameters only. -/
noncomputable def limited (x : N) : Set N := by
  classical
  exact if {z | member z x}.Finite then {z | member z x} else ∅

theorem finite_limited (x : N) : (limited x).Finite := by
  unfold limited
  split
  · assumption
  · exact finite_empty

theorem gather (required : Set N) (finite : required.Finite) (b : Bool) :
    ∃ x, ∀ z, member z x ↔ z ∈ required ∨ b = true ∧ z = x := by
  cases b with
  | false =>
    refine ⟨codeOfClosed finite.isClosed,fun z => ?_⟩
    simp [member_codeOfClosed]
  | true =>
    refine ⟨AdjoinSelf.add (codeOfClosed finite.isClosed),fun z => ?_⟩
    simp [AdjoinSelf.solution,member_codeOfClosed,or_comm]

/-- A fresh point can realize any assignment of membership bits for
a finite subset of the universe, together with a self bit, without
coinciding with a named point. It has only finitely many children,
but those children need not have finite presentations. -/
theorem generic (avoid required : Set N) (finite : avoid.Finite)
    (sub : required ⊆ avoid) (b : Bool) :
    ∃ x : N, x ∉ avoid ∧ (member x x ↔ b = true) ∧ {z | member z x}.Finite ∧
      ∀ a ∈ avoid, member a x ↔ a ∈ required := by
  obtain ⟨p,outside,notSelf⟩ := marker (avoid ∪ ⋃ a ∈ avoid, limited a)
    (finite.union (finite.biUnion fun a _ => finite_limited a))
  obtain ⟨x,law⟩ := gather (insert (point p) required) ((finite.subset sub).insert _) b
  have added : member (point p) x := (law _).mpr (Or.inl (mem_insert ..))
  have small : {z | member z x}.Finite := by
    refine (((finite.subset sub).insert (point p)).insert x).subset ?_
    intro z hz
    exact (law z |>.mp hz).elim (mem_insert_of_mem _) (fun h => h.2 ▸ mem_insert ..)
  have different : x ∉ avoid := by
    intro hx
    apply outside
    refine Or.inr (mem_biUnion hx ?_)
    unfold limited
    rw [ite_eq_left small]
    exact added
  refine ⟨x,different,?_,small,?_⟩
  · rw [law,mem_insert_iff]
    refine ⟨?_,fun h => Or.inr ⟨h,rfl⟩⟩
    rintro ((e|h)|⟨yes,_⟩)
    · exact (notSelf (e ▸ added)).elim
    · exact (different (sub h)).elim
    · exact yes
  · intro a ha
    rw [law,mem_insert_iff]
    refine ⟨?_,fun h => Or.inl (Or.inr h)⟩
    rintro ((e|h)|⟨_,e⟩)
    · exact (outside (Or.inl (e ▸ ha))).elim
    · exact h
    · exact (different (e ▸ ha)).elim

end Mettapedia.SetTheory.Hyperuniverse.PointTests
