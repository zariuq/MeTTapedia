module

public import Mettapedia.SetTheory.Hyperuniverse.Revision
public import Mettapedia.SetTheory.Hyperuniverse.ComprehensionTerms

/-!
# The closed class of self-members

The specification x ∈ D ↔ x ∈ x says nothing by itself when x is D.
Use finite witnesses for each stage and closure in the compact space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.DiagonalClass

open Set TopologicalSpace
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open PositiveTests

noncomputable def diagonal := value (.collect .self)

theorem specification (x : N) : member x diagonal ↔ member x x :=
  collect_iff _ _

theorem projected (x : N) (n : ℕ) {s : Stage n} :
    s ∈ (proj (n+1) x : Set (Stage n)) ↔ ∃ z, member z x ∧ proj n z = s := by
  rw [coe_proj_succ]
  simp only [mem_image,member_iff_mem_decode]

/-- At every finite stage the diagonal has exactly the points
admitting a self-member among their completions. -/
theorem finite_test (n : ℕ) (s : Stage (n+1)) :
    s ∈ (proj (n+2) diagonal : Set (Stage (n+1))) ↔
      bond n s ∈ (s : Set (Stage n)) := by
  rw [projected]
  constructor
  · rintro ⟨y,h,rfl⟩
    rw [show bond n (proj (n+1) y) = proj n y from y.compat n]
    exact (member_iff y y).mp ((specification _).mp h) n
  · intro test
    obtain ⟨p,hp,yes⟩ := (Revision.self_possible_iff n s).mpr test
    exact ⟨_,(specification _).mpr ((Partition.finite_test p p).mp yes),hp⟩

/-- It is enough to contain the self-members with finite presentations.
The witnesses can be different at each depth. -/
theorem contains_finite (x : N)
    (all : ∀ p : Checked, membership p p = true → member (point p) x) :
    member x x := by
  apply (member_iff x x).mpr
  intro n
  induction n with
  | zero =>
    exact (projected x 0).mpr ⟨_,all _ Controls.loop_self_member,Subsingleton.elim _ _⟩
  | succ n ih =>
    have hit : bond n (proj (n+1) x) ∈ (proj (n+1) x : Set (Stage n)) := by
      rw [show bond n (proj (n+1) x) = proj n x from x.compat n]
      exact ih
    obtain ⟨p,hp,yes⟩ := (Revision.self_possible_iff n _).mpr hit
    exact (projected x _).mpr ⟨_,all p yes,hp⟩

theorem self : member diagonal diagonal :=
  contains_finite _ (fun p h => (specification _).mpr ((Partition.finite_test p p).mp h))

theorem omits_empty : ¬ member emptySet diagonal :=
  fun h => member_empty _ ((specification _).mp h)

theorem proper : diagonal ≠ univSet :=
  fun eq => omits_empty (eq.symm ▸ member_univ _)

theorem contains_universe : member univSet diagonal :=
  (specification _).mpr member_univ_self

theorem finite_witness (x : N) (hx : member x x) (n : ℕ) :
    ∃ p : Checked, membership p p = true ∧ proj n (point p) = proj n x := by
  cases n with
  | zero => exact ⟨_,Controls.loop_self_member,Subsingleton.elim _ _⟩
  | succ n =>
    have necessary := (member_iff _ _).mp hx n
    have old : bond n (proj (n+1) x) = proj n x := x.compat n
    obtain ⟨p,hp,yes⟩ := (Revision.self_possible_iff n (proj (n+1) x)).mpr
      (by rw [old]; exact necessary)
    exact ⟨p,yes,hp⟩

end Mettapedia.SetTheory.Hyperuniverse.DiagonalClass
