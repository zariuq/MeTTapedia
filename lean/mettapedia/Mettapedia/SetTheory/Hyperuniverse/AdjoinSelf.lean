module

public import Mettapedia.SetTheory.Hyperuniverse.DiagonalClass

/-!
# Adjoining a set to itself, one stage at a time

Given x, solve y = x ∪ {y}. In particular, if the new point is
already a member of x then it equals x. This permits testing some
self-referential statements without assuming their result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.AdjoinSelf

open Set TopologicalSpace TopologicalSpace.Compacts
open PositiveTests

noncomputable def stage (x : N) : (n : ℕ) → Stage n
  | 0 => PUnit.unit
  | n+1 => ⟨insert (stage x n) (proj (n+1) x : Set (Stage n)), (Set.toFinite _).isCompact⟩

theorem step (x : N) (n : ℕ) :
    (stage x (n+1) : Set (Stage n)) = insert (stage x n) (proj (n+1) x : Set (Stage n)) := by
  rw [stage]; rfl

theorem compat (x : N) (n : ℕ) : bond n (stage x (n+1)) = stage x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Compacts.ext
    rw [bond_succ,coe_map,step,image_insert_eq,ih,step x n]
    exact congrArg (insert (stage x n)) (image_bond_stage x n)

noncomputable def add (x : N) : N := ⟨stage x,compat x⟩

theorem next (x : N) (n : ℕ) :
    (proj (n+1) (add x) : Set (Stage n)) =
      insert (proj n (add x)) (proj (n+1) x : Set (Stage n)) :=
  step _ _

theorem solution (x z : N) : member z (add x) ↔ z = add x ∨ member z x := by
  rw [member_iff,member_iff]
  have visible (i : ℕ) :
      proj i z ∈ (proj (i+1) (add x) : Set (Stage i)) ↔
      proj i z = proj i (add x) ∨ proj i z ∈ (proj (i+1) x : Set (Stage i)) := by
    rw [next,mem_insert_iff]
  constructor
  · intro test
    by_cases same : z = add x
    · exact Or.inl same
    right
    rw [eq_iff] at same
    obtain ⟨k,diff⟩ := not_forall.mp same
    intro n
    let l := max (k+1) n
    have ne : proj l z ≠ proj l (add x) := by
      intro e
      apply diff
      rw [← proj_below z l _ (le_max_left ..),e,proj_below]
    have hn : n ≤ l := le_max_right ..
    rw [← proj_below z _ _ hn]
    exact below_mem x l _ (((visible l).mp (test l)).resolve_left ne) n hn
  · rintro (rfl|all) k
    · exact (visible k).mpr (Or.inl rfl)
    · exact (visible k).mpr (Or.inr (all k))

theorem unique (x y : N) (law : ∀ z, member z y ↔ z = y ∨ member z x) :
    y = add x := by
  apply N.ext
  funext n
  change proj n y = proj n (add x)
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    apply Compacts.ext
    ext z
    rw [next,mem_insert_iff,DiagonalClass.projected,DiagonalClass.projected,← ih]
    constructor
    · rintro ⟨w,hw,rfl⟩
      rcases (law w).mp hw with rfl | old
      · exact Or.inl rfl
      · exact Or.inr ⟨_,old,rfl⟩
    · rintro (rfl|⟨w,hw,rfl⟩)
      · exact ⟨_,(law _).mpr (Or.inl rfl),rfl⟩
      · exact ⟨_,(law _).mpr (Or.inr hw),rfl⟩

theorem self (x : N) : member (add x) (add x) :=
  (solution ..).mpr (Or.inl rfl)

theorem includes {x z : N} (h : member z x) : member z (add x) :=
  (solution ..).mpr (Or.inr h)

theorem cancel {x : N} (h : member (add x) x) : add x = x := by
  apply member_ext
  intro z
  rw [solution]
  exact ⟨fun a => a.elim (fun e => e.symm ▸ h) id,Or.inr⟩

theorem fixed_iff (x : N) : add x = x ↔ member x x := by
  constructor
  · intro h
    simpa only [h] using self x
  · intro h
    exact (unique x x fun z =>
      ⟨Or.inr,fun a => a.elim (fun e => e.symm ▸ h) id⟩).symm

theorem idempotent (x : N) : add (add x) = add x := (fixed_iff _).mpr (self x)

end Mettapedia.SetTheory.Hyperuniverse.AdjoinSelf
