module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementUniform

/-!
# Observing an autonomous finite control

The orbit from a fixed state visits no new state after the first
cardinality many observations. Every state seen after that point
recurs. The two facts yield finite tests for both universal agreement
and for seeing a signal arbitrarily late.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Orbit

variable {α : Type} [Fintype α] (f : α → α) (s : α)

theorem duplicate :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧ f^[i] s = f^[j] s := by
  let visit := fun n : Fin (Fintype.card α+1) => f^[n.val] s
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt visit (by simp)
  rcases lt_or_gt_of_ne ne with earlier|earlier
  · exact ⟨_,_,earlier,Nat.le_of_lt_succ j.isLt,eq⟩
  exact ⟨_,_,earlier,Nat.le_of_lt_succ i.isLt,eq.symm⟩

theorem reached (n : ℕ) :
    ∃ i < Fintype.card α, f^[n] s = f^[i] s := by
  obtain ⟨i,j,before,inside,loop⟩ := duplicate f s
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < Fintype.card α
    · exact ⟨n,small,rfl⟩
    obtain ⟨k,le,eq⟩ := ih (n-j+i) (by omega)
    have back : f^[n-j+i] s = f^[n] s := by
      rw [Function.iterate_add_apply,loop,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact ⟨k,le,back.symm.trans eq⟩

theorem every (p : α → Prop) :
    (∀ i, p (f^[i] s)) ↔ ∀ i < Fintype.card α, p (f^[i] s) := by
  refine ⟨fun h i _ => h i,fun h n => ?_⟩
  obtain ⟨i,le,eq⟩ := reached f s n
  exact eq.symm ▸ h i le

theorem again (n : ℕ) (late : Fintype.card α ≤ n) (k : ℕ) :
    ∃ j, k ≤ j ∧ f^[j] s = f^[n] s := by
  obtain ⟨i,j,before,inside,loop⟩ := duplicate f s
  have repeats : f^[j-i] (f^[n] s) = f^[n] s := by
    have remain : f^[i] (f^[j-i] s) = f^[i] s := by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le before.le,loop]
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    exact Horizon.later remain (by omega)
  refine ⟨(j-i)*k+n,?_,?_⟩
  · have le := Nat.mul_le_mul_right k (show 1 ≤ j-i by omega)
    rw [Nat.one_mul] at le
    omega
  · rw [Function.iterate_add_apply,Function.iterate_mul,Function.iterate_fixed repeats]

theorem recurring (p : α → Prop) :
    (∀ k, ∃ i, k ≤ i ∧ p (f^[i] s)) ↔
      ∃ i < Fintype.card α, p (f^[i] (f^[Fintype.card α] s)) := by
  constructor
  · intro often
    obtain ⟨i,hi,yes⟩ := often (Fintype.card α)
    obtain ⟨j,bound,eq⟩ := reached f (f^[Fintype.card α] s) (i-Fintype.card α)
    refine ⟨j,bound,?_⟩
    rw [← eq,← Function.iterate_add_apply,Nat.sub_add_cancel hi]
    exact yes
  · rintro ⟨i,_,hit⟩ k
    obtain ⟨j,le,eq⟩ := again f s (i+Fintype.card α) (by omega) k
    exact ⟨j,le,by rw [eq,Function.iterate_add_apply];exact hit⟩

end Orbit

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
