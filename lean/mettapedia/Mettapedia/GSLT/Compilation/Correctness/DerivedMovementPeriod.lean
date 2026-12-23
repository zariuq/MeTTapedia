module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementObserving
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# A uniform horizon for a finite alphabet of evidence

Any two commands in a finite set closed under a deterministic revision
that ever agree must agree by round |S| - 1. Once both are periodic,
a later meeting can be translated back by a multiple of both periods.
The same horizon serves lists of arbitrary length.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Horizon

variable {α : Type} {S : Finset α} {edit : α → α}
    (closed : ∀ a ∈ S, edit a ∈ S)

theorem later {a b : α} {n k : ℕ} (same : edit^[n] a = edit^[n] b) (le : n ≤ k) :
    edit^[k] a = edit^[k] b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,same]

include closed in
theorem periodic {a : α} (member : a ∈ S) :
    ∃ k : ℕ, 0 < k ∧ edit^[k] (edit^[S.card - 1] a) = edit^[S.card - 1] a := by
  have inside : ∀ i, edit^[i] a ∈ S := by
    intro i
    induction i with
    | zero => exact member
    | succ i ih => rw [Function.iterate_succ_apply'];exact closed _ ih
  let seq : Fin (S.card+1) → ↥S := fun t => ⟨_,inside t.val⟩
  have two : ∃ i j, i < j ∧ seq i = seq j := by
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq (by simp)
    rcases lt_or_gt_of_ne ne with earlier | earlier
    · exact ⟨i,j,earlier,eq⟩
    exact ⟨j,i,earlier,eq.symm⟩
  obtain ⟨i,j,lt,eq⟩ := two
  have same : edit^[i.val] a = edit^[j.val] a := congrArg Subtype.val eq
  have before : i.val < j.val := lt
  have upper := j.isLt
  have h : edit^[i.val] (edit^[j.val-i.val] a) = edit^[i.val] a := by
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le before.le,same]
  refine ⟨j.val-i.val,by omega,?_⟩
  rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
  exact later h (by omega)

include closed in
theorem merge {a b : α} (left : a ∈ S) (right : b ∈ S) {n : ℕ}
    (eq : edit^[n] a = edit^[n] b) :
    edit^[S.card-1] a = edit^[S.card-1] b := by
  obtain ⟨i,hi,first⟩ := periodic closed left
  obtain ⟨j,hj,second⟩ := periodic closed right
  have large : n ≤ i*(j*n)+(S.card-1) := by
    have le := Nat.mul_le_mul_right n (show 1 ≤ i*j from Nat.mul_pos hi hj)
    rw [Nat.one_mul,Nat.mul_assoc] at le
    omega
  have meet := later eq large
  rw [Function.iterate_add_apply,Function.iterate_add_apply] at meet
  conv_rhs at meet => rw [Nat.mul_left_comm i j n,Function.iterate_mul,Function.iterate_fixed second]
  rwa [Function.iterate_mul,Function.iterate_fixed first] at meet

include closed in
theorem lists {xs ys : List α} (l : ∀ a ∈ xs, a ∈ S) (r : ∀ a ∈ ys, a ∈ S) {n : ℕ}
    (eq : xs.map (edit^[n]) = ys.map (edit^[n])) :
    xs.map (edit^[S.card-1]) = ys.map (edit^[S.card-1]) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq ⊢
      rw [List.forall_mem_cons] at l r
      exact ⟨merge closed l.1 r.1 eq.1,ih l.2 r.2 eq.2⟩

end Horizon

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
