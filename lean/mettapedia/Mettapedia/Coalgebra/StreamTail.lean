module

public import Mettapedia.Coalgebra.StreamCycle
public import Mettapedia.Logic.Metaphysics.UltrainfiniteCofinite

/-!
# Certifying tail agreement by one return of a state pair

An unequal pair of outputs inside the repeated segment refutes every
candidate cutoff, while a mismatch in the transient prefix need not.
No finiteness of the state space is needed to validate either witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.StreamCycle

open StreamFinality StreamGSLT
universe u v w
variable {L : Type u} (p : Coalgebra.{u,v} L) (q : Coalgebra.{u,w} L)
    (x : p.Carrier) (y : q.Carrier) {i j : ℕ}

theorem tail_iff_segment (lt : i < j)
    (cycleAt : pairAt p q x y i = pairAt p q x y j) :
    (∃ start, ∀ k ≥ start, unfold p x k = unfold q y k) ↔
      ∀ k, i ≤ k → k < j → unfold p x k = unfold q y k := by
  obtain ⟨px, qy⟩ := Prod.mk.inj cycleAt
  have move (t : ℕ) :
      unfold p x (i+t) = unfold q y (i+t) ↔ unfold p x (j+t) = unfold q y (j+t) := by
    rw [← after p x i t, ← after q y i t, px, qy, after, after]
  constructor
  · rintro ⟨s,hs⟩ k lo _
    suffices go : ∀ n z : ℕ, i ≤ z → s ≤ z+n → unfold p x z = unfold q y z from
      go s k lo (by omega)
    intro n
    induction n with
    | zero => intro z _ h; exact hs z (by omega)
    | succ n ih =>
      intro z bound before
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le bound
      exact (move t).mpr (ih _ (by omega) (by omega))
  · intro h
    refine ⟨i, ?_⟩
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro lo
      by_cases last : k < j
      · exact h k lo last
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt last)
      exact (move t).mp (ih _ (by omega) (by omega))

open Mettapedia.Logic.Metaphysics Mettapedia.Logic.Metaphysics.Ultrainfinite Filter

theorem all_free_iff_segment (lt : i < j)
    (cycleAt : pairAt p q x y i = pairAt p q x y j) :
    (∀ U : Ultrafilter ℕ, IsFree U → UltraTrue U (fun k => unfold p x k = unfold q y k)) ↔
      ∀ k, i ≤ k → k < j → unfold p x k = unfold q y k := by
  rw [forall_free_ultraTrue_iff, ← eventually_cofinite, Nat.cofinite_eq_atTop,
    eventually_atTop]
  exact tail_iff_segment p q x y lt cycleAt

end Mettapedia.Coalgebra.StreamCycle

end
