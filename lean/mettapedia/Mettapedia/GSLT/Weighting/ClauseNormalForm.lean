module

public import Mettapedia.GSLT.Weighting.Keys
public import Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs

/-!
# Weight maps are the linear graded clauses

Meredith, *Finding Mind*, Theorem 14.4: every weight map `(φᵢ, vᵢ)` on a rule is denoted by the
graded clause `⨁ᵢ vᵢ ⊗ ⌈φᵢ⌉`, and conversely a clause of this shape denotes a weight map if and
only if the `φᵢ` partition the rule's left-hand side; clauses with overlapping conditions are
strictly more expressive.

* `linearClause keys v` is the clause `⨁ᵢ vᵢ ⊗ ⌈φᵢ⌉`; on a redex it is the sum of the values of
  the keys that hold there (`linearClause_apply`).
* **Forward** (`linearClause_eq_lookup`): over a partition (`Partition` of `Keys`) the clause is
  the lookup of the redex's key.
* **Converse** (`partition_of_lookup`): over a resolution algebra of characteristic zero, if for
  every table of values the clause on every redex is the value of a key that holds there, the
  keys partition the left-hand side. The partition discipline is exactly what makes the sum a
  selection.
* **Strictness** (`overlap_is_mixture`): on a redex where two keys hold the clause returns the
  sum of their values, which over `ℕ` is no key's value.
* **Negative control** (`presence_hides_overlap`): over the Boolean algebra `Presence`, where
  `1 + 1 = 1`, overlapping keys with equal values still look a value up, so the converse needs a
  hypothesis on the algebra; characteristic zero is one.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Weighting.ClauseNormalForm

open Mettapedia.GSLT.Weighting
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence)

variable {Term Key K : Type*} [Fintype Key] [Semiring K]

open Classical in
/-- **The linear graded clause** `⨁ᵢ vᵢ ⊗ ⌈φᵢ⌉`. -/
noncomputable def linearClause (keys : Key → Term → Prop) (v : Key → K) (u : Term) : K :=
  ∑ i, v i * if keys i u then 1 else 0

open Classical in
/-- On a redex the clause is the sum of the values of the keys that hold there. -/
theorem linearClause_apply (keys : Key → Term → Prop) (v : Key → K) (u : Term) :
    linearClause keys v u = ∑ i ∈ Finset.univ.filter fun i => keys i u, v i := by
  rw [linearClause, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **Weight maps are linear clauses.** Over a partition the clause is the lookup of the
redex's key. -/
theorem linearClause_eq_lookup {lhs : Term → Prop} {keys : Key → Term → Prop}
    (partition : Partition lhs keys) (v : Key → K) (u : {u // lhs u}) :
    linearClause keys v u.val = v (partition.classify u) := by
  classical
  rw [linearClause_apply]
  have : (Finset.univ.filter fun i => keys i u.val) = {partition.classify u} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => ((partition.classify_eq_iff u i).mpr h).symm,
      fun h => h ▸ partition.classify_holds u⟩
  rw [this, Finset.sum_singleton]

/-- **The converse.** Over a resolution algebra of characteristic zero, if for every table of
values the clause on every redex of the left-hand side is the value of a key that holds there,
the keys partition the left-hand side. -/
theorem partition_of_lookup [CharZero K] {lhs : Term → Prop} {keys : Key → Term → Prop}
    (refines : ∀ i, Refines lhs (keys i))
    (lookup : ∀ v : Key → K, ∀ u, lhs u → ∃ i, keys i u ∧ linearClause keys v u = v i) :
    Partition lhs keys where
  refines := refines
  exclusive := by
    classical
    intro i j u hi hj
    by_contra hij
    obtain ⟨k, _, hk⟩ := lookup (fun _ => 1) u (refines i u hi)
    rw [linearClause_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hk
    have two : 2 ≤ (Finset.univ.filter fun l => keys l u).card := by
      have sub : ({i, j} : Finset Key) ⊆ Finset.univ.filter fun l => keys l u := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp [hi, hj]
      exact (Finset.card_pair hij).symm.le.trans (Finset.card_le_card sub)
    have : ((Finset.univ.filter fun l => keys l u).card : K) = ((1 : ℕ) : K) := by
      rw [hk, Nat.cast_one]
    have := Nat.cast_injective this
    omega
  exhaustive := by
    intro u hu
    obtain ⟨i, hi, _⟩ := lookup (fun _ => 0) u hu
    exact ⟨i, hi⟩

/-- Two keys that both hold of the one redex. -/
def bothKeys : Bool → Unit → Prop := fun _ _ => True

/-- **Strictness**: where two keys hold, the clause adds their values; over `ℕ` the values `1`
and `2` give `3`, which is no key's value. -/
theorem overlap_is_mixture :
    linearClause bothKeys (fun b : Bool => if b then (2 : ℕ) else 1) () = 3 ∧
      ∀ b : Bool, (if b then (2 : ℕ) else 1) ≠ 3 := by
  classical
  refine ⟨?_, fun b => by cases b <;> decide⟩
  rw [linearClause]
  simp [bothKeys]

/-- **Negative control**: over `Presence`, overlapping keys with equal values still look a value
up, because `1 + 1 = 1`. -/
theorem presence_hides_overlap :
    linearClause bothKeys (fun _ : Bool => (1 : Presence)) () = 1 := by
  rw [linearClause, Fintype.sum_bool, ite_eq_left (show bothKeys true () from trivial),
    ite_eq_left (show bothKeys false () from trivial), mul_one]
  exact Presence.add_self 1

end Mettapedia.GSLT.Weighting.ClauseNormalForm
