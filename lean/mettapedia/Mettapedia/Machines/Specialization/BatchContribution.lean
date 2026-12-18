module

public import Mettapedia.Machines.Specialization.EdgeContribution

/-!
# Disjoint accounting for simultaneous edge withdrawals

A lost path has one first withdrawn occurrence. Its prefix uses only
retained occurrences, while its suffix can still use any later occurrence.
A reverse traversal compiles the edit mask into forward operations using
the full suffix weights. The forward traversal propagates through the
surviving edges and pays each saved coefficient once.

The statement concerns an ordered occurrence stream over a commutative
semiring. On a DAG, ordering by topological source gives all paths.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.BatchContribution

open EdgeContribution (seed step run backward starts linear forward_sum backward_sum)

abbrev Edge (V R : Type) := V × V × R
abbrev Edit (V R : Type) := Bool × Edge V R

inductive Op (V R : Type) where
  | keep (e : Edge V R)
  | pay (u : V) (coefficient : R)

variable {V R : Type}

def remaining : List (Edit V R) → List (Edge V R)
  | [] => []
  | (false, e) :: es => e :: remaining es
  | (true, _) :: es => remaining es

variable [DecidableEq V] [CommSemiring R]

def prepare (ends : V → R) : List (Edit V R) → (V → R) × List (Op V R)
  | [] => (ends, [])
  | (remove, u, v, w) :: es =>
    let (suffix, ops) := prepare ends es
    let op := if remove then Op.pay u (w * suffix v) else Op.keep (u, v, w)
    (step (v, u, w) suffix, op :: ops)

def loss : List (Op V R) → (V → R) → R
  | [], _ => 0
  | .keep e :: ops, prefixWeight => loss ops (step e prefixWeight)
  | .pay u a :: ops, prefixWeight => prefixWeight u * a + loss ops prefixWeight

theorem suffix_exact (ends : V → R) (es : List (Edit V R)) :
    (prepare ends es).1 = backward (es.map Prod.snd) ends := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b, u, v, w⟩ := e
    simp only [prepare, List.map_cons, ih]
    rfl

theorem one_origin_state (es : List (Edit V R)) (ys : Finset V) (s : V → R) :
    (∑ y ∈ ys, run (es.map Prod.snd) s y) =
      (∑ y ∈ ys, run (remaining es) s y) +
        loss (prepare (starts ys) es).2 s := by
  induction es generalizing s with
  | nil => simp [prepare, remaining, loss]
  | cons e es ih =>
    obtain ⟨b, u, v, w⟩ := e
    cases b
    · simpa only [prepare, List.map_cons, remaining, Bool.false_eq_true, ite_false, loss,
        run, List.foldl_cons] using ih (step (u, v, w) s)
    · have h (y : V) : run ((u, v, w) :: es.map Prod.snd) s y =
          run (es.map Prod.snd) s y + (s u * w) * run (es.map Prod.snd) (seed v) y :=
        congrFun (linear (es.map Prod.snd) s (seed v) (s u * w)) y
      simp only [List.map_cons, h, remaining, prepare, ite_true, loss,
        Finset.sum_add_distrib, suffix_exact, backward_sum]
      rw [ih, ← Finset.mul_sum, mul_assoc]
      ac_rfl

/-- Prefix propagation starts only at the requested origins. A path
with several deleted edges contributes its weight exactly once. -/
theorem batch_total (es : List (Edit V R)) (xs ys : Finset V) :
    (∑ x ∈ xs, ∑ y ∈ ys, run (es.map Prod.snd) (seed x) y) =
      (∑ x ∈ xs, ∑ y ∈ ys, run (remaining es) (seed x) y) +
        loss (prepare (starts ys) es).2 (starts xs) := by
  have h := one_origin_state es ys (starts xs)
  simp only [forward_sum] at h
  rw [Finset.sum_comm, Finset.sum_comm (s := xs) (t := ys)]
  exact h

theorem overlapping_chain :
    let edits : List (Edit Nat Nat) := [(true, 0, 1, 2), (true, 1, 2, 3)]
    let ops := (prepare (seed 2) edits).2
    loss ops (seed 0) = 6 ∧ loss ops (seed 0) ≠ 6 + 6 := by decide

theorem equal_occurrences :
    let edits : List (Edit Nat Nat) := [(false, 0, 1, 1), (true, 0, 1, 1)]
    loss (prepare (seed 1) edits).2 (seed 0) = 1 ∧
      run (remaining edits) (seed 0) 1 = 1 := by decide

end Mettapedia.Machines.Specialization.BatchContribution
