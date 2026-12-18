module

public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Factoring the effect of deleting an edge occurrence

An ordered stream of edges propagates path weights. On a DAG, processing
edges by topological source order counts every path. The factorization
below holds even for an arbitrary stream when paths use increasing
occurrence positions. The prefix and suffix are relative to the selected
occurrence, so equal labels in different positions remain distinct.

This computes a weight observation. It does not reconstruct a chosen proof.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.EdgeContribution

open Relation

section Reachability

variable {V : Type} {old now : V → V → Prop}

/-- Only lost generators require a replacement witness. All replacements
must be valid together in the final graph, even if the edits were batched.
Paths are nonempty, including when both endpoints coincide. -/
theorem transfer (repair : ∀ x y, old x y → ¬now x y → TransGen now x y)
    {x y : V} (path : TransGen old x y) : TransGen now x y := by
  have lift {a b : V} (edge : old a b) : TransGen now a b := by
    by_cases h : now a b
    · exact .single h
    · exact repair a b edge h
  induction path with
  | single e => exact lift e
  | tail _ e ih => exact ih.trans (lift e)

/-- An exact reuse criterion for a cached reachability relation. The
reverse check rules out new reachable pairs introduced by an insertion. -/
theorem changed_edges :
    TransGen old = TransGen now ↔
      (∀ x y, old x y → ¬now x y → TransGen now x y) ∧
      (∀ x y, now x y → ¬old x y → TransGen old x y) := by
  constructor
  · intro equal
    constructor
    · intro x y h _
      rw [← equal]
      exact .single h
    · intro x y h _
      rw [equal]
      exact .single h
  · rintro ⟨forward, reverse⟩
    funext a b
    exact propext ⟨transfer forward, transfer reverse⟩

/-- A new support for (a,c) is sufficient to drop the direct assertion. -/
theorem via (a b c : V) (left : now a b) (right : now b c) :
    TransGen (fun x y => now x y ∨ x = a ∧ y = c) = TransGen now := by
  apply changed_edges.mpr
  constructor
  · rintro x y (h | ⟨rfl, rfl⟩) missing
    · exact (missing h).elim
    · exact .tail (.single left) right
  · exact fun _ _ h absent => (absent (.inl h)).elim

/-- An empty route cannot repair the withdrawal of the only self-loop. -/
theorem lost_loop : TransGen (fun x y : Nat => x = 0 ∧ y = 0) ≠
    TransGen (fun _ _ => False) := by
  intro eq
  have impossible : TransGen (fun _ _ : Nat => False) 0 0 :=
    (changed_edges.mp eq).1 0 0 ⟨rfl, rfl⟩ id
  cases impossible <;> contradiction

end Reachability

variable {V R : Type} [DecidableEq V] [CommSemiring R]

def seed (v : V) (x : V) : R := if x = v then 1 else 0

def step (e : V × V × R) (state : V → R) (x : V) : R :=
  state x + (state e.1 * e.2.2) * seed e.2.1 x

def run (edges : List (V × V × R)) (state : V → R) :=
  edges.foldl (fun s e => step e s) state

/-- A linear combination of entering states can be evaluated independently. -/
theorem linear (edges : List (V × V × R)) (f g : V → R) (a : R) :
    run edges (fun x => f x + a * g x) =
      fun x => run edges f x + a * run edges g x := by
  induction edges generalizing f g with
  | nil => rfl
  | cons e es ih =>
    have h : step e (fun x => f x + a * g x) =
        fun x => step e f x + a * step e g x := by
      funext x
      simp only [step, add_mul, mul_add, mul_assoc]
      ac_rfl
    change run es (step e (fun x => f x + a * g x)) =
      fun x => run es (step e f) x + a * run es (step e g) x
    rw [h, ih]

/-- At every endpoint pair, the old weight is the remaining weight
plus an outer product of two vectors and the selected edge weight. -/
theorem split (before after : List (V × V × R)) (u v : V) (w : R) (x y : V) :
    run (before ++ (u, v, w) :: after) (seed x) y =
      run (before ++ after) (seed x) y +
        (run before (seed x) u * w) * run after (seed v) y := by
  have h := congrFun (linear after (run before (seed x)) (seed v) (run before (seed x) u * w)) y
  simp only [run, List.foldl_append, List.foldl_cons]
  exact h

/-- A consumer of the total needs only two reductions and a product. -/
theorem total (before after : List (V × V × R)) (u v : V) (w : R)
    (xs ys : Finset V) :
    (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ (u, v, w) :: after) (seed x) y) =
      (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ after) (seed x) y) +
      ((∑ x ∈ xs, run before (seed x) u) * w) *
        (∑ y ∈ ys, run after (seed v) y) := by
  simp only [split, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  exact congrArg (_ + ·) Finset.sum_comm

/-- The suffix sweep reads occurrences in reverse order and reverses
each edge. It accumulates the contribution to a chosen output. -/
def backward (edges : List (V × V × R)) (state : V → R) :=
  edges.foldr (fun e s => step (e.2.1, e.1, e.2.2) s) state

theorem transpose (edges : List (V × V × R)) (x y : V) :
    run edges (seed x) y = backward edges (seed y) x := by
  induction edges generalizing x with
  | nil => simp [run, backward, seed, eq_comm]
  | cons e es ih =>
    change run es (fun z => seed x z + (seed x e.1 * e.2.2) * seed e.2.1 z) y =
      step (e.2.1, e.1, e.2.2) (backward es (seed y)) x
    simp only [linear, ih]
    by_cases h : x = e.1
    · simp [step, seed, h, mul_comm]
    · simp [step, seed, h, Ne.symm h]

def starts (xs : Finset V) (x : V) : R := ∑ a ∈ xs, seed a x

theorem forward_sum (edges : List (V × V × R)) (xs : Finset V) (u : V) :
    run edges (starts xs) u = ∑ x ∈ xs, run edges (seed x) u := by
  induction edges using List.reverseRecOn generalizing u with
  | nil => rfl
  | append_singleton es e ih =>
    have h (s : V → R) : run (es ++ [e]) s u = step e (run es s) u := by
      simp [run]
    simp only [h, step, ih, Finset.sum_add_distrib, Finset.sum_mul]

theorem backward_sum (edges : List (V × V × R)) (ys : Finset V) (v : V) :
    backward edges (starts ys) v = ∑ y ∈ ys, run edges (seed v) y := by
  simp only [transpose]
  induction edges generalizing v with
  | nil => rfl
  | cons e es ih =>
    have h (s : V → R) : backward (e :: es) s v =
        step (e.2.1, e.1, e.2.2) (backward es s) v := rfl
    simp only [h, step, ih, Finset.sum_add_distrib, Finset.sum_mul]

/-- Every single-occurrence deletion can be assessed at its own cut
with the same forward and backward sweeps. Simultaneous deletions can
overlap and cannot in general be added. -/
theorem two_sweeps (before after : List (V × V × R)) (u v : V) (w : R)
    (xs ys : Finset V) :
    (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ (u, v, w) :: after) (seed x) y) =
      (∑ x ∈ xs, ∑ y ∈ ys, run (before ++ after) (seed x) y) +
      (run before (starts xs) u * w) * backward after (starts ys) v := by
  rw [forward_sum, backward_sum, total]

theorem overlapping_deletions :
    let a : Nat × Nat × Nat := (0, 1, 1)
    let b : Nat × Nat × Nat := (1, 2, 1)
    let count := fun edges => run edges (seed 0) 2
    count [a, b] - count [] ≠
      (count [a, b] - count [a]) + (count [a, b] - count [b]) := by decide

/-- A surviving indirect path distinguishes the count from membership. -/
theorem counts_change :
    let tail : List (Nat × Nat × Nat) := [(0, 1, 1), (1, 2, 1)]
    run ((0, 2, 1) :: tail) (seed 0) 2 = 2 ∧ run tail (seed 0) 2 = 1 := by decide

/-- Signed evidence can cancel even when there are two supported paths. -/
theorem cancellation :
    run ([(0,1,1), (0,1,-1)] : List (Nat × Nat × Int)) (seed 0) 1 = 0 ∧
    run ([(0,1,1), (0,1,1)] : List (Nat × Nat × Nat)) (seed 0) 1 = 2 := by decide

end Mettapedia.Machines.Specialization.EdgeContribution
