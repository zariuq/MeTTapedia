module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Unfolding under a fixed graph cut

A key includes the static arguments of a specialization and its lexical
environment. A retained call stays a call. Body sharing here is sharing
of *syntax*. Running the same call twice is still two invocations.

The meter counts nodes in the selected traversal of the code. A binder
is opened once with a supplied probe, the mathematical analogue of a
fresh formal. The laws hold for every choice of probes. This is a size
and construction-work model, with no charge for deciding a pattern,
looking up a key, or interpreting a service. In particular these bounds
are not elapsed-time assertions about a particular compiler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging

open AnswerSearch

universe u v w
variable {Q : Type u} {V : Type v} {R : Type w}

variable (P : Equations Q V) (openEdge : Q → Q → Bool)

/-- One level opens only the marked calls in an original body. A
recursive opening stops at the depth limit with a live call. -/
def expand : Nat → Equations Q V
  | 0 => P
  | n+1 => fun i => (P i).subst fun j =>
      if openEdge i j then expand n j else .call j

theorem call_eval {o : Order} {i : Q} {σ : Replies Q V} (stop : σ i (.more [])) :
    Code.eval o σ (.call i) = σ i := by
  funext r
  apply propext
  exact ⟨by rintro (rfl | h); exact stop; exact h,Or.inr⟩

theorem eval_original (o : Order) (n : Nat) (i : Q) :
    (expand P openEdge n i).eval o (P.runs o) = P.runs o i := by
  induction n generalizing i with
  | zero => exact (P.unfold_at _ _).symm
  | succ n ih =>
    rw [expand,Code.eval_subst]
    have same : (fun j => (if openEdge i j then expand P openEdge n j else Code.call j).eval
        o (P.runs o)) = P.runs o := by
      funext j
      split
      · exact ih j
      · exact call_eval (.stop _)
    rw [same,← P.unfold_at]

/-- Reflection needs leastness. Equality on one fixed point would not
exclude extra answers on a cycle. The invariant retains every intermediate
expansion under the *target* answers. -/
theorem correct (n : Nat) (o : Order) :
    (expand P openEdge n).runs o = P.runs o := by
  let T := expand P openEdge n
  let σ := T.runs o
  apply le_antisymm
  · refine Equations.least T o (ρ := P.runs o) (fun _ => .stop _) ?_
    intro i r h
    change (expand P openEdge n i).eval o (P.runs o) r at h
    rwa [eval_original] at h
  · let valid : Replies Q V := fun i r => ∀ k, (expand P openEdge k i).eval o σ r
    have below : valid ≤ σ := by
      intro i r h
      change T.runs o i r
      rw [T.unfold_at]
      exact h n
    refine le_trans (Equations.least P o (ρ := valid) (fun i k => Code.stoppable ..) ?_) below
    intro i r h k
    cases k with
    | zero => exact Code.eval_mono o (P i) below r h
    | succ k =>
      rw [expand,Code.eval_subst]
      refine Code.eval_mono o (P i) (ρ := valid) ?_ r h
      intro j t g
      split
      · exact g k
      · exact Or.inr (below j t g)

structure Probe (V : Type v) where
  value : V
  bag : Multiset V

variable (probe : Probe V)

/-- The main form is charged once. Bound continuations are inspected
syntactically, without evaluating their producers. -/
def sizeAt (price : Q → Nat) : Code Q V → Nat
  | .empty | .quote _ => 1
  | .call q => price q
  | .superpose l r => 1 + sizeAt price l + sizeAt price r
  | .letE x k => 1 + sizeAt price x + sizeAt price (k probe.value)
  | .once x => 1 + sizeAt price x
  | .collapse x k => 1 + sizeAt price x + sizeAt price (k probe.bag)

def sites : Code Q V → List Q
  | .empty | .quote _ => []
  | .call q => [q]
  | .superpose l r => sites l ++ sites r
  | .letE x k => sites x ++ sites (k probe.value)
  | .once x => sites x
  | .collapse x k => sites x ++ sites (k probe.bag)

theorem subst_size (x : Code Q V) (f : Q → Code R V) (price : R → Nat) :
    sizeAt probe price (x.subst f) =
      sizeAt probe (fun q => sizeAt probe price (f q)) x := by
  induction x with
  | empty | quote | call => rfl
  | superpose _ _ a b | letE _ _ a b | collapse _ _ a b =>
    simp only [Code.subst,sizeAt,a,b]
  | once _ a => simp only [Code.subst,sizeAt,a]

def size (x : Code Q V) := sizeAt probe (fun _ => 1) x

theorem separate (x : Code Q V) (pick : Q → Bool) (price : Q → Nat) :
    sizeAt probe (fun j => if pick j then price j else 1) x =
      sizeAt probe (fun j => if pick j then 0 else 1) x +
      (((sites probe x).filter pick).map price).sum := by
  induction x with
  | empty | quote => rfl
  | call j => cases h : pick j <;> simp [sizeAt,sites,h]
  | superpose _ _ a b | letE _ _ a b | collapse _ _ a b =>
    simp only [sizeAt,sites,List.filter_append,List.map_append,List.sum_append,a,b]
    omega
  | once _ a => simp only [sizeAt,sites,a]; omega

/-- Edges are occurrences. Two sites with the same destination count
twice. Deduplicating this list would not measure text expansion. -/
def next (i : Q) := (sites probe (P i)).filter (openEdge i)

def localSize (i : Q) := sizeAt probe (fun j => if openEdge i j then 0 else 1) (P i)

theorem recurrence (n : Nat) (i : Q) :
    size probe (expand P openEdge (n+1) i) =
      localSize P openEdge probe i +
      ((next P openEdge probe i).map (fun j => size probe (expand P openEdge n j))).sum := by
  unfold size
  rw [expand,subst_size]
  have prices : (fun j => sizeAt probe (fun _ => 1)
      (if openEdge i j then expand P openEdge n j else .call j)) =
      (fun j => if openEdge i j then size probe (expand P openEdge n j) else 1) := by
    funext j
    split <;> rfl
  rw [prices]
  exact separate ..

theorem local_le (i : Q) : localSize P openEdge probe i ≤ size probe (P i) := by
  have h := separate probe (P i) (openEdge i) (fun _ => 1)
  simp only [ite_self] at h
  exact Nat.le.intro h.symm

end Mettapedia.GSLT.Compilation.BottomUp.Staging
