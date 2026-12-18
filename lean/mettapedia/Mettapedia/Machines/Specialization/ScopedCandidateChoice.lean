module

public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mettapedia.Util.StableCandidatePostings

/-! # Choosing a posting under a partial substitution

A query coordinate can become rigid after an earlier join. The occurrence
and query have independent contexts. A successful extension into a common
context must preserve each known head, including under local binders.

A posting retains open rows and hash collisions. Compare the sizes of two
such postings without changing the matcher, its order, or its stopping rule.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.Specialization.ScopedCandidateChoice

open Mettapedia.OSLF.Binding
open Mettapedia.Util.StableCandidatePostings

variable {α β : Type} {S : Signature} {s : S.Srt} {n : Nat}

def headKey (hash : S.Op s → Fin n) {Γ : Ctx S} : Term S Γ s → Option (Fin n)
  | .var _ => none
  | .op op _ => some (hash op)

/-- At an open row or query no exclusion is possible. At a rigid
coordinate a common instance forces equality before hashing. -/
theorem common_head {Γ Δ Θ : Ctx S} (hash : S.Op s → Fin n)
    (row : Term S Γ s) (query : Term S Δ s) (left : Sub S Γ Θ) (right : Sub S Δ Θ)
    (same : bind left row = bind right query) :
    keep (headKey hash row) (headKey hash query) = true := by
  cases row with
  | var => rfl
  | op l ls =>
    cases query with
    | var => rfl
    | op r rs =>
      change Term.op l (bindArgs left ls) = Term.op r (bindArgs right rs) at same
      have eq : some (hash l) = some (hash r) := congrArg (headKey hash) same
      change keep (some (hash l)) (some (hash r)) = true
      rw [eq]
      simp [keep]

/-- Row contexts may vary by occurrence. The query carries the substitution
already obtained on this branch. -/
structure Coordinate (α : Type) (S : Signature) (n : Nat) where
  sort : S.Srt
  rowCtx : α → Ctx S
  row : (a : α) → Term S (rowCtx a) sort
  source : Ctx S
  current : Ctx S
  pattern : Term S source sort
  known : Sub S source current
  hash : S.Op sort → Fin n

namespace Coordinate

variable (c : Coordinate α S n)

def available (a : α) : Prop :=
  ∃ (Θ : Ctx S) (left : Sub S (c.rowCtx a) Θ) (later : Sub S c.current Θ),
    bind left (c.row a) = bind (fun s v => bind later (c.known s v)) c.pattern

def candidates (rank : α → Nat) (rows : List α) : List α :=
  probe rank (prepare (fun a => headKey c.hash (c.row a)) rows)
    (headKey c.hash (bind c.known c.pattern))

/-- The caller may stop on a retained row. Discarding an impossible
coordinate is permitted only where the matcher then owes no observation. -/
theorem traversal (rank : α → Nat) (rows : List α)
    (ordered : rows.Pairwise (fun a b => rank a < rank b)) (one : α → Option (List β))
    (miss : ∀ a ∈ rows, ¬ c.available a → one a = some []) :
    ((c.candidates rank rows).mapM one).map List.flatten =
      (rows.mapM one).map List.flatten := by
  unfold candidates
  rw [probe_exact _ _ _ ordered]
  apply traverse_exact
  intro a mem absent
  apply miss a mem
  rintro ⟨Θ, left, later, same⟩
  rw [← bind_comp c.known later] at same
  have kept := common_head c.hash (c.row a) (bind c.known c.pattern) left later same
  exact Bool.false_ne_true (absent.symm.trans kept)

end Coordinate

def shorter (a b : List α) := if b.length < a.length then b else a

theorem shorter_exact {m : Nat} (a : Coordinate α S n) (b : Coordinate α S m)
    (rank : α → Nat) (rows : List α)
    (ordered : rows.Pairwise (fun x y => rank x < rank y)) (one : α → Option (List β))
    (miss : ∀ x ∈ rows, ¬ (a.available x ∧ b.available x) → one x = some []) :
    let l := a.candidates rank rows
    let r := b.candidates rank rows
    (shorter l r).length = min l.length r.length ∧
      ((shorter l r).mapM one).map List.flatten = (rows.mapM one).map List.flatten := by
  dsimp only [shorter]
  split
  · rename_i h
    exact ⟨(min_eq_right (Nat.le_of_lt h)).symm,
      b.traversal rank rows ordered one (fun x mem no => miss x mem (fun pair => no pair.2))⟩
  · rename_i h
    exact ⟨(min_eq_left (Nat.le_of_not_gt h)).symm,
      a.traversal rank rows ordered one (fun x mem no => miss x mem (fun pair => no pair.1))⟩

/-- Two occurrences with the same key are still two, and an unkeyed
occurrence in between can be the first to decline. -/
theorem wildcard_control :
    let bucket : Nat → Option (Fin 2) := fun i =>
      if i = 1 then none else if i = 3 then some 1 else some 0
    let rows := [0,1,2,3]
    let hits := probe id (prepare bucket rows) (some (0 : Fin 2))
    let step := fun i : Nat => if i = 1 then none else some [7]
    hits = [0,1,2] ∧ hits.mapM step = none ∧ [0,2].mapM step = some [[7],[7]] := by
  dsimp only
  rw [probe_exact _ _ _ (by decide)]
  decide +kernel

end Mettapedia.Machines.Specialization.ScopedCandidateChoice
