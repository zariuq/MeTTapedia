module

public import Mettapedia.Languages.Lean.Spec.Versions.Recursors

/-!
# Recognizing fields and induction hypotheses by their heads

At a minor premise, an induction hypothesis may itself begin with
products. Strip them before testing the head of the result against
the motive variables. An ordinary field may also be a function,
including a dependent one. Its type crossed the motive binders by
weakening, so it cannot have a motive at that position.

The result gives the role and family of every binder of the actual
minor type, with any earlier minor premises already in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.CaseElimination

open Expr
open Recursors (Policy)

def head (n depth : Nat) : Expr → Option Nat
  | .app f _ => head n depth f
  | .bvar i => if depth ≤ i ∧ i < depth + n then some (depth + n - 1 - i) else none
  | _ => none

def motiveAt (n depth : Nat) : Expr → Option Nat
  | .forallE _ b => motiveAt n (depth+1) b
  | t => head n depth t

def roles (n depth : Nat) : Expr → List (Option Nat)
  | .forallE a b => motiveAt n depth a :: roles n (depth+1) b
  | _ => []

private theorem safe_head (n localCount prior : Nat) (e : Expr) :
    head n (localCount + prior) (e.liftN (n + prior) localCount) = none := by
  induction e with
  | app _ _ ih => exact ih
  | bvar i =>
    rw [liftN_bvar,head,ite_eq_right (by split <;> omega)]
  | _ => rfl

theorem field (n localCount prior : Nat) (e : Expr) :
    motiveAt n (localCount + prior) ((e.liftN n localCount).liftN prior localCount) = none := by
  rw [liftN_liftN_merge _ _ _ _ _ (by omega) (by omega)]
  induction e generalizing localCount with
  | forallE u b _ ih =>
    rw [liftN, motiveAt, show localCount + prior + 1 = localCount + 1 + prior by omega]
    exact ih _
  | app f x => exact safe_head n localCount prior (.app f x)
  | bvar i => exact safe_head n localCount prior (.bvar i)
  | _ => rfl

private theorem telescopes (n : Nat) (ds : List Expr) (b : Expr) (i j k l depth : Nat) :
    motiveAt n depth (((forallTel ds b).liftN i j).liftN k l) =
    motiveAt n (depth + ds.length) ((b.liftN i (j + ds.length)).liftN k (l + ds.length)) := by
  induction ds generalizing j l depth with
  | nil => rfl
  | cons a ds ih =>
    rw [forallTel, liftN, liftN, motiveAt, ih, List.length_cons]
    simp only [Nat.add_assoc, Nat.add_comm 1]

private theorem at_application (n depth : Nat) (f a : Expr) :
    motiveAt n depth (.app f a) = head n depth f := rfl

private theorem at_spine (n depth : Nat) (h : Expr) (args : List Expr) :
    head n depth (h.appN args) = head n depth h := by
  induction args generalizing h with
  | nil => rfl
  | cons a args ih => rw [appN_cons, ih, head]

/-- The extra products of a higher-order recursive argument and
both kinds of intervening binders contribute to the index. -/
theorem hypothesis (d : InductDecl) (p : Policy) (nf i prior : Nat)
    (r : Nat × List Expr × Nat × List Expr) (bound : r.2.2.1 < d.ntypes) :
    motiveAt d.ntypes (nf + i + prior)
      (((p.recursiveField d false nf r).liftN i).liftN prior (nf + i)) =
      some r.2.2.1 := by
  obtain ⟨pos, xs, j, args⟩ := r
  change j < d.ntypes at bound
  simp only [Policy.recursiveField, Bool.false_eq_true, ite_false]
  rw [telescopes, liftN, liftN, at_application, liftN_appN, liftN_appN, at_spine,
    liftN_bvar, liftN_bvar]
  simp only [length_liftTel, List.length_map, Nat.zero_add]
  rw [ite_eq_right (by split <;> omega), ite_eq_right (by omega), head, ite_eq_left (by omega)]
  congr 1
  omega

theorem field_list (n prior : Nat) (xs : List Expr) (k : Nat) (tail : Expr) :
    roles n (k + prior) ((forallTel (liftTel n k xs) tail).liftN prior k) =
    List.replicate xs.length none ++
      roles n (k + xs.length + prior) (tail.liftN prior (k + xs.length)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    rw [liftTel, forallTel, liftN, roles, field,
      show k + prior + 1 = k + 1 + prior by omega, ih, List.length_cons,
      List.replicate_succ, List.cons_append, show k + 1 + xs.length = k + (xs.length + 1) by omega]

theorem answer_list (d : InductDecl) (p : Policy) (nf prior : Nat)
    (rs : List (Nat × List Expr × Nat × List Expr)) (i : Nat) (tail : Expr)
    (bound : ∀ r ∈ rs, r.2.2.1 < d.ntypes) :
    roles d.ntypes (nf+i+prior) ((forallTel (indepTel i
      (rs.map (p.recursiveField d false nf))) tail).liftN prior (nf+i)) =
    rs.map (fun r => some r.2.2.1) ++
      roles d.ntypes (nf+i+rs.length+prior) (tail.liftN prior (nf+i+rs.length)) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, indepTel, forallTel, liftN, roles, hypothesis d p nf i prior r
      (bound r List.mem_cons_self), show nf+i+prior+1 = nf+(i+1)+prior by omega,
      show nf+i+1 = nf+(i+1) by omega,
      ih _ (fun z hz => bound z (List.mem_cons_of_mem _ hz)),
      List.map_cons, List.cons_append, List.length_cons,
      show nf+(i+1)+rs.length = nf+i+(rs.length+1) by omega]

/-- No test on the surface name, number of arguments or result
universe of a field is needed. The classifier returns the original
field segment and exactly the recursive targets in constructor order. -/
theorem minor_roles {d : InductDecl} (p : Policy) (j prior : Nat) (c : Constructor)
    (wf : d.FieldsScoped d.nparams c.fields) :
    roles d.ntypes prior ((p.minor d j c).liftN prior) =
      List.replicate c.fields.length none ++
      (InductDecl.recFields c.fields).map (fun r => some r.2.2.1) := by
  dsimp only [Policy.minor]
  rw [forallTel_append]
  have front := field_list d.ntypes prior (c.fields.map fun f => p.liftLevels d f.type) 0
  simp only [Nat.zero_add, List.length_map] at front
  rw [front]
  have rest := answer_list d p c.fields.length prior (InductDecl.recFields c.fields) 0
  simp only [Nat.add_zero] at rest
  rw [rest _ (fun _ hr => (InductDecl.Scoped.recField wf hr).2.1)]
  simp only [liftN, roles, List.append_nil]

namespace CaseControls

/-- A function returning a local bound by the function itself can be
confused with a recursive result if its binder depth is forgotten. -/
theorem bound_head :
    motiveAt 2 0 (.forallE (.sort .zero) (.bvar 0)) = none ∧
    motiveAt 2 0 (.forallE (.sort .zero) (.bvar 1)) = some 1 ∧
    motiveAt 2 0 (.forallE (.sort .zero) (.bvar 2)) = some 0 := by decide

end CaseControls
end Mettapedia.Languages.Lean.Spec.CaseElimination
