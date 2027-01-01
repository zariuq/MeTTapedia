module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedProjection

/-!
# An observer that ignores a dependent tail

A family may take more arguments after a type parameter. When the
remaining product ends in a sort, any type at that sort gives a
method constant in all the later arguments. Both the telescope and
the arguments can depend on the type parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)
open ProjectionWalk (Through)
open TypedProjection (Typed)

inductive Returns (t : Theory) (U : Nat) (s : DefinitionSafety) (v : VLevel) :
    List LocalDecl → Expr → Prop
  | stop {Γ} : Returns t U s v Γ (.sort v)
  | more {Γ A B u} : Revision.Derives t U s Γ A A (.sort u) →
      Returns t U s v (.cdecl A :: Γ) B → Returns t U s v Γ (.forallE A B)

def ignore : Expr → Expr → Expr
  | .forallE A B, x => .lam A (ignore B x.lift)
  | _, x => x

variable {t : Theory} {U k : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {v : VLevel} {x y T S a : Expr} {args : List Expr}
    (closed : EnvClosed t.visible t.equations)

local notation "J" => Revision.Derives t U s

theorem Returns.inst (tail : Returns t U s v Γ T) (x a : Expr) (k : Nat) :
    (ignore T x).inst a k = ignore (T.inst a k) (x.inst a k) := by
  induction tail generalizing x k with
  | stop => rfl
  | more _ _ ih =>
    simp only [ignore,Expr.inst,ih,Expr.lift,Expr.liftN_inst_lo x a 1 0 k (Nat.zero_le _)]

include closed in
theorem Returns.supply {base : List LocalDecl} {d : LocalDecl} (tail : Returns t U s v Γ T)
    (arg : Revision.Supplies t U s base a d) (subst : InstCtx base d a k Γ Δ) :
    Returns t U s v Δ (T.inst a k) := by
  induction tail generalizing Δ k with
  | stop => exact .stop
  | @more Γ A B u domain _ ih =>
    exact .more (u := u) (domain.supply closed arg subst) (ih (subst.succ (d := .cdecl A)))

include closed in
theorem Returns.method (tail : Returns t U s v Γ T) (answer : J Γ x x (.sort v)) :
    J Γ (ignore T x) (ignore T x) T := by
  induction tail generalizing x with
  | stop => exact answer
  | more domain _ ih => exact .lamDF domain (ih (answer.weak closed _))

theorem at_arguments (same : J Γ x y T) (walk : Through (Typed t U s Γ) k T args S) :
    J Γ (x.appN args) (y.appN args) S := by
  induction walk generalizing x y with
  | stop => exact same
  | enter input _ ih => exact ih (.appDF same input)

include closed in
theorem Returns.value (tail : Returns t U s v Γ T) (answer : J Γ x x (.sort v))
    (walk : Through (Typed t U s Γ) k T args (.sort v)) :
    J Γ ((ignore T x).appN args) x (.sort v) := by
  induction args generalizing T k with
  | nil => cases walk; exact answer
  | cons a args ih =>
    cases walk with
    | @enter _ A B _ _ _ typed rest =>
      cases tail with
      | more _ inner =>
        have step := Revision.Derives.beta (inner.method closed (answer.weak closed _)) typed
        rw [inner.inst,Expr.lift,Expr.inst_lift_self] at step
        exact (at_arguments step rest).trans (ih (inner.supply closed (d := .cdecl A) typed .zero) rest)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation
