module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingShape

/-!
# Weakening and substitution of structural typings

The whole transport is shared. Insertion sends every variable to
another lookup. Substitution can expose the outer constructor of
the argument, whose structural typing is used exactly in that case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives ContextAction)
open _root_.Lean (DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {A v x : Expr} {o : ContextAction} {k : Nat}
    (closed : EnvClosed t.visible t.equations)
include closed

theorem Generated.transport (h : Generated t U s Γ x A)
    {R : Nat → List LocalDecl → List LocalDecl → Prop}
    (laws : o.Supports t U s R) (act : R k Γ Δ)
    (vars : ∀ i B, LocalTyLookup Γ i B → Generated t U s Δ (o.term k (.bvar i)) (o.term k B)) :
    Generated t U s Δ (o.term k x) (o.term k A) := by
  obtain ⟨B,shape,path⟩ := h
  have move : Path t U s Δ (o.term k B) (o.term k A) := by
    refine path.map _ ?_
    intro X Y l edge
    have moved := edge.transport closed laws act
    rw [o.sort] at moved
    exact ⟨_,moved⟩
  refine Generated.follow ?_ move
  cases shape with
  | variableAt atVar => exact vars _ _ atVar
  | sort wf =>
    rw [o.sort,o.sort]
    exact (Shape.sort wf).generated
  | constant hit safe scope valid left size eq =>
    rw [o.const,o.closed k ((closed.type_closed hit).instL _)]
    exact (Shape.constant hit safe scope valid left size eq).generated
  | apply fn arg =>
    have function := fn.transport closed laws act
    rw [o.pi] at function
    rw [o.app,o.put]
    exact (Shape.apply function (arg.transport closed laws act)).generated
  | lambda domain body =>
    rw [o.lam,o.pi]
    apply Shape.generated
    apply Shape.lambda
    · simpa only [o.sort] using domain.transport closed laws act
    · exact body.transport closed laws (laws.under _ act)
  | product domain body =>
    rw [o.pi,o.sort]
    apply Shape.generated
    apply Shape.product
    · simpa only [o.sort] using domain.transport closed laws act
    · simpa only [o.sort,ContextAction.localDecl] using body.transport closed laws (laws.under _ act)
  | define domain value body =>
    have ty := domain.transport closed laws act
    rw [o.sort] at ty
    rw [o.letE,o.put]
    exact (Shape.define ty (value.transport closed laws act)
      (body.transport closed laws (laws.under _ act))).generated
  | projection pick =>
    rw [o.proj]
    exact (Shape.projection (pick.transport closed laws act)).generated
  | number _ hit =>
    rw [o.lit,o.const]
    exact (Shape.number _ hit).generated
  | text _ rev hit =>
    rw [o.lit,o.const]
    exact (Shape.text _ rev hit).generated

theorem Generated.shift (h : Generated t U s Γ x A) (d : LocalDecl) :
    Generated t U s (d :: Γ) x.lift A.lift := by
  have laws : (ContextAction.insert 1).Supports t U s (LiftCtx 1) := {
    under d w := by cases d <;> exact w.succ
    variableAt w var := .bvar (LocalTyLookup.weakN w var)
    valueAt w val := .bvarZeta (LocalValLookup.weakN w val) }
  exact h.transport closed laws (LiftCtx.one (d := d)) fun _ _ atVar =>
    (Shape.variableAt (LocalTyLookup.weakN LiftCtx.one atVar)).generated

theorem Generated.outside (h : Generated t U s [] x A)
    (term : x.ClosedN 0) (ty : A.ClosedN 0) (Γ : List LocalDecl) : Generated t U s Γ x A := by
  induction Γ with
  | nil => exact h
  | cons d _ ih =>
    have step := ih.shift closed d
    rwa [Expr.lift,Expr.lift,term.liftN_eq (Nat.le_refl 0),ty.liftN_eq (Nat.le_refl 0)] at step

theorem Generated.fill (h : Generated t U s (d :: Γ) x A)
    (fits : Revision.Supplies t U s Γ v d) (arg : Generated t U s Γ v d.type) :
    Generated t U s Γ (x.inst v) (A.inst v) := by
  have laws : (ContextAction.supply v).Supports t U s (InstCtx Γ d v) := {
    under d w := by cases d <;> exact w.succ
    variableAt w var := (fits.lookups closed w).1 var
    valueAt w val := (fits.lookups closed w).2 val }
  refine h.transport closed laws InstCtx.zero ?_
  intro i B atVar
  change Generated _ _ _ _ ((Expr.bvar i).inst v) (B.inst v)
  cases atVar with
  | zeroC | zeroL =>
    rw [Expr.inst_bvar_self,Expr.liftN_zero,Expr.inst_lift_self]
    exact arg
  | succ prior =>
    rw [Expr.inst_bvar_succ,Expr.inst_lift_self]
    exact (Shape.variableAt prior).generated

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
