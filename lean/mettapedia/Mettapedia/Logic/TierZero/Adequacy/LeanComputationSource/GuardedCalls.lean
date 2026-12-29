module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalDivision
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticTyping
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueNumbers
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Interpreting a conditional premise at given arguments

A fresh source variable receives a reference local definition.
The source is still given only the type lookup. A proof of the guard
at the actual arguments is transported to the local variables, then
the branch can be read under that guard. Instantiating the two local
definitions removes them from the conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open FamilyFormation
open Articles (Judged)
open UnseenValues (expr convert)
open FieldIndices (Scope)
open Elimination (inside)
open GuardedPremises (Facts)
open Mettapedia.Languages.Lean
open Spec (Expr LocalDecl Revision)
open Spec.Revision (Theory)
open Spec.Revision.LiteralFunctions (Basis)
open Spec.NatLitArith (natE)
open Files (Names)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word reading)
open ValueNumbers (Family Pair)
open _root_.Lean (DefinitionSafety)

namespace ValueOperations

noncomputable section

structure Stable {N : Type} {U : Nat} (R : Book N U) : Prop where
  introduced : R.rule = .introduced
  signature : TypedSpine.Signature R.theory R.safety
  agreement : ∀ Γ, ReadbackTerms.Entered .introduced U R.names R.theory R.safety Γ →
    NumericArguments.Coherence R.theory U R.safety Γ ∨
      CommonCalls.ShapeSupport R.theory U R.safety R.names

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {t : Theory} {s : DefinitionSafety}
    {a b w : TermAt N Ω} {A x y z : Expr}

theorem Stable.unary (stable : Stable R) (ok : Family R i)
    (ctx : R.Context env hs Γ (reading R other)) (f B : Expr) :
    NumericArguments.Unary R.theory U R.safety Γ f B := by
  have issued := ctx.entered
  rw [stable.introduced] at issued
  rcases stable.agreement Γ issued with old | model
  · exact NumericArguments.Coherence.unary ok.installed.basis stable.signature issued old f B
  · exact (model.numerical issued ok.installed.family (As := [natE]) (by simp)).unary ok.installed.closed

theorem Stable.binary (stable : Stable R) (ok : Family R i)
    (ctx : R.Context env hs Γ (reading R other)) (f B : Expr) :
    NumericArguments.Binary R.theory U R.safety Γ f B := by
  have issued := ctx.entered
  rw [stable.introduced] at issued
  rcases stable.agreement Γ issued with old | model
  · exact NumericArguments.Coherence.binary ok.installed.basis stable.signature issued old f B
  · exact (model.numerical issued ok.installed.family (As := [natE,natE]) (by simp)).binary ok.installed.closed

theorem assign (ctx : R.Context env hs Γ (reading R other))
    (ty : Word R.places other U R.names env a A) (given : Revision.Derives R.theory U R.safety Γ x x A) :
    R.Context env.push (inside hs a) (.ldecl A x :: Γ) (reading R other) :=
  ⟨ctx.toState.assign ty x,.defined ctx.entered given,ctx.guards.inside ctx.locals _ _⟩

theorem parameter (ctx : R.Context env hs Γ (reading R other))
    (ty : Word R.places other U R.names env a A)
    (fn : Revision.Derives R.theory U R.safety Γ x x (.forallE A y)) :
    R.Context env.push (inside hs a) (.cdecl A :: Γ) (reading R other) :=
  ⟨ctx.toState.bind ty,.domain ctx.entered fn,ctx.guards.inside ctx.locals _ _⟩

theorem assuming (ok : Family R i) (ctx : R.Context env hs Γ (reading R other))
    (given : Pair R other env Γ a b w) :
    R.Context env (convert a b w :: hs) Γ (reading R other) :=
  ⟨ctx.toState.guard a b w,ctx.entered,ctx.guards.guard ok.installed.closed given⟩

abbrev supplied (Γ : List LocalDecl) (x y : Expr) :=
  LocalDecl.ldecl natE y.lift :: .ldecl natE x :: Γ

theorem arguments (ok : Family R i) (ctx : R.Context env hs Γ (reading R other))
    (ty : Word R.places other U R.names env a natE)
    (first : Revision.Derives R.theory U R.safety Γ x x natE)
    (second : Revision.Derives R.theory U R.safety Γ y y natE) :
    R.Context env.push.push (inside (inside hs a) (Elimination.under a)) (supplied Γ x y) (reading R other) :=
  assign (assign ctx ty first) ty.lift (second.weak ok.installed.closed (.ldecl natE x))

theorem outer (ok : Basis t U s Γ) (x y : Expr) :
    Revision.Derives t U s (supplied Γ x y) (.bvar 1) x.lift.lift natE := by
  have atZero : Revision.Derives t U s (.ldecl natE x :: Γ) (.bvar 0) x.lift natE := .bvarZeta .zero
  exact atZero.weak ok.closed _

theorem inner (x y : Expr) :
    Revision.Derives t U s (supplied Γ x y) (.bvar 0) y.lift.lift natE :=
  .bvarZeta .zero

def lower (e x y : Expr) := (e.inst y.lift).inst x

theorem lower_lift (w x y : Expr) : lower w.lift.lift x y = w := by
  rw [lower,Expr.inst_lift_self,Expr.inst_lift_self]

theorem lower_outer (x y : Expr) : lower (.bvar 1) x y = x := by
  change x.liftN 0 = _
  rw [Expr.liftN_zero]

theorem lower_inner (x y : Expr) : lower (.bvar 0) x y = y := by
  change (y.lift.liftN 0).inst x = _
  rw [Expr.liftN_zero,Expr.inst_lift_self]

theorem lower_app (g a x y : Expr) : lower (.app g a) x y = .app (lower g x y) (lower a x y) := rfl

theorem lower_const (n : _root_.Lean.Name) (ls : List Lean4Lean.VLevel) (x y : Expr) :
    lower (.const n ls) x y = .const n ls := rfl

theorem discharge {l r T : Expr} (ok : Basis t U s Γ)
    (first : Revision.Derives t U s Γ x x natE) (second : Revision.Derives t U s Γ y y natE)
    (value : Revision.Derives t U s (supplied Γ x y) l r T) :
    Revision.Derives t U s Γ (lower l x y) (lower r x y) (lower T x y) :=
  (value.inst_ldecl ok.closed (second.weak ok.closed (.ldecl natE x))).inst_ldecl ok.closed first

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
