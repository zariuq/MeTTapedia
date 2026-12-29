module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDomains
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericLoops

/-!
# Changing a natural argument of an already typed application

An equation gives a typing of a particular call. Its function may
have a dependent result type. Recover the application spine at the
known call and compare types there, before changing the argument.
Even a direct beta redex is covered, since its declared domain can
be formed using the typing of the actual natural argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions (apply₂ Basis relationType case_congr)
open NatLitArith (natE)
open TypedProjection (Equivalent)
open TypedSpine (Signature Spine)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace NumericArguments

def Unary (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f R : Expr) :=
  ∀ ⦃x y z⦄, Revision.Derives t U s Γ x y natE → Revision.Derives t U s Γ (.app f y) z R →
    Revision.Derives t U s Γ (.app f x) z R

def Binary (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f R : Expr) :=
  ∀ ⦃x a y b z⦄, Revision.Derives t U s Γ x a natE → Revision.Derives t U s Γ y b natE →
    Revision.Derives t U s Γ (apply₂ f a b) z R → Revision.Derives t U s Γ (apply₂ f x y) z R

/-- Only the natural argument and an application with a natural
argument need agreement of types. -/
structure Coherence (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Prop where
  argument : ∀ ⦃x A⦄, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ x x A →
    Equivalent t U s Γ natE A
  application : ∀ ⦃f x A B⦄, Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (.app f x) (.app f x) A →
    Revision.Derives t U s Γ (.app f x) (.app f x) B → Equivalent t U s Γ A B

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g x y z A B R : Expr} {P : Name → Prop}

theorem Unary.of_type (fn : Revision.Derives t U s Γ f f (.forallE natE natE)) :
    Unary t U s Γ f natE :=
  fun ⦃_ _ _⦄ input result => (Revision.LiteralFunctions.unary fn input).trans result

theorem Binary.of_type (fn : Revision.Derives t U s Γ f f (relationType R)) : Binary t U s Γ f R :=
  fun ⦃_ _ _ _ _⦄ first second result => (case_congr fn first second).trans result

theorem cast (eqv : Equivalent t U s Γ A B) (terms : Revision.Derives t U s Γ x y A) :
    Revision.Derives t U s Γ x y B := by
  cases eqv with
  | same => exact terms
  | atSort eq => exact .defeqDF eq terms

theorem formed (basis : Basis t U s Γ) (eqv : Equivalent t U s Γ natE A) :
    ∃ l, Revision.Derives t U s Γ A A (.sort l) := by
  cases eqv with
  | same =>
    exact ⟨.succ .zero,.constDF basis.nat ⟨by nofun,by nofun⟩
      (by trivial) (by simp) (by simp) rfl .nil⟩
  | atSort eq => exact ⟨_,eq.symm.trans eq⟩

theorem Coherence.apply (ok : Coherence t U s Γ) (fn : Revision.Derives t U s Γ g f (.forallE A B))
    (arg : Revision.Derives t U s Γ y y A) (input : Revision.Derives t U s Γ x y natE)
    (given : Revision.Derives t U s Γ (.app g y) z R) : Revision.Derives t U s Γ (.app f x) z R := by
  have num := input.symm.trans input
  have step := Revision.Derives.appDF fn (cast (ok.argument num arg) input.symm)
  have change := ok.application num (step.trans step.symm) (given.trans given.symm)
  exact (cast change step).symm.trans given

variable (basis : Basis t U s Γ) (known : Signature t s) (issued : Entered .introduced U P t s Γ)
include basis known issued

theorem Coherence.unary (ok : Coherence t U s Γ) (f R : Expr) : Unary t U s Γ f R := by
  intro x y z input given
  cases (TypedSpine.recover basis.closed known issued given).1 with
  | bare impossible => exact (impossible _ _ rfl).elim
  | apply _ fn arg => exact ok.apply fn arg input given
  | beta body arg =>
    obtain ⟨_,dom⟩ := formed basis (ok.argument (input.symm.trans input) arg)
    exact ok.apply (.lamDF dom body) arg input given

theorem Coherence.binary (ok : Coherence t U s Γ) (f R : Expr) : Binary t U s Γ f R := by
  intro x a y b z first second given
  have chain : Spine t U s Γ ((Expr.app f a).appN [b]) :=
    (TypedSpine.recover basis.closed known issued given).1
  obtain ⟨A,B,fn,arg⟩ := chain.product (by nofun)
  have partialApp := Coherence.unary basis known issued ok f (.forallE A B) first fn
  exact ok.apply partialApp.symm arg second given

end NumericArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
