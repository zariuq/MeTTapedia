module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericArguments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeContexts

/-!
# Congruence at a recovered application spine

The known term determines the type at which each replacement must
be compared. Recover that type from a derivation on the original
side, then use agreement of types at the same subject. This also
covers a selector with a result type other than the natural numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypedProjection (Equivalent)
open ReadbackTerms (Entered)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

def Unique (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :=
  ∀ ⦃x A B⦄, Revision.Derives t U s Γ x x A → Revision.Derives t U s Γ x x B →
    Equivalent t U s Γ A B

structure Coherence (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Prop where
  unique : Unique t U s Γ
  formation : ∀ ⦃x A⦄, Revision.Derives t U s Γ x x A → ∃ l, Revision.Derives t U s Γ A A (.sort l)

def Replaces (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (x y : Expr) :=
  ∀ ⦃A⦄, Revision.Derives t U s Γ y y A → Revision.Derives t U s Γ x y A

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g x y z A B : Expr} {P : Name → Prop}

theorem coherent (closed : EnvClosed t.visible t.equations) (types : TypeFormation.Signature t s)
    (issued : Entered .introduced U P t s Γ) (unique : Unique t U s Γ) : Coherence t U s Γ :=
  ⟨unique,fun ⦃_ _⦄ h => TypeFormation.regular closed types issued h⟩

theorem Coherence.natural (ok : Coherence t U s Γ) : NumericArguments.Coherence t U s Γ where
  argument := fun ⦃_ _⦄ num declared => ok.unique num declared
  application := fun ⦃_ _ _ _⦄ _ first second => ok.unique first second

theorem Unique.partial (ok : Unique t U s Γ)
    (domains : ∀ ⦃A B C D⦄, Equivalent t U s Γ (.forallE A B) (.forallE C D) → Equivalent t U s Γ A C)
    (f : Expr) : Domains t U s Γ f :=
  fun _ ⦃_ _ _ _⦄ first second => domains (ok first second)

theorem Replaces.same (x : Expr) : Replaces t U s Γ x x := fun ⦃_⦄ known => known

theorem Coherence.compare (ok : Coherence t U s Γ) (d : Revision.Derives t U s Γ x y A) :
    Replaces t U s Γ x y :=
  fun ⦃_⦄ given => NumericArguments.cast (ok.unique (d.symm.trans d) given) d

theorem Replaces.use (eq : Replaces t U s Γ x y) (given : Revision.Derives t U s Γ y z A) :
    Revision.Derives t U s Γ x z A :=
  (eq (given.trans given.symm)).trans given

theorem Spine.function (chain : Spine t U s Γ (.app g y)) (ok : Coherence t U s Γ) :
    ∃ C D, Revision.Derives t U s Γ g g (.forallE C D) ∧ Revision.Derives t U s Γ y y C := by
  cases chain with
  | bare impossible => exact (impossible _ _ rfl).elim
  | apply _ fn arg => exact ⟨_,_,fn,arg⟩
  | beta body arg =>
    obtain ⟨_,ty⟩ := ok.formation arg
    exact ⟨_,_,.lamDF ty body,arg⟩

theorem Replaces.app (closed : EnvClosed t.visible t.equations) (signature : Signature t s)
    (issued : Entered .introduced U P t s Γ) (ok : Coherence t U s Γ)
    (fn : Replaces t U s Γ f g) (arg : Replaces t U s Γ x y) :
    Replaces t U s Γ (.app f x) (.app g y) := by
  intro T typed
  have chain := (recover closed signature issued typed).1
  obtain ⟨_,_,product,operand⟩ := chain.function ok
  have step := Revision.Derives.appDF (fn product).symm (arg operand).symm
  exact (NumericArguments.cast (ok.unique (step.trans step.symm) typed) step).symm

theorem Replaces.arguments (closed : EnvClosed t.visible t.equations) (signature : Signature t s)
    (issued : Entered .introduced U P t s Γ) (ok : Coherence t U s Γ)
    (fn : Replaces t U s Γ f g) {xs ys : List Expr}
    (args : List.Forall₂ (Replaces t U s Γ) xs ys) :
    Replaces t U s Γ (f.appN xs) (g.appN ys) := by
  induction args generalizing f g with
  | nil => exact fn
  | cons first _ ih => exact ih (fn.app closed signature issued ok first)

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
