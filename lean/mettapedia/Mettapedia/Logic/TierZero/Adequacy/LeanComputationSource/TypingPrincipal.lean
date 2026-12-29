module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDeclared

/-!
# The type of a partially applied declaration

A variable or a visible constant has a fixed type before conversion.
Product inversion propagates this fact along its own telescope. It
does not require a separate type uniqueness result for the arguments,
and it is local to the context of the application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open ProjectionWalk (Parameters)

namespace TypeGeneration

open ReadbackTerms (Entered)
open TypedSpine (DeclaredDomains)

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {f A B T : Expr}
    {P : Name → Prop} {n : Name} {ci : ConstInfo} {ls : List VLevel} {xs : List Expr}

def Splits (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :=
  ∀ ⦃A B C D⦄, Path t U s Γ (.forallE A B) (.forallE C D) →
    Path t U s Γ A C ∧ Path t U s (.cdecl A :: Γ) B D

def Principal (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f T : Expr) :=
  ∀ ⦃A⦄, Revision.Derives t U s Γ f f A → Path t U s Γ T A

variable (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
include ok ctx

theorem Principal.constant (hit : t.visible.lookup n = some ci) :
    Principal t U s Γ (.const n ls) (ci.type.instL ls) :=
  fun ⦃_⦄ typed => (ok.constant ctx hit typed).2.2.2.2

theorem Principal.variableAt (lookup : LocalTyLookup Γ i A) :
    Principal t U s Γ (.bvar i) A := by
  intro T typed
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape with
  | variableAt other =>
    obtain rfl := one_type lookup other
    exact path

variable (products : Splits t U s Γ)
include products

theorem Principal.apply (p : Principal t U s Γ f (.forallE A B)) (x : Expr) :
    Principal t U s Γ (.app f x) (B.inst x) := by
  intro T typed
  obtain ⟨_,_,fn,arg,path⟩ := ok.application ctx typed
  obtain ⟨domain,body⟩ := products (p fn)
  exact (body.fill ok.closed (domain.symm.cast arg)).trans path

theorem Principal.spine (p : Principal t U s Γ f T) (walk : Parameters T xs A) :
    Principal t U s Γ (f.appN xs) A := by
  induction walk generalizing f with
  | start => exact p
  | apply _ ih => exact ih (p.apply ok ctx products _)

theorem Principal.domains (p : Principal t U s Γ f T) : DeclaredDomains t U s Γ f T := by
  intro _ _ _ _ _ inputs _ other
  exact (products (p.spine ok ctx products inputs other)).1

theorem Generation.declared (hit : t.visible.lookup n = some ci) :
    DeclaredDomains t U s Γ (.const n ls) (ci.type.instL ls) :=
  Principal.domains ok ctx products (Principal.constant ok ctx hit)

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
