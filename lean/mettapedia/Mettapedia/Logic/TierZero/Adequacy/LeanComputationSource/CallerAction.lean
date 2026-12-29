module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NameTransport
public import Mettapedia.OSLF.Syntax.OpenAssignmentChange

/-!
# Changing a library alphabet while opening a telescope

A change of external names and a substitution of bound variables
act independently. The same action therefore covers moving a line
between libraries and specializing its parameters in a caller.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Mettapedia.OSLF.Binding (Var)
open FamilyFormation.WrittenOut (T)
open Files (Names)
open FieldIndices (Scope)
open UnseenValues (expr)
open RecursorSubstitution (Map)
open Mettapedia.OSLF.Binding
open ContextualFamily.OpenAssignment (along act act_along act_rename rename_act)
open JudgmentsWithProofs (asConstants act_asConstants)
open GuardedPremises (empty unit)

namespace CallerLevels

noncomputable section

structure Change (K N : Type) (Γ Δ : List (Ty H Empty)) where
  names : K → N
  slots : Map (Names N) Γ Δ

namespace Change

variable {K N : Type} {Γ Δ Ω : List (Ty H Empty)} {s t : Ty H Empty}

def transport (f : K → N) (x : T (Names K) Γ s) : T (Names N) Γ s :=
  along (e := (Names N).arity) f x

def apply (σ : Change K N Γ Δ) (x : T (Names K) Γ s) : T (Names N) Δ s :=
  RecursorSubstitution.apply σ.slots (transport σ.names x)

def extend (σ : Change K N Γ Δ) : Change K N (expr :: Γ) (expr :: Δ) :=
  ⟨σ.names,RecursorSubstitution.push σ.slots⟩

def same (σ : Map (Names N) Γ Δ) : Change N N Γ Δ := ⟨id,σ⟩

def renameTo (f : K → N) (Γ : List (Ty H Empty)) : Change K N Γ Γ :=
  ⟨f,unit (Names N)⟩

theorem action (σ : Change K N Γ Δ) (x : T (Names K) Γ s) :
    apply σ x = act (NameTransport.imageOf σ.names) (empty _) σ.slots x := by
  refine (act_asConstants (empty (Names N)) σ.slots (transport σ.names x)).symm.trans ?_
  exact act_along σ.names asConstants (empty (Names N)) σ.slots x

theorem fixed (σ : Map (Names N) Γ Δ) (x : T (Names N) Γ s) :
    apply (same σ) x = RecursorSubstitution.apply σ x := by
  rw [action]
  exact act_asConstants (empty (Names N)) σ x

theorem direct (f : K → N) (x : T (Names K) Γ s) :
    apply (renameTo f Γ) x = transport f x :=
  bind_id _

theorem moved (f : K → N) (S : Files.Says K) :
    NameTransport.move f S = transport f S := by
  rw [← direct,action]
  have eq : unit (Names N) (Δ := []) = empty (Names N) :=
    funext fun _ => funext fun v => nomatch v
  change act (NameTransport.imageOf f) (unit (Names N)) (empty _) S =
    act (NameTransport.imageOf f) (empty _) (unit (Names N)) S
  rw [eq]

theorem transport_rename (f : K → N) (ρ : FamilyIndices.R (Names K) Γ Δ) (x : T (Names K) Γ s) :
    transport f (Mettapedia.OSLF.Binding.rename ρ x) =
      Mettapedia.OSLF.Binding.rename (S := ParametricSource.ParameterTerms Articles.Terms (Names N))
        ρ (transport f x) := by
  simp only [← direct,action,act_rename]
  refine Eq.trans ?_ (rename_act (NameTransport.imageOf f) (empty (Names N)) (unit (Names N)) ρ x).symm
  refine congrArg (fun δ => act (NameTransport.imageOf f) δ (fun s i => .var (ρ s i)) x) ?_
  exact funext fun _ => funext fun v => nomatch v

theorem under_apply (σ : Change K N Γ Δ) (x : T (Names K) Γ s) :
    apply σ.extend (Elimination.under x) = Elimination.under (apply σ x) := by
  unfold apply extend Elimination.under weaken
  rw [transport_rename]
  exact RecursorSubstitution.under_apply σ.slots _

end Change

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
