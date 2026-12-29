module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerPage

/-!
# Registering the three kinds of family constants

Each record has an address and each recursor has a target convention.
The address alone determines the owner, member, or constructor. Its
universe arguments come from the caller.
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
open FamilyFormation.WrittenOut
open Files (Names)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open ReadbackSpecialization (Agrees)
open RecursorSubstitution (Map apply under_apply)
open UnseenValues (expr)
open ScopedConstructors (Owners liftOwners)
open Determined (Telescope)
open CodedDerivations (Places)
open Ordinary (params)
open HeadLevels (spine)
open UnseenValues (head level)
open LevelTransport (assignment)
open PublicDirectory (Book)
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.MotiveTemplate (template)
open PublicPage (Page)
open Ordinary (From context)
open Files (Issued)
open DeclarationOrder (Library)
open UnseenValues (headSays)
open InductiveAdmission (declaration)
open RecursorAdmission (marking)
open JudgmentsWithProofs (exists_interpretation)
open HeadDirectory (Site Target)
open Spec.Revision.BlockNames (Role)
open Spec.Recursors (Policy)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {d : Spec.InductDecl} {p : Policy} {c : _root_.Lean.Name} {role : Role}

structure Registered (D : Book N) (a : N) (d : Spec.InductDecl) (p : Policy) : Prop where
  located : ∀ c role, BlockNames.find c (PublishedNames.entries d) = some role →
    D.address c = (a,.part role)
  placement : ∀ j, D.target a j = if p.large then .first else .fixed

def register (D : Book N) (a : N) (d : Spec.InductDecl) (p : Policy) : Book N := by
  classical
  exact { D with
    address := fun c => match BlockNames.find c (PublishedNames.entries d) with
      | some role => (a,.part role)
      | none => D.address c
    target := fun b j => if b = a then (if p.large then .first else .fixed) else D.target b j }

theorem registered (D : Book N) (a : N) (d : Spec.InductDecl) (p : Policy) :
    Registered (register D a d p) a d p where
  located c _ found := by simp only [register,found]
  placement j := by simp [register]

def vector (p : Policy) (us : List VLevel) (m : VLevel) : Role → List VLevel
  | .recursor _ => IssuedDirectory.arguments p us m
  | _ => us

theorem Registered.call (known : Registered D a d p)
    (found : BlockNames.find c (PublishedNames.entries d) = some role)
    (M : Places N) (U : Nat) (us : List VLevel) (m : VLevel) :
    (D.scope M U).constantAt c (vector p us m role) =
      BlockEnvironment.denote (owner M U a us)
        (LevelFacts.read M U (MotiveSpecialization.target p m)) role := by
  change D.atName M U c _ = _
  rw [Book.atName,known.located _ _ found]
  cases role with
  | member | ctor => rfl
  | recursor j =>
    simp only [vector,HeadDirectory.render,HeadDirectory.order,known.placement,
      IssuedDirectory.arguments,MotiveSpecialization.target]
    cases p.large <;> rfl

theorem recursor (known : Registered D a r.d page.policy) (U : Nat)
    (us : List VLevel) (m : VLevel) {j : Nat} (inside : j < r.d.ntypes) :
    (D.scope M U).constantAt (r.d.recNameOf j) (IssuedDirectory.arguments page.policy us m) =
      BlockEnvironment.denote (owner M U a us)
        (LevelFacts.read M U (MotiveSpecialization.target page.policy m)) (.recursor j) :=
  known.call (PublishedNames.recursor_at (RecursorScope.distinct page) inside) M U us m

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
