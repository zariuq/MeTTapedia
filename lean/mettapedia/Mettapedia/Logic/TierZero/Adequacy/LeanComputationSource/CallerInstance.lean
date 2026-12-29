module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerRoles

/-!
# Internal recursor names at a caller

The internal signature is generated with a formal motive slot.
Public signature spelling ignores that slot when elimination is
small. Every enabled recursive call follows the policy of the
published record, including legacy small elimination.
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
open Spec.Recursors (Policy)
open Spec.SignatureSupport (recursors)
open Spec.Revision.BlockNames (Role)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {c : _root_.Lean.Name} {role : Role}

theorem projected {d : Spec.InductDecl} (size : us.length = d.uvars)
    (p : Policy) (m : VLevel) :
    (MotiveSpecialization.arguments (display d) p (motive d.uvars)).map
      (VLevel.inst (us ++ [m])) = IssuedDirectory.arguments p us m := by
  change (MotiveSpecialization.arguments d p _).map _ = _
  unfold MotiveSpecialization.arguments IssuedDirectory.arguments
  split
  · rw [List.map_cons,last size,leading size]
  · exact leading size m

theorem destination (M : Places N) (D : Book N) (U : Nat) {n : Nat}
    (size : us.length = n) (p : Policy) (m : VLevel) :
    (augment (D.scope M U) us m).universeAt (MotiveSpecialization.target p (motive n)) =
      LevelFacts.read M U (MotiveSpecialization.target p m) := by
  unfold MotiveSpecialization.target
  split
  · exact target _ size m
  · rfl

variable (known : Registered D a r.d page.policy) (size : us.length = r.d.uvars)
include known size

theorem resolves (U : Nat) (m l : VLevel) {d : Spec.InductDecl} (width : d.uvars = r.d.uvars)
    (found : BlockNames.find c (PublishedNames.entries r.d) = some role)
    (permitted : ∀ i, role = .recursor i → d.largeElim = page.policy.large) :
    let B := augment (D.scope M U) us m
    B.constantAt c (MotiveInstance.vector d l role) =
      BlockEnvironment.denote (owner M U a us) (B.universeAt (BlockNames.target d l)) role := by
  dsimp only
  have atCall := known.call found M U us (l.inst (us ++ [m]))
  cases role with
  | member j =>
    rw [MotiveInstance.member,width]
    change (D.scope M U).constantAt c ((VLevel.params r.d.uvars).map (VLevel.inst (us ++ [m]))) = _
    rw [leading size]
    exact atCall
  | ctor j i =>
    rw [MotiveInstance.constructor,width]
    change (D.scope M U).constantAt c ((VLevel.params r.d.uvars).map (VLevel.inst (us ++ [m]))) = _
    rw [leading size]
    exact atCall
  | recursor j =>
    rw [MotiveInstance.recursor,BlockNames.pull,BlockNames.target,width,permitted j rfl]
    change (D.scope M U).constantAt c ((if page.policy.large then l :: VLevel.params r.d.uvars
      else VLevel.params r.d.uvars).map (VLevel.inst (us ++ [m]))) = _
    cases large : page.policy.large <;>
      simp only [large,vector,IssuedDirectory.arguments,MotiveSpecialization.target,
        Bool.false_eq_true,ite_true,ite_false,List.map_cons,leading size] at atCall ⊢ <;> exact atCall

theorem choose (U : Nat) (m l : VLevel) {d : Spec.InductDecl} (width : d.uvars = r.d.uvars)
    (entries : PublishedNames.entries d = PublishedNames.entries r.d)
    (c : _root_.Lean.Name) (permitted : c ∈ recursors r.d → d.largeElim = page.policy.large)
    (ls : List VLevel) :
    let B := augment (D.scope M U) us m
    MotiveInstance.choose B (owner M U a us) l d c ls = B.constantAt c ls := by
  classical
  dsimp only
  rw [MotiveInstance.choose,entries]
  cases found : BlockNames.find c (PublishedNames.entries r.d) with
  | none => rfl
  | some role =>
    simp only
    split
    · subst ls
      symm
      apply resolves known size U m l width found
      intro i eq
      subst role
      obtain ⟨hit,rfl⟩ := (PublishedNames.recursor_iff (RecursorScope.distinct page)).mp found
      exact permitted (List.mem_map.mpr ⟨i,List.mem_range.mpr hit,rfl⟩)
    · rfl

theorem outside (U : Nat) (m l : VLevel) :
    let B := augment (D.scope M U) us m
    RecursorScope.Outside (recursors r.d)
      (MotiveInstance.actual B (owner M U a us) l (template (display r.d))) B := by
  exact ⟨rfl,rfl,fun c clean => funext (choose known size U m l (d := template (display r.d))
    rfl (PublishedNames.template r.d) c
    (fun h => (clean h).elim)),rfl,rfl⟩

theorem actual (U : Nat) (m l : VLevel) (active : page.policy.computes = true) :
    let B := augment (D.scope M U) us m
    MotiveInstance.actual B (owner M U a us) l (RecursiveScope.shape v r.d) = B := by
  intro B
  have eq : MotiveInstance.choose B (owner M U a us) l (RecursiveScope.shape v r.d) = B.constantAt :=
    funext fun c => funext (choose known size U m l (RecursiveScope.arity v r.d)
      (RecursiveScope.entries v r.d) c (fun _ => RecursiveScope.large page active))
  rw [MotiveInstance.actual,eq]
  rfl

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
