module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerRendering
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrimitiveRecursor

/-!
# An issued family declaration at any caller width

Opening the published scheme substitutes levels in its result sort
and block, preserving its elimination and recursion policies. The
substituted block can be read in a separate universe for the motive
even when all of the family's own parameters coincide.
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

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}

def body (page : Page M t v r) (U : Nat) (us : List VLevel) :=
  apply (assignment (LevelFacts.read M U) us r.d.uvars) page.text

def owner (M : Places N) (U : Nat) (a : N) (us : List VLevel) :=
  spine (LevelFacts.read M U) a us

def header (page : Page M t v r) (U : Nat) (us : List VLevel) :=
  declaration (LevelFacts.read M U (r.d.resultLevel.inst us)) (EquationPermission.policy v page.flags)
    (marking r.d) (body page U us)

theorem mode {Γ Δ : List (Ty H Empty)} (σ : Map (Names N) Γ Δ) (v : Spec.Revision)
    (f : Spec.Features) :
    apply σ (EquationPermission.policy v f) = EquationPermission.policy v f := by
  unfold EquationPermission.policy EquationPermission.kind
  cases v <;> cases f.k <;> cases f.large <;> cases f.impredicative <;> rfl

theorem flag {Γ Δ : List (Ty H Empty)} (σ : Map (Names N) Γ Δ) (d : Spec.InductDecl) :
    apply σ (marking d) = marking d := by
  unfold marking
  split <;> rfl

variable (size : us.length = r.d.uvars)
include size

theorem image (page : Page M t v r) (U : Nat) :
    LevelTransport.image (LevelFacts.read M U) us page.header = header page U us := by
  let σ := assignment (LevelFacts.read M U) us r.d.uvars
  change declaration (apply σ (page.src.universeAt r.d.resultLevel))
    (apply σ (EquationPermission.policy v page.flags)) (apply σ (marking r.d)) _ = _
  rw [page.levels,mode,flag]
  exact congrArg (fun l => declaration l (EquationPermission.policy v page.flags)
    (marking r.d) (body page U us)) (ReadbackSpecialization.level M U size _)

theorem declared (present : (a,page.line) ∈ old) (wf : HeadDirectory.Good U us) :
    From (Issued old) ⟨params U,context N U,headSays (owner M U a us) (header page U us)⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  rw [← image size]
  exact TelescopePublication.at_arguments C M page.header present us size wf

variable (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars)
include plain source

theorem rendered (U : Nat) (m : VLevel) :
    NestedDeclaration.text (augment (D.scope M U) us m) r = some (body page U us) := by
  have ok := directory M U size D
  rw [← source] at ok
  exact text ok plain size (fun _ => rfl) m page.written

theorem ready (U : Nat) (a : N) (m : VLevel) :
    MotivePolicy.Ready (augment (D.scope M U) us m) (owner M U a us) (context N U)
      (template (display r.d)) (body page U us) :=
  NestedDeclaration.generic page.input page.external _ _
    (rendered size plain source U m) (PublishedRecursion.fresh N _)

omit size plain source in
theorem major (page : Page M t v r) (old : Library N) (U : Nat) (us : List VLevel)
    {j : Nat} (inside : j < r.d.norig) :
    From (Issued old) ⟨params U,context N U,MajorInputs.ask (body page U us)
      (FieldIndices.Scope.position j)⟩ := by
  have splitAt : PublishedNames.Partition (display r.d) := by
    unfold PublishedNames.Partition
    rw [CanonicalRecursion.ntypes,CanonicalRecursion.norig,CanonicalRecursion.container]
    exact PublishedNames.partition page.input.header
  apply NestedMajor.telescope (ContainerAccess.clean old) (ContainerAccess.levels N U)
    splitAt (types := r.d.types) (CanonicalRecursion.ntypes r.d).symm
    (by rw [CanonicalRecursion.ntypes]; exact inside.trans_le r.d.norig_le_ntypes)
    (src := BlockEnvironment.source r.d page.src) (mark := RowPermissions.marker r)
    (args := r.d.params) (σ := assignment (LevelFacts.read M U) us r.d.uvars) page.written
  intro C origin
  rw [CanonicalRecursion.container,r.d.containerOf_of_lt_norig inside] at origin
  contradiction

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
