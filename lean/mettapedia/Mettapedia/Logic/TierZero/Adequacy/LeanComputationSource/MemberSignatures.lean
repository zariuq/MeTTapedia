module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrigins

/-!
# Public signatures of all formers and constructors

The declaration at the supplied parameters determines the head and
the table. The membership rule for the selected position then returns
the original signature, including the product over the parameters.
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
open Spec
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.ConstructorTelescopes (displayed)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open RecursorSubstitution (Map apply)
open ArgumentSupply (Supplies specialize)
open ArgumentOwners (Assigned)
open UnseenValues (expr head level)
open ScopedConstructors (Owners Width)
open MotiveTable (member Positions ArgsIn)
open RecursorNames (parameters)
open Elimination (under block)
open GuardedPremises (unit)
open CodedDerivations (Places)

namespace MemberReferences

noncomputable section

open Spec.Revision.BlockNames (Role)
open BlockEnvironment (denote)
open DeclarationOrder (Library)
open GuardedPremises (Facts)
open ContextualAssumptions (Locals)
open LogicRange (Judged)
open UnseenValues (zeroAt)
open ConstructorFormation (Pattern)
open PublicFormation (Stated)
open PublicPage (Page)
open PublicDirectory (Book)
open CallerLevels (Registered owner)
open UnseenValues (headSays saying primitive sameHead)
open Spec.Revision.CanonicalRecursion (display)
open DeclarationOrigins (Origin)

variable {N : Type} {M : Places N} {v : Revision} {r : Request} {t : Revision.Theory}
    {U : Nat} {us vs : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r} {role : Role} {A : Expr} {ci : ConstInfo}

theorem Position.introduce {w : T (Names N) (params U) expr}
    (slot : Position r.d role A) (declared : From (Issued old)
      ⟨params U,context N U,headSays (owner M U a us) (CallerLevels.header page U us)⟩)
    (printed : From (Issued old) ⟨params U,context N U,
      FamilyMember.lookup (owner M U a us) (denote (owner M U a us) (zeroAt noSorts) role)
        (parameters []) (CallerLevels.body page U us) w⟩) :
    From (Issued old) ⟨params U,context N U,
      headSays (denote (owner M U a us) (zeroAt noSorts) role) (saying w primitive)⟩ := by
  have original := DeclarationOrigins.parent (ContextualAssumptions.initial N U) declared (by nofun)
  cases slot with
  | @former i => exact (Origin.former (k := position i) original printed).source
  | @constructorAt j i =>
    exact (Origin.constructorAt (k := position j) (i := position i) original printed).source

variable (known : Registered D a r.d page.policy) (direct : Direct r.d)
    (source : page.src = D.scope M r.d.uvars) (present : (a,page.line) ∈ old)
include known direct source present

theorem at_position (slot : Position r.d role A)
    (size : us.length = r.d.uvars) (wf : HeadDirectory.Good U us) :
    ∃ w, (D.scope M U).write ((Expr.forallTel r.d.params A).instL us) = some w ∧
      From (Issued old) ⟨params U,context N U,
        headSays (denote (owner M U a us) (zeroAt noSorts) role) (saying w primitive)⟩ := by
  have printed := CallerLevels.rendered size direct.plain source U .zero
  rw [NestedDeclaration.text,CallerLevels.base size (fun _ => rfl),DisplayedRecursor.fixed direct.canonical] at printed
  obtain ⟨w,read,atSlot⟩ := lookup (old := old) M direct.plain page.input.header.scope
    (names known U us) size (ps := []) (fun _ => iff_of_false (by nofun) (Nat.not_lt_zero _))
    MotiveTable.Positions.start (Nat.zero_add _) (ContextualAssumptions.initial N U) printed slot
  exact ⟨w,read,slot.introduce (CallerLevels.declared size present wf) atSlot⟩

theorem signature (used : ci ∈ r.base) (size : us.length = ci.uvars) (wf : HeadDirectory.Good U us) :
    ∃ w, (D.scope M U).write (ci.type.instL us) = some w ∧
      From (Issued old) ⟨params U,context N U,
        headSays ((D.scope M U).constantAt ci.name us) (saying w primitive)⟩ := by
  obtain ⟨role,A,slot,found,types,width⟩ := published page direct used
  rw [types,slot.assigned known found U us]
  exact at_position known direct source present slot (size.trans width) wf

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
