module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberSignatures

/-!
# Comparing uses of the same family position

A former has one owner and a constructor has one former. Peeling
these two layers of the source proof exposes exactly the level
comparison of the owner. The forward use needs only that one
published line.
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
open MixedAnswers (Imported)
open HeadComparison (Related)
open JudgmentsWithProofs (exists_interpretation)

variable {N : Type} {M : Places N} {v : Revision} {r : Request} {t : Revision.Theory}
    {U : Nat} {us vs : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r} {role : Role} {A : Expr} {ci : ConstInfo}

theorem Position.related {d : InductDecl} (slot : Position d role A)
    {g h : T (Names N) (params U) head} :
    Related old (context N U) (denote g (zeroAt noSorts) role) (denote h (zeroAt noSorts) role) ↔
      Related old (context N U) g h := by
  cases slot with
  | former =>
    constructor
    · intro seen
      cases seen with | former result => exact result
    · exact fun known => .former known
  | constructorAt =>
    constructor
    · intro seen
      cases seen with
      | data parent => cases parent with | former result => exact result
    · exact fun known => .data (.former known)

variable (known : Registered D a r.d page.policy) (direct : Direct r.d)
include known direct

theorem compare_iff (old : Library N) (used : ci ∈ r.base)
    (left : HeadDirectory.Good U us) (right : HeadDirectory.Good U vs) :
    From (Issued old) ⟨params U,context N U,
      sameHead ((D.scope M U).constantAt ci.name us) ((D.scope M U).constantAt ci.name vs)⟩ ↔
      a ∈ old.map Prod.fst ∧ List.Forall₂ (· ≈ ·) us vs := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨role,A,slot,found,_,_⟩ := published page direct used
  rw [slot.assigned known found U us,slot.assigned known found U vs,
    HeadComparison.exact_at (ContextualAssumptions.initial N U),slot.related,
    ← HeadComparison.exact_at (ContextualAssumptions.initial N U),owner,owner,
    RecursorHeads.agree M C left right]
  simp only [true_and]

theorem imported_iff (source : page.src = D.scope M r.d.uvars) (present : (a,page.line) ∈ old)
    (used : ci ∈ r.base) (left : HeadDirectory.Good U us) (right : HeadDirectory.Good U vs)
    (size : us.length = ci.uvars) :
    Imported old (D.scope M U) (context N U) ci.name us vs (ci.type.instL us) ↔
      List.Forall₂ (· ≈ ·) us vs := by
  constructor
  · rintro ⟨_,_,_,_,same⟩
    have read := same.read M (ContextualAssumptions.initial N U)
      (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
    exact ((compare_iff known direct old used left right).mp read).2
  · intro same
    let single := [(a,page.line)]
    have there : (a,page.line) ∈ single := List.mem_cons_self
    have ordered : (single.map Prod.fst).Nodup := by simp [single]
    have keep : ∀ e ∈ single, e ∈ old := by simpa [single]
    obtain ⟨w,word,said⟩ := signature known direct source there used size left
    have pair := (compare_iff known direct single used left right).mpr ⟨List.mem_map_of_mem there,same⟩
    exact ⟨w,primitive,word,MixedAnswers.observe M ordered keep said,
      MixedAnswers.observe M ordered keep pair⟩

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
