module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberPairs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFamilies

/-!
# Receiving the entire public record list

Base entries use the header-stage typing derivations. The recursor
entries are formed after the base. Both sets remain available after
any extension preserving the public theory.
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
open IndependentWitnesses (Entry Piece)
open MixedAnswers (Imported)
open RecursorDeployment (Extension)

variable {N : Type} {M : Places N} {v : Revision} {r : Request} {t : Revision.Theory}
    {U : Nat} {us vs : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r} {role : Role} {A : Expr} {ci : ConstInfo}
    {α : AxiomPolicy} {intermediate later : Theory}

variable {page : Page M t .v438 r}

theorem visible (release : Extension α r .v438 t intermediate) (used : ci ∈ r.records) :
    intermediate.visible.lookup ci.name = some ci := by
  cases release with
  | @revised prior valid basis =>
    have view : (addFamily prior r).revision = .v438 := valid.revision
    have read := Env.lookup_foldl_extend_of_mem (E := prior.env) basis.distinct used
    rw [Theory.visible,view]
    exact (Env.lookup_hideProofs read).trans (congrArg some (TypeFormation.public_flags basis.shape used).1)

theorem entry (page : Page M t .v438 r) (release : Extension α r .v438 t intermediate)
    (safe : r.isUnsafe = false) (more : Grows intermediate later) (used : ci ∈ r.base)
    (left : HeadDirectory.Good U us) (right : HeadDirectory.Good U vs)
    (size : us.length = ci.uvars) (same : List.Forall₂ (· ≈ ·) us vs) :
    Entry later U .safe ci.name us vs ci := by
  have member : ci ∈ r.records := List.mem_append_left _ used
  obtain ⟨_,unsafeAt,partialAt,_⟩ := TypeFormation.public_flags page.input.shape member
  have allowed : constAllowed .safe ci := by simp [constAllowed,unsafeAt,partialAt,safe]
  rw [page.input.shape.1] at used
  obtain ⟨_,typed⟩ := TypeFormation.header_type page.input.header used
  have levels := ((typed.forget (fun _ => page.input.header.closed)).levelScope (by simp)).1
  exact ⟨more.visible.lookup (visible release member),allowed,levels,left,right,size,same⟩

variable (known : Registered D a r.d page.policy) (direct : Direct r.d)
    (source : page.src = D.scope M r.d.uvars) (present : (a,page.line) ∈ old)
include known direct source present

theorem records (used : ci ∈ r.records) (left : HeadDirectory.Good U us) (right : HeadDirectory.Good U vs)
    (first : us.length = ci.uvars) (last : vs.length = ci.uvars) :
    Imported old (D.scope M U) (context N U) ci.name us vs (ci.type.instL us) ↔
      List.Forall₂ (· ≈ ·) us vs := by
  rcases List.mem_append.mp used with base | recursor
  · exact imported_iff known direct source present base left right first
  refine ⟨?_,CallerLevels.at_record known direct.plain source present direct.canonical recursor left right first⟩
  rintro ⟨_,_,_,_,same⟩
  obtain ⟨j,inside,rfl⟩ := CallerLevels.record_at page recursor
  have read := same.read M (ContextualAssumptions.initial N U)
    (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  exact ((CallerLevels.compare_iff known inside old left right first last).mp read).2

theorem paired (release : Extension α r .v438 t intermediate) (safe : r.isUnsafe = false)
    (more : Grows intermediate later) (closed : EnvClosed later.visible later.equations)
    (used : ci ∈ r.records) (left : HeadDirectory.Good U us) (right : HeadDirectory.Good U vs)
    (size : us.length = ci.uvars) (same : List.Forall₂ (· ≈ ·) us vs) :
    Piece M old later U .safe (D.scope M U) (context N U) []
      (.const ci.name us) (.const ci.name vs) (ci.type.instL us) := by
  rcases List.mem_append.mp used with base | recursor
  · exact .imported (entry page release safe more base left right size same)
      ((imported_iff known direct source present base left right size).mpr same)
  exact CallerLevels.paired known direct.plain source present direct.canonical
    release safe more closed recursor left right size same

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
