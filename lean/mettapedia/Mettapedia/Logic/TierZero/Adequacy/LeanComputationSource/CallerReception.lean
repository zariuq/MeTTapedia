module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberEntries
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerMovedPage

/-!
# Receiving all records and equations of a family in a larger library

The indexed records are those of the original request. The statement
is uniform in the caller's context of levels, in later extensions of
the theory, and in the host used for any particular comparison.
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
open JudgmentsWithProofs (exists_interpretation pageOf)
open FieldIndices.Scope (position)
open SpecializedOutput (typeQuestion ruleQuestion)
open UnseenValues (primitive saying convert)
open Spec
open ConstructorOrder (Slot)
open IssuedDirectory (arguments)
open CodedDerivations
open IndependentWitnesses (Piece)
open MixedAnswers (Imported)
open MixedTransport (Enabled)
open RecursorDeployment (Extension)
open SelectedSpine (Host)
open ContextualAnswer (Selected)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {xs ys : List VLevel} {ci : ConstInfo} {df : Spec.Equation} {α : AxiomPolicy}
    {intermediate later : Revision.Theory}

structure Receives (M : Places N) (D : Book N) (old : Library N) (t : Revision.Theory) (r : Request) : Prop where
  records : ∀ {U ci xs ys}, ci ∈ r.records → HeadDirectory.Good U xs → HeadDirectory.Good U ys →
    xs.length = ci.uvars → ys.length = ci.uvars →
    (Imported old (D.scope M U) (context N U) ci.name xs ys (ci.type.instL xs) ↔
      List.Forall₂ (· ≈ ·) xs ys)
  paired : ∀ {U ci xs ys}, ci ∈ r.records → HeadDirectory.Good U xs → HeadDirectory.Good U ys →
    xs.length = ci.uvars → List.Forall₂ (· ≈ ·) xs ys →
    Piece M old t U .safe (D.scope M U) (context N U) []
      (.const ci.name xs) (.const ci.name ys) (ci.type.instL xs)
  primitive : ∀ {U df xs}, df ∈ r.computations → HeadDirectory.Good U xs → xs.length = df.uvars →
    PrimitiveEquation.Row old (D.scope M U) (context N U) df xs
  equations : ∀ {U df xs}, df ∈ r.computations → HeadDirectory.Good U xs → xs.length = df.uvars →
    Enabled old t U .safe (D.scope M U) (context N U) df xs

theorem Receives.equation_iff (ok : Receives M D old t r) (hit : df ∈ r.computations) :
    Enabled old t U .safe (D.scope M U) (context N U) df xs ↔
      HeadDirectory.Good U xs ∧ xs.length = df.uvars :=
  ⟨fun h => ⟨h.actual,h.count⟩,fun h => ok.equations hit h.1 h.2⟩

theorem comparison {x y A : Expr}
    (made : Piece M old t U .safe (D.scope M U) (context N U) [] x y A) :
    MixedAnswers.Spelled (D.scope M U) x y A (fun l r T => ∀ F : Host N,
      Selected F (Issued old) ⟨params U,context N U,convert l r T⟩) ∧
    Revision.Derives t U .safe [] x y A := by
  obtain ⟨⟨a,b,c,l,r,u,proof⟩,yes⟩ := made.assemble (.start (fun _ => rfl))
  exact ⟨⟨a,b,c,l,r,u,fun F => ContextualAnswer.run M F proof⟩,yes⟩

theorem received {page : Page M t .v438 r}
    (known : Registered D a r.d page.policy)
    (source : page.src = D.scope M r.d.uvars) (present : (a,page.line) ∈ old)
    (ordered : (old.map Prod.fst).Nodup) (direct : MemberReferences.Direct r.d)
    (release : Extension α r .v438 t intermediate) (safe : r.isUnsafe = false)
    (more : Grows intermediate later) (closed : EnvClosed later.visible later.equations) :
    Receives M D old later r where
  records := fun used => MemberReferences.records known direct source present used
  paired := fun hit => MemberReferences.paired known direct source present release safe more closed hit
  primitive := by
    intro U df xs hit
    rw [computations page] at hit
    exact primitive known direct.plain source present direct.canonical ordered hit
  equations := by
    intro U df xs hit
    rw [computations page] at hit
    exact at_equation known direct.plain source present direct.canonical release safe more ordered hit

theorem moved_reception {K : Type} {L : Places K} {page : Page L t .v438 r} (f : K → N)
    (known : Registered D a r.d page.policy) (localOnly : InternalFamily r.d)
    (present : (a,NameTransport.move f page.line) ∈ old) (ordered : (old.map Prod.fst).Nodup)
    (direct : MemberReferences.Direct r.d) (release : Extension α r .v438 t intermediate)
    (safe : r.isUnsafe = false) (more : Grows intermediate later) (closed : EnvClosed later.visible later.equations) :
    Receives M D old later r := by
  obtain ⟨other,source,line,flags⟩ := relocate f page localOnly M D
  have policy : other.policy = page.policy := congrArg Recursors.declared flags
  rw [← policy] at known
  rw [← line] at present
  exact received known source present ordered direct release safe more closed

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
