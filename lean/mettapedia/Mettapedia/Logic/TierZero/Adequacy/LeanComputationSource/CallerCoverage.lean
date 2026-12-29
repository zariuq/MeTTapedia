module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerImport

/-!
# Receiving every recursor record and equation of a public block

The receiver asks about the actual lists of records and computations.
Their positions, arities and policies determine the queries. Later
extensions preserve the registrations by growth of the theory.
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

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {xs ys : List VLevel} {ci : ConstInfo} {df : Spec.Equation} {α : AxiomPolicy}
    {intermediate later : Revision.Theory} {p : Recursors.Policy}

theorem computations (page : Page M t .v438 r) :
    r.computations = page.policy.equations r.d r.isUnsafe := by
  rw [← Request.all_tagged,EquationRegistration.declared page,Recursors.erase_tags]

theorem equation_at (used : df ∈ p.equations r.d r.isUnsafe) :
    ∃ i s, (ConstructorOrder.table r.d)[i]? = some s ∧ p.computes = true ∧
      df = EquationRegistration.row r p i s := by
  unfold Recursors.Policy.equations at used
  split at used
  · obtain ⟨⟨⟨j,c⟩,i⟩,pos,rfl⟩ := List.mem_map.mp used
    have entry := List.mk_mem_zipIdx_iff_getElem?.mp pos
    rw [← ConstructorOrder.erase,List.getElem?_map] at entry
    obtain ⟨s,hit,eq⟩ := Option.map_eq_some_iff.mp entry
    cases s
    cases eq
    exact ⟨_,_,hit,by assumption,rfl⟩
  · cases used

theorem record_at (page : Page M t v r) (used : ci ∈ r.recs) :
    ∃ j, j < r.d.ntypes ∧ ci = page.policy.record r.d r.isUnsafe j := by
  rw [RecursorImport.exact_records page] at used
  obtain ⟨j,hit,rfl⟩ := List.mem_map.mp used
  exact ⟨j,List.mem_range.mp hit,rfl⟩

variable (known : Registered D a r.d page.policy) (plain : r.d.norig = r.d.ntypes)
    (source : page.src = D.scope M r.d.uvars) (present : (a,page.line) ∈ old)
    (direct : DisplayedRecursor.Canonical r.d)
include known plain source present direct

theorem at_record (used : ci ∈ r.recs) (left : HeadDirectory.Good U xs) (right : HeadDirectory.Good U ys)
    (count : xs.length = ci.uvars) (same : List.Forall₂ (· ≈ ·) xs ys) :
    Imported old (D.scope M U) (context N U) ci.name xs ys (ci.type.instL xs) := by
  obtain ⟨j,inside,rfl⟩ := record_at page used
  exact imported known plain source present inside left right count same direct

theorem primitive (ordered : (old.map Prod.fst).Nodup)
    (used : df ∈ page.policy.equations r.d r.isUnsafe)
    (wf : HeadDirectory.Good U xs) (count : xs.length = df.uvars) :
    PrimitiveEquation.Row old (D.scope M U) (context N U) df xs := by
  obtain ⟨i,s,hit,active,rfl⟩ := equation_at used
  obtain ⟨us,m,rfl,size,bound,level⟩ := decode (d := r.d) (p := page.policy) wf count
  exact original known size plain source ordered present bound level direct hit active

variable (release : Extension α r v t intermediate) (safe : r.isUnsafe = false)
    (more : Grows intermediate later)
include release safe more

theorem paired (closed : EnvClosed later.visible later.equations) (used : ci ∈ r.recs)
    (left : HeadDirectory.Good U xs) (right : HeadDirectory.Good U ys)
    (count : xs.length = ci.uvars) (same : List.Forall₂ (· ≈ ·) xs ys) :
    Piece M old later U .safe (D.scope M U) (context N U) []
      (.const ci.name xs) (.const ci.name ys) (ci.type.instL xs) := by
  have stage := RecursorDeployment.extend (RecursorDeployment.installed page release) more closed
  obtain ⟨j,inside,rfl⟩ := record_at page used
  have received := entry inside left right count same stage
  have mode : r.safety = .safe := by simp [Request.safety,safe]
  rw [mode] at received
  exact .imported received (imported known plain source present inside left right count same direct)

theorem at_equation (ordered : (old.map Prod.fst).Nodup)
    (used : df ∈ page.policy.equations r.d r.isUnsafe)
    (wf : HeadDirectory.Good U xs) (count : xs.length = df.uvars) :
    Enabled old later U .safe (D.scope M U) (context N U) df xs := by
  obtain ⟨i,s,hit,active,rfl⟩ := equation_at used
  obtain ⟨us,m,rfl,size,bound,level⟩ := decode (d := r.d) (p := page.policy) wf count
  have here := enabled known size plain source ordered present bound level direct hit active release safe
  exact { here with registered := more.laws here.registered }

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
