module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerInstance

/-!
# Recursor signatures for arbitrary caller parameters

The conclusion of a type question is unique. Its spelling in the
public dictionary uses the full argument vector of the exposed
constant, without an extra motive coordinate for small elimination.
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

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {i j : Nat} {s : Slot} {m : VLevel}

variable (known : Registered D a r.d page.policy) (size : us.length = r.d.uvars)
    (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars)
include known size plain source

theorem signature_iff (old : Library N) (U : Nat) (m : VLevel) (inside : j < r.d.ntypes)
    (ty : T (Names N) (params U) expr) :
    (∃ lhs rhs, From (Issued old) ⟨params U,context N U,
      typeQuestion (owner M U a us) (LevelFacts.read M U (MotiveSpecialization.target page.policy m))
        r.d (body page U us) j lhs rhs ty⟩) ↔
      (D.scope M U).write ((page.policy.signature (display r.d) j).instL
        (arguments page.policy us m)) = some ty := by
  let l := motive r.d.uvars
  have answer := SpecializedOutput.type_iff _ _ l page.input.shape (ready size plain source U a m)
    (MethodContext.issued old) page.policy inside ty
  have clear := RecursorScope.clear page l (ContainerParameters.ordinary plain) inside
  have same := (outside known size U m (MotiveSpecialization.target page.policy l)).write clear
  unfold PublicAnswers.signature at same
  dsimp only at answer
  rw [destination M D U size,same,augment,MotiveReading.specialization,Spec.Expr.instL_instL,
    projected size] at answer
  exact answer

omit known size plain source in
theorem permitted (page : Page M t v r) (old : Library N) (valid : m.WF U) :
    From (Issued old) ⟨params U,context N U,RecursorTarget.ask
      (EquationPermission.policy v page.flags) (LevelFacts.read M U (MotiveSpecialization.target page.policy m))⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have wf : (MotiveSpecialization.target page.policy m).WF U := by
    unfold MotiveSpecialization.target
    split
    · exact valid
    · trivial
  apply (PublicLicence.target M C old page.granted wf).mpr
  rw [← PublicLicence.power page.granted]
  unfold MotiveSpecialization.target
  split
  · exact .inl ‹_›
  · exact .inr rfl

theorem signature (present : (a,page.line) ∈ old) (wf : HeadDirectory.Good U us)
    (valid : m.WF U) (inside : j < r.d.ntypes) :
    ∃! ty, (D.scope M U).write ((page.policy.signature (display r.d) j).instL
        (arguments page.policy us m)) = some ty ∧
      From (Issued old) ⟨params U,context N U,
        headSays ((D.scope M U).constantAt (r.d.recNameOf j) (arguments page.policy us m))
          (saying ty primitive)⟩ := by
  have fits : RecursorQuestions.Request.valid (template (display r.d)) (.typeOf j) := by
    change j < (template _).ntypes
    rw [MotivePolicy.size]
    exact inside
  obtain ⟨out,found,_⟩ := MotivePolicy.unique (MotiveSpecialization.target page.policy (motive r.d.uvars))
    (ready size plain source U a m) (MethodContext.issued old) fits
  rw [SpecializedOutput.type_input _ _ _ page.input.shape,destination M D U size] at found
  have typed := (signature_iff known size plain source old U m inside out.type).mp ⟨_,_,found⟩
  refine ⟨out.type,⟨typed,?_⟩,fun _ other => Option.some.inj (other.1.symm.trans typed)⟩
  rw [recursor known U us m inside]
  exact RecursorUse.recursor (D := From (Issued old)) (k := position j)
    (x := out.left) (y := out.right) (pageOf logicText).derivesBy_closed
    (declared size present wf) (permitted page old valid) found

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
