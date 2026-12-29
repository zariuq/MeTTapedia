module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerSignatures

/-!
# The constructor equations at independent caller universes

First read the rules in the scope determined by the edition. Then
interpret every expression of the equation in the public dictionary.
The permission premise and the constructor slot together recover
exactly the registered equation at that position.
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
open EquationRendering (Writes)
open RecursiveScope (shape)
open MotiveSpecialization (target)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {i j : Nat} {s : Slot} {m : VLevel}

variable (known : Registered D a r.d page.policy) (size : us.length = r.d.uvars)
    (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars)
include known size plain source

omit known in
theorem internal (old : Library N) (U : Nat) (m : VLevel)
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true)
    (out : EquationSteps.Equation (Names N) (params U)) :
    let B := augment (D.scope M U) us m
    let l := motive r.d.uvars
    let h := owner M U a us
    From (Issued old) ⟨params U,context N U,
      ruleQuestion h (B.universeAt (MotiveSpecialization.target page.policy l)) r.d (body page U us) s out⟩ ↔
      Writes (MotiveInstance.prepared B h l (shape v r.d))
        (page.policy.equation (display r.d) i s.family s.ctor) out := by
  intro B l h
  cases v with
  | v436 =>
    have valid : RecursorQuestions.Request.valid (display r.d) (.ruleOf i s) := here
    have opened := NestedDeclaration.original page.input page.external B h
      (rendered size plain source U m) (PublishedRecursion.fresh N _)
    have same := MotivePolicy.agrees l opened (MethodContext.issued old) valid out
    have rule := Option.some.inj ((RecursorQuestions.rule_of here).symm.trans (ConstructorOrder.equation here))
    rw [PublicAnswers.old_equation,PublicAnswers.old_target,← rule]
    unfold PublishedEnvironment.ask PublishedEnvironment.state at same
    have mark : marking (B := Names N) (Γ := params U) (display r.d) = marking r.d := by
      rw [marking,CanonicalRecursion.recursion,marking]
    rw [mark] at same
    exact same
  | v438 =>
    have large : page.policy.large = true := active
    rw [MotiveSpecialization.target,ite_eq_left large]
    exact SpecializedOutput.rule_iff B h l page.input.shape (ready size plain source U a m)
      (MethodContext.issued old) large here out

omit plain source in
theorem prepared (U : Nat) (m : VLevel) (active : page.policy.computes = true) (e : Expr) :
    let B := augment (D.scope M U) us m
    (MotiveInstance.prepared B (owner M U a us) (motive r.d.uvars) (shape v r.d)).write e =
      (reindex (D.scope M U) (arguments page.policy us m)).write e := by
  dsimp only
  rw [MotiveInstance.read,actual known size _ _ _ active,RecursiveScope.projection page _ active,augment,
    MotiveReading.specialization,Expr.instL_instL,MotiveReading.specialization]
  have same := projected size page.policy m
  rw [show (MotiveSpecialization.arguments r.d page.policy (motive r.d.uvars)).map
    (VLevel.inst (us ++ [m])) = arguments page.policy us m from same]

theorem rule_iff (old : Library N) (U : Nat) (m : VLevel)
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true)
    (out : EquationSteps.Equation (Names N) (params U)) :
    From (Issued old) ⟨params U,context N U,
      ruleQuestion (owner M U a us) (LevelFacts.read M U (MotiveSpecialization.target page.policy m))
        r.d (body page U us) s out⟩ ↔
      Writes (reindex (D.scope M U) (arguments page.policy us m))
        (page.policy.equation (display r.d) i s.family s.ctor) out := by
  have yes := internal size plain source (a := a) old U m here active out
  dsimp only at yes
  rw [destination M D U size] at yes
  simpa only [Writes,prepared known size U m active] using yes

theorem direct_iff (old : Library N) (U : Nat) (m : VLevel)
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation (Names N) (params U)) :
    (From (Issued old) ⟨params U,context N U,EquationPermission.ask (EquationPermission.policy v page.flags)⟩ ∧
     From (Issued old) ⟨params U,context N U,
      ruleQuestion (owner M U a us) (LevelFacts.read M U (MotiveSpecialization.target page.policy m))
        r.d (body page U us) s out⟩) ↔
      ∃ eqn, (page.policy.equations (display r.d) r.isUnsafe)[i]? = some eqn ∧
        Writes (reindex (D.scope M U) (arguments page.policy us m)) eqn out := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  rw [PublicLicence.equation M C old U page.granted]
  cases active : page.policy.computes with
  | false =>
    change page.policy.computes = true ∧ _ ↔ _
    simp [MotiveSpecialization.inactive _ active,active]
  | true =>
    rw [PublicAnswers.generated page here active]
    change page.policy.computes = true ∧ _ ↔ _
    simp only [active,true_and,Option.some.injEq,rule_iff known size plain source old U m here active]
    constructor
    · exact fun written => ⟨_,rfl,written⟩
    · rintro ⟨_,rfl,written⟩
      exact written

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
