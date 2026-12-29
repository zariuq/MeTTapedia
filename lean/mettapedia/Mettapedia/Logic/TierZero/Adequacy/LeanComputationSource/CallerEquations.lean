module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerRules

/-!
# Importing an actual computation into the conversion library

The five premises of the source inference are obtained from the
issued line, permission policy and constructor table. A publication
in the reference theory licenses exactly the corresponding equation
with its original safety bit.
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
open PrimitiveEquation (Row Input)
open MixedAnswers (observe)

namespace CallerLevels

noncomputable section

variable {N : Type} {M : Places N} {v : Spec.Revision} {r : Request} {t : Spec.Revision.Theory}
    {U : Nat} {us : List VLevel} {a : N} {old : Library N}
    {D : Book N} {page : Page M t v r}
    {i j : Nat} {s : Slot} {m : VLevel}

variable (known : Registered D a r.d page.policy) (size : us.length = r.d.uvars)
    (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars)
include known size plain source

theorem output (old : Library N) (U : Nat) (m : VLevel)
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true) :
    ∃! out, Writes (reindex (D.scope M U) (arguments page.policy us m))
        (page.policy.equation (display r.d) i s.family s.ctor) out ∧
      From (Issued old) ⟨params U,context N U,
        ruleQuestion (owner M U a us) (LevelFacts.read M U (MotiveSpecialization.target page.policy m))
          r.d (body page U us) s out⟩ := by
  have fits : RecursorQuestions.Request.valid (template (display r.d)) (.ruleOf i s) :=
    SpecializedOutput.at_slot here
  obtain ⟨out,found,_⟩ := MotivePolicy.unique (MotiveSpecialization.target page.policy (motive r.d.uvars))
    (ready size plain source U a m) (MethodContext.issued old) fits
  rw [SpecializedOutput.rule_input _ _ _ page.input.shape,destination M D U size] at found
  have printed := (rule_iff known size plain source old U m here active out).mp found
  exact ⟨out,⟨printed,found⟩,fun other ok => (printed.iff other).mp ok.1⟩

omit known size plain source in
theorem fits (p : Recursors.Policy) (wf : HeadDirectory.Good U us) (valid : m.WF U) :
    HeadDirectory.Good U (arguments p us m) := by
  unfold arguments
  split
  · exact List.forall_mem_cons.mpr ⟨valid,wf⟩
  · exact wf

omit known plain source in
theorem arity (p : Recursors.Policy) (m : VLevel) :
    (arguments p us m).length = p.arity r.d := by
  unfold arguments Recursors.Policy.arity
  split <;> simp only [List.length_cons,size]

variable (ordered : (old.map Prod.fst).Nodup) (present : (a,page.line) ∈ old)
    (wf : HeadDirectory.Good U us) (valid : m.WF U)
include ordered present wf valid

theorem at_slot (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true) :
    Row old (D.scope M U) (context N U) (page.policy.equation (display r.d) i s.family s.ctor)
      (arguments page.policy us m) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨out,⟨printed,proof⟩,_⟩ := output known size plain source old U m here active
  have inside := SpecializedOutput.valid here
  rw [CanonicalRecursion.ntypes,← plain] at inside
  rw [Writes] at printed
  simp only [MotiveReading.specialization] at printed
  refine ⟨out.left,out.right,out.type,printed.1,printed.2.1,printed.2.2,Input.recursor
    (h := owner M U a us) (l := LevelFacts.read M U (r.d.resultLevel.inst us))
    (m := LevelFacts.read M U (MotiveSpecialization.target page.policy m))
    (e := EquationPermission.policy v page.flags) (r := marking r.d) (b := body page U us)
    (k := position s.family) (i := position s.ordinal) ?_ ?_ ?_ ?_ ?_⟩
  · exact observe M ordered (fun _ m => m) (declared size present wf)
  · exact observe M ordered (fun _ m => m) (permitted page old valid)
  · exact observe M ordered (fun _ m => m) proof
  · exact observe M ordered (fun _ m => m) ((PublicLicence.equation M C old U page.granted).mpr active)
  · exact observe M ordered (fun _ m => m) (major page old U us inside)

variable (direct : DisplayedRecursor.Canonical r.d)
    (here : (ConstructorOrder.table r.d)[i]? = some s) (active : page.policy.computes = true)
include direct here active

theorem original : Row old (D.scope M U) (context N U)
    (EquationRegistration.row r page.policy i s) (arguments page.policy us m) := by
  have atDisplay : (ConstructorOrder.table (display r.d))[i]? = some s := by
    rwa [DisplayedRecursor.fixed direct]
  have result := at_slot known size plain source ordered present wf valid atDisplay active
  rw [DisplayedRecursor.fixed direct] at result
  exact result

theorem enabled {later : Revision.Theory} {α : AxiomPolicy}
    (release : RecursorDeployment.Extension α r v t later) (safe : r.isUnsafe = false) :
    MixedTransport.Enabled old later U .safe (D.scope M U) (context N U)
      (EquationRegistration.row r page.policy i s) (arguments page.policy us m) := by
  have inside := (SpecializedOutput.valid here).trans_eq plain.symm
  obtain ⟨issued,typed⟩ := EquationRegistration.checked page release here active
    (EquationRegistration.original page release active inside)
  refine (original known size plain source ordered present wf valid direct here active).enabled
    M (ContextualAssumptions.initial N U) ordered issued ?_ typed.levels
      (fits page.policy wf valid) (arity size page.policy m)
  change r.isUnsafe = true → _
  rw [safe]
  nofun

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
