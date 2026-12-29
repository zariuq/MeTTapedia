module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoricalGroups
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierFeatures
public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The standard permissions with inferred elimination

The selected questions and the reference history use earlier declaration shapes. No search policy for recursor evaluation is identified across releases.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace EarlierStandard

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Symbol M Base Host Checked modeAt equalityFlags)
open StandardQuestions (groups quotient propext sound choose beforeSound beforeChoice Roles)
open CanonicalGroupReplay (stAll436)
open QuotientAdmission (u0 nameConst SafeEqDecl)
open UnseenValues (declared atLevel)
open Spec (Revision Release ProjGuardPolicy Env ConstInfo TypedEnvExt EnvClosed SafeClosed
  IffInstalled NonemptyInstalled eqDecl quotEqn propextName quotSoundName choiceName)
open Spec.Revision.Controls (dataRecord propOnly)
open Spec.StdAxioms (iffDecl)
open Spec.CheckDeclControls (nonemptyDecl)

noncomputable section

/-- All five flags, including K and record expansion, follow from
these actual earlier constructor shapes. -/
theorem shape :
    EarlierFeatures.marking eqDecl eqDecl.types[0] = equalityFlags ∧
    EarlierFeatures.marking iffDecl iffDecl.types[0] = dataRecord ∧
    EarlierFeatures.marking nonemptyDecl nonemptyDecl.types[0] = propOnly := by
  exact ⟨rfl,rfl,rfl⟩

def afterAssumptions : Env :=
  let E := Revision.install .v436 stAll436.1
  let P := E.extend (.axiomInfo propextName 0 Spec.canonicalPropextType false)
  let S := P.extend (.axiomInfo quotSoundName 1 Revision.v436.soundType false)
  S.extend (.axiomInfo choiceName 1 Spec.canonicalChoiceType false)

def withQuotient (df : Spec.Equation) := stAll436.2 df ∨ df = quotEqn

/-- Link the role requests to the reference admission at the same
earlier headers. The two projection guards can be used independently
of these permissions. -/
theorem linked {F : Host} {l : T Base (Ordinary.params 1) level}
    (checked : Checked F .v436) (roles : Roles F .v436 l) (pg : ProjGuardPolicy)
    {ys : List Spec.LibraryMerge.State} (order : HistoricalGroups.groups.Perm ys) :
    l = u0 ∧ TypedEnvExt true pg .standard (Env.empty,fun _ => False)
        (afterAssumptions,withQuotient) ∧
    EnvClosed afterAssumptions withQuotient ∧ SafeClosed afterAssumptions withQuotient ∧
    SafeEqDecl afterAssumptions ∧ IffInstalled afterAssumptions ∧ NonemptyInstalled afterAssumptions := by
  obtain ⟨C⟩ := exists_interpretation Base
  have P := (ProgramSelection.admission_iff M C F (old := (3,quotient .v436)::groups .v436)
    (by change ([3,2,1,0] : List Symbol).Nodup; decide +kernel)).mp roles.props
  have S := (ProgramSelection.admission_iff M C F (old := beforeSound .v436)
    (by change ([4,3,2,1,0] : List Symbol).Nodup; decide +kernel)).mp roles.classes
  have V := (ProgramSelection.admission_iff M C F (old := beforeChoice .v436 l)
    (by change ([5,4,3,2,1,0] : List Symbol).Nodup; decide +kernel)).mp roles.values
  unfold StandardQuestions.propext at P
  unfold sound at S
  unfold choose at V
  obtain ⟨opening,same⟩ := HistoricalGroups.scheduled pg checked order
  rw [same] at opening
  have prior : EnvClosed stAll436.1 stAll436.2 := opening.envClosed Spec.envClosed_empty
  obtain ⟨⟨eq,iff,ne,flag,freshP,freshS,freshC⟩,_⟩ := InstalledSignatures.controls_prefix pg
  obtain ⟨_,closed,std⟩ := PolicyCorrespondence.mixed_session_v436 C (pg := pg)
    (pQ := .sealed) P S V prior eq iff ne flag HistoricalGroups.available freshP freshS freshC
  have tail := std (by simp)
  have built := opening.trans tail
  have more := tail.le
  exact ⟨(StandardQuestions.roles_iff F .v436 l).mp roles,built,closed,built.safeClosed_of_empty,
    eq.mono more,⟨more.lookup iff.1,more.lookup iff.2⟩,ChoiceAdmission.NonemptyInstalled.mono ne more⟩

/-- Both earlier releases infer the declaration permissions. Their
different observations during evaluation remain separate. -/
theorem earlier (release : Release) (old : release ≠ .v438) (pg : ProjGuardPolicy) :
    (∃ F : Host, Checked F release.revision ∧ Roles F release.revision u0 ∧
      ¬ Roles F release.revision (QuotientAgreement.answer .v438 u0)) ∧
    TypedEnvExt true pg .standard (Env.empty,fun _ => False) (afterAssumptions,withQuotient) ∧
    EnvClosed afterAssumptions withQuotient ∧ SafeClosed afterAssumptions withQuotient ∧
    SafeEqDecl afterAssumptions ∧ IffInstalled afterAssumptions ∧ NonemptyInstalled afterAssumptions := by
  have age : release.revision = .v436 := by cases release <;> first | rfl | exact (old rfl).elim
  rw [age]
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  have permissions := StandardQuestions.roles F .v436
  exact ⟨⟨F,StandardFormation.three F .v436,permissions,
    (StandardQuestions.edition_changed F).1⟩,(linked (StandardFormation.three F .v436) permissions pg (.refl _)).2⟩

end

end EarlierStandard
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
