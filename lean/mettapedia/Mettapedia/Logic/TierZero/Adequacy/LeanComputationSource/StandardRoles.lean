module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardDependencies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardInstallation

/-!
# The standard role decisions in a mixed article

A role identifies the expected statement. Its earlier names may
still be missing. The named source question and the permission-
sensitive declaration have exactly the same dependency test.
Quotient installation additionally consumes the initialization
flag and the four fresh names.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Single)
open LeanDeclarations.Revised (Admits quotient_iff)
open PublicationOrder (Vacant)
open DeclarationOrder (Library Allows)
open ThreeFamilies (Symbol)
open Articles (Policy)
open Files (Names)
open StandardInstallation (propRecord soundRecord choiceRecord)

namespace StandardDirectory

noncomputable section

variable {N : Type}

inductive Statement (f : Symbol → N) : Policy → ConstInfo → Files.Says N → Prop
  | propositions : Statement f .propext propRecord (NameTransport.move f StandardQuestions.propext)
  | choice : Statement f .choose choiceRecord (NameTransport.move f StandardQuestions.choose)
  | classes : Statement f .sound soundRecord (sound f)

variable {t : Theory} {f : Symbol → N} {old : Library N} {α : AxiomPolicy}
    {p : Policy} {ci : ConstInfo} {S : Files.Says N}

theorem Statement.allowed (request : Statement f p ci S) : axiomAllowed .standard ci.name false := by
  cases request <;> simp [axiomAllowed,AxiomPolicy.standard,propRecord,soundRecord,choiceRecord,
    ConstInfo.name,isQuotFamily,propextName,choiceName,quotSoundName,quotName,quotMkName,quotLiftName,quotIndName]

variable (ok : Directory f old t)
include ok

theorem standard_propositions (pinned : α.allowedAxioms.isSome = true)
    (allowed : axiomAllowed α propextName false) :
    Single α t propRecord ↔ EqInstalled t.env ∧ IffInstalled t.env := by
  have separate : propextName ≠ quotSoundName := by simp [propextName,quotSoundName]
  constructor
  · intro step
    cases step with
    | assumption _ canonical _ _ =>
      have test := canonical pinned
      rw [Revision.canonical,ite_eq_right separate] at test
      exact (propext_canonical_iff.mp test).2.2
  · rintro ⟨eq,iff⟩
    refine .assumption allowed ?_ PropextAdmission.propextType_levelWF
      (PropextAdmission.propextType_typed (ok.safe eq) iff)
    intro _
    rw [Revision.canonical,ite_eq_right separate]
    exact propext_canonical_iff.mpr ⟨rfl,rfl,eq,iff⟩

omit ok in
theorem standard_choice (pinned : α.allowedAxioms.isSome = true)
    (allowed : axiomAllowed α choiceName false) :
    Single α t choiceRecord ↔ NonemptyInstalled t.env := by
  have separate : choiceName ≠ quotSoundName := by simp [choiceName,quotSoundName]
  constructor
  · intro step
    cases step with
    | assumption _ canonical _ _ =>
      have test := canonical pinned
      rw [Revision.canonical,ite_eq_right separate] at test
      exact (choice_canonical_iff.mp test).2.2
  · intro ne
    refine .assumption allowed ?_ ChoiceAdmission.choiceType_levelWF (ChoiceAdmission.choiceType_typed ne)
    intro _
    rw [Revision.canonical,ite_eq_right separate]
    exact choice_canonical_iff.mpr ⟨rfl,rfl,ne⟩

theorem standard_sound (valid : t.Valid) (pinned : α.allowedAxioms.isSome = true)
    (allowed : axiomAllowed α quotSoundName false) :
    Single α t soundRecord ↔ t.revision.Installed t.env := by
  constructor
  · intro step
    cases step with
    | assumption _ canonical _ _ =>
      have test := canonical pinned
      rw [Revision.canonical,ite_eq_left rfl] at test
      exact test.2.2
  · intro inst
    obtain ⟨_,type⟩ := QuotientAdmission.soundType_typed inst ((ok.safe inst.2.1).eqAllowed .safe)
    rw [valid.revision] at type inst
    refine .assumption allowed ?_ (QuotientAdmission.soundType_levelWF .v438) type
    intro _
    rw [Revision.canonical,ite_eq_left rfl,valid.revision]
    exact ⟨rfl,rfl,inst⟩

variable [DecidableEq N] (M : Places N) (C : GuardedPremises.Interpretation (Names N))
include M

theorem install (valid : t.Valid) :
    Allows C p old (quotient f).scheme ∧ Vacant t .quotient ↔ Admits α t .quotient := by
  rw [installation M C ok,quotient_iff]
  constructor
  · rintro ⟨eq,vacant⟩
    have equality := ok.safe eq
    exact ⟨equality.ready _ (vacant.2 rfl) vacant.1,
      QuotientAdmission.quotEqn_lawChecked valid.revision equality (vacant.2 rfl) vacant.1⟩
  · exact fun ⟨ready,_⟩ => ⟨ready.2.1,ready.2.2,fun _ => ready.1⟩

theorem Statement.agreement (request : Statement f p ci S) (valid : t.Valid)
    (ordered : (old.map Prod.fst).Nodup) (pinned : α.allowedAxioms.isSome = true)
    (permitted : axiomAllowed α ci.name false) :
    Allows C p old S ↔ Single α t ci := by
  cases request with
  | propositions => exact (StandardDirectory.propositions M C ok).trans (standard_propositions ok pinned permitted).symm
  | choice => exact (StandardDirectory.choice M C ok).trans (standard_choice pinned permitted).symm
  | classes => exact (StandardDirectory.classes M C ok ordered).trans (standard_sound ok valid pinned permitted).symm

end
end StandardDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
