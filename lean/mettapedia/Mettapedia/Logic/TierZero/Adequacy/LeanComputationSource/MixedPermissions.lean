module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedFamily
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PolicyCorrespondence
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Quotient and assumption requests at the current library

A standard assumption uses its role-specific dependencies even when it
also passes an open formation test. Quotient installation consumes the
uninitialized flag. The soundness axiom may be proposed later, after
other declarations, as long as the original quotient is still present.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy)
open UnseenValues (expr level head headSays sortAt convert saying assumed declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory)
open Spec.Revision.Core (Event)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open MixedAnswers (Observation)
open SelectedSpine (Host)
open LevelTransport (publish)
open _root_.Lean (Name)
open QuotientAdmission (SafeEqDecl u0 nameConst eqScheme)
open QuotientMembers (quotientScheme)
open LeanDeclarations.Revised (Admits constant_iff quotient_iff)

namespace MixedPermissions

noncomputable section

variable {N : Type} {M : Places N} {U : Nat} {old : Library N}
    {t : Theory} {α : AxiomPolicy} {p : Policy} {a : Expression N U}
    {ci : ConstInfo} {line : Files.Says N} {i : N}

def quotient (i : N) : Files.Says N :=
  publish (quotientScheme (declared (nameConst i)) u0 .v438)

structure Installation (old : Library N) (t : Theory) (i : N) : Prop where
  equality : SafeEqDecl t.env
  uninitialized : t.env.quotInit = false
  free : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none
  source : ∃ el r, Observation old (context N 1)
    (headSays (declared (nameConst i)) (eqScheme el r))

theorem Installation.both (M : Places N) (F : Host N) (valid : t.Valid)
    (data : Installation old t i) (p : Policy) (α : AxiomPolicy) :
    Execution.Uses F p old (quotient i) ∧ Admits α t .quotient := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨el,r,seen⟩ := data.source
  refine ⟨ProgramSelection.uses M C F
    ((QuotientAdmission.declareQuotient_published_iff C p old _ _).mpr ⟨el,r,?_⟩),?_⟩
  · exact seen.read M (ContextualAssumptions.initial _ _)
      (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  · exact quotient_iff.mpr ⟨data.equality.ready _ data.uninitialized data.free,
      QuotientAdmission.quotEqn_lawChecked valid.revision data.equality data.uninitialized data.free⟩

theorem once (set : t.env.quotInit = true) : ¬ Installation old t i :=
  fun data => Bool.false_ne_true (data.uninitialized.symm.trans set)

/-- The dependencies below are exactly the premises of the three
standard roles. A fresh name is required only when publishing. -/
inductive Role (α : AxiomPolicy) (old : Library N) (t : Theory) :
    Policy → ConstInfo → Files.Says N → Prop where
  | propositions {a : Expression N 0} :
      SafeEqDecl t.env → Spec.IffInstalled t.env → Spec.axiomAllowed α Spec.propextName false →
      PropextAdmission.EPNeeds (From (Issued old)) (context N 0) a →
      Role α old t .propext (.axiomInfo Spec.propextName 0 Spec.canonicalPropextType false)
        (publish (saying a assumed))
  | choice {a : Expression N 1} :
      Spec.NonemptyInstalled t.env → Spec.axiomAllowed α Spec.choiceName false →
      ChoiceAdmission.CHNeeds (From (Issued old)) (context N 1) a →
      Role α old t .choose (.axiomInfo Spec.choiceName 1 Spec.canonicalChoiceType false)
        (publish (saying a assumed))
  | classes {a : Expression N 1} :
      SafeEqDecl t.env → t.revision.Installed t.env → Spec.axiomAllowed α Spec.quotSoundName false →
      QuotientAdmission.ECNeeds (From (Issued old)) (context N 1) a →
      Role α old t .sound (.axiomInfo Spec.quotSoundName 1 Revision.v438.soundType false)
        (publish (saying a assumed))

theorem Role.source (C : GuardedPremises.Interpretation (Names N))
    (h : Role α old t p ci line) : Allows C p old line := by
  cases h with
  | propositions _ _ _ used => exact (PropextAdmission.equalPropositions_published_iff C old _).mpr used
  | choice _ _ used => exact (ChoiceAdmission.choice_published_iff C old _).mpr used
  | classes _ _ _ used => exact (QuotientAdmission.equalClasses_published_iff C old _).mpr used

theorem Role.reference (ok : t.Valid) (fresh : t.env.lookup ci.name = none)
    (h : Role α old t p ci line) : Admits α t (.constant ci) := by
  apply constant_iff.mpr
  cases h with
  | propositions eq iff allow _ =>
    exact ⟨fresh,allow.1,(PropextAdmission.propext_step_v438 ok eq iff fresh allow).1⟩
  | choice ne allow _ =>
    exact ⟨fresh,allow.1,(ChoiceAdmission.choice_step_v438 ok ne fresh allow).1⟩
  | classes eq installed allow _ =>
    obtain ⟨_,ty⟩ := QuotientAdmission.soundType_typed installed (eq.eqAllowed .safe)
    rw [ok.revision] at ty installed
    refine ⟨fresh,allow.1,.assumption allow ?_ (QuotientAdmission.soundType_levelWF .v438) ty⟩
    intro _
    rw [Revision.canonical,ite_eq_left rfl,ok.revision]
    exact ⟨rfl,rfl,installed⟩

theorem Role.both (M : Places N) (F : Host N) (ok : t.Valid) (fresh : t.env.lookup ci.name = none)
    (given : Role α old t p ci line) :
    Execution.Uses F p old line ∧ Admits α t (.constant ci) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact ⟨ProgramSelection.uses M C F (given.source C),given.reference ok fresh⟩

/-- A common file policy may be open while the reference session
admits only named standard assumptions. This requires both the type
formation and the separate role decision. -/
theorem Role.opened (M : Places N) (F : Host N) (ok : t.Valid) (fresh : t.env.lookup ci.name = none)
    (given : Role α old t p ci (publish (saying a assumed)))
    {l : Ordinary.Level N U} (formed : Observation old (context N U) (convert a a (sortAt noSorts l))) :
    Execution.Uses F .open old (publish (saying a assumed)) ∧
    Execution.Uses F p old (publish (saying a assumed)) ∧ Admits α t (.constant ci) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have read := formed.read M (ContextualAssumptions.initial _ _)
    (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  exact ⟨ProgramSelection.uses M C F ((TelescopePublication.allows C _).mpr
    ((Ordinary.open_formation C).mpr ⟨l,(Ordinary.from_iff C _).mp read⟩)),given.both M F ok fresh⟩

theorem closed : ¬ Role α old t .sealed ci line := by
  intro allowed
  cases allowed

end
end MixedPermissions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
