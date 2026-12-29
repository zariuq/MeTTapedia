module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardAssumptions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The seven standard publications as one article

Each actual assumption must pass a role check as well as a formation check. Only then is it issued. The syntax of the article fixes all names in the scopes of the earlier declarations.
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

namespace StandardSession

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open CodedDerivations
open ThreeFamilies (Symbol M Base Host equality existence equivalence)
open StandardQuestions (groups quotient choose sound beforeSound beforeChoice Roles)
open QuotientAdmission (u0)
open QuotientAgreement (answer)
open UnseenValues (declared)
open Spec (Revision)
open Ordinary (params)
open DeclarationOrder (Library Allows)
open Articles (publishing Policy)

noncomputable section

def book (v : Revision) (l : T Base (params 1) level) : List (publishing Symbol .open).Step :=
  [.publish 0 (equality v),.publish 1 (equivalence v),.publish 2 (existence v),
   .publish 3 (quotient v),.publish 4 StandardQuestions.propext,.publish 5 (sound l),.publish 6 choose]

theorem in_scope (v : Revision) : (publishing Symbol .open).Scoped [] (book v (answer v u0)) := by
  refine ⟨⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩,
    ⟨by decide,?_⟩,⟨by decide,?_⟩,trivial⟩
  · intro _ _; cases v <;> rfl
  · intro _ _; cases v <;> rfl
  · intro _ _; cases v <;> rfl
  all_goals
    intro c unused
    fin_cases c <;> first | exact (unused (by decide +kernel)).elim | (cases v <;> rfl)

theorem initial (C : GuardedPremises.Interpretation Base) (v : Revision) (p : Policy) :
    Allows C p [] (equality v) ∧ Allows C p [] (equivalence v) ∧
    Allows C p [] (existence v) ∧ Allows C p (groups v) (quotient v) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (StandardFormation.eq_checks v))
  · exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (StandardFormation.iff_checks v))
  · exact (TelescopePublication.allows C _).mpr
      ((InductiveFiles.checks_iff C _ _ _ _ _).mpr (StandardFormation.ne_checks v))
  · obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
    have yes := (ProgramSelection.admission_iff M C F (old := groups v)
      (by change ([2,1,0] : List Symbol).Nodup; decide +kernel)).mp (StandardQuestions.quotient_use F v)
    rw [quotient,QuotientAdmission.declareQuotient_published_iff] at yes ⊢
    exact yes

theorem runs (F : Host) (v : Revision) :
    Execution.Checks F .open [] (book v (answer v u0)) := by
  obtain ⟨C⟩ := exists_interpretation Base
  obtain ⟨eq,iff,ne,quot⟩ := initial C v .open
  have shape := in_scope v
  obtain ⟨⟨freshE,overE⟩,⟨freshI,overI⟩,⟨freshN,overN⟩,⟨freshQ,overQ⟩,⟨freshP,overP⟩,
      ⟨freshS,overS⟩,⟨freshC,overC⟩,_⟩ := shape
  refine .publish freshE overE (ProgramSelection.uses M C F eq) (.same _) ?_
  refine .publish freshI overI ((ProgramSelection.uses M C F iff).reuse F
    (fun _ m => nomatch m)) (.same _) ?_
  refine .publish freshN overN ((ProgramSelection.uses M C F ne).reuse F
    (fun _ m => nomatch m)) (.same _) ?_
  refine .publish freshQ overQ (ProgramSelection.uses M C F quot) (.same _) ?_
  refine .publish freshP overP (StandardAssumptions.propext_open F (v := v)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (.same _) ?_
  refine .publish freshS overS (StandardAssumptions.sound_open F (v := v)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    (List.mem_cons_of_mem _ List.mem_cons_self)) (.same _) ?_
  exact .publish freshC overC (StandardAssumptions.choice_open F (v := v)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (.same _) .empty

/-- The selected role questions restrict the use of open formation.
All seven publications belong to the same in-order article. -/
def Granted (F : Host) (v : Revision) (l : T Base (params 1) level) :=
  Roles F v l ∧ Execution.Checks F .open [] (book v l)

theorem granted_iff (F : Host) (v : Revision) (l : T Base (params 1) level) :
    Granted F v l ↔ l = answer v u0 :=
  ⟨fun h => (StandardQuestions.roles_iff F v l).mp h.1,
    fun same => same.symm ▸ And.intro (StandardQuestions.roles F v) (runs F v)⟩

theorem cross_edition (F : Host) :
    ¬ Granted F .v436 (answer .v438 u0) ∧ ¬ Granted F .v438 (answer .v436 u0) :=
  ⟨fun h => (StandardQuestions.edition_changed F).1 h.1,
    fun h => (StandardQuestions.edition_changed F).2 h.1⟩

open StandardInstallation (assumptions finalTheory extended library)
open CanonicalGroupReplay (stAll436)
open EarlierStandard (afterAssumptions withQuotient)

/-- The single article scopes the same seven positions in every
receiving host. The three closed family checks can also be taken
out in separate contexts in front of this article. -/
theorem article {F : Host} {v : Revision} {l : T Base (params 1) level}
    (selection : Granted F v l) (C : GuardedPremises.Interpretation Base) :
    (∀ c, New c ((publishing Symbol .open).articleOf (book v l))) ∧
    DerivesWith (reconstructed logicText) Base C EqualityLaw
      ⟨[],[],Articles.checked Policy.open.term ((publishing Symbol .open).articleOf (book v l))⟩ :=
  Execution.article F M C selection.2

theorem earlier {F : Host} {l : T Base (params 1) level} (pg : Spec.ProjGuardPolicy)
    (selection : Granted F .v436 l) {ys : List Spec.LibraryMerge.State}
    (order : HistoricalGroups.groups.Perm ys) :
    l = u0 ∧ Spec.TypedEnvExt true pg .standard (Spec.Env.empty,fun _ => False)
        (afterAssumptions,withQuotient) ∧
    Spec.EnvClosed afterAssumptions withQuotient ∧ Spec.SafeClosed afterAssumptions withQuotient ∧
    withQuotient Spec.quotEqn := by
  obtain ⟨lev,steps,closed,safe,_⟩ := EarlierStandard.linked
    (StandardFormation.three F .v436) selection.1 pg order
  exact ⟨lev,steps,closed,safe,.inr rfl⟩

theorem revised {F : Host} {l : T Base (params 1) level} (selection : Granted F .v438 l) :
    l = answer .v438 u0 ∧ Revision.History .standard finalTheory ∧
    (library ThreeFamilies.groups assumptions).Exact finalTheory ∧
    finalTheory.equations Spec.quotEqn := by
  have families := StandardFormation.three F .v438
  have base := (ThreeFamilies.canonical families).add (StandardInstallation.install families).1
  have valid : extended.Valid := base.exact_library.1.valid
  have allowed := StandardInstallation.independent families selection.1
  have last := IndependentFamilies.serial valid allowed
  have done := (last.builds base).exact_library
  exact ⟨(granted_iff F .v438 l).mp selection,done.1,done.2,
    (last.grows valid).1.laws (StandardInstallation.install families).2.2⟩

/-- All three releases accept the statement at their own quotient
universe. A mix of declarations from the two policies is observable
even when all names appear in their expected positions. -/
theorem editions (F : Host) (r : Spec.Release) :
    Granted F r.revision (answer r.revision u0) ∧
    (∀ v, Granted F r.revision (answer v u0) ↔ v = r.revision) := by
  refine ⟨(granted_iff F _ _).mpr rfl,?_⟩
  intro v
  rw [granted_iff]
  cases r <;> cases v <;> first | exact iff_of_true rfl rfl | exact iff_of_false (by nofun) (by nofun)

end

end StandardSession
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
