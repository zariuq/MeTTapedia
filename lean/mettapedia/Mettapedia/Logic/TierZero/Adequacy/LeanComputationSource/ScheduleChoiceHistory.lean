module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleChoiceModels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFamilyHistory

/-!
# Mixed declaration questions without an inversion premise

The four available topics are equivalence, existence, choice and
natural numbers. Both elimination policies are covered. Unpublished
questions may be repeated before or after a change of vocabulary.
The external name condition accompanies derivability, since the
closed nameless article alone cannot detect reused external names.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision.Layout (Request)
open SelectedSpine (Host)
open Execution (Checks)
open OriginalArticle (Steps)
open FinalGroup (last)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits Builds)
open FamilyReading (Format Assigned)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N}
    {xs : List Command} {large : Bool} {ss : Steps N .open} {attempts : List Trial}
    {α : AxiomPolicy} {U : Nat} {S : Files.Says N} {j : N} {ci : ConstInfo} {r : Request}
    {a : Features} {flags : List Features} {F : Host N}

open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Files (Names)
open JudgmentsWithProofs (exists_interpretation movedFrame)
open Articles (publishing checked Policy)
open FamilyReading (Seed)

def Presented (C : GuardedPremises.Interpretation (Names N)) (p : Policy) (ss : Steps N p) :=
  (publishing N p).Scoped [] ss ∧
  DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
    ⟨[],[],checked p.term ((publishing N p).articleOf ss)⟩

theorem presented_iff (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    (p : Policy) (ss : Steps N p) (F : Host N) :
    Presented C p ss ↔ Checks F p [] ss :=
  ⟨fun h => (ProgramSelection.article_iff M C F h.1).mpr h.2,
    fun h => ⟨DeclarationOrder.scoped_steps h,(Execution.article F M C h).2⟩⟩

theorem Trials.past (input : Trials M D f large xs ss attempts) {q : Trial} (used : q ∈ attempts) :
    published q.before ⊆ published xs := by
  induction input with
  | start => cases used
  | extend _ _ ih =>
    rw [published_append]
    exact fun _ m => List.mem_append_left _ (ih used m)
  | ask _ request ih =>
    rcases List.mem_append.mp used with earlier | last
    · exact ih earlier
    obtain rfl := List.mem_singleton.mp last
    exact List.Subset.refl _

variable (input : Trials M D f large xs ss attempts) (assigned : Labels D f xs)
    (support : published xs ⊆ fourTopics)
include input support

theorem Trials.four_ready : ∀ a ∈ attempts, Trial.ready large a :=
  fun q member good => four_conditions (xs := q.before) (fun _ m => support (input.past member m)) good large q.universes

include assigned

theorem Trials.four_source (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open ss ↔ Accepted .empty large xs ∧ ∀ a ∈ attempts, Trial.holds large a := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact (presented_iff M C .open ss F).trans (input.agreement assigned (input.four_ready support) F)

theorem Trials.four_comparison (U : Nat) (x y T : Expr) (F : Host N) :
    Checks F .open [] ss ∧ Question M D f large xs U x y T F ↔
      Accepted .empty large xs ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        Revision.Derives (finalTheory large xs) U .safe [] x y T := by
  rw [input.agreement assigned (input.four_ready support),and_assoc]
  exact and_congr_right fun accepted => and_congr_right fun _ =>
    let good := (reference large).mp accepted
    question M D assigned large good (four_conditions support good large U) x y T F

theorem Trials.four_ordinary (C : GuardedPremises.Interpretation (Names N))
    (raw : MixedFormation.Printed (exportedNames xs) ((directory f large xs D).book.scope M U) ci S)
    (name : D.refer j = ci.name) (unused : ¬ exportedNames xs ci.name)
    (authority : MixedFormation.PolicyFor α .open ci) :
    Presented C .open (ss ++ [.publish j S]) ↔
      Accepted .empty large xs ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        Admits α (finalTheory large xs) (.constant ci) := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact (presented_iff M C .open _ F).trans (input.constant assigned (input.four_ready support)
    raw name unused (fun good => four_conditions support good large U) authority F)

variable (written : FamilyReading.Printed r (opening M D f large xs r.d.uvars) a S)
    (fmt : Format r a flags) (name : D.refer j = r.d.typeName 0)
    (unused : ∀ ci ∈ r.records, ¬ exportedNames xs ci.name)
include written fmt name unused

theorem Trials.four_group (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ [.publish j S]) ↔
      Accepted .empty large xs ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        ∃ pick, Assigned (finalTheory large xs) r.d a pick := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact (presented_iff M C .open _ F).trans (input.group assigned (input.four_ready support)
    written fmt name unused (fun good => four_conditions support good large _) F)

theorem Trials.four_history
    (seed : 1 < r.d.norig → Seed r.d.uvars r.d.params.reverse r.d.resultLevel)
    (run : Checks F .open [] (ss ++ [.publish j S])) :
    Builds .standard (Revision.addFamily (finalTheory large xs) r)
      ((collected large xs).publish (finalTheory large xs) (.family r)) :=
  input.group_history assigned (input.four_ready support) written fmt name unused seed
    (fun good => (four_inversion support good large _ (exportedNames xs)).1)
    (fun good => (four_inversion support good large _ (exportedNames xs)).2) run

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
