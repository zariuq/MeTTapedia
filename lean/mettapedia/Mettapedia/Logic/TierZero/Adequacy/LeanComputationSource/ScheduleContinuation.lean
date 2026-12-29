module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTrials

/-!
# Publishing after any number of provisional declarations

The source name of the last entry denotes its reference name.
For an ordinary declaration all obligations, including the body
of a theorem, are exactly those of reference admission. For a public
group the relevant obligations are the simultaneous assignments
of field levels over the parameter and type-former context.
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
open Revision.Core (Event)
open Revision.Layout (Request)
open SelectedSpine (Host)
open Execution (Checks)
open OriginalArticle (Steps)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits Builds collect)
open MixedArticleAgreement (publications)
open FamilyReading (Format Assigned)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N}
    {xs : List Command} {large : Bool} {ss : Steps N .open} {attempts : List Trial}
    {α : AxiomPolicy} {U : Nat} {S : Files.Says N} {j : N} {ci : ConstInfo}
    {r : Request} {a : Features} {flags : List Features} {F : Host N}

abbrev collected (large : Bool) (xs : List Command) :=
  collect .empty .empty (publications (actions large xs))

variable (input : Trials M D f large xs ss attempts) (assigned : Labels D f xs)
    (ready : ∀ a ∈ attempts, Trial.ready large a)
include input assigned ready

section Ordinary

variable (raw : MixedFormation.Printed (exportedNames xs) ((directory f large xs D).book.scope M U) ci S)
    (name : D.refer j = ci.name) (unused : ¬ exportedNames xs ci.name)
    (coherent : ordered [] xs = true → SpineConditions large xs U)
include raw name unused coherent

theorem Trials.constant (authority : MixedFormation.PolicyFor α .open ci) (F : Host N) :
    Checks F .open [] (ss ++ [.publish j S]) ↔
      Accepted .empty large xs ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        Admits α (finalTheory large xs) (.constant ci) := by
  have clear := assigned.unused (j := j) large (by rwa [name])
  refine (input.final assigned ready (.ordinary raw authority) coherent (some j) F).trans ?_
  refine and_congr_right fun accepted => and_congr_right fun _ => ?_
  have good := (reference large).mp accepted
  have valid := (prior large good).valid
  have free := (unused_name large good).mp unused
  rw [PublicArticle.at_ordinary,← RawArticle.printed_terms valid raw authority,
    LeanDeclarations.Revised.constant_iff]
  exact ⟨fun h => ⟨free,authority.allowed,h.2⟩,
    fun h => ⟨by rintro _ eq; cases eq; exact clear,h.2.2⟩⟩

theorem Trials.constant_history (authority : MixedFormation.PolicyFor .standard .open ci)
    (run : Checks F .open [] (ss ++ [.publish j S])) :
    Builds .standard ((Event.constant ci).commit (finalTheory large xs))
      ((collected large xs).publish (finalTheory large xs) (.constant ci)) := by
  obtain ⟨before,_,step⟩ := (input.constant assigned ready raw name unused coherent authority F).mp run
  exact (library large ((reference large).mp before)).1.add step

end Ordinary

section Public

variable (written : FamilyReading.Printed r (opening M D f large xs r.d.uvars) a S)
    (fmt : Format r a flags) (name : D.refer j = r.d.typeName 0)
    (unused : ∀ ci ∈ r.records, ¬ exportedNames xs ci.name)
    (coherent : ordered [] xs = true → SpineConditions large xs r.d.uvars)
include written fmt name unused coherent

theorem Trials.group (F : Host N) :
    Checks F .open [] (ss ++ [.publish j S]) ↔
      Accepted .empty large xs ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        ∃ pick, Assigned (finalTheory large xs) r.d a pick := by
  have proposal := Proposal.family (α := .standard) written fmt unused
  refine (input.final assigned ready proposal coherent (some j) F).trans ?_
  refine and_congr_right fun accepted => and_congr_right fun _ => ?_
  have good := (reference large).mp accepted
  obtain ⟨_,_,_,display,_⟩ := written
  have fresh := FinalGroup.first_free fmt display.plain ((unused_family large good).mp unused)
  have clear := assigned.unused (j := j) large (by rw [name,unused_name large good]; exact fresh)
  have label := (PublicArticle.at_family (R := opening M D f large xs r.d.uvars)
    (r := r) rfl a).trans (FamilyReading.assigned_iff rfl fmt)
  exact (and_iff_right (by rintro _ eq; cases eq; exact clear)).trans label

end Public

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
