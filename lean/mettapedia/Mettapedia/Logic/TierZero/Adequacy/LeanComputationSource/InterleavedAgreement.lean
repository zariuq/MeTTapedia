module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedInput
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedCoverage

/-!
# Agreement at every prefix of an interleaved article

An accepted reference prefix determines a state for the next
comparison. At each new step the two sides check the same single
declaration or family of questions. Acceptance of that prefix is
discharged by the equivalence itself.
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
open Revision (Theory)
open SelectedSpine (Host)
open Files (Names)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action publications)
open Execution (Checks)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {ss : Steps N .open} {acts : List Action} {F : Host N}

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M D f large all xs ss acts tests)
    (planned : Prepared D f large all) (cut : List.IsPrefix xs all)
include input planned cut

theorem state (run : Verified .empty acts) :
    State M D f large all xs (after [] ss) (current acts) := by
  induction input with
  | start => exact .initial M planned
  | scheduled item prior ih =>
    obtain ⟨first,step⟩ := Verified.append.mp run
    have before := ih (earlier cut) first
    rw [current_append,NameTransport.after_append]
    exact before.advance cut ((before.reference_step cut).mp step)
  | publish _ binding _ free ih =>
    obtain ⟨first,step⟩ := Verified.append.mp run
    rw [current_append,NameTransport.after_append,publications,publications,one]
    exact (ih cut first).ordinary free binding (Verified.publish.mp step).1
  | ask _ _ _ ih =>
    rw [current_append,NameTransport.after_append]
    exact ih cut (Verified.append.mp run).1
  | family _ _ _ _ ih =>
    rw [NameTransport.after_append]
    exact ih cut run

variable (coverage : Coverage large all)
include coverage

theorem agreement (F : Host N) : Checks F .open [] ss ↔ Satisfies acts tests := by
  induction input with
  | start => exact iff_of_true .empty ⟨⟨.empty,by nofun⟩,by nofun⟩
  | scheduled item prior ih =>
    rw [Satisfies.append,split_checks M,ih (earlier cut)]
    refine and_congr_right fun accepted => ?_
    have before := prior.state planned (earlier cut) accepted.1
    exact (before.source_step cut F).trans (before.reference_step cut).symm
  | publish prior binding policy free ih =>
    rw [Satisfies.publish,split_checks M,ih cut]
    refine and_congr_right fun accepted => ?_
    have before := prior.state planned cut accepted.1
    obtain ⟨k,raw⟩ := binding.line
    exact before.publication (before.ready coverage k) raw policy binding.toDirect F
  | ask prior raw policy ih =>
    rw [Satisfies.ask policy,split_checks M,ih cut]
    refine and_congr_right fun accepted => ?_
    have before := prior.state planned cut accepted.1
    exact before.assertion (before.ready coverage _) raw policy F
  | family prior written fmt vacant ih =>
    rw [Satisfies.family M D fmt,split_checks M,ih cut]
    refine and_congr_right fun accepted => ?_
    have before := prior.state planned cut accepted.1
    exact before.family (before.ready coverage _) (printed_family written) fmt vacant none (by nofun) F

theorem source (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open ss ↔ Satisfies acts tests := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  exact (presented_iff M C _ _ F).trans (input.agreement planned cut coverage F)

theorem history (C : GuardedPremises.Interpretation (Names N)) (checked : Presented C .open ss) :
    let collected := LeanDeclarations.Revised.collect .empty .empty (publications acts)
    LeanDeclarations.Revised.Builds .standard (current acts) collected ∧
      Revision.History .standard (current acts) ∧ collected.Exact (current acts) := by
  have yes := ((input.source planned cut coverage C).mp checked).1.1.builds .empty
  exact ⟨yes,yes.exact_library⟩

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
