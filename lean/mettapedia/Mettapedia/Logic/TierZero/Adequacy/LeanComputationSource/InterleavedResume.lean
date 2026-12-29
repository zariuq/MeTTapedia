module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedTerms
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedSuffix

/-!
# Only prefixes with unscheduled questions need inversion

The scheduled tail may add arbitrary graphs and every standard
entry. The full article still compares in both directions. The
shape conditions are confined to the prefix in which independent
terms or declarations were submitted.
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
open _root_.Lean (Name)
open SelectedSpine (Host)
open Files (Names)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action)
open Execution (Checks)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs ys : List Command} {n : Name} {ss : Steps N .open} {acts : List Action} {F : Host N}

theorem covered (cut : List.IsPrefix xs all) : vocabulary xs ⊆ vocabulary all := by
  intro n hit
  rw [vocabulary,List.mem_append] at hit ⊢
  rcases hit with issued | registered
  · obtain ⟨entry,atEntry,name⟩ := List.mem_flatMap.mp issued
    exact .inl (List.mem_flatMap.mpr ⟨entry,included cut atEntry,name⟩)
  obtain ⟨k,atKey,rfl⟩ := List.mem_map.mp registered
  exact .inr (List.mem_map_of_mem (included_keys cut atKey))

theorem Prepared.restrict (planned : Prepared D f large all) (cut : List.IsPrefix xs all) :
    Prepared D f large xs :=
  ⟨planned.prefix_labels cut,fun _ early => planned.fixed _ (early.trans cut)⟩

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M D f large all xs ss acts tests)
include input

theorem restrict (cut : List.IsPrefix ys all) : Input M D f large ys xs ss acts tests := by
  induction input with
  | start => exact .start
  | scheduled item _ ih => exact .scheduled item ih
  | publish _ bound policy free ih => exact .publish ih bound policy (fun h => free (covered cut h))
  | ask _ raw policy ih => exact .ask ih raw policy
  | family _ written fmt free ih => exact .family ih written fmt free

variable (planned : Prepared D f large all) (earliest : Coverage large xs)
include planned earliest

theorem at_cut (cut : List.IsPrefix xs all) (F : Host N) :
    Checks F .open [] ss ↔ Satisfies acts tests :=
  (input.restrict cut).agreement (planned.restrict cut) ⟨[],List.append_nil _⟩ earliest F

theorem resume (cut : List.IsPrefix (xs ++ ys) all) (F : Host N) :
    Checks F .open [] (ss ++ article f large ys) ↔
      Satisfies (acts ++ actions large ys) tests := by
  induction ys using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at cut
    rw [article,actions,List.append_nil,List.append_nil]
    exact input.at_cut planned earliest cut F
  | append_singleton ys item ih =>
    rw [← List.append_assoc] at cut
    rw [article_append,actions_append,← List.append_assoc,← List.append_assoc,
      Satisfies.append,split_checks M,ih (earlier cut)]
    refine and_congr_right fun accepted => ?_
    have site := (input.append ys).state planned (earlier cut) accepted.1
    exact (site.source_step cut F).trans (site.reference_step cut).symm

theorem resumed_source (cut : List.IsPrefix (xs ++ ys) all)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ article f large ys) ↔ Satisfies (acts ++ actions large ys) tests := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  exact (presented_iff M C _ _ F).trans (input.resume planned earliest cut F)

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
