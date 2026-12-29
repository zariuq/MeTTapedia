module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryContinuation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleChoiceHistory

/-!
# Comparing the whole scheduled article and its dependent continuation

The reference criterion contains the published events and every
test in its own theory. No source scope, sequence validity or
prior success is required. If the scheduled library has no numeric,
quotient or equivalence owner, arbitrary ordinary continuations
need no type inversion hypothesis.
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
open SelectedSpine (Host)
open Files (Names)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {xs : List Command}

open MixedArticleAgreement (Action publications publications_append)
open Revision.Core (result)
open Execution (Checks)
open OriginalArticle (Steps)

variable {ss tail : Steps N .open} {ys : List Action} {F : Host N}

variable {attempts : List Trial}

abbrev endTheory (large : Bool) (xs : List Command) (ys : List Action) :=
  result (finalTheory large xs) (publications ys)

variable (first : Trials M D f large xs ss attempts)
    (last : OrdinaryContinuation M (directory f large xs D) (finalTheory large xs) tail ys)
    (labels : Labels D f xs)
    (trials : ∀ a ∈ attempts, Trial.ready large a)
    (covered : ordered [] xs = true → Coverage large xs (finalTheory large xs) ys)
include first last labels trials covered

theorem Trials.continued (F : Host N) :
    Checks F .open [] (ss ++ tail) ↔
      Verified .empty (actions large xs ++ ys) ∧ ∀ a ∈ attempts, Trial.holds large a := by
  rw [split_checks M,first.agreement labels trials F,first.outputs,Verified.append]
  change (Accepted .empty large xs ∧ _) ∧ _ ↔ (Accepted .empty large xs ∧ Verified _ _) ∧ _
  rw [and_assoc,and_assoc]
  refine and_congr_right fun accepted => ?_
  have good := (reference large).mp accepted
  rw [last.compare (.start labels good) (covered good)]
  exact and_comm

theorem Trials.continued_source (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ tail) ↔
      Verified .empty (actions large xs ++ ys) ∧ ∀ a ∈ attempts, Trial.holds large a := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  exact (presented_iff M C .open _ F).trans (first.continued last labels trials covered F)

theorem Trials.continued_history (checked : Checks F .open [] (ss ++ tail)) :
    let final := endTheory large xs ys
    let collected := LeanDeclarations.Revised.collect .empty .empty (publications (actions large xs ++ ys))
    LeanDeclarations.Revised.Builds .standard final collected ∧ Revision.History .standard final ∧
      collected.Exact final := by
  have issued := ((first.continued last labels trials covered F).mp checked).1.1.builds .empty
  rw [publications_append,IndependentArticles.concat] at issued
  dsimp only [endTheory,finalTheory]
  rw [publications_append]
  exact ⟨issued,issued.exact_library⟩

omit trials covered in
theorem Trials.accepted_output (held : Verified .empty (actions large xs ++ ys)) :
    Published M D f large xs (after [] (ss ++ tail)) (endTheory large xs ys) := by
  obtain ⟨earlier,later⟩ := Verified.append.mp held
  have good := (reference large).mp earlier
  rw [NameTransport.after_append,first.outputs]
  exact last.extend (.start labels good) later.1

omit trials covered in
theorem Trials.independent_continuation
    (numbers : Entry.standard .natural ∉ published xs)
    (quotient : Entry.standard .quotient ∉ published xs)
    (records : Entry.standard .equivalence ∉ published xs) (F : Host N) :
    Checks F .open [] (ss ++ tail) ↔
      Verified .empty (actions large xs ++ ys) ∧ ∀ a ∈ attempts, Trial.holds large a := by
  have all : ∀ a ∈ attempts, Trial.ready large a := by
    intro a member _
    have earlier := first.past member
    exact .without _ _ (fun h => numbers (earlier h))
      (fun h => quotient (earlier h)) (fun h => records (earlier h))
  refine first.continued last labels all ?_ F
  intro _ _ _ _ _ _
  exact ⟨fun h => (numbers h).elim,fun h => (quotient h).elim,fun h => (records h).elim⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
