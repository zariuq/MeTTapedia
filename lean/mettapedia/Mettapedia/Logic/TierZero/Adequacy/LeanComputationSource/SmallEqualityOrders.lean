module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityInterleaving
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedChecks

/-!
# An order criterion with no prior acceptance premise

Quantifying over interleavings detects both a missing prerequisite
inside the component and the conflict between equality modes.
The last example exhibits a single successful order for a request
that needs a prerequisite from the other component. Reversing
those same steps fails in the source and in the reference system.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace SmallEquality

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open JudgmentsWithProofs (exists_interpretation movedFrame)
open CodedDerivations (Places)
open OriginalArticle (Steps)
open Execution (Checks)
open SelectedSpine (Host)
open BranchSchedule
open MixedArticleAgreement (Action)
open Files (Names)
open Revision.Core (result)

noncomputable section

namespace Stage

variable {N : Type} [DecidableEq N] {f : Key → N} {xs : List Command} {s : Stage} {large : Bool}
    {ss : Steps N .open} {acts : List Action}

theorem source_orders (s : Stage) (M : Places N) (one : Distinct f xs) (large : Bool)
    (C : GuardedPremises.Interpretation (Names N)) :
    (∀ ss, Shuffle (s.component (alphabet f)) (BranchSchedule.article f large xs) ss →
      Presented C .open ss) ↔
      ordered [] xs = true ∧ Entry.standard .equality ∉ published xs := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  simp only [presented_iff M C .open _ F]
  rw [Independent.all_shuffles M (old := []) List.nodup_nil]
  constructor
  · rintro ⟨_,part,apart⟩
    have good := (BranchSchedule.criterion M one large F).mp part
    exact ⟨good,(distinct_iff s one large good).mp apart⟩
  · rintro ⟨good,absent⟩
    exact ⟨s.source M one F,(BranchSchedule.criterion M one large F).mpr good,
      (distinct_iff s one large good).mpr absent⟩

theorem reference_orders (s : Stage) (xs : List Command) (large : Bool) :
    (∀ acts, Shuffle s.steps (actions large xs) acts → Verified .empty acts) ↔
      ordered [] xs = true ∧ Entry.standard .equality ∉ published xs := by
  constructor
  · intro every
    have both := (IndependentArticles.all_actions Theory.init s.no_requests (requests large xs)).mp every
    have good := (reference large).mp both.2.1
    exact ⟨good,(reference_iff good (.append _ _)).mp (every _ (.append _ _))⟩
  · rintro ⟨good,absent⟩ _ merged
    exact (reference_iff good merged).mpr absent

theorem all_orders (s : Stage) (M : Places N) (one : Distinct f xs) (large : Bool)
    (C : GuardedPremises.Interpretation (Names N)) :
    (∀ ss, Shuffle (s.component (alphabet f)) (BranchSchedule.article f large xs) ss →
      Presented C .open ss) ↔
      ∀ acts, Shuffle s.steps (actions large xs) acts → Verified .empty acts :=
  (s.source_orders M one large C).trans (s.reference_orders xs large).symm

def soundQuestion : List Command := [.ask .classes (by simp)]

theorem request_order (M : Places N) (one : Distinct f soundQuestion) (large : Bool) (F : Host N) :
    let before := Stage.classes.component (alphabet f)
    let request := BranchSchedule.article f large soundQuestion
    Checks F .open [] (before ++ request) ∧ ¬ Checks F .open [] (request ++ before) := by
  let before := Stage.classes.component (alphabet f)
  let request := BranchSchedule.article f large soundQuestion
  have full : Checks F .open [] (before ++
      [.publish (f (.inl .classes)) (BranchSchedule.line f large (.standard .classes))]) :=
    Stage.sound.source M one F
  obtain ⟨part,last⟩ := RelativeSelection.split M (old := []) List.nodup_nil full
  constructor
  · cases last with
    | publish _ inside use _ _ =>
      exact RelativeSelection.splice M (old := []) List.nodup_nil part (.require inside use .empty)
  · intro reversed
    have wrong := (RelativeSelection.split M (old := []) List.nodup_nil reversed).1
    exact Bool.false_ne_true ((BranchSchedule.criterion M one large F).mp wrong)

theorem request_reference (large : Bool) :
    let before := Stage.classes.steps
    let request := actions large soundQuestion
    Verified .empty (before ++ request) ∧ ¬ Verified .empty (request ++ before) := by
  constructor
  · apply Verified.append.mpr
    refine ⟨Stage.classes.verified_steps,?_⟩
    rw [publications_eq,show result .empty Stage.classes.events = quotient from quotient_cut]
    exact Interleaving.ask_iff.mpr (MixedArticleAgreement.question sound_standard)
  · intro reversed
    have wrong := (Verified.append.mp reversed).1
    exact Bool.false_ne_true ((reference (xs := soundQuestion) large).mp wrong)

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
