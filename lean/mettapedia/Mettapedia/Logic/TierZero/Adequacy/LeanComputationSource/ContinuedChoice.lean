module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleRanked

/-!
# The complete comparison after ordinary continuations

The initial declarations may interleave existence, choice,
equivalence and natural numbers. Earlier tests, subsequent
declarations and the final term comparison all refer to the
signatures at their actual positions. No inversion or successful
prefix check is required as input.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open SelectedSpine (Host)
open FieldIndices (Scope)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command}

open MixedArticleAgreement (Action publications)
open OriginalArticle (Steps)

variable {ss tail : Steps N .open} {ys : List Action} {F : Host N} {attempts : List Trial}

variable (first : Trials M D f large xs ss attempts)
    (last : OrdinaryContinuation M (directory f large xs D) (finalTheory large xs) tail ys)
    (labels : Labels D f xs)
    (support : published xs ⊆ fourTopics)
include first last labels support

theorem Trials.four_continued (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ tail) ↔
      Verified .empty (actions large xs ++ ys) ∧ ∀ a ∈ attempts, Trial.holds large a :=
  first.continued_source last labels (first.four_ready support) (last.four_coverage support) C

theorem Trials.four_library (C : GuardedPremises.Interpretation (Names N))
    (checked : Presented C .open (ss ++ tail)) :
    let final := endTheory large xs ys
    let collected := LeanDeclarations.Revised.collect .empty .empty (publications (actions large xs ++ ys))
    LeanDeclarations.Revised.Builds .standard final collected ∧ Revision.History .standard final ∧
      collected.Exact final ∧ HeadAction.RankedHistory .standard final := by
  obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
  have run := (presented_iff M C _ _ F).mp checked
  obtain ⟨built,history,exactly⟩ :=
    first.continued_history last labels (first.four_ready support) (last.four_coverage support) run
  have reached := first.accepted_output last labels ((first.four_continued last labels support C).mp checked).1
  exact ⟨built,history,exactly,reached.four_ranked_history support⟩

open OpenContributions (Extension)
open ReadbackTerms (Entered)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop}

theorem Trials.four_contextual
    (path : Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (contextOK : Verified .empty (actions large xs ++ ys) →
      Entered .introduced U P (endTheory large xs ys) .safe Γ)
    (C : GuardedPremises.Interpretation (Names N)) (F : Host N) :
    Presented C .open (ss ++ tail) ∧
      Comparison F (after [] (ss ++ tail)) (endTheory large xs ys) U env hs x y T ↔
      Verified .empty (actions large xs ++ ys) ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        Revision.Derives (endTheory large xs ys) U .safe Γ x y T := by
  rw [first.four_continued last labels support,and_assoc]
  refine and_congr_right fun accepted => and_congr_right fun _ => ?_
  have run := first.accepted_output last labels accepted
  exact run.comparison (run.four_conditions support U) path (contextOK accepted) F

theorem Trials.four_final (U : Nat) (x y T : Expr)
    (C : GuardedPremises.Interpretation (Names N)) (F : Host N) :
    Presented C .open (ss ++ tail) ∧
      Comparison F (after [] (ss ++ tail)) (endTheory large xs ys) U
        ((directory f large xs D).book.scope M U) (context N U) x y T ↔
      Verified .empty (actions large xs ++ ys) ∧ (∀ a ∈ attempts, Trial.holds large a) ∧
        Revision.Derives (endTheory large xs ys) U .safe [] x y T :=
  first.four_contextual last labels support (.start (fun _ => rfl))
    (P := Active (endTheory large xs ys)) (fun _ => .initial) C F

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
