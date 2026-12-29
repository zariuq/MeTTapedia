module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedQuestions

/-!
# Inversion at every reachable prefix

Ordinary publications can add polymorphic symbols with proof,
opaque or transparent bodies. The old natural constructors stay
available at every prefix. The premise about the list of actions
checks only the kinds of its public events.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)
open DeclarationOrder (Library)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {ci : ConstInfo}

open IndependentFamilies (Sequence)
open MixedArticleAgreement (Action publications publications_append)
open Revision.Core (Event result)
open HeadAction (RankedHistory)
open OriginalArticle (Steps)
open TypeGeneration (ShapeLaws SortsApart)

variable {ss : Steps N .open} {ys : List Action} {es : List Event}

theorem four_ranked (support : published xs ⊆ fourTopics) (good : ordered [] xs = true)
    (large : Bool) : RankedHistory .standard (finalTheory large xs) := by
  obtain ⟨_,_,_,parts⟩ := partition good support
  exact ⟨⟨(library large good).2.1,rfl,(equivalence_only large good).proof_records,
    fun hit => installed large good (natural_entry large good hit)⟩,parts.reduction good large⟩

theorem suffix_inversion (support : published xs ⊆ fourTopics) (good : ordered [] xs = true)
    (ordinary : ∀ e ∈ es, ∃ item, e = .constant item)
    (run : Sequence .standard (finalTheory large xs) es) (U : Nat) (P : Name → Prop) :
    ShapeLaws (result (finalTheory large xs) es) U .safe P ∧
      SortsApart (result (finalTheory large xs) es) U :=
  ((four_ranked support good large).sequence run ordinary).inversion U P

theorem OrdinaryContinuation.direct {R : Index N} (input : OrdinaryContinuation M R t ss ys) :
    ∀ e ∈ publications ys, ∃ ci, e = .constant ci := by
  induction input with
  | empty => intro _ m; cases m
  | ask _ _ _ ih => exact ih
  | publish _ _ _ _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl | later
    · exact ⟨_,rfl⟩
    exact ih e later

theorem Coverage.ranked (good : ordered [] xs = true) (prior : RankedHistory .standard t)
    (growth : Grows (finalTheory large xs) t)
    (ordinary : ∀ e ∈ publications ys, ∃ ci, e = .constant ci) : Coverage large xs t ys := by
  intro before later split run U
  have reached := prior.sequence run (fun e member => ordinary e (by
    rw [split,publications_append]
    exact List.mem_append_left _ member))
  exact .after_shape_laws good (growth.trans (run.grows prior.history.valid).1)
    reached.generation reached.proofs (reached.inversion U (exportedNames xs)).1

theorem OrdinaryContinuation.four_coverage
    (input : OrdinaryContinuation M (directory f large xs D) (finalTheory large xs) ss ys)
    (support : published xs ⊆ fourTopics) (good : ordered [] xs = true) :
    Coverage large xs (finalTheory large xs) ys :=
  .ranked good (four_ranked support good large) (.refl _) input.direct

theorem Published.four_ranked_history (run : Published M D f large xs old t)
    (support : published xs ⊆ fourTopics) : RankedHistory .standard t := by
  induction run with
  | start _ good => exact four_ranked support good large
  | add _ _ step ih => exact ih.add step

theorem Published.four_conditions (run : Published M D f large xs old t)
    (support : published xs ⊆ fourTopics) (U : Nat) : SpineConditions large xs U t := by
  have saved := run.four_ranked_history support
  exact .after_shape_laws run.state.order run.state.grows saved.generation saved.proofs
    (saved.inversion U (exportedNames xs)).1

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
