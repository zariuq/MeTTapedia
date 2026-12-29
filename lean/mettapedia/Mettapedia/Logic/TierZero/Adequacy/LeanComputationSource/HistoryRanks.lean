module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientRanks

/-!
# Well-founded signature ranks from a declaration history

The rank witness is produced from the history, including quotient
installations and nested families. Equations and transparent values
are permitted in this ranking argument. For a history without either
and without active projections the ranks give conversion inversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionUniverses (Stable)
open InertShapeInversion (PropStructTheory)

namespace IndependentSignatures

variable {t : Theory} {p : AxiomPolicy}

theorem Ranked.history (run : Revision.History p t) (pinned : p.allowUnsafe = false)
    (stable : Stable t) : Ranked t := by
  induction run with
  | empty => exact .initial
  | @step t u prior step ih =>
    have valid := prior.valid
    have grow := (step.preserves valid).1
    have old := stable.restrict grow
    have before := ih old
    have protectedEq := TypeFormation.Protected.of_history pinned (.step prior step)
    cases step with
    | single _ _ ordinary =>
      refine before.batch valid.revision grow old ?_
      intro ci member allowed
      obtain rfl := List.mem_singleton.mp member
      exact TypeFormation.ordinary ordinary allowed
    | @mutualDefs U s ds block =>
      refine before.batch valid.revision grow old ?_
      intro ci member allowed
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
      cases s with
      | safe => exact (block.safety rfl).elim
      | «partial» => exact (allowed.2 rfl rfl).elim
      | «unsafe» => cases allowed.1 rfl
    | quotient ready _ =>
      exact before.quotient valid ready protectedEq stable
    | inductiveBlock block _ =>
      have safe := Bool.eq_false_iff.mpr (fun bad => Bool.false_ne_true
        (pinned.symm.trans (block.permitted bad)))
      exact before.family valid block safe stable

theorem Ranked.quiet (ranked : Ranked t) (valid : t.Valid)
    (inactive : ProjectionFree.Inactive t)
    (fixed : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (quiet : ∀ df, ¬ t.equations df) : PropStructTheory t := by
  obtain ⟨rank,bound,small,prior⟩ := ranked
  refine ⟨valid.revision,valid.hidden,fixed,quiet,rank,bound,small,prior,?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant hit
  exact (inactive hit grant).elim

theorem quiet_history (run : Revision.History p t) (pinned : p.allowUnsafe = false)
    (inactive : ProjectionFree.Inactive t)
    (fixed : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (quiet : ∀ df, ¬ t.equations df) : PropStructTheory t :=
  (Ranked.history run pinned (.inactive inactive)).quiet run.valid inactive fixed quiet

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
