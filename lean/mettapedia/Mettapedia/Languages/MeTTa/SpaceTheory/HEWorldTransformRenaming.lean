module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldReportRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform

/-!
# Transport live HE reports on its existing Transform rules

The source path transports by the laws of its ports; both paths then use the very same
Transform presentation. This correspondence is about the relation of those rules, not yet
completeness of an executable selection of their finite condition replies.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming

open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted MatchingSteps ofTerm ofTerm_functional)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (WorldEnvironment Policy Result)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open HENativeOnTransform (Presentation)
open EvaluationObservations (heView heEmit)

variable {Context World : Type} {O : Type} [DecidableEq O] [Infinite O]

theorem source_steps_agree (env : WorldEnvironment Context World) (policy : Policy)
    (before after : WorldConfiguration Context World) :
    (sourceTheory env policy).Step before after ↔ (HEControlOnTransform.source env policy).Step before after :=
  (HEControlOnTransform.source_step_iff env policy before after).symm

/-- Packaging the same HE steps with the coverage judgment does not change any
completed trace. Both directions construct the path on the same states. -/
theorem source_trace_iff (env : WorldEnvironment Context World) (policy : Policy)
    (entry : WorldConfiguration Context World) (word : Trace Result) :
    completed (sys := sourceTheory env policy) heView (·.finished = true) heEmit entry word ↔
      completed (sys := HEControlOnTransform.source env policy) heView (·.finished = true) heEmit entry word := by
  let read (c : WorldConfiguration Context World) (v : EvaluationObservations.HEView) := heView c = v
  have sameSteps : MatchingSteps (source := sourceTheory env policy) (target := HEControlOnTransform.source env policy)
      (@Eq (WorldConfiguration Context World)) := by
    constructor
    · rintro _ next _ rfl move
      exact ⟨next, (source_steps_agree env policy _ _).mp move, rfl⟩
    · rintro _ _ next rfl move
      exact ⟨next, (source_steps_agree env policy _ _).mpr move, rfl⟩
  have self : MatchingSteps (source := HEControlOnTransform.source env policy) (target := HEControlOnTransform.source env policy)
      (@Eq (WorldConfiguration Context World)) := by
    constructor
    · rintro _ next _ rfl move
      exact ⟨next, move, rfl⟩
    · rintro _ _ next rfl move
      exact ⟨next, move, rfl⟩
  have sees : ∀ {s t}, s = t → read t (heView s) := fun same => congrArg heView same.symm
  have unique : ∀ {t a b}, read t a → read t b → a = b := fun a b => a.symm.trans b
  exact (Mettapedia.GSLT.Contracts.OccurrenceExecution.completed_iff
    heView read sameSteps sees unique (start := entry) rfl _ heEmit word).trans
    (Mettapedia.GSLT.Contracts.OccurrenceExecution.completed_iff
      heView read self sees unique (start := entry) rfl _ heEmit word).symm

theorem transform_trace_iff (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    {entry : WorldConfiguration Context World} {start : SState O}
    (initial : HEControlOnTransform.Shows code entry start) (trace : Trace Result) :
    completed (sys := sourceTheory env policy) heView (·.finished = true) heEmit entry trace ↔
      readCompleted (sys := HEControlOnTransform.theory O code env policy)
        (ofTerm (HEControlOnTransform.Shows code) heView) (·.finished = true) heEmit start trace := by
  have transport : MatchingSteps (source := sourceTheory env policy) (target := HEControlOnTransform.theory O code env policy)
      (HEControlOnTransform.Shows code) := by
    constructor
    · intro before after state seen move
      exact HEControlOnTransform.realize_step env policy code seen ((source_steps_agree env policy _ _).mp move)
    · intro before state state' seen move
      obtain ⟨last, stepped, shown⟩ := HEControlOnTransform.reflect_step env policy code seen move
      exact ⟨last, (source_steps_agree env policy _ _).mpr stepped, shown⟩
  refine Mettapedia.GSLT.Contracts.OccurrenceExecution.completed_iff
    (source := sourceTheory env policy) (target := HEControlOnTransform.theory O code env policy)
    heView (ofTerm (HEControlOnTransform.Shows code) heView) transport ?_ ?_ initial (·.finished = true) heEmit trace
  · intro before state seen
    exact ⟨before, seen, rfl⟩
  · exact ofTerm_functional (shows := HEControlOnTransform.Shows code) (view := heView)
      (fun a b => congrArg heView (HEControlOnTransform.shows_unique code a b))

/-- One coherent name change transports the complete trace in both directions on the same
rules, with exact relational ports and the corresponding initial encodings. -/
theorem transform_renamed_iff (p : Equiv.Perm String) (worlds : Equiv.Perm World)
    {source target : WorldEnvironment Context World} (forward : Ports p worlds source target)
    (back : Ports p.symm worlds.symm target source) (policy : Policy) (code : Presentation Context World)
    {entry : WorldConfiguration Context World} {start renamedStart : SState O}
    (initial : HEControlOnTransform.Shows code entry start)
    (renamed : HEControlOnTransform.Shows code (configuration p worlds entry) renamedStart) (trace : Trace Result) :
    readCompleted (sys := HEControlOnTransform.theory O code source policy)
      (ofTerm (HEControlOnTransform.Shows code) heView) (·.finished = true) heEmit start trace ↔
    readCompleted (sys := HEControlOnTransform.theory O code target policy)
      (ofTerm (HEControlOnTransform.Shows code) heView) (·.finished = true) heEmit renamedStart (renameTrace p trace) :=
  (transform_trace_iff source policy code initial trace).symm.trans
    ((completed_iff p worlds forward back policy entry trace).trans
      (transform_trace_iff target policy code renamed (renameTrace p trace)))

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming
