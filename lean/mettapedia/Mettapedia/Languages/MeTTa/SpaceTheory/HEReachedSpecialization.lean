module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedLiveReplay

/-!
# HE's same rules with entered asks specialized

The specialized selector runs the actual reached evaluator rules
with a compiled plan for that store and checked offer family. The
prefix and report theorems retain the whole name correspondence;
they do not freshen each result independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedSpecialization

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Result)
open HEFocused (Focus restore)
open HENativeOnTransform (Presentation)
open HEReachedOffers (Provider)
open HEReachedExecution (start specializing executeUsing reportUsing executeUsing_eq reportUsing_eq)
open HEReachedStepCoverage (PrimitiveReads)
open HEReachedLiveReplay (WorldNames Linked visibleAt entryNames)
open HEWorldStepRenaming (renameTrace)
open EvaluationObservations (heEmit heView)
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes batches completed reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.Machines.TIsa.Derivation.Conditions (AskKey)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings)

local notation "RTm" =>
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic.Tm

variable {Context World : Type}

theorem compiled_prefix_iff (known : AskKey Nat RTm Bindings → Bool)
    (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (reads : PrimitiveReads source)
    (initial final : Focus Context World) (fresh : HEEquationTickets.retained initial = [])
    (ticks : Nat) (trace : Trace Result) :
    (∃ path : ExecutionPath (HEControlOnTransform.source source.environment p) (restore initial) (restore final),
      path.length = ticks ∧ batches heEmit ((nodes path).map heView) = trace) ↔
    ∃ commands after names,
      executeUsing (specializing known) code source p (visibleAt law (entryNames law visible initial))
        (fun _ => true) commands (start code initial) = some after ∧
      commands.length = ticks ∧ Linked law (entryNames law visible initial) names final trace after := by
  simpa only [executeUsing_eq] using
    (HEReachedLiveReplay.prefix_iff code source p law visible reads initial final fresh ticks trace)

theorem compiled_reports_iff (known : AskKey Nat RTm Bindings → Bool)
    (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (law : WorldNames source.environment) (visible : List String) (reads : PrimitiveReads source)
    (initial : Focus Context World) (fresh : HEEquationTickets.retained initial = []) (demand : Demand)
    (answer : Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result demand) :
    reports (completed (sys := HEControlOnTransform.source source.environment p)
      heView (·.finished = true) heEmit (restore initial)) demand answer ↔
    ∃ trace final commands after names, observe demand trace = answer ∧
      executeUsing (specializing known) code source p (visibleAt law (entryNames law visible initial))
        (fun _ => true) commands (start code initial) = some after ∧
      Linked law (entryNames law visible initial) names final trace after ∧
      reportUsing (specializing known) code source p (visibleAt law (entryNames law visible initial))
        (fun _ => true) commands initial demand = some (observe demand (renameTrace names trace)) := by
  simpa only [executeUsing_eq, reportUsing_eq] using
    (HEReachedLiveReplay.reports_iff code source p law visible reads initial fresh demand answer)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedSpecialization
