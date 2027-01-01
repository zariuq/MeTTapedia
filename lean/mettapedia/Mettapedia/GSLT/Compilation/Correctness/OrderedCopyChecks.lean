module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyPrograms

/-!
# One copied job, with its typed records and its emitted path

Both adjacent child copies descend from slot zero. They carry the
same proof at separate receiving positions. The two guard copies
descend from slot two. Replacing both guard origins by slot three
leaves the emitted witnesses unchanged but loses coverage of slot
two. Replacing the slow step by a second quick step fails the
receiving premise test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open Native.Copying.Interpretation (Sends)
open Split.OpenJob (table)
open Structural (Event)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

def copiedTable : LanguageDef.Source := {table with rewrites := extended}

def distorted (child : Bool) : Phase :=
  {repeated true with copies := fun i n =>
    if i = 3 then
      if n = 0 then (if child then 1 else 2)
      else if n = 1 then (if child then 2 else 1)
      else if n = (if child then 2 else 3) then 2 else 0
    else 1}

def alternative (child : Bool) : Native.Copying.Interpretation :=
  {jobRoute true with phases := [distorted child,Phase.fromLayout (Split.use .back 3)]}

def runAt (r : Native.Copying.Interpretation) (e : RelationEnv) :=
  Native.Copying.Interpretation.accepts .rows r Batch.source Split.entry.language e receiver.definition Split.original

theorem reduced (r : Native.Copying.Interpretation) (e : RelationEnv) :
    runAt r e = Native.Copying.Interpretation.accepts .rows r Batch.source table e copiedTable Split.original :=
  Native.Copying.Interpretation.same_accepts .rows Batch.source
    (show Split.entry.language.rewrites = table.rewrites from Split.OpenJob.rules)
    (show receiver.definition.rewrites = copiedTable.rewrites from rules) r _

set_option maxHeartbeats 3000000 in
theorem controls :
    runAt (jobRoute false) Batch.target ∧ runAt (jobRoute true) Batch.target ∧
    ¬runAt (alternative false) Batch.target ∧ ¬runAt (alternative true) Batch.target ∧
    ¬runAt (jobRoute true) Batch.doubled ∧ ¬runAt (jobRoute false) Batch.missing ∧
    Native.Copying.Interpretation.accepts .native (jobRoute true) Batch.source Split.entry.language Batch.doubled
      receiver.definition Split.original := by
  simp only [reduced]
  rw [Native.Copying.Interpretation.same_accepts .native Batch.source
    (show Split.entry.language.rewrites = table.rewrites from Split.OpenJob.rules)
    (show receiver.definition.rewrites = copiedTable.rewrites from rules)]
  decide +kernel

theorem transported (both : Bool) :
    Sends .rows (jobRoute both) Batch.source Split.entry.language Batch.target
      receiver.definition Split.original := by
  apply Native.Copying.Interpretation.accepts_iff.mp
  cases both
  · exact controls.1
  · exact controls.2.1

theorem ordinal_lists :
    (repeated false).positions 3 4 = [0,1,2,2] ∧
    (repeated true).positions 3 4 = [0,0,1,2,2] ∧
    (Phase.fromLayout (Split.use .back 3)).positions 3 4 = [0,3] ∧
    (distorted false).positions 3 4 = [0,0,1,3,3] ∧
    (distorted true).positions 3 4 = [0,1,1,2,2] := by
  decide +kernel

theorem identical :
    (alternative false).steps Split.original = (jobRoute true).steps Split.original ∧
    (alternative true).steps Split.original ≠ (jobRoute true).steps Split.original := by
  decide +kernel

theorem child_paths :
    ((jobRoute true).slot 3 0).steps Split.slow = (Split.chosen.slot 3 0).steps Split.slow ∧
    ((jobRoute true).slot 3 1).steps Split.quick = (Split.chosen.slot 3 1).steps Split.quick ∧
    ((jobRoute true).slot 3 0).phases.length = 2 ∧
    ((jobRoute true).slot 3 1).phases.length = 1 := by
  decide +kernel

theorem surviving (both : Bool) :
    Observed (copied both) ∧ Observed Split.last ∧
    Event.program Split.earlier Split.p.event ∧
    ∀ order frames,
    ContextualReduction.Trace
      (segment .equational order frames (receiver.result Batch.target).program)
      [Native.Route.observation (copied both),Native.Route.observation Split.last]
      (scope (Split.chosen.term Split.original.start))
      (scope (Split.chosen.term Split.original.finish)) := by
  have sent := transported both
  refine ⟨(typed both).1,(typed both).2,Split.visible.1,?_⟩
  intro order frames
  exact (Native.Copying.Interpretation.emitted (A := Split.earlier) receiver Batch.target
    order .equational frames sent).2.2

#print axioms controls
#print axioms ordinal_lists
#print axioms identical
#print axioms child_paths
#print axioms surviving

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies
