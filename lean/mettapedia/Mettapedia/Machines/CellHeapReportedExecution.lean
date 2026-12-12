module

public import Mettapedia.Machines.CellHeapControlState
public import Mettapedia.GSLT.Contracts.OccurrenceObservers

/-!
# Ordered-cell realization of nested environment traces

The event language combines actual edits, pushes, cuts, backtracking and
ordered reads. A read of an absent variable is an occurrence, not a missing
report. Compression projects to a silent event in the independent semantics.
The clock indexes this given command schedule; it is not an instruction cost.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapReportedExecution

open OrderedCellHeap CellHeapTrail CellHeapEnvironment CellHeapEnvSteps CellHeapControlState
open Mettapedia.GSLT.Contracts
open FiniteBindingEnvironment (Report EnvironmentMachine)

variable {Term : Type}

abbrev Trace (Term : Type) := Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace (Report Term)

inductive Command (Term : Type) where
  | edit (edit : Edit Term)
  | enter
  | backtrack (depth : Nat)
  | cut (bypass : Nat)
  | read (slots : List Nat)

def heapStep (machine : Machine Term) : Command Term → Option (Machine Term × List (Report Term))
  | .edit edit => (edit.onHeap machine).map fun next => (next, [])
  | .enter => some (machine.push, [])
  | .backtrack depth => (machine.backtrackTo depth).map fun next => (next, [])
  | .cut bypass => some (machine.cut bypass, [])
  | .read slots => some (machine, slots.map (observe machine.heap))

def Command.semantic : Command Term → FiniteBindingEnvironment.Command Term
  | .edit action => (action.update.map FiniteBindingEnvironment.Command.update).getD .silent
  | .enter => .enter
  | .backtrack depth => .backtrack depth
  | .cut bypass => .cut bypass
  | .read names => .read names

def mapStep (state : EnvironmentMachine Term) (command : Command Term) :
    Option (EnvironmentMachine Term × List (Report Term)) :=
  FiniteBindingEnvironment.step state command.semantic

private theorem mapStep_edit (state : EnvironmentMachine Term) (edit : Edit Term) :
    mapStep state (.edit edit) = (applyEdit state edit).map (fun next => (next, [])) := by
  cases edit <;> rfl

private theorem map_rel {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop}
    {left : Option A} {right : Option B} (related : Option.Rel R left right)
    {f : A → C} {g : B → D} (paired : ∀ a b, R a b → S (f a) (g b)) :
    Option.Rel S (left.map f) (right.map g) := by
  cases related with
  | none => exact .none
  | some relation => exact .some (paired _ _ relation)

private theorem bind_rel {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop}
    {left : Option A} {right : Option B} (related : Option.Rel R left right)
    {f : A → Option C} {g : B → Option D} (paired : ∀ a b, R a b → Option.Rel S (f a) (g b)) :
    Option.Rel S (left.bind f) (right.bind g) := by
  cases related with
  | none => exact .none
  | some relation => exact paired _ _ relation

def StepRelated (left : Machine Term × List (Report Term))
    (right : EnvironmentMachine Term × List (Report Term)) : Prop :=
  Matches left.1 right.1 ∧ left.2 = right.2

theorem step_simulates {machine : Machine Term} {state : EnvironmentMachine Term}
    (initial : Matches machine state) (command : Command Term) :
    Option.Rel StepRelated (heapStep machine command) (mapStep state command) := by
  cases command with
  | edit edit =>
    rw [mapStep_edit]
    exact map_rel (edit_preserves_matches initial edit) (fun _ _ similar => ⟨similar, rfl⟩)
  | enter => exact .some ⟨push_preserves_matches initial, rfl⟩
  | backtrack depth =>
    exact map_rel (backtrack_preserves_matches initial depth) (fun _ _ similar => ⟨similar, rfl⟩)
  | cut bypass => exact .some ⟨cut_preserves_matches initial bypass, rfl⟩
  | read slots =>
    exact .some ⟨initial, List.map_congr_left fun slot _ =>
      observe_eq_lookup initial.current.1 initial.current.2 slot⟩

def run {State : Type} (step : State → Command Term → Option (State × List (Report Term)))
    (state : State) : List (Command Term) → Option (State × Trace Term)
  | [] => some (state, [])
  | command :: rest => (step state command).bind fun tick =>
    (run step tick.1 rest).map fun tail => (tail.1, tick.2 :: tail.2)

def RunRelated (left : Machine Term × Trace Term) (right : EnvironmentMachine Term × Trace Term) : Prop :=
  Matches left.1 right.1 ∧ left.2 = right.2

/-- Exact simulation, including divergence in the choice stack shape being
impossible after a successful step. An invalid command declines on both
sides; the theorem never treats that decline as successful absence. -/
theorem run_simulates {machine : Machine Term} {state : EnvironmentMachine Term}
    (initial : Matches machine state) (commands : List (Command Term)) :
    Option.Rel RunRelated (run heapStep machine commands) (run mapStep state commands) := by
  induction commands generalizing machine state with
  | nil => exact .some ⟨initial, rfl⟩
  | cons command rest ih =>
    simp only [run]
    refine bind_rel (step_simulates initial command) (fun _ _ tick => ?_)
    exact map_rel (ih tick.1) (fun _ _ suffix => ⟨suffix.1, congrArg₂ List.cons tick.2 suffix.2⟩)

private theorem same_report_map {A B T : Type} {R : A → B → Prop} {left : Option A} {right : Option B}
    (similar : Option.Rel R left right) (f : A → T) (g : B → T) (same : ∀ a b, R a b → f a = g b) :
    left.map f = right.map g := by
  cases similar with
  | none => rfl
  | some related => exact congrArg some (same _ _ related)

theorem traces_identical {machine : Machine Term} {state : EnvironmentMachine Term}
    (initial : Matches machine state) (commands : List (Command Term)) :
    (run heapStep machine commands).map Prod.snd = (run mapStep state commands).map Prod.snd :=
  same_report_map (run_simulates initial commands) Prod.snd Prod.snd (fun _ _ same => same.2)

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand atFuel)

/-- All established occurrence observations are exact on complete command
runs. The observer uses its existing interpretation, not a new collector. -/
theorem at_every_demand {machine : Machine Term} {state : EnvironmentMachine Term}
    (initial : Matches machine state) (commands : List (Command Term)) (demand : Demand) :
    (run heapStep machine commands).map (fun out => OccurrenceObservers.observe demand out.2) =
      (run mapStep state commands).map (fun out => OccurrenceObservers.observe demand out.2) := by
  exact same_report_map (run_simulates initial commands) _ _
    (fun _ _ related => congrArg (OccurrenceObservers.observe demand) related.2)

/-- A bounded readout at the same logical tick observes the exact same
ordered prefix. A stopped prefix is not evidence of complete absence. -/
theorem bounded_reports {machine : Machine Term} {state : EnvironmentMachine Term}
    (initial : Matches machine state) (commands : List (Command Term)) (budget : Nat) :
    (run heapStep machine commands).map (fun out => atFuel budget out.2) =
      (run mapStep state commands).map (fun out => atFuel budget out.2) :=
  same_report_map (run_simulates initial commands) _ _ (fun _ _ related => congrArg (atFuel budget) related.2)

namespace Examples

def independent : EnvironmentMachine Nat := ⟨[], []⟩

theorem starting_empty : Matches CellHeapEnvSteps.Examples.emptyMachine independent := by
  refine ⟨CellHeapEnvSteps.Examples.empty_related, rfl, .nil, ?_, ?_⟩
  · intro _ present
    cases present
  · intro depth
    exact .none

def program : List (Command Nat) :=
  [.edit .allocate, .enter, .edit .allocate, .edit (.assign 0 7), .enter,
    .edit (.assign 1 9), .read [0,1,0,2], .cut 1, .backtrack 0, .read [0,1]]

theorem cut_commit_then_rollback_keeps_the_exact_ordered_trace :
    (run heapStep CellHeapEnvSteps.Examples.emptyMachine program).map
      (fun out => OccurrenceObservers.observe .ordered out.2) =
      some [some (.bound 7), some (.bound 9), some (.bound 7), none, some (.openClass 0), none] := by
  rw [at_every_demand starting_empty _ .ordered]
  rfl

theorem an_earlier_limit_does_not_claim_the_later_report :
    (run heapStep CellHeapEnvSteps.Examples.emptyMachine program).map (fun out => atFuel 7 out.2) =
      some [some (.bound 7), some (.bound 9), some (.bound 7), none] := by
  rw [bounded_reports starting_empty]
  rfl

def twoSaves : List (Command Nat) := [.edit .allocate, .enter, .edit (.assign 0 7), .enter]

/-- An undo to the outer alternative consumes the inner alternative. A
depth reused by a new save names that new environment, not the old one. -/
theorem nested_retry_cannot_revisit_a_discarded_alternative :
    let start := CellHeapEnvSteps.Examples.emptyMachine
    (run heapStep start (twoSaves ++ [.backtrack 0, .read [0]])).map
        (fun out => OccurrenceObservers.observe .ordered out.2) = some [some (.bound 7)] ∧
    run heapStep start (twoSaves ++ [.backtrack 1, .backtrack 0]) = none ∧
    (run heapStep start (twoSaves ++ [.backtrack 1, .edit (.assign 0 9), .enter,
      .backtrack 0, .read [0]])).map (fun out => OccurrenceObservers.observe .ordered out.2) =
        some [some (.bound 9)] := ⟨rfl, rfl, rfl⟩

end Examples

#print axioms step_simulates
#print axioms run_simulates
#print axioms at_every_demand
#print axioms bounded_reports
#print axioms Examples.cut_commit_then_rollback_keeps_the_exact_ordered_trace
#print axioms Examples.nested_retry_cannot_revisit_a_discarded_alternative

end Mettapedia.Machines.CellHeapReportedExecution
