module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScopedIf
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScopedTransfer
public import Mettapedia.Languages.MeTTa.HE.Spec.EquationFrontierFrames

/-!
# Runs of HE's machine with their answers: every run, by continuation

* `Good`, `EveryRunInOrder`, `Good.every_run`: every run of HE's machine from a configuration
  finishes and publishes the given answers, in order; a complete run exists.
* `good_of_finishes`, `every_run_of_finishes`: an every-run result stated by
  `ScopedTransfer.FinishesInOrder` is one stated by `Good`, so earlier every-run results transfer
  as they stand.
* `good_det` and the continuation and task steps of HE's machine (`good_publish`, `good_top`, the
  frame lemmas).

A program whose runs must be built directly (a declared branch of `if`) needs combinators, given
here in the same continuation form as `EveryRunFinishes`:

* `good_of_model`: a configuration that steps, all of whose successors are good, is good.
* `GoodRuns`, `GoodQuery`: every run from pending work on a value (from a query of a call) goes on to
  the target, under every continuation good on the answers.
* `good_data`: a data atom; `good_cast`: a data atom's cast under any demand, whose continuation also
  receives the type match that produced the result frame; `good_deliver_closed`.
* `good_branches`, `good_tuple`, `good_calls`: the tuple traversal and the calls continuation.
* `good_query_absent`: a query with an empty region returns the call.
* `good_equations`, `good_query_bodies`: a query whose rows have closed bodies: one work per row,
  each body run at its work's frame. The works' records are not consulted, since a closed body is
  read as it is at every frame.
* `good_node`: a call whose root HE interprets as a tuple: the argument product, the calls of each
  combination, the publication; `good_constructor`: a head with no equation.
* `good_entry`: from the entry of a term.

## Controls

* `Controls.symbol_runs` (positive): a symbol runs to itself.
* `Controls.constructor_runs` (positive): `(pair yes no)` runs to itself through `good_node`.
* `Controls.target_fixed` (negative): the published target is fixed by the run: `(pair yes no)` does
  not go on to the target `[(pair no yes)]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
namespace RunsWithAnswers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE (Space Bindings isErrorAtom isEmptyOrError)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork EquationFrontierRel)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Result CastLookup Frame)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (LocalStepWith load)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation (TypeSubst)
open Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge (AtomOccurs)
open HEOnTheStep (HEConfig)
open Mettapedia.Languages.MeTTa.PeTTa
open ServiceFootprints EntryToQuery AnswerBags EveryRun BoundVariables NestedArguments
  NestedEveryRun NestedValues NestedCalls MarkedValues CompoundBindings EveryRunFinishes
  ScopedTransfer

variable {dispatch : GroundedDispatch} {lookup : CastLookup} {policy : Policy} {target : List Atom}

/-! ## Every run of HE's machine, with its answers -/

/-- **Every run of HE's machine from `x` finishes and publishes `target`**: `x` is final with
`target` published, or `x` can step and every successor is such. -/
inductive Good (dispatch : GroundedDispatch) (lookup : CastLookup) (policy : Policy)
    (target : List Atom) : HEConfig → Prop
  | final {space : Space} {emitted : List Result} :
      emitted.map (fun r => r.1.erase) = target →
      Good dispatch lookup policy target ⟨space, .returning [], [], emitted⟩
  | step {x : HEConfig} : (∃ y, HEStep dispatch lookup policy x y) →
      (∀ y, HEStep dispatch lookup policy x y → Good dispatch lookup policy target y) →
      Good dispatch lookup policy target x

theorem Good.next {x y : HEConfig} (good : Good dispatch lookup policy target x)
    (step : HEStep dispatch lookup policy x y) : Good dispatch lookup policy target y := by
  cases good with
  | final => exact absurd step final_no_step
  | step _ all => exact all y step

theorem Good.reaches {x y : HEConfig} (good : Good dispatch lookup policy target x)
    (run : Relation.ReflTransGen (HEStep dispatch lookup policy) x y) :
    Good dispatch lookup policy target y := by
  induction run with
  | refl => exact good
  | tail _ step ih => exact ih.next step

theorem Good.acc {x : HEConfig} (good : Good dispatch lookup policy target x) :
    Acc (fun b a => HEStep dispatch lookup policy a b) x := by
  induction good with
  | final => exact Acc.intro _ fun y step => absurd step final_no_step
  | step _ _ ih => exact Acc.intro _ fun y step => ih y step

theorem Good.published {space : Space} {emitted : List Result}
    (good : Good dispatch lookup policy target ⟨space, .returning [], [], emitted⟩) :
    emitted.map (fun r => r.1.erase) = target := by
  cases good with
  | final same => exact same
  | step moves _ =>
      obtain ⟨y, step⟩ := moves
      exact absurd step final_no_step

theorem Good.exists_final {x : HEConfig} (good : Good dispatch lookup policy target x) :
    ∃ (space : Space) (emitted : List Result),
      Relation.ReflTransGen (HEStep dispatch lookup policy) x ⟨space, .returning [], [], emitted⟩ := by
  induction good with
  | final => exact ⟨_, _, .refl⟩
  | step moves _ ih =>
      obtain ⟨y, step⟩ := moves
      obtain ⟨space, emitted, run⟩ := ih y step
      exact ⟨space, emitted, .head step run⟩

/-- **Every run of HE's machine from the entry of `c` finishes with `L`, in order, and one exists.** -/
def EveryRunInOrder (dispatch : GroundedDispatch) (lookup : CastLookup) (policy : Policy) (space : Space)
    (c : Atom) (L : List Atom) : Prop :=
  (∃ answers : List Result,
    Relation.ReflTransGen (HEStep dispatch lookup policy) (load space c Atom.undefinedType)
      (final space answers)) ∧
  (∀ emitted : List Result,
    Relation.ReflTransGen (HEStep dispatch lookup policy) (load space c Atom.undefinedType)
      (final space emitted) → emitted.map (fun r => r.1.erase) = L) ∧
  Acc (fun b a => HEStep dispatch lookup policy a b) (load space c Atom.undefinedType) ∧
  ∀ y, Relation.ReflTransGen (HEStep dispatch lookup policy) (load space c Atom.undefinedType) y →
    (∃ z, HEStep dispatch lookup policy y z) ∨
      ∃ emitted : List Result, y = final space emitted ∧ emitted.map (fun r => r.1.erase) = L

theorem Good.every_run {space : Space} {c : Atom} {L : List Atom}
    (good : Good dispatch lookup policy L (load space c Atom.undefinedType)) :
    EveryRunInOrder dispatch lookup policy space c L := by
  refine ⟨?_, fun emitted run => (good.reaches run).published, good.acc, fun y run => ?_⟩
  · obtain ⟨space', emitted, run⟩ := good.exists_final
    have same : space' = space := space_fixed run
    subst same
    exact ⟨emitted, run⟩
  · have here := good.reaches run
    cases here with
    | final same =>
        have fixed := space_fixed run
        simp only at fixed
        subst fixed
        exact Or.inr ⟨_, rfl, same⟩
    | step moves _ => exact Or.inl moves

/-- **An every-run result stated by `FinishesInOrder` is one stated by `Good`.** -/
theorem good_of_finishes {space : Space} {c : Atom} {L : List Atom}
    (finishes : FinishesInOrder dispatch lookup policy space c L) :
    Good dispatch lookup policy L (load space c Atom.undefinedType) := by
  obtain ⟨acc, every⟩ := finishes
  have each : ∀ y, Acc (fun b a => HEStep dispatch lookup policy a b) y →
      Relation.ReflTransGen (HEStep dispatch lookup policy) (load space c Atom.undefinedType) y →
      Good dispatch lookup policy L y := by
    intro y accY
    induction accY with
    | intro y _ ih =>
        intro path
        rcases every y path with ⟨z, step⟩ | ⟨emitted, rfl, same⟩
        · exact .step ⟨z, step⟩ fun z' step' => ih z' step' (path.tail step')
        · exact .final same
  exact each _ acc .refl

/-- **An every-run result stated by `FinishesInOrder` gives `EveryRunInOrder`.** -/
theorem every_run_of_finishes {space : Space} {c : Atom} {L : List Atom}
    (finishes : FinishesInOrder dispatch lookup policy space c L) :
    EveryRunInOrder dispatch lookup policy space c L :=
  (good_of_finishes finishes).every_run

/-! ## Steps of HE's machine -/

/-- A unique step. -/
theorem good_det {x y : HEConfig} (moves : HEStep dispatch lookup policy x y)
    (only : ∀ z, HEStep dispatch lookup policy x z → z = y)
    (next : Good dispatch lookup policy target y) : Good dispatch lookup policy target x :=
  .step ⟨y, moves⟩ fun z step => by rw [only z step]; exact next

open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (deterministicStep
  step_deterministic_iff) in
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control) in
theorem good_deterministic {space : Space} {emitted : List Result}
    {before after : Control} {stack remaining : List Continuation}
    (computed : deterministicStep (before, stack) = some (after, remaining))
    (next : Good dispatch lookup policy target ⟨space, after, remaining, emitted⟩) :
    Good dispatch lookup policy target ⟨space, before, stack, emitted⟩ :=
  good_det ((step_deterministic_iff computed _).mpr rfl)
    (fun z step => (step_deterministic_iff computed z).mp step) next

section Frames

variable {space : Space} {stack : List Continuation} {emitted : List Result} {live : List Atom}
  {scope : List String}

theorem good_singleton {R : List Result}
    (next : Good dispatch lookup policy target ⟨space, .returning (R.map Completed.tupleSingleton),
      stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .singleton :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_branches_frame {tail : List Entry.Value} {heads : List Result}
    (next : Good dispatch lookup policy target ⟨space, .work (.branches live scope tail heads),
      stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning heads,
      .branches live scope tail :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_tupleTail {head : Entry.Value} {R : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .returning (R.map (Completed.tuplePrepend head)), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .tupleTail head :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_append {remaining : Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual.Task}
    {R : List Result}
    (next : Good dispatch lookup policy target ⟨space, .work remaining, .prepend R :: stack,
      emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .append remaining :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_prepend {selected R : List Result}
    (next : Good dispatch lookup policy target ⟨space, .returning (selected ++ R), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .prepend selected :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_calls_frame {expected : Atom} {rows : List Result}
    (next : Good dispatch lookup policy target ⟨space, .work (.calls live scope expected rows),
      stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning rows,
      .calls live scope expected :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_diagnostics {errors : List Atom} {activation : Frame} {R : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .returning (R ++ Completed.diagnosticResults errors activation), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R,
      .diagnostics errors activation :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_boundaryBatch_frame {caller : Option Atom} {site : Completed.Boundary}
    {rows : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.boundaryBatch live scope caller site rows), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning rows,
      .boundaryBatch live scope caller site :: stack, emitted⟩ :=
  good_deterministic rfl next

/-- The publication frame: every answer is answerable, so all are kept. -/
theorem good_publish {R : List Result} {original : Atom} (clean : ∀ r ∈ R, Answerable r.1.erase)
    (next : Good dispatch lookup policy target ⟨space,
      .returning (R.map (Completed.publishResult policy original)), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .publish original :: stack, emitted⟩ := by
  have unchanged : R.map (Completed.readResult policy) = R :=
    map_fixed fun r member => HERuns.readResult_closed policy r (clean r member).closed
  have selected : Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel
      (fun result : Result => isErrorAtom result.1.erase) (R.map (Completed.readResult policy)) R := by
    rw [unchanged]
    exact HERuns.success_all R fun r member => (clean r member).notError
  refine good_det (.internal (.publish selected)) (fun z step => ?_) next
  cases step with
  | internal l =>
      cases l with
      | publish chosen =>
          rw [Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel.functional chosen
            selected]

/-- **The top level drains its batch**: the publication rule moves the answers one by one. -/
theorem good_top : ∀ (R emitted : List Result),
    (emitted ++ R).map (fun r => r.1.erase) = target →
    Good dispatch lookup policy target ⟨space, .returning R, [], emitted⟩
  | [], emitted, same => .final (by simpa using same)
  | r :: rs, emitted, same => good_det .publish (fun z step => by
      cases step with
      | internal l => cases l
      | publish => rfl) (good_top rs (emitted ++ [r]) (by simpa using same))

theorem good_tuple_singleton {v : Entry.Value} {activation : Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.atom live scope v Atom.undefinedType activation), .singleton :: stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.tuple live scope [v] activation), stack,
      emitted⟩ :=
  good_deterministic rfl next

theorem good_tuple_cons {head second : Entry.Value} {remaining : List Entry.Value}
    {activation : Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.atom (.expression ((second :: remaining).map Entry.Value.erase) :: live) scope head
        Atom.undefinedType activation), .branches live scope (second :: remaining) :: stack,
        emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.tuple live scope (head :: second :: remaining) activation), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_branches_nil {tail : List Entry.Value}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.branches live scope tail []), stack,
      emitted⟩ :=
  good_deterministic rfl next

theorem good_branches_cons {tail : List Entry.Value} {head : Result} {heads : List Result}
    (clean : ¬ IsEmptyOrErrorRel head.1.erase)
    (next : Good dispatch lookup policy target ⟨space,
      .work (.tuple (head.1.erase :: live) scope tail head.2),
      .tupleTail head.1 :: .append (.branches live scope tail heads) :: stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.branches live scope tail (head :: heads)),
      stack, emitted⟩ :=
  good_det (.internal (.branchesContinue clean)) (fun z step => by
    cases step with
    | internal l =>
        cases l with
        | branchesStopped stopped => exact absurd stopped clean
        | branchesContinue _ => rfl) next

theorem good_calls_nil {expected : Atom}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.calls live scope expected []), stack,
      emitted⟩ :=
  good_deterministic rfl next

theorem good_calls_cons {expected : Atom} {head : Result} {heads : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.call live scope head.1 expected head.2),
      .append (.calls live scope expected heads) :: stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.calls live scope expected (head :: heads)),
      stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_equations_nil {original : Entry.Value} {expected : Atom} {activation : Frame}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.equations live scope original expected activation []), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_boundary_producer {caller : Option Atom} {value : Entry.Value} {activation : Frame}
    (raw : ¬ Completed.FunctionPending policy value)
    (next : Good dispatch lookup policy target ⟨space, .returning [(value, activation)], stack,
      emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.boundary live scope caller .producer value activation), stack, emitted⟩ :=
  good_det (.internal (.boundaryProducerRaw raw)) (fun z step => by
    cases step with
    | internal l =>
        cases l with
        | boundaryProducerRaw _ => rfl
        | boundaryProducerFunction pending => exact absurd pending raw) next

theorem good_boundaryBatch_nil {caller : Option Atom} {site : Completed.Boundary}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.boundaryBatch live scope caller site []),
      stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_boundaryBatch_cons {caller : Option Atom} {site : Completed.Boundary} {head : Result}
    {heads : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.boundary live scope caller site head.1 head.2),
      .append (.boundaryBatch live scope caller site heads) :: stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.boundaryBatch live scope caller site (head :: heads)), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_boundary_returned {caller : Option Atom} {original value : Entry.Value}
    {expected : Atom} {activation : Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.returned live scope original expected value activation), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.boundary live scope caller (.returned original expected) value activation), stack,
        emitted⟩ :=
  good_deterministic rfl next

theorem good_returned_evaluate {original value : Entry.Value} {expected : Atom} {activation : Frame}
    (notRefused : value.erase ≠ Atom.notReducible) (notStopped : ¬ IsEmptyOrErrorRel value.erase)
    (next : Good dispatch lookup policy target ⟨space,
      .work (.atom live scope value expected activation), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.returned live scope original expected value activation), stack, emitted⟩ :=
  good_det (.internal (.returnEvaluate notRefused notStopped)) (fun z step => by
    cases step with
    | internal l =>
        cases l with
        | returnRefused refused => exact absurd refused notRefused
        | returnStopped stopped => exact absurd stopped notStopped
        | returnEvaluate _ _ => rfl) next

theorem good_invocations_nil {expected : Atom} {signature : SelectedTypePolicy}
    {operator : Entry.Value} {arguments : List Entry.Value}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.invocations live scope expected signature operator arguments []), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_invocations_cons {expected : Atom} {signature : SelectedTypePolicy}
    {operator : Entry.Value} {arguments : List Entry.Value} {activation : Frame}
    {activations : List Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.function (Completed.invocationReturnType signature :: live) scope expected signature
        operator arguments activation),
      .calls live scope (Completed.invocationReturnType signature) ::
        .append (.invocations live scope expected signature operator arguments activations) ::
          stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.invocations live scope expected signature operator arguments
        (activation :: activations)), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_functionStart {expected : Atom} {signature : SelectedTypePolicy}
    {operator : Entry.Value} {arguments : List Entry.Value} {activation : Frame}
    (arity : arguments.length = signature.argumentTypes.length)
    (next : Good dispatch lookup policy target ⟨space,
      .work (.atom (signature.functionType :: arguments.map Entry.Value.erase ++ live)
        (scope ++ expectedApplicationScope
          (.expression ((operator :: arguments).map Entry.Value.erase)) expected)
        operator signature.functionType activation),
      .functionHeads live scope (arguments.zip signature.argumentTypes) :: stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.function live scope expected signature operator arguments activation), stack,
      emitted⟩ :=
  good_det (.internal (.functionStart arity)) (fun z step => by
    cases step with
    | internal l => cases l; rfl) next

theorem good_functionHeads_frame {requests : List Completed.ArgumentRequest} {heads : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.functionBranches live scope requests heads), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning heads,
      .functionHeads live scope requests :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_functionBranches_nil {requests : List Completed.ArgumentRequest}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.functionBranches live scope requests []),
      stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_functionBranches_continue {requests : List Completed.ArgumentRequest}
    {head : Result} {heads : List Result} (notStopped : ¬ IsEmptyOrErrorRel head.1.erase)
    (next : Good dispatch lookup policy target ⟨space,
      .work (.arguments (head.1.erase :: live) scope requests head.2),
      .functionAssemble head.1 :: .append (.functionBranches live scope requests heads) :: stack,
      emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.functionBranches live scope requests (head :: heads)), stack, emitted⟩ :=
  good_det (.internal (.functionBranchesContinue notStopped)) (fun z step => by
    cases step with
    | internal l =>
        cases l with
        | functionBranchesStopped stopped => exact absurd stopped notStopped
        | functionBranchesContinue _ => rfl) next

theorem good_functionAssemble {head : Entry.Value} {R : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .returning (R.map (Completed.functionAssemble head)), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .functionAssemble head :: stack,
      emitted⟩ :=
  good_deterministic rfl next

theorem good_argumentsNil {activation : Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .returning [(Entry.Value.argumentPacket [], activation)], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .work (.arguments live scope [] activation), stack,
      emitted⟩ :=
  good_deterministic rfl next

theorem good_argumentsCons {request : Completed.ArgumentRequest}
    {requests : List Completed.ArgumentRequest} {activation : Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.atom (Completed.argumentScope requests ++ live) scope request.1 request.2 activation),
      .arguments live scope request.1 requests :: stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.arguments live scope (request :: requests) activation), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_arguments_frame {original : Entry.Value} {requests : List Completed.ArgumentRequest}
    {heads : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .work (.argumentBranches live scope original requests heads), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning heads,
      .arguments live scope original requests :: stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_argumentBranches_nil {original : Entry.Value}
    {requests : List Completed.ArgumentRequest}
    (next : Good dispatch lookup policy target ⟨space, .returning [], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.argumentBranches live scope original requests []), stack, emitted⟩ :=
  good_deterministic rfl next

theorem good_argumentBranches_continue {original : Entry.Value}
    {requests : List Completed.ArgumentRequest} {head : Result} {heads : List Result}
    (notStopped : ¬ Completed.ArgumentStopped original head)
    (next : Good dispatch lookup policy target ⟨space,
      .work (.arguments (head.1.erase :: live) scope requests head.2),
      .argumentTail head.1 :: .append (.argumentBranches live scope original requests heads) ::
        stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.argumentBranches live scope original requests (head :: heads)), stack, emitted⟩ :=
  good_det (.internal (.argumentBranchesContinue notStopped)) (fun z step => by
    cases step with
    | internal l =>
        cases l with
        | argumentBranchesStopped stopped => exact absurd stopped notStopped
        | argumentBranchesContinue _ => rfl) next

theorem good_argumentTail {head : Entry.Value} {R : List Result}
    (next : Good dispatch lookup policy target ⟨space,
      .returning (R.map (Completed.argumentPrepend head)), stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space, .returning R, .argumentTail head :: stack, emitted⟩ :=
  good_deterministic rfl next

/-- Pending work under an `Atom` demand: delivery is the only step. -/
theorem good_atom_demand {value : Entry.Value} {activation : Frame}
    (next : Good dispatch lookup policy target
      ⟨space, .returning [(activation.read policy value, activation)], stack, emitted⟩) :
    Good dispatch lookup policy target
      ⟨space, .work (.atom live scope value Atom.atomType activation), stack, emitted⟩ :=
  good_det (.internal (.delivered (Entry.atom_demand _ _ _)))
    (fun _ step => AtomDemands.atom_demand_step step) next

end Frames

/-! ## The continuation form -/

/-- **Every run of HE's machine from pending work on `v` goes on to `target`, with answers
`L`**: under every continuation stack good on every batch whose atoms are `L`, pending work on `v`
is good. -/
def GoodRuns (dispatch : GroundedDispatch) (lookup : CastLookup) (policy : Policy)
    (target : List Atom) (atoms : List Atom) (v : Entry.Value) (L : List Atom) : Prop :=
  ∀ (live : List Atom) (scope : List String) (activation : Frame) (stack : List Continuation)
    (emitted : List Result),
    (∀ R : List Result, R.map (fun r => r.1.erase) = L →
      Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
    Good dispatch lookup policy target ⟨Space.ofList atoms,
      .work (.atom live scope v Atom.undefinedType activation), stack, emitted⟩

/-- **Every query of `(f vals)`, on every call value, goes on to `target`, with answers `A`.** -/
def GoodQuery (dispatch : GroundedDispatch) (lookup : CastLookup) (policy : Policy)
    (target : List Atom) (atoms : List Atom) (f : String) (vals A : List Atom) : Prop :=
  ∀ (live : List Atom) (scope : List String) (activation : Frame) (value : Entry.Value),
    value.erase = .expression (.symbol f :: vals) →
    ∀ (stack : List Continuation) (emitted : List Result),
      (∀ R : List Result, R.map (fun r => r.1.erase) = A →
        Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
      Good dispatch lookup policy target ⟨Space.ofList atoms,
        .work (.call live scope value Atom.undefinedType activation), stack, emitted⟩

/-- **A configuration that steps, all of whose successors are good, is good.** -/
theorem good_of_model {x : HEConfig} (moves : ∃ y, HEStep dispatch lookup policy x y)
    (all : ∀ y, HEStep dispatch lookup policy x y → Good dispatch lookup policy target y) :
    Good dispatch lookup policy target x :=
  .step moves all

/-- **From the entry of a term**: the top level drains the answers. -/
theorem good_entry {atoms : List Atom} {c : Atom} {L : List Atom}
    (runs : GoodRuns dispatch lookup policy L atoms (Entry.Value.ofAtom c) L) :
    Good dispatch lookup policy L (load (Space.ofList atoms) c Atom.undefinedType) :=
  runs [] [] Completed.Frame.empty [] [] fun R eraseR =>
    good_top R [] (by rw [List.nil_append]; exact eraseR)

/-! ## Data atoms and casts -/

/-- **A data atom**: its cast is the only step, and every cast result is the atom. -/
theorem good_data (answers : AnswersUndefined lookup) (undefinedDemand : UndefinedDemandLookup lookup)
    (atoms : List Atom) {d : Atom} (data : DataAtom d) :
    GoodRuns dispatch lookup policy target atoms (Entry.Value.ofAtom d) [d] := by
  intro live scope activation stack emitted cont
  have entry : Entry.Rel policy.reentry (activation.read policy (Entry.Value.ofAtom d)).status
      (activation.read policy (Entry.Value.ofAtom d)).erase Atom.undefinedType .cast := by
    simp only [CompleteRun.read_data policy activation data, Entry.Value.erase_ofAtom, data.status]
    exact data.entry policy.reentry
  refine .step ⟨_, CompleteRun.cast_step_frame (dispatch := dispatch) (policy := policy) answers
    (Space.ofList atoms) data activation live scope stack emitted⟩ ?_
  intro y step
  have model := step
  cases model with
  | internal l =>
      cases l with
      | delivered entered => cases Entry.functional entered entry
      | cast entered batch related =>
          have derived : Completed.AtomRel (Space.ofList atoms) dispatch lookup _ _ _ _ _ _
              (policy := policy) := .cast entered batch related
          obtain ⟨after, rfl⟩ := data_source undefinedDemand data derived
          exact cont _ (by simp)
      | atomTuple entered => cases Entry.functional entered entry
      | atomFunction entered => cases Entry.functional entered entry
      | atomFallback entered => cases Entry.functional entered entry
      | atomSelectionFailed entered => cases Entry.functional entered entry

/-- **A data atom's cast under any demand and any lookup**: some answer of one type renews the
frame, every answer holds a type the demand accepts, and every cast result is the atom at a frame
reached by a type match of the demand with one of the answered types. -/
theorem good_cast {space : Space} {live : List Atom} {scope : List String}
    {stack : List Continuation} {emitted : List Result} {d E : Atom}
    (data : DataAtom d) (entry : Entry.Rel policy.reentry .active d E .cast) {frame : Frame}
    (firstStep : ∃ (T : Atom) (after : Frame),
      lookup (invocationTypeScope scope live d E frame.bindings) space frame.bindings d E [T] ∧
        Completed.Frame.TypeRenewRel policy E T frame after)
    (accepts : ∀ types, lookup (invocationTypeScope scope live d E frame.bindings) space
      frame.bindings d E types →
      ∃ actual ∈ types, ∃ output, policy.matching.Rel E actual frame.bindings output)
    (next : ∀ after : Frame,
      (∃ types actual, lookup (invocationTypeScope scope live d E frame.bindings) space
        frame.bindings d E types ∧ actual ∈ types ∧
          policy.matching.Rel E actual frame.bindings after.bindings) →
      Good dispatch lookup policy target ⟨space,
        .returning [(Entry.Value.ofAtom d, after)], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.atom live scope (Entry.Value.ofAtom d) E frame), stack, emitted⟩ := by
  obtain ⟨T, after, queried, renewed⟩ := firstStep
  refine .step ⟨_, ScopedIf.renewed_cast_step_any dispatch policy (answerable_of_data data).closed
    entry queried renewed stack emitted⟩ ?_
  have entry' : Entry.Rel policy.reentry (frame.read policy (Entry.Value.ofAtom d)).status
      (frame.read policy (Entry.Value.ofAtom d)).erase E .cast := by
    simp only [CompleteRun.read_data policy frame data, Entry.Value.erase_ofAtom, data.status]
    exact entry
  intro y step
  have model := step
  cases model with
  | internal l =>
      cases l with
      | delivered entered => cases Entry.functional entered entry'
      | cast _ batch related =>
          rw [CompleteRun.read_data policy frame data, Entry.Value.erase_ofAtom] at batch related
          cases batch with
          | success answered split _ matched =>
              obtain ⟨r, rs, first, rest, rfl⟩ := List.forall₂_cons_left_iff.mp related
              obtain rfl := List.forall₂_nil_left_iff.mp rest
              have value : r.1 = Entry.Value.ofAtom d := by
                have payload := first.payload
                split at payload <;> exact payload
              have readout := first.readout
              obtain ⟨rv, rf⟩ := r
              simp only at value
              subst value
              simp only [Completed.rawResult, Prod.mk.injEq] at readout
              obtain ⟨-, rfl⟩ := readout
              refine next rf ⟨_, _, answered, ?_, matched⟩
              rw [split]
              simp
          | failure answered rejected =>
              obtain ⟨actual, member, output, matched⟩ := accepts _ answered
              exact (rejected actual member output matched).elim
      | atomTuple entered => cases Entry.functional entered entry'
      | atomFunction entered => cases Entry.functional entered entry'
      | atomFallback entered => cases Entry.functional entered entry'
      | atomSelectionFailed entered => cases Entry.functional entered entry'

/-- A data atom's cast, when the result frame is not needed. -/
theorem good_data_cast {space : Space} {live : List Atom} {scope : List String}
    {stack : List Continuation} {emitted : List Result} {d E : Atom}
    (data : DataAtom d) (entry : Entry.Rel policy.reentry .active d E .cast) {frame : Frame}
    (firstStep : ∃ (T : Atom) (after : Frame),
      lookup (invocationTypeScope scope live d E frame.bindings) space frame.bindings d E [T] ∧
        Completed.Frame.TypeRenewRel policy E T frame after)
    (accepts : ∀ types, lookup (invocationTypeScope scope live d E frame.bindings) space
      frame.bindings d E types →
      ∃ actual ∈ types, ∃ output, policy.matching.Rel E actual frame.bindings output)
    (next : ∀ after : Frame, Good dispatch lookup policy target ⟨space,
      .returning [(Entry.Value.ofAtom d, after)], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.atom live scope (Entry.Value.ofAtom d) E frame), stack, emitted⟩ :=
  good_cast data entry firstStep accepts fun after _ => next after

/-- A closed atom under an `Atom` demand is delivered as it is. -/
theorem good_deliver_closed {space : Space} {live : List Atom} {scope : List String}
    {stack : List Continuation} {emitted : List Result} {a : Atom}
    (closed : ∀ name, ¬ AtomOccurs a name) {frame : Frame}
    (next : Good dispatch lookup policy target ⟨space,
      .returning [(Entry.Value.ofAtom a, frame)], stack, emitted⟩) :
    Good dispatch lookup policy target ⟨space,
      .work (.atom live scope (Entry.Value.ofAtom a) Atom.atomType frame), stack, emitted⟩ :=
  good_atom_demand (by rw [HERuns.read_closed policy frame closed]; exact next)

/-! ## Tuples -/

/-- **The branches of a tuple's head**: each answer's tail is a good tuple. -/
theorem good_branches (atoms : List Atom) {live : List Atom} {scope : List String}
    {tail : List Entry.Value} {Ts : List (List Atom)}
    (tailGood : ∀ (live' : List Atom) (activation : Frame) (stack : List Continuation)
      (emitted : List Result),
      (∀ R : List Result, R.map (fun r => r.1.erase) = Ts.map Atom.expression →
        Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
      Good dispatch lookup policy target ⟨Space.ofList atoms,
        .work (.tuple live' scope tail activation), stack, emitted⟩)
    (tailClean : ∀ c ∈ Ts, ∃ c0 cs, c = c0 :: cs ∧ Answerable c0) :
    ∀ (heads : List Result), (∀ h ∈ heads, Answerable h.1.erase) →
      ∀ (stack : List Continuation) (emitted : List Result),
        (∀ R : List Result, R.map (fun r => r.1.erase) =
            heads.flatMap (fun h => Ts.map fun c => Atom.expression (h.1.erase :: c)) →
          Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
        Good dispatch lookup policy target ⟨Space.ofList atoms,
          .work (.branches live scope tail heads), stack, emitted⟩
  | [], _, stack, emitted, cont => good_branches_nil (cont [] rfl)
  | h :: hs, clean, stack, emitted, cont => by
      have hClean := clean h List.mem_cons_self
      apply good_branches_cons hClean.notStopped
      apply tailGood (h.1.erase :: live) h.2
        (.tupleTail h.1 :: .append (.branches live scope tail hs) :: stack) emitted
      intro Rt eraseRt
      apply good_tupleTail
      apply good_append
      apply good_branches atoms tailGood tailClean hs
        (fun x member => clean x (List.mem_cons_of_mem _ member))
        (.prepend (Rt.map (Completed.tuplePrepend h.1)) :: stack) emitted
      intro Rh eraseRh
      apply good_prepend
      apply cont
      have pointwise : ∀ r ∈ Rt, (Completed.tuplePrepend h.1 r).1.erase =
          HENested.prependAtom h.1.erase r.1.erase := by
        intro r member
        have inTs : r.1.erase ∈ Ts.map Atom.expression := by
          rw [← eraseRt]
          exact List.mem_map.mpr ⟨r, member, rfl⟩
        obtain ⟨c, cMem, cEq⟩ := List.mem_map.mp inTs
        obtain ⟨c0, cs, rfl, clean0⟩ := tailClean c cMem
        rw [tuplePrepend_erase_any h.1 cEq.symm clean0, ← cEq]
        rfl
      rw [List.map_append, eraseRh, List.flatMap_cons, List.map_map]
      congr 1
      have mapped : (Rt.map ((fun r : Result => r.1.erase) ∘ Completed.tuplePrepend h.1)) =
          (Rt.map fun r => r.1.erase).map (HENested.prependAtom h.1.erase) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro r member
        exact pointwise r member
      rw [mapped, eraseRt, List.map_map]
      rfl

/-- **The tuple traversal**, for every successor. -/
theorem good_tuple (atoms : List Atom) :
    ∀ (vs : List Entry.Value) (Ls : List (List Atom)), vs ≠ [] →
      List.Forall₂ (fun v L => GoodRuns dispatch lookup policy target atoms v L ∧
        ∀ a ∈ L, Answerable a) vs Ls →
      ∀ (live : List Atom) (scope : List String) (activation : Frame) (stack : List Continuation)
        (emitted : List Result),
        (∀ R : List Result, R.map (fun r => r.1.erase) = (combos Ls).map Atom.expression →
          Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
        Good dispatch lookup policy target ⟨Space.ofList atoms,
          .work (.tuple live scope vs activation), stack, emitted⟩
  | [], _, nonempty, _ => absurd rfl nonempty
  | [v], Ls, _, related => by
      intro live scope activation stack emitted cont
      cases related with
      | cons here rest =>
          rename_i L Ls'
          cases rest
          apply good_tuple_singleton
          apply here.1 live scope activation (.singleton :: stack) emitted
          intro R eraseR
          apply good_singleton
          apply cont
          exact HENested.tupleSingleton_readout eraseR here.2
  | v :: v2 :: rest, Ls, _, related => by
      intro live scope activation stack emitted cont
      cases related with
      | cons here later =>
          rename_i L Ls'
          have tailGood := good_tuple atoms (v2 :: rest) Ls' (List.cons_ne_nil _ _) later
          have tailClean := combos_answerable_head later (List.cons_ne_nil _ _)
          apply good_tuple_cons
          apply here.1 _ scope activation (.branches live scope (v2 :: rest) :: stack) emitted
          intro R eraseR
          apply good_branches_frame
          apply good_branches atoms (live := live) (fun live' activation' stack' emitted' cont' =>
            tailGood live' scope activation' stack' emitted' cont') tailClean R
            (HENested.clean_of_erase eraseR here.2) stack emitted
          intro R' eraseR'
          apply cont
          rw [eraseR']
          exact HENested.tupleBranches_readout Ls' eraseR

/-! ## Calls -/

/-- **The calls continuation over rows**, for every successor. -/
theorem good_calls (atoms : List Atom) {live : List Atom} {scope : List String} {f : String}
    (Q : List Atom → List Atom) :
    ∀ (rows : List Result),
      (∀ r ∈ rows, ∃ vals, r.1.erase = .expression (.symbol f :: vals) ∧
        GoodQuery dispatch lookup policy target atoms f vals (Q vals)) →
      ∀ (stack : List Continuation) (emitted : List Result),
        (∀ R : List Result, R.map (fun r => r.1.erase) =
            rows.flatMap (fun r => Q (HENested.argsOf r.1.erase)) →
          Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
        Good dispatch lookup policy target ⟨Space.ofList atoms,
          .work (.calls live scope Atom.undefinedType rows), stack, emitted⟩
  | [], _, stack, emitted, cont => good_calls_nil (cont [] rfl)
  | r :: rs, queries, stack, emitted, cont => by
      obtain ⟨vals, erased, query⟩ := queries r List.mem_cons_self
      apply good_calls_cons
      apply query live scope r.2 r.1 erased
        (.append (.calls live scope Atom.undefinedType rs) :: stack) emitted
      intro Qr eraseQr
      apply good_append
      apply good_calls atoms Q rs (fun x member => queries x (List.mem_cons_of_mem _ member))
        (.prepend Qr :: stack) emitted
      intro Rs eraseRs
      apply good_prepend
      apply cont
      rw [List.map_append, eraseQr, eraseRs, List.flatMap_cons, erased]
      rfl

/-- **A query with an empty region**: `callAbsent` is the only step, returning the call. Its
frontier has no work. -/
theorem good_query_absent {atoms : List Atom}
    (program : ∀ row ∈ atoms, RegionsWithVariables.ConsFreeHeads row) {f : String}
    {vals : List Atom} (head : NodeHead dispatch atoms f) (valsClean : ∀ v ∈ vals, Answerable v)
    (empty : regionBodies atoms f vals = []) :
    GoodQuery dispatch lookup policy target atoms f vals [.expression (.symbol f :: vals)] := by
  intro live scope activation value erased stack emitted cont
  have ground : ∀ v ∈ vals, TypeSubst.typeVars v = [] :=
    fun v member => HERuns.ground_typeVars (valsClean v member)
  have noBodies : ∀ b ∈ regionBodies atoms f vals, ∀ rename : String → String,
      Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVars rename b = b := by
    rw [empty]
    intro b member
    cases member
  obtain ⟨works, frontier⟩ := frontier_total (Space.ofList atoms) (Atom.undefinedType :: live)
    (.expression (.symbol f :: vals)) activation.bindings
  have bodies := HERuns.frontier_bodies ground activation.certified.satisfiable program noBodies
    frontier
  rw [empty] at bodies
  have none : works = [] := List.map_eq_nil_iff.mp bodies
  subst none
  have frontier' : EquationFrontierRel (Space.ofList atoms) (Atom.undefinedType :: live)
      value.erase activation.bindings [] := by
    rw [erased]
    exact frontier
  refine .step ⟨_, .internal (.callAbsent (HERuns.value_not_error head.head erased)
    (HERuns.value_nonGrounded head.notHost (head.instruction vals) erased) frontier')⟩ ?_
  intro y step
  have model := step
  cases model with
  | internal l =>
      cases l with
      | callError failed => exact absurd failed (HERuns.value_not_error head.head erased)
      | callEmbedded _ _ instruction =>
          rw [erased, head.instruction vals] at instruction
          cases instruction
      | callAbsent _ _ _ =>
          apply cont
          simp [erased]
      | callEquations _ _ frontierW nonemptyW =>
          rw [erased] at frontierW
          have bodiesW := HERuns.frontier_bodies ground activation.certified.satisfiable program
            noBodies frontierW
          rw [empty] at bodiesW
          exact absurd (List.map_eq_nil_iff.mp bodiesW) nonemptyW

/-- **The equation loop over closed bodies**: each work's body is read as it is, evaluated under
the caller's demand, and the batches are concatenated in work order. The records of the works are
not consulted: a closed body is the same at every frame. -/
theorem good_equations (atoms : List Atom) {live : List Atom} {scope : List String}
    {original : Entry.Value} {activation : Frame} :
    ∀ (works : List EquationWork) (Ls : List (List Atom)),
      (∀ work ∈ works, ∃ output : Frame, output.bindings = work.bindings ∧
        Entry.Value.UnifyRel policy.rebuilding activation.environment original
          (Entry.Value.ofAtom work.pattern) output.environment) →
      List.Forall₂ (fun work L => GoodRuns dispatch lookup policy target atoms
        (Entry.Value.ofAtom work.body) L ∧ BodyFacts work.body) works Ls →
      ∀ (stack : List Continuation) (emitted : List Result),
        (∀ R : List Result, R.map (fun r => r.1.erase) = Ls.flatten →
          Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, stack, emitted⟩) →
        Good dispatch lookup policy target ⟨Space.ofList atoms,
          .work (.equations live scope original Atom.undefinedType activation works), stack,
          emitted⟩
  | [], Ls, _, related, stack, emitted, cont => by
      cases related
      exact good_equations_nil (cont [] rfl)
  | work :: works, Ls, unifiers, related, stack, emitted, cont => by
      cases related with
      | cons here later =>
          rename_i L Ls'
          obtain ⟨goodBody, facts⟩ := here
          obtain ⟨output₀, sameBindings₀, unified₀⟩ := unifiers work List.mem_cons_self
          refine .step ⟨_, .internal (.equationsCons sameBindings₀ unified₀)⟩ ?_
          intro y step
          have model := step
          cases model with
          | internal l =>
              cases l with
              | equationsCons sameBindings _ =>
                  rw [HERuns.read_closed policy _ facts.closed]
                  apply good_boundary_producer (facts.notFunction policy)
                  apply good_boundaryBatch_frame
                  apply good_boundaryBatch_cons
                  apply good_boundary_returned
                  apply good_returned_evaluate
                    (by rw [Entry.Value.erase_ofAtom]; exact facts.notRefused)
                    (by rw [Entry.Value.erase_ofAtom]; exact facts.notStopped)
                  refine goodBody _ _ _ _ _ ?_
                  intro Rb eraseRb
                  apply good_append
                  apply good_boundaryBatch_nil
                  apply good_prepend
                  apply good_append
                  apply good_equations atoms works Ls'
                    (fun w member => unifiers w (List.mem_cons_of_mem _ member)) later
                    (.prepend (Rb ++ []) :: stack) emitted
                  intro Rs eraseRs
                  apply good_prepend
                  apply cont
                  rw [List.append_nil, List.map_append, eraseRb, eraseRs, List.flatten_cons]

/-- **A query whose rows have closed bodies**: every frontier fires, with one work per row of the
call's region, and each body runs at its work's frame. Its answers are the bodies' answers in
row order. -/
theorem good_query_bodies {atoms : List Atom}
    (program : ∀ row ∈ atoms, RegionsWithVariables.ConsFreeHeads row) {f : String}
    {vals : List Atom} (head : NodeHead dispatch atoms f) (valsClean : ∀ v ∈ vals, Answerable v)
    (nonempty : regionBodies atoms f vals ≠ []) {Ls : List (List Atom)}
    (bodies : List.Forall₂ (fun b L => GoodRuns dispatch lookup policy target atoms
      (Entry.Value.ofAtom b) L ∧ BodyFacts b) (regionBodies atoms f vals) Ls) :
    GoodQuery dispatch lookup policy target atoms f vals Ls.flatten := by
  intro live scope activation value erased stack emitted cont
  have ground : ∀ v ∈ vals, TypeSubst.typeVars v = [] :=
    fun v member => HERuns.ground_typeVars (valsClean v member)
  have fixed : ∀ b ∈ regionBodies atoms f vals, ∀ rename : String → String,
      Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVars rename b = b := by
    intro b member
    obtain ⟨L, both⟩ := forall₂_left_exists bodies b member
    exact both.2.fixed
  have fromFrontier : ∀ works : List EquationWork,
      EquationFrontierRel (Space.ofList atoms) (Atom.undefinedType :: live)
        (.expression (.symbol f :: vals)) activation.bindings works →
      Good dispatch lookup policy target ⟨Space.ofList atoms,
        .work (.equations live scope value Atom.undefinedType activation works), stack,
        emitted⟩ := by
    intro works frontier
    have bodiesEq := HERuns.frontier_bodies ground activation.certified.satisfiable program fixed
      frontier
    have frontier' : EquationFrontierRel (Space.ofList atoms) (Atom.undefinedType :: live)
        value.erase activation.bindings works := by
      rw [erased]
      exact frontier
    have unifiers := activation.equationFrontier_unifiers (policy := policy) (query := value) frontier'
    have related : List.Forall₂ (fun work L => GoodRuns dispatch lookup policy target atoms
        (Entry.Value.ofAtom work.body) L ∧ BodyFacts work.body) works Ls := by
      have viaBodies := bodies
      rw [← bodiesEq] at viaBodies
      exact List.forall₂_map_left_iff.mp viaBodies
    exact good_equations atoms works Ls unifiers related stack emitted cont
  obtain ⟨works0, frontier0⟩ := frontier_total (Space.ofList atoms) (Atom.undefinedType :: live)
    (.expression (.symbol f :: vals)) activation.bindings
  have bodies0 := HERuns.frontier_bodies ground activation.certified.satisfiable program fixed
    frontier0
  have nonempty0 : works0 ≠ [] := by
    intro isEmpty
    subst isEmpty
    exact nonempty bodies0.symm
  have frontier0' : EquationFrontierRel (Space.ofList atoms) (Atom.undefinedType :: live) value.erase
      activation.bindings works0 := by
    rw [erased]
    exact frontier0
  refine .step ⟨_, .internal (.callEquations (HERuns.value_not_error head.head erased)
    (HERuns.value_nonGrounded head.notHost (head.instruction vals) erased) frontier0' nonempty0)⟩ ?_
  intro y step
  have model := step
  cases model with
  | internal l =>
      cases l with
      | callError failed => exact absurd failed (HERuns.value_not_error head.head erased)
      | callEmbedded _ _ instruction =>
          rw [erased, head.instruction vals] at instruction
          cases instruction
      | callAbsent _ _ frontierEmpty =>
          rw [erased] at frontierEmpty
          have bodiesW := HERuns.frontier_bodies ground activation.certified.satisfiable program
            fixed frontierEmpty
          exact absurd bodiesW.symm nonempty
      | callEquations _ _ frontierW _ =>
          rw [erased] at frontierW
          exact fromFrontier _ frontierW

/-! ## Constructor nodes -/

/-- **A call whose root HE interprets as a tuple**: the tuple entry or the fallback (with no
diagnostics), the argument product, the calls of each combination, the publication. -/
theorem good_node (undefinedDemand : UndefinedDemandLookup lookup) {atoms : List Atom} {f : String}
    {ts : List Atom} {Ls : List (List Atom)} (head : DataAtom (.symbol f))
    (untyped : (Space.ofList atoms).atoms.filter (typeRegion (.symbol f)) = [])
    (closed : ∀ name, ¬ AtomOccurs (.expression (.symbol f :: ts)) name)
    (headGood : GoodRuns dispatch lookup policy target atoms (.symbol f) [.symbol f])
    {readiness : Entry.Status} {vs : List Entry.Value}
    (interpreted : policy.reentry = .reinterpret ∨ readiness = .active)
    (erased : vs.map Entry.Value.erase = ts)
    (args : List.Forall₂ (fun v L => GoodRuns dispatch lookup policy target atoms v L ∧
      ∀ a ∈ L, Answerable a) vs Ls)
    (Q : List Atom → List Atom)
    (apps : ∀ vals ∈ combos Ls, GoodQuery dispatch lookup policy target atoms f vals (Q vals) ∧
      ∀ a ∈ Q vals, Answerable a) :
    GoodRuns dispatch lookup policy target atoms (.expression readiness (.symbol f :: vs))
      ((combos Ls).flatMap Q) := by
  intro live scope activation stack emitted cont
  have eraseV : (Entry.Value.expression readiness (.symbol f :: vs)).erase =
      .expression (.symbol f :: ts) := by
    simp only [Entry.Value.erase, List.map_cons, erased]
  have readV : activation.read policy (.expression readiness (.symbol f :: vs)) =
      .expression readiness (.symbol f :: vs) :=
    read_closed_value policy activation (by rw [eraseV]; exact closed)
  have entry : Entry.Rel policy.reentry
      (activation.read policy (.expression readiness (.symbol f :: vs))).status
      (activation.read policy (.expression readiness (.symbol f :: vs))).erase
      Atom.undefinedType .interpret := by
    rw [readV, eraseV]
    exact .expression (call_not_stopped head) undefined_not_raw interpreted
  have occurrences : Mettapedia.Languages.MeTTa.HE.Spec.Type.TypeOccurrencesRel
      ((Space.ofList atoms).atoms : Multiset Atom) (Entry.Value.symbol f).erase
      {Atom.undefinedType} := by
    simp only [Entry.Value.erase]
    exact untyped_occurrences untyped
  have storage : Mettapedia.Languages.MeTTa.HE.Spec.Type.StorageTypesRel (Space.ofList atoms)
      (.symbol f) [Atom.undefinedType] :=
    (Mettapedia.Languages.MeTTa.HE.Spec.Type.StorageTypesRel.undefined_iff_occurrences _ _).mpr
      (untyped_occurrences untyped)
  have operatorErase : (Entry.Value.symbol f).erase = Atom.symbol f := by
    simp only [Entry.Value.erase]
  have selectionExact : ∀ {outcome : Completed.InvocationSelection},
      Completed.InvocationSelectionRel (Space.ofList atoms) lookup policy live scope
        (activation.read policy (.expression readiness (.symbol f :: vs))).erase
        (.symbol f) Atom.undefinedType activation outcome → outcome = .exhausted [] true :=
    fun chosen => chosen.undefined_exact_of_query fun _ queried =>
      undefinedDemand.undeclared _ _ _ _ _ storage queried
  have published : (activation.read policy (.expression readiness (.symbol f :: vs))).erase =
      .expression (.symbol f :: ts) := by
    rw [readV, eraseV]
  have answerableAll : ∀ a ∈ (combos Ls).flatMap Q, Answerable a := by
    intro a member
    obtain ⟨vals, valsMem, inner⟩ := List.mem_flatMap.mp member
    exact (apps vals valsMem).2 a inner
  -- the publication, then the caller's continuation
  have afterPublish : ∀ R : List Result, R.map (fun r => r.1.erase) = (combos Ls).flatMap Q →
      Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R,
        .publish (.expression (.symbol f :: ts)) :: stack, emitted⟩ := by
    intro R eraseR
    apply good_publish (HENested.clean_of_erase eraseR answerableAll)
    apply cont
    rw [publish_erase, eraseR]
  -- the rows of the argument product, then their calls
  have afterRows : ∀ (rest : List Continuation),
      (∀ R : List Result, R.map (fun r => r.1.erase) = (combos Ls).flatMap Q →
        Good dispatch lookup policy target ⟨Space.ofList atoms, .returning R, rest, emitted⟩) →
      ∀ rows : List Result, rows.map (fun r => r.1.erase) =
          (combos ([.symbol f] :: Ls)).map Atom.expression →
        Good dispatch lookup policy target ⟨Space.ofList atoms, .returning rows,
          .calls live scope Atom.undefinedType :: rest, emitted⟩ := by
    intro rest restGood rows eraseRows
    rw [combos_head] at eraseRows
    apply good_calls_frame
    have queries : ∀ r ∈ rows, ∃ vals, r.1.erase = .expression (.symbol f :: vals) ∧
        GoodQuery dispatch lookup policy target atoms f vals (Q vals) := by
      intro r member
      have inRows : r.1.erase ∈ ((combos Ls).map (Atom.symbol f :: ·)).map Atom.expression := by
        rw [← eraseRows]
        exact List.mem_map.mpr ⟨r, member, rfl⟩
      rw [List.map_map] at inRows
      obtain ⟨vals, valsMem, valsEq⟩ := List.mem_map.mp inRows
      exact ⟨vals, valsEq.symm, (apps vals valsMem).1⟩
    apply good_calls atoms Q rows queries rest emitted
    intro R eraseR
    apply restGood
    rw [eraseR]
    have viaAtoms : rows.flatMap (fun r => Q (HENested.argsOf r.1.erase)) =
        (rows.map fun r => r.1.erase).flatMap (fun a => Q (HENested.argsOf a)) := by
      rw [List.flatMap_map]
    rw [viaAtoms, eraseRows, List.map_map, List.flatMap_map]
    rfl
  have argsAll : List.Forall₂ (fun v L => GoodRuns dispatch lookup policy target atoms v L ∧
      ∀ a ∈ L, Answerable a) (Entry.Value.symbol f :: vs) ([.symbol f] :: Ls) :=
    .cons ⟨headGood, fun a member => by
      rw [List.mem_singleton] at member
      subst member
      exact answerable_of_data head⟩ args
  refine .step ⟨_, .internal (LocalStepWith.atomTuple entry readV occurrences)⟩ ?_
  intro y step
  have model := step
  cases model with
  | internal l =>
      cases l with
      | delivered entered => cases Entry.functional entered entry
      | cast entered => cases Entry.functional entered entry
      | atomTuple _ shaped _ =>
          rw [readV] at shaped
          simp only [Entry.Value.expression.injEq, List.cons.injEq] at shaped
          obtain ⟨_, rfl, rfl⟩ := shaped
          rw [published]
          exact good_tuple atoms (.symbol f :: vs) ([.symbol f] :: Ls) (List.cons_ne_nil _ _)
            argsAll _ scope activation _ emitted (afterRows _ afterPublish)
      | atomFunction _ shaped chosen =>
          rw [readV] at shaped
          simp only [Entry.Value.expression.injEq, List.cons.injEq] at shaped
          obtain ⟨_, rfl, _⟩ := shaped
          rw [operatorErase] at chosen
          cases selectionExact chosen
      | atomFallback _ shaped chosen =>
          rw [readV] at shaped
          simp only [Entry.Value.expression.injEq, List.cons.injEq] at shaped
          obtain ⟨_, rfl, rfl⟩ := shaped
          rw [operatorErase] at chosen
          have exhausted := selectionExact chosen
          simp only [Completed.InvocationSelection.exhausted.injEq, and_true] at exhausted
          subst exhausted
          rw [published]
          refine good_tuple atoms (.symbol f :: vs) ([.symbol f] :: Ls) (List.cons_ne_nil _ _)
            argsAll _ scope activation _ emitted (afterRows _ ?_)
          intro R eraseR
          apply good_diagnostics
          simp only [Completed.diagnosticResults, List.map_nil, List.append_nil]
          exact afterPublish R eraseR
      | atomSelectionFailed _ shaped chosen =>
          rw [readV] at shaped
          simp only [Entry.Value.expression.injEq, List.cons.injEq] at shaped
          obtain ⟨_, rfl, _⟩ := shaped
          rw [operatorErase] at chosen
          have exhausted := selectionExact chosen
          simp at exhausted

/-- **A constructor node**: a call whose head has no equation and no declared type, over good
arguments: every combination of the arguments' answers answers itself. -/
theorem good_constructor (answers : AnswersUndefined lookup) (undefinedDemand : UndefinedDemandLookup lookup)
    {atoms : List Atom} (program : ∀ row ∈ atoms, RegionsWithVariables.ConsFreeHeads row)
    {f : String} (head : NodeHead dispatch atoms f)
    (noEquation : (atoms.filterMap LiveEquations.equationOfRow).all
      (fun equation => equation.head != f) = true)
    {ts : List Atom} {Ls : List (List Atom)}
    (closed : ∀ name, ¬ AtomOccurs (.expression (.symbol f :: ts)) name)
    {vs : List Entry.Value} (erased : vs.map Entry.Value.erase = ts)
    (args : List.Forall₂ (fun v L => GoodRuns dispatch lookup policy target atoms v L ∧
      ∀ a ∈ L, Answerable a) vs Ls) :
    GoodRuns dispatch lookup policy target atoms (.expression .active (.symbol f :: vs))
      ((combos Ls).map fun vals => Atom.expression (.symbol f :: vals)) := by
  have allClean : ∀ L ∈ Ls, ∀ a ∈ L, Answerable a := by
    intro L member a inside
    obtain ⟨v, both⟩ := forall₂_right_exists args L member
    exact both.2 a inside
  have headGood : GoodRuns dispatch lookup policy target atoms (.symbol f) [.symbol f] := by
    have runs := good_data (dispatch := dispatch) (policy := policy) (target := target) answers
      undefinedDemand atoms head.head
    simpa only [Entry.Value.ofAtom] using runs
  have built := good_node (dispatch := dispatch) (policy := policy) (target := target) undefinedDemand
    head.head head.untyped closed headGood (Or.inr rfl) erased args
    (fun vals => [.expression (.symbol f :: vals)])
    (fun vals member => ⟨good_query_absent program head (combos_answerable allClean vals member)
        (regionBodies_nil_of_no_equation vals noEquation),
      fun a inside => by
        rw [List.mem_singleton] at inside
        subst inside
        exact app_answerable head.head (combos_answerable allClean vals member)⟩)
  have same : (combos Ls).flatMap (fun vals => [Atom.expression (.symbol f :: vals)]) =
      (combos Ls).map fun vals => Atom.expression (.symbol f :: vals) := by
    induction combos Ls with
    | nil => rfl
    | cons c cs ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]
  rw [← same]
  exact built

/-! ## Controls -/

namespace Controls

open WholeRunWords.Double (noHost)
open AnswerBags.Controls (sym app)
open IfEveryRun (ifProgram)

/-- **Positive control**: a symbol runs to itself. -/
theorem symbol_runs (policy : Policy) :
    Good noHost Completed.scopedLookup policy [sym "yes"]
      (load (Space.ofList ifProgram) (sym "yes") Atom.undefinedType) :=
  good_entry (good_data scoped_answers scoped_undefined_demand ifProgram (.symbol (by decide) (by decide)))

theorem pair_head : NodeHead noHost ifProgram "pair" :=
  ⟨.symbol (by decide) (by decide), by decide +kernel, fun impossible => impossible, by decide,
    by decide, by decide, by decide⟩

theorem pair_value : Entry.Value.ofAtom (app "pair" [sym "yes", sym "no"]) =
    .expression .active (.symbol "pair" :: [Entry.Value.ofAtom (sym "yes"),
      Entry.Value.ofAtom (sym "no")]) := by
  simp [Entry.Value.ofAtom]

/-- **Positive control**: `(pair yes no)` runs to itself, through the constructor node. -/
theorem constructor_runs (policy : Policy) :
    Good noHost Completed.scopedLookup policy [app "pair" [sym "yes", sym "no"]]
      (load (Space.ofList ifProgram) (app "pair" [sym "yes", sym "no"]) Atom.undefinedType) := by
  apply good_entry
  rw [pair_value]
  have built := good_constructor (dispatch := noHost) (policy := policy)
    (target := [app "pair" [sym "yes", sym "no"]]) scoped_answers scoped_undefined_demand
    (scoped_consFree IfEveryRun.if_program) pair_head (by decide +kernel)
    (ts := [sym "yes", sym "no"]) (Ls := [[sym "yes"], [sym "no"]])
    (fun name occurs => by
      cases occurs with
      | expression member inner =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl <;> cases inner)
    (vs := [Entry.Value.ofAtom (sym "yes"), Entry.Value.ofAtom (sym "no")])
    (by simp [Entry.Value.erase_ofAtom])
    (.cons ⟨good_data scoped_answers scoped_undefined_demand ifProgram (.symbol (by decide) (by decide)),
        fun a member => by
          rw [List.mem_singleton] at member
          subst member
          exact answerable_of_data (.symbol (by decide) (by decide))⟩
      (.cons ⟨good_data scoped_answers scoped_undefined_demand ifProgram
          (.symbol (by decide) (by decide)),
        fun a member => by
          rw [List.mem_singleton] at member
          subst member
          exact answerable_of_data (.symbol (by decide) (by decide))⟩ .nil))
  simpa [combos] using built

/-- **Negative control**: the target is fixed by the run: `(pair yes no)` does not go on to the
target `[(pair no yes)]`. -/
theorem target_fixed (policy : Policy) :
    ¬ Good noHost Completed.scopedLookup policy [app "pair" [sym "no", sym "yes"]]
      (load (Space.ofList ifProgram) (app "pair" [sym "yes", sym "no"]) Atom.undefinedType) := by
  intro wrong
  obtain ⟨⟨answers, run⟩, _⟩ := (constructor_runs policy).every_run
  have published := wrong.every_run.2.1 answers run
  have actual := (constructor_runs policy).every_run.2.1 answers run
  rw [actual] at published
  simp at published

end Controls

#print axioms Good.every_run
#print axioms good_of_finishes
#print axioms every_run_of_finishes
#print axioms good_publish
#print axioms good_top
#print axioms good_of_model
#print axioms good_entry
#print axioms good_data
#print axioms good_cast
#print axioms good_tuple
#print axioms good_calls
#print axioms good_query_absent
#print axioms good_equations
#print axioms good_query_bodies
#print axioms good_node
#print axioms good_constructor
#print axioms Controls.symbol_runs
#print axioms Controls.constructor_runs
#print axioms Controls.target_fixed

end RunsWithAnswers

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep