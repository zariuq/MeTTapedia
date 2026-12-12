module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
public meta import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortSchedule
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortSchedule

/-!
# Executable offers for HE's application scheduler

The tuple, argument, and result phases need no host reply or name allocation to select
their immediate continuation. Compute that continuation and submit it to the already
authored rule. The actual arguments are still evaluated, or held, by their own ports.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationOffers

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval
open Spec.Eval.Completed (ArgumentStopped Frame Result WorldEnvironment Policy)
open Spec.Type.Conformance (isEmptyOrErrorRel_iff_isEmptyOrError)
open RecursiveTasks.Contextual (Task Continuation)
open ContextualData (taskData)
open HEApplicationEntry (Plan)
open HEFocused (Leaf Parent)
open HEControlOnTransform (operations applicationPort applicationRule encodeFocus)
open HEBodyReturnOnTransform (replyData scheduleRead schedule_read_exact frameData ambient outcome_exact)
open HENativeOnTransform (Presentation atom)
open HEWorkView (leafView)
open Mettapedia.GSLT.Compilation.Uniform.PureContinuationRules (Width width_of_length_le_two)
open Mettapedia.GSLT.Compilation.Uniform.StateRulesOnTheStep (fields)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store publish_wellFormed)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints listedRelation)

local instance emptyErrorDecidable (atom : Atom) : Decidable (IsEmptyOrErrorRel atom) :=
  decidable_of_iff _ (isEmptyOrErrorRel_iff_isEmptyOrError atom).symm

local instance argumentStoppedDecidable (original : Entry.Value) (result : Result) : Decidable (ArgumentStopped original result) := by
  unfold ArgumentStopped
  infer_instance

abbrev Prepared (task : Task) := { result : Leaf × List Continuation // Plan task result.1 result.2 }

def prepare : (task : Task) → Option (Prepared task)
  | .tuple _ _ [] _ => some ⟨(_, _), .tupleEmpty⟩
  | .tuple _ _ [_] _ => some ⟨(_, _), .tupleOne⟩
  | .tuple _ _ (_ :: _ :: _) _ => some ⟨(_, _), .tupleMore⟩
  | .branches _ _ _ [] => some ⟨(_, _), .branchesEnd⟩
  | .branches _ _ _ (first :: _) => if stopped : IsEmptyOrErrorRel first.1.erase then
      some ⟨(_, _), .branchesStop stopped⟩ else some ⟨(_, _), .branchesNext stopped⟩
  | .arguments _ _ [] _ => some ⟨(_, _), .argumentsEnd⟩
  | .arguments _ _ (_ :: _) _ => some ⟨(_, _), .argumentsNext⟩
  | .argumentBranches _ _ _ _ [] => some ⟨(_, _), .argumentBranchesEnd⟩
  | .argumentBranches _ _ original _ (first :: _) => if stopped : ArgumentStopped original first then
      some ⟨(_, _), .argumentBranchesStop stopped⟩ else some ⟨(_, _), .argumentBranchesNext stopped⟩
  | .function _ _ _ signature _ arguments _ => if arity : arguments.length = signature.argumentTypes.length then
      some ⟨(_, _), .functionStart arity⟩ else none
  | .functionBranches _ _ _ [] => some ⟨(_, _), .functionBranchesEnd⟩
  | .functionBranches _ _ _ (first :: _) => if stopped : IsEmptyOrErrorRel first.1.erase then
      some ⟨(_, _), .functionBranchesStop stopped⟩ else some ⟨(_, _), .functionBranchesNext stopped⟩
  | .invocations _ _ _ _ _ _ [] => some ⟨(_, _), .invocationsEnd⟩
  | .invocations _ _ _ _ _ _ (_ :: _) => some ⟨(_, _), .invocationsNext⟩
  | .calls _ _ _ [] => some ⟨(_, _), .callsEnd⟩
  | .calls _ _ _ (_ :: _) => some ⟨(_, _), .callsNext⟩
  | _ => none

/-- A real plan cannot be refused or replaced by a different control outcome. -/
theorem prepare_plan {task : Task} {body : Leaf} {frames : List Continuation} (planned : Plan task body frames) :
    prepare task = some ⟨(body, frames), planned⟩ := by
  cases planned <;> simp [prepare, *]

variable {Context World : Type} (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)

def offer (width : Width) (task : Task) (body : Leaf) (frames : List Continuation)
    (planned : Plan task body frames) (count : frames.length = width.slots.length) : Offer (operations code env p) :=
  ⟨applicationPort width, [atom (taskData task)], replyData body frames, by
    have allowed := (schedule_read_exact Plan width task _).mpr ⟨body, frames, planned, count, rfl⟩
    cases width <;> exact allowed⟩

def offersAt (width : Width) (task : Task) : List (Offer (operations code env p)) :=
  match prepare task with
  | none => []
  | some ⟨(body, frames), planned⟩ =>
    if count : frames.length = width.slots.length then [offer code env p width task body frames planned count] else []

def offers (task : Task) : List (Offer (operations code env p)) :=
  ([.direct, .one, .two] : List Width).flatMap (fun width => offersAt code env p width task)

theorem listed (width : Width) {task : Task} {body : Leaf} {frames : List Continuation}
    (planned : Plan task body frames) (count : frames.length = width.slots.length) :
    offer code env p width task body frames planned count ∈ offers code env p task := by
  apply List.mem_flatMap.mpr
  refine ⟨width, ?_, ?_⟩
  · cases width <;> simp
  · simp [offersAt, prepare_plan planned, count]

/-- Every application plan is available as an actual firing of one of the shared rules.
The rule retains the world, older stack, parent contexts and previous observations. -/
theorem realizes (task : Task) (world : World) (scope : Context) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) {body : Leaf} {frames : List Continuation}
    (planned : Plan task body frames) {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    ∃ next, Fires Rows.matcher (Rows.answers (portPoints (offers code env p task))) HEControlOnTransform.rules physical next ∧
      Rows.bagOf next = {encodeFocus code ⟨world, scope, body, frames ++ stack, parents, emitted⟩} := by
  obtain ⟨width, count⟩ := width_of_length_le_two planned.frames_bound
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have rule : applicationRule width ∈ HEControlOnTransform.rules := by
    cases width <;> simp [HEControlOnTransform.rules, HEControlOnTransform.applicationRules]
  apply FinitePortQueries.realizes_listed_step (offers code env p task) fragment ready rule
  rw [shown, HEControlOnTransform.encode_application _ _ _ _ _ _ _ planned.covered]
  let payload := atom (taskData task)
  let prepared := ambient code world scope stack parents emitted payload
  apply (Mettapedia.GSLT.Compilation.Uniform.PureContinuationRules.step_exact
    (listedRelation (offers code env p task)) (.schedule 9) (applicationPort width) width prepared _).mpr
  refine ⟨.sym (leafView body).1, fields (leafView body).2, frameData frames, (List.length_map _).trans count,
    ⟨offer code env p width task body frames planned count, listed code env p width planned count, rfl, rfl, rfl⟩, ?_⟩
  rw [outcome_exact]
  cases body <;> rfl

/-- The second plan is requested from the reached work and receives the stack left by
the first, not the original stack. The joined offers can schedule both publications. -/
theorem realizes_followup {first second : Task} {body : Leaf} {leading trailing : List Continuation}
    (initial : Plan first (.work second) leading) (next : Plan second body trailing)
    (world : World) (scope : Context) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work first, stack, parents, emitted⟩}) :
    ∃ middle last, ∃ path : FinitePortQueries.Run (operations code env p) HEControlOnTransform.rules physical last,
      path.stores = [physical, middle, last] ∧
      Rows.bagOf last = {encodeFocus code ⟨world, scope, body, trailing ++ (leading ++ stack), parents, emitted⟩} := by
  obtain ⟨middle, firstFiring, nextShown⟩ := realizes code env p first world scope stack parents emitted initial ready shown
  have middleReady : middle.WellFormed := by
    obtain ⟨chosen, _, rfl⟩ := (fires_iff Rows.matcher _ HEControlOnTransform.rules physical middle).mp firstFiring
    exact publish_wellFormed ready chosen.2.base
  obtain ⟨last, nextFiring, finalShown⟩ :=
    realizes code env p second world scope (leading ++ stack) parents emitted next middleReady nextShown
  let path : FinitePortQueries.Run (operations code env p) HEControlOnTransform.rules physical last :=
    .edge (offers code env p first) firstFiring (.edge (offers code env p second) nextFiring (.done last))
  exact ⟨middle, last, path, rfl, finalShown⟩

namespace Examples

def inputError : Entry.Value := .expression .active [.symbol "Error", .symbol "input"]
def newError : Entry.Value := .expression .active [.symbol "Error", .symbol "returned"]

def pushCount (produced : Entry.Value) : Option Nat :=
  (prepare (.argumentBranches [] [] inputError [] [(produced, Frame.empty)])).map (fun state => state.val.2.length)

private theorem newStopped : ArgumentStopped inputError (newError, Frame.empty) := by
  constructor
  · exact Or.inr ⟨[.symbol "returned"], by simp [newError, Entry.Value.erase]⟩
  · simp [Entry.Value.erase, inputError, newError]

private theorem keptInput : ¬ArgumentStopped inputError (inputError, Frame.empty) := fun refused => refused.2 rfl

/-- A changed error is propagated without evaluating the tail. An unchanged error form
is data from the original argument and keeps the ordinary two-frame continuation. -/
theorem only_new_errors_stop_argument_work : pushCount newError = some 1 ∧ pushCount inputError = some 2 := by
  unfold pushCount
  constructor
  · rw [prepare_plan (Plan.argumentBranchesStop (live := []) (scope := []) (requests := []) (rest := []) newStopped)]
    rfl
  · rw [prepare_plan (Plan.argumentBranchesNext (live := []) (scope := []) (requests := []) (rest := []) keptInput)]
    rfl

#guard pushCount newError == some 1
#guard pushCount inputError == some 2

#print axioms prepare_plan
#print axioms realizes
#print axioms realizes_followup
#print axioms only_new_errors_stop_argument_work

end Examples

end Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationOffers
