module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HETraceExtension

/-!
# Names retained by a live HE computation

An entered invocation is not the whole name interface of its machine state. A suspended
parent, a prepared equation alternative, or the binding frame of a closed answer can still
name a variable. The support below follows the existing renaming action through the current
control, the enclosing continuations, and the published values. It reserves names for
transport without extending the scope in which a primitive operation demands freshness.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.ContinuationSupport

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (ArgumentRequest Boundary CallSite CallOffer Frame Result)
open Spec.Eval.Steps (EquationWork)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open RecursiveTasks.Contextual (Task Continuation Control WorldConfiguration renameCallSite renameCallOffer)
open TraceExtension (resultNames frameNames bindingNames value_agrees bindings_agree frame_agrees trace_agrees traceNames)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (extend_pair)

abbrev Agree (p q : Equiv.Perm String) (names : List String) : Prop := ∀ name ∈ names, p name = q name

private theorem agree_append {p q : Equiv.Perm String} {as bs : List String} :
    Agree p q (as ++ bs) ↔ Agree p q as ∧ Agree p q bs := by
  constructor
  · intro same
    exact ⟨fun n h => same n (List.mem_append_left _ h), fun n h => same n (List.mem_append_right _ h)⟩
  · intro ⟨a, b⟩ n inside
    exact (List.mem_append.mp inside).elim (a n) (b n)

private theorem agree_single {p q : Equiv.Perm String} {n : String} : Agree p q [n] ↔ p n = q n := by
  refine ⟨fun all => all n List.mem_cons_self, ?_⟩
  intro same name member
  obtain rfl := List.mem_singleton.mp member
  exact same

def valueNames (value : Entry.Value) : List String := typeVars value.erase
def requestNames (request : ArgumentRequest) : List String := valueNames request.1 ++ typeVars request.2
def callerNames (caller : Option Atom) : List String := caller.toList.flatMap typeVars
def signatureNames (signature : SelectedTypePolicy) : List String :=
  typeVars signature.functionType ++ signature.argumentTypes.flatMap typeVars ++ typeVars signature.returnType

def boundaryNames : Boundary → List String
  | .chain name template => [name] ++ valueNames template
  | .returned original expected => valueNames original ++ typeVars expected
  | .native original expected _ => valueNames original ++ callerNames expected
  | .body | .functionDone | .producer => []

def equationNames (work : EquationWork) : List String :=
  typeVars work.left ++ typeVars work.right ++ typeVars work.pattern ++ typeVars work.body ++ bindingNames work.bindings

def callSiteNames (site : CallSite) : List String :=
  site.live.flatMap typeVars ++ site.scope ++ valueNames site.operator ++
    site.arguments.flatMap valueNames ++ typeVars site.expected ++ frameNames site.caller

def offerNames : CallOffer Frame → List String
  | .tuple => []
  | .invoke signature frame => signatureNames signature ++ frameNames frame
  | .diagnostic error frame => typeVars error ++ frameNames frame

def taskNames : Task → List String
  | .atom live scope value expected frame =>
    live.flatMap typeVars ++ scope ++ valueNames value ++ typeVars expected ++ frameNames frame
  | .tuple live scope values frame =>
    live.flatMap typeVars ++ scope ++ values.flatMap valueNames ++ frameNames frame
  | .branches live scope tail heads => live.flatMap typeVars ++ scope ++ tail.flatMap valueNames ++ heads.flatMap resultNames
  | .arguments live scope requests frame =>
    live.flatMap typeVars ++ scope ++ requests.flatMap requestNames ++ frameNames frame
  | .argumentBranches live scope original requests heads =>
    live.flatMap typeVars ++ scope ++ valueNames original ++ requests.flatMap requestNames ++ heads.flatMap resultNames
  | .function live scope expected signature operator operands frame =>
    live.flatMap typeVars ++ scope ++ typeVars expected ++ signatureNames signature ++ valueNames operator ++
      operands.flatMap valueNames ++ frameNames frame
  | .functionBranches live scope requests heads =>
    live.flatMap typeVars ++ scope ++ requests.flatMap requestNames ++ heads.flatMap resultNames
  | .invocations live scope expected signature operator operands frames =>
    live.flatMap typeVars ++ scope ++ typeVars expected ++ signatureNames signature ++ valueNames operator ++
      operands.flatMap valueNames ++ frames.flatMap frameNames
  | .offers site pending => callSiteNames site ++ pending.flatMap offerNames
  | .minimal live scope caller value frame | .body live scope caller value frame | .invocation live scope caller value frame =>
    live.flatMap typeVars ++ scope ++ callerNames caller ++ valueNames value ++ frameNames frame
  | .invocationEquations live scope original frame works =>
    live.flatMap typeVars ++ scope ++ valueNames original ++ frameNames frame ++ works.flatMap equationNames
  | .boundary live scope caller site value frame =>
    live.flatMap typeVars ++ scope ++ callerNames caller ++ boundaryNames site ++ valueNames value ++ frameNames frame
  | .boundaryBatch live scope caller site answers =>
    live.flatMap typeVars ++ scope ++ callerNames caller ++ boundaryNames site ++ answers.flatMap resultNames
  | .calls live scope expected answers => live.flatMap typeVars ++ scope ++ typeVars expected ++ answers.flatMap resultNames
  | .call live scope value expected frame =>
    live.flatMap typeVars ++ scope ++ valueNames value ++ typeVars expected ++ frameNames frame
  | .equations live scope original expected frame works =>
    live.flatMap typeVars ++ scope ++ valueNames original ++ typeVars expected ++ frameNames frame ++ works.flatMap equationNames
  | .returned live scope original expected value frame =>
    live.flatMap typeVars ++ scope ++ valueNames original ++ typeVars expected ++ valueNames value ++ frameNames frame
  | .capture answers saved caller => answers.flatMap resultNames ++ saved.flatMap valueNames ++ frameNames caller
  | .restore pairs saved caller => pairs.flatMap valueNames ++ saved.flatMap resultNames ++ frameNames caller

def continuationNames : Continuation → List String
  | .publish original => typeVars original
  | .singleton => []
  | .branches live scope tail => live.flatMap typeVars ++ scope ++ tail.flatMap valueNames
  | .tupleTail head | .argumentTail head | .functionAssemble head => valueNames head
  | .arguments live scope original requests =>
    live.flatMap typeVars ++ scope ++ valueNames original ++ requests.flatMap requestNames
  | .functionHeads live scope requests => live.flatMap typeVars ++ scope ++ requests.flatMap requestNames
  | .diagnostics errors frame => errors.flatMap typeVars ++ frameNames frame
  | .boundaryBatch live scope caller site => live.flatMap typeVars ++ scope ++ callerNames caller ++ boundaryNames site
  | .calls live scope expected => live.flatMap typeVars ++ scope ++ typeVars expected
  | .append remaining => taskNames remaining
  | .prepend selected => selected.flatMap resultNames
  | .collect caller => frameNames caller

abbrev stackNames (stack : List Continuation) : List String := stack.flatMap continuationNames

def controlNames {Context : Type} : Control Context → List String
  | .work task => taskNames task
  | .returning values => values.flatMap resultNames
  | .context _ inside stack => controlNames inside ++ stackNames stack

/-- Context handles do not participate in the variable action. Any actual variable-bearing
contents of a host world are accounted for separately, by that world's renaming action. -/
def retainedNames {Context World : Type} (state : WorldConfiguration Context World) : List String :=
  controlNames state.control ++ stackNames state.stack ++ state.emitted.flatMap resultNames

section Agreement

variable {p q : Equiv.Perm String}

private theorem atom_eq (atom : Atom) (same : Agree p q (typeVars atom)) : renameTypeVars p atom = renameTypeVars q atom :=
  renameTypeVars_congr_on_typeVars atom same

private theorem map_eq {A B : Type} {read : A → List String} {f g : A → B}
    (eqOn : ∀ x, Agree p q (read x) → f x = g x) (items : List A) (same : Agree p q (items.flatMap read)) :
    items.map f = items.map g :=
  List.map_congr_left (fun x member => eqOn x (fun name named => same name (List.mem_flatMap.mpr ⟨x, member, named⟩)))

private theorem atom_list_eq (items : List Atom) (same : Agree p q (items.flatMap typeVars)) :
    items.map (renameTypeVars p) = items.map (renameTypeVars q) := map_eq atom_eq items same

private theorem scope_eq (scope : List String) (same : Agree p q scope) : scope.map p = scope.map q :=
  List.map_congr_left same

private theorem value_eq (value : Entry.Value) (same : Agree p q (valueNames value)) : value.rename p = value.rename q :=
  value_agrees p q value same

private theorem values_eq (values : List Entry.Value) (same : Agree p q (values.flatMap valueNames)) :
    values.map (Entry.Value.rename p) = values.map (Entry.Value.rename q) := map_eq value_eq values same

private theorem frame_eq (frame : Frame) (same : Agree p q (frameNames frame)) : frame.rename p = frame.rename q :=
  frame_agrees p q frame same

private theorem frames_eq (frames : List Frame) (same : Agree p q (frames.flatMap frameNames)) :
    frames.map (Frame.rename p) = frames.map (Frame.rename q) := map_eq frame_eq frames same

private theorem result_eq (result : Result) (same : Agree p q (resultNames result)) :
    Result.rename p result = Result.rename q result := by
  obtain ⟨value, frame⟩ := agree_append.mp same
  exact Prod.ext (value_eq result.1 value) (frame_eq result.2 frame)

theorem results_eq (results : List Result) (same : Agree p q (results.flatMap resultNames)) :
    results.map (Result.rename p) = results.map (Result.rename q) := map_eq result_eq results same

private theorem request_eq (request : ArgumentRequest) (same : Agree p q (requestNames request)) :
    ArgumentRequest.rename p request = ArgumentRequest.rename q request := by
  obtain ⟨value, expected⟩ := agree_append.mp same
  exact Prod.ext (value_eq request.1 value) (atom_eq request.2 expected)

private theorem requests_eq (requests : List ArgumentRequest) (same : Agree p q (requests.flatMap requestNames)) :
    requests.map (ArgumentRequest.rename p) = requests.map (ArgumentRequest.rename q) := map_eq request_eq requests same

private theorem caller_eq (caller : Option Atom) (same : Agree p q (callerNames caller)) :
    caller.map (renameTypeVars p) = caller.map (renameTypeVars q) := by
  cases caller with
  | none => rfl
  | some atom => exact congrArg some (atom_eq atom (fun n h => same n (by simpa [callerNames] using h)))

private theorem signature_eq (signature : SelectedTypePolicy) (same : Agree p q (signatureNames signature)) :
    Renaming.policy p signature = Renaming.policy q signature := by
  simp only [signatureNames, agree_append] at same
  obtain ⟨⟨head, args⟩, result⟩ := same
  rcases signature with ⟨functionType, argumentTypes, returnType, _⟩
  simp only [Renaming.policy, atom_eq functionType head, atom_list_eq argumentTypes args, atom_eq returnType result]

private theorem boundary_eq (boundary : Boundary) (same : Agree p q (boundaryNames boundary)) :
    boundary.rename p = boundary.rename q := by
  cases boundary with
  | chain name template =>
    obtain ⟨key, value⟩ := agree_append.mp same
    exact congrArg₂ Boundary.chain (agree_single.mp key) (value_eq template value)
  | returned original expected =>
    obtain ⟨value, ty⟩ := agree_append.mp same
    exact congrArg₂ Boundary.returned (value_eq original value) (atom_eq expected ty)
  | native original expected provenance =>
    obtain ⟨value, ty⟩ := agree_append.mp same
    exact congrArg₂ (fun x y => Boundary.native x y provenance) (value_eq original value) (caller_eq expected ty)
  | body | functionDone | producer => rfl

private theorem equation_eq (work : EquationWork) (same : Agree p q (equationNames work)) :
    work.rename p = work.rename q := by
  simp only [equationNames, agree_append] at same
  obtain ⟨⟨⟨⟨left, right⟩, pat⟩, body⟩, bindings⟩ := same
  rcases work with ⟨position, l, r, pattern, result, record⟩
  simp [EquationWork.rename, atom_eq l left, atom_eq r right, atom_eq pattern pat,
    atom_eq result body, bindings_agree p q record bindings]

private theorem equations_eq (works : List EquationWork) (same : Agree p q (works.flatMap equationNames)) :
    works.map (EquationWork.rename p) = works.map (EquationWork.rename q) := map_eq equation_eq works same

private theorem callSite_eq (site : CallSite) (same : Agree p q (callSiteNames site)) :
    renameCallSite p site = renameCallSite q site := by
  simp only [callSiteNames, agree_append] at same
  obtain ⟨⟨⟨⟨⟨hLive,hScope⟩,hOperator⟩,hOperands⟩,hExpected⟩,hFrame⟩ := same
  simp only [renameCallSite, atom_list_eq site.live hLive, scope_eq site.scope hScope,
    value_eq site.operator hOperator, values_eq site.arguments hOperands,
    atom_eq site.expected hExpected, frame_eq site.caller hFrame]

private theorem offer_eq (offer : CallOffer Frame) (same : Agree p q (offerNames offer)) :
    renameCallOffer p offer = renameCallOffer q offer := by
  cases offer with
  | tuple => rfl
  | invoke signature frame =>
      obtain ⟨signatureNames, frameNames⟩ := agree_append.mp same
      simp only [renameCallOffer, signature_eq signature signatureNames, frame_eq frame frameNames]
  | diagnostic error frame =>
      obtain ⟨errorNames, frameNames⟩ := agree_append.mp same
      simp only [renameCallOffer, atom_eq error errorNames, frame_eq frame frameNames]

theorem task_agrees (task : Task) (same : Agree p q (taskNames task)) : task.rename p = task.rename q := by
  cases task with
  | atom live scope value expected frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hValue⟩, hExpected⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, value_eq value hValue,
      atom_eq expected hExpected, frame_eq frame hFrame]
  | tuple live scope values frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hValues⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, values_eq values hValues,
      frame_eq frame hFrame]
  | branches live scope tail heads =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hTail⟩, hHeads⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, values_eq tail hTail,
      results_eq heads hHeads]
  | arguments live scope requests frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hRequests⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, requests_eq requests hRequests,
      frame_eq frame hFrame]
  | argumentBranches live scope original requests heads =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hOriginal⟩, hRequests⟩, hHeads⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, value_eq original hOriginal,
      requests_eq requests hRequests, results_eq heads hHeads]
  | function live scope expected signature operator operands frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨⟨⟨hLive, hScope⟩, hExpected⟩, hSignature⟩, hOperator⟩, hOperands⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, atom_eq expected hExpected,
      signature_eq signature hSignature, value_eq operator hOperator, values_eq operands hOperands,
      frame_eq frame hFrame]
  | functionBranches live scope requests heads =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hRequests⟩, hHeads⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, requests_eq requests hRequests,
      results_eq heads hHeads]
  | invocations live scope expected signature operator operands frames =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨⟨⟨hLive, hScope⟩, hExpected⟩, hSignature⟩, hOperator⟩, hOperands⟩, hFrames⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, atom_eq expected hExpected,
      signature_eq signature hSignature, value_eq operator hOperator, values_eq operands hOperands,
      frames_eq frames hFrames]
  | offers site pending =>
    obtain ⟨siteNames, pendingNames⟩ := agree_append.mp same
    simp only [Task.rename, callSite_eq site siteNames, map_eq offer_eq pending pendingNames]
  | minimal live scope caller value frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hCaller⟩, hValue⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, caller_eq caller hCaller,
      value_eq value hValue, frame_eq frame hFrame]
  | body live scope caller value frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hCaller⟩, hValue⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, caller_eq caller hCaller,
      value_eq value hValue, frame_eq frame hFrame]
  | invocation live scope caller value frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hCaller⟩, hValue⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, caller_eq caller hCaller,
      value_eq value hValue, frame_eq frame hFrame]
  | invocationEquations live scope original frame works =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hOriginal⟩, hFrame⟩, hWorks⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, value_eq original hOriginal,
      frame_eq frame hFrame, equations_eq works hWorks]
  | boundary live scope caller site value frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨⟨hLive, hScope⟩, hCaller⟩, hSite⟩, hValue⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, caller_eq caller hCaller,
      boundary_eq site hSite, value_eq value hValue, frame_eq frame hFrame]
  | boundaryBatch live scope caller site answers =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hCaller⟩, hSite⟩, hAnswers⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, caller_eq caller hCaller,
      boundary_eq site hSite, results_eq answers hAnswers]
  | calls live scope expected answers =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hExpected⟩, hAnswers⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, atom_eq expected hExpected,
      results_eq answers hAnswers]
  | call live scope value expected frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨hLive, hScope⟩, hValue⟩, hExpected⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, value_eq value hValue,
      atom_eq expected hExpected, frame_eq frame hFrame]
  | equations live scope original expected frame works =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨⟨hLive, hScope⟩, hOriginal⟩, hExpected⟩, hFrame⟩, hWorks⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, value_eq original hOriginal,
      atom_eq expected hExpected, frame_eq frame hFrame, equations_eq works hWorks]
  | returned live scope original expected value frame =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨⟨⟨⟨hLive, hScope⟩, hOriginal⟩, hExpected⟩, hValue⟩, hFrame⟩ := same
    simp only [Task.rename, atom_list_eq live hLive, scope_eq scope hScope, value_eq original hOriginal,
      atom_eq expected hExpected, value_eq value hValue, frame_eq frame hFrame]
  | capture answers saved caller =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨hAnswers, hSaved⟩, hCaller⟩ := same
    simp only [Task.rename, results_eq answers hAnswers, values_eq saved hSaved, frame_eq caller hCaller]
  | restore pairs saved caller =>
    simp only [taskNames, agree_append] at same
    obtain ⟨⟨hPairs, hSaved⟩, hCaller⟩ := same
    simp only [Task.rename, values_eq pairs hPairs, results_eq saved hSaved, frame_eq caller hCaller]

theorem continuation_agrees (continuation : Continuation) (same : Agree p q (continuationNames continuation)) :
    continuation.rename p = continuation.rename q := by
  cases continuation with
  | publish original =>
    simp only [Continuation.rename, atom_eq original same]
  | singleton => rfl
  | branches live scope tail =>
    simp only [continuationNames, agree_append] at same
    obtain ⟨⟨hLive, hScope⟩, hTail⟩ := same
    simp only [Continuation.rename, atom_list_eq live hLive, scope_eq scope hScope, values_eq tail hTail]
  | tupleTail head =>
    simp only [Continuation.rename, value_eq head same]
  | arguments live scope original requests =>
    simp only [continuationNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hOriginal⟩, hRequests⟩ := same
    simp only [Continuation.rename, atom_list_eq live hLive, scope_eq scope hScope,
      value_eq original hOriginal, requests_eq requests hRequests]
  | argumentTail head =>
    simp only [Continuation.rename, value_eq head same]
  | functionHeads live scope requests =>
    simp only [continuationNames, agree_append] at same
    obtain ⟨⟨hLive, hScope⟩, hRequests⟩ := same
    simp only [Continuation.rename, atom_list_eq live hLive, scope_eq scope hScope,
      requests_eq requests hRequests]
  | functionAssemble head =>
    simp only [Continuation.rename, value_eq head same]
  | diagnostics errors frame =>
    simp only [continuationNames, agree_append] at same
    obtain ⟨hErrors, hFrame⟩ := same
    simp only [Continuation.rename, atom_list_eq errors hErrors, frame_eq frame hFrame]
  | boundaryBatch live scope caller site =>
    simp only [continuationNames, agree_append] at same
    obtain ⟨⟨⟨hLive, hScope⟩, hCaller⟩, hSite⟩ := same
    simp only [Continuation.rename, atom_list_eq live hLive, scope_eq scope hScope,
      caller_eq caller hCaller, boundary_eq site hSite]
  | calls live scope expected =>
    simp only [continuationNames, agree_append] at same
    obtain ⟨⟨hLive, hScope⟩, hExpected⟩ := same
    simp only [Continuation.rename, atom_list_eq live hLive, scope_eq scope hScope,
      atom_eq expected hExpected]
  | append remaining =>
    simp only [Continuation.rename, task_agrees remaining same]
  | prepend selected =>
    simp only [Continuation.rename, results_eq selected same]
  | collect caller =>
    simp only [Continuation.rename, frame_eq caller same]

theorem stack_agrees (stack : List Continuation) (same : Agree p q (stackNames stack)) :
    stack.map (Continuation.rename p) = stack.map (Continuation.rename q) := map_eq continuation_agrees stack same

theorem control_agrees {Context : Type} (control : Control Context) (same : Agree p q (controlNames control)) :
    renameControl p control = renameControl q control := by
  induction control with
  | work task => exact congrArg Control.work (task_agrees task same)
  | returning answers => exact congrArg Control.returning (results_eq answers same)
  | context label child stack ih =>
    obtain ⟨inner, older⟩ := agree_append.mp same
    exact congrArg₂ (Control.context label) (ih inner) (stack_agrees stack older)

theorem configuration_agrees {Context World : Type} (worldsP worldsQ : Equiv.Perm World)
    (state : WorldConfiguration Context World) (world : worldsP state.world = worldsQ state.world)
    (same : Agree p q (retainedNames state)) : configuration p worldsP state = configuration q worldsQ state := by
  simp only [retainedNames, agree_append] at same
  obtain ⟨⟨control, stack⟩, emitted⟩ := same
  simp only [configuration, world, control_agrees _ control, stack_agrees _ stack, results_eq _ emitted]

end Agreement

/-- A new allocation can choose names without changing any past observed result or
the current control and its enclosing continuations. The world may use its own corresponding
renaming of reachable storage; this theorem holds with the same world action on both sides. -/
theorem extends_live_convention {Context World : Type} (prior : Equiv.Perm String) (worlds : Equiv.Perm World)
    (state : WorldConfiguration Context World) (past : Trace Result) (publicNames fresh chosen : List String)
    (freshDistinct : fresh.Nodup) (chosenDistinct : chosen.Nodup) (aligned : fresh.length = chosen.length)
    (sourceNew : ∀ name ∈ fresh, name ∉ publicNames ++ retainedNames state ++ traceNames past)
    (targetNew : ∀ name ∈ chosen, name ∉ (publicNames ++ retainedNames state ++ traceNames past).map prior) :
    ∃ next : Equiv.Perm String, Agree next prior publicNames ∧
      configuration next worlds state = configuration prior worlds state ∧
      renameTrace next past = renameTrace prior past ∧ fresh.map next = chosen := by
  obtain ⟨next, preserves, maps⟩ := extend_pair (publicNames ++ retainedNames state ++ traceNames past) prior fresh chosen
    freshDistinct chosenDistinct aligned sourceNew targetNew
  simp only [agree_append] at preserves
  obtain ⟨⟨visible, saved⟩, history⟩ := preserves
  exact ⟨next, visible, configuration_agrees worlds worlds state rfl saved, trace_agrees next prior past history, maps⟩

#print axioms task_agrees
#print axioms configuration_agrees
#print axioms extends_live_convention

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.ContinuationSupport
