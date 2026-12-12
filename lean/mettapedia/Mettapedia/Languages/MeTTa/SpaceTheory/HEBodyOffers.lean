module

public import Mettapedia.Languages.MeTTa.HE.CheckedNativeReturn
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECompletedNativeBatch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedCast
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusRenaming

/-!
# Checked body offers for scoped HE

The finite compiler performs only local scheduling, never the work it
schedules. Producer-completed values are returned or cast in the reached
world; they are not reentered as functions. Both cases use the existing
body rule and its actual surrounding continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Conformance (isEmptyOrErrorRel_iff_isEmptyOrError)
open RecursiveTasks.Contextual (Task Continuation)
open ScopedInvocationSupport (boundedLookup)
open HEFocused (Leaf Focus Parent restore)
open HEBodyEntry (Plan)
open HECoherentEquationReplay (nameFence keeps_interface postcompose_history)
open HECoherentTraceNames (Batches)
open HEWorldStepRenaming (configuration renameFocus renameFocus_fixed renameFocus_refl renameLeaf)
open HENativeOnTransform (Presentation atom)
open ContextualData (taskData)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints listedRelation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform
open PureContinuationRules (Width)
open StateRulesOnTheStep (fields)

abbrev Output := Leaf × List Continuation
abbrev Catalogue (space : Space) (lookup : CastLookup) (p : Policy) (task : Task) :=
  Cover (fun out : Output => Plan space lookup p task out.1 out.2)

protected instance (value : Atom) : Decidable (IsEmptyOrErrorRel value) :=
  decidable_of_iff _ (isEmptyOrErrorRel_iff_isEmptyOrError value).symm

protected instance (p : Policy) (value : Entry.Value) : Decidable (FunctionPending p value) :=
  decidable_of_iff (HELookupBatchCode.needsFunction p value = true) (HELookupBatchCode.needsFunction_iff p value)

protected def returnedChild : (value : Entry.Value) →
    Option { child : Entry.Value // ∃ status, value = .expression status [.symbol "return", child] }
  | .expression status [.symbol "return", child] => some ⟨child, status, rfl⟩
  | _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers (returnedChild)

protected theorem return_shape {value : Entry.Value} {atom : Atom}
    (found : value.erase = .expression [.symbol "return", atom]) :
    ∃ status child, value = .expression status [.symbol "return", child] := by
  cases value with
  | symbol | var | grounded => simp [Entry.Value.erase] at found
  | expression status children =>
    simp only [Entry.Value.erase, Atom.expression.injEq] at found
    obtain ⟨head, rest, rfl, headEq, tail⟩ := List.map_eq_cons_iff.mp found
    obtain ⟨child, last, rfl, _, lastEq⟩ := List.map_eq_cons_iff.mp tail
    obtain rfl : last = [] := List.map_eq_nil_iff.mp lastEq
    have headShape : head = .symbol "return" := by
      cases head <;> simp [Entry.Value.erase] at headEq ⊢
      exact headEq
    exact ⟨status, child, congrArg (fun x => Entry.Value.expression status [x, child]) headShape⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers (return_shape)

protected def functionResult (space : Space) (lookup : CastLookup) (p : Policy) (live : List Atom)
    (scope : List String) (caller : Option Atom) (value : Entry.Value) (frame : Frame) :
    Catalogue space lookup p (.boundary live scope caller .functionDone value frame) :=
  match read : returnedChild value with
  | some child =>
    Cover.singleton (.returning [(child.val, frame)], [])
      (by obtain ⟨child, status, rfl⟩ := child; exact .functionReturn)
      (fun other admitted => by
        rcases other with ⟨body, front⟩
        obtain ⟨child, status, rfl⟩ := child
        cases admitted with
        | functionReturn => rfl
        | functionNoReturn absent => exact (absent child.erase (by simp [Entry.Value.erase])).elim)
  | none =>
    let noReturn : ∀ result, value.erase ≠ .expression [.symbol "return", result] := by
      intro result shape
      obtain ⟨status, child, same⟩ := return_shape shape
      rw [same] at read
      change some _ = none at read
      cases read
    Cover.singleton
      (.returning [(Entry.Value.ofAtom (Minimal.functionTerminalResult caller value.erase), frame)], [])
      (.functionNoReturn noReturn) (fun other admitted => by
        rcases other with ⟨body, front⟩
        cases admitted with
        | functionNoReturn => rfl
        | functionReturn =>
          rename_i status child
          exact (noReturn child.erase (by simp [Entry.Value.erase])).elim)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers (functionResult)

protected theorem refused_not_stopped : ¬IsEmptyOrErrorRel Atom.notReducible := by
  simp [IsEmptyOrErrorRel, IsErrorRel, Atom.notReducible, Atom.empty]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers (refused_not_stopped)

def compileOn (alphabet : List String) (space : Space) (p : Policy) (allowance : Nat) :
    (task : Task) → Option (Catalogue space (boundedLookup alphabet) p task)
  | .body live scope caller value frame =>
    some (Cover.singleton (.work (.minimal live scope caller value frame), [.boundaryBatch live scope caller .body])
      .beginBody (fun ⟨_, _⟩ h => by cases h; rfl))
  | .boundary live scope caller site value frame =>
    match site with
    | .chain name template =>
      some (Cover.singleton (.work (.minimal live scope caller
        (substituteBinder p name (frame.read p value) template) frame), [])
        .chain (fun ⟨_, _⟩ h => by cases h; rfl))
    | .body =>
      if embedded : Minimal.embeddedInstruction (frame.read p value).erase = true then
        some (Cover.singleton (.work (.body live scope caller (frame.read p value) frame), [])
          (.bodyResume embedded) (fun ⟨_, _⟩ h => by
            cases h with
            | bodyResume => rfl
            | bodyTerminal notInstruction => rw [embedded] at notInstruction; cases notInstruction))
      else
        let absent := Bool.eq_false_iff.mpr embedded
        some (Cover.singleton (.returning [(frame.read p value, frame)], [])
          (.bodyTerminal absent) (fun ⟨_, _⟩ h => by
            cases h with
            | bodyTerminal => rfl
            | bodyResume instruction => exact (embedded instruction).elim))
    | .functionDone =>
      some (functionResult space (boundedLookup alphabet) p live scope caller value frame)
    | .producer =>
      if pending : FunctionPending p value then
        some (Cover.singleton (.work (.minimal live scope caller value frame), []) (.producerFunction pending)
          (fun ⟨_, _⟩ h => by
            cases h with
            | producerFunction => rfl
            | producerRaw nonFunction => exact (nonFunction pending).elim))
      else
        some (Cover.singleton (.returning [(value, frame)], []) (.producerRaw pending)
          (fun ⟨_, _⟩ h => by
            cases h with
            | producerRaw => rfl
            | producerFunction active => exact (pending active).elim))
    | .returned original expected =>
      some (Cover.singleton (.work (.returned live scope original expected value frame), [])
        .acceptReturn (fun ⟨_, _⟩ h => by cases h; rfl))
    | .native original none .emitted =>
      some (Cover.singleton (.work (.boundary live scope (some original.erase) .producer value frame), [])
        .nativeEmittedRaw (fun ⟨_, _⟩ h => by cases h; rfl))
    | .native original (some expected) .emitted =>
      some (Cover.singleton (.work (.boundary (expected :: live) scope (some original.erase) .producer value frame),
          [.boundaryBatch live scope caller (.returned original expected)])
        .nativeEmittedTyped (fun ⟨_, _⟩ h => by cases h; rfl))
    | .native _ none .completed =>
      some (Cover.singleton (.returning [(value, frame)], [])
        .nativeCompletedRaw (fun ⟨_, _⟩ h => by cases h; rfl))
    | .native original (some expected) .completed => do
      let reads := invocationTypeScope scope live original.erase expected frame.bindings
      let choices ← CheckedNativeReturn.check alphabet reads space p frame value expected allowance
      return (choices.map (fun results => (Leaf.returning results, []))).transport (fun out => by
        constructor
        · rintro ⟨_, allowed, rfl⟩
          exact .nativeCompletedTyped allowed
        · rcases out with ⟨_, _⟩
          intro answered
          cases answered with
          | nativeCompletedTyped allowed => exact ⟨_, allowed, rfl⟩)
  | .boundaryBatch live scope caller site [] =>
    some (Cover.singleton (.returning [], []) .batchNil (fun ⟨_, _⟩ h => by cases h; rfl))
  | .boundaryBatch live scope caller site (head :: tail) =>
    some (Cover.singleton (.work (.boundary live scope caller site head.1 head.2),
        [.append (.boundaryBatch live scope caller site tail)])
      .batchCons (fun ⟨_, _⟩ h => by cases h; rfl))
  | .returned live scope original expected value frame =>
    if refuses : value.erase = Atom.notReducible then
      some (Cover.singleton (.returning [(original, frame)], []) (.refused refuses)
        (fun ⟨_, _⟩ h => by
          cases h with
          | refused => rfl
          | stopped stopped => exact (refused_not_stopped (refuses ▸ stopped)).elim
          | evaluate other _ => exact (other refuses).elim))
    else if stopped : IsEmptyOrErrorRel value.erase then
      some (Cover.singleton (.returning [(value, frame)], []) (.stopped stopped)
        (fun ⟨_, _⟩ h => by
          cases h with
          | refused equality => exact (refuses equality).elim
          | stopped => rfl
          | evaluate _ running => exact (running stopped).elim))
    else
      some (Cover.singleton (.work (.atom live scope value expected frame), []) (.evaluate refuses stopped)
        (fun ⟨_, _⟩ h => by
          cases h with
          | refused eq => exact (refuses eq).elim
          | stopped failed => exact (stopped failed).elim
          | evaluate => rfl))
  | _ => none

def alphabetFor (retained : List String) (space : Space) : Task → List String
  | .boundary live scope _ (.native original (some expected) .completed) value frame =>
    HEPinnedCast.alphabet retained (invocationTypeScope scope live original.erase expected frame.bindings)
      space frame value expected
  | _ => retained

def compile (retained : List String) (space : Space) (p : Policy) (task : Task) (allowance : Nat) :
    Option (Catalogue space (boundedLookup (alphabetFor retained space task)) p task) :=
  compileOn (alphabetFor retained space task) space p allowance task

inductive Choice where
  | ordinary (index : Nat)
  | completed (choice : CheckedNativeReturn.Choice)

abbrev Selected (retained : List String) (space : Space) (p : Policy) (task : Task) :=
  { output : Output // Plan space (boundedLookup (alphabetFor retained space task)) p task output.1 output.2 }

protected def chooseCompleted (retained : List String) (space : Space) (p : Policy) (allowance : Nat)
    (choice : CheckedNativeReturn.Choice) : (task : Task) → Option (Selected retained space p task)
  | .boundary live scope _ (.native original (some expected) .completed) value frame => do
    let reads := invocationTypeScope scope live original.erase expected frame.bindings
    let names := HEPinnedCast.alphabet retained reads space frame value expected
    let selected ← CheckedNativeReturn.select names reads space p frame value expected allowance choice
    return ⟨(.returning selected.val, []), .nativeCompletedTyped selected.property⟩
  | _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers (chooseCompleted)

def select (retained : List String) (space : Space) (p : Policy) (task : Task) (allowance : Nat) :
    Choice → Option (Selected retained space p task)
  | .ordinary index => do
    let catalogue ← compile retained space p task allowance
    let chosen ← (catalogue.values[index]?).attach
    return ⟨chosen.val, (catalogue.exact _).mp (List.mem_of_getElem? chosen.property)⟩
  | .completed choice => chooseCompleted retained space p allowance choice task

private def TypedCompletion (task : Task) : Prop :=
  ∃ live scope caller original expected value frame,
    task = .boundary live scope caller (.native original (some expected) .completed) value frame

private theorem ordinary_compiles (retained : List String) (space : Space) (p : Policy) {task : Task} {output : Output}
    (plain : ¬TypedCompletion task)
    (planned : Plan space (boundedLookup (alphabetFor retained space task)) p task output.1 output.2) :
    ∃ catalogue, compile retained space p task 0 = some catalogue := by
  generalize outEq : output.1 = leaf at planned
  generalize framesEq : output.2 = frames at planned
  cases planned <;> first
    | exact ⟨_, rfl⟩
    | exact (plain ⟨_, _, _, _, _, _, _, rfl⟩).elim
    | simp only [compile, compileOn]
      split <;> exact ⟨_, rfl⟩

/-- The body port checks one licensed continuation. A completed native
cast does not require enumeration of unrelated raw return records. -/
theorem select_exists (retained : List String) (space : Space) (p : Policy) {task : Task} {output : Output}
    (planned : Plan space (boundedLookup (alphabetFor retained space task)) p task output.1 output.2) :
    ∃ choice allowance chosen, select retained space p task allowance choice = some chosen ∧ chosen.val = output := by
  classical
  by_cases typed : TypedCompletion task
  · obtain ⟨live, scope, caller, original, expected, value, frame, rfl⟩ := typed
    rcases output with ⟨leaf, frames⟩
    cases planned with
    | nativeCompletedTyped legal =>
      let reads := invocationTypeScope scope live original.erase expected frame.bindings
      let names := HEPinnedCast.alphabet retained reads space frame value expected
      obtain ⟨choice, lower, ready⟩ := CheckedNativeReturn.select_eventually names reads space p frame value expected legal
      obtain ⟨selected, computed, exactResults⟩ := ready lower le_rfl
      refine ⟨.completed choice, lower, ?_⟩
      dsimp only [names, reads] at computed
      simp only [select, chooseCompleted, computed, bind, Option.bind_some]
      exact ⟨_, rfl, congrArg (fun r : List Result => (Leaf.returning r, [])) exactResults⟩
  · obtain ⟨catalogue, compiled⟩ := ordinary_compiles retained space p typed planned
    obtain ⟨index, listed⟩ := List.mem_iff_getElem?.mp ((catalogue.exact output).mpr planned)
    refine ⟨.ordinary index, 0, ?_⟩
    simp only [select, compiled, Bind.bind, Option.bind]
    rw [Option.attach_eq_some _ ⟨output, listed⟩]
    exact ⟨_, rfl, rfl⟩

theorem compiled_native_return {retained : List String} {space : Space} {p : Policy}
    {live : List Atom} {scope : List String} {caller : Option Atom} {original value : Entry.Value}
    {expected : Atom} {frame : Frame} {allowance : Nat}
    {catalogue : Catalogue space (boundedLookup (alphabetFor retained space
      (.boundary live scope caller (.native original (some expected) .completed) value frame))) p
      (.boundary live scope caller (.native original (some expected) .completed) value frame)}
    (compiled : compile retained space p
      (.boundary live scope caller (.native original (some expected) .completed) value frame) allowance = some catalogue) :
    let reads := invocationTypeScope scope live original.erase expected frame.bindings
    ∃ accepted, CheckedNativeReturn.check (HEPinnedCast.alphabet retained reads space frame value expected)
      reads space p frame value expected allowance = some accepted := by
  simp only [compile, compileOn, alphabetFor] at compiled
  obtain ⟨accepted, ready, _⟩ := Option.bind_eq_some_iff.mp compiled
  exact ⟨accepted, ready⟩

private theorem change_completion {space : Space} {first second : CastLookup} {p : Policy}
    {task : Task} {body : Leaf} {frames : List Continuation}
    (mapped : ∀ live scope caller original expected value frame results,
      task = .boundary live scope caller (.native original (some expected) .completed) value frame →
      let read := invocationTypeScope scope live original.erase expected frame.bindings
      NativeCompletedReturnRel space (first read space) p value expected frame results →
      NativeCompletedReturnRel space (second read space) p value expected frame results)
    (source : Plan space first p task body frames) : Plan space second p task body frames := by
  cases source <;> first
    | exact .beginBody
    | exact .chain
    | exact .bodyTerminal (by assumption)
    | exact .bodyResume (by assumption)
    | exact .functionReturn
    | exact .functionNoReturn (by assumption)
    | exact .producerRaw (by assumption)
    | exact .producerFunction (by assumption)
    | exact .acceptReturn
    | exact .batchNil
    | exact .batchCons
    | exact .nativeEmittedRaw
    | exact .nativeEmittedTyped
    | exact .nativeCompletedRaw
    | exact .nativeCompletedTyped (mapped _ _ _ _ _ _ _ _ rfl (by assumption))
    | exact .refused (by assumption)
    | exact .stopped (by assumption)
    | exact .evaluate (by assumption) (by assumption)

theorem forget_bound {space : Space} {alphabet : List String} {p : Policy} {task : Task} {body : Leaf}
    {frames : List Continuation}
    (source : Plan space (boundedLookup alphabet) p task body frames) :
    Plan space scopedLookup p task body frames :=
  change_completion (fun _ _ _ _ _ _ _ _ _ emitted => CheckedNativeReturn.forget_bound emitted) source

private theorem neutral_leaf (body : Leaf) : renameLeaf (Equiv.refl String) body = body := by
  cases body <;> simp [renameLeaf]

private theorem neutral_front (frames : List Continuation) :
    frames.map (Continuation.rename (Equiv.refl String)) = frames := by
  simp

/-- The only name choices in a body plan come from casting a producer-
completed value. The remaining body scheduling leaves the name convention
unchanged. -/
theorem represents (retained : List String) (space : Space) (p : Policy)
    {task : Task} {body : Leaf} {frames : List Continuation}
    (source : Plan space scopedLookup p task body frames) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧
      Plan space (boundedLookup (alphabetFor retained space task)) p task (renameLeaf names body)
        (frames.map (Continuation.rename names)) := by
  classical
  by_cases typed : ∃ live scope caller original expected value frame,
      task = .boundary live scope caller (.native original (some expected) .completed) value frame
  · obtain ⟨live, scope, caller, original, expected, value, frame, rfl⟩ := typed
    cases source with
    | nativeCompletedTyped emitted =>
      cases emitted with
      | keep kept =>
        refine ⟨Equiv.refl String, fun _ _ => rfl, ?_⟩
        rw [neutral_leaf, neutral_front]
        exact .nativeCompletedTyped (.keep kept)
      | cast notKept selected delivered =>
        obtain ⟨names, fixes, _, compiled, exactResult⟩ := HEPinnedCast.represents retained
          (invocationTypeScope scope live original.erase expected frame.bindings) space p frame value expected
          ⟨_, selected, delivered⟩
        exact ⟨names, fixes, .nativeCompletedTyped (.cast notKept compiled exactResult)⟩
  · refine ⟨Equiv.refl String, fun _ _ => rfl, ?_⟩
    rw [neutral_leaf, neutral_front]
    exact change_completion (fun live scope caller original expected value frame _ shape _ =>
      (typed ⟨live, scope, caller, original, expected, value, frame, shape⟩).elim) source

variable {Context World : Type}

protected theorem allow (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup)
    {alphabet : List String} {world : World} {scope : Context} {p : Policy} {task : Task} {output : Output}
    (bound : Plan (env.view world scope) (boundedLookup alphabet) p task output.1 output.2) :
    Plan (env.view world scope) env.lookup p task output.1 output.2 :=
  lookup.symm ▸ forget_bound bound
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers (allow)

def offersAt (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (task : Task) (world : World) (scope : Context)
    {alphabet : List String} (catalogue : Catalogue (env.view world scope) (boundedLookup alphabet) p task)
    (width : Width) : List (Offer (HEControlOnTransform.operations code env p)) :=
  catalogue.values.attach.filterMap fun selected =>
    let output := selected.val
    if length : output.2.length = width.slots.length then
      some (HECompletedNativeBatch.bodyOffer code env p world scope width task output.1 output.2
        (allow env lookup ((catalogue.exact _).mp selected.property)) length)
    else none

def offers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (task : Task) (world : World) (scope : Context)
    {alphabet : List String} (catalogue : Catalogue (env.view world scope) (boundedLookup alphabet) p task) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  ([.direct, .one] : List Width).flatMap (offersAt code env lookup p task world scope catalogue)

private theorem single_width {frames : List Continuation} (bounded : frames.length ≤ 1) :
    ∃ width : Width, width ∈ ([.direct, .one] : List Width) ∧ frames.length = width.slots.length := by
  cases frames with
  | nil => exact ⟨.direct, by simp, rfl⟩
  | cons first rest =>
    have empty : rest.length = 0 := by simp only [List.length_cons] at bounded; omega
    obtain rfl := List.length_eq_zero_iff.mp empty
    exact ⟨.one, by simp, rfl⟩

def chosenOffers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (task : Task) (world : World) (scope : Context)
    {retained : List String} (chosen : Selected retained (env.view world scope) p task) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  ([.direct, .one] : List Width).filterMap fun width =>
    if size : chosen.val.2.length = width.slots.length then
      some (HECompletedNativeBatch.bodyOffer code env p world scope width task chosen.val.1 chosen.val.2
        (allow env lookup chosen.property) size)
    else none

private theorem fires_offered (code : Presentation Context World) (env : WorldEnvironment Context World)
    (p : Policy) (task : Task) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩})
    {output : Output} (planned : Plan (env.view world scope) env.lookup p task output.1 output.2)
    (width : Width) (size : output.2.length = width.slots.length)
    (choices : List (Offer (HEControlOnTransform.operations code env p)))
    (offered : HECompletedNativeBatch.bodyOffer code env p world scope width task output.1 output.2 planned size ∈ choices) :
    HEExecutablePorts.EncodedFiring code choices current
      ⟨world, scope, output.1, output.2 ++ stack, parents, emitted⟩ := by
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have listed : HEBodyReturnOnTransform.bodyRule width ∈ HEControlOnTransform.rules := by
    have rule := HEBodyReturnOnTransform.body_rule_mem width (size ▸ planned.frames_bound)
    simp [HEControlOnTransform.rules, rule]
  let one := HECompletedNativeBatch.bodyOffer code env p world scope width task output.1 output.2
    planned size
  apply FinitePortQueries.realizes_listed_step _ fragment ready listed
  rw [encoded, HEControlOnTransform.encode_body code task world scope stack parents emitted planned.covered]
  let a := HEBodyReturnOnTransform.ambient code world scope stack parents emitted (atom (taskData task))
  apply (PureContinuationRules.step_exact _ (.work 8) _ width a _).mpr
  refine ⟨.sym (HEWorkView.leafView output.1).1, fields (HEWorkView.leafView output.1).2,
    HEBodyReturnOnTransform.frameData output.2, (List.length_map _).trans size,
    ⟨one, offered, rfl, rfl, rfl⟩, ?_⟩
  rw [HEBodyReturnOnTransform.outcome_exact]
  cases output.1 <;> rfl

theorem fires_chosen (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (task : Task) (world : World) (scope : Context)
    {retained : List String} (chosen : Selected retained (env.view world scope) p task)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    HEExecutablePorts.EncodedFiring code (chosenOffers code env lookup p task world scope chosen) current
      ⟨world, scope, chosen.val.1, chosen.val.2 ++ stack, parents, emitted⟩ := by
  obtain ⟨width, uses, size⟩ := single_width chosen.property.frames_bound
  apply fires_offered code env p task world scope stack parents emitted ready encoded (allow env lookup chosen.property)
    width size
  exact List.mem_filterMap.mpr ⟨width, uses, by simp [size]⟩

theorem fires_member (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (task : Task) (world : World) (scope : Context)
    {alphabet : List String} (catalogue : Catalogue (env.view world scope) (boundedLookup alphabet) p task)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩})
    {output : Output} (present : output ∈ catalogue.values) :
    HEExecutablePorts.EncodedFiring code (offers code env lookup p task world scope catalogue) current
      ⟨world, scope, output.1, output.2 ++ stack, parents, emitted⟩ := by
  have allowed := (catalogue.exact _).mp present
  obtain ⟨width, uses, size⟩ := single_width allowed.frames_bound
  apply fires_offered code env p task world scope stack parents emitted ready encoded (allow env lookup allowed)
    width size
  exact List.mem_flatMap.mpr
    ⟨width, uses, List.mem_filterMap.mpr ⟨⟨output, present⟩, List.mem_attach _ _, by simp [size]⟩⟩

theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (task : Task) (world : World) (scope : Context)
    (supported : HEBodyEntry.covered task = true) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) (past : Trace Result) (visible : List String)
    (catalogue : Catalogue (env.view world scope) (boundedLookup
      (alphabetFor (nameFence ⟨world, scope, .work task, stack, parents, emitted⟩ past visible)
        (env.view world scope) task)) p task)
    {prior : Equiv.Perm String} {earlier : Trace Result} (linked : Batches prior earlier past)
    {after : Focus Context World}
    (source : HEExecutablePorts.Move env p ⟨world, scope, .work task, stack, parents, emitted⟩ after)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code ⟨world, scope, .work task, stack, parents, emitted⟩}) :
    let entered : Focus Context World := ⟨world, scope, .work task, stack, parents, emitted⟩
    ∃ names : Equiv.Perm String, Fixes (nameFence entered past visible) names ∧
      configuration names (Equiv.refl World) (restore entered) = restore entered ∧
      Batches (names * prior) earlier past ∧
      HEExecutablePorts.EncodedFiring code (offers code env lookup p task world scope catalogue) current
        (renameFocus names (Equiv.refl World) after) := by
  let entered : Focus Context World := ⟨world, scope, .work task, stack, parents, emitted⟩
  obtain ⟨body, frames, allowed, rfl⟩ :=
    (HEBodyEntry.step_iff env p task supported world scope stack parents emitted after).mp source
  have sourcePlan : Plan (env.view world scope) scopedLookup p task body frames := lookup ▸ allowed
  obtain ⟨names, fixed, bounded⟩ := represents (nameFence entered past visible) (env.view world scope) p sourcePlan
  obtain ⟨_, kept, keepTrace⟩ := keeps_interface entered past visible fixed
  have prior' := postcompose_history names prior linked
  rw [keepTrace] at prior'
  have stateSame := renameFocus_fixed kept
  have stackEq : stack.map (Continuation.rename names) = stack := congrArg Focus.stack stateSame
  have parentsEq : parents.map (HEWorldStepRenaming.renameParent names) = parents := congrArg Focus.parents stateSame
  have emittedEq : emitted.map (Result.rename names) = emitted := congrArg Focus.emitted stateSame
  have chosen : (renameLeaf names body, frames.map (Continuation.rename names)) ∈ catalogue.values :=
    (catalogue.exact _).mpr bounded
  refine ⟨names, fixed, kept, prior', ?_⟩
  simpa only [renameFocus, Equiv.refl_apply, List.map_append, stackEq, parentsEq, emittedEq] using
    fires_member code env lookup p task world scope catalogue stack parents emitted ready encoded chosen

end Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers
