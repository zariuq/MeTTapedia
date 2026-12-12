module

public import Mettapedia.Languages.MeTTa.HE.EquationOrbitCatalogue
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedLookupPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETraceExtension

/-!
# The finite equation catalogue at the invocation port

The entered request keeps its world and full read scope. Compile its local source query to
licensed batches and feed them to the same condition ports as a single checked lookup. The
finite cover is up to one renaming and binding presentation, not exact spelling equality.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Spec.Eval.Completed (Policy WorldEnvironment Result Frame)
open EquationOrbitCatalogue (Problem WorkAgrees)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open Mettapedia.Languages.MeTTa.HE.ContextualData (taskData)
open HEInvocationEntry (Input Mode Request)
open HECheckedLookupPort (Batch enter)
open HENativeOnTransform (Presentation atom)
open HEFocused (Parent)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries (Offer)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform.StateRulesOnTheStep (fields)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open HEWorldStepRenaming (renameTrace)
open HEWorldStepRenaming.TraceExtension (traceNames environmentNames trace_agrees)

variable {Context World : Type}

def heldNames (input : Input) (mode : Mode) : List String :=
  input.scope ++ environmentNames input.frame.environment ++ mode.caller.toList.flatMap Spec.Type.Presentation.TypeSubst.typeVars

def problem (space : Space) (input : Input) (mode : Mode) (history : List String) : Problem :=
  ⟨space, heldNames input mode ++ history, mode.protect input.live, input.value.erase, input.frame.bindings⟩

theorem fixes_recorded {space : Space} {input : Input} {mode : Mode} {p : Equiv.Perm String}
    (past : Trace Result) (other : List String)
    (fixed : Fixes (problem space input mode (traceNames past ++ other)).fixedNames p) : renameTrace p past = past := by
  calc
    _ = renameTrace (Equiv.refl String) past := trace_agrees p (Equiv.refl String) past (fun name already =>
      fixed name (by simp [Problem.fixedNames, problem, already]))
    _ = past := by simp [renameTrace]

def compile (space : Space) (input : Input) (mode : Mode) (history : List String) (budget : Nat) :
    Option (List (Batch space input mode)) :=
  match accepted : (problem space input mode history).enumerate budget with
  | none => none
  | some frontiers => some (frontiers.attach.map fun selected =>
    ⟨selected.val, by
      change (problem space input mode history).Full selected.val
      exact EquationOrbitCatalogue.enumerate_sound accepted selected.val selected.property⟩)

theorem compile_eventually (space : Space) (input : Input) (mode : Mode) (history : List String) :
    ∃ lower, ∀ budget, lower ≤ budget → ∃ batches, compile space input mode history budget = some batches := by
  obtain ⟨lower, ready⟩ := EquationOrbitCatalogue.enumerate_eventually (problem space input mode history)
  refine ⟨lower, fun budget enough => ?_⟩
  obtain ⟨frontiers, computed⟩ := ready budget enough
  unfold compile
  split
  · rename_i absent
    cases absent.symm.trans computed
  · exact ⟨_, rfl⟩

theorem compile_stable (space : Space) (input : Input) (mode : Mode) (history : List String)
    {budget : Nat} {batches : List (Batch space input mode)}
    (accepted : compile space input mode history budget = some batches) (extra : Nat) :
    compile space input mode history (budget + extra) = some batches := by
  unfold compile at accepted
  split at accepted
  · cases accepted
  · rename_i frontiers found
    obtain rfl := (Option.some.inj accepted).symm
    have later := EquationOrbitCatalogue.enumerate_stable (problem space input mode history) extra found
    unfold compile
    split
    · rename_i declined
      cases later.symm.trans declined
    · rename_i other response
      obtain rfl := Option.some.inj (later.symm.trans response)
      rfl

theorem compile_covers {space : Space} {input : Input} {mode : Mode} {history : List String} {budget : Nat}
    {batches : List (Batch space input mode)} (accepted : compile space input mode history budget = some batches)
    {source : List EquationWork} (legal : (problem space input mode history).Full source) :
    ∃ p : Equiv.Perm String, Fixes (problem space input mode history).fixedNames p ∧
      ∃ batch ∈ batches, List.Forall₂ WorkAgrees (source.map (EquationWork.rename p)) batch.val := by
  unfold compile at accepted
  split at accepted
  · cases accepted
  · rename_i frontiers computed
    obtain rfl := (Option.some.inj accepted).symm
    obtain ⟨p, fixed, selected, inside, related⟩ := EquationOrbitCatalogue.orbit_complete computed legal
    refine ⟨p, fixed, ⟨selected, by
      change (problem space input mode history).Full selected
      exact EquationOrbitCatalogue.enumerate_sound computed selected inside⟩, ?_, related⟩
    exact List.mem_map.mpr ⟨⟨selected, inside⟩, List.mem_attach _ _, rfl⟩

def offers (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : Input) (mode : Mode)
    (batches : List (Batch (env.view world scope) input mode))
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel env.dispatch input.value.erase) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  batches.flatMap fun batch => (enter env p world scope input mode batch safe ordinary).offersAt code .direct

def nextLeaf (input : Input) (mode : Mode) : List EquationWork → HEFocused.Leaf
  | [] => match mode with
    | .typed _ => .returning [(input.value, input.frame)]
    | .raw _ => .returning [(.symbol "NotReducible", input.frame)]
  | first :: rest => .work (Request.retained input mode.expected (first :: rest)).task

theorem query_continuation (env : WorldEnvironment Context World) (p : Policy)
    (input : Input) (mode : Mode) (work : List EquationWork) :
    HEInvocationEntry.continuation p env.dispatch (.invoke input mode) (.query work) =
      some (nextLeaf input mode work, []) := by
  cases mode <;> cases work <;> rfl

def arguments (code : Presentation Context World) (world : World) (scope : Context) (input : Input) (mode : Mode) :
    List Expr := [atom (code.world world), atom (code.context scope), atom (taskData (Request.invoke input mode).task)]

theorem offered (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : Input) (mode : Mode)
    (batches : List (Batch (env.view world scope) input mode))
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel env.dispatch input.value.erase)
    {batch : Batch (env.view world scope) input mode} (inside : batch ∈ batches) :
    ∃ point ∈ offers code env p world scope input mode batches safe ordinary,
      point.port = 9 ∧ point.arguments = arguments code world scope input mode ∧
      point.reply = fields (HEInvocationOnTransform.replyFields code world
        (nextLeaf input mode batch.val) []) := by
  let selected := enter env p world scope input mode batch safe ordinary
  let reply := fields (HEInvocationOnTransform.replyFields code world (nextLeaf input mode batch.val) [])
  have encoded : reply ∈ selected.wire code .direct := by
    change reply ∈ HETypedPlanPorts.invocationReplies code env p .direct
      (.invoke input mode) [(.query batch.val, world)]
    simp [HETypedPlanPorts.invocationReplies, query_continuation, HEInvocationOnTransform.Shape.slots, reply]
  let member : { result // result ∈ selected.wire code .direct } := ⟨reply, encoded⟩
  let point : Offer (HEControlOnTransform.operations code env p) :=
    ⟨9, arguments code world scope input mode, reply, selected.wire_sound code .direct reply encoded⟩
  refine ⟨point, List.mem_flatMap.mpr ⟨batch, inside, ?_⟩, rfl, rfl, rfl⟩
  exact List.mem_map.mpr ⟨member, List.mem_attach _ _, rfl⟩

/-- The finite representative of every legal equation frontier is taken by an actual
machine firing from the entered state. It installs the corresponding retained work
without disturbing the world, continuation, or publication history. -/
theorem realizes_query (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (scope : Context) (input : Input) (mode : Mode) (history : List String) (budget : Nat)
    {batches : List (Batch (env.view world scope) input mode)}
    (compiled : compile (env.view world scope) input mode history budget = some batches)
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel env.dispatch input.value.erase)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {entered : Store Expr} (ok : entered.WellFormed)
    (shown : Rows.bagOf entered = {(HEInvocationOnTransform.requestAtom code (.invoke input mode)
      world scope stack parents emitted)})
    {source : List EquationWork}
    (legal : EquationFrontierRel (env.view world scope) (mode.protect input.live) input.value.erase input.frame.bindings source) :
    ∃ perm : Equiv.Perm String, Fixes (problem (env.view world scope) input mode history).fixedNames perm ∧
      ∃ batch ∈ batches, List.Forall₂ WorkAgrees (source.map (EquationWork.rename perm)) batch.val ∧
        ∃ next, Fires Rows.matcher (Rows.answers (FinitePortQueries.portPoints
          (offers code env p world scope input mode batches safe ordinary))) HEControlOnTransform.rules entered next ∧
          Rows.bagOf next = {(HEInvocationOnTransform.outcomeAtom code world scope
            (nextLeaf input mode batch.val) [] stack parents emitted)} := by
  have inProblem : (problem (env.view world scope) input mode history).Full source := legal
  obtain ⟨perm, fixed, batch, chosen, work⟩ := compile_covers compiled inProblem
  refine ⟨perm, fixed, batch, chosen, work, ?_⟩
  let all := offers code env p world scope input mode batches safe ordinary
  have fragment : Rows.Fragment HEControlOnTransform.rules :=
    ⟨fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.1,
      fun _ inside => (HEControlOnTransform.ordinary_rule_shape inside).2.2⟩
  have member : HEInvocationOnTransform.rule .direct ∈ HEControlOnTransform.rules := by
    simp [HEControlOnTransform.rules, HEInvocationOnTransform.rules, HEInvocationOnTransform.shapes]
  apply FinitePortQueries.realizes_listed_step all fragment ok member
  rw [shown]
  apply HEInvocationOnTransform.rule_of_point _ code .direct (.invoke input mode) world world scope
    (nextLeaf input mode batch.val) [] stack parents emitted rfl
  obtain ⟨point, listed, port, args, value⟩ := offered code env p world scope input mode batches safe ordinary chosen
  exact ⟨point, listed, port.symm, args.symm, value.symm⟩

/-- A corresponding saved occurrence can be resumed without looking up its pattern again.
The target record may present the same constraints differently, but the checked annotation
environment, materialized body, and reached world are exact. -/
theorem resumes_corresponding_occurrence
    (env : WorldEnvironment Context World) (p : Policy) (current : World) (scope : Context)
    (input : Input) (mode : Mode) (snapshot : Space) (batch : Batch snapshot input mode)
    {source chosen : EquationWork} {rest : List EquationWork} (saved : (chosen :: rest).Sublist batch.val)
    (agrees : WorkAgrees source chosen) (readout : Frame)
    (sourceRecord : readout.bindings = source.bindings)
    (sourceRead : Entry.Value.UnifyRel p.rebuilding input.frame.environment input.value
      (Entry.Value.ofAtom source.pattern) readout.environment) :
    ∃ cutoff, ∀ budget, cutoff ≤ budget → ∃ plan target,
      HECheckedLookupPort.retry env p current scope input mode snapshot batch (chosen :: rest) saved budget = some plan ∧
      plan.reply = .use chosen rest target ∧ plan.next = current ∧
      target.environment = readout.environment ∧ BindingSourceAgreement readout.bindings target.bindings ∧
      target.read p (Entry.Value.ofAtom chosen.body) = readout.read p (Entry.Value.ofAtom source.body) := by
  have wanted : Entry.Value.UnifyRel p.rebuilding input.frame.environment input.value
      (Entry.Value.ofAtom chosen.pattern) readout.environment := agrees.pattern ▸ sourceRead
  obtain ⟨cutoff, computes⟩ := CheckedAnnotatedUnification.solve_eventually p.rebuilding wanted
  refine ⟨cutoff, fun budget sufficient => ?_⟩
  have exactEnvironment := computes budget sufficient
  let compatible := CheckedAnnotatedUnification.frontier_candidate batch.property (saved.subset List.mem_cons_self)
  have resumed : ∃ frame,
      CheckedAnnotatedUnification.renew p input.frame input.value chosen budget compatible = some frame ∧
      frame.environment = readout.environment ∧ frame.bindings = chosen.bindings := by
    unfold CheckedAnnotatedUnification.renew
    split
    · rename_i absent
      cases exactEnvironment.symm.trans absent
    · rename_i environment computed
      have same : environment = readout.environment := Option.some.inj (computed.symm.trans exactEnvironment)
      subst environment
      exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨frame, computed, exactRead, exactRecord⟩ := resumed
  simp only [HECheckedLookupPort.retry, HECheckedLookupPort.resume]
  split
  · rename_i absent
    cases computed.symm.trans absent
  · rename_i target ready
    have equal := Option.some.inj (ready.symm.trans computed)
    subst target
    exact ⟨_, frame, rfl, rfl, rfl, exactRead,
      by rw [sourceRecord, exactRecord]; exact agrees.bindings,
      by simp only [Frame.read, exactRead, ← agrees.body]⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort
