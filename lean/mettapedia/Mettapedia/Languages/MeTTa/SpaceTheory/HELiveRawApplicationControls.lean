import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# An imported nested HE application through its saved continuation

The outer declaration requests an interpreted expression followed by an
unchanged operand. The nested application has a declaration but no
equation. Its unchanged result is marked at its own expression boundary,
then delivered as the outer call's first operand, without a publication.
The outer equation sees the retained raw binding only at equation entry.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2300000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy IsErrorRel IsEmptyOrErrorRel NonGroundedCallRel)
open Spec.Eval.Completed (WorldEnvironment Policy scopedLookup)
open Spec.Eval.Entry (Value Rel)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (Presents CastReads Request Job ReturnTo)
open HERawCallContinuation (Return Tail Next)
open HERawEquationEntry (Call)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open ScheduledAlternatives (Offer Source SourceStep)
open ExpressionCollection (Region)

private def color : Atom := .symbol "Color"
private def shell : Value := .symbol "wrap"
private def leaf : Value := .symbol "leaf"
private def token : Value := .symbol "token"
private def child : Value := .expression .active [leaf,token]
private def heldChild : Value := .expression .held [leaf,token]
private def key := "saved"
private def saved : Value := .var key
private def bound : Value := .symbol "stored"
private def original : Value := .expression .active [shell,child,saved]
private def accepted : Value := .symbol "accepted"
private def scope : List String := [key]

private def selection (parameters : List Atom) (range : Atom) : SelectedTypePolicy :=
  ⟨.expression (.symbol "->" :: parameters ++ [range]),parameters,range,rfl⟩

private def outer := selection [color,Atom.atomType] Atom.atomType
private def inner := selection [Atom.atomType] color
private def equation : Atom := .expression [.symbol "=", .expression [shell.erase,child.erase,bound.erase], accepted.erase]
private def localSpace : Space := .ofList [equation]
private def importedSpace : Space := .ofList
  [.expression [.symbol ":",shell.erase,outer.functionType], .expression [.symbol ":",leaf.erase,inner.functionType]]

private def snapshot (world : Space) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨world,[7]⟩,fun _ => importedSpace⟩,1⟩

private def env : WorldEnvironment Unit Space where
  view world _ := world
  services := {contextPayload := fun _ => .int 0, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup

private def source := HEImportedPullControls.source
private def limits : HEPullRawCast.Limits := ⟨12,7⟩
private def casts : CastReads Space := ⟨TypeSubst,source,limits,fun world => (snapshot world).read⟩
private def depth := 10
private def visible := snapshot localSpace
private def initial : Session Space Nat := ⟨localSpace,⟨[],0⟩,fun _ => some scope,[]⟩
private def record := Bindings.empty.assign key (.symbol "stored")
private def group : RawBindingScopeExit.Class := ⟨[key],key,some bound⟩
private def classes : RawBindingScopeExit.Frame := [group]
private def rootDemand : ReturnDemand := ⟨original.erase,original,Atom.undefinedType,[]⟩
private def root := written .active shell [child,saved] rootDemand.expected [rootDemand.caller]
private def outerJob : Job := ⟨root,outer⟩
private def rootHead : Return := .typed (.head outerJob)
private def firstRequest : Request := ⟨child,.ofAtom color⟩
private def lastRequest : Request := ⟨saved,.ofAtom Atom.atomType⟩
private def parentWait : Return := .typed (.operand outerJob shell [] firstRequest [lastRequest])
private def parentLast : Return := .typed (.operand outerJob shell [heldChild] lastRequest [])
private def nested := written .active leaf [token] parentWait.demand.2 parentWait.live
private def innerJob : Job := ⟨nested,inner⟩
private def childHead : Return := .typed (.head innerJob)
private def childRequest : Request := ⟨token,.ofAtom Atom.atomType⟩
private def childLast : Return := .typed (.operand innerJob leaf [] childRequest [])
private def site : Site Unit Nat := ⟨0,.head outerJob,(),[],[],none⟩
private def childSite := site.retaining parentWait.scope
private def childScope := scope ++ parentWait.scope

private theorem stored_record : Presents record classes := by
  have reads : RawBindingReadout.ofRecord record = RawBindingScopeExit.graph classes := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) reads⟩
  intro found member
  rcases List.mem_singleton.mp member with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩

private theorem retained_at {names : List String} (keep : key ∈ names) (value : Value) :
    RawBindingScopeExit.Exits classes names.contains ⟨scope,[]⟩ value value classes := by
  have noDeparture (name : String) : RawBindingScopeExit.departing classes names.contains name = false := by
    by_cases same : name = key
    · subst name
      simp [RawBindingScopeExit.departing, keep]
    · have absent : name ∉ RawBindingScopeExit.names classes := by
        simpa [classes,group,RawBindingScopeExit.names] using same
      simp [RawBindingScopeExit.departing, absent]
  have allowed : RawBindingScopeExit.complete classes names.contains ⟨scope,[]⟩ := by
    simp [RawBindingScopeExit.complete, classes, group, scope, RawBindingScopeExit.names, keep]
  have exposed : RawBindingScopeExit.Exposes classes names.contains scope value value := by
    apply (RawBindingScopeExit.exposes_iff ..).mpr
    unfold RawBindingScopeExit.expose
    simp only [noDeparture, Bool.false_eq_true, if_false, Value.substitute_identity]
  have refresh : List.Forall₂ (RawBindingScopeExit.Refreshes []) classes classes := by
    exact .cons ((RawBindingScopeExit.refreshes_iff ..).mpr (by cbv)) .nil
  exact .returnToParent allowed exposed (.nil _) refresh

private abbrev State := Session Space Nat
private abbrev Task := Work Unit Nat
private abbrev Conf := Source State (ExpressionCollection.Job Task Atom Answer) Answer
private def base : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready (fun _ => casts) depth
private abbrev inst : ScheduledAlternatives.Instruction State (ExpressionCollection.Job Task Atom Answer) Answer :=
  machineInstruction env .ready (fun _ => casts) depth
private abbrev Step := SourceStep inst
private abbrev Path := Relation.ReflTransGen Step

private def pending (state : State) (task : Task) : Conf := ⟨state,[.ordinary task],[]⟩
private def delivered (state : State) (answer : Answer) : Conf := ⟨state,[],[answer]⟩
private def enclosed (state : State) (reg : Region Task Atom Answer) : Conf :=
  ⟨state,[.collect reg.original (reg.agenda.map .ordinary) [] reg.completion],[]⟩

private theorem move {before after : State} {task next : Task}
    (event : base task before [.pending next] after) : Step (pending before task) (pending after next) :=
  SourceStep.pop (waiting := []) (past := [])
    (ExpressionCollection.Instruction.ordinary (opening := Opens .ready env.dispatch) (policy := expression) event)

private theorem emit {before after : State} {task : Task} {reply : Answer}
    (event : base task before [.finished reply] after) : Step (pending before task) (delivered after reply) :=
  SourceStep.pop (waiting := []) (past := [])
    (ExpressionCollection.Instruction.ordinary (opening := Opens .ready env.dispatch) (policy := expression) event)

private theorem enter {before after : State} {task : Task} {reg : Region Task Atom Answer}
    (event : Opens .ready env.dispatch before task reg after) : Step (pending before task) (enclosed after reg) :=
  SourceStep.pop (waiting := []) (past := [])
    (ExpressionCollection.Instruction.enter (underlying := base) (policy := expression) event)

private def withNames (before : State) (names : TypeReadSupply.Supply) : State := {before with names}

private def rootPorts := HEPullRawApplicability.ports source limits (applicability root scope record)
private def outerOperators := (run visible.read (rootPorts.operators initial.names record shell.erase)).answer.2
private def outerSelected :=
  withNames initial (run visible.read (rootPorts.beginTypes outerOperators record child.erase color)).answer.2

private def afterHeadRead (target : Return) (scope : List String) (before : State) : State :=
  let request := target.cast scope record
  let ports := HEPullRawCast.ports source limits request
  withNames before (run visible.read (ports.beginTypes before.names record request.original.erase request.expected)).answer.2

private def outerHeadReached := afterHeadRead rootHead scope outerSelected
private def innerPorts := HEPullRawApplicability.ports source limits (applicability nested childScope record)
private def innerSelected :=
  withNames outerHeadReached (run visible.read (innerPorts.operators outerHeadReached.names record leaf.erase)).answer.2
private def innerHeadReached := afterHeadRead childHead childScope innerSelected

private theorem outer_read : HEPullRawApplicability.Reads visible.read source limits
    (applicability root scope record) initial.names [.invoke outer record] outerSelected.names := by
  apply (HEPullRawApplicability.read_exact ..).mpr
  exact ⟨28, by cbv⟩

private theorem inner_read : HEPullRawApplicability.Reads visible.read source limits
    (applicability nested childScope record) outerHeadReached.names [.invoke inner record] innerSelected.names := by
  apply (HEPullRawApplicability.read_exact ..).mpr
  exact ⟨28, by cbv⟩

private theorem outer_head_read : HEPullRawCast.Read visible.read source limits
    (rootHead.cast scope record) outerSelected.names outerHeadReached.names [(shell,record)] := by
  let request := rootHead.cast scope record
  let ports := HEPullRawCast.ports source limits request
  let names := outerHeadReached.names
  let cursor := (run visible.read (ports.beginTypes outerSelected.names record request.original.erase request.expected)).answer.1
    |>.getD (.family [])
  let later := match (run visible.read (ports.pullType names cursor)).answer.1 with
    | .item _ rest => rest
    | _ => .family []
  have opened : ∃ cursor later,
      (run visible.read (ports.beginTypes outerSelected.names record request.original.erase request.expected)).answer =
        (some cursor,names) ∧
      (run visible.read (ports.pullType names cursor)).answer = (.item (.type outer.functionType) later,names) := by
    refine ⟨cursor,later,?_,?_⟩
    · dsimp only [cursor, names, ports, request]
      cbv
    · dsimp only [later, cursor, names, ports, request]
      cbv
  have checked : (HEPullRawComparison.compare record outer.functionType outer.functionType
      limits.orderedDepth limits.sourceDepth).map HEPullRawComparison.Word.records = some [record] := by
    change (HEPullRawComparison.compare record outer.functionType outer.functionType 12 7).map
      HEPullRawComparison.Word.records = _
    have covered : matchTypesCovered outer.functionType outer.functionType record 12 = true := by decide +kernel
    have literal : matchTypes outer.functionType outer.functionType record 12 = [record] := by decide +kernel
    have reached : record ∈ CheckedTypeChoices.search record outer.functionType outer.functionType 7 := by
      have closed : ¬ CheckedTypeComparison.Wild outer.functionType outer.functionType := by decide +kernel
      have atoms : RawMatchingSearch.search 7 (.atoms outer.functionType outer.functionType) = [Bindings.empty] := by cbv
      have merged : RawMatchingSearch.search 7 (.merge record Bindings.empty) = [record] := by cbv
      simp [CheckedTypeChoices.search, closed, atoms, merged]
    have present : ([record].all fun read =>
      decide (read ∈ CheckedTypeChoices.search record outer.functionType outer.functionType 7)) = true := by
      simp [reached]
    have validated : (HEPullRawComparison.validate record outer.functionType outer.functionType 7
        (matchTypes outer.functionType outer.functionType record 12)).isSome = true := by
      rw [literal]
      simp only [HEPullRawComparison.validate, dif_pos present, Option.isSome_some]
    cases ready : HEPullRawComparison.validate record outer.functionType outer.functionType 7
        (matchTypes outer.functionType outer.functionType record 12) with
    | none => simp [ready] at validated
    | some proof =>
      simp [HEPullRawComparison.compare, covered, ready, literal]
  obtain ⟨word,complete,same⟩ := Option.map_eq_some_iff.mp checked
  have compared := (HEPullRawCast.comparison_exact visible.read source limits request outer.functionType names names
    [record]).mpr ⟨rfl,word,complete,same⟩
  obtain ⟨cursor,later,began,item⟩ := opened
  exact ⟨.selected (.matched outer.functionType record []), ⟨cursor,names,began,.selects item compared⟩,rfl⟩

private theorem inner_head_read : HEPullRawCast.Read visible.read source limits
    (childHead.cast childScope record) innerSelected.names innerHeadReached.names [(leaf,record)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨24,.selected (.matched inner.functionType record []), by cbv, rfl⟩

private theorem head_mode (name : String) (notEmpty : name ≠ "Empty") (signature : SelectedTypePolicy) :
    Rel Policy.ready.reentry .active (.symbol name) signature.functionType .cast := by
  refine .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, notEmpty]) (.symbol name) ?_ (.inl ⟨name,rfl⟩) ?_
  · rw [signature.isFunction]
    simp [Atom.atomType, Atom.symbolType, Atom.variableType]
  · intro empty
    cases empty

private theorem expression_mode (name : String) (notError : name ≠ "Error") (arguments : List Atom)
    (expected : Atom) (notHeld : expected ≠ Atom.atomType ∧ expected ≠ Atom.expressionType) :
    Rel Policy.ready.reentry .active (.expression (.symbol name :: arguments)) expected .interpret := by
  apply Rel.expression (head := .symbol name) (tail := arguments) _ _ (.inr rfl)
  · simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, notError]
  · rintro (atom | expr | varKind)
    · exact notHeld.1 atom
    · exact notHeld.2 expr
    · exact (by decide : Atom.expressionType ≠ Atom.variableType) varKind

private theorem prepare_head (here : Site Unit Nat) (job : Job) (before : State) (outerNames : List String)
    (chosenNames castNames : TypeReadSupply.Supply) (first : Request) (rest : List Request)
    (live : here.visible before = some outerNames) (retained : key ∈ outerNames)
    (lookup : HEPullRawApplicability.Reads (casts.snapshot before.ambient) casts.source casts.bounds
      (applicability job.site outerNames record) before.names [.invoke job.signature record] chosenNames)
    (cast : HEPullRawCast.Read (casts.snapshot before.ambient) casts.source casts.bounds
      ((Return.typed (.head job)).cast outerNames record) chosenNames castNames [(job.site.operator,record)])
    (made : Rel Policy.ready.reentry job.site.operator.status job.site.operator.erase job.signature.functionType .cast)
    (clean : (Return.typed (.head job)).stops job.site.operator = false)
    (parameters : HERawTypedPreparation.requests job = first :: rest) :
    Path (pending before (.select here job.site classes))
      (pending (withNames before castNames) (.evaluate here (.typed (.operand job job.site.operator [] first rest)) classes)) := by
  let chosen := withNames before chosenNames
  let ready := withNames before castNames
  let head := job.site.operator
  let target := Return.typed (.head job)
  let tail := Tail.arguments job head [] (first :: rest)
  have locateChosen : here.visible chosen = some outerNames := live
  have locateReady : here.visible ready = some outerNames := live
  have one : Step (pending before (.select here job.site classes))
      (pending chosen (.offer here job.site classes (.invoke job.signature record))) :=
    move (Instruction.select (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth)
      (site := here) (written := job.site) (frame := classes) (before := before)
      (word := [.invoke job.signature record]) (reached := chosenNames) live stored_record lookup)
  have two : Step (pending chosen (.offer here job.site classes (.invoke job.signature record)))
      (pending chosen (.evaluate here target classes)) := move (Instruction.functionOffer stored_record)
  have three : Step (pending chosen (.evaluate here target classes))
      (pending ready (.castArgument here target (head,record))) :=
    move (Instruction.castArgument (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth)
      (site := here) (target := target) (frame := classes) (before := chosen)
      (word := [(head,record)]) (reached := castNames) made locateChosen stored_record cast)
  have four : Step (pending ready (.castArgument here target (head,record)))
      (pending ready (.rejoin here target head classes)) := move (Instruction.castArrived stored_record)
  have goTail : target.proceed head classes = .arguments tail := by
    have allowed : target.stops head = false := clean
    simp only [Return.proceed, allowed, Bool.false_eq_true, ↓reduceIte]
    change (match HERawTypedPreparation.requests job with
      | [] => Next.invoke (.assemble job head [] classes)
      | first :: rest => .arguments (.arguments job head [] (first :: rest))) = _
    rw [parameters]
  have five : Step (pending ready (.rejoin here target head classes)) (pending ready (.exposeTail here tail classes)) := by
    have event := Instruction.rejoin (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (target := target) locateReady (retained_at (List.mem_append_left _ retained) head)
    rw [goTail] at event
    exact move event
  have six : Step (pending ready (.exposeTail here tail classes))
      (pending ready (.evaluate here (.typed (.operand job head [] first rest)) classes)) :=
    move (Instruction.openTail locateReady (retained_at (List.mem_append_left _ retained) tail.packet)
      (HERawCallContinuation.open_unchanged_pending job head [] first rest))
  exact (((((Relation.ReflTransGen.single one).tail two).tail three).tail four).tail five).tail six

private theorem through_outer_head :
    Path (pending initial (.select site root classes)) (pending outerHeadReached (.evaluate site parentWait classes)) :=
  prepare_head site outerJob initial scope outerSelected.names outerHeadReached.names firstRequest [lastRequest]
    rfl List.mem_cons_self outer_read outer_head_read
    (by simpa only [outerJob,root,written,shell,Value.status,Value.erase] using head_mode "wrap" (by decide) outer)
    (by cbv) rfl

private theorem child_visible (state : State) (scopeRead : state.parentScope site.parent = some scope) :
    childSite.visible state = some childScope := by
  rw [childSite, HELiveRawReturns.Site.retaining_reads_live_parent, show site.visible state = some scope from scopeRead]
  rfl

private theorem through_inner_head :
    Path (pending outerHeadReached (.select childSite nested classes)) (pending innerHeadReached (.evaluate childSite childLast classes)) :=
  prepare_head childSite innerJob outerHeadReached childScope innerSelected.names innerHeadReached.names childRequest []
    (child_visible outerHeadReached rfl) (List.mem_append_left _ List.mem_cons_self) inner_read inner_head_read
    (by simpa only [innerJob,nested,written,leaf,Value.status,Value.erase] using head_mode "leaf" (by decide) inner)
    (by cbv) rfl

private def rootRegion : Region Task Atom Answer := ⟨original.erase,[.select site root classes],.selected none⟩
private def childRegion : Region Task Atom Answer :=
  ⟨child.erase,[.select childSite nested classes],.selected (some (.collectedArgument site parentWait))⟩

private theorem opens_root : Step (pending initial (.entry site rootDemand original classes)) (enclosed initial rootRegion) := by
  apply enter
  refine Opens.range (head := shell) (arguments := [child,saved]) ?_
  simpa only [EntryOrigin.Allows,rootDemand,shell,Value.erase,List.map_cons,List.map_nil] using
    expression_mode "wrap" (by decide) [child.erase,saved.erase] Atom.undefinedType (by decide)

private theorem opens_operand :
    Step (pending outerHeadReached (.evaluate site parentWait classes)) (enclosed outerHeadReached childRegion) := by
  apply enter
  refine Opens.argument (site := site) (before := outerHeadReached) (frame := classes) (target := parentWait)
    (status := .active) (head := leaf) (arguments := [token]) rfl ?_
  simpa only [parentWait, Return.demand, firstRequest, Request.ordinary, Value.erase, leaf, List.map_cons, List.map_nil,
    Value.erase_ofAtom] using expression_mode "leaf" (by decide) [token.erase] color (by decide)

private def leafCall : Call :=
  let call := Call.assemble innerJob leaf [token] classes
  {call with scope := childScope ++ call.scope}

private def leafOut := (HERawEquationEntry.prepare leafCall record localSpace innerHeadReached.names).2
private def leafFinished := withNames innerHeadReached leafOut
private def rawChild : Answer := .raw (child,classes)
private def markedChild : Answer := .raw (heldChild,classes)

private theorem leaf_query :
    HERawEquationEntry.Enter leafCall localSpace innerHeadReached.names depth (.unchanged (child,classes)) leafOut := by
  change HERawEquationEntry.Enter leafCall localSpace innerHeadReached.names depth
    (HERawEquationEntry.afterQuery leafCall []) leafOut
  refine HERawEquationEntry.Enter.opened (call := leafCall) (incoming := record) stored_record ?_
  cbv

private theorem token_kept : Rel Policy.ready.reentry token.status token.erase Atom.atomType .deliver := by
  simp only [token, Value.status, Value.erase]
  exact .pass (atom := .symbol "token") (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
    (.symbol "token") (.inl rfl)

private theorem child_path :
    Path (pending outerHeadReached (.select childSite nested classes)) (delivered leafFinished rawChild) := by
  have stay : key ∈ childScope := List.mem_append_left _ List.mem_cons_self
  have kept : Step (pending innerHeadReached (.evaluate childSite childLast classes))
      (pending innerHeadReached (.rejoin childSite childLast token classes)) := by
    apply move
    refine Instruction.keepArgument (target := childLast) ?_
    simpa only [childLast, Return.demand, childRequest, Request.ordinary, Value.erase_ofAtom] using token_kept
  have assembled : Step (pending innerHeadReached (.rejoin childSite childLast token classes))
      (pending innerHeadReached (.invoke childSite leafCall)) := by
    have event := Instruction.rejoin (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (target := childLast) (child_visible innerHeadReached rfl) (retained_at (List.mem_append_left _ stay) token)
    have next : afterArgument childSite childScope classes (childLast.proceed token classes) = .invoke childSite leafCall := by
      cbv
    rw [next] at event
    exact move event
  have invocation : Step (pending innerHeadReached (.invoke childSite leafCall))
      (pending leafFinished (.returnValue childSite child classes)) := by
    have input : leafCall.input.erase = child.erase := by cbv
    apply move
    refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth) (site := childSite)
      (call := leafCall) (before := innerHeadReached) (receiver := .typed) (targetSpace := .current)
      (decision := .unchanged (child,classes)) ?_ ?_ ?_ leaf_query
    · simp [Receiver.mayInvoke, leafCall, Call.assemble, leaf, Value.erase, IsErrorRel]
    · rw [input]
      simp [child, leaf, token, Value.erase, NonGroundedCallRel, Spec.Eval.Minimal.HostCall, env,
        Spec.Eval.Minimal.embeddedInstruction]
    · rw [input]
      cbv
  have finished : Step (pending leafFinished (.returnValue childSite child classes)) (delivered leafFinished rawChild) :=
    emit (Instruction.returnValue (child_visible leafFinished rfl) (retained_at stay child))
  exact (((through_inner_head.tail kept).tail assembled).tail invocation).tail finished

/-- The child finishes in the reached session but its held result goes to
the saved outer argument; it is not an answer of that outer expression. -/
theorem nested_operand_resumes_without_publishing :
    Path (pending outerHeadReached (.evaluate site parentWait classes))
      (pending leafFinished (.collectedArgument site parentWait markedChild)) := by
  have kept : ([rawChild].filter expression.keep) = [rawChild] := by cbv
  have marked : expression.mark child.erase rawChild = markedChild := by cbv
  have success : SuccessPriorityRel expression.isError ([rawChild].filter expression.keep) [rawChild] := by
    have selected : ([rawChild].filter fun item => !expression.isError item) = [rawChild] := by cbv
    have priority := SuccessPriorityRel.successes (isError := expression.isError) (raw := [rawChild])
      ⟨rawChild,List.mem_cons_self,by cbv⟩
    rw [selected] at priority
    rwa [kept]
  exact (Relation.ReflTransGen.single opens_operand).trans
    (by simpa only [pending, enclosed, childRegion, ExpressionCollection.enclose, List.map_cons, List.map_nil,
      List.nil_append, marked] using (ExpressionCollection.completed_nested_expression [] child.erase []
        (.collectedArgument site parentWait) child_path success))

private def outerTail : Tail := .arguments outerJob shell [heldChild] [lastRequest]
private def parentCall : Call :=
  let call := Call.assemble outerJob shell [heldChild,saved] classes
  {call with scope := scope ++ call.scope}
private def cleaned : Value := .expression .active [shell,heldChild,bound]

theorem equation_read_preserves_the_held_child_and_resolves_the_saved_operand :
    parentCall.input = cleaned := by cbv

private theorem reach_equation :
    Path (pending leafFinished (.collectedArgument site parentWait markedChild))
      (pending leafFinished (.invoke site parentCall)) := by
  have retained : key ∈ scope := List.mem_cons_self
  have returned : Step (pending leafFinished (.collectedArgument site parentWait markedChild))
      (pending leafFinished (.rejoin site parentWait heldChild classes)) :=
    move Instruction.childrenArrived
  have resumed : Step (pending leafFinished (.rejoin site parentWait heldChild classes))
      (pending leafFinished (.exposeTail site outerTail classes)) := by
    have event := Instruction.rejoin (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (target := parentWait) (by rfl : site.visible leafFinished = some scope)
      (retained_at (List.mem_append_left _ retained) heldChild)
    have next : afterArgument site scope classes (parentWait.proceed heldChild classes) = .exposeTail site outerTail classes := by
      cbv
    rw [next] at event
    exact move event
  have tail : Step (pending leafFinished (.exposeTail site outerTail classes))
      (pending leafFinished (.evaluate site parentLast classes)) :=
    move (Instruction.openTail rfl (retained_at (List.mem_append_left _ retained) outerTail.packet)
      (HERawCallContinuation.open_unchanged_pending outerJob shell [heldChild] lastRequest []))
  have argument : Step (pending leafFinished (.evaluate site parentLast classes))
      (pending leafFinished (.rejoin site parentLast saved classes)) := by
    apply move
    refine Instruction.keepArgument (target := parentLast) ?_
    simp only [parentLast, Return.demand, lastRequest, Request.ordinary, Value.erase_ofAtom, saved, Value.status, Value.erase]
    exact .pass (atom := .var key) (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.variable key) (.inl rfl)
  have assembled : Step (pending leafFinished (.rejoin site parentLast saved classes))
      (pending leafFinished (.invoke site parentCall)) := by
    have event := Instruction.rejoin (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (target := parentLast) (by rfl : site.visible leafFinished = some scope)
      (retained_at (List.mem_append_left _ retained) saved)
    have next : afterArgument site scope classes (parentLast.proceed saved classes) = .invoke site parentCall := by
      cbv
    rw [next] at event
    exact move event
  exact ((((Relation.ReflTransGen.single returned).tail resumed).tail tail).tail argument).tail assembled

private def outerInput := HERawEquationEntry.inputData parentCall cleaned.erase record localSpace leafFinished.names
private def resultName := "query-result#10"
private def rawMatch := Bindings.empty.assign resultName (.symbol "accepted")
private def hitRecord := rawMatch.assign key (.symbol "stored")
private def hit : HERawEquationEntry.Match := ⟨0,accepted.erase,hitRecord⟩
private def offeredClasses : RawBindingScopeExit.Frame := ⟨[resultName],resultName,some accepted⟩ :: classes
private def done := withNames leafFinished outerInput.names
private def resultDemand := ReturnDemand.ofCall parentCall Atom.atomType
private def report : Answer := .raw (accepted,classes)

private def query : Atom := .expression [.symbol "=",cleaned.erase,.var resultName]
private def oneEquation := HERawEquationEntry.queryRows query resultName record [(equation,0)]

private theorem query_has_one_match : evalMatch depth (.atoms query equation) = [rawMatch] := by cbv
private theorem query_match_covered : matchCovered depth (.atoms query equation) = true := by cbv
private theorem query_merges_the_caller : evalMatch depth (.merge rawMatch record) = [hitRecord] := by cbv
private theorem query_merge_covered : matchCovered depth (.merge rawMatch record) = true := by cbv
private theorem query_result : HERawEquationEntry.finish resultName 0 hitRecord = some hit := by
  have found : HERawEquationEntry.resolveOutput hitRecord resultName = some accepted.erase := by
    unfold HERawEquationEntry.resolveOutput
    rw [RawBindingReadout.resolve_unfold]
    cbv
  have acyclic : hitRecord.hasLoop = false := by cbv
  simp [HERawEquationEntry.finish, found, acyclic, hit]

private theorem outer_query :
    HERawEquationEntry.Enter parentCall localSpace leafFinished.names depth (.bodies Atom.atomType [hit]) done.names := by
  change HERawEquationEntry.Enter parentCall localSpace leafFinished.names depth
    (HERawEquationEntry.afterQuery parentCall [hit]) done.names
  refine HERawEquationEntry.Enter.opened (incoming := record) stored_record ?_
  have queryInput : outerInput.query = query := by cbv
  have output : outerInput.output = resultName := by cbv
  have rows : outerInput.rows = [(equation,0)] := by cbv
  have prepared : (HERawEquationEntry.prepare parentCall record localSpace leafFinished.names).1 = oneEquation := by
    rw [HERawEquationEntry.prepare,equation_read_preserves_the_held_child_and_resolves_the_saved_operand]
    change HERawEquationEntry.queryRows outerInput.query outerInput.output record outerInput.rows = _
    rw [queryInput, output, rows]
    rfl
  have covered : MatchDepth.queryCovered depth oneEquation = true := by
    simp [oneEquation, HERawEquationEntry.queryRows, MatchDepth.queryCovered, flatTraverse, run_map,
      run_bind, run, query_has_one_match, query_merges_the_caller, query_match_covered, query_merge_covered]
  have ran : (run (evalMatch depth) oneEquation).answer = [hit] := by
    simp [oneEquation, HERawEquationEntry.queryRows, flatTraverse, run_map, run_bind, run,
      query_has_one_match, query_merges_the_caller, query_result]
  have full := HERawEquationEntry.preparedCapture (call := parentCall) prepared covered ran
  have reached : (HERawEquationEntry.prepare parentCall record localSpace leafFinished.names).2 = done.names := by
    rw [HERawEquationEntry.prepare, equation_read_preserves_the_held_child_and_resolves_the_saved_operand]
    rfl
  rwa [reached] at full

private theorem hit_record : Presents hitRecord offeredClasses := by
  have same : RawBindingReadout.ofRecord hitRecord = RawBindingScopeExit.graph offeredClasses := by cbv
  refine ⟨?_,?_,fun name => congrArg (List.lookup name) same⟩
  · change [resultName,key].Nodup
    decide +kernel
  intro found occurs
  simp only [offeredClasses, classes, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl <;> refine ⟨List.mem_cons_self,?_⟩ <;> (cbv; exact List.Perm.refl _)

private theorem the_outer_equation_returns :
    Path (pending leafFinished (.invoke site parentCall)) (delivered done report) := by
  have invoked : Step (pending leafFinished (.invoke site parentCall)) (pending done (.equationResult site resultDemand hit)) := by
    have input := equation_read_preserves_the_held_child_and_resolves_the_saved_operand
    apply move
    refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth) (site := site)
      (call := parentCall) (before := leafFinished) (receiver := .typed) (targetSpace := .current)
      (decision := .bodies Atom.atomType [hit]) ?_ ?_ ?_ outer_query
    · simp [Receiver.mayInvoke, parentCall, Call.assemble, shell, Value.erase, IsErrorRel]
    · rw [input]
      simp [cleaned, shell, Value.erase, NonGroundedCallRel, env, Spec.Eval.Minimal.HostCall,
        Spec.Eval.Minimal.embeddedInstruction]
    · rw [input]
      cbv
  have body : Step (pending done (.equationResult site resultDemand hit))
      (pending done (.produced site .typed resultDemand .emitted accepted offeredClasses)) := by
    have event := Instruction.equationResult (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (demand := resultDemand) (before := done) (work := hit) (receiver := .typed) hit_record
    rw [show Value.ofAtom hit.result = accepted from by cbv] at event
    exact move event
  have plain : Step (pending done (.produced site .typed resultDemand .emitted accepted offeredClasses))
      (pending done (.returned site resultDemand accepted offeredClasses)) :=
    move (Instruction.emittedValue (by simp [functionHead,accepted,Value.erase]))
  have cleanedBindings : RawBindingScopeExit.Exits offeredClasses scope.contains
      ⟨[resultName,key],[⟨resultName,[]⟩]⟩ accepted accepted classes :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have returned : Step (pending done (.returned site resultDemand accepted offeredClasses))
      (pending done (.entry site resultDemand accepted classes)) := by
    have event := Instruction.projectReturn (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (demand := resultDemand) (before := done) rfl cleanedBindings
    have next : afterReturn site resultDemand accepted classes = [.pending (.entry site resultDemand accepted classes)] := by
      cbv
    rw [next] at event
    exact move event
  have acceptedReturned : Step (pending done (.entry site resultDemand accepted classes)) (delivered done report) :=
    emit (Instruction.deliver (by
      simp only [accepted, Value.status, Value.erase, resultDemand, ReturnDemand.ofCall]
      exact .pass (atom := .symbol "accepted")
        (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "accepted") (.inl rfl)))
  exact ((((Relation.ReflTransGen.single invoked).tail body).tail plain).tail returned).tail acceptedReturned

private theorem all_children :
    Path (pending initial (.select site root classes)) (delivered done report) :=
  (through_outer_head.trans nested_operand_resumes_without_publishing).trans (reach_equation.trans the_outer_equation_returns)

theorem the_imported_nested_call_reports_only_the_outer_result :
    Path (pending initial (.entry site rootDemand original classes)) (delivered done report) := by
  have success : SuccessPriorityRel expression.isError ([report].filter expression.keep) [report] := by
    have kept : ([report].filter expression.keep) = [report] := by cbv
    have selected : ([report].filter fun item => !expression.isError item) = [report] := by cbv
    have priority := SuccessPriorityRel.successes (isError := expression.isError) (raw := [report])
      ⟨report,List.mem_cons_self,by cbv⟩
    rw [selected] at priority
    rwa [kept]
  have marked : expression.mark original.erase report = report := by cbv
  exact (Relation.ReflTransGen.single opens_root).trans
    (by simpa only [pending, delivered, enclosed, rootRegion, ExpressionCollection.enclose, List.map_cons, List.map_nil,
      List.nil_append, List.reverse_singleton, marked] using
      (ExpressionCollection.completed_expression [] original.erase [] all_children success))

private abbrev scheduled := ScheduledAlternatives.machine Unit inst

theorem the_nested_call_fires_with_its_reached_raw_binding :
    ∃ (first last : Fired scheduled) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial (.entry site rootDemand original classes))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (delivered done report)) ∧
      observePath (publication scheduled) path = [.raw (accepted,classes)] :=
  ScheduledAlternatives.source_run_fires Unit the_imported_nested_call_reports_only_the_outer_result

theorem the_interpreted_operand_cannot_pass_as_written :
    ¬ base (.evaluate site parentWait classes) outerHeadReached
        [.pending (.rejoin site parentWait child classes)] outerHeadReached := by
  apply interpreted_argument_cannot_use_a_direct_offer (policy := Policy.ready)
  simpa only [parentWait, Return.demand, firstRequest, Request.ordinary, child, Value.status, Value.erase, leaf,
    List.map_cons, List.map_nil, Value.erase_ofAtom] using
    expression_mode "leaf" (by decide) [token.erase] color (by decide)

#print axioms nested_operand_resumes_without_publishing
#print axioms equation_read_preserves_the_held_child_and_resolves_the_saved_operand
#print axioms the_imported_nested_call_reports_only_the_outer_result
#print axioms the_nested_call_fires_with_its_reached_raw_binding
#print axioms the_interpreted_operand_cannot_pass_as_written

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls
