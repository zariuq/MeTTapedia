module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# An imported nested HE application through its saved continuation

The outer declaration requests an interpreted expression followed by an
unchanged operand. The nested application has a declaration but no
equation. Its unchanged result is marked at its own expression boundary,
then delivered as the outer call's first operand, without a publication.
The outer equation sees the retained raw binding only at equation entry.
-/

@[expose] public section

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

protected def color : Atom := .symbol "Color"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (color)
protected def shell : Value := .symbol "wrap"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (shell)
protected def leaf : Value := .symbol "leaf"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (leaf)
protected def token : Value := .symbol "token"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (token)
protected def child : Value := .expression .active [leaf,token]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (child)
protected def heldChild : Value := .expression .held [leaf,token]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (heldChild)
protected def key := "saved"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (key)
protected def saved : Value := .var key
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (saved)
protected def bound : Value := .symbol "stored"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (bound)
protected def original : Value := .expression .active [shell,child,saved]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (original)
protected def accepted : Value := .symbol "accepted"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (accepted)
protected def scope : List String := [key]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (scope)

protected def selection (parameters : List Atom) (range : Atom) : SelectedTypePolicy :=
  ⟨.expression (.symbol "->" :: parameters ++ [range]),parameters,range,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (selection)

protected def outer := selection [color,Atom.atomType] Atom.atomType
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outer)
protected def inner := selection [Atom.atomType] color
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (inner)
protected def equation : Atom := .expression [.symbol "=", .expression [shell.erase,child.erase,bound.erase], accepted.erase]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (equation)
protected def localSpace : Space := .ofList [equation]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (localSpace)
protected def importedSpace : Space := .ofList
  [.expression [.symbol ":",shell.erase,outer.functionType], .expression [.symbol ":",leaf.erase,inner.functionType]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (importedSpace)

protected def snapshot (world : Space) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨world,[7]⟩,fun _ => importedSpace⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (snapshot)

protected def env : Environment Unit Space where
  view world _ := world
  services := {contextPayload := fun _ => .int 0, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations _ _ := OrderedSpaceReads.moduleReader (HELiveRawEquationFixtures.authored [equation])
    [HELiveRawEquationFixtures.authored importedSpace.atoms]
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (env)

protected def source := HEImportedPullControls.source
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (source)
protected def limits : HEPullRawCast.Limits := ⟨12,7⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (limits)
protected def casts : CastReads Space := ⟨TypeSubst,source,limits,fun world => (snapshot world).read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (casts)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (depth)
protected def visible := snapshot localSpace
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (visible)
protected def initial : Session Space Nat := { ambient := localSpace, names := ⟨[],0⟩, parentScope := fun _ => some scope }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (initial)
protected def record := Bindings.empty.assign key (.symbol "stored")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (record)
protected def group : RawBindingScopeExit.Class := ⟨[key],key,some bound⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (group)
protected def classes : RawBindingScopeExit.Frame := [group]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (classes)
protected def rootDemand : ReturnDemand := ⟨original.erase,original,Atom.undefinedType,[],none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (rootDemand)
protected def root := written .active shell [child,saved] rootDemand.expected [rootDemand.caller]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (root)
protected def outerJob : Job := ⟨root,outer⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerJob)
protected def rootHead : Return := .typed (.head outerJob)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (rootHead)
protected def firstRequest : Request := ⟨child,.ofAtom color⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (firstRequest)
protected def lastRequest : Request := ⟨saved,.ofAtom Atom.atomType⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (lastRequest)
protected def parentWait : Return := .typed (.operand outerJob shell [] firstRequest [lastRequest])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (parentWait)
private def parentLast : Return := .typed (.operand outerJob shell [heldChild] lastRequest [])
protected def nested := written .active leaf [token] parentWait.demand.2 parentWait.live
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (nested)
protected def innerJob : Job := ⟨nested,inner⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (innerJob)
protected def childHead : Return := .typed (.head innerJob)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (childHead)
private def childRequest : Request := ⟨token,.ofAtom Atom.atomType⟩
private def childLast : Return := .typed (.operand innerJob leaf [] childRequest [])
protected def site : Site Unit Nat := ⟨0,.head outerJob,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (site)
protected def childSite := site.retaining parentWait.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (childSite)
protected def childScope := scope ++ parentWait.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (childScope)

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
    simp only [noDeparture, Bool.false_eq_true, ite_false, Value.substitute_identity]
  have refresh : List.Forall₂ (RawBindingScopeExit.Refreshes []) classes classes := by
    exact .cons ((RawBindingScopeExit.refreshes_iff ..).mpr (by cbv)) .nil
  exact .returnToParent allowed exposed (.nil _) refresh

protected abbrev State := Session Space Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (State)
protected abbrev Task := Work Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (Task)
protected abbrev Conf := Source State (ExpressionCollection.Job Task Atom Answer) Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (Conf)
protected def base : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready (fun _ => casts) depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (base)
protected abbrev inst : ScheduledAlternatives.Instruction State (ExpressionCollection.Job Task Atom Answer) Answer :=
  machineInstruction env .ready (fun _ => casts) depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (inst)
protected abbrev Step := SourceStep inst
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (Step)
protected abbrev Path := Relation.ReflTransGen Step

protected def pending (state : State) (task : Task) : Conf := ⟨state,[.ordinary task],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (pending)
protected def delivered (state : State) (answer : Answer) : Conf := ⟨state,[],[answer]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (delivered)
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

protected def withNames (before : State) (names : TypeReadSupply.Supply) : State := {before with names}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (withNames)

protected def rootPorts := HEPullRawApplicability.ports source limits (applicability root scope record)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (rootPorts)
protected def outerOperators := (run visible.read (rootPorts.operators initial.names record shell.erase)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerOperators)
protected def outerSelected :=
  withNames initial (run visible.read (rootPorts.beginTypes outerOperators record child.erase color)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerSelected)

protected def afterHeadRead (target : Return) (scope : List String) (before : State) : State :=
  let request := target.cast scope record
  let ports := HEPullRawCast.ports source limits request
  withNames before (run visible.read (ports.beginTypes before.names record request.original.erase request.expected)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (afterHeadRead)

protected def outerHeadReached := afterHeadRead rootHead scope outerSelected
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerHeadReached)
protected def innerPorts := HEPullRawApplicability.ports source limits (applicability nested childScope record)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (innerPorts)
protected def innerSelected :=
  withNames outerHeadReached (run visible.read (innerPorts.operators outerHeadReached.names record leaf.erase)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (innerSelected)
protected def innerHeadReached := afterHeadRead childHead childScope innerSelected
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (innerHeadReached)

private theorem outer_read : HEPullRawApplicability.Reads visible.read source limits
    (applicability root scope record) initial.names [.invoke outer record] outerSelected.names := by
  apply (HEPullRawApplicability.read_exact ..).mpr
  exact ⟨28, by cbv⟩

private theorem inner_read : HEPullRawApplicability.Reads visible.read source limits
    (applicability nested childScope record) outerHeadReached.names [.invoke inner record] innerSelected.names := by
  apply (HEPullRawApplicability.read_exact ..).mpr
  exact ⟨28, by cbv⟩

private theorem head_cast_read (reqScope : List String) (live : List Atom)
    (head : Value) (signature : SelectedTypePolicy) (beforeNames afterNames : TypeReadSupply.Supply)
    (opened : ∃ cursor later,
      (run visible.read ((HEPullRawCast.ports source limits
        ⟨reqScope, live, head, signature.functionType, record⟩).beginTypes
          beforeNames record head.erase signature.functionType)).answer =
        (some cursor, afterNames) ∧
      (run visible.read ((HEPullRawCast.ports source limits
        ⟨reqScope, live, head, signature.functionType, record⟩).pullType
          afterNames cursor)).answer =
        (.item (.type signature.functionType) later, afterNames))
    (covered : matchTypesCovered signature.functionType signature.functionType record 12 = true)
    (literal : matchTypes signature.functionType signature.functionType record 12 = [record])
    (closed : ¬ CheckedTypeComparison.Wild signature.functionType signature.functionType)
    (atoms : RawMatchingSearch.search 7 (.atoms signature.functionType signature.functionType) = [Bindings.empty]) :
    HEPullRawCast.Read visible.read source limits
      ⟨reqScope, live, head, signature.functionType, record⟩ beforeNames afterNames [(head,record)] := by
  let request : HEPullRawCast.Request := ⟨reqScope, live, head, signature.functionType, record⟩
  have checked : (HEPullRawComparison.compare record signature.functionType signature.functionType
      limits.orderedDepth limits.sourceDepth).map HEPullRawComparison.Word.records = some [record] := by
    change (HEPullRawComparison.compare record signature.functionType signature.functionType 12 7).map
      HEPullRawComparison.Word.records = _
    have merged : RawMatchingSearch.search 7 (.merge record Bindings.empty) = [record] := by cbv
    have reached : record ∈ CheckedTypeChoices.search record signature.functionType signature.functionType 7 := by
      simp [CheckedTypeChoices.search, closed, atoms, merged]
    have present : ([record].all fun read =>
      decide (read ∈ CheckedTypeChoices.search record signature.functionType signature.functionType 7)) = true := by
      simp [reached]
    have validated : (HEPullRawComparison.validate record signature.functionType signature.functionType 7
        (matchTypes signature.functionType signature.functionType record 12)).isSome = true := by
      rw [literal]
      simp only [HEPullRawComparison.validate, dite_eq_left present, Option.isSome_some]
    cases ready : HEPullRawComparison.validate record signature.functionType signature.functionType 7
        (matchTypes signature.functionType signature.functionType record 12) with
    | none => simp [ready] at validated
    | some proof =>
      simp [HEPullRawComparison.compare, covered, ready, literal]
  obtain ⟨word,complete,same⟩ := Option.map_eq_some_iff.mp checked
  have compared := (HEPullRawCast.comparison_exact visible.read source limits request signature.functionType
    afterNames afterNames [record]).mpr ⟨rfl,word,complete,same⟩
  obtain ⟨cursor,later,began,item⟩ := opened
  exact ⟨.selected (.matched signature.functionType record []),
    ⟨cursor,afterNames,began,.selects item compared⟩,rfl⟩

private theorem outer_head_read : HEPullRawCast.Read visible.read source limits
    (rootHead.cast scope record) outerSelected.names outerHeadReached.names [(shell,record)] := by
  let request := rootHead.cast scope record
  let ports := HEPullRawCast.ports source limits request
  let names := outerHeadReached.names
  let cursor := (run visible.read (ports.beginTypes outerSelected.names record shell.erase outer.functionType)).answer.1
    |>.getD (.family [])
  let later := match (run visible.read (ports.pullType names cursor)).answer.1 with
    | .item _ rest => rest
    | _ => .family []
  exact head_cast_read request.scope request.live shell outer outerSelected.names outerHeadReached.names
    ⟨cursor, later, by dsimp only [cursor, names, ports, request]; cbv,
      by dsimp only [later, cursor, names, ports, request]; cbv⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by cbv)

private theorem inner_head_read : HEPullRawCast.Read visible.read source limits
    (childHead.cast childScope record) innerSelected.names innerHeadReached.names [(leaf,record)] := by
  let request := childHead.cast childScope record
  let ports := HEPullRawCast.ports source limits request
  let names := innerHeadReached.names
  let cursor := (run visible.read (ports.beginTypes innerSelected.names record leaf.erase inner.functionType)).answer.1
    |>.getD (.family [])
  let later := match (run visible.read (ports.pullType names cursor)).answer.1 with
    | .item _ rest => rest
    | _ => .family []
  exact head_cast_read request.scope request.live leaf inner innerSelected.names innerHeadReached.names
    ⟨cursor, later, by dsimp only [cursor, names, ports, request]; cbv,
      by dsimp only [later, cursor, names, ports, request]; cbv⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by cbv)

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
    HELiveRawApplicationControls.Path (pending before (.select here job.site classes))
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
    HELiveRawApplicationControls.Path (pending initial (.select site root classes)) (pending outerHeadReached (.evaluate site parentWait classes)) :=
  prepare_head site outerJob initial scope outerSelected.names outerHeadReached.names firstRequest [lastRequest]
    rfl List.mem_cons_self outer_read outer_head_read
    (by simpa only [outerJob,root,written,shell,Value.status,Value.erase] using head_mode "wrap" (by decide) outer)
    (by cbv) rfl

private theorem child_visible (state : State) (scopeRead : state.parentScope site.parent = some scope) :
    childSite.visible state = some childScope := by
  rw [childSite, HELiveRawReturns.Site.retaining_extends_visibility, show site.visible state = some scope from scopeRead]
  rfl

private theorem through_inner_head :
    HELiveRawApplicationControls.Path (pending outerHeadReached (.select childSite nested classes)) (pending innerHeadReached (.evaluate childSite childLast classes)) :=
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

protected def leafCall : Call :=
  let call := Call.assemble innerJob leaf [token] classes
  {call with scope := childScope ++ call.scope}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (leafCall)

protected def afterBoth (target : OrderedSpaceReads.QueryTarget) : TypeReadSupply.Supply :=
  TypeReadSupply.remember (TypeReadSupply.remember target.supply [target.term.erase]) [target.term.erase]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (afterBoth)

protected def leafEntered := enterTypedEvalc env childSite () innerHeadReached childScope leafCall
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (leafEntered)
private def leafRange := prepareTypedRange (.int 0) env.rangeReturnToken innerHeadReached.names childScope leafCall
private def leafCursor := leafRange.cursor leafCall (.int 0) innerHeadReached.sharedScopes.length
private def leafDemand := ReturnDemand.ofCall leafCall color
private def sentinel := Value.ofAtom Atom.notReducible
protected def leafTarget := HERawSpaceQuery.queryTarget leafCall leafEntered.state.names
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (leafTarget)
protected def leafOut := afterBoth leafTarget
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (leafOut)
protected def leafFinished := withNames leafEntered.state leafOut
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (leafFinished)
private def rawChild : Answer := .raw (child,classes)
protected def markedChild : Answer := .raw (heldChild,classes)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (markedChild)

private theorem leaf_query :
    env.readEquation leafEntered.state () depth leafCall = some (.unchanged (child,classes),leafOut) := by cbv

private theorem token_kept : Rel Policy.ready.reentry token.status token.erase Atom.atomType .deliver := by
  simp only [token, Value.status, Value.erase]
  exact .pass (atom := .symbol "token") (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
    (.symbol "token") (.inl rfl)

private theorem child_path :
    HELiveRawApplicationControls.Path (pending outerHeadReached (.select childSite nested classes)) (delivered leafFinished rawChild) := by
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
      (pending leafFinished (.functionValue leafEntered.site leafDemand leafCursor sentinel classes)) := by
    have input : leafCall.input.erase = child.erase := by cbv
    have prepares : enterEvalc env childSite .typed .current innerHeadReached leafCall = some leafEntered := by
      change (childSite.visible innerHeadReached).map (fun names => enterTypedEvalc env childSite () innerHeadReached names leafCall) =
        some leafEntered
      rw [child_visible innerHeadReached rfl]
      rfl
    apply move
    refine Instruction.queryPlain (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth) (site := childSite)
      (call := leafCall) (before := innerHeadReached) (receiver := .typed) (targetSpace := .current)
      (entered := leafEntered) (decision := .unchanged (child,classes)) ?_ ?_ ?_ prepares leaf_query rfl
    · simp [Receiver.mayInvoke, leafCall, Call.assemble, leaf, Value.erase, IsErrorRel]
    · rw [input]
      simp [child, leaf, token, Value.erase, NonGroundedCallRel, Spec.Eval.Minimal.HostCall, env,
        Spec.Eval.Minimal.embeddedInstruction]
    · rw [input]
      cbv
  have returns : HELiveRawApplicationControls.Path (pending leafFinished (.functionValue leafEntered.site leafDemand leafCursor sentinel classes))
      (pending leafFinished (.returnValue leafEntered.site child classes)) := by
    let stopped : HERawRangeContinuation.Resumption :=
      ⟨⟨leafCall.reduced,sentinel,.ofAtom color,.int 0⟩,leafRange.allocation.names.returned,env.rangeReturnToken⟩
    let layout := stopped.layout leafRange.saved.scope leafRange.saved.scope
    have exits : leafCursor.Exits leafFinished.sharedScopes classes ⟨scope,[]⟩ sentinel sentinel classes :=
      (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
    have stepped := range_receives_at_suffix (env := env) (policy := .ready) (casts := fun _ => casts)
      (bounds := depth) (site := leafEntered.site) (demand := leafDemand) (cursor := leafCursor)
      (saved := leafRange.saved) (address := innerHeadReached.sharedScopes.length) (before := leafFinished)
      [] [] rfl rfl exits (resume_range_exact.mpr
        ⟨stopped,layout,by dsimp only [stopped,layout]; cbv,rfl,prepare_stopped_range (by dsimp only [stopped]; cbv)⟩)
    exact stepped.trans (fixed_range_readback_at_suffix [] [] (by dsimp only [stopped,layout]; cbv))
  have finished : Step (pending leafFinished (.returnValue leafEntered.site child classes)) (delivered leafFinished rawChild) :=
    emit (Instruction.returnValue (child_visible leafFinished rfl) (retained_at stay child))
  exact ((((through_inner_head.tail kept).tail assembled).tail invocation).trans returns).tail finished

/-- The child finishes in the reached session but its held result goes to
the saved outer argument; it is not an answer of that outer expression. -/
theorem nested_operand_resumes_without_publishing :
    HELiveRawApplicationControls.Path (pending outerHeadReached (.evaluate site parentWait classes))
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
protected def parentCall : Call :=
  let call := Call.assemble outerJob shell [heldChild,saved] classes
  {call with scope := scope ++ call.scope}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (parentCall)
protected def cleaned : Value := .expression .active [shell,heldChild,bound]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (cleaned)

theorem equation_read_preserves_the_held_child_and_resolves_the_saved_operand :
    parentCall.input = cleaned := by cbv

private theorem reach_equation :
    HELiveRawApplicationControls.Path (pending leafFinished (.collectedArgument site parentWait markedChild))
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

protected def outerEntered := enterTypedEvalc env site () leafFinished scope parentCall
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerEntered)
protected def outerRange := prepareTypedRange (.int 0) env.rangeReturnToken leafFinished.names scope parentCall
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerRange)
private def outerCursor := outerRange.cursor parentCall (.int 0) leafFinished.sharedScopes.length
protected def outerTarget := HERawSpaceQuery.queryTarget parentCall outerEntered.state.names
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (outerTarget)
private def resultName := outerTarget.output
private def offeredClasses : RawBindingScopeExit.Frame := ⟨[resultName],resultName,some accepted⟩ :: classes
private def hit : HERawSpaceQuery.Hit := ⟨0,accepted,offeredClasses⟩
protected def done := withNames outerEntered.state (afterBoth outerTarget)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (done)
private def resultDemand := ReturnDemand.ofCall parentCall Atom.atomType
protected def resultArgs : HERawRangeContinuation.Args := ⟨parentCall.reduced,accepted,.ofAtom Atom.atomType,.int 0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (resultArgs)
protected def resultResume : HERawRangeContinuation.Resumption :=
  ⟨resultArgs,outerRange.allocation.names.returned,env.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (resultResume)
protected def resultLayout := resultResume.layout outerRange.saved.scope outerRange.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (resultLayout)
protected def armed := prepareRangeCheck outerEntered.site resultResume resultLayout classes done
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (armed)
protected def rangeWorld := armed.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (rangeWorld)
private def resultRange : Task := armed.1.enter outerEntered.site resultDemand classes
protected def report : Answer := .raw (accepted,classes)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (report)

private theorem outer_query :
    env.readEquation outerEntered.state () depth parentCall = some (.bodies Atom.atomType hit [],done.names) := by cbv

private theorem the_outer_equation_returns :
    HELiveRawApplicationControls.Path (pending leafFinished (.invoke site parentCall)) (delivered rangeWorld report) := by
  have invoked : Step (pending leafFinished (.invoke site parentCall))
      (pending done (.equationResult outerEntered.site resultDemand hit outerEntered.receiver)) := by
    have input := equation_read_preserves_the_held_child_and_resolves_the_saved_operand
    apply move
    refine Instruction.queryPlain (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth) (site := site)
      (call := parentCall) (before := leafFinished) (receiver := .typed) (targetSpace := .current)
      (entered := outerEntered) (decision := .bodies Atom.atomType hit []) ?_ ?_ ?_ rfl outer_query (by cbv)
    · simp [Receiver.mayInvoke, parentCall, Call.assemble, shell, Value.erase, IsErrorRel]
    · rw [input]
      simp [cleaned, shell, Value.erase, NonGroundedCallRel, env, Spec.Eval.Minimal.HostCall,
        Spec.Eval.Minimal.embeddedInstruction]
    · rw [input]
      cbv
  have body : Step (pending done (.equationResult outerEntered.site resultDemand hit outerEntered.receiver))
      (pending done (.produced outerEntered.site outerEntered.receiver resultDemand .emitted accepted offeredClasses)) :=
    move Instruction.equationResult
  have plain : Step (pending done (.produced outerEntered.site outerEntered.receiver resultDemand .emitted accepted offeredClasses))
      (pending done (.functionValue outerEntered.site resultDemand outerCursor accepted offeredClasses)) :=
    move (Instruction.emittedValue (by simp [functionHead,accepted,Value.erase]))
  have cleanedBindings : outerCursor.Exits done.sharedScopes offeredClasses
      ⟨[resultName,key],[⟨resultName,[]⟩]⟩ accepted accepted classes :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have returned : HELiveRawApplicationControls.Path (pending done (.functionValue outerEntered.site resultDemand outerCursor accepted offeredClasses))
      (pending rangeWorld (.rangeCheck outerEntered.site resultDemand armed.1 classes)) :=
    range_receives_at_suffix (saved := outerRange.saved) (address := leafFinished.sharedScopes.length)
      [] [] rfl rfl cleanedBindings (resume_range_exact.mpr
        ⟨resultResume,resultLayout,by cbv,rfl,prepare_checked_range (by cbv)⟩)
  have guard : Step (pending rangeWorld (.rangeCheck outerEntered.site resultDemand armed.1 classes))
      (pending rangeWorld resultRange) := move (Instruction.rangeGuard (pending_range_unbounded ..))
  have acceptedChecked : Step (pending rangeWorld resultRange)
      (pending rangeWorld (.rangeReadback outerEntered.site armed.1.readback accepted classes)) :=
    move (Instruction.deliverAtomRange (by cbv))
  have readback : HELiveRawApplicationControls.Path (pending rangeWorld (.rangeReadback outerEntered.site armed.1.readback accepted classes))
      (pending rangeWorld (.returnValue outerEntered.site accepted classes)) := fixed_range_readback_at_suffix [] [] (by cbv)
  have acceptedReturned : Step (pending rangeWorld (.returnValue outerEntered.site accepted classes)) (delivered rangeWorld report) :=
    emit (Instruction.returnValue (visible := scope) rfl (retained_at List.mem_cons_self accepted))
  exact (((((((Relation.ReflTransGen.single invoked).tail body).tail plain).trans returned).tail guard).tail acceptedChecked).trans
    readback).tail acceptedReturned

private theorem all_children :
    HELiveRawApplicationControls.Path (pending initial (.select site root classes)) (delivered rangeWorld report) :=
  (through_outer_head.trans nested_operand_resumes_without_publishing).trans (reach_equation.trans the_outer_equation_returns)

theorem the_imported_nested_call_reports_only_the_outer_result :
    HELiveRawApplicationControls.Path (pending initial (.entry site rootDemand original classes)) (delivered rangeWorld report) := by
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

protected abbrev scheduled := ScheduledAlternatives.machine Unit inst
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls (scheduled)

theorem the_nested_call_fires_with_its_reached_raw_binding :
    ∃ (first last : Fired scheduled) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial (.entry site rootDemand original classes))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (delivered rangeWorld report)) ∧
      observePath (publication scheduled) path = [.raw (accepted,classes)] :=
  ScheduledAlternatives.source_run_fires Unit the_imported_nested_call_reports_only_the_outer_result

theorem the_nested_call_recovers_its_completed_source_evaluation :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      initial (.entry site rootDemand original classes) [report] rangeWorld :=
  (completed_call_firings_iff Unit env .ready (fun _ => casts) depth initial rangeWorld _ [report]).mpr
    the_nested_call_fires_with_its_reached_raw_binding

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
#print axioms the_nested_call_recovers_its_completed_source_evaluation
#print axioms the_interpreted_operand_cannot_pass_as_written

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawApplicationControls
