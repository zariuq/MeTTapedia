module

public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
public import Mettapedia.Languages.MeTTa.HE.RawSingletonCast
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessRecursiveStrategy
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicability
public import Mettapedia.Machines.ReadOnlyQueryExecution
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedPreparation

@[expose] public section

/-!
# Raw typed preparation under retained HE control

This control carries a selected raw record through the head and the
dependent operand scopes. The parent visibility of a return is read from
the retained work, not selected by the scope-exit certificate. The latter
still carries the choices of alias representatives and removal order.

Ordered cast words return to their caller one occurrence at a time. On
the legacy singleton path, a final operand can enter the ordinary control
when unscoped completion cannot change its bindings.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type (TypeCastBatchRel)
open Spec.Type.Presentation (TypeSubst)
open Spec.Eval (SelectedTypePolicy invocationTypeScope IsEmptyOrErrorRel)
open Spec.Eval.Entry (Value Rel Status)
open Spec.Eval.Completed (ArgumentRequest CastLookup Frame Policy Result invocationReturnType)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open RecursiveTasks.Contextual (Continuation)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open TypeReadSupply (Supply)

structure Site where
  live : List Atom
  scope : List String
  readiness : Status
  operator : Value
  arguments : List Value
  expected : Atom

def Site.expression (site : Site) : Value := .expression site.readiness (site.operator :: site.arguments)
def Site.parentNames (site : Site) : List String :=
  site.scope ++ TypeSubst.typeVarsList (site.live ++ [site.expression.erase, site.expected])

structure Job where
  site : Site
  signature : SelectedTypePolicy

structure Request where
  operand : Value
  demand : Value

def Request.ordinary (request : Request) : ArgumentRequest := (request.operand,request.demand.erase)

def Request.packet (requests : List Request) : Value :=
  .expression .active (requests.map fun request => .expression .active [request.operand,request.demand])

def requests (job : Job) : List Request :=
  (job.site.arguments.zip job.signature.argumentTypes).map fun (operand,type) => ⟨operand,.ofAtom type⟩

def aroundCall (job : Job) (operator : Value) : List String :=
  job.site.parentNames ++ TypeSubst.typeVarsList [operator.erase, invocationReturnType job.signature]

def aroundPending (job : Job) (operator : Value) (pending : List Request) : List String :=
  aroundCall job operator ++ TypeSubst.typeVars (Request.packet pending).erase

/-- Equality of lookups alone could split a shared valued class into two
copies. The class partition is therefore checked independently. -/
structure Presents (record : Bindings) (classes : RawBindingScopeExit.Frame) : Prop where
  distinct : (RawBindingScopeExit.names classes).Nodup
  partition : ∀ group ∈ classes, group.representative ∈ group.members ∧
    group.members.Perm (record.eqClassOrdered group.representative)
  reads : ∀ name, (RawBindingReadout.ofRecord record).lookup name = (RawBindingScopeExit.graph classes).lookup name

inductive ReturnTo where
  | head (job : Job)
  | operand (job : Job) (head : Value) (completedNewestFirst : List Value) (current : Request) (pending : List Request)

def ReturnTo.names : ReturnTo → List String
  | .head job => aroundPending job job.site.operator (requests job)
  | .operand job operator _ _ pending => aroundPending job operator pending

def ReturnTo.request (target : ReturnTo) (before : Bindings) : HEPullRawCast.Request :=
  match target with
  | .head job => ⟨target.names, job.signature.functionType :: job.site.live, job.site.operator,
      job.signature.functionType, before⟩
  | .operand job _ completed current _ => ⟨target.names, completed.map Value.erase ++ job.site.live,
      current.operand, current.demand.erase, before⟩

def ReturnTo.stops (target : ReturnTo) (value : Value) : Bool :=
  isEmptyOrError value.erase && match target with
  | .head _ => true
  | .operand _ _ _ current _ => value.erase != current.operand.erase

def ReturnTo.DependentStop (target : ReturnTo) (value : Value) : Prop :=
  IsEmptyOrErrorRel value.erase ∧ match target with
  | .head _ => True
  | .operand _ _ _ current _ => value.erase ≠ current.operand.erase

theorem ReturnTo.stops_exact (target : ReturnTo) (value : Value) :
    target.stops value = true ↔ target.DependentStop value := by
  cases target <;>
    simp [ReturnTo.stops, ReturnTo.DependentStop, Spec.Type.Conformance.isEmptyOrErrorRel_iff_isEmptyOrError]

structure Returned where
  value : Value
  frame : RawBindingScopeExit.Frame
  stopped : Bool

def ReturnTo.deliver (target : ReturnTo) (value : Value) (frame : RawBindingScopeExit.Frame) : Returned :=
  ⟨value, frame, target.stops value⟩

def ReturnTo.ExitsAt (target : ReturnTo) (names : List String) (raw : HEPullRawCast.Result) (result : Returned) : Prop :=
  ∃ classes schedule value kept, Presents raw.2 classes ∧
    RawBindingScopeExit.Exits classes names.contains schedule raw.1 value kept ∧
    result = target.deliver value kept

def ReturnTo.Exits (target : ReturnTo) (raw : HEPullRawCast.Result) (result : Returned) : Prop :=
  target.ExitsAt target.names raw result

structure CastReads (World : Type) where
  Inference : Type
  source : HEImportedPullApplicability.TypeSource Inference
  bounds : HEPullRawCast.Limits
  snapshot : World → HEPullRawCast.Key → HEPullRawCast.Reply
  execution : Option (Mettapedia.Machines.ReadOnlyQuery.Execution.{0,0,0,0} snapshot) := none

def CastReads.withoutReuse {World : Type} (service : CastReads World) : CastReads World :=
  { service with execution := none }

def CastReads.Casts {World : Type} (service : CastReads World) (world : World) (request : HEPullRawCast.Request)
    (names reached : Supply) (word : List HEPullRawCast.Result) : Prop :=
  match service.execution with
  | none => HEPullRawCast.Read (service.snapshot world) service.source service.bounds request names reached word
  | some evaluator =>
    ∃ allowance decision,
      (evaluator.observe world (HEPullRawCast.plan service.source service.bounds request allowance names)).answer =
        (.decided decision,reached) ∧ word = HEPullRawCast.reports request decision

def CastReads.Selects {World : Type} (service : CastReads World) (world : World) (request : HEPullRawApplicability.Request)
    (names reached : Supply) (word : List HEPullRawApplicability.Offer) : Prop :=
  match service.execution with
  | none => HEPullRawApplicability.Reads (service.snapshot world) service.source service.bounds request names word reached
  | some evaluator =>
    ∃ allowance,
      (evaluator.observe world (HEPullRawApplicability.plan service.source service.bounds request allowance names)).answer =
        (.decided word,reached)

theorem CastReads.casts_exact {World : Type} (service : CastReads World) (world : World) (request : HEPullRawCast.Request)
    (names reached : Supply) (word : List HEPullRawCast.Result) :
    service.Casts world request names reached word ↔
      HEPullRawCast.Read (service.snapshot world) service.source service.bounds request names reached word := by
  cases mode : service.execution with
  | none => simp only [Casts,mode]
  | some evaluator =>
    simp only [Casts,mode,evaluator.exact]
    exact (HEPullRawCast.read_exact ..).symm

theorem CastReads.selects_exact {World : Type} (service : CastReads World) (world : World) (request : HEPullRawApplicability.Request)
    (names reached : Supply) (word : List HEPullRawApplicability.Offer) :
    service.Selects world request names reached word ↔
      HEPullRawApplicability.Reads (service.snapshot world) service.source service.bounds request names word reached := by
  cases mode : service.execution with
  | none => simp only [Selects,mode]
  | some evaluator =>
    simp only [Selects,mode,evaluator.exact]
    exact (HEPullRawApplicability.read_exact ..).symm

def CastReads.Read {World : Type} (service : CastReads World) (world : World) (target : ReturnTo)
    (before : Bindings) (names reached : Supply) (word : List HEPullRawCast.Result) : Prop :=
  service.Casts world (target.request before) names reached word

def ReturnTo.requestAt (target : ReturnTo) (before : Bindings) (visible : List String) : HEPullRawCast.Request :=
  { target.request before with scope := visible }

def CastReads.ReadAt {World : Type} (service : CastReads World) (world : World) (target : ReturnTo)
    (visible : List String) (before : Bindings) (names reached : Supply) (word : List HEPullRawCast.Result) : Prop :=
  service.Casts world (target.requestAt before visible) names reached word

theorem CastReads.readAt_static {World : Type} (service : CastReads World) (world : World) (target : ReturnTo)
    (before : Bindings) (names reached : Supply) (word : List HEPullRawCast.Result) :
    service.ReadAt world target target.names before names reached word ↔ service.Read world target before names reached word := by
  cases target <;> rfl

inductive Work where
  | select (site : Site) (seed : Bindings) (applicabilityDepth : Nat)
  | head (job : Job) (selected : Bindings)
  | headReturned (job : Job) (head : Value) (record : Bindings)
  | exposeHead (job : Job) (head : Value) (classes : RawBindingScopeExit.Frame)
  | operands (job : Job) (head : Value) (completedNewestFirst : List Value)
      (pending : List Request) (record : Bindings)
  | operandReturned (job : Job) (head : Value) (completedNewestFirst : List Value)
      (pending : List Request) (value : Value) (record : Bindings)
  | exposeTail (job : Job) (head : Value) (completedNewestFirst : List Value)
      (pending : List Request) (classes : RawBindingScopeExit.Frame)
  | readCast (target : ReturnTo) (record : Bindings) (names : Supply)
  | returnWord (target : ReturnTo) (reached : Supply) (pending : List HEPullRawCast.Result)
      (reversed : List Returned)
  | afterReturns (target : ReturnTo) (reached : Supply) (branches : List Returned)

def castLookup (provider : CastLookup) (space : Space) (live : List Atom) (scope : List String)
    (value : Value) (demand : Atom) (record : Bindings) : Spec.Type.TypeLookupRel :=
  provider (invocationTypeScope scope live value.erase demand record) space

structure FinalFrameSafe (space : Space) (lookup : Spec.Type.TypeLookupRel) (request : Request) : Prop where
  hasRead : ∃ reports, TypeCastBatchRel space request.operand.erase request.demand.erase Bindings.empty reports
    (lookup := lookup)
  remainsEmpty : ∀ reports, TypeCastBatchRel space request.operand.erase request.demand.erase Bindings.empty reports
    (lookup := lookup) → ∀ report ∈ reports, report.2 = Bindings.empty

def assemble (job : Job) (head : Value) (completedNewestFirst : List Value) : List Continuation :=
  completedNewestFirst.map .argumentTail ++ [.functionAssemble head,
    .calls job.site.live job.site.scope (invocationReturnType job.signature), .publish job.site.expression.erase]

variable {Context World : Type}

inductive Move (view : World → Space) (provider : CastLookup) (policy : Policy)
    (reads : Option (CastReads World)) :
    FramedPreparation.Instruction World Work (RecursiveTasks.Contextual.Control Context) Continuation where
  | selected {world site seed budget signature record} :
      Rel policy.reentry site.readiness site.expression.erase site.expected .interpret →
      FirstSuccessRecursiveStrategy.selectionReady (view world) site.expression.erase site.expected seed budget
        (getAtomTypes (view world) site.operator.erase) = true →
      FirstSuccessRecursiveStrategy.SelectionRel (view world) site.expression.erase site.expected seed budget
        (getAtomTypes (view world) site.operator.erase) (.selected signature [record]) →
      site.arguments.length = signature.argumentTypes.length →
      Move view provider policy reads world (.select site seed budget) [] world (.inl (.head ⟨site,signature⟩ record)) []
  | castHead {world job selected record} :
      Rel policy.reentry job.site.operator.status job.site.operator.erase job.signature.functionType .cast →
      RawSingletonCast (view world) (castLookup provider (view world) (job.signature.functionType :: job.site.live)
          (aroundPending job job.site.operator (requests job)) job.site.operator job.signature.functionType selected)
        job.site.operator.erase job.signature.functionType selected record →
      Move view provider policy reads world (.head job selected) [] world
        (.inl (.headReturned job job.site.operator record)) []
  | returnHead {world job operator record classes kept out schedule} :
      Presents record classes →
      RawBindingScopeExit.Exits classes (aroundPending job operator (requests job)).contains schedule operator out kept →
      Move view provider policy reads world (.headReturned job operator record) [] world (.inl (.exposeHead job out kept)) []
  | exposeArguments {world job head classes kept next record schedule} :
      RawBindingScopeExit.Exits classes (aroundCall job head).contains schedule (Request.packet (requests job))
        (Request.packet next) kept →
      Presents record kept →
      Move view provider policy reads world (.exposeHead job head classes) [] world (.inl (.operands job head [] next record)) []
  | castEarlier {world job head completed first next rest before record} :
      Rel policy.reentry first.operand.status first.operand.erase first.demand.erase .cast →
      RawSingletonCast (view world) (castLookup provider (view world) job.site.live (aroundPending job head (next :: rest))
          first.operand first.demand.erase before) first.operand.erase first.demand.erase before record →
      Move view provider policy reads world (.operands job head completed (first :: next :: rest) before) [] world
        (.inl (.operandReturned job head completed (next :: rest) first.operand record)) []
  | returnOperand {world job head completed pending value record classes kept out schedule} :
      Presents record classes →
      RawBindingScopeExit.Exits classes (aroundPending job head pending).contains schedule value out kept →
      Move view provider policy reads world (.operandReturned job head completed pending value record) [] world
        (.inl (.exposeTail job head (out :: completed) pending kept)) []
  | exposeArgumentsTail {world job head completed pending classes kept next record schedule} :
      RawBindingScopeExit.Exits classes (aroundCall job head).contains schedule (Request.packet pending)
        (Request.packet next) kept →
      Presents record kept →
      Move view provider policy reads world (.exposeTail job head completed pending classes) [] world
        (.inl (.operands job head completed next record)) []
  | enterLast {world job head completed final} :
      Rel policy.reentry final.operand.status final.operand.erase final.demand.erase .cast →
      FinalFrameSafe (view world)
        (castLookup provider (view world) job.site.live job.site.scope final.operand final.demand.erase Bindings.empty) final →
      Move view provider policy reads world (.operands job head completed [final] Bindings.empty) [] world
        (.inr (.work (.arguments job.site.live job.site.scope [final.ordinary] Frame.empty))) (assemble job head completed)
  | readWord {service world target before names reached word} :
      reads = some service →
      Rel policy.reentry (target.request before).original.status (target.request before).original.erase
        (target.request before).expected .cast →
      service.Read world target before names reached word →
      Move view provider policy reads world (.readCast target before names) [] world
        (.inl (.returnWord target reached word [])) []
  | returnFirst {world target reached first rest returned reversed} :
      target.Exits first returned →
      Move view provider policy reads world (.returnWord target reached (first :: rest) reversed) [] world
        (.inl (.returnWord target reached rest (returned :: reversed))) []
  | returnsDone {world target reached reversed} :
      Move view provider policy reads world (.returnWord target reached [] reversed) [] world
        (.inl (.afterReturns target reached reversed.reverse)) []

theorem uncovered_cannot_select {view : World → Space} {provider : CastLookup} {policy : Policy}
    {reads : Option (CastReads World)}
    {world reached : World} {site : Site} {record : Bindings} {budget : Nat}
    {next : Work ⊕ RecursiveTasks.Contextual.Control Context} {frames : List Continuation}
    (uncovered : FirstSuccessRecursiveStrategy.selectionReady (view world) site.expression.erase site.expected record budget
      (getAtomTypes (view world) site.operator.erase) = false) :
    ¬Move view provider policy reads world (.select site record budget) [] reached next frames := by
  intro attempted
  cases attempted with
  | selected _ ready _ _ => simp only [uncovered, Bool.false_eq_true] at ready

/-- A nonempty final raw state cannot enter the certified continuation just
because the preparation classifier was willing to try it. -/
theorem last_nonempty_cannot_handoff {view : World → Space} {provider : CastLookup} {policy : Policy}
    {reads : Option (CastReads World)}
    {world reached : World} {job : Job} {head : Value} {completed : List Value} {final : Request}
    {record : Bindings} {destination : RecursiveTasks.Contextual.Control Context} {push : List Continuation}
    (nonempty : record ≠ Bindings.empty) :
    ¬Move view provider policy reads world (.operands job head completed [final] record) [] reached (.inr destination) push := by
  intro moves
  cases moves
  exact nonempty rfl

variable {Answer : Type}

def configuration (world : World) (stack : List Continuation) (history : List Answer) (work : Work) :
    Config World (Work ⊕ RecursiveTasks.Contextual.Control Context) Continuation Answer :=
  ⟨world, .inl work, stack, history⟩

private theorem return_word {ordinary : FramedMachine World (RecursiveTasks.Contextual.Control Context) Continuation Answer}
    {view : World → Space} {provider : CastLookup} {policy : Policy} {reads : Option (CastReads World)}
    {world : World} {target : ReturnTo} {reached : Supply}
    (stack : List Continuation) (history : List Answer) {word : List HEPullRawCast.Result} {branches : List Returned}
    (source : List.Forall₂ target.Exits word branches) (reversed : List Returned) :
    Relation.ReflTransGen (FramedPreparation.machine ordinary (Move view provider policy reads)).Step
      (configuration world stack history (.returnWord target reached word reversed))
      (configuration world stack history (.afterReturns target reached (reversed.reverse ++ branches))) := by
  induction source generalizing reversed with
  | nil =>
    simpa only [configuration, List.append_nil, List.nil_append] using Relation.ReflTransGen.single
      (FramedPreparation.preparation_step (ordinary := ordinary) (Move.returnsDone (view := view)
        (provider := provider) (policy := policy) (reads := reads) (world := world) (target := target)
        (reached := reached) (reversed := reversed)) stack history)
  | @cons first returned rest branches exits _ ih =>
    have step := FramedPreparation.preparation_step (ordinary := ordinary) (Move.returnFirst (view := view)
      (provider := provider) (policy := policy) (reads := reads) (world := world) (target := target)
      (reached := reached) (first := first) (rest := rest) (returned := returned) (reversed := reversed) exits) stack history
    exact (Relation.ReflTransGen.single step).trans (by
      simpa only [configuration, List.nil_append, List.reverse_cons, List.append_assoc, List.singleton_append]
        using ih (returned :: reversed))

/-- Do not publish or reinterpret in the cast return. The actual framed
path places every returned occurrence at its original ordinal, with its
own exposed value and retained bindings. -/
theorem ordered_cast_returns {ordinary : FramedMachine World (RecursiveTasks.Contextual.Control Context) Continuation Answer}
    {view : World → Space} {provider : CastLookup} {policy : Policy} {service : CastReads World}
    {world : World} {target : ReturnTo} {before : Bindings} {names reached : Supply}
    (stack : List Continuation) (history : List Answer) {word : List HEPullRawCast.Result} {branches : List Returned}
    (entered : Rel policy.reentry (target.request before).original.status (target.request before).original.erase
      (target.request before).expected .cast)
    (read : service.Read world target before names reached word)
    (exits : List.Forall₂ target.Exits word branches) :
    Relation.ReflTransGen (FramedPreparation.machine ordinary (Move view provider policy (some service))).Step
      (configuration world stack history (.readCast target before names))
      (configuration world stack history (.afterReturns target reached branches)) := by
  refine (Relation.ReflTransGen.single (FramedPreparation.preparation_step (ordinary := ordinary)
      (Move.readWord (view := view) (provider := provider) rfl entered read) stack history)).trans ?_
  simpa only [configuration, List.reverse_nil, List.nil_append] using
    return_word (ordinary := ordinary) (view := view) (provider := provider) (policy := policy)
      (reads := some service) (world := world) (reached := reached) stack history exits []

theorem cannot_return_without_a_read {view : World → Space} {provider : CastLookup} {policy : Policy}
    {service : CastReads World} {world reached : World} {target : ReturnTo} {before : Bindings} {names : Supply}
    {next : Work ⊕ RecursiveTasks.Contextual.Control Context} {push : List Continuation}
    (unfinished : ∀ supply word, ¬service.Read world target before names supply word) :
    ¬Move view provider policy (some service) world (.readCast target before names) [] reached next push := by
  intro step
  cases step with
  | readWord same _ read => cases Option.some.inj same; exact unfinished _ _ read

private inductive Origin (service : CastReads World) (world : World) (target : ReturnTo)
    (before : Bindings) (names : Supply) : Work → Prop where
  | start : Origin service world target before names (.readCast target before names)
  | returning {reached seen pending reversed} :
      service.Read world target before names reached (seen ++ pending) →
      List.Forall₂ target.Exits seen reversed.reverse →
      Origin service world target before names (.returnWord target reached pending reversed)
  | done {reached word branches} :
      service.Read world target before names reached word → List.Forall₂ target.Exits word branches →
      Origin service world target before names (.afterReturns target reached branches)

private theorem Origin.advance {view : World → Space} {provider : CastLookup} {policy : Policy}
    {service : CastReads World} {world destination : World} {target : ReturnTo} {before : Bindings} {names : Supply}
    {work : Work} {next : Work ⊕ RecursiveTasks.Contextual.Control Context} {pop push : List Continuation}
    (origin : Origin service world target before names work)
    (move : Move view provider policy (some service) world work pop destination next push) :
    ∃ state, destination = world ∧ pop = [] ∧ push = [] ∧ next = .inl state ∧
      Origin service world target before names state := by
  cases origin with
  | start =>
    cases move with
    | readWord same _ read =>
      cases Option.some.inj same
      exact ⟨_, rfl, rfl, rfl, rfl, .returning (seen := []) read .nil⟩
  | @returning reached seen pending reversed read visited =>
    cases move with
    | returnFirst exits =>
      rename_i first rest returned
      refine ⟨_, rfl, rfl, rfl, rfl, .returning (seen := seen ++ [first]) ?_ ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using read
      · simpa only [List.reverse_cons] using List.rel_append visited (.cons exits .nil)
    | returnsDone =>
      simp only [List.append_nil] at read
      exact ⟨_, rfl, rfl, rfl, rfl, .done read visited⟩
  | done _ _ => cases move

/-- Conversely, any path reaching the continuation queue has consumed an
actual cast word. No raw return can skip or duplicate an occurrence. -/
theorem source_of_ordered_cast_returns {ordinary : FramedMachine World (RecursiveTasks.Contextual.Control Context) Continuation Answer}
    {view : World → Space} {provider : CastLookup} {policy : Policy} {service : CastReads World}
    {world : World} {target : ReturnTo} {before : Bindings} {names reached : Supply}
    {stack : List Continuation} {history : List Answer} {branches : List Returned}
    (path : Relation.ReflTransGen (FramedPreparation.machine ordinary (Move view provider policy (some service))).Step
      (configuration world stack history (.readCast target before names))
      (configuration world stack history (.afterReturns target reached branches))) :
    ∃ word, service.Read world target before names reached word ∧ List.Forall₂ target.Exits word branches := by
  let starts := configuration (Context := Context) world stack history (.readCast target before names)
  let machine := FramedPreparation.machine ordinary (Move view provider policy (some service))
  have traced {out : Config World (Work ⊕ RecursiveTasks.Contextual.Control Context) Continuation Answer}
      (walk : Relation.ReflTransGen machine.Step starts out) :
      ∃ work, out = configuration world stack history work ∧ Origin service world target before names work := by
    induction walk with
    | refl => exact ⟨_, rfl, .start⟩
    | tail _ one prior =>
      obtain ⟨work, rfl, origin⟩ := prior
      cases one with
      | internal moved =>
        obtain ⟨pop, push, base, saved, returned, instruction⟩ := moved
        obtain ⟨later, rfl, rfl, rfl, rfl, after⟩ := origin.advance instruction
        simp only [List.nil_append] at saved returned
        subst base
        subst_vars
        exact ⟨later, rfl, after⟩
      | publish invalid => cases invalid
  obtain ⟨work, same, licensed⟩ := traced path
  have exactWork : work = .afterReturns target reached branches := Sum.inl.inj (congrArg Config.control same).symm
  subst work
  cases licensed with
  | done read all => exact ⟨_, read, all⟩

#print axioms last_nonempty_cannot_handoff
#print axioms uncovered_cannot_select
#print axioms ordered_cast_returns
#print axioms source_of_ordered_cast_returns
#print axioms cannot_return_without_a_read
#print axioms ReturnTo.stops_exact
#print axioms CastReads.readAt_static
#print axioms CastReads.casts_exact
#print axioms CastReads.selects_exact

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

end
