module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution

/-!
# Live search for prepared PeTTa typed calls

The typed argument and result operations are those of
`MainlineArgumentExecution` and `MainlineOpenApplication`. The ordered
protocol controls *when* they are entered. In particular, the continuation
of a later operand can change the world in which an earlier producer is
retried. Its logical frame still belongs to the earlier choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearch

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol.Offers (yieldOne refuse raise readWorld bind pureTrace observe)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Bindings Query)
open MainlineCaptureEvidence (Carrier)
open MainlineArgumentExecution (Frame Delivery Job chainGround literalEmpty newJobs checkDelivery nextBindings)
open MainlineOpenApplication (Answer BodyOccurrence Exit Request Plan)
open MainlineClauseExecution (Session)

variable {Code World Fault Result Effect Goal Resolved : Type}

abbrev Flow (A World Fault Result : Type) := MainlineClauseExecution.Offers A World Fault Result
abbrev Evaluate (World Fault Result : Type) := List TypeTerm → TypeTerm → Flow (Answer World) World Fault Result
abbrev Planning (Code World Fault Result : Type) := List TypeTerm → TypeTerm → Flow (Plan Code) World Fault Result

structure Services (Code World Fault Result : Type) where
  type : Query World (Exit World Fault)
  metatype : Query World (Exit World Fault)
  translate : World → List TypeTerm → TypeTerm → Trace (Plan Code) (Exit World Fault) Empty
  ordinary : Evaluate World Fault Result → List TypeTerm → Code → Flow (Answer World) World Fault Result
  body : List TypeTerm → TypeTerm → List TypeTerm → Flow (BodyOccurrence World) World Fault Result
  packPartial : Carrier → TypeTerm
  plannedEmpty : Job → Bool := literalEmpty

def clauseBody (fuel : Nat) (services : MainlineClauseExecution.ProtocolServices Goal Resolved World Fault Result)
    (visible : World → List (MainlineBodyPlanning.Clause Goal Resolved)) (live : List TypeTerm)
    (head : TypeTerm) (actuals : List TypeTerm) : Flow (BodyOccurrence World) World Fault Result :=
  bind (MainlineClauseExecution.offer fuel services visible live head actuals none)
    (fun occurrence => yieldOne occurrence.body)

def deliver (reenter : Evaluate World Fault Result) (live : List TypeTerm) : Job → Flow (Delivery World) World Fault Result
  | .captured value | .kept value => readWorld fun session => yieldOne ⟨value, session.world, Subst.id signature⟩
  | .interpreted expression => bind (reenter live expression) fun answer =>
      readWorld fun session => yieldOne ⟨answer.value, session.world, answer.bindings⟩

def advanceArguments (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (entryGround rememberSeen : Bool) : List Job → Frame World → Bindings → Flow (Frame World) World Fault Result
  | [], prepared, _ => readWorld fun session => yieldOne {prepared with world := session.world}
  | job :: rest, frame, pending =>
    let reserved := rest.map fun later => pending.applyTerm later.term
    bind (deliver reenter (frame.support ++ reserved) (job.map pending.applyTerm)) fun offered =>
      readWorld fun session =>
        let reached := {offered with world := session.world}
        let guarded := checkDelivery (Effect := Empty) services.type services.metatype entryGround rememberSeen
          (services.plannedEmpty job) frame (.var session.nextName :: reserved) reached
        bind (pureTrace guarded) fun checked =>
          advanceArguments services reenter entryGround rememberSeen rest checked.frame (nextBindings pending reached checked)

/-- Revalidating only the pending delivery modes gives this same
continuation on the reached frame. The guarded type services and nested
evaluator still read the reached world; reusing modes does not freeze it. -/
theorem resume_same_jobs (services : Services Code World Fault Result)
    (reenter : Evaluate World Fault Result) (entryGround rememberSeen : Bool)
    (entry reached : List MainlineOpenTypeGuard.Chain) (args : List TypeTerm) (used : Nat)
    (frame : Frame World) (pending : Bindings)
    (agrees : ∀ i, used ≤ i → i < args.length →
      MainlineOpenTypeGuard.heldAt entry i = MainlineOpenTypeGuard.heldAt reached i) :
    advanceArguments services reenter entryGround rememberSeen ((newJobs entry args).drop used) frame pending =
      advanceArguments services reenter entryGround rememberSeen ((newJobs reached args).drop used) frame pending := by
  rw [(MainlineArgumentExecution.pendingJobs_exact entry reached args used).mpr agrees]

def captured (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (request : Request) (live : List TypeTerm) : Flow (Frame World) World Fault Result :=
  readWorld fun session =>
    let start := MainlineOpenApplication.initial request session.world live
    match MainlineCaptureEvidence.choose request.callee request.remaining request.evidence with
    | .refuse => refuse
    | .reuse available restart => yieldOne (MainlineOpenApplication.withEvidence start request.callee available restart)
    | .recheck values => advanceArguments services reenter (request.entry.all chainGround) (!request.direct)
        (values.map Job.captured) start (Subst.id signature)

def arguments (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (request : Request) (live : List TypeTerm) : Flow (Frame World) World Fault Result :=
  bind (captured services reenter request live) fun reached =>
    advanceArguments services reenter (request.entry.all chainGround) (!request.direct)
      (newJobs request.remaining request.supplied) reached reached.bindings

def checkReturn (services : Services Code World Fault Result) (request : Request) (frame : Frame World)
    (value : TypeTerm) : Flow (Answer World) World Fault Result :=
  readWorld fun session =>
    pureTrace (MainlineOpenApplication.returnWith (Effect := Empty) services.type services.metatype request
      {frame with world := session.world, live := .var session.nextName :: frame.live} value)

def enteredBody (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (request : Request) (prepared : Frame World) : Flow (Answer World) World Fault Result :=
  bind (services.body prepared.support (prepared.bindings.applyTerm request.callee.base) prepared.actuals) fun occurrence =>
    readWorld fun session =>
      let reached := prepared.refine session.world occurrence.bindings
      match occurrence.reply with
      | .value value => checkReturn services request reached value
      | .expression expression => bind (reenter reached.support expression) fun answer =>
          checkReturn services request (reached.refine answer.world answer.bindings) answer.value

def invoke (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (request : Request) (live : List TypeTerm) : Flow (Answer World) World Fault Result :=
  match request.phase with
  | .overapplied => raise (.overapplication request.callee.base request.allowedArities request.count)
  | .undersaturated => bind (arguments services reenter request live) fun reached =>
      yieldOne (MainlineOpenApplication.partialAnswer services.packPartial request.callee.base reached)
  | .saturated => bind (arguments services reenter request live) (enteredBody services reenter request)

theorem partial_only_uses_operand_search (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (request : Request) (live : List TypeTerm) (partialCall : request.phase = .undersaturated) :
    invoke services reenter request live = bind (arguments services reenter request live)
      (fun reached => yieldOne (MainlineOpenApplication.partialAnswer services.packPartial request.callee.base reached)) := by
  simp [invoke, partialCall]

def runPlan (services : Services Code World Fault Result) (reenter : Evaluate World Fault Result)
    (live : List TypeTerm) : Plan Code → Flow (Answer World) World Fault Result
  | .checked request => invoke services reenter request live
  | .checkedAfter head request => bind (services.ordinary reenter live head) fun reached =>
      bind (invoke services reenter (request.refine reached.bindings) (live.map reached.bindings.applyTerm)) fun produced =>
        yieldOne {produced with bindings := Subst.comp produced.bindings reached.bindings}
  | .ordinary code => services.ordinary reenter live code
  | .refused => refuse
  | .suspendedDeclaration raw => readWorld fun session => raise (.openDeclaration session.world raw)

def purePlans (services : Services Code World Fault Result) : Planning Code World Fault Result :=
  fun live expression => readWorld fun session => pureTrace (services.translate session.world live expression)

/-- Effectful source planning and the pure plan profile share the same
recursive evaluator, argument checks, and body/return continuation. -/
def evaluateWithPlans (services : Services Code World Fault Result)
    (plan : Planning Code World Fault Result) : Nat → Evaluate World Fault Result
  | 0, _, expression => readWorld fun session => raise (.unfoldingLimit session.world expression)
  | depth + 1, live, expression =>
      bind (plan live expression) (runPlan services (evaluateWithPlans services plan depth) live)

def evaluate (services : Services Code World Fault Result) : Nat → Evaluate World Fault Result :=
  evaluateWithPlans services (purePlans services)

theorem pure_evaluation_enters_the_reached_translation (services : Services Code World Fault Result)
    (depth : Nat) (live : List TypeTerm) (expression : TypeTerm) :
    evaluate services (depth + 1) live expression = (readWorld fun session =>
      bind (pureTrace (services.translate session.world live expression))
        (runPlan services (evaluate services depth) live)) := rfl

def runWithPlans (services : Services Code World Fault (Trace (Answer World) (Exit World Fault) Effect))
    (plan : Planning Code World Fault (Trace (Answer World) (Exit World Fault) Effect)) (fuel : Nat)
    (world : World) (live : List TypeTerm) (expression : TypeTerm) : Trace (Answer World) (Exit World Fault) Effect :=
  observe (fun answer (session : Session World) => {answer with world := session.world})
    (fun stopped session => .constraintDelay session.world stopped)
    (evaluateWithPlans services plan fuel live expression)
    ⟨world, FiniteNameFloor.floor (σ := signature) id (expression :: live)⟩

def run (services : Services Code World Fault (Trace (Answer World) (Exit World Fault) Effect))
    (fuel : Nat) (world : World) (live : List TypeTerm) (expression : TypeTerm) : Trace (Answer World) (Exit World Fault) Effect :=
  runWithPlans services (purePlans services) fuel world live expression

end Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearch
