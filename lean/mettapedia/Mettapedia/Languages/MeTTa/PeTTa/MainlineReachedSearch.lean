module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearch
public import Mettapedia.Machines.OrderedProtocol.PredicateScope

/-!
# Reached applications in ordered PeTTa search

Operand producers and an invoked predicate share the ordered protocol
already used by prepared typed calls. On retry, operand bindings are
branch-local, while new predicate registrations and effects are still
visible. A preparation decision to construct data, unlike a late dispatch,
does not consult the registry again.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearch

open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol.Offers
open IntrinsicTypeFacts (TypeTerm named)
open IndependentTypeOutput (row)
open MainlineArgumentExecution (Delivery)
open MainlineCaptureEvidence (Carrier)
open MainlineClauseExecution (Session)
open MainlineLiveApplication (Ordinary Reached isRaise unpackHead)
open MainlineOpenApplication (Answer Exit)
open MainlineReachedDispatch (Reduct Reduces Registry reduce)
open MainlineTypedSearch (Evaluate Flow)

variable {Code World Fault Result Goal Resolved : Type}

structure Runtime (World Fault Result : Type) where
  registry : World → Registry
  predicate : List TypeTerm → String → List TypeTerm → Flow (Delivery World) World Fault Result
  languageRaise : Fault → Bool

def clausePredicate (fuel : Nat) (services : MainlineClauseExecution.ProtocolServices Goal Resolved World Fault Result)
    (visible : World → List (MainlineBodyPlanning.Clause Goal Resolved)) (live : List TypeTerm)
    (name : String) (actuals : List TypeTerm) : Flow (Delivery World) World Fault Result :=
  bind (MainlineClauseExecution.offer fuel services visible live (named name) actuals none)
    (fun occurrence => yieldOne ⟨occurrence.value, occurrence.world, occurrence.bindings⟩)

def publish (runtime : Runtime World Fault Result) (packPartial : Carrier → TypeTerm)
    (reached : Reached World) : Reduct → Flow (Answer World) World Fault Result
  | .invoke name actuals =>
      bind (withinPredicate (isRaise runtime.languageRaise)
        (runtime.predicate (reached.live ++ actuals) name actuals)) fun offered =>
        readWorld fun session =>
          yieldOne ⟨offered.value, session.world, Subst.comp offered.bindings reached.bindings, none⟩
  | .closure name actuals => readWorld fun session =>
      yieldOne ⟨packPartial ⟨named name, actuals⟩, session.world, reached.bindings, none⟩
  | .excess name allowed «given» => raise (.overapplication (named name) allowed «given»)
  | .data head actuals => readWorld fun session =>
      yieldOne ⟨row (head :: actuals), session.world, reached.bindings, none⟩

def dispatch (runtime : Runtime World Fault Result) (packPartial : Carrier → TypeTerm)
    (reached : Reached World) : Flow (Answer World) World Fault Result :=
  readWorld fun session =>
    publish runtime packPartial reached (reduce (runtime.registry session.world) reached.head reached.actuals)

/-- The source's exclusive choice of reduct applies at the current
invocation. The operand packet's saved world is not consulted. -/
theorem dispatch_of_reduces (runtime : Runtime World Fault Result) (packPartial : Carrier → TypeTerm)
    (packet : Reached World) (session : Session World) {reduct : Reduct}
    (selected : Reduces (runtime.registry session.world) packet.head packet.actuals reduct) :
    ∀ success pending saved fault pause,
      dispatch runtime packPartial packet success pending saved fault pause session =
        publish runtime packPartial packet reduct success pending saved fault pause session := by
  intro success pending saved fault pause
  dsimp only [dispatch, readWorld]
  rw [selected.computed]

theorem dispatch_registry_congr (runtime : Runtime World Fault Result) (other : World → Registry)
    (packPartial : Carrier → TypeTerm) (packet : Reached World) (session : Session World)
    (agrees : ∀ name, packet.head.baseSymbol = some name →
      runtime.registry session.world name = other session.world name) :
    ∀ success pending saved fault pause,
      dispatch runtime packPartial packet success pending saved fault pause session =
        dispatch { runtime with registry := other } packPartial packet success pending saved fault pause session := by
  intro success pending saved fault pause
  dsimp only [dispatch, readWorld]
  rw [MainlineReachedDispatch.reduce_congr (runtime.registry session.world) (other session.world)
    packet.head packet.actuals agrees]
  cases reduce (other session.world) packet.head packet.actuals <;> rfl

def execute (runtime : Runtime World Fault Result) (packPartial : Carrier → TypeTerm)
    (operands : Flow (Reached World) World Fault Result) : Flow (Answer World) World Fault Result :=
  bind operands (dispatch runtime packPartial)

/-- Operand construction is outside the invoked predicate's scope. -/
theorem operand_raise_escapes (runtime : Runtime World Fault Result) (packPartial : Carrier → TypeTerm)
    (reason : Exit World Fault) :
    execute runtime packPartial (raise reason) = raise reason := rfl

/-- The already computed word is a special case of the producer's handler.
The earlier answers remain in order; a caught raise resumes the caller. -/
theorem scoped_pure_trace {A : Type} (handles : Exit World Fault → Bool)
    (events : Trace A (Exit World Fault) Empty) :
    withinPredicate (W := Session World) (P := Mettapedia.Logic.LP.FiniteUnificationBoundary.Delay)
      (R := Result) handles (pureTrace events) = pureTrace (DispatchErrorScope.caught handles events) := by
  induction events with
  | done => rfl
  | fault reason =>
      cases h : handles reason with
      | false =>
          simpa only [DispatchErrorScope.caught, h, Bool.false_eq_true, if_false, pureTrace] using
            (within_predicate_raised_of_unhandled handles reason h)
      | true =>
          simpa only [DispatchErrorScope.caught, h, if_true, pureTrace] using
            (within_predicate_raised_of_handled handles reason h)
  | effect impossible _ => nomatch impossible
  | answer value rest ih =>
      funext success pending saved fault pause session
      change success value (withinPredicate handles (pureTrace rest) success pending saved fault pause) session =
        success value (pureTrace (DispatchErrorScope.caught handles rest) success pending saved fault pause) session
      rw [ih]

abbrev Operands (Code World Fault Result : Type) :=
  Evaluate World Fault Result → List TypeTerm → Code → Flow (Reached World) World Fault Result

abbrev Late (Code World Fault Result : Type) :=
  Evaluate World Fault Result → List TypeTerm → Code → Flow (Answer World) World Fault Result

/-- Replacing live dispatch does not reopen either a prepared declaration
or a decision to construct data. Recursive subexpressions still use the
same `reenter` continuation. -/
def withLate (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (late : Late Code World Fault Result) : MainlineTypedSearch.Services (Ordinary Code) World Fault Result :=
  { services with ordinary := fun reenter live code =>
      match code with
      | .late pending => late reenter live pending
      | .fixedData _ | .other _ => services.ordinary reenter live code }

private theorem advanceArguments_withLate
    (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (late : Late Code World Fault Result) (reenter : Evaluate World Fault Result) (entryGround rememberSeen : Bool)
    (jobs : List MainlineArgumentExecution.Job) (initial : MainlineArgumentExecution.Frame World)
    (bindings : MainlineOpenTypeGuard.Bindings) :
    MainlineTypedSearch.advanceArguments (withLate services late) reenter entryGround rememberSeen jobs initial bindings =
      MainlineTypedSearch.advanceArguments services reenter entryGround rememberSeen jobs initial bindings := by
  induction jobs generalizing initial bindings with
  | nil => rfl
  | cons job later ih =>
      simp only [MainlineTypedSearch.advanceArguments, ih]
      rfl

private theorem arguments_withLate (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (late : Late Code World Fault Result) (reenter : Evaluate World Fault Result) (live : List TypeTerm)
    (request : MainlineOpenApplication.Request) :
    MainlineTypedSearch.arguments (withLate services late) reenter request live =
      MainlineTypedSearch.arguments services reenter request live := by
  simp only [MainlineTypedSearch.arguments, MainlineTypedSearch.captured, advanceArguments_withLate]

theorem prepared_request_keeps_its_guards (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (late : Late Code World Fault Result) (reenter : Evaluate World Fault Result) (live : List TypeTerm)
    (request : MainlineOpenApplication.Request) :
    MainlineTypedSearch.runPlan (withLate services late) reenter live (.checked request) =
      MainlineTypedSearch.invoke services reenter request live := by
  simp only [MainlineTypedSearch.runPlan, MainlineTypedSearch.invoke]
  cases request.phase <;> simp only [arguments_withLate] <;> rfl

/-- Head goals can reach a new world and refine the request's terms. They
do not rerun declaration selection. -/
theorem prepared_request_after_late_head (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (late : Late Code World Fault Result) (reenter : Evaluate World Fault Result) (live : List TypeTerm)
    (head : Code) (request : MainlineOpenApplication.Request) :
    MainlineTypedSearch.runPlan (withLate services late) reenter live (.checkedAfter (.late head) request) =
      bind (late reenter live head) fun reached =>
        bind (MainlineTypedSearch.invoke services reenter (request.refine reached.bindings)
          (live.map reached.bindings.applyTerm)) fun produced =>
          yieldOne {produced with bindings := Subst.comp produced.bindings reached.bindings} := by
  change bind (late reenter live head) (fun reached =>
      bind (MainlineTypedSearch.runPlan (withLate services late) reenter (live.map reached.bindings.applyTerm)
        (.checked (request.refine reached.bindings))) fun produced =>
          yieldOne {produced with bindings := Subst.comp produced.bindings reached.bindings}) = _
  simp only [prepared_request_keeps_its_guards]

def runNonLate (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (operands : Operands Code World Fault Result)
    (reenter : Evaluate World Fault Result) (live : List TypeTerm) :
    Ordinary Code → Flow (Answer World) World Fault Result
  | .other expression => services.ordinary reenter live (.other expression)
  | .fixedData code => bind (operands reenter live code) fun packet =>
      readWorld fun session =>
        yieldOne ⟨row (unpackHead services.packPartial packet.head :: packet.actuals),
          session.world, packet.bindings, none⟩
  | .late code => services.ordinary reenter live (.late code)

/-- The prepared and dynamic cases enter the same evaluator. Only the
ordinary plan interpreter is supplied; typed guards and prepared head goals
remain those of the existing typed evaluator. -/
def install (services : MainlineTypedSearch.Services (Ordinary Code) World Fault Result)
    (runtime : Runtime World Fault Result) (operands : Operands Code World Fault Result) :
    MainlineTypedSearch.Services (Ordinary Code) World Fault Result :=
  withLate {services with ordinary := runNonLate services operands} fun reenter live code =>
    execute runtime services.packPartial (operands reenter live code)

end Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearch
