module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedDispatch
public import Mettapedia.Languages.MeTTa.PeTTa.DispatchErrorScope

/-!
# Prepared and reached applications in one PeTTa evaluator

A prepared type-checked call uses its selected entry chains. An ordinary
plan can instead run its translated operands and only then select a live
predicate. Substituting a symbol for the head of that latter plan does not
turn it into a prepared type-checked call. In particular, a dynamic partial
return does not acquire the static translator's captured type evidence.

The operand service supplies reached vectors in discovery order, with the
world and binding refinement at each reach. This module specifies the call
boundary after that production, not the translation of operand goals or the
construction of their world stream across backtracking.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication

open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (TypeTerm named)
open IndependentTypeOutput (row)
open MainlineOpenTypeGuard (Bindings)
open MainlineCaptureEvidence (Carrier)
open MainlineOpenApplication (Answer Evaluation Exit Plan Source)
open MainlineReachedDispatch (Head Reduct Reduces Registry reduce)
open MainlineArgumentExecution (Delivery)
open DispatchErrorScope (caught)

variable {World Fault Effect Code : Type}

/-- The head and actuals already reflect the operand goals' bindings.
The accumulated caller refinement is transported, not applied again to
values which have already been read. -/
structure Reached (World : Type) where
  head : Head
  actuals : List TypeTerm
  world : World
  live : List TypeTerm
  bindings : Bindings

abbrev Calls (World Fault Effect : Type) :=
  World → List TypeTerm → String → List TypeTerm → Trace (Delivery World) (Exit World Fault) Effect

structure Runtime (World Fault Effect : Type) where
  registry : World → Registry
  predicate : Calls World Fault Effect
  languageRaise : Fault → Bool

def isRaise (languageRaise : Fault → Bool) : Exit World Fault → Bool
  | .source failed => languageRaise failed
  | .overapplication .. => true
  | .unfoldingLimit .. | .openDeclaration .. | .constraintDelay .. => false

def unpackHead (packPartial : Carrier → TypeTerm) : Head → TypeTerm
  | .term value => value
  | .captured base bound => packPartial ⟨unpackHead packPartial base, bound⟩

def publish (runtime : Runtime World Fault Effect) (packPartial : Carrier → TypeTerm)
    (reached : Reached World) : Reduct → Trace (Answer World) (Exit World Fault) Effect
  | .invoke name actuals =>
      (caught (isRaise runtime.languageRaise) (runtime.predicate reached.world (reached.live ++ actuals) name actuals)).map
        fun answer => ⟨answer.value, answer.world, Subst.comp answer.bindings reached.bindings, none⟩
  | .closure name actuals => .answer ⟨packPartial ⟨named name, actuals⟩, reached.world, reached.bindings, none⟩ .done
  | .excess name allowed «given» => .fault (.overapplication (named name) allowed «given»)
  | .data head actuals => .answer ⟨row (head :: actuals), reached.world, reached.bindings, none⟩ .done

abbrev OperandTrace (World Fault Effect : Type) := Trace (Reached World) (Exit World Fault) Effect
abbrev CallTrace (World Fault Effect : Type) := Trace (Answer World) (Exit World Fault) Effect

def dispatch (runtime : Runtime World Fault Effect) (packPartial : Carrier → TypeTerm)
    (reached : Reached World) : CallTrace World Fault Effect :=
  publish runtime packPartial reached (reduce (runtime.registry reached.world) reached.head reached.actuals)

def execute (runtime : Runtime World Fault Effect) (packPartial : Carrier → TypeTerm)
    (operands : OperandTrace World Fault Effect) : CallTrace World Fault Effect :=
  operands.bind (dispatch runtime packPartial)

/-- Source rules for the ordered execution. Each occurrence is classified at
its own reached world. A fault from head or operand construction has no
enclosing predicate handler. -/
inductive Runs (runtime : Runtime World Fault Effect) (packPartial : Carrier → TypeTerm) :
    OperandTrace World Fault Effect → CallTrace World Fault Effect → Prop where
  | complete : Runs runtime packPartial .done .done
  | operandFault (reason : Exit World Fault) : Runs runtime packPartial (.fault reason) (.fault reason)
  | operandEffect {operands : OperandTrace World Fault Effect} {calls : CallTrace World Fault Effect}
      (event : Effect) (rest : Runs runtime packPartial operands calls) :
      Runs runtime packPartial (.effect event operands) (.effect event calls)
  | reachedHead {reached : Reached World} {result : Reduct} {operands : OperandTrace World Fault Effect}
      {calls : CallTrace World Fault Effect}
      (selected : Reduces (runtime.registry reached.world) reached.head reached.actuals result)
      (rest : Runs runtime packPartial operands calls) :
      Runs runtime packPartial (.answer reached operands) ((publish runtime packPartial reached result).append calls)

theorem Runs.computed {runtime : Runtime World Fault Effect} {packPartial : Carrier → TypeTerm}
    {operands : OperandTrace World Fault Effect} {calls : CallTrace World Fault Effect}
    (source : Runs runtime packPartial operands calls) : execute runtime packPartial operands = calls := by
  induction source with
  | complete => rfl
  | operandFault _ => rfl
  | operandEffect event _ ih => exact congrArg (Trace.effect event) ih
  | reachedHead selected _ ih =>
      show (dispatch runtime packPartial _).append (execute runtime packPartial _) = _
      rw [dispatch, selected.computed, ih]

theorem execute_derives (runtime : Runtime World Fault Effect) (packPartial : Carrier → TypeTerm)
    (operands : OperandTrace World Fault Effect) : Runs runtime packPartial operands (execute runtime packPartial operands) := by
  induction operands with
  | done => exact .complete
  | fault reason => exact .operandFault reason
  | effect event _ ih => exact .operandEffect event ih
  | answer next _ ih => exact .reachedHead (MainlineReachedDispatch.reduce_derives _ next.head next.actuals) ih

theorem runs_iff (runtime : Runtime World Fault Effect) (packPartial : Carrier → TypeTerm)
    (operands : OperandTrace World Fault Effect) (calls : CallTrace World Fault Effect) :
    Runs runtime packPartial operands calls ↔ execute runtime packPartial operands = calls :=
  ⟨Runs.computed, fun h => h ▸ execute_derives runtime packPartial operands⟩

/-- Transporting a prepared dynamic plan needs the same predicate semantics
and the same facts about just the head actually reached at each occurrence.
It does not need equality of the ambient spaces or of their declarations. -/
theorem execute_registry_congr (runtime : Runtime World Fault Effect) (another : World → Registry)
    (packPartial : Carrier → TypeTerm) (operands : OperandTrace World Fault Effect)
    (agrees : ∀ reached ∈ operands.answers, ∀ name, reached.head.baseSymbol = some name →
      runtime.registry reached.world name = another reached.world name) :
    execute runtime packPartial operands = execute { runtime with registry := another } packPartial operands := by
  induction operands with
  | done | fault _ => rfl
  | effect event rest ih => exact congrArg (Trace.effect event) (ih agrees)
  | answer reached rest ih =>
      have reads := MainlineReachedDispatch.reduce_congr (runtime.registry reached.world) (another reached.world)
        reached.head reached.actuals (agrees reached List.mem_cons_self)
      show (dispatch runtime packPartial reached).append (execute runtime packPartial rest) =
        (dispatch { runtime with registry := another } packPartial reached).append
          (execute { runtime with registry := another } packPartial rest)
      rw [ih (fun vector mem => agrees vector (List.mem_cons_of_mem _ mem))]
      simp only [dispatch, reads]
      rfl

inductive Ordinary (Code : Type) where
  | other (expression : TypeTerm)
  | fixedData (code : Code)
  | late (code : Code)

structure Service (Code World Fault Effect : Type) where
  typed : Source World Fault Effect
  translateOrdinary : World → TypeTerm → Ordinary Code
  operandGoals : Evaluation World Fault Effect → World → List TypeTerm → Code → OperandTrace World Fault Effect
  runtime : Runtime World Fault Effect

def translate (service : Service Code World Fault Effect) (snapshot : World) (expression : TypeTerm) : Plan (Ordinary Code) :=
  MainlineOpenApplication.plan (service.typed.request snapshot expression) (fun _ => service.translateOrdinary snapshot expression)

def runOrdinary (service : Service Code World Fault Effect) (reenter : Evaluation World Fault Effect)
    (world : World) (live : List TypeTerm) : Ordinary Code → CallTrace World Fault Effect
  | .other expression => service.typed.ordinary world live expression
  | .fixedData code => (service.operandGoals reenter world live code).map fun reached =>
      ⟨row (unpackHead service.typed.packPartial reached.head :: reached.actuals), reached.world, reached.bindings, none⟩
  | .late code => execute service.runtime service.typed.packPartial (service.operandGoals reenter world live code)

def evaluate (service : Service Code World Fault Effect) : Nat → Evaluation World Fault Effect :=
  MainlineOpenApplication.evaluateWith service.typed (translate service) (runOrdinary service)

theorem late_plan_uses_reached_world (service : Service Code World Fault Effect)
    (reenter : Evaluation World Fault Effect) (world : World) (live : List TypeTerm) (code : Code)
    (reached : Reached World) (once : service.operandGoals reenter world live code = .answer reached .done) :
    MainlineOpenApplication.runPlan service.typed (runOrdinary service) reenter world live (.ordinary (.late code)) =
      publish service.runtime service.typed.packPartial reached
        (reduce (service.runtime.registry reached.world) reached.head reached.actuals) := by
  simp only [MainlineOpenApplication.runPlan, runOrdinary, once, execute, Trace.bind_answer, dispatch]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication
