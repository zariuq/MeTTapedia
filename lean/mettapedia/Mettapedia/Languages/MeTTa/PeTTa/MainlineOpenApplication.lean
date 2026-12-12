module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineArgumentExecution
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineCaptureEvidence
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenOutput
public import Mettapedia.Logic.LP.FiniteUnificationBoundary

/-!
# Recursive PeTTa applications with captured type evidence

The reached call selects one entry family and one argument delivery plan.
Captured operands are values. Eligible evidence reuses those values and
their solved declaration chains, without a second evaluation or a second
type query on the captured prefix. New operands and a selected body may
enter the same evaluator recursively. The source still owns head
resolution, ordinary evaluation, and the bodies it offers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Bindings Chain Query)
open MainlineCaptureEvidence (Carrier Evidence)
open MainlineArgumentExecution (Frame Operations Job chainGround newJobs consumeFrom)

variable {World Fault Effect Ordinary Code : Type}

inductive Phase where
  | saturated
  | undersaturated
  | overapplied
  deriving DecidableEq

/-- A call site supplies its own test for entering the exact predicate.
When that test is blocked, even an equal registered arity can satisfy the
partial condition. The translator's known-head route never has that overlap. -/
def classifyWith (exactCall : Bool) (callable : List Nat) (argumentCount : Nat) : Phase :=
  if exactCall then .saturated
  else if callable.isEmpty || callable.any (fun arity => decide (argumentCount ≤ arity)) then .undersaturated
  else .overapplied

def classify (callable : List Nat) (argumentCount : Nat) : Phase :=
  classifyWith (callable.contains argumentCount) callable argumentCount

def allowedArities (callable : List Nat) : List Nat :=
  (callable.mergeSort (fun first second => decide (first ≤ second))).eraseDups

theorem classifyWith_saturated_iff (exactCall : Bool) (callable : List Nat) (count : Nat) :
    classifyWith exactCall callable count = .saturated ↔ exactCall = true := by
  cases exactCall
  · simp only [classifyWith, Bool.false_eq_true, ite_false]
    split <;> simp
  · simp [classifyWith]

theorem classifyWith_partial_iff (exactCall : Bool) (callable : List Nat) (count : Nat) :
    classifyWith exactCall callable count = .undersaturated ↔
      exactCall = false ∧ (callable = [] ∨ ∃ arity ∈ callable, count ≤ arity) := by
  cases exactCall <;> simp [classifyWith, List.any_eq_true, Bool.or_eq_true]
  tauto

theorem classifyWith_excess_iff (exactCall : Bool) (callable : List Nat) (count : Nat) :
    classifyWith exactCall callable count = .overapplied ↔
      exactCall = false ∧ callable ≠ [] ∧ ∀ arity ∈ callable, arity < count := by
  cases exactCall <;> simp [classifyWith, List.any_eq_true, Bool.or_eq_true, not_le]

theorem saturated_iff (callable : List Nat) (count : Nat) :
    classify callable count = .saturated ↔ count ∈ callable := by
  simp [classify, classifyWith_saturated_iff]

inductive GuardRoute where
  | direct
  | grouped
  deriving DecidableEq

/-- When `prepared` is present, the declarations are the family selected by
translation. Otherwise they are an already-decoded inventory that still
needs the arity test. Input arities do not count the result argument. -/
structure Request where
  callee : Carrier
  fromPartial : Bool
  evidence : Option Evidence
  supplied : List TypeTerm
  callable : List Nat
  declarations : List Chain
  prepared : Option GuardRoute := none

def Request.count (request : Request) : Nat := request.callee.bound.length + request.supplied.length
def Request.phase (request : Request) : Phase := classify request.callable request.count
def Request.allowedArities (request : Request) : List Nat := MainlineOpenApplication.allowedArities request.callable

def Request.entry (request : Request) : List Chain :=
  match request.prepared with
  | some _ => request.declarations
  | none => request.declarations.filter fun chain =>
      decide (request.count ≤ chain.parameters.length) &&
        (request.phase != .saturated || chain.parameters.length == request.count)

theorem saturated_candidate_entry_iff {request : Request} (unplanned : request.prepared = none)
    (saturated : request.phase = .saturated) (chain : Chain) :
    chain ∈ request.entry ↔ chain ∈ request.declarations ∧ chain.parameters.length = request.count := by
  simp only [Request.entry, unplanned, List.mem_filter, saturated, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, h.2.symm.le, h.2⟩⟩

/-- The direct translator is selected only for a non-partial saturated
application with exactly one ground declaration. -/
def Request.direct (request : Request) : Bool :=
  match request.prepared with
  | some .direct => true
  | some .grouped => false
  | none => !request.fromPartial && request.phase == .saturated &&
      match request.entry with | [chain] => chainGround chain | _ => false

def Request.remaining (request : Request) : List Chain :=
  MainlineCaptureEvidence.tailAt request.callee.bound.length request.entry

/-- Head production refines the values passed to a plan but not the selected
entry family or the translation-time direct/grouped choice. -/
def Request.refine (request : Request) (bindings : Bindings) : Request :=
  { request with
    callee := request.callee.map bindings.applyTerm
    evidence := request.evidence.map (Evidence.map bindings.applyTerm)
    supplied := request.supplied.map bindings.applyTerm
    declarations := request.declarations.map (Chain.map bindings.applyTerm) }

theorem Request.refine_count (request : Request) (changes : Bindings) : (request.refine changes).count = request.count := by
  simp [Request.count, Request.refine, PartialApplicationExpansion.Partial.map]

theorem Request.refine_phase (request : Request) (changes : Bindings) : (request.refine changes).phase = request.phase := by
  simp only [Request.phase, Request.refine_count]
  rfl

def initial (request : Request) (world : World) (live : List TypeTerm) : Frame World :=
  ⟨world, request.callee.base :: (live ++ request.supplied), [], [], true, request.entry, Subst.id signature⟩

def withEvidence (start : Frame World) (captured : Carrier) (available : MainlineOpenChains.Ready) (restart : Bool) : Frame World :=
  {start with actuals := captured.bound, seen := available.seen, restartSeen := restart, chains := available.chains}

def prelude (ops : Operations World Fault Effect) (request : Request) (world : World) (live : List TypeTerm) :
    Trace (Frame World) Fault Effect :=
  let start := initial request world live
  match MainlineCaptureEvidence.choose request.callee request.remaining request.evidence with
  | .refuse => .done
  | .reuse available restart => .answer (withEvidence start request.callee available restart) .done
  | .recheck values => consumeFrom ops (request.entry.all chainGround) (values.map Job.captured) start (Subst.id signature)

theorem reuse_skips_every_captured_query (ops : Operations World Fault Effect) (request : Request)
    (world : World) (live : List TypeTerm) (evidence : Evidence)
    (available : request.evidence = some evidence) (identical : evidence.carrier = request.callee)
    (nonempty : MainlineCaptureEvidence.selectChains request.remaining evidence.chains ≠ []) :
    prelude ops request world live = .answer (withEvidence (initial request world live) request.callee
      ⟨evidence.seen, MainlineCaptureEvidence.selectChains request.remaining evidence.chains⟩ evidence.restartSeen) .done := by
  simp only [prelude, available, MainlineCaptureEvidence.eligible_reuses_original_refinements identical nonempty]

theorem eligible_but_empty_does_not_recheck (ops : Operations World Fault Effect) (request : Request)
    (world : World) (live : List TypeTerm) (evidence : Evidence)
    (available : request.evidence = some evidence) (identical : evidence.carrier = request.callee)
    (empty : MainlineCaptureEvidence.selectChains request.remaining evidence.chains = []) :
    prelude ops request world live = .done := by
  simp only [prelude, available, MainlineCaptureEvidence.empty_eligible_evidence_refuses identical empty]

theorem prelude_does_not_evaluate_captured_expressions (ops : Operations World Fault Effect)
    (other : MainlineArgumentExecution.Evaluator World Fault Effect) (request : Request) (world : World)
    (live : List TypeTerm) : prelude ops request world live = prelude {ops with evaluate := other} request world live := by
  unfold prelude
  cases MainlineCaptureEvidence.choose request.callee request.remaining request.evidence with
  | refuse | reuse _ _ => rfl
  | recheck values => exact MainlineArgumentExecution.captured_program_does_not_call_evaluator _ _ _ _ _ _

theorem prelude_operand_count (ops : Operations World Fault Effect) (request : Request) (world : World)
    (live : List TypeTerm) {frame : Frame World} (present : frame ∈ (prelude ops request world live).answers) :
    frame.actuals.length = request.callee.bound.length := by
  unfold prelude at present
  cases selected : MainlineCaptureEvidence.choose request.callee request.remaining request.evidence with
  | refuse => simp [selected, Trace.answers] at present
  | reuse available restart =>
    simp only [selected, Trace.answers, List.mem_singleton] at present
    subst frame
    rfl
  | recheck values =>
    simp only [selected] at present
    have seen := MainlineArgumentExecution.operand_count _ _ _ _ _ present
    simpa [initial, MainlineCaptureEvidence.recheck_uses_the_carriers_values selected] using seen

def arguments (ops : Operations World Fault Effect) (request : Request) (world : World) (live : List TypeTerm) :
    Trace (Frame World) Fault Effect :=
  let profile := {ops with rememberSeen := !request.direct}
  (prelude profile request world live).bind fun reached =>
    consumeFrom profile (request.entry.all chainGround) (newJobs request.remaining request.supplied) reached reached.bindings

theorem reached_arguments_have_the_requested_arity (ops : Operations World Fault Effect) (request : Request)
    (world : World) (live : List TypeTerm) {frame : Frame World} (present : frame ∈ (arguments ops request world live).answers) :
    frame.actuals.length = request.count := by
  simp only [arguments] at present
  obtain ⟨captured, here, after⟩ := Trace.mem_answers_of_bind present
  have old := prelude_operand_count _ _ _ _ here
  have new := MainlineArgumentExecution.operand_count _ _ _ _ _ after
  simpa [Request.count, MainlineArgumentExecution.newJobs, old] using new

inductive Exit (World Fault : Type) where
  | source (failure : Fault)
  | overapplication (head : TypeTerm) (allowed : List Nat) («given» : Nat)
  | unfoldingLimit (world : World) (expression : TypeTerm)
  | openDeclaration (world : World) (declaration : TypeTerm)
  | constraintDelay (world : World) (reason : FiniteUnificationBoundary.Delay)

structure Answer (World : Type) where
  value : TypeTerm
  world : World
  bindings : Bindings
  evidence : Option Evidence

inductive BodyReply where
  | value (value : TypeTerm)
  | expression (body : TypeTerm)

structure BodyOccurrence (World : Type) where
  reply : BodyReply
  world : World
  bindings : Bindings

abbrev Evaluation (World Fault Effect : Type) :=
  World → List TypeTerm → TypeTerm → Trace (Answer World) (Exit World Fault) Effect

structure Source (World Fault Effect : Type) where
  request : World → TypeTerm → Option Request
  ordinary : Evaluation World Fault Effect
  type : Query World (Exit World Fault)
  metatype : Query World (Exit World Fault)
  enterBody : World → List TypeTerm → TypeTerm → List TypeTerm → Trace (BodyOccurrence World) (Exit World Fault) Effect
  packPartial : Carrier → TypeTerm
  plannedEmpty : Job → Bool := MainlineArgumentExecution.literalEmpty

def operations (source : Source World Fault Effect) (reenter : Evaluation World Fault Effect) :
    Operations World (Exit World Fault) Effect :=
  ⟨source.type, source.metatype, fun world live expression => (reenter world live expression).map fun answer =>
    ⟨answer.value, answer.world, answer.bindings⟩, true, source.plannedEmpty⟩

def partialAnswer (packPartial : Carrier → TypeTerm) (head : TypeTerm) (frame : Frame World) : Answer World :=
  let carrier : Carrier := ⟨frame.bindings.applyTerm head, frame.actuals⟩
  ⟨packPartial carrier, frame.world, frame.bindings, some ⟨carrier, frame.seen, frame.chains, frame.restartSeen⟩⟩

theorem partial_preserves_operand_and_chain_identity (packPartial : Carrier → TypeTerm) (head : TypeTerm)
    (frame : Frame World) :
    (partialAnswer packPartial head frame).evidence.map (fun available => (available.carrier.bound, available.chains)) =
      some (frame.actuals, frame.chains) := rfl

def returnWith (type metatype : Query World (Exit World Fault)) (request : Request) (frame : Frame World) (value : TypeTerm) :
    Trace (Answer World) (Exit World Fault) Effect :=
  let reply : MainlineOpenOutput.Reply := ⟨value, if request.direct then [] else frame.seen⟩
  let candidates := MainlineOpenOutput.offers type metatype frame.world frame.support reply frame.chains
  let check := MainlineOpenOutput.needsCheck request.entry
  (MainlineOpenOutput.publish check reply candidates).filterMap fun selected =>
    let copied := if check && !reply.isClosed then
      selected.map (rename (Nat.pair (MainlineOpenChains.freshFloor (frame.support ++ reply.tuple))))
      else selected
    (MainlineOpenChains.rejoin reply.tuple copied.tuple).map fun refinement =>
      ⟨refinement.applyTerm value, frame.world, Subst.comp refinement frame.bindings, none⟩

def checkedReturn (source : Source World Fault Effect) (request : Request) (frame : Frame World) (value : TypeTerm) :
    Trace (Answer World) (Exit World Fault) Effect := returnWith source.type source.metatype request frame value

def enteredBody (source : Source World Fault Effect) (reenter : Evaluation World Fault Effect)
    (request : Request) (prepared : Frame World) : Trace (Answer World) (Exit World Fault) Effect :=
  (source.enterBody prepared.world prepared.support (prepared.bindings.applyTerm request.callee.base) prepared.actuals).bind fun occurrence =>
    let reached := prepared.refine occurrence.world occurrence.bindings
    match occurrence.reply with
    | .value value => checkedReturn source request reached value
    | .expression expression =>
      (reenter occurrence.world reached.support expression).bind fun answer =>
        checkedReturn source request (reached.refine answer.world answer.bindings) answer.value

def invoke (source : Source World Fault Effect) (reenter : Evaluation World Fault Effect) (request : Request)
    (world : World) (live : List TypeTerm) : Trace (Answer World) (Exit World Fault) Effect :=
  match request.phase with
  | .overapplied => .fault (.overapplication request.callee.base request.allowedArities request.count)
  | .undersaturated => (arguments (operations source reenter) request world live).map
      (partialAnswer source.packPartial request.callee.base)
  | .saturated => (arguments (operations source reenter) request world live).bind (enteredBody source reenter request)

theorem overapplication_does_not_visit_arguments (source : Source World Fault Effect)
    (reenter : Evaluation World Fault Effect) (request : Request) (world : World) (live : List TypeTerm)
    (wrongArity : request.phase = .overapplied) :
    invoke source reenter request world live = .fault (.overapplication request.callee.base request.allowedArities request.count) := by
  simp [invoke, wrongArity]

theorem undersaturation_does_not_invoke_a_body (source : Source World Fault Effect)
    (reenter : Evaluation World Fault Effect) (request : Request) (world : World) (live : List TypeTerm)
    (partialCall : request.phase = .undersaturated) :
    invoke source reenter request world live = (arguments (operations source reenter) request world live).map
        (partialAnswer source.packPartial request.callee.base) := by simp [invoke, partialCall]

inductive Plan (Ordinary : Type) where
  | checked (request : Request)
  | checkedAfter (head : Ordinary) (request : Request)
  | ordinary (code : Ordinary)
  | refused
  | suspendedDeclaration (declaration : TypeTerm)

/-- A typed request with no entry chain falls through to the translated
ordinary plan. Failure *after* entering a nonempty family never falls back. -/
def plan (request : Option Request) (ordinary : Unit → Ordinary) : Plan Ordinary :=
  match request with
  | none => .ordinary (ordinary ())
  | some request => if request.entry.isEmpty then .ordinary (ordinary ()) else .checked request

abbrev RunOrdinary (Code World Fault Effect : Type) :=
  Evaluation World Fault Effect → World → List TypeTerm → Code → Trace (Answer World) (Exit World Fault) Effect

/-- Execute a previously chosen plan. A reached name does not authorize
choosing a different plan. -/
def runPlan (source : Source World Fault Effect) (runOrdinary : RunOrdinary Code World Fault Effect)
    (reenter : Evaluation World Fault Effect) (world : World) (live : List TypeTerm) :
    Plan Code → Trace (Answer World) (Exit World Fault) Effect
  | .checked request => invoke source reenter request world live
  | .checkedAfter head request => (runOrdinary reenter world live head).bind fun reached =>
      (invoke source reenter (request.refine reached.bindings) reached.world (live.map reached.bindings.applyTerm)).map
        fun result => { result with bindings := Subst.comp result.bindings reached.bindings }
  | .ordinary code => runOrdinary reenter world live code
  | .refused => .done
  | .suspendedDeclaration declaration => .fault (.openDeclaration world declaration)

theorem excess_after_head_preserves_head_search (source : Source World Fault Effect)
    (runOrdinary : RunOrdinary Code World Fault Effect) (reenter : Evaluation World Fault Effect)
    (world : World) (live : List TypeTerm) (head : Code) (request : Request) (excess : request.phase = .overapplied) :
    runPlan source runOrdinary reenter world live (.checkedAfter head request) =
      (runOrdinary reenter world live head).bind (fun reached =>
        .fault (.overapplication (reached.bindings.applyTerm request.callee.base) request.allowedArities request.count)) := by
  simp only [runPlan]
  apply congrArg (fun continuation => (runOrdinary reenter world live head).bind continuation)
  funext reached
  rw [invoke, Request.refine_phase, excess]
  change Trace.fault _ = Trace.fault _
  rw [Request.refine_count]
  rfl

abbrev Translation (Code World Fault Effect : Type) :=
  World → TypeTerm → Trace (Plan Code) (Exit World Fault) Effect

def evaluateSelections (source : Source World Fault Effect) (translate : Translation Code World Fault Effect)
    (runOrdinary : RunOrdinary Code World Fault Effect) : Nat → Evaluation World Fault Effect
  | 0, world, _, expression => .fault (.unfoldingLimit world expression)
  | depth + 1, world, live, expression =>
    (translate world expression).bind (runPlan source runOrdinary (evaluateSelections source translate runOrdinary depth) world live)

def evaluateWith (source : Source World Fault Effect) (translate : World → TypeTerm → Plan Code)
    (runOrdinary : RunOrdinary Code World Fault Effect) : Nat → Evaluation World Fault Effect :=
  evaluateSelections source (fun world expression => .answer (translate world expression) .done) runOrdinary

def evaluate (source : Source World Fault Effect) : Nat → Evaluation World Fault Effect :=
  evaluateWith source (fun world expression => plan (source.request world expression) (fun _ => expression))
    (fun _ => source.ordinary)

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication
