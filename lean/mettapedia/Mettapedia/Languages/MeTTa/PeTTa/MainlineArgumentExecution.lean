module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChains
public import Mettapedia.Logic.ConstraintTypes.TraceAnswers
public import Mettapedia.Logic.LP.ContextualGuardVariants

/-!
# Reached arguments of a PeTTa call

The body operand vector and the context used to group guard witnesses are
different. During translation the source can start the context again
when its previous result term is literally the empty expression. A
produced value cannot retroactively change the plan, and the old operand
is still passed to the body in either case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineArgumentExecution

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Bindings Chain Query ground heldAt)
open MainlineOpenChains (Candidate CandidateTrace Ready)

variable {World Fault Effect : Type}

/-- The context is stored from oldest to newest. The restart decision
belongs to the translated plan, not the reached values of its fields. -/
def seenPrefix (restart : Bool) (seen : List TypeTerm) : List TypeTerm :=
  if restart then [] else seen

def nextSeen (restart : Bool) (seen : List TypeTerm) (value : TypeTerm) : List TypeTerm := seenPrefix restart seen ++ [value]

theorem planned_empty_expression_restarts_seen (seen : List TypeTerm) (value : TypeTerm) :
    nextSeen true seen value = [value] := rfl

/-- A comparison of direct and grouped guard keys, not a premise that the
two translators always return identical traces. -/
theorem singleton_and_grouped_keys_agree {value : TypeTerm} {restart : Bool} {seen : List TypeTerm} {first second : Bindings}
    (locality : ContextualGuardVariants.Local value (seenPrefix restart seen) first second) :
    VariantMatching.sameVariant (σ := signature) [first.applyTerm value] [second.applyTerm value] = true ↔
      VariantMatching.sameVariant (σ := signature) ((nextSeen restart seen value).map first.applyTerm)
        ((nextSeen restart seen value).map second.applyTerm) = true := by
  simp only [VariantMatching.same_variant_iff, nextSeen]
  exact ContextualGuardVariants.focus_iff_appended_context locality

def chainGround (chain : Chain) : Bool := ground (MainlineOpenChains.chainShape chain)

inductive GuardMode where
  | direct
  | collectChains
  | collectVariants
  deriving DecidableEq

/-- These are the three reached argument guard clauses. Entry groundness
was computed before evaluation; the residual chain test is reached. -/
def guardMode (entryGround : Bool) (seen : List TypeTerm) (chains : List Chain) : GuardMode :=
  if seen.all ground then
    if entryGround || chains.all chainGround then .direct else .collectChains
  else .collectVariants

def firstOffer (trace : CandidateTrace Fault) : CandidateTrace Fault :=
  match trace with
  | .answer first _ => .answer first .done
  | other => other

def scan (type metatype : Query World Fault) (direct : Bool) (world : World)
    (live prior : List TypeTerm) (value : TypeTerm) : List Chain → CandidateTrace Fault
  | [] => .done
  | chain :: rest =>
    let here := MainlineOpenChains.advanceChain type metatype world live prior value chain
    (if direct then firstOffer here else here).append (scan type metatype direct world live prior value rest)

theorem non_direct_scan (type metatype : Query World Fault) (world : World)
    (live prior : List TypeTerm) (value : TypeTerm) (chains : List Chain) :
    scan type metatype false world live prior value chains =
      MainlineOpenChains.offers type metatype world live prior value chains := by
  induction chains with
  | nil => rfl
  | cons _ _ ih => simp [scan, MainlineOpenChains.offers, ih]

def finiteReady (mode : GuardMode) (live seen : List TypeTerm) (candidates : List Candidate) : List Ready :=
  match candidates with
  | [] => []
  | _ :: _ =>
    match mode with
    | .direct => [⟨seen, candidates.map Candidate.chain⟩]
    | .collectChains =>
      let copies := MainlineOpenChains.copyFrom (MainlineOpenChains.freshFloor live) candidates
      [⟨seen, MainlineOpenChains.uniqueChains seen (copies.map Candidate.chain)⟩]
    | .collectVariants => MainlineOpenChains.prepare live candidates

def finishGuard (mode : GuardMode) (live seen : List TypeTerm) (query : CandidateTrace Fault) : Trace Ready Fault Effect :=
  match query.terminalFault with
  | some error => .fault error
  | none => Trace.ofAnswers (finiteReady mode live seen query.answers)

theorem no_partial_findall {mode : GuardMode} {live seen : List TypeTerm} {query : CandidateTrace Fault}
    {error : Fault} (failed : query.terminalFault = some error) :
    (finishGuard mode live seen query : Trace Ready Fault Effect) = .fault error := by simp [finishGuard, failed]

theorem direct_keeps_residual_occurrences (live seen : List TypeTerm) (head : Candidate) (tail : List Candidate) :
    finiteReady .direct live seen (head :: tail) = [⟨seen, (head :: tail).map Candidate.chain⟩] := rfl

structure Frame (World : Type) where
  world : World
  live : List TypeTerm
  actuals : List TypeTerm
  seen : List TypeTerm
  restartSeen : Bool
  chains : List Chain
  bindings : Bindings

def Frame.refine (frame : Frame World) (world : World) (delta : Bindings) : Frame World :=
  ⟨world, frame.live.map delta.applyTerm, frame.actuals.map delta.applyTerm,
    frame.seen.map delta.applyTerm, frame.restartSeen,
    frame.chains.map (Chain.map delta.applyTerm), Subst.comp delta frame.bindings⟩

def Frame.support (frame : Frame World) : List TypeTerm :=
  frame.live ++ frame.actuals ++ frame.seen ++ frame.chains.map MainlineOpenChains.chainShape

structure Advanced (World : Type) where
  frame : Frame World
  delta : Bindings

def join (frame : Frame World) (seen : List TypeTerm) (value : TypeTerm) (restart : Bool) (ready : Ready) : Option (Advanced World) :=
  (MainlineOpenChains.enter seen ready).map fun joined =>
    let fresh := frame.refine frame.world joined.instantiation
    let updated :=
      { fresh with
        actuals := fresh.actuals ++ [joined.instantiation.applyTerm value]
        seen := joined.branch.seen
        restartSeen := restart
        chains := joined.branch.chains }
    ⟨updated, joined.instantiation⟩

theorem join_keeps_entire_operand_vector {frame : Frame World} {seen : List TypeTerm} {value : TypeTerm}
    {restart : Bool} {ready : Ready} {advanced : Advanced World} (step : join frame seen value restart ready = some advanced) :
    advanced.frame.actuals = (frame.actuals ++ [value]).map advanced.delta.applyTerm := by
  unfold join at step
  cases joined : MainlineOpenChains.enter seen ready with
  | none => simp [joined] at step
  | some entered =>
    simp only [joined, Option.map_some, Option.some.injEq] at step
    subst advanced
    simp [Frame.refine]

def check (type metatype : Query World Fault) (entryGround rememberSeen plannedEmpty : Bool) (frame : Frame World)
    (reserve : List TypeTerm) (value : TypeTerm) : Trace (Advanced World) Fault Effect :=
  let prior := if rememberSeen then seenPrefix frame.restartSeen frame.seen else []
  let seen := prior ++ [value]
  let mode := guardMode entryGround seen frame.chains
  let direct := match mode with | .direct => true | _ => false
  let live := frame.support ++ reserve ++ [value]
  let queried := scan type metatype direct frame.world live prior value frame.chains
  (finishGuard mode live seen queried).filterMap
    (join frame seen value (prior.isEmpty && plannedEmpty))

theorem check_appends_one_operand {type metatype : Query World Fault} {entryGround rememberSeen plannedEmpty : Bool}
    {frame : Frame World} {reserve : List TypeTerm} {value : TypeTerm} {checked : Advanced World}
    (present : checked ∈ (check (Effect := Effect) type metatype entryGround rememberSeen plannedEmpty frame reserve value).answers) :
    checked.frame.actuals.length = frame.actuals.length + 1 := by
  simp only [check, Trace.answers_filterMap] at present
  obtain ⟨_, _, joined⟩ := List.mem_filterMap.mp present
  rw [join_keeps_entire_operand_vector joined]
  simp

inductive Job where
  | captured (value : TypeTerm)
  | kept (expression : TypeTerm)
  | interpreted (expression : TypeTerm)

def Job.term : Job → TypeTerm
  | .captured value | .kept value | .interpreted value => value

def Job.map (f : TypeTerm → TypeTerm) : Job → Job
  | .captured value => .captured (f value)
  | .kept value => .kept (f value)
  | .interpreted value => .interpreted (f value)

def literalEmpty (job : Job) : Bool := decide (job.term = IndependentTypeOutput.row [])

def newJobs (entry : List Chain) (arguments : List TypeTerm) : List Job :=
  arguments.mapIdx fun position value => if heldAt entry position then .kept value else .interpreted value

/-- A binding refinement transports both the declaration types and the
operands without reconsidering the chosen delivery modes. -/
theorem newJobs_refine (entry : List Chain) (arguments : List TypeTerm)
    (change : TypeTerm → TypeTerm) :
    newJobs (entry.map (Chain.map change)) (arguments.map change) =
      (newJobs entry arguments).map (Job.map change) := by
  apply List.ext_getElem?
  intro i
  cases fact : arguments[i]? <;> cases mode : heldAt entry i <;>
    simp [newJobs, fact, mode, Job.map, MainlineOpenTypeGuard.held_from_entry_even_after_refinement]

/-- Exact criterion for consulting another declaration family for the
still pending worklist only. Changes at a consumed position do not
change that suffix, and differences at unsupplied positions do not
create jobs. This does not substitute new type guards for the old ones. -/
theorem pendingJobs_exact (entry reached : List Chain) (arguments : List TypeTerm) (used : Nat) :
    (newJobs entry arguments).drop used = (newJobs reached arguments).drop used ↔
      ∀ i, used ≤ i → i < arguments.length → heldAt entry i = heldAt reached i := by
  constructor
  · intro same i pending inside
    have at_ := congrArg (fun jobs : List Job => jobs[i - used]?) same
    have position : used + (i - used) = i := by omega
    simp only [List.getElem?_drop, position, newJobs, List.getElem?_mapIdx,
      List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] at at_
    cases first : heldAt entry i <;> cases second : heldAt reached i <;> simp [first, second] at at_ ⊢
  · intro same
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_drop, newJobs, List.getElem?_mapIdx]
    cases fact : arguments[used + j]? with
    | none => rfl
    | some value =>
      have inside := (List.getElem?_eq_some_iff.mp fact).choose
      rw [same (used + j) (by omega) inside]

structure Delivery (World : Type) where
  value : TypeTerm
  world : World
  bindings : Bindings

def checkDelivery (type metatype : Query World Fault) (entryGround rememberSeen plannedEmpty : Bool)
    (frame : Frame World) (reserved : List TypeTerm) (delivered : Delivery World) : Trace (Advanced World) Fault Effect :=
  let reached := frame.refine delivered.world delivered.bindings
  check type metatype entryGround rememberSeen plannedEmpty reached (reserved.map delivered.bindings.applyTerm) delivered.value

def nextBindings (pending : Bindings) (delivered : Delivery World) (checked : Advanced World) : Bindings :=
  Subst.comp checked.delta (Subst.comp delivered.bindings pending)

abbrev Evaluator (World Fault Effect : Type) := World → List TypeTerm → TypeTerm → Trace (Delivery World) Fault Effect

structure Operations (World Fault Effect : Type) where
  type : Query World Fault
  metatype : Query World Fault
  evaluate : Evaluator World Fault Effect
  /-- The singleton direct route groups only the value of the current guard. -/
  rememberSeen : Bool := true
  /-- A fact of the plan before any pending substitutions are applied. -/
  plannedEmpty : Job → Bool := literalEmpty

def deliver (operations : Operations World Fault Effect) (frame : Frame World) (reserve : List TypeTerm) :
    Job → Trace (Delivery World) Fault Effect
  | .captured value | .kept value => .answer ⟨value, frame.world, Subst.id signature⟩ .done
  | .interpreted expression => operations.evaluate frame.world (frame.support ++ reserve) expression

/-- Interpret each pending job in its threaded refinement while recursing
on the original worklist. Its delivery mode does not participate in that
substitution. -/
def consumeFrom (operations : Operations World Fault Effect) (entryGround : Bool) :
    List Job → Frame World → Bindings → Trace (Frame World) Fault Effect
  | [], frame, _ => .answer frame .done
  | job :: rest, frame, pending =>
    let reserve := rest.map fun later => pending.applyTerm later.term
    (deliver operations frame reserve (job.map pending.applyTerm)).bind fun delivered =>
      (checkDelivery operations.type operations.metatype entryGround operations.rememberSeen (operations.plannedEmpty job)
        frame reserve delivered).bind fun checked =>
        consumeFrom operations entryGround rest checked.frame (nextBindings pending delivered checked)

def consume (operations : Operations World Fault Effect) (entryGround : Bool) (frame : Frame World)
    (jobs : List Job) : Trace (Frame World) Fault Effect :=
  consumeFrom operations entryGround jobs frame (Subst.id signature)

/-- On captured values we never enter the argument's evaluator. Its type
service still reads the world reached at this completion. -/
theorem captured_delivery_no_eval (operations : Operations World Fault Effect) (frame : Frame World)
    (reserve : List TypeTerm) (value : TypeTerm) :
    deliver operations frame reserve (.captured value) = .answer ⟨value, frame.world, Subst.id signature⟩ .done := rfl

theorem captured_program_does_not_call_evaluator (operations : Operations World Fault Effect)
    (other : Evaluator World Fault Effect) (entryGround : Bool) (values : List TypeTerm) (frame : Frame World)
    (pending : Bindings) :
    consumeFrom operations entryGround (values.map Job.captured) frame pending =
      consumeFrom {operations with evaluate := other} entryGround (values.map Job.captured) frame pending := by
  induction values generalizing frame pending with
  | nil => rfl
  | cons value values ih =>
    simp only [List.map_cons, consumeFrom, Job.map, deliver, Trace.bind_answer, ih]

/-- The seen context can shrink; the operand vector of every successful
branch grows by one value per visited argument position. -/
theorem operand_count (operations : Operations World Fault Effect) (entryGround : Bool)
    (jobs : List Job) (frame : Frame World) (pending : Bindings) {result : Frame World}
    (present : result ∈ (consumeFrom operations entryGround jobs frame pending).answers) :
    result.actuals.length = frame.actuals.length + jobs.length := by
  induction jobs generalizing frame pending with
  | nil =>
    simp only [consumeFrom, Trace.answers, List.mem_singleton] at present
    subst result
    simp
  | cons job rest ih =>
    simp only [consumeFrom] at present
    obtain ⟨delivered, _, passed⟩ := Trace.mem_answers_of_bind present
    obtain ⟨checked, kept, restReached⟩ := Trace.mem_answers_of_bind passed
    have one := check_appends_one_operand kept
    have later := ih _ _ restReached
    simp only [Frame.refine, List.length_map] at one
    simp only [List.length_cons]
    omega

end Mettapedia.Languages.MeTTa.PeTTa.MainlineArgumentExecution
