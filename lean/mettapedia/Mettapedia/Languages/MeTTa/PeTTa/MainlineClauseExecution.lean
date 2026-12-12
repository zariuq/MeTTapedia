module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBodyPlanning
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication
public import Mettapedia.Machines.OrderedProtocol.Offers

/-!
# Executing prepared PeTTa equation bodies

One ordered search fixes the clause occurrence word at predicate entry.
Each clause opens a private namespace and jointly matches its compiled
formals, and its result if the caller supplies a destination. Goals run
as head constraints, body goals, and the optional resolved eta goal, in
that order. Retry restores the logical entry context, not the reached
world. An emitted body occurrence has already run these goals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol (Kernel done sequence execute alternatives execute_append)
open IntrinsicTypeFacts (signature TypeTerm named)
open IndependentTypeOutput (row)
open MainlineCaptureEvidence (Carrier)
open MainlineOpenTypeGuard (Bindings)
open MainlineOpenApplication (Exit BodyOccurrence)
open MainlineBodyPlanning (Clause formedSupport)
open FiniteUnificationBoundary (Delay Equations)

variable {Goal Resolved World Fault Effect Result : Type}

structure Session (World : Type) where
  world : World
  nextName : Nat

abbrev Reports (World Fault Effect : Type) := Trace (BodyOccurrence World) (Exit World Fault) Effect

structure Publication (World : Type) where
  value : TypeTerm
  world : World
  bindings : Bindings

abbrev Values (World Fault Effect : Type) := Trace (Publication World) (Exit World Fault) Effect
abbrev ClauseKernel (A World Fault Result : Type) := Kernel A (Session World) (Exit World Fault) Delay Result
abbrev Offers (A World Fault Result : Type) :=
  Mettapedia.Machines.OrderedProtocol.Offers.Producer A (Session World) (Exit World Fault) Delay Result

structure ProtocolServices (Goal Resolved World Fault Result : Type) where
  goal : (Nat → Nat) → Goal → ClauseKernel Bindings World Fault Result
  eta : (Nat → Nat) → Resolved → ClauseKernel Bindings World Fault Result
  packPartial : Carrier → TypeTerm

abbrev Services (Goal Resolved World Fault Effect : Type) :=
  ProtocolServices Goal Resolved World Fault (Values World Fault Effect)

def tailSupport (clause : Clause Goal Resolved) : List TypeTerm := match clause.exit with
  | .keep value => value.support
  | .eta _ arguments result _ => result :: arguments

def support (clause : Clause Goal Resolved) : List TypeTerm :=
  formedSupport clause.head clause.body ++ clause.addedFormals ++ tailSupport clause

def resultTerm (pack : Carrier → TypeTerm) (opening : Nat → Nat) (clause : Clause Goal Resolved) : TypeTerm :=
  match clause.exit with
  | .keep (.value term) => rename opening term
  | .keep (.closure name bound) => pack ⟨named name, bound.map (rename opening)⟩
  | .eta _ _ result _ => rename opening result

def headProblem (pack : Carrier → TypeTerm) (opening : Nat → Nat) (clause : Clause Goal Resolved)
    (actuals : List TypeTerm) (destination : Option TypeTerm) : Equations signature :=
  (row (clause.formals.map (rename opening)), row actuals) ::
    (destination.toList.map fun required => (resultTerm pack opening clause, required))

theorem entered_head_solves_the_joint_problem (fuel : Nat) (pack : Carrier → TypeTerm) (opening : Nat → Nat)
    (clause : Clause Goal Resolved) (actuals : List TypeTerm) (destination : Option TypeTerm) (bindings : Bindings)
    (matched : FiniteUnificationBoundary.check fuel (headProblem pack opening clause actuals destination) = .solved bindings) :
    Unifies bindings (headProblem pack opening clause actuals destination) :=
  (FiniteUnificationBoundary.solved_sound matched).1

theorem equally_opened_formal_names_remain_above_the_caller (first : Nat) (term : TypeTerm) (name : Nat)
    (present : name ∈ (rename (σ := signature) (first + ·) term).freeVars) : first ≤ name := by
  obtain ⟨old, _, equal⟩ := (StructuralTestRenaming.mem_freeVars_rename (σ := signature)).mp present
  change name = first + old at equal
  rw [equal]
  exact Nat.le_add_right _ _

theorem namespace_reserves_a_whole_clause (clause : Clause Goal Resolved) (first : Nat) (term : TypeTerm) (name : Nat)
    (used : term ∈ support clause) (present : name ∈ (rename (σ := signature) (first + ·) term).freeVars) :
    name < first + FiniteNameFloor.floor (σ := signature) id (support clause) := by
  obtain ⟨old, belongs, equal⟩ := (StructuralTestRenaming.mem_freeVars_rename (σ := signature)).mp present
  have within := FiniteNameFloor.below (σ := signature) (coordinate := id) used belongs
  change name = first + old at equal
  rw [equal]
  exact Nat.add_lt_add_left within _

def etaGoal (services : ProtocolServices Goal Resolved World Fault Result) (opening : Nat → Nat)
    (clause : Clause Goal Resolved) : ClauseKernel Bindings World Fault Result :=
  match clause.exit with
  | .keep _ => done
  | .eta _ _ _ resolved => services.eta opening resolved

def goals (services : ProtocolServices Goal Resolved World Fault Result) (opening : Nat → Nat)
    (clause : Clause Goal Resolved) : ClauseKernel Bindings World Fault Result :=
  sequence (execute (services.goal opening) (clause.head.prefixGoals ++ clause.body.goals)) (etaGoal services opening clause)

theorem goals_in_source_order (services : ProtocolServices Goal Resolved World Fault Result) (opening : Nat → Nat)
    (clause : Clause Goal Resolved) :
    goals services opening clause = sequence (execute (services.goal opening) clause.head.prefixGoals)
      (sequence (execute (services.goal opening) clause.body.goals) (etaGoal services opening clause)) := by
  rw [goals, execute_append, Mettapedia.Machines.OrderedProtocol.sequence_assoc]

structure Produced where
  value : TypeTerm
  bindings : Bindings

def runClause (fuel : Nat) (services : ProtocolServices Goal Resolved World Fault Result)
    (clause : Clause Goal Resolved) (actuals : List TypeTerm) (destination : Option TypeTerm) :
    ClauseKernel (Option Produced) World Fault Result :=
  fun _ success pending saved fault pause session =>
    let opening := fun localName => session.nextName + localName
    let allocated := {session with nextName := session.nextName + FiniteNameFloor.floor (σ := signature) id (support clause)}
    let result := resultTerm services.packPartial opening clause
    match FiniteUnificationBoundary.check fuel (headProblem services.packPartial opening clause actuals destination) with
    | .refused => pending allocated
    | .delayed reason => pause reason allocated
    | .solved bindings => goals services opening clause bindings
      (fun completed next reached => success (some ⟨completed.applyTerm result, completed⟩) next reached)
      pending saved fault pause allocated

def matchingHead (head : TypeTerm) (arity : Nat) (clause : Clause Goal Resolved) : Bool :=
  decide (head = named clause.head.name ∧ arity = clause.formals.length)

def enteredClauses (head : TypeTerm) (arity : Nat) (clauses : List (Clause Goal Resolved)) : List (Clause Goal Resolved) :=
  clauses.filter (matchingHead head arity)

theorem entered_at_compiled_arity (head : TypeTerm) (arity : Nat) (clauses : List (Clause Goal Resolved))
    (clause : Clause Goal Resolved) : clause ∈ enteredClauses head arity clauses ↔
      clause ∈ clauses ∧ head = named clause.head.name ∧ arity = clause.formals.length := by
  simp [enteredClauses, matchingHead]

/-- Equation-backed arities are the compiled inputs, not the source head
length. Native and pending registrations are separate registry facts. -/
def equationArities (head : TypeTerm) (clauses : List (Clause Goal Resolved)) : List Nat :=
  (clauses.filter fun clause => decide (head = named clause.head.name)).map fun clause => clause.formals.length

theorem an_equation_arity_has_an_entered_occurrence (head : TypeTerm) (arity : Nat) (clauses : List (Clause Goal Resolved)) :
    arity ∈ equationArities head clauses ↔ ∃ clause, clause ∈ enteredClauses head arity clauses := by
  constructor
  · intro exposed
    simp only [equationArities, List.mem_map, List.mem_filter, decide_eq_true_eq] at exposed
    obtain ⟨clause, ⟨listed, headAgrees⟩, arityAgrees⟩ := exposed
    exact ⟨clause, (entered_at_compiled_arity head arity clauses clause).mpr ⟨listed, headAgrees, arityAgrees.symm⟩⟩
  · rintro ⟨clause, entered⟩
    obtain ⟨listed, headAgrees, arityAgrees⟩ := (entered_at_compiled_arity head arity clauses clause).mp entered
    simp only [equationArities, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨clause, ⟨listed, headAgrees⟩, arityAgrees.symm⟩

def initialNames (head : TypeTerm) (live actuals : List TypeTerm) (destination : Option TypeTerm) : Nat :=
  FiniteNameFloor.floor (σ := signature) id (head :: (live ++ actuals ++ destination.toList))

/-- Selection occurs once, when entering the producer. Retrying receives the
reached session but uses this saved clause word, not a second selection.
The caller retry is the predicate's cut boundary. -/
def offer (fuel : Nat) (services : ProtocolServices Goal Resolved World Fault Result)
    (visible : World → List (Clause Goal Resolved)) (live : List TypeTerm) (head : TypeTerm)
    (actuals : List TypeTerm) (destination : Option TypeTerm) : Offers (Publication World) World Fault Result :=
  fun success pending _saved fault pause session =>
    let frame := {session with nextName := max session.nextName (initialNames head live actuals destination)}
    let scheduled := alternatives ((enteredClauses head actuals.length (visible session.world)).map
      (fun clause => runClause fuel services clause actuals destination))
    scheduled none
      (fun offered retry reached => match offered with
        | some packet => success ⟨packet.value, reached.world, packet.bindings⟩ retry reached
        | none => retry reached)
      pending pending fault pause frame

def run (fuel : Nat) (services : Services Goal Resolved World Fault Effect)
    (clauses : List (Clause Goal Resolved)) (world : World) (live : List TypeTerm)
    (head : TypeTerm) (actuals : List TypeTerm) (destination : Option TypeTerm) : Values World Fault Effect :=
  Mettapedia.Machines.OrderedProtocol.Offers.observe (fun value _ => value)
    (fun stopped reached => .constraintDelay reached.world stopped)
    (offer fuel services (fun _ => clauses) live head actuals destination) ⟨world, 0⟩

def Publication.body (published : Publication World) : BodyOccurrence World :=
  ⟨.value published.value, published.world, published.bindings⟩

def Publication.delivery (published : Publication World) : MainlineArgumentExecution.Delivery World :=
  ⟨published.value, published.world, published.bindings⟩

def enter (fuel : Nat) (services : Services Goal Resolved World Fault Effect)
    (clauses : List (Clause Goal Resolved)) (world : World) (live : List TypeTerm)
    (head : TypeTerm) (actuals : List TypeTerm) (destination : Option TypeTerm) : Reports World Fault Effect :=
  (run fuel services clauses world live head actuals destination).map Publication.body

/-- The typed application boundary requests body occurrences with a fresh
destination and checks the results from that invocation, without evaluating
their syntax a second time. The clause word is chosen at predicate entry. -/
def service (fuel : Nat) (services : Services Goal Resolved World Fault Effect)
    (visible : World → List (Clause Goal Resolved)) :
    World → List TypeTerm → TypeTerm → List TypeTerm → Reports World Fault Effect :=
  fun world live head actuals => enter fuel services (visible world) world live head actuals none

/-- Dynamic dispatch chooses its own argument policy and catcher, then enters
exactly the same prepared clause occurrences as a checked call. -/
def predicate (fuel : Nat) (services : Services Goal Resolved World Fault Effect)
    (visible : World → List (Clause Goal Resolved)) :
    World → List TypeTerm → String → List TypeTerm → Trace (MainlineArgumentExecution.Delivery World) (Exit World Fault) Effect :=
  fun world live head actuals => (run fuel services (visible world) world live (named head) actuals none).map Publication.delivery

theorem the_typed_body_service_publishes_completed_values (fuel : Nat) (services : Services Goal Resolved World Fault Effect)
    (visible : World → List (Clause Goal Resolved)) (world : World) (live : List TypeTerm) (head : TypeTerm) (actuals : List TypeTerm) :
    (service fuel services visible world live head actuals).AllAnswers
      (fun delivered => match delivered.reply with | .value _ => true | .expression _ => false) := by
  unfold service enter
  generalize run fuel services (visible world) world live head actuals none = trace
  induction trace <;> simp_all [Trace.map, Trace.AllAnswers, Publication.body]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution
