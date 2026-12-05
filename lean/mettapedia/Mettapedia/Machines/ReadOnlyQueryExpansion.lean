module

public import Mettapedia.Machines.ReadOnlyQueryDemand
public import Mettapedia.Machines.QueryState

/-!
# Demand-preserving expansion of read services

A high-level read may itself be a finite adaptive query of lower-level
observations. Expansion substitutes that query at the actual read position.
An unfinished service aborts the query there, distinctly from a completed
negative reply. Unread services are never executed or included in the
certificate.

The independent high-level partial interpreter is `demand`. Its replies are
the completed results of the lower-level services. Expansion has the same
answer, and its lower-level certificate is exactly the concatenation of the
service certificates selected by that high-level execution, in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQueryExpansion

open ReadOnlyQuery ReadOnlyQueryDemand

variable {Key Reply PrimitiveKey PrimitiveReply Answer : Type}

/-- Replace each reached request by its own adaptive query. Unlike the
partial expansion below, every reply is a value of the original answer
sort, including a complete negative reply. -/
def substitute (service : Key → Program PrimitiveKey PrimitiveReply Reply) :
    Program Key Reply Answer → Program PrimitiveKey PrimitiveReply Answer
  | .pure answer => .pure answer
  | .read key next => bind (service key) fun reply => substitute service (next reply)

theorem substitute_observation (store : PrimitiveKey → PrimitiveReply)
    (service : Key → Program PrimitiveKey PrimitiveReply Reply) (program : Program Key Reply Answer) :
    let outer := run (fun key => (run store (service key)).answer) program
    run store (substitute service program) =
      ⟨outer.answer, outer.reads.flatMap (fun read => (run store (service read.1)).reads)⟩ := by
  induction program with
  | pure answer => rfl
  | read key next ih =>
    simp only [substitute, run_bind, run, List.flatMap_cons, ih]

def expand (service : Key → Program PrimitiveKey PrimitiveReply (Option Reply)) :
    Program Key Reply Answer → Program PrimitiveKey PrimitiveReply (Option Answer)
  | .pure answer => .pure (some answer)
  | .read key next => bind (service key) fun
      | none => .pure none
      | some reply => expand service (next reply)

def replies (store : PrimitiveKey → PrimitiveReply)
    (service : Key → Program PrimitiveKey PrimitiveReply (Option Reply)) : Key → Option Reply :=
  fun key => (run store (service key)).answer

def flatten (store : PrimitiveKey → PrimitiveReply)
    (service : Key → Program PrimitiveKey PrimitiveReply (Option Reply))
    (reads : ReadOnlyQuery.Reads Key (Option Reply)) : ReadOnlyQuery.Reads PrimitiveKey PrimitiveReply :=
  reads.flatMap fun read => (run store (service read.1)).reads

theorem expansion_answer (store : PrimitiveKey → PrimitiveReply)
    (service : Key → Program PrimitiveKey PrimitiveReply (Option Reply))
    (program : Program Key Reply Answer) :
    (run store (expand service program)).answer =
      (run (replies store service) (demand program)).answer := by
  induction program with
  | pure answer => rfl
  | read key next ih =>
      simp only [expand, run_bind, demand, run, replies]
      cases result : (run store (service key)).answer with
      | none => rfl
      | some reply => exact ih reply

theorem expansion_reads (store : PrimitiveKey → PrimitiveReply)
    (service : Key → Program PrimitiveKey PrimitiveReply (Option Reply))
    (program : Program Key Reply Answer) :
    (run store (expand service program)).reads =
      flatten store service (run (replies store service) (demand program)).reads := by
  induction program with
  | pure answer => rfl
  | read key next ih =>
      simp only [expand, run_bind, demand, run, replies]
      cases result : (run store (service key)).answer with
      | none => simp [flatten, run]
      | some reply =>
          simpa only [flatten, List.flatMap_cons] using
            (congrArg (fun tail => (run store (service key)).reads ++ tail) (ih reply))

/-- Validating the expanded primitive certificate is sufficient. No
high-level inference result is retained as an unexplained atomic read. -/
theorem expanded_replay (before after : PrimitiveKey → PrimitiveReply)
    (service : Key → Program PrimitiveKey PrimitiveReply (Option Reply))
    (program : Program Key Reply Answer)
    (agrees : Agrees after (run before (expand service program)).reads) :
    run after (expand service program) = run before (expand service program) :=
  run_eq_of_agrees before after (expand service program) agrees

theorem successful_demand_reads_some (available : Key → Option Reply)
    (program : Program Key Reply Answer)
    (success : (run available (demand program)).answer ≠ none) :
    ∀ read ∈ (run available (demand program)).reads, ∃ reply, read.2 = some reply := by
  induction program with
  | pure answer => intro read member; cases member
  | read key next ih =>
      cases found : available key with
      | none => simp [demand, run, found] at success
      | some reply =>
          have later : (run available (demand (next reply))).answer ≠ none := by
            simpa [demand, run, found] using success
          intro read member
          simp only [demand, run, found, List.mem_cons] at member
          rcases member with rfl | member
          · exact ⟨reply, rfl⟩
          · exact ih reply later read member

variable {State : Type}

/-- Substitute a subquery at the state reached by the preceding subquery.
Even an unfinished response returns its reached state. -/
def expandState (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State)) :
    Program Key Reply Answer → State → Program PrimitiveKey PrimitiveReply (Option Answer × State)
  | .pure answer, state => .pure (some answer, state)
  | .read key next, state => bind (service state key) fun
      | (none, reached) => .pure (none, reached)
      | (some reply, reached) => expandState service (next reply) reached

def stateReplies (store : PrimitiveKey → PrimitiveReply)
    (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State)) :
    State → Key → Option Reply × State := fun state key => (run store (service state key)).answer

def flattenState (store : PrimitiveKey → PrimitiveReply)
    (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State)) :
    State → Reads Key (Option Reply) → Reads PrimitiveKey PrimitiveReply
  | _, [] => []
  | state, (key, _) :: rest =>
      let head := run store (service state key)
      head.reads ++ flattenState store service head.answer.2 rest

theorem state_expansion_answer (store : PrimitiveKey → PrimitiveReply)
    (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State))
    (program : Program Key Reply Answer) (initial : State) :
    (run store (expandState service program initial)).answer =
      let high := QueryState.run (stateReplies store service) (demand program) initial
      (high.answer, high.state) := by
  induction program generalizing initial with
  | pure answer => rfl
  | read key next ih =>
    simp only [expandState, run_bind, demand, QueryState.run, stateReplies]
    generalize evaluated : (run store (service initial key)).answer = response
    obtain ⟨reply, reached⟩ := response
    cases reply with
    | none => rfl
    | some reply => exact ih reply reached

theorem state_expansion_reads (store : PrimitiveKey → PrimitiveReply)
    (service : State → Key → Program PrimitiveKey PrimitiveReply (Option Reply × State))
    (program : Program Key Reply Answer) (initial : State) :
    (run store (expandState service program initial)).reads =
      flattenState store service initial (QueryState.run (stateReplies store service) (demand program) initial).reads := by
  induction program generalizing initial with
  | pure answer => rfl
  | read key next ih =>
    simp only [expandState, run_bind, demand, QueryState.run, stateReplies, flattenState]
    generalize evaluated : (run store (service initial key)).answer = response
    obtain ⟨reply, reached⟩ := response
    cases reply with
    | none => simp [run, QueryState.run, flattenState]
    | some reply =>
      exact congrArg (fun later => (run store (service initial key)).reads ++ later) (ih reply reached)

namespace Controls

def child : Nat → Program Nat Bool (Option Bool)
  | 0 => .read 10 fun value => .pure (some value)
  | _ => .read 20 fun _ => .pure none

def branch : Program Nat Bool Nat :=
  .read 0 fun take => if take then .pure 7 else .read 1 fun _ => .pure 8

theorem held_branch_never_requests_unfinished_child :
    (run (fun _ => true) (expand child branch)).answer = some 7 ∧
    (run (fun _ => true) (expand child branch)).reads = [(10, true)] := by cbv

theorem demanded_unfinished_child_stops_with_its_reads :
    (run (fun _ => false) (expand child branch)).answer = none ∧
    (run (fun _ => false) (expand child branch)).reads = [(10, false), (20, false)] := by cbv

theorem completed_false_is_not_unfinished :
    (run (fun _ => false) (expand child (.read 0 fun answer => .pure answer))).answer = some false := by cbv

def atSupply (supply : Nat) (_ : Unit) : Program Nat (Option Bool) (Option Bool × Nat) :=
  .read supply fun answer => .pure (answer, supply + 1)

def twoOccurrences : Program Unit Bool (Bool × Bool) :=
  .read () fun first => .read () fun second => .pure (first, second)

theorem repeated_reads_follow_the_reached_supply :
    (run (fun key => some (key == 3)) (expandState atSupply twoOccurrences 2)).answer = (some (false, true), 4) ∧
    (run (fun key => some (key == 3)) (expandState atSupply twoOccurrences 2)).reads = [(2, some false), (3, some true)] := by cbv

theorem unfinished_read_keeps_its_supply_change_and_stops :
    (run (fun _ => none) (expandState atSupply twoOccurrences 2)).answer = (none, 3) ∧
    (run (fun _ => none) (expandState atSupply twoOccurrences 2)).reads = [(2, none)] := by cbv

end Controls

#print axioms state_expansion_answer
#print axioms state_expansion_reads

end Mettapedia.Machines.ReadOnlyQueryExpansion
