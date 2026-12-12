module

public import Mettapedia.Machines.StoreAndDemand.PaidFirstAnswer
import all Batteries.Data.Except

/-!
# First-answer demand through an ordered continuation

A subcall's answer is an input to its caller, not an answer to the outer
observer. Run the continuation before asking for the next answer of the
subcall. A silent failure resumes the subcall; refusal transfers the whole
decision to the owner, rather than authorizing a later clause.

The reference below splices finite words. The prefix runner does not splice
or visit unneeded continuations. The words record *source* events, not native
instructions. A cyclic or unsupported prefix can be represented by refusal;
the theorem does not assign a completed word to a diverging computation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.FirstContinuation

variable {Input Answer Event Reason : Type}

inductive Signal (A E R : Type) where
  | offer (a : A)
  | event (e : E)
  | refuse (why : R)
  deriving DecidableEq

def Signal.decision : Signal Answer Event Reason → Option (Except Reason Answer)
  | .offer a => some (.ok a)
  | .event _ => none
  | .refuse why => some (.error why)

def Signal.terminal (signal : Signal Answer Event Reason) : Bool :=
  signal.decision.isSome

structure Visit (A E R : Type) where
  paid : List (Signal A E R)
  decision : Option (Except R A)

def Visit.mark (e : Event) (visit : Visit Answer Event Reason) : Visit Answer Event Reason :=
  ⟨.event e :: visit.paid, visit.decision⟩

/-- Thunk the next request: this is called only on actual exhaustion. -/
def Visit.follow (visit : Visit Answer Event Reason)
    (rest : Unit → Visit Answer Event Reason) : Visit Answer Event Reason :=
  match visit.decision with
  | some _ => visit
  | none => let next := rest (); ⟨visit.paid ++ next.paid, next.decision⟩

def visitWord : List (Signal Answer Event Reason) → Visit Answer Event Reason
  | [] => ⟨[], none⟩
  | .event e :: rest => (visitWord rest).mark e
  | .offer a :: _ => ⟨[.offer a], some (.ok a)⟩
  | .refuse why :: _ => ⟨[.refuse why], some (.error why)⟩

def run (receive : Input → List (Signal Answer Event Reason)) :
    List (Signal Input Event Reason) → Visit Answer Event Reason
  | [] => ⟨[], none⟩
  | .event e :: rest => (run receive rest).mark e
  | .offer value :: rest => (visitWord (receive value)).follow (fun () => run receive rest)
  | .refuse why :: _ => ⟨[.refuse why], some (.error why)⟩

def reference (receive : Input → List (Signal Answer Event Reason))
    (offers : List (Signal Input Event Reason)) : List (Signal Answer Event Reason) :=
  offers.flatMap fun
    | .offer value => receive value
    | .event e => [.event e]
    | .refuse why => [.refuse why]

theorem visit_append (left right : List (Signal Answer Event Reason)) :
    visitWord (left ++ right) = (visitWord left).follow (fun () => visitWord right) := by
  induction left with
  | nil => simp [visitWord, Visit.follow]
  | cons signal rest ih =>
    cases signal with
    | offer _ => rfl
    | refuse _ => rfl
    | event e =>
      simp only [List.cons_append, visitWord, ih, Visit.mark]
      cases visitWord rest with
      | mk paid decision =>
        cases decision <;> simp [Visit.follow, List.cons_append]

theorem runtime_visits_reference
    (receive : Input → List (Signal Answer Event Reason)) (offers : List (Signal Input Event Reason)) :
    run receive offers = visitWord (reference receive offers) := by
  induction offers with
  | nil => rfl
  | cons signal rest ih =>
    cases signal with
    | event _ => simp [run, reference, visitWord, ih]
    | refuse _ => rfl
    | offer _ => simp [run, reference, visit_append, ih]

theorem paid_word (word : List (Signal Answer Event Reason)) :
    (visitWord word).paid = PaidFirstAnswer.through Signal.terminal word := by
  induction word with
  | nil => rfl
  | cons signal tail ih =>
    cases signal <;>
      simp [visitWord, Visit.mark, PaidFirstAnswer.through, Signal.terminal, Signal.decision, ih]

theorem first_decision (word : List (Signal Answer Event Reason)) :
    (visitWord word).decision = (word.filterMap Signal.decision).head? := by
  induction word with
  | nil => rfl
  | cons signal tail ih =>
    cases signal <;>
      simp [visitWord, Visit.mark, Signal.decision, List.findSome?, ih]

/-- Preserve both the paid prefix and the earliest terminal occurrence.
Decline and answer are different decisions; visiting nothing is neither. -/
theorem nested_cut
    (receive : Input → List (Signal Answer Event Reason)) (offers : List (Signal Input Event Reason)) :
    (run receive offers).paid = PaidFirstAnswer.through Signal.terminal (reference receive offers) ∧
      (run receive offers).decision = ((reference receive offers).filterMap Signal.decision).head? := by
  rw [runtime_visits_reference]
  exact ⟨paid_word _, first_decision _⟩

theorem closed_prefix_ignores_later_offers
    (receive : Input → List (Signal Answer Event Reason)) (before after : List (Signal Input Event Reason))
    {result : Except Reason Answer} (closed : (run receive before).decision = some result) :
    run receive (before ++ after) = run receive before := by
  rw [runtime_visits_reference, reference, List.flatMap_append, visit_append,
    ← reference, ← reference, ← runtime_visits_reference, ← runtime_visits_reference]
  simp [Visit.follow, closed]

/-- An operand can require a completed answer word *before* the continuation
is started. This observer is distinct from a streaming subcall. -/
def gatherOperand : List (Signal Input Event Reason) → Except Reason (List Input)
  | [] => .ok []
  | .event _ :: rest => gatherOperand rest
  | .offer input :: rest => (gatherOperand rest).map (List.cons input)
  | .refuse why :: _ => .error why

def afterOperand (receive : Input → List (Signal Answer Event Reason))
    (offers : List (Signal Input Event Reason)) : Option (Except Reason Answer) :=
  match gatherOperand offers with
  | .ok found => (visitWord (found.flatMap receive)).decision
  | .error why => some (.error why)

def events : List (Signal Input Event Reason) → List Event :=
  List.filterMap fun
    | .event e => some e
    | _ => none

/-- In the completed case the strict owner pays the operand's events before
any of its values can enter the continuation. -/
def completedOperandEvents (receive : Input → List (Signal Answer Event Reason))
    (offers : List (Signal Input Event Reason)) : Option (List Event) :=
  match gatherOperand offers with
  | .ok found => some (events offers ++ events (visitWord (found.flatMap receive)).paid)
  | .error _ => none

private theorem gathers_word_decision
    (receive : Input → List (Signal Answer Event Reason))
    {offers : List (Signal Input Event Reason)} {found : List Input}
    (finished : gatherOperand offers = .ok found) :
    (run receive offers).decision = (visitWord (found.flatMap receive)).decision := by
  induction offers generalizing found with
  | nil =>
    injection finished with eq
    subst found
    rfl
  | cons signal rest ih =>
    cases signal with
    | refuse _ => simp [gatherOperand] at finished
    | event _ =>
      simp only [run, Visit.mark]
      exact ih finished
    | offer input =>
      cases tail : gatherOperand rest with
      | error _ => simp [gatherOperand, tail, Except.map] at finished
      | ok values =>
        have eq : input :: values = found := by simpa [gatherOperand, tail, Except.map] using finished
        subst found
        rw [List.flatMap_cons, visit_append]
        simp only [run]
        cases ended : (visitWord (receive input)).decision <;>
          simp [Visit.follow, ended, ih tail]

/-- In the completed case the two routes agree on the decision. They need
not pay the same events: this is not an effect or source-fuel license. -/
theorem completed_operand_decision
    (receive : Input → List (Signal Answer Event Reason))
    {offers : List (Signal Input Event Reason)} {found : List Input}
    (finished : gatherOperand offers = .ok found) :
    (run receive offers).decision = afterOperand receive offers := by
  simpa [afterOperand, finished] using gathers_word_decision receive finished

namespace Controls

def continueAnswer : Nat → List (Signal Nat String String)
  | 0 => [.event "earlier subcall still has work"]
  | 1 => [.event "resume first clause", .offer 17, .event "unrequested tail"]
  | _ => [.offer 90]

theorem failed_continuation_does_not_skip_its_clause :
    let result := run continueAnswer [.offer 0, .offer 1, .offer 2]
    result.paid = [.event "earlier subcall still has work", .event "resume first clause", .offer 17] ∧
      result.decision = some (.ok 17) := by decide

/-- Work-list discovery may deliver the later, immediate clause before
the first clause's resumed answer. Serving it changes the observation. -/
theorem discovery_is_not_delivery_order :
    (run continueAnswer [.offer 2, .offer 0, .offer 1]).decision ≠
      (run continueAnswer [.offer 0, .offer 1, .offer 2]).decision := by decide

theorem a_refused_earlier_clause_cannot_be_treated_as_empty :
    (run continueAnswer [.offer 0, .refuse "unresolved", .offer 2]).decision =
      some (.error "unresolved") ∧
    (run continueAnswer [.offer 0, .offer 2]).decision = some (.ok 90) := by decide

theorem cutting_a_strict_operand_can_change_the_decision :
    let responses := [.offer 1, .refuse "operand never finished"]
    (run continueAnswer responses).decision = some (.ok 17) ∧
      afterOperand continueAnswer responses = some (.error "operand never finished") := by decide

theorem finite_completion_alone_does_not_authorize_effect_elision :
    let responses := [Signal.event "operand prefix", .offer 1, .event "operand suffix"]
    (run continueAnswer responses).decision = afterOperand continueAnswer responses ∧
      events (run continueAnswer responses).paid = ["operand prefix", "resume first clause"] ∧
      completedOperandEvents continueAnswer responses =
        some ["operand prefix", "operand suffix", "resume first clause"] := by decide

end Controls
end Mettapedia.Machines.StoreAndDemand.FirstContinuation
