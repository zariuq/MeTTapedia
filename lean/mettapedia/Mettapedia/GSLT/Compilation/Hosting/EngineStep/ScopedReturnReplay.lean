module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
public import TCalcSpec.Sets

/-!
# Scoped rule instances in a resumed call receipt

An entry names a ground rule instance or an assumption at the current
request. Earlier results can come from the scoped proof DAG checker.
Replaying a nested return against either source establishes the same
scoped derivability judgment.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedReturnReplay

open TCalcSpec (Term)
open ScopedCalls (Choice Code Context Judgment Request Test)
open ScopedCallReceipts (Plan Receipt FreshChecks atAddress judgmentEq judgmentEq_iff
  contains contains_iff rules verifyReceipts verifyReceipts_sound)
open Mettapedia.GSLT.Compilation.Hosting.Premises

structure Ticket where
  source : Sum Nat Nat
  value : Term

abbrev Move := ReturnReplay.Move Request Term Ticket
abbrev Slice := ReturnReplay.Slice Request Term Ticket
abbrev Work := ReturnReplay.Work Request Term Test Ticket

def instanceAt (plan : Plan) (q : Request) (ticket : Ticket) : Option (Choice × Code) :=
  let conclusion : Judgment := (q.2.1, q.2.2, ticket.value)
  match ticket.source with
  | .inl family =>
    if contains q.1 (family, conclusion) then
      some (.inl (family, ticket.value), .yield ticket.value)
    else none
  | .inr index => do
    let production ← plan index q ticket.value
    if judgmentEq production.rule.concl conclusion then
      some (.inr production.rule, ScopedCalls.body q.1 production.rule)
    else none

theorem instanceAt_entered {plan : Plan} {q : Request} {ticket : Ticket} {r : Choice} {body : Code}
    (selected : instanceAt plan q ticket = some (r, body)) :
    (ScopedCalls.program (rules plan)).entry q r body := by
  obtain ⟨source, value⟩ := ticket
  cases source with
  | inl family =>
    by_cases held : contains q.1 (family, q.2.1, q.2.2, value) = true
    · have choice : (Sum.inl (family, value), CallReturn.Body.yield value) = (r, body) := by
        simpa [instanceAt, held] using selected
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp choice
      exact ⟨(contains_iff _ _).mp held, rfl⟩
    · simp [instanceAt, held] at selected
  | inr index =>
    cases found : plan index q value with
    | none => simp [instanceAt, found] at selected
    | some production =>
      by_cases agrees : judgmentEq production.rule.concl (q.2.1, q.2.2, value) = true
      · have choice : (Sum.inr production.rule, ScopedCalls.body q.1 production.rule) = (r, body) := by
          simpa [instanceAt, found, agrees] using selected
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp choice
        have h := (judgmentEq_iff _ _).mp agrees
        have arguments : (production.rule.concl.1, production.rule.concl.2.1) = q.2 :=
          congrArg (fun j : Judgment => (j.1, j.2.1)) h
        exact ⟨⟨index, q, value, production, found, rfl⟩, arguments.symm, rfl⟩
      · simp [instanceAt, found, agrees] at selected

theorem transport {plan : Plan} {q available : Request} {value : Term}
    (same : ScopedCallReceipts.sameRequest q available = true)
    (before : ScopedCalls.Returns (rules plan) available value) :
    ScopedCalls.Returns (rules plan) q value := by
  have actual := ScopedCalls.returns_iff_derives.mp before
  obtain ⟨⟨mode, input⟩, inAvailable, inRequired⟩ := (ScopedCallReceipts.sameRequest_iff _ _).mp same
  apply ScopedCalls.returns_iff_derives.mpr
  change TCalcSpec.Theory.SDerivable (rules plan) q.1 (q.2.1, q.2.2, value)
  rw [mode, input]
  exact actual.congr inRequired inAvailable

def reader (plan : Plan) : ReturnReplay.Reader (ScopedCalls.program (rules plan)) Ticket where
  clause := instanceAt plan
  entered := instanceAt_entered
  test := ScopedCallReceipts.emptyCheck
  checked := (ScopedCallReceipts.emptyCheck_iff _).mp
  sameRequest := ScopedCallReceipts.sameRequest
  transport := fun same ⟨trace, verified⟩ => by
    obtain ⟨_, walked⟩ := transport (plan := plan) same ⟨trace, verified.walk _ []⟩
    exact ⟨_, (CallReturn.walk_iff _).mp walked⟩

def resultsOf (verified : Array Receipt) : ReturnReplay.Results Request Term :=
  verified.map fun r => (r.request, r.judgment.2.2)

theorem resultsOf_valid {plan : Plan} {verified : Array Receipt}
    (valid : ScopedCallReceipts.ValidPrefix plan verified) :
    (resultsOf verified).Valid (ScopedCalls.program (rules plan)) := by
  intro index q value found
  rw [resultsOf, Array.getElem?_map] at found
  cases receipt : verified[index]? with
  | none => simp [receipt] at found
  | some r =>
    have same : (r.request, r.judgment.2.2) = (q, value) := by simpa [receipt] using found
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp same
    have checked := valid (index + 1) r (by simpa [atAddress] using receipt)
    have returns : ScopedCalls.Returns (rules plan) r.request r.judgment.2.2 :=
      ScopedCalls.returns_iff_derives.mpr checked
    obtain ⟨trace, walk⟩ := returns
    exact ⟨trace, (CallReturn.walk_iff _).mp walk⟩

/-- Every reply cited during replay comes from an already checked
address. The returned conclusion uses the original request's context. -/
theorem checked_derivation {plan : Plan} (fresh : FreshChecks plan)
    {previous : List Receipt} {verified : Array Receipt}
    (loaded : verifyReceipts plan fresh.allowed previous #[] = some verified)
    (charge : Work) {slices : List Slice} {q : Request} {value : Term} {paid : Nat}
    (ran : ReturnReplay.replaySlices (reader plan) (resultsOf verified) charge slices ⟨.call q, []⟩ =
      some (⟨.returned value, []⟩, paid)) :
    ScopedCalls.derives (rules plan) q value := by
  have valid := verifyReceipts_sound fresh loaded (by
    intro id r found
    cases id <;> cases found)
  obtain ⟨trace, evaluated⟩ := ReturnReplay.checked_return (reader plan) (resultsOf_valid valid) charge ran
  exact ScopedCalls.returns_iff_derives.mp ⟨trace, evaluated.walk _ []⟩

def check (plan : Plan) (fresh : FreshChecks plan) (previous : List Receipt) (charge : Work)
    (slices : List Slice) (request : Request) (expected : Term) : Option Nat := do
  let verified ← verifyReceipts plan fresh.allowed previous #[]
  let (after, paid) ← ReturnReplay.replaySlices (reader plan) (resultsOf verified) charge
    slices ⟨.call request, []⟩
  match after with
  | ⟨.returned value, []⟩ => if value = expected then some paid else none
  | _ => none

theorem check_sound {plan : Plan} (fresh : FreshChecks plan) {previous : List Receipt} {charge : Work}
    {slices : List Slice} {request : Request} {expected : Term} {paid : Nat}
    (accepted : check plan fresh previous charge slices request expected = some paid) :
    ScopedCalls.derives (rules plan) request expected := by
  unfold check at accepted
  obtain ⟨verified, loaded, ran⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨⟨focus, stack⟩, work⟩, replayed, finished⟩ := Option.bind_eq_some_iff.mp ran
  cases focus with
  | call | run => cases finished
  | returned value =>
    cases stack with
    | cons => cases finished
    | nil =>
      by_cases same : value = expected
      · subst value
        have exactWork : work = paid := by simpa using finished
        subst paid
        exact checked_derivation fresh loaded charge replayed
      · simp [same] at finished

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedReturnReplay
