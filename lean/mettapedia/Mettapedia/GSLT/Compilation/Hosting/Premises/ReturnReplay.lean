module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

/-!
# Replay of private returns across work slices

A receipt selects clauses and checks the requests and values at the call
boundary. It can cite an earlier checked result at its full request.
The checked continuation retains its own context through the request
embedded in its body. The replay has an independent work policy, so a
boundary that costs no work need not become a charged instruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

universe u
variable {Request Value Test RuleId Ticket : Type u}

/-- Read a requested rule instance. A successful lookup licenses its
body without needing to enumerate all of the instance's alternatives. -/
structure Reader (P : Program Request Value Test RuleId) (Ticket : Type u) where
  clause : Request → Ticket → Option (RuleId × Body Request Value Test)
  entered : ∀ {q ticket r b}, clause q ticket = some (r, b) → P.entry q r b
  test : Test → Bool
  checked : ∀ {g}, test g = true → P.holds g
  sameRequest : Request → Request → Bool
  transport : ∀ {q available v}, sameRequest q available = true →
    (∃ trace, Evaluation P (.call available) v trace) → ∃ trace, Evaluation P (.call q) v trace

inductive Move (Request Value Ticket : Type u) where
  | enter (ticket : Ticket)
  | test
  | push (request : Request)
  | yield (value : Value)
  | pop (value : Value)
  | cite (address : Nat) (request : Request) (value : Value)
  deriving DecidableEq

abbrev Results (Request Value : Type u) := Array (Request × Value)

def Results.Valid (P : Program Request Value Test RuleId) (results : Results Request Value) : Prop :=
  ∀ {index : Nat} {q v}, results[index]? = some (q, v) →
    ∃ trace, Evaluation P (.call q) v trace

theorem Results.Valid.push {P : Program Request Value Test RuleId}
    {results : Results Request Value} (prefix_ : results.Valid P)
    {q : Request} {v : Value} (proof : ∃ trace, Evaluation P (.call q) v trace) :
    Results.Valid P (results.push (q, v)) := by
  intro index request value found
  rw [Array.getElem?_push] at found
  split at found
  · cases found
    exact proof
  · exact prefix_ found

variable {P : Program Request Value Test RuleId}
variable [DecidableEq Request] [DecidableEq Value]

def step (reader : Reader P Ticket) (results : Results Request Value) :
    State Request Value Test → Move Request Value Ticket → Option (State Request Value Test)
  | ⟨.call q, stack⟩, .enter ticket => do
      let (_, body) ← reader.clause q ticket
      some ⟨.run body, stack⟩
  | ⟨.run (.check g body), stack⟩, .test =>
      if reader.test g then some ⟨.run body, stack⟩ else none
  | ⟨.run (.invoke q next), stack⟩, .push claimed =>
      if reader.sameRequest q claimed then some ⟨.call q, next :: stack⟩ else none
  | ⟨.run (.yield v), stack⟩, .yield claimed =>
      if v = claimed then some ⟨.returned v, stack⟩ else none
  | ⟨.returned v, next :: stack⟩, .pop claimed =>
      if v = claimed then some ⟨.run (next v), stack⟩ else none
  | ⟨.call q, stack⟩, .cite index request value =>
      if reader.sameRequest q request = true ∧ results[index]? = some (request, value)
      then some ⟨.returned value, stack⟩ else none
  | _, _ => none

theorem step_sound (reader : Reader P Ticket) {results : Results Request Value}
    (licensed : results.Valid P)
    {before after : State Request Value Test} {move : Move Request Value Ticket}
    (accepted : step reader results before move = some after) :
    ∃ trace, Walk P before trace after := by
  rcases before with ⟨focus, stack⟩
  cases focus with
  | call q =>
    cases move with
    | enter ticket =>
      cases found : reader.clause q ticket with
      | none => simp [step, found] at accepted
      | some entry =>
        obtain ⟨r, body⟩ := entry
        have same : ⟨.run body, stack⟩ = after := by simpa [step, found] using accepted
        subst after
        exact ⟨_, .step (.enter (reader.entered found)) (.refl _)⟩
    | cite index request value =>
      by_cases admitted : reader.sameRequest q request = true ∧ results[index]? = some (request, value)
      · rcases admitted with ⟨scope, found⟩
        have same : ⟨.returned value, stack⟩ = after := by simpa [step, scope, found] using accepted
        subst after
        obtain ⟨trace, verified⟩ := reader.transport scope (licensed found)
        exact ⟨trace, verified.walk P stack⟩
      · simp [step, admitted] at accepted
    | _ => simp [step] at accepted
  | run body =>
    cases body with
    | refuse | fresh =>
      cases move <;> simp [step] at accepted
    | check g body =>
      cases move with
      | test =>
        cases holds : reader.test g
        · simp [step, holds] at accepted
        · have same : ⟨.run body, stack⟩ = after := by simpa [step, holds] using accepted
          subst after
          exact ⟨_, .step (.check (reader.checked holds)) (.refl _)⟩
      | _ => simp [step] at accepted
    | invoke q next =>
      cases move with
      | push request =>
        by_cases same : reader.sameRequest q request = true
        · have resumed : ⟨.call q, next :: stack⟩ = after := by
            simpa [step, same] using accepted
          subst after
          exact ⟨_, .step .push (.refl _)⟩
        · simp [step, same] at accepted
      | _ => simp [step] at accepted
    | yield v =>
      cases move with
      | yield value =>
        by_cases same : v = value
        · have returned : ⟨.returned v, stack⟩ = after := by simpa [step, same] using accepted
          subst after
          exact ⟨_, .step .yield (.refl _)⟩
        · simp [step, same] at accepted
      | _ => simp [step] at accepted
  | returned v =>
    cases stack with
    | nil => cases move <;> simp [step] at accepted
    | cons next stack =>
      cases move with
      | pop value =>
        by_cases same : v = value
        · have resumed : ⟨.run (next v), stack⟩ = after := by simpa [step, same] using accepted
          subst after
          exact ⟨_, .step .pop (.refl _)⟩
        · simp [step, same] at accepted
      | _ => simp [step] at accepted

abbrev Work (Request Value Test Ticket : Type u) :=
  State Request Value Test → Move Request Value Ticket → Nat

def replay (reader : Reader P Ticket) (results : Results Request Value) (charge : Work Request Value Test Ticket) :
    List (Move Request Value Ticket) → State Request Value Test → Option (State Request Value Test × Nat)
  | [], before => some (before, 0)
  | move :: later, before => do
      let reached ← step reader results before move
      let (after, used) ← replay reader results charge later reached
      return (after, charge before move + used)

theorem replay_append (reader : Reader P Ticket) (results : Results Request Value)
    (charge : Work Request Value Test Ticket)
    (first later : List (Move Request Value Ticket)) (before : State Request Value Test) :
    replay reader results charge (first ++ later) before = do
      let (reached, paid) ← replay reader results charge first before
      let (after, rest) ← replay reader results charge later reached
      return (after, paid + rest) := by
  induction first generalizing before with
  | nil =>
    cases returned : replay reader results charge later before with
    | none => simp [replay, returned]
    | some result =>
      cases result
      simp [replay, returned]
  | cons move first ih =>
    cases took : step reader results before move with
    | none => simp [replay, took]
    | some reached =>
      cases prefix_ : replay reader results charge first reached with
      | none => simp [replay, took, ih reached, prefix_]
      | some part =>
        obtain ⟨middle, paid⟩ := part
        cases suffix : replay reader results charge later middle with
        | none => simp [replay, took, ih reached, prefix_, suffix]
        | some end_ =>
          cases end_
          simp [replay, took, ih reached, prefix_, suffix, Nat.add_assoc]

theorem replay_sound (reader : Reader P Ticket) {results : Results Request Value}
    (licensed : results.Valid P) (charge : Work Request Value Test Ticket)
    {moves : List (Move Request Value Ticket)} {before after : State Request Value Test} {paid : Nat}
    (accepted : replay reader results charge moves before = some (after, paid)) :
    ∃ trace, Walk P before trace after := by
  induction moves generalizing before paid with
  | nil =>
    simp [replay] at accepted
    obtain ⟨rfl, _⟩ := accepted
    exact ⟨[], .refl _⟩
  | cons move moves ih =>
    simp only [replay] at accepted
    obtain ⟨middle, took, continued⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨⟨final, used⟩, tail, same⟩ := Option.bind_eq_some_iff.mp continued
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj same)
    obtain ⟨left, a⟩ := step_sound reader licensed took
    obtain ⟨right, b⟩ := ih tail
    exact ⟨left ++ right, a.append P b⟩

structure Slice (Request Value Ticket : Type u) where
  allowance : Nat
  paid : Nat
  moves : List (Move Request Value Ticket)

/-- A successful slice records charges against its own allowance. The
next slice starts from the checked continuation and the same result book. -/
def replaySlices (reader : Reader P Ticket) (results : Results Request Value)
    (charge : Work Request Value Test Ticket) :
    List (Slice Request Value Ticket) → State Request Value Test → Option (State Request Value Test × Nat)
  | [], before => some (before, 0)
  | part :: later, before => do
      let (reached, paid) ← replay reader results charge part.moves before
      if paid = part.paid ∧ paid ≤ part.allowance then
        let (after, rest) ← replaySlices reader results charge later reached
        return (after, paid + rest)
      else none

theorem replaySlices_erases (reader : Reader P Ticket) (results : Results Request Value)
    (charge : Work Request Value Test Ticket) {slices : List (Slice Request Value Ticket)}
    {before after : State Request Value Test} {paid : Nat}
    (accepted : replaySlices reader results charge slices before = some (after, paid)) :
    replay reader results charge (slices.flatMap Slice.moves) before = some (after, paid) := by
  induction slices generalizing before after paid with
  | nil => exact accepted
  | cons part later ih =>
    simp only [replaySlices] at accepted
    obtain ⟨⟨reached, spent⟩, prefix_, tail⟩ := Option.bind_eq_some_iff.mp accepted
    by_cases valid : spent = part.paid ∧ spent ≤ part.allowance
    · rw [ite_eq_left valid] at tail
      obtain ⟨⟨final, rest⟩, suffix, same⟩ := Option.bind_eq_some_iff.mp tail
      simpa [List.flatMap_cons, replay_append, prefix_, ih suffix] using same
    · simp [valid] at tail

theorem replaySlices_agree (reader : Reader P Ticket) (results : Results Request Value)
    (charge : Work Request Value Test Ticket) {first second : List (Slice Request Value Ticket)}
    {initial : State Request Value Test} {a b : State Request Value Test × Nat}
    (same : first.flatMap Slice.moves = second.flatMap Slice.moves)
    (ranFirst : replaySlices reader results charge first initial = some a)
    (ranSecond : replaySlices reader results charge second initial = some b) :
    a = b := by
  have firstProof := replaySlices_erases reader results charge ranFirst
  rw [same, replaySlices_erases reader results charge ranSecond] at firstProof
  exact (Option.some.inj firstProof).symm

theorem checked_return (reader : Reader P Ticket) {results : Results Request Value}
    (licensed : results.Valid P) (charge : Work Request Value Test Ticket)
    {slices : List (Slice Request Value Ticket)} {request : Request} {value : Value} {paid : Nat}
    (accepted : replaySlices reader results charge slices ⟨.call request, []⟩ =
      some (⟨.returned value, []⟩, paid)) :
    ∃ trace, Evaluation P (.call request) value trace := by
  obtain ⟨trace, walked⟩ := replay_sound reader licensed charge
    (replaySlices_erases reader results charge accepted)
  exact ⟨trace, (walk_iff P).mp walked⟩

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
