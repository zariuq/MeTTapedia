module

public import Mettapedia.Machines.EventPump

/-!
# An executable contract for a decorated Iter turn

The turn decisions follow Iter.module. GödelClaw's AgentRuntime.module
adds the operations and layers around them. A grant, a finite slice
of a budget and a history belong to one owner. A request
identifier, snapshot and executable capability stay with that owner. The
calculus receives the view of this particular occurrence. Tool slots, turn
fuel and provider admissions are different resources. Measured provider
usage arrives later and is a separate observation.

Erasure is inclusion. In particular the undecorated controller can offer,
retire or defer a notice. The scoped evidence restricts this choice. The
one-step accounting law below composes over arbitrary finite runs. Its
hypothesis is a sequence of successful reductions on the same thread of
resources. Independent threads may interleave. A shared purse requires
serialization at the owner.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IterController

inductive Source | job | mail deriving DecidableEq
inductive Operation | model | tool | turn deriving DecidableEq
inductive Verdict | returned | fault | uncertain deriving DecidableEq
inductive Signal | user | notice | quiet deriving DecidableEq
inductive Direction | direct | select | «continue» | explore deriving DecidableEq
inductive Reply | calls | empty | length | failed deriving DecidableEq
inductive Reaction | dispatch | retry | shorter | recover deriving DecidableEq

inductive Instruction where
  | poll (signal : Signal) (newBurst postTask : Bool)
  | fold (valid : Bool)
  | response (result : Reply)
  | finish (nop full : Bool)
  | issue (kind : Operation)
  | report (kind : Operation) (verdict : Verdict)
  | complete (maintenance anthropic fresh : Bool)
  | inspect (source : Source)
  deriving DecidableEq

inductive Answer where
  | prepare (direction : Direction) (postTask resetClock : Bool)
  | install | keep
  | handle (reaction : Reaction)
  | boundary (rest newBurst resetClock : Bool)
  | issued (kind : Operation)
  | closed (kind : Operation) (verdict : Verdict)
  | publish (report tally : Bool)
  | replay
  | offer (source : Source) | retire (source : Source) | defer (source : Source)
  deriving DecidableEq

inductive Grant where
  | spend (op : Operation)
  | ack (source : Source)
  deriving DecidableEq

inductive Mark where
  | sent (op : Operation)
  | result (op : Operation) (verdict : Verdict)
  | booked (maintenance anthropic : Bool)
  | edited (valid : Bool)
  | pending (source : Source)
  | offered (source : Source)
  | settled (source : Source)
  | unknown (source : Source)
  deriving DecidableEq

structure Layers where
  grants : List Grant := []
  funds : List Operation := []
  history : List Mark := []
  deriving DecidableEq

def prepare (signal : Signal) (burst post : Bool) : Answer :=
  if signal = .user then .prepare .direct false true
  else if burst then .prepare .select true false
  else .prepare (if post then .explore else .continue) post false

def react : Reply → Reaction
  | .calls => .dispatch
  | .empty => .retry
  | .length => .shorter
  | .failed => .recover

/-- All base successors before a layer can veto one. -/
def choices : Instruction → List Answer
  | .poll s n p => [prepare s n p]
  | .fold v => [if v then .install else .keep]
  | .response r => [.handle (react r)]
  | .finish n f => [.boundary (n || f) n (n || f)]
  | .issue o => [.issued o]
  | .report o v => [.closed o v]
  | .complete m a fresh => [if fresh then .publish (!m) a else .replay]
  | .inspect b => [.offer b, .retire b, .defer b]

def step (i : Instruction) (s : Layers) : Option (Answer × Layers) :=
  match i with
  | .poll signal n p => some (prepare signal n p, s)
  | .fold v => some (if v then .install else .keep, {s with history := .edited v :: s.history})
  | .response r => some (.handle (react r), s)
  | .finish n f => some (.boundary (n || f) n (n || f), s)
  | .issue o =>
    if s.grants.head? = some (.spend o) ∧ s.funds.head? = some o then
      some (.issued o, {s with funds := s.funds.tail, history := .sent o :: s.history})
    else none
  | .report o v =>
    match s.history with
    | .sent kind :: rest =>
      if kind = o then some (.closed o v, {s with history := .result o v :: rest}) else none
    | _ => none
  | .complete m a fresh =>
    if fresh then some (.publish (!m) a, {s with history := .booked m a :: s.history})
    else some (.replay, s)
  | .inspect b =>
    match s.history with
    | .pending src :: rest =>
      if src = b then some (.offer b, {s with history := .offered b :: rest}) else none
    | .settled src :: _ =>
      if src = b ∧ s.grants.head? = some (.ack b) then some (.retire b, s) else none
    | .unknown src :: _ => if src = b then some (.defer b, s) else none
    | _ => none

def charge : Instruction → List Operation
  | .issue o => [o]
  | _ => []

def charged : List Mark → List Operation :=
  List.filterMap fun m => match m with
    | .sent o | .result o _ => some o
    | _ => none

/-- Erasing a successful step gives a base step. Exactly the operation paid
for is recorded at the head of the charged projection, with grants unchanged. -/
theorem step_law {i : Instruction} {s t : Layers} {a : Answer} (h : step i s = some (a,t)) :
    a ∈ choices i ∧ t.grants = s.grants ∧ s.funds = charge i ++ t.funds ∧
    charged t.history = charge i ++ charged s.history := by
  cases i with
  | issue o =>
    simp only [step] at h
    split at h
    · rename_i ready
      obtain ⟨_, funded⟩ := ready
      cases funds : s.funds with
      | nil => simp [funds] at funded
      | cons head tail =>
        simp [funds] at funded
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [choices, charge, charged, funds, funded]
    · contradiction
  | report o v =>
    simp only [step] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp_all [choices, charge, charged]
  | inspect b =>
    simp only [step] at h
    split at h <;> try contradiction
    all_goals
      split at h <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp_all [choices, charge, charged]
  | complete m a f =>
    cases f <;> simp [step] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [choices, charge, charged]
  | _ =>
    simp [step] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [choices, charge, charged]

def run : List Instruction → Layers → Option Layers
  | [], s => some s
  | i :: rest, s => (step i s).bind fun result => run rest result.2

theorem conservation (xs : List Instruction) (s t : Layers) (h : run xs s = some t) :
    t.grants = s.grants ∧ s.funds = xs.flatMap charge ++ t.funds ∧
    charged t.history = (xs.flatMap charge).reverse ++ charged s.history := by
  induction xs generalizing s with
  | nil => simp [run] at h; subst t; simp
  | cons i xs ih =>
    cases one : step i s with
    | none => simp [run, one] at h
    | some result =>
      obtain ⟨answer, u⟩ := result
      have tail : run xs u = some t := by simpa [run, one] using h
      obtain ⟨_, keys, funds, history⟩ := step_law one
      obtain ⟨keys', funds', history'⟩ := ih u tail
      simp [keys', keys, funds, funds', history', history, List.append_assoc]
      cases i <;> rfl

theorem issue_iff (s : Layers) (o : Operation) :
    (step (.issue o) s).isSome ↔
      s.grants.head? = some (.spend o) ∧ s.funds.head? = some o := by
  simp [step]

/-- The outstanding operation is closed even when its outcome is uncertain.
Another observation cannot take its place or purchase another operation. -/
theorem report_once (s : Layers) (o other : Operation) (v w : Verdict)
    (t : Layers) (a : Answer) (h : step (.report o v) s = some (a,t)) :
    step (.report other w) t = none ∧ t.funds = s.funds := by
  simp only [step] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem replay (s : Layers) (m a : Bool) :
    step (.complete m a false) s = some (.replay, s) := rfl

theorem retire_iff (s : Layers) (b : Source) :
    step (.inspect b) s = some (.retire b, s) ↔
      s.history.head? = some (.settled b) ∧ s.grants.head? = some (.ack b) := by
  cases s with
  | mk keys funds history =>
    cases history with
    | nil => simp [step]
    | cons m rest => cases m <;> simp [step] <;> split <;> simp_all

/-- The selected occurrence is queried after recovery. An uncommitted claim
becomes open again. A missing observation never licenses acknowledgment. -/
def evidence (s : EventPump.Inbox) (id : Nat) (b : Source) : Mark :=
  match (EventPump.recover s).phase id with
  | some .settled => .settled b
  | some .queued => .pending b
  | _ => .unknown b

def observe (s : EventPump.Inbox) (id : Nat) (b : Source) (k : Layers) :=
  step (.inspect b) {k with history := evidence s id b :: k.history}

theorem recovered_claim (s : EventPump.Inbox) (id : Nat) (b : Source) (k : Layers)
    (held : s.phase id = some .claimed) :
    observe s id b k = some (.offer b, {k with history := .offered b :: k.history}) := by
  simp [observe, evidence, EventPump.recover, held, step]

theorem settled_notice (s : EventPump.Inbox) (id : Nat) (b : Source) (k : Layers)
    (held : s.phase id = some .claimed) (allow : k.grants.head? = some (.ack b)) :
    observe (EventPump.settle s id) id b k =
      some (.retire b, {k with history := .settled b :: k.history}) := by
  simp [observe, evidence, EventPump.settle, EventPump.recover, held, step, allow]

/-- Equal payloads do not couple different occurrences. -/
theorem independent_settlement (s : EventPump.Inbox) (first second : Nat) (b : Source)
    (k : Layers) (different : first ≠ second) :
    observe (EventPump.settle s first) second b k = observe s second b k := by
  unfold observe evidence
  have same : (EventPump.recover (EventPump.settle s first)).phase second =
      (EventPump.recover s).phase second := by
    by_cases h : s.phase first = some .claimed <;>
      simp [EventPump.settle, EventPump.recover, h, Ne.symm different]
  rw [same]

/-- Each address selects a whole independent account, including its
history and grants. Two accounts backed by one physical purse must use
the same address or synchronize before applying this model. -/
def replaceAt {Key : Type} [DecidableEq Key] (bank : Key → Layers)
    (k : Key) (value : Layers) : Key → Layers :=
  fun j => if j = k then value else bank j

def runAt {Key : Type} [DecidableEq Key] (bank : Key → Layers)
    (k : Key) (work : List Instruction) : Option (Key → Layers) :=
  (run work (bank k)).map (replaceAt bank k)

/-- Disjoint visits commute with their full histories intact. This is
also a statement about refusal when either local visit cannot reduce. -/
theorem disjoint_visits {Key : Type} [DecidableEq Key] (bank : Key → Layers)
    (a b : Key) (separate : a ≠ b) (xs ys : List Instruction) :
    (runAt bank a xs).bind (fun s => runAt s b ys) =
    (runAt bank b ys).bind (fun s => runAt s a xs) := by
  cases left : run xs (bank a) with
  | none =>
    cases right : run ys (bank b) <;> simp [runAt, replaceAt, left, right, separate]
  | some l =>
    cases right : run ys (bank b) with
    | none => simp [runAt, replaceAt, left, right, Ne.symm separate]
    | some r =>
      simp only [runAt, left, right, Option.map_some, Option.bind_some]
      have one : replaceAt bank a l b = bank b := by simp [replaceAt, Ne.symm separate]
      have two : replaceAt bank b r a = bank a := by simp [replaceAt, separate]
      rw [one, two, right, left]
      apply congrArg some
      funext k
      by_cases this : k = a
      · subst k
        simp [replaceAt, separate]
      · simp [replaceAt, this]

/-- Disjointness matters. Two observers of one outstanding tool can
each close it, but a first report fixes which outcome survives. -/
theorem competing_observations :
    let s : Layers := {history := [.sent .tool]}
    let yes := Instruction.report .tool .returned
    let unsure := Instruction.report .tool .uncertain
    run [yes] s ≠ run [unsure] s ∧ run [yes, unsure] s = none ∧ run [unsure, yes] s = none := by
  decide

#print axioms disjoint_visits
#print axioms competing_observations
#print axioms step_law
#print axioms conservation
#print axioms report_once
#print axioms retire_iff
#print axioms independent_settlement

end Mettapedia.Machines.IterController
