module

public import Mathlib.Logic.Relation

/-!
# A shared resumable service

A request can take any number of turns and might never finish.
Competing callers can retry at any time. Once the service has accepted
a request, withdrawing its recipient leaves the work outstanding.
The eventual result still determines the next service state.

The sequential specification uses whole calls. The scheduled machine
retains only the unfinished work and an optional recipient. Its accepted
requests, withdrawals and delivered replies are separate observations.
Tickets identify calls, so two requests with equal payloads can have
different recipients. Replies can include exceptions and exhaustion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RequestReply

variable {S W X Y K : Type}

structure Service (S W X Y : Type) where
  start : S → X → W
  turn : W → W ⊕ (Y × S)

variable (m : Service S W X Y)

def Later (w v : W) : Prop :=
  Relation.ReflTransGen (fun a b => m.turn a = .inl b) w v

def Resolves (s : S) (x : X) (y : Y) (t : S) : Prop :=
  ∃ w, Later m (m.start s x) w ∧ m.turn w = .inr (y, t)

/-- In the sequential description each update occurs once, including
those whose recipients withdrew before delivery. -/
inductive Serial (initial : S) :
    List (K × X) → List K → List (K × Y) → S → Prop where
  | empty : Serial initial [] [] [] initial
  | deliver {xs cs ys s x y t} (k : K) :
      Serial initial xs cs ys s → Resolves m s x y t →
      Serial initial (xs ++ [(k, x)]) cs (ys ++ [(k, y)]) t
  | discard {xs cs ys s x y t} (k : K) :
      Serial initial xs cs ys s → Resolves m s x y t →
      Serial initial (xs ++ [(k, x)]) (cs ++ [k]) ys t

inductive Slot (S W K : Type) where
  | ready (state : S)
  | working (recipient : Option K) (work : W)

inductive Action (K X : Type) where
  | offer (ticket : K) (request : X)
  | withdraw (ticket : K)
  | tick

structure Observation (S W K X Y : Type) where
  slot : Slot S W K
  accepted : List (K × X) := []
  withdrawn : List K := []
  delivered : List (K × Y) := []

variable [DecidableEq K]

def step (o : Observation S W K X Y) (a : Action K X) : Observation S W K X Y :=
  match o.slot, a with
  | .ready s, .offer k x =>
    { o with slot := .working (some k) (m.start s x), accepted := o.accepted ++ [(k, x)] }
  | .working (some current) w, .withdraw k =>
    if current = k then
      { o with slot := .working none w, withdrawn := o.withdrawn ++ [k] }
    else o
  | .working owner w, .tick =>
    match m.turn w with
    | .inl next => { o with slot := .working owner next }
    | .inr (y, s) =>
      { o with slot := .ready s, delivered := o.delivered ++ owner.toList.map (·, y) }
  | _, _ => o

/-- Every finite prefix has at most one unfinished request. Its
original input and starting state can be reconstructed existentially. -/
inductive Prefix (initial : S) : Observation S W K X Y → Prop where
  | idle {xs cs ys s} :
      Serial m initial xs cs ys s → Prefix initial ⟨.ready s, xs, cs, ys⟩
  | live {xs cs ys s x w} (k : K) :
      Serial m initial xs cs ys s → Later m (m.start s x) w →
      Prefix initial ⟨.working (some k) w, xs ++ [(k, x)], cs, ys⟩
  | abandoned {xs cs ys s x w} (k : K) :
      Serial m initial xs cs ys s → Later m (m.start s x) w →
      Prefix initial ⟨.working none w, xs ++ [(k, x)], cs ++ [k], ys⟩

theorem step_preserves {initial : S} {o : Observation S W K X Y}
    (h : Prefix m initial o) (a : Action K X) : Prefix m initial (step m o a) := by
  cases h with
  | idle done =>
    cases a with
    | offer k x => exact .live k done .refl
    | withdraw | tick => exact .idle done
  | @live xs cs ys s x w k done progress =>
    cases a with
    | offer => exact .live k done progress
    | withdraw key =>
      by_cases same : k = key
      · subst key
        simpa [step] using Prefix.abandoned k done progress
      · simpa [step, same] using Prefix.live k done progress
    | tick =>
      cases ht : m.turn w with
      | inl v =>
        simp only [step, ht]
        exact .live k done (Relation.ReflTransGen.tail progress ht)
      | inr result =>
        obtain ⟨y, t⟩ := result
        simp [step, ht]
        exact .idle (.deliver k done ⟨w, progress, ht⟩)
  | @abandoned xs cs ys s x w k done progress =>
    cases a with
    | offer | withdraw => exact .abandoned k done progress
    | tick =>
      cases ht : m.turn w with
      | inl v =>
        simp only [step, ht]
        exact .abandoned k done (Relation.ReflTransGen.tail progress ht)
      | inr result =>
        obtain ⟨y, t⟩ := result
        simp [step, ht]
        exact .idle (.discard k done ⟨w, progress, ht⟩)

def run (initial : S) (schedule : List (Action K X)) : Observation S W K X Y :=
  schedule.foldl (step m) { slot := .ready initial }

theorem steps_preserve {initial : S} {o : Observation S W K X Y}
    (h : Prefix m initial o) (schedule : List (Action K X)) :
    Prefix m initial (schedule.foldl (step m) o) := by
  induction schedule generalizing o with
  | nil => exact h
  | cons a rest ih => exact ih (step_preserves m h a)

theorem run_prefix (initial : S) (schedule : List (Action K X)) :
    Prefix m initial (run m initial schedule) :=
  steps_preserve m (.idle .empty) schedule

theorem serializable {initial final : S} {schedule : List (Action K X)}
    {xs : List (K × X)} {cs : List K} {ys : List (K × Y)}
    (finished : run m initial schedule = ⟨.ready final, xs, cs, ys⟩) :
    Serial m initial xs cs ys final := by
  have h := run_prefix m initial schedule
  rw [finished] at h
  cases h with
  | idle done => exact done

theorem working_excludes_offer (owner : Option K) (w : W) (xs cs ys) (k : K) (x : X) :
    step m ⟨.working owner w, xs, cs, ys⟩ (.offer k x) =
      ⟨.working owner w, xs, cs, ys⟩ := by
  cases owner <;> rfl

theorem run_append (initial : S) (pre : List (Action K X)) (a : Action K X) :
    run m initial (pre ++ [a]) = step m (run m initial pre) a := by
  simp [run, List.foldl_append]

/-- Every finite internal computation has a schedule, independently
of whether the recipient is still listening. -/
theorem schedule_turns (initial : S) (owner : Option K) {w v : W}
    {ys : List (K × Y)} {xs cs} {pre : List (Action K X)}
    (begun : run m initial pre = ⟨.working owner w, xs, cs, ys⟩)
    (moves : Later m w v) :
    ∃ n, run m initial (pre ++ List.replicate n .tick) =
      ⟨.working owner v, xs, cs, ys⟩ := by
  induction moves with
  | refl => exact ⟨0, by simpa using begun⟩
  | tail _ move ih =>
    obtain ⟨n, turns⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [List.replicate_succ', ← List.append_assoc, run_append, turns]
    simp [step, move]

theorem realizable {initial final : S}
    {xs : List (K × X)} {cs : List K} {ys : List (K × Y)}
    (h : Serial m initial xs cs ys final) :
    ∃ schedule, run m initial schedule = ⟨.ready final, xs, cs, ys⟩ := by
  induction h with
  | empty => exact ⟨[], rfl⟩
  | @deliver xs cs ys s x y t k _ effect ih =>
    obtain ⟨pre, before⟩ := ih
    obtain ⟨v, moves, done⟩ := effect
    have begun : run m initial (pre ++ [.offer k x]) =
        ⟨.working (some k) (m.start s x), xs ++ [(k, x)], cs, ys⟩ := by
      rw [run_append, before]; rfl
    obtain ⟨n, turns⟩ := schedule_turns m initial _ begun moves
    refine ⟨(pre ++ [.offer k x] ++ List.replicate n .tick) ++ [.tick], ?_⟩
    rw [run_append, turns]
    simp [step, done]
  | @discard xs cs ys s x y t k _ effect ih =>
    obtain ⟨pre, before⟩ := ih
    obtain ⟨v, moves, done⟩ := effect
    have begun : run m initial (pre ++ [.offer k x] ++ [.withdraw k]) =
        ⟨.working none (m.start s x), xs ++ [(k, x)], cs ++ [k], ys⟩ := by
      rw [run_append, run_append, before]
      simp [step]
    obtain ⟨n, turns⟩ := schedule_turns m initial _ begun moves
    refine ⟨(pre ++ [.offer k x] ++ [.withdraw k] ++ List.replicate n .tick) ++ [.tick], ?_⟩
    rw [run_append, turns]
    simp [step, done]

omit [DecidableEq K] in
theorem Serial.balance {initial final : S}
    {xs : List (K × X)} {cs : List K} {ys : List (K × Y)}
    (h : Serial m initial xs cs ys final) :
    xs.length = ys.length + cs.length := by
  induction h with
  | empty => rfl
  | deliver | discard => simp only [List.length_append, List.length_cons, List.length_nil]; omega

omit [DecidableEq K] in
theorem Serial.recipients {initial final : S}
    {xs : List (K × X)} {cs : List K} {ys : List (K × Y)}
    (h : Serial m initial xs cs ys final) :
    List.Sublist (ys.map Prod.fst) (xs.map Prod.fst) := by
  induction h with
  | empty => exact .slnil
  | deliver k _ _ ih =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact ih.append_right [k]
  | discard k _ _ ih =>
    rw [List.map_append]
    exact List.sublist_append_of_sublist_left ih

def Slot.owed : Slot S W K → Nat
  | .working (some _) _ => 1
  | _ => 0

/-- This holds even halfway through a withdrawn request, when no
recipient is owed a reply but the service cannot accept new input. -/
theorem accounting (initial : S) (schedule : List (Action K X)) :
    let o := run m initial schedule
    o.accepted.length = o.delivered.length + o.withdrawn.length + o.slot.owed := by
  suffices ∀ o : Observation S W K X Y, Prefix m initial o →
      o.accepted.length = o.delivered.length + o.withdrawn.length + o.slot.owed from
    this _ (run_prefix m initial schedule)
  intro o h
  cases h with
  | idle done => simpa [Slot.owed] using Serial.balance m done
  | live _ done _ | abandoned _ done _ =>
    have count := Serial.balance m done
    simp [Slot.owed, count, Nat.add_assoc]

namespace Counter

/-- One turn accepts the increment, the next reports its tag and
the new count. No assumption on the scheduler is required. -/
def service : Service Nat (Bool × Nat × Nat) Nat (Nat × Nat) where
  start n tag := (false, n, tag)
  turn
    | (false, n, tag) => .inl (true, n + 1, tag)
    | (true, n, tag) => .inr ((tag, n), n)

private def result : Bool × Nat × Nat → Nat × Nat
  | (false, n, tag) => (tag, n + 1)
  | (true, n, tag) => (tag, n)

theorem resolved {n tag t : Nat} {y : Nat × Nat}
    (h : Resolves service n tag y t) : y = (tag, n + 1) ∧ t = n + 1 := by
  obtain ⟨w, reaches, done⟩ := h
  have inv : result w = (tag, n + 1) := by
    clear done
    induction reaches with
    | refl => rfl
    | @tail a b _ move ih =>
      obtain ⟨flag, count, key⟩ := a
      cases flag <;> simp [service] at move
      subst b
      exact ih
  obtain ⟨flag, count, key⟩ := w
  cases flag <;> simp [service] at done
  obtain ⟨rfl, rfl⟩ := done
  exact ⟨inv, congrArg Prod.snd inv⟩

omit [DecidableEq K] in
theorem updates {initial final : Nat}
    {xs : List (K × Nat)} {cs : List K} {ys : List (K × (Nat × Nat))}
    (h : Serial service initial xs cs ys final) :
    final = initial + xs.length := by
  induction h with
  | empty => rfl
  | deliver _ _ effect ih | discard _ _ effect ih =>
    simp [(resolved effect).2, ih, Nat.add_assoc]

theorem delivered_after_cancellation :
    let o := run service 0 [Action.offer 1 11, .tick, .withdraw 1, .offer 2 22, .tick,
                            .offer 2 22, .tick, .tick]
    o.slot = .ready 2 ∧ o.withdrawn = [1] ∧ o.delivered = [(2, 22, 2)] :=
  ⟨rfl, rfl, rfl⟩

/-- Counting two updates would fail to detect the exchanged recipients. -/
theorem swapped_replies :
    ¬ Serial service 0 [(1, 11), (2, 22)] [] [(2, 11, 1), (1, 22, 2)] 2 := by
  intro h
  have impossible : ¬ List.Sublist [2, 1] [1, 2] := by decide
  exact impossible (Serial.recipients service h)

end Counter

end Mettapedia.Machines.RequestReply
