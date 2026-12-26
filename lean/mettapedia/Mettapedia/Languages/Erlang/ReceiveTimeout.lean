module

public import Mettapedia.Languages.Erlang.MailboxSelection

/-!
# A receive with a time limit

A process in `receive ... after` holds its messages in the order in which they came, and the time that
is left of the limit. The first look at the messages comes before the clock is started. Afterwards the
process sleeps until something decides the receive.

* A message that is accepted may decide it, and so may the end of the time. When both are there before
  the process runs again, either is a permitted answer (`Awake.both`): the language leaves the time
  between the sending of a message and its arrival unspecified, and the runtime system itself gives both
  answers.
* The answer is one of the two (`Answer`), so a receive never both takes a message and times out.
* A timeout takes nothing: the queue is what it was (`decides_timedOut`), a message that comes later
  joins its end (`later_message_stays`).
* Messages that are not accepted do not move the end of the time (`left_happens`).
* With the limit zero the first look decides (`first_zero`): a message that is there is received, and
  only if none is accepted does the receive time out.

A rule that asks for the message first and for the end of the time second always gives a permitted answer
(`messageFirst_permitted`), and so does the other order (`timeFirst_permitted`). They differ only when both
are there (`orders_differ_iff`). With the message first, a receive never times out beside a message
that it accepts (`messageFirst_keeps_no_accepted`). The runtime system does not promise this.

Erlang/OTP reference manual, *Expressions*, section Receive; *Processes*, section Delivery of Signals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.ReceiveTimeout

variable {α β : Type*}

/-- What can happen to a sleeping process: a message comes, or one unit of time passes. -/
inductive Happening (α : Type*) where
  | message (value : α)
  | tick

/-- A process inside a receive: its messages in the order in which they came, and the time left. -/
structure Waiting (α : Type*) where
  queue : List α
  left : Nat

inductive Answer (α β : Type*) where
  | received (result : β) (queue : List α)
  | timedOut (queue : List α)

def Waiting.happens (waiting : Waiting α) : Happening α → Waiting α
  | .message value => {waiting with queue := waiting.queue ++ [value]}
  | .tick => {waiting with left := waiting.left - 1}

/-! ## The first look -/

/-- The first look at the queue, with the limit of the receive: an answer, or the process sleeps. -/
def first (select : α → Option β) (limit : Nat) (queue : List α) : Answer α β ⊕ Waiting α :=
  match Mailbox.selectFirst select queue with
  | some (result, rest) => .inl (.received result rest)
  | none => match limit with
    | 0 => .inl (.timedOut queue)
    | left + 1 => .inr ⟨queue, left + 1⟩

theorem first_received {select : α → Option β} {queue rest : List α} {result : β}
    (selected : Mailbox.selectFirst select queue = some (result, rest)) (limit : Nat) :
    first select limit queue = .inl (.received result rest) := by
  simp [first, selected]

/-- With the limit zero the process does not sleep, and it times out only if no message is accepted. -/
theorem first_zero (select : α → Option β) (queue : List α) :
    first select 0 queue = match Mailbox.selectFirst select queue with
      | some (result, rest) => .inl (.received result rest)
      | none => .inl (.timedOut queue) := by
  cases selected : Mailbox.selectFirst select queue <;> simp [first, selected]

theorem first_sleeps {select : α → Option β} {queue : List α} {limit : Nat} {waiting : Waiting α}
    (sleeps : first select limit queue = .inr waiting) :
    waiting = ⟨queue, limit⟩ ∧ limit ≠ 0 ∧ ∀ message ∈ queue, select message = none := by
  unfold first at sleeps
  split at sleeps
  · cases sleeps
  · rename_i none_
    split at sleeps
    · cases sleeps
    · cases sleeps
      exact ⟨rfl, Nat.succ_ne_zero _, (Mailbox.selectFirst_none_iff select queue).mp none_⟩

/-! ## A process that runs again -/

/-- **The permitted answers when a process that slept runs again.** -/
inductive Awake (select : α → Option β) (waiting : Waiting α) : Answer α β → Prop
  | message {result : β} {rest : List α} (selected : Mailbox.selectFirst select waiting.queue = some (result, rest)) :
      Awake select waiting (.received result rest)
  | time (over : waiting.left = 0) : Awake select waiting (.timedOut waiting.queue)

theorem decides_received {select : α → Option β} {waiting : Waiting α} {result : β} {rest : List α} :
    Awake select waiting (.received result rest) ↔
      Mailbox.selectFirst select waiting.queue = some (result, rest) :=
  ⟨fun awake => by cases awake; assumption, .message⟩

/-- A timeout needs the end of the time, and takes no message. -/
theorem decides_timedOut {select : α → Option β} {waiting : Waiting α} {queue : List α} :
    Awake select waiting (.timedOut queue) ↔ waiting.left = 0 ∧ queue = waiting.queue := by
  constructor
  · rintro ⟨⟩
    exact ⟨by assumption, rfl⟩
  · rintro ⟨over, rfl⟩
    exact .time over

/-- The process sleeps on exactly when no message is accepted and time is left. -/
theorem sleeps_on_iff (select : α → Option β) (waiting : Waiting α) :
    (∀ answer, ¬ Awake select waiting answer) ↔
      (∀ message ∈ waiting.queue, select message = none) ∧ waiting.left ≠ 0 := by
  rw [← Mailbox.selectFirst_none_iff]
  constructor
  · intro asleep
    refine ⟨?_, fun over => asleep _ (.time over)⟩
    cases selected : Mailbox.selectFirst select waiting.queue with
    | none => rfl
    | some found => exact absurd (.message selected) (asleep (.received found.1 found.2))
  · rintro ⟨nothing, left⟩ answer awake
    cases awake with
    | message selected => simp [nothing] at selected
    | time over => exact left over

/-- **Both answers are permitted when both are there.** -/
theorem Awake.both {select : α → Option β} {waiting : Waiting α} {result : β} {rest : List α}
    (selected : Mailbox.selectFirst select waiting.queue = some (result, rest)) (over : waiting.left = 0) :
    Awake select waiting (.received result rest) ∧ Awake select waiting (.timedOut waiting.queue) :=
  ⟨.message selected, .time over⟩

/-! ## Time and messages -/

def ticks : List (Happening α) → Nat
  | [] => 0
  | .tick :: rest => ticks rest + 1
  | .message _ :: rest => ticks rest

def messages : List (Happening α) → List α
  | [] => []
  | .tick :: rest => messages rest
  | .message value :: rest => value :: messages rest

/-- **Messages do not move the end of the time.** -/
theorem left_happens (waiting : Waiting α) (happenings : List (Happening α)) :
    (happenings.foldl Waiting.happens waiting).left = waiting.left - ticks happenings := by
  induction happenings generalizing waiting with
  | nil => rfl
  | cons happening rest ih =>
      rw [List.foldl_cons, ih]
      cases happening <;> simp only [Waiting.happens, ticks]
      omega

/-- Every message joins the end of the queue, also one that comes after the time is over. -/
theorem queue_happens (waiting : Waiting α) (happenings : List (Happening α)) :
    (happenings.foldl Waiting.happens waiting).queue = waiting.queue ++ messages happenings := by
  induction happenings generalizing waiting with
  | nil => simp [messages]
  | cons happening rest ih =>
      rw [List.foldl_cons, ih]
      cases happening <;> simp [Waiting.happens, messages]

/-- A message that comes after a timeout is the last of what the process still holds. -/
theorem later_message_stays (select : α → Option β) (waiting : Waiting α) (late : α) {queue : List α}
    (timedOut : Awake select waiting (.timedOut queue)) :
    (waiting.happens (.message late)).queue = queue ++ [late] := by
  rw [(decides_timedOut.mp timedOut).2]
  rfl

/-! ## The two orders of asking -/

/-- Ask for a message first, then for the end of the time. -/
def messageFirst (select : α → Option β) (waiting : Waiting α) : Option (Answer α β) :=
  match Mailbox.selectFirst select waiting.queue with
  | some (result, rest) => some (.received result rest)
  | none => if waiting.left = 0 then some (.timedOut waiting.queue) else none

/-- Ask for the end of the time first, then for a message. -/
def timeFirst (select : α → Option β) (waiting : Waiting α) : Option (Answer α β) :=
  if waiting.left = 0 then some (.timedOut waiting.queue)
  else (Mailbox.selectFirst select waiting.queue).map fun found => .received found.1 found.2

theorem messageFirst_permitted {select : α → Option β} {waiting : Waiting α} {answer : Answer α β}
    (asked : messageFirst select waiting = some answer) : Awake select waiting answer := by
  unfold messageFirst at asked
  split at asked
  · rename_i selected
    cases asked
    exact .message selected
  · split at asked
    · rename_i over
      cases asked
      exact .time over
    · cases asked

theorem timeFirst_permitted {select : α → Option β} {waiting : Waiting α} {answer : Answer α β}
    (asked : timeFirst select waiting = some answer) : Awake select waiting answer := by
  unfold timeFirst at asked
  split at asked
  · rename_i over
    cases asked
    exact .time over
  · obtain ⟨found, selected, rfl⟩ := Option.map_eq_some_iff.mp asked
    exact .message selected

/-- Either order answers whenever some answer is permitted. -/
theorem asked_none_iff (select : α → Option β) (waiting : Waiting α) :
    (messageFirst select waiting = none ↔ ∀ answer, ¬ Awake select waiting answer) ∧
      (timeFirst select waiting = none ↔ ∀ answer, ¬ Awake select waiting answer) := by
  rw [sleeps_on_iff, ← Mailbox.selectFirst_none_iff]
  constructor
  · cases selected : Mailbox.selectFirst select waiting.queue <;> by_cases over : waiting.left = 0 <;>
      simp [messageFirst, selected, over]
  · cases selected : Mailbox.selectFirst select waiting.queue <;> by_cases over : waiting.left = 0 <;>
      simp [timeFirst, selected, over]

/-- **The two orders differ exactly when a message is accepted and the time is over.** -/
theorem orders_differ_iff (select : α → Option β) (waiting : Waiting α) :
    messageFirst select waiting ≠ timeFirst select waiting ↔
      (∃ message ∈ waiting.queue, select message ≠ none) ∧ waiting.left = 0 := by
  have accepted : (∃ message ∈ waiting.queue, select message ≠ none) ↔
      Mailbox.selectFirst select waiting.queue ≠ none := by
    rw [ne_eq, Mailbox.selectFirst_none_iff]
    push Not
    rfl
  rw [accepted]
  cases selected : Mailbox.selectFirst select waiting.queue <;> by_cases over : waiting.left = 0 <;>
    simp [messageFirst, timeFirst, selected, over]

/-- **With the message first, a timeout leaves no message that the receive accepts.** -/
theorem messageFirst_keeps_no_accepted {select : α → Option β} {waiting : Waiting α} {queue : List α}
    (timedOut : messageFirst select waiting = some (.timedOut queue)) :
    ∀ message ∈ queue, select message = none := by
  unfold messageFirst at timedOut
  split at timedOut
  · cases timedOut
  · rename_i nothing
    split at timedOut
    · cases timedOut
      exact (Mailbox.selectFirst_none_iff select waiting.queue).mp nothing
    · cases timedOut

namespace Controls

def even (n : Nat) : Option Nat := if n % 2 = 0 then some n else none

/-- The time is over and an accepted message is there: one order receives it, the other leaves it. -/
theorem orders_differ :
    messageFirst even ⟨[1, 2, 3], 0⟩ = some (.received 2 [1, 3]) ∧
      timeFirst even ⟨[1, 2, 3], 0⟩ = some (.timedOut [1, 2, 3]) := ⟨rfl, rfl⟩

/-- With time left both receive it, and without an accepted message both sleep on. -/
theorem orders_agree :
    messageFirst even ⟨[1, 2, 3], 1⟩ = timeFirst even ⟨[1, 2, 3], 1⟩ ∧
      messageFirst even ⟨[1, 3], 1⟩ = none ∧ timeFirst even ⟨[1, 3], 1⟩ = none := ⟨rfl, rfl, rfl⟩

/-- At the first look a message that is there is received, also with the limit zero. -/
theorem zero_receives : first even 0 [1, 2] = .inl (.received 2 [1]) ∧ first even 0 [1] = .inl (.timedOut [1]) :=
  ⟨rfl, rfl⟩

end Controls

#print axioms sleeps_on_iff
#print axioms left_happens
#print axioms orders_differ_iff
#print axioms messageFirst_keeps_no_accepted

end Mettapedia.Languages.Erlang.ReceiveTimeout
