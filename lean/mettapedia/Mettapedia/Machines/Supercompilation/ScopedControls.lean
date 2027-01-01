module

public import Mettapedia.Machines.Supercompilation.ScopedLifetimes
public import Mettapedia.Machines.ForeignCallbackInterruption

/-!
# Static absence, live replies and interrupted returns

A missing callback removes even the question of polling from residual
control. A present callback can answer differently after each effect.
The caller can keep a closed-over operation across visits only under
the same authority and the same answers to its static reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Supercompilation.Scoped

variable {Owner Effect World : Type}

/-- Absence eliminates installation, polling and share operations on
every path. The protected computation still enters and leaves the gate. -/
def Plain : Code Owner Effect → Prop
  | .halt _ => True
  | .emit .unlock next => Plain next
  | .branch .attempt yes no | .branch (.perform _) yes no => Plain yes ∧ Plain no
  | _ => False

theorem plain_body (k : Exit Owner Effect) (ok : ∀ s, Plain (k s)) (row : List (Step Effect)) :
    Plain (lowerBody none k row) := by
  induction row with
  | nil => exact ok _
  | cons step _ ih =>
    cases step with
    | poll => exact ih
    | perform => exact ⟨ih, ok _⟩

theorem plain_visits (k : Exit Owner Effect) (ok : ∀ s, Plain (k s))
    (rows : List (List (Step Effect))) : Plain (lowerVisits none k rows) := by
  induction rows with
  | nil => exact ok _
  | cons row rest ih =>
    rw [lowerVisits, lowerVisit]
    apply plain_body
    intro s
    split
    · exact ih
    · exact ok _

theorem plain_entry (c : Code Owner Effect) (ok : Plain c) (n : Nat) :
    Plain (lowerEntry none c n) := by
  induction n with
  | zero => simp [lowerEntry, Plain]
  | succ n ih => exact ⟨ok,ih⟩

theorem absent (n : Nat) (rows : List (List (Step Effect))) :
    Plain (compile (none : Option Owner) n rows) := by
  apply plain_entry
  apply plain_visits
  intro s
  simp [Plain]

section Interrupt
open ForeignCallbackInterruption

variable {Source Value Fault Cause : Type}

/-- Hand an interrupted *body* to a guest. Here the guest protocol owns
the two exits. No guest branch runs, no earlier event is replayed, and
the query's cleanup is deferred until the owner closes. -/
theorem interrupted_return (h : Host Owner Effect World) (x : Owner)
    (row : List (Step Effect)) (w : World)
    (cut : (play h (body (some x) row) w).status = .interrupted)
    (action : ForeignCallbackInterruption.Event Source Value Fault (Event Owner Effect) → World → World)
    (guest : Guest Value Fault) (answers : Array Value) (fault : Option Fault)
    (why : Cause) (callback query : Owner) (count : Nat) :
    let actual := execute h (lowerBody (some x) Code.halt row) w []
    let outcome : Outcome Value Fault Cause :=
      ⟨answers, if actual.status = .interrupted then some why else none, fault⟩
    let events := actual.trace.map (ForeignCallbackInterruption.Event.producer (Source := Source)
      (Value := Value) (Fault := Fault))
    let pending := finish action guest outcome callback query
      [.action .unlock, .action (.release x)] actual.world events
    pending.world = (play h (body (some x) row) w).world ∧
      pending.events = (play h (body (some x) row) w).trace.map (.producer) ∧
      pending.released = [.callback callback] ∧
      resumeMany count pending = (List.replicate count (.yielded why), pending) ∧
      (close action pending).released = [.callback callback, .query query] ∧
      close action (close action pending) = close action pending := by
  have same : execute h (lowerBody (some x) Code.halt row) w [] =
      play h (body (some x) row) w := by
    rw [execute_meaning, lowerBody_correct, play_bind]
    simp [Code.meaning, play]
  dsimp only
  rw [same, cut]
  rw [ite_eq_left rfl, interruption_suppresses_guest]
  refine ⟨rfl,rfl,rfl,repeated_resume_no_replay _ why rfl count,?_,owner_close_idempotent _ _⟩
  rfl

end Interrupt

namespace Controls

/-- A write can set the flag between two otherwise identical polls. -/
def changing : Host Nat Nat Nat where
  ask
    | .attempt, w => (true,w)
    | .poll x, w => (decide (x ≤ w),w)
    | .install _, w => (true,w)
    | .perform n, w => (true,w+n)
  act _ w := w

def work : List (List (Step Nat)) := [[.poll, .perform 1, .poll, .perform 7]]

theorem live_poll :
    execute changing (compile (some 1) 1 work) 0 [] =
      ⟨.interrupted, 1, [.reply (.poll 1) false, .reply .attempt true, .action (.retain 1),
          .reply (.install 1) true, .reply (.poll 1) false, .reply (.perform 1) true,
          .reply (.poll 1) true, .action (.clear 1), .action .unlock, .action (.release 1)]⟩ := by
  decide +kernel

/-- Freezing the initial cancellation bit admits an extra effect. -/
def cached : Host Nat Nat Nat :=
  { changing with ask := fun q w =>
      match q with
      | .poll _ => (false,w)
      | _ => changing.ask q w }

theorem stale_poll :
    let p := compile (some 1) 1 work
    (execute cached p 0 []).world = 8 ∧
    (execute changing p 0 []).world = 1 ∧
    (execute cached p 0 []).status ≠ (execute changing p 0 []).status := by
  decide +kernel

theorem before_entry :
    execute changing (compile (some 1) 2 work) 1 [] =
      ⟨.interrupted,1,[.reply (.poll 1) true]⟩ := by
  decide +kernel

/-- A timeout changes what the very next poll observes. -/
theorem cancellation_after_wait :
    let waiting : Host Nat Nat Nat := { changing with ask := fun q w =>
      match q with
      | .attempt => (false,w+1)
      | _ => changing.ask q w }
    execute waiting (compile (some 1) 2 work) 0 [] =
      ⟨.interrupted,1,[.reply (.poll 1) false, .reply .attempt false, .reply (.poll 1) true]⟩ := by
  decide +kernel

theorem bad_setup :
    let blocked : Host Nat Nat Nat := { changing with ask := fun q w =>
      match q with
      | .install _ => (false,w)
      | _ => changing.ask q w }
    (execute blocked (compile (some 1) 1 work) 0 []).life =
      [.acquired, .action (.retain 1), .action .unlock, .action (.release 1)] := by
  decide +kernel

theorem repeated_visits :
    (execute changing (compile (some 1) 1 [[.perform 1],[.poll],[.perform 7]]) 0 []).life =
      [.acquired, .action (.retain 1), .installed 1, .action (.clear 1),
       .installed 1, .action (.clear 1), .action .unlock, .action (.release 1)] := by
  decide +kernel

/-- The gate's identity is part of the authority. Its static reads include
the optional callback. A revision to either condition prevents a hit. -/
def describe (gate : Nat) : Description Nat Nat (Option Nat) (Operation Nat Nat) :=
  fun key => .read key (fun owner => .pure ⟨true,[],⟨owner,1,[.perform gate] :: work⟩⟩)

def noneHere (_ : Nat) : Option Nat := none

def saved := Graph.compile (describe 1) (fun _ => true) noneHere 1 4 [0,0]

theorem retained_choice :
    (saved.map Block.config = [0]) ∧
    (enter? describe 1 saved 1 noneHere 0).isSome ∧
    (enter? describe 1 saved 2 noneHere 0).isNone ∧
    (enter? describe 1 saved 1 (fun _ => some 1) 0).isNone ∧
    (dispatch describe 1 saved 1 (fun _ => some 1) 0).answer.view.owner = some 1 := by
  decide +kernel

end Controls
end Mettapedia.Machines.Supercompilation.Scoped
