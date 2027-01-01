module

public import Mettapedia.GSLT.LanguageDef.OracleProgramsInternal
public import Mettapedia.GSLT.LanguageDef.OracleProgramsDeterminacy

/-!
# A stateful queue and a reply-dependent service client

The first reply decides both which operation occurs next and its argument.
The world accepts many requests this client never makes. The recursive
poller demonstrates the open-control result after any finite slice.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.OraclePrograms.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open OracleExtension OracleRealization OracleTraces

def language := { LanguageDef.Source.empty "QueueService" with types := [TypeDecl.plain "Message"] }
def receiveDecl : OracleDecl := ⟨"receive",[],.base "Message"⟩
def ackDecl : OracleDecl := ⟨"acknowledge",[.base "Message"],.base "Message"⟩
def library : AdmittedLibrary language := ⟨[receiveDecl,ackDecl],by decide⟩
def receiveOp : Admitted library := ⟨receiveDecl,.head _⟩
def ackOp : Admitted library := ⟨ackDecl,.tail _ (.head _)⟩

def receive : Request library := ⟨receiveOp,[]⟩
def acknowledge (value : Pattern) : Request library := ⟨ackOp,[value]⟩
def ack (value : Pattern) : Pattern := .apply "ack" [value]
def finished : Pattern := .apply "done" []
def red : Pattern := .apply "red" []
def blue : Pattern := .apply "blue" []

def client : Program library Pattern :=
  bind (call receive) fun message =>
    if message = finished then pure finished else call (acknowledge message)

/-- The read removes the queue head. The acknowledger echoes only the
message supplied as its sole argument and leaves the queue untouched. -/
def handler : Handler library (List Pattern) := fun op args world =>
  if op = receiveOp then
    match args,world with
    | [], x::rest => some (x,rest)
    | _,_ => none
  else if op = ackOp then
    match args with
    | [x] => some (ack x,world)
    | _ => none
  else none

/-- An independent relational specification of the two operations. -/
inductive Allowed : Behavior library (List Pattern) where
  | receive (x : Pattern) (rest : List Pattern) : Allowed (x::rest) (receive.record x) rest
  | acknowledge (x : Pattern) (w : List Pattern) : Allowed w ((acknowledge x).record (ack x)) w

private theorem different : ackOp ≠ receiveOp := by decide

theorem handler_exact (w : List Pattern) (e : Receipt library) (v : List Pattern) :
    handler e.declaration e.arguments w = some (e.result,v) ↔ Allowed w e v := by
  constructor
  · intro returns
    obtain ⟨op,args,r⟩ := e
    change handler op args w = some (r,v) at returns
    by_cases first : op = receiveOp
    · subst op
      cases args with
      | cons => simp [handler] at returns
      | nil =>
        cases w with
        | nil => simp [handler] at returns
        | cons x rest =>
          obtain ⟨rfl,rfl⟩ : x = r ∧ rest = v := by simpa [handler] using returns
          exact .receive _ _
    · by_cases second : op = ackOp
      · subst op
        cases args with
        | nil => simp [handler,different] at returns
        | cons x rest =>
          cases rest with
          | cons => simp [handler,different] at returns
          | nil =>
            obtain ⟨rfl,rfl⟩ : ack x = r ∧ w = v := by simpa [handler,different] using returns
            exact .acknowledge _ _
      · simp [handler,first,second] at returns
  · rintro (_ | _)
    · rfl
    · simp [handler,acknowledge,Request.record,different]

def valid := [receive.record red,(acknowledge red).record (ack red)]
def changedArgument := [receive.record red,(acknowledge blue).record (ack blue)]
def extra := [receive.record finished,(acknowledge red).record (ack red)]

theorem successful : execute handler client ([red,blue],[]) = some (ack red,([blue],valid.reverse)) := by rfl
theorem empty_queue : execute handler client ([],[]) = none := by rfl

theorem replay_allows_changed_argument : OracleTraces.replay handler [red,blue] changedArgument = some [blue] := rfl
theorem client_refuses_changed_argument : result observe client changedArgument = none := rfl
theorem client_refuses_receipt_after_return : result observe client extra = none := rfl

theorem world_path : (OracleTraces.system Allowed).MultiStep ([red,blue],[]) ([blue],changedArgument.reverse) :=
  (OracleTraces.replay_iff_recorded_path handler_exact _ _ _).mp replay_allows_changed_argument

theorem no_program_path (answer : Pattern) :
    ¬ ∃ d, observe d = .returned answer ∧
      (system observe Allowed).MultiStep (client,[red,blue],[]) (d,[blue],changedArgument.reverse) := by
  intro run
  have accepts := ((completed_iff observe client answer _ _ changedArgument).mp run).1
  rw [client_refuses_changed_argument] at accepts
  cases accepts

theorem program_path :
    (system observe Allowed).MultiStep (client,[red,blue],[]) (pure (ack red),[blue],valid.reverse) :=
  execute_sound handler (fun w e v => (handler_exact w e v).mp) client (ack red) _ _ valid successful

/-- A recursive service that issues the same acknowledgment after every reply. -/
def poll : Unit → Observation library Pattern Unit :=
  fun _ => .request (acknowledge blue) (fun _ => ())

def pollEvent := (acknowledge blue).record (ack blue)

theorem polling_slice (fuel : Nat) (w : List Pattern) (log : List (Receipt library)) :
    execute handler (slice poll fuel ()) (w,log) = some (.inr (), (w,List.replicate fuel pollEvent ++ log)) := by
  induction fuel generalizing log with
  | zero => rfl
  | succ n ih =>
    change execute handler (perform (acknowledge blue) (fun _ => slice poll n ())) (w,log) = _
    rw [execute_perform]
    change execute handler (slice poll n ()) (w,pollEvent::log) = _
    rw [ih,List.replicate_succ']
    simp

/-- Every finite prefix of this one infinite execution is authorized.
Exhausting fuel still returns the residual control. -/
theorem infinite_poll (w : List Pattern) :
    ∃ stream : Nat → (system poll Allowed).Term, stream 0 = ((),w,[]) ∧
      ∀ n, (system poll Allowed).Step (stream n) (stream (n+1)) := by
  refine ⟨fun n => ((),w,List.replicate n pollEvent),rfl,fun n => ?_⟩
  exact ⟨pollEvent,rfl,Allowed.acknowledge _ _,List.replicate_succ⟩


def payloadSize : Pattern → Nat
  | .collection .vec items none => items.length
  | _ => 0

def batch : Program library Unit :=
  bind (call receive) fun value => bind (slice poll (payloadSize value) ()) (fun _ => pure ())

def workload (n : Nat) : Pattern := .collection .vec (List.replicate n red) none

/-- This one well-founded program admits arbitrarily long finite branches
as its input varies. Each additional message component causes a real receipt. -/
theorem batch_branches (n : Nat) :
    execute handler batch ([workload n],[]) =
      some ((),([],List.replicate n pollEvent ++ [receive.record (workload n)])) := by
  unfold batch
  rw [execute_bind]
  have read : execute handler (call receive) ([workload n],[]) =
    some (workload n,([], [receive.record (workload n)])) := rfl
  rw [read]
  change execute handler (bind (slice poll (payloadSize (workload n)) ()) (fun _ => pure ()))
    ([],[receive.record (workload n)]) = _
  rw [execute_bind,polling_slice]
  simp [payloadSize,workload]

theorem unbounded_finite_branches (n : Nat) :
    ∃ log, execute handler batch ([workload n],[]) = some ((),([],log)) ∧ log.length = n+1 :=
  ⟨_,batch_branches n,by simp⟩

def spin : Internal.Machine library Pattern Unit := fun _ => .request none (fun _ => ())

theorem spin_open (n : Nat) (w : List Pattern) (log : List (Receipt library)) :
    execute handler (Internal.bounded spin n ()) (w,log) = some (.inr (), (w,log)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- An infinite computation with no externally recorded action. -/
theorem spin_forever (w : List Pattern) :
    ∃ stream : Nat → (Internal.system spin Allowed).Term, stream 0 = ((),w,[]) ∧
      ∀ n, (Internal.system spin Allowed).Step (stream n) (stream (n+1)) :=
  ⟨fun _ => ((),w,[]),rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem spin_never_returns (n : Nat) (w : List Pattern) (a : Pattern) (v : List Pattern) (log : List (Receipt library)) :
    execute handler (Internal.bounded spin n ()) (w,[]) ≠ some (.inl a,(v,log)) := by
  rw [spin_open]; simp

inductive OneRead where
  | idle
  | waiting
  | finished (reply : Pattern)

def oneRead : Internal.Machine library Pattern OneRead
  | .idle => .request none (fun _ => .waiting)
  | .waiting => .request (some receive) .finished
  | .finished r => .returned r

theorem silent_before_read :
    execute handler (Internal.bounded oneRead 1 .idle) ([red],[]) =
      some (.inr .waiting,([red],[])) := rfl

theorem completed_read :
    execute handler (Internal.bounded oneRead 3 .idle) ([red],[]) =
      some (.inl red,([],[receive.record red])) := rfl


/-- An underspecified read on the same world can return either color.
The ordinary queue handler remains sound, while no deterministic handler
can realize both choices for a single request and world. -/
def loose : Behavior library (List Pattern) := fun w e v =>
  Allowed w e v ∨ (w = [red] ∧ e = receive.record blue ∧ v = [])

theorem sound_for_loose (w : List Pattern) (e : Receipt library) (v : List Pattern)
    (ok : handler e.declaration e.arguments w = some (e.result,v)) : loose w e v :=
  Or.inl ((handler_exact w e v).mp ok)

theorem no_exact_handler_for_loose :
    ¬ ∃ h : Handler library (List Pattern),
      ∀ w e v, h e.declaration e.arguments w = some (e.result,v) ↔ loose w e v := by
  intro exactHandler
  have uniqueness := (exact_handler_iff loose).mp exactHandler
  have eq := (uniqueness [red] receive red blue [] [] (.inl (.receive red [])) (.inr ⟨rfl,rfl,rfl⟩)).1
  exact (by decide : red ≠ blue) eq

end Mettapedia.GSLT.LanguageDef.OraclePrograms.Controls
