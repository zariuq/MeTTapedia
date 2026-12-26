module

public import Mettapedia.GSLT.Coordination.InteractionLaws.PrivateNames
public import Mettapedia.Languages.Erlang.MachineValues
public import Mettapedia.Languages.Erlang.Actors
public import Mettapedia.Languages.Erlang.Assembly

/-!
# An Erlang process is private until its identity is told

An Erlang process is reached through its identity. Armstrong says what follows from that: "If we do not know the name of
a process we cannot interact with it in any way, thus the system is secure", and "If a name is never published there are
no security problems". `PrivateNames` proves such a law for every system that finds what it uses and makes no name up.
This module shows that the library's model of local Erlang processes (`Languages/Erlang/Actors`) is one of them, with
the steps of the model itself: `acts_iff` says that these are the steps of its scheduler, and `schedule_run` that every
schedule is a run.

## The notions

* The things that are there are the processes, and the messages on their way (`parts`).
* A part *has* an identity (`Has`) if one of its values does; if it is the process with that identity, since a process
  can ask for its own; or if it is a message to that process, since who sends it has the identity. Who sent a message
  isn't delivered with it.
* Each part belongs to one process (`Part.owner`): a process to itself, a message to the process that it goes to. Nobody
  else can look at it. A part is `Outside` if its owner isn't among those whom the identity may go round.
* An identity is *told* when a part outside has it.

## What is proved

| the law | theorem |
|---|---|
| Until the identity is told, nothing that a process outside uses or makes has it. | `identity_private_until_told` |
| So no process outside sends anything there. | `outsiders_send_nothing` |
| Whoever has it was told, by one that had it. | `told_by_one_who_had_it` |
| It is told first by one inside, that sends it to one outside, or that starts one outside with it. | `first_told` |
| A new process has a new identity: only itself and who started it have it. | `new_identity` |
| So a new process is private until its identity is told. | `new_identity_private` |

## The conditions

Each has a case that shows what happens without it.

* Nobody has told it yet, and at the beginning nothing outside has it (`Controls.private_needs_silence`,
  `Controls.private_needs_start`).
* The hidden identities are given already: the next one may go to anybody (`Controls.private_needs_given`).
* For a new process, the one that started it and the new one itself belong to those inside
  (`Controls.new_private_needs_both`). Whom else one counts among them is free. They may be processes that everybody can
  send to, since what is sent to a process only that process looks at (`Controls.inside_is_not_told`). A channel of the
  rho calculus is different there: whoever has its name can receive on it.
* The identity of a new process is new because the counter is past all identities that are anywhere (`Counted`). This is
  so at the beginning of a program, and every step keeps it (`Counted.begin`, `Counted.step`). The model looks whether a
  process with this identity exists, and doesn't look at the values (`Controls.new_needs_counted`).

A whole program that is told an identity and uses it is in `Controls.introduced`, and one that isn't in
`Controls.not_introduced`.

## What this isn't

This is a law of the model. The model has no operation that makes an identity from anything else. Erlang has some: in
the module `erlang` of the runtime system, `processes/0` lists all processes of the node, and `list_to_pid/1` makes an
identity from a text. A step that did that would break the law (`Controls.made_up`). Registered names, links and
monitors are not in the model either.

## Literature

* J. Armstrong, *Making reliable distributed systems in the presence of software errors*, PhD thesis, Royal Institute of
  Technology, Stockholm, 2003, section 2.4.4, "Names of processes".
* Erlang/OTP, *ERTS Reference Manual*, module `erlang`: `spawn/1`, `processes/0`, `list_to_pid/1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.ErlangIdentities

open Interaction
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.ActorSystem (resume stopped)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

/-! ## The parts of an actor system -/

/-- What an actor system holds: its processes, and the messages that are on their way. -/
inductive Part where
  | process (process : LocalProcess)
  | sent (message : Envelope Value)

noncomputable instance : DecidableEq Part := Classical.decEq _

/-- The parts of a system, without their order. -/
def parts (system : ActorSystem) : Multiset Part :=
  (system.processes : Multiset LocalProcess).map .process + (system.network : Multiset (Envelope Value)).map .sent

/-- All values that a part has. A process can ask for its own identity, and who sends a message has the identity that
it goes to. Who sent it isn't delivered with it. -/
def Part.All (P : Value → Prop) : Part → Prop
  | .process p => P (.pid p.identity) ∧ p.machine.All P ∧ ∀ v ∈ p.mailbox.contents, P v
  | .sent m => P (.pid m.key.receiver) ∧ P m.payload

theorem Part.All.mono {P Q : Value → Prop} (more : ∀ v, P v → Q v) {x : Part} (has : x.All P) : x.All Q := by
  cases x with
  | process p => exact ⟨more _ has.1, has.2.1.mono more, fun v member => more v (has.2.2 v member)⟩
  | sent m => exact ⟨more _ has.1, more _ has.2⟩

/-- **The part has one of these identities.** -/
def Has (hidden : ℕ → Prop) (x : Part) : Prop := ¬ x.All (Value.Without hidden)

noncomputable instance (hidden : ℕ → Prop) : DecidablePred (Has hidden) := fun _ => Classical.propDecidable _

/-! ## What the steps take and make -/

/-- **A turn**: a process does something and is there again afterwards, together with what it has sent. -/
def turn (process after : LocalProcess) (sent : Multiset Part) : Rule Part :=
  ⟨{.process process}, 0, .process after ::ₘ sent, fun _ => false⟩

/-- **A birth**: a process starts another one, with an identity that is nowhere yet. -/
noncomputable def birth (process after child : LocalProcess) : Rule Part :=
  ⟨{.process process}, 0, {.process after, .process child}, fun x => decide (Has (· = child.identity) x)⟩

/-- The process with the message in its mailbox. -/
def receive (message : Envelope Value) (process : LocalProcess) : LocalProcess :=
  {process with mailbox := process.mailbox.deliver message.payload}

/-- The message goes to this process, and the process hasn't ended. -/
def reaches (message : Envelope Value) (process : LocalProcess) : Bool :=
  process.identity = message.key.receiver && !stopped process.machine

/-- **A delivery**: a message comes to those that it reaches. That is one process, or none if it has ended. -/
def delivery (message : Envelope Value) (who : List LocalProcess) : Rule Part :=
  ⟨.sent message ::ₘ (who : Multiset LocalProcess).map .process, 0,
    (who : Multiset LocalProcess).map fun p => .process (receive message p), fun _ => false⟩

/-- **The steps of an actor system**, each with what it takes and makes. -/
inductive Acts (system : ActorSystem) : Rule Part → ActorSystem → Prop
  | goesOn {index : ℕ} {process after : LocalProcess} (found : system.processes[index]? = some process)
      (step : system.execute? index = .ok (some (system.replace index after))) :
      Acts system (turn process after 0) (system.replace index after)
  | sends {index : ℕ} {process : LocalProcess} {receiver : ℕ} {message : Value} {continuation : Continuation}
      (found : system.processes[index]? = some process)
      (asks : process.machine = .request (.send receiver message) continuation) :
      Acts system (turn process (resume process [message] continuation) {.sent ⟨⟨process.identity, receiver⟩, message⟩})
        {system.replace index (resume process [message] continuation) with
          network := Network.send ⟨⟨process.identity, receiver⟩, message⟩ system.network}
  | starts {index : ℕ} {process : LocalProcess} {function : FunctionRef} {captured : Environment}
      {continuation : Continuation} {machine : MachineState} (found : system.processes[index]? = some process)
      (asks : process.machine = .request (.spawn (.closure 0 function captured)) continuation)
      (free : (system.processes.any fun other => other.identity == system.nextPid) = false)
      (begins : applyClosure system.program (.closure 0 function captured) [] [] = .ok machine) :
      Acts system (birth process (resume process [.pid system.nextPid] continuation) ⟨system.nextPid, machine, {}⟩)
        {system with
          processes := system.processes.set index (resume process [.pid system.nextPid] continuation) ++
            [⟨system.nextPid, machine, {}⟩]
          nextPid := system.nextPid + 1}
  | arrives {index : ℕ} {message : Envelope Value} {rest : List (Envelope Value)}
      (first : Network.deliverAt? index system.network = some (message, rest)) :
      Acts system (delivery message (system.processes.filter (reaches message)))
        {system with
          network := rest
          processes := system.processes.map fun p => if reaches message p then receive message p else p}

/-! ### What a mailbox holds after a look -/

section Mailboxes

variable {α : Type*} {box after : Mailbox α} {message : α}

theorem peek_mem (seen : box.peek = some message) : message ∈ box.contents :=
  List.mem_append_right _ (List.mem_of_mem_head? seen)

theorem next_mem (next : box.next? = some after) (there : message ∈ after.contents) : message ∈ box.contents := by
  obtain ⟨saved, front, rear⟩ := box
  cases front with
  | nil => cases next
  | cons first rest => cases next; rwa [Mailbox.next_contents] at there

theorem remove_mem (removed : box.remove? = some after) (there : message ∈ after.contents) :
    message ∈ box.contents := by
  obtain ⟨saved, front, rear⟩ := box
  cases front with
  | nil => cases removed
  | cons first rest =>
      cases removed
      simp only [Mailbox.contents, Mailbox.unread, List.reverse_nil, List.nil_append, List.mem_append, List.mem_reverse,
        List.mem_cons] at there ⊢
      tauto

end Mailboxes

theorem ok_of_mapError {ε δ α : Type*} {f : ε → δ} {x : Except ε α} {a : α} (same : x.mapError f = .ok a) :
    x = .ok a := by
  cases x <;> cases same; rfl

/-- What the model does with a process whose turn it is: the process goes on by itself, it sends, or it starts another
one. By itself it stays the same process and gets no value that it didn't have. -/
theorem execute_cases {system next : ActorSystem} {index : ℕ} (step : system.execute? index = .ok (some next)) :
    ∃ process, system.processes[index]? = some process ∧
      ((∃ after, next = system.replace index after ∧ after.identity = process.identity ∧
          ∀ P, ByParts P → Part.All P (.process process) → Part.All P (.process after)) ∨
        (∃ receiver message continuation, process.machine = .request (.send receiver message) continuation ∧
          next = {system.replace index (resume process [message] continuation) with
            network := Network.send ⟨⟨process.identity, receiver⟩, message⟩ system.network}) ∨
        ∃ function captured continuation machine,
          process.machine = .request (.spawn (.closure 0 function captured)) continuation ∧
          (system.processes.any fun other => other.identity == system.nextPid) = false ∧
          applyClosure system.program (.closure 0 function captured) [] [] = .ok machine ∧
          next = {system with
            processes := system.processes.set index (resume process [.pid system.nextPid] continuation) ++
              [⟨system.nextPid, machine, {}⟩]
            nextPid := system.nextPid + 1}) := by
  unfold ActorSystem.execute? at step
  cases found : system.processes[index]? with
  | none => rw [found] at step; cases step
  | some process =>
      refine ⟨process, rfl, ?_⟩
      simp only [found] at step
      cases machine : process.machine with
      | request request continuation =>
          have kept : ∀ {P : Value → Prop}, Part.All P (.process process) →
              request.All P ∧ ∀ frame ∈ continuation, frame.All P := fun has => by
            have own := has.2.1
            rwa [machine] at own
          replace step : system.request? index process request continuation = .ok (some next) := by
            simpa only [machine] using step
          cases request with
          | self =>
              cases step
              exact Or.inl ⟨_, rfl, rfl, fun P parts has => ⟨has.1, ⟨by simpa using has.1, (kept has).2⟩, has.2.2⟩⟩
          | send receiver message => cases step; exact Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩)
          | spawn function =>
              cases function with
              | closure arity function captured =>
                  cases arity with
                  | succ arity => simp [ActorSystem.request?] at step
                  | zero =>
                      simp only [ActorSystem.request?] at step
                      split at step
                      · cases step
                      · rename_i free
                        cases begins : applyClosure system.program (.closure 0 function captured) [] [] with
                        | error error => rw [begins] at step; cases step
                        | ok child =>
                            rw [begins] at step
                            cases step
                            exact Or.inr (Or.inr ⟨_, _, _, _, rfl, by simpa using free, begins, rfl⟩)
              | literal _ | pid _ | tuple _ | cons _ _ => simp [ActorSystem.request?] at step
          | peekMessage =>
              cases step
              refine Or.inl ⟨_, rfl, rfl, fun P parts has => ⟨has.1, ⟨?_, (kept has).2⟩, ?_⟩⟩
              · cases seen : process.mailbox.normalize.peek with
                | none => simpa [seen] using ⟨parts.boolean false, parts.literal _⟩
                | some message =>
                    have own := has.2.2 message (Mailbox.contents_normalize process.mailbox ▸ peek_mem seen)
                    simpa [seen] using ⟨parts.boolean true, own⟩
              · simpa [resume, Mailbox.contents_normalize] using has.2.2
          | nextMessage =>
              simp only [ActorSystem.request?] at step
              cases cursor : process.mailbox.normalize.next? with
              | none => simp [cursor] at step
              | some box =>
                  rw [cursor] at step
                  cases step
                  refine Or.inl ⟨_, rfl, rfl, fun P parts has => ⟨has.1, ⟨?_, (kept has).2⟩, ?_⟩⟩
                  · simpa using parts.boolean true
                  · exact fun v there => has.2.2 v (Mailbox.contents_normalize process.mailbox ▸ next_mem cursor there)
          | removeMessage =>
              simp only [ActorSystem.request?] at step
              cases cursor : process.mailbox.normalize.remove? with
              | none => simp [cursor] at step
              | some box =>
                  rw [cursor] at step
                  cases step
                  refine Or.inl ⟨_, rfl, rfl, fun P parts has => ⟨has.1, ⟨?_, (kept has).2⟩, ?_⟩⟩
                  · simpa using parts.boolean true
                  · exact fun v there => has.2.2 v
                      (Mailbox.contents_normalize process.mailbox ▸ remove_mem cursor there)
          | waitInfinity =>
              simp only [ActorSystem.request?] at step
              split at step
              · cases step
              · cases step
                exact Or.inl ⟨_, rfl, rfl, fun P parts has =>
                  ⟨has.1, ⟨by simpa using parts.boolean false, (kept has).2⟩, has.2.2⟩⟩
      | evaluate _ _ _ | returned _ _ | choose _ _ _ _ | halted _ =>
          simp only [machine] at step
          cases advanced : (process.machine.step? system.program).mapError ActorError.sequential with
          | error error => rw [← machine, advanced] at step; cases step
          | ok progress =>
              rw [← machine, advanced] at step
              cases progress with
              | none => cases step
              | some target =>
                  cases step
                  exact Or.inl ⟨_, rfl, rfl, fun P parts has =>
                    ⟨has.1, parts.step has.2.1 (ok_of_mapError advanced), has.2.2⟩⟩

/-- **These are the steps of the model**: a choice of its scheduler does something exactly if one of these steps does
it. -/
theorem acts_iff {system next : ActorSystem} :
    (∃ choice, system.step? choice = .ok (some next)) ↔ ∃ ρ, Acts system ρ next := by
  constructor
  · rintro ⟨choice, step⟩
    cases choice with
    | execute index =>
        obtain ⟨process, found, own | send | start⟩ := execute_cases step
        · obtain ⟨after, rfl, _, _⟩ := own
          exact ⟨_, .goesOn found step⟩
        · obtain ⟨receiver, message, continuation, asks, rfl⟩ := send
          exact ⟨_, .sends found asks⟩
        · obtain ⟨function, captured, continuation, machine, asks, free, begins, rfl⟩ := start
          exact ⟨_, .starts found asks free begins⟩
    | deliver index =>
        have delivered : system.deliver? index = some next := Except.ok.inj step
        unfold ActorSystem.deliver? at delivered
        cases first : Network.deliverAt? index system.network with
        | none => rw [first] at delivered; cases delivered
        | some pair =>
            rw [first] at delivered
            cases delivered
            exact ⟨_, .arrives first⟩
  · rintro ⟨ρ, acts⟩
    cases acts with
    | goesOn found step => exact ⟨.execute _, step⟩
    | @sends index _ _ _ _ found asks =>
        refine ⟨.execute index, ?_⟩
        simp only [ActorSystem.step?, ActorSystem.execute?, found, asks, ActorSystem.request?]
        rfl
    | @starts index _ _ _ _ _ found asks free begins =>
        refine ⟨.execute index, ?_⟩
        simp only [ActorSystem.step?, ActorSystem.execute?, found, asks, ActorSystem.request?, free, begins]
        rfl
    | @arrives index _ _ first =>
        refine ⟨.deliver index, ?_⟩
        simp only [ActorSystem.step?, ActorSystem.deliver?, first]
        rfl

/-! ## What the steps make comes from what they take -/

theorem Acts.nextPid_le {system next : ActorSystem} {ρ : Rule Part} (acts : Acts system ρ next) :
    system.nextPid ≤ next.nextPid := by
  cases acts with
  | starts => exact Nat.le_succ _
  | _ => exact Nat.le_refl _

/-- A process that goes on by itself stays the same process, and gets no value that it didn't have. -/
theorem goes_on {system : ActorSystem} {index : ℕ} {process after : LocalProcess}
    (found : system.processes[index]? = some process)
    (step : system.execute? index = .ok (some (system.replace index after))) :
    after.identity = process.identity ∧
      ∀ P, ByParts P → Part.All P (.process process) → Part.All P (.process after) := by
  obtain ⟨process', found', here | send | start⟩ := execute_cases step
  · obtain ⟨after', same, keeps⟩ := here
    obtain rfl : process = process' := Option.some.inj (found.symm.trans found')
    have inside : index < system.processes.length := (List.getElem?_eq_some_iff.mp found).1
    have : after = after' := by
      have := congrArg (fun s : ActorSystem => s.processes[index]?) same
      simpa [ActorSystem.replace, inside] using this
    exact this ▸ keeps
  · obtain ⟨receiver, message, continuation, _, same⟩ := send
    have := congrArg (fun s : ActorSystem => s.network.length) same
    simp [ActorSystem.replace, Network.send] at this
  · obtain ⟨_, _, _, _, _, _, _, same⟩ := start
    have := congrArg ActorSystem.nextPid same
    simp [ActorSystem.replace] at this

/-- **A step makes its values from those it takes.** Only a start brings a new one, the identity of the new process. -/
theorem Acts.values {system next : ActorSystem} {ρ : Rule Part} (acts : Acts system ρ next) {P : Value → Prop}
    (byParts : ByParts P) (new : next.nextPid ≠ system.nextPid → P (.pid system.nextPid))
    (has : ∀ x ∈ ρ.redex, x.All P) : ∀ x ∈ ρ.make, x.All P := by
  cases acts with
  | @goesOn index process after found step =>
      have own := has (.process process) (by simp [turn, Rule.redex])
      intro x makes
      obtain rfl : x = .process after := by simpa [turn] using makes
      exact (goes_on found step).2 P byParts own
  | @sends index process receiver message continuation found asks =>
      have own := has (.process process) (by simp [turn, Rule.redex])
      have inside := own.2.1
      rw [asks] at inside
      obtain ⟨⟨dest, content⟩, rest⟩ := inside
      intro x makes
      rcases (by simpa [turn] using makes : x = .process (resume process [message] continuation) ∨
          x = .sent ⟨⟨process.identity, receiver⟩, message⟩) with rfl | rfl
      · exact ⟨own.1, ⟨by simpa using content, rest⟩, own.2.2⟩
      · exact ⟨dest, content⟩
  | @starts index process function captured continuation machine found asks free begins =>
      have own := has (.process process) (by simp [birth, Rule.redex])
      have fresh : P (.pid system.nextPid) := new (by simp)
      have inside := own.2.1
      rw [asks] at inside
      obtain ⟨does, rest⟩ := inside
      intro x makes
      rcases (by simpa [birth] using makes : x = .process (resume process [.pid system.nextPid] continuation) ∨
          x = .process ⟨system.nextPid, machine, {}⟩) with rfl | rfl
      · exact ⟨own.1, ⟨by simpa using fresh, rest⟩, own.2.2⟩
      · exact ⟨fresh, byParts.applyClosure does (by simp) (by simp) begins, by simp [Mailbox.contents, Mailbox.unread]⟩
  | @arrives index message rest first =>
      intro x makes
      obtain ⟨p, reached, rfl⟩ : ∃ p, (p ∈ system.processes ∧ reaches message p = true) ∧
          Part.process (receive message p) = x := by simpa [delivery] using makes
      have own := has (.process p) (by simpa [delivery, Rule.redex] using reached)
      have content := has (.sent message) (by simp [delivery, Rule.redex])
      refine ⟨own.1, own.2.1, fun v member => ?_⟩
      rcases List.mem_append.mp ((Mailbox.contents_deliver message.payload p.mailbox) ▸ member) with old | here
      · exact own.2.2 v old
      · exact List.mem_singleton.mp here ▸ content.2

/-! ## Whose the parts are -/

/-- The process that a part belongs to: a process belongs to itself, and a message to the process that it goes to.
Nobody else can look at it. -/
def Part.owner : Part → ℕ
  | .process p => p.identity
  | .sent m => m.key.receiver

theorem owner_of_reached {message : Envelope Value} {process : LocalProcess}
    (reached : reaches message process = true) :
    process.identity = message.key.receiver := by
  simp only [reaches, Bool.and_eq_true, decide_eq_true_eq] at reached
  exact reached.1

/-- **Each step is the step of one process**: all that it uses belongs to it, and so does what it makes, except what it
sends and whom it starts. -/
theorem Acts.of_one {system next : ActorSystem} {ρ : Rule Part} (acts : Acts system ρ next) :
    ∃ n, (∀ x ∈ ρ.redex, x.owner = n) ∧ ((∀ x ∈ ρ.make, x.owner = n) ∨
      (∃ p after m, ρ = turn p after {.sent m} ∧ p.identity = n ∧ after.identity = n) ∨
      ∃ p after child, ρ = birth p after child ∧ p.identity = n ∧ after.identity = n) := by
  cases acts with
  | @goesOn index process after found step =>
      refine ⟨process.identity, by simp [turn, Rule.redex, Part.owner], .inl fun x makes => ?_⟩
      obtain rfl : x = .process after := by simpa [turn] using makes
      exact (goes_on found step).1
  | @sends index process receiver message continuation found asks =>
      exact ⟨process.identity, by simp [turn, Rule.redex, Part.owner], .inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)⟩
  | @starts index process function captured continuation machine found asks free begins =>
      exact ⟨process.identity, by simp [birth, Rule.redex, Part.owner], .inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩)⟩
  | @arrives index message rest first =>
      refine ⟨message.key.receiver, fun x uses => ?_, .inl fun x makes => ?_⟩
      · rcases (by simpa [delivery, Rule.redex] using uses : x = .sent message ∨
            ∃ p, (p ∈ system.processes ∧ reaches message p = true) ∧ Part.process p = x) with
          rfl | ⟨p, ⟨_, reached⟩, rfl⟩
        · rfl
        · exact owner_of_reached reached
      · obtain ⟨p, ⟨_, reached⟩, rfl⟩ : ∃ p, (p ∈ system.processes ∧ reaches message p = true) ∧
            Part.process (receive message p) = x := by simpa [delivery] using makes
        exact owner_of_reached reached

/-! ## The steps as an interaction -/

/-- **No identity from the next one on is anywhere**: the counter is past all that have been given. -/
def Counted (system : ActorSystem) : Prop := ∀ x ∈ parts system, x.All (Value.Without (system.nextPid ≤ ·))

/-- **An actor system as an interaction.** It holds processes and messages, and steps as the model does. That the
counter is past all identities is needed for the identity of a new process alone. -/
noncomputable def acting : Interaction ActorSystem Part where
  holds := parts
  Step system ρ next := Counted system ∧ Acts system ρ next

/-- In a list, what stood at a place is exchanged for something else. -/
theorem exchanged {α : Type*} {l : List α} {i : ℕ} {a : α} (found : l[i]? = some a) (b : α) :
    ((l.set i b : List α) : Multiset α) + {a} = (l : Multiset α) + {b} := by
  induction l generalizing i with
  | nil => simp at found
  | cons first rest ih =>
      cases i with
      | zero =>
          obtain rfl : first = a := by simpa using found
          simp only [List.set_cons_zero, ← Multiset.cons_coe, ← Multiset.singleton_add]
          abel
      | succ i =>
          have := ih (i := i) (by simpa using found)
          simp only [List.set_cons_succ, ← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc] at this ⊢
          rw [this]

/-- Those that the message has reached are exchanged for the same with the message. -/
theorem reached_exchanged (message : Envelope Value) (processes : List LocalProcess) :
    ((processes.map fun p => if reaches message p then receive message p else p : List LocalProcess) :
        Multiset LocalProcess).map Part.process + ((processes.filter (reaches message) : List LocalProcess) :
          Multiset LocalProcess).map Part.process =
      (processes : Multiset LocalProcess).map Part.process + ((processes.filter (reaches message) : List LocalProcess) :
        Multiset LocalProcess).map fun p => Part.process (receive message p) := by
  induction processes with
  | nil => rfl
  | cons first rest ih =>
      cases reached : reaches message first with
      | false =>
          simp only [List.map_cons, List.filter_cons, reached, Bool.false_eq_true, ite_false, ← Multiset.cons_coe,
            Multiset.map_cons, Multiset.cons_add] at ih ⊢
          rw [ih]
      | true =>
          simp only [List.map_cons, List.filter_cons, reached, ite_true, ← Multiset.cons_coe, Multiset.map_cons,
            Multiset.cons_add, Multiset.add_cons] at ih ⊢
          rw [ih, Multiset.cons_swap]

/-- A step that takes what is there, with the right balance, is the firing of its rule. -/
theorem result_of_balance {ρ : Rule Part} {M N : Multiset Part} (there : ρ.take ≤ M)
    (balance : N + ρ.take = M + ρ.make) : N = ρ.result M := by
  rw [Rule.result, tsub_add_eq_add_tsub there, ← balance, add_tsub_cancel_right]

theorem process_there {system : ActorSystem} {index : ℕ} {process : LocalProcess}
    (found : system.processes[index]? = some process) : ({.process process} : Multiset Part) ≤ parts system :=
  Multiset.singleton_le.mpr (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ (List.mem_of_getElem? found))))

/-- A process is exchanged for its next state, and the parts with it. -/
theorem process_exchanged {system : ActorSystem} {index : ℕ} {process : LocalProcess}
    (found : system.processes[index]? = some process) (after : LocalProcess) :
    ((system.processes.set index after : List LocalProcess) : Multiset LocalProcess).map Part.process +
        {.process process} = (system.processes : Multiset LocalProcess).map Part.process + {.process after} := by
  have := congrArg (Multiset.map Part.process) (exchanged found after)
  simpa only [Multiset.map_add, Multiset.map_singleton] using this

/-- A delivery takes one message from those that are on their way. -/
theorem delivered {network rest : List (Envelope Value)} {message : Envelope Value}
    (delivers : Network.Delivers network message rest) :
    (network : Multiset (Envelope Value)) = message ::ₘ (rest : Multiset (Envelope Value)) := by
  obtain ⟨before, after, _, _⟩ := delivers
  exact Multiset.coe_eq_coe.mpr List.perm_middle

/-- **Each step is the firing of its rule on the bag of the parts**: what it takes is there, and the identity of a new
process is nowhere. -/
theorem acting_exact : acting.Exact := by
  rintro system ρ next ⟨counted, acts⟩
  change ρ.Enabled (parts system) ∧ parts next = ρ.result (parts system)
  cases acts with
  | @goesOn index process after found step =>
      refine ⟨⟨by simpa [turn, Rule.redex] using process_there found, fun _ _ => rfl⟩,
        result_of_balance (process_there found) ?_⟩
      have exchange := process_exchanged found after
      simp only [parts, ActorSystem.replace, turn, Multiset.cons_zero]
      rw [add_right_comm, exchange, add_right_comm]
  | @sends index process receiver message continuation found asks =>
      refine ⟨⟨by simpa [turn, Rule.redex] using process_there found, fun _ _ => rfl⟩,
        result_of_balance (process_there found) ?_⟩
      have exchange := process_exchanged found (resume process [message] continuation)
      simp only [parts, ActorSystem.replace, turn, Network.send, ← Multiset.coe_add, Multiset.map_add,
        Multiset.coe_singleton, Multiset.map_singleton, ← Multiset.singleton_add]
      rw [add_right_comm, exchange]
      abel
  | @starts index process function captured continuation machine found asks free begins =>
      refine ⟨⟨by simpa [birth, Rule.redex] using process_there found, fun x member => ?_⟩,
        result_of_balance (process_there found) ?_⟩
      · have there : x ∈ parts system := Multiset.mem_of_le (Multiset.sub_le_self _ _) member
        refine decide_eq_false fun has => has ((counted x there).mono fun _ => Value.Without.mono ?_)
        exact fun n same => Nat.le_of_eq (Eq.symm same)
      · have exchange := process_exchanged found (resume process [.pid system.nextPid] continuation)
        simp only [parts, birth, ← Multiset.coe_add, Multiset.map_add, Multiset.coe_singleton, Multiset.map_singleton,
          Multiset.insert_eq_cons, ← Multiset.singleton_add]
        rw [add_right_comm, add_right_comm (Multiset.map Part.process _), exchange]
        abel
  | @arrives index message rest first =>
      have network : (system.network : Multiset (Envelope Value)).map Part.sent =
          .sent message ::ₘ (rest : Multiset (Envelope Value)).map Part.sent := by
        rw [delivered (Network.deliverAt_sound first), Multiset.map_cons]
      have there : .sent message ::ₘ ((system.processes.filter (reaches message) : List LocalProcess) :
          Multiset LocalProcess).map Part.process ≤ parts system := by
        rw [parts, network, ← Multiset.singleton_add, ← Multiset.singleton_add, add_left_comm]
        refine add_le_add_right ((Multiset.map_le_map ?_).trans (Multiset.le_add_right _ _)) _
        exact Multiset.coe_le.mpr List.filter_sublist.subperm
      refine ⟨⟨by simpa [delivery, Rule.redex] using there, fun _ _ => rfl⟩, result_of_balance there ?_⟩
      have exchange := reached_exchanged message system.processes
      simp only [parts, delivery]
      rw [network, ← Multiset.singleton_add, ← Multiset.singleton_add]
      rw [add_comm (Multiset.map Part.process _), add_assoc, add_left_comm _ {Part.sent message}, exchange]
      abel

/-- What is there after a step was there before, or the step has made it. -/
theorem there_or_made {system next : ActorSystem} {ρ : Rule Part} (step : acting.Step system ρ next) {x : Part}
    (there : x ∈ parts next) : x ∈ parts system ∨ x ∈ ρ.make := by
  have result : parts next = ρ.result (parts system) := (acting_exact step).2
  rw [result, Rule.result] at there
  exact (Multiset.mem_add.mp there).imp_left (Multiset.mem_of_le (Multiset.sub_le_self _ _))

/-- **The counter stays past all identities.** -/
theorem Counted.step {system next : ActorSystem} {ρ : Rule Part} (step : acting.Step system ρ next) : Counted next := by
  have counted := step.1
  have acts := step.2
  have old : ∀ x ∈ parts system, x.All (Value.Without (next.nextPid ≤ ·)) := fun x there =>
    (counted x there).mono fun _ => Value.Without.mono fun _ => acts.nextPid_le.trans
  intro x there
  rcases there_or_made step there with before | makes
  · exact old x before
  · refine acts.values (without_byParts _) (fun grown => ?_) (fun y uses => old y ?_) x makes
    · refine Value.pid_without.mpr fun reached => grown ?_
      exact Nat.le_antisymm reached acts.nextPid_le
    · exact Multiset.mem_of_le (acting_exact step).1.1 uses

theorem Counted.begin (program : Program) : Counted (ActorSystem.begin program) := by
  intro x there
  obtain rfl : x = .process ⟨0, Mettapedia.Languages.Erlang.begin program, {}⟩ := by
    simpa [parts, ActorSystem.begin] using there
  exact ⟨Value.pid_without.mpr (by simp [ActorSystem.begin]), ⟨by simp, by simp⟩,
    by simp [Mailbox.contents, Mailbox.unread]⟩

/-- **Every schedule of the model is a run** of this interaction. -/
theorem schedule_run {system next : ActorSystem} (counted : Counted system) (choices : List ActorChoice)
    (accepted : ActorSystem.runChoices choices system = .ok next) : ∃ steps, acting.Run system steps next := by
  induction choices generalizing system with
  | nil => cases accepted; exact ⟨[], .nil _⟩
  | cons choice choices ih =>
      simp only [ActorSystem.runChoices] at accepted
      cases taken : system.step? choice with
      | error error => rw [taken] at accepted; cases accepted
      | ok progress =>
          rw [taken] at accepted
          cases progress with
          | none => exact ih counted accepted
          | some middle =>
              obtain ⟨ρ, acts⟩ := acts_iff.mp ⟨choice, taken⟩
              have step : acting.Step system ρ middle := ⟨counted, acts⟩
              obtain ⟨steps, run⟩ := ih (Counted.step step) accepted
              exact ⟨ρ :: steps, .cons step run⟩

/-! ## An identity is private until it is told -/

/-- The part belongs to a process that isn't one of these. -/
def Outside (among : ℕ → Prop) (x : Part) : Prop := ¬ among x.owner

open Classical in
noncomputable instance (hidden among : ℕ → Prop) : DecidablePred (Told (Has hidden) (Outside among)) :=
  fun _ => Classical.propDecidable _

theorem Run.nextPid_le {system next : ActorSystem} {steps : List (Rule Part)} (run : acting.Run system steps next) :
    system.nextPid ≤ next.nextPid := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons step _ ih => exact step.2.nextPid_le.trans ih

section Laws

variable {hidden among : ℕ → Prop} {system next : ActorSystem} {before after : List (Rule Part)} {ρ : Rule Part}

/-- **Nobody can make up an identity that is given already**: a step that uses nothing with it makes nothing with it. -/
theorem none_made_up (given : ∀ n, hidden n → n < system.nextPid) (acts : Acts system ρ next)
    (none : ∀ x ∈ ρ.redex, ¬ Has hidden x) : ∀ x ∈ ρ.make, ¬ Has hidden x := fun x makes has =>
  has (acts.values (without_byParts hidden)
    (fun _ => Value.pid_without.mpr fun early => Nat.lt_irrefl _ (given _ early))
    (fun y uses => not_not.mp (none y uses)) x makes)

/-- What belongs to a process outside is all that a step of this process can look at. -/
theorem outsiders_uninformed (given : ∀ n, hidden n → n < system.nextPid) (acts : Acts system ρ next)
    (outside : ∀ x ∈ ρ.redex, Outside among x) : Uninformed (Has hidden) (Outside among) ρ :=
  .of_seen (fun x uses _ => outside x uses) (none_made_up given acts)

/-- The step after these ones starts from a state whose counter is not below that of the first. -/
theorem step_in_run (run : acting.Run system (before ++ ρ :: after) next) (given : ∀ n, hidden n → n < system.nextPid) :
    ∃ middle later, (∀ n, hidden n → n < middle.nextPid) ∧ acting.Step middle ρ later := by
  obtain ⟨m, first, rest⟩ := Run.append_iff.mp run
  obtain ⟨_, step, _⟩ := Run.cons_iff.mp rest
  exact ⟨m, _, fun n here => (given n here).trans_le (Run.nextPid_le first), step⟩

/-- **An identity is private until it is told.** At the beginning nothing outside has one of the hidden identities.
Then, as long as no step has made anything outside that has one, a step of a process outside uses nothing and makes
nothing that has one. -/
theorem identity_private_until_told (run : acting.Run system (before ++ ρ :: after) next)
    (given : ∀ n, hidden n → n < system.nextPid)
    (start : ∀ x ∈ parts system, ¬ Told (Has hidden) (Outside among) x)
    (silent : ∀ σ ∈ before, ¬ Makes (Told (Has hidden) (Outside among)) σ) (outside : ∀ x ∈ ρ.redex, Outside among x) :
    (∀ x ∈ ρ.redex, ¬ Has hidden x) ∧ ∀ x ∈ ρ.make, ¬ Has hidden x :=
  let ⟨_, _, given, step⟩ := step_in_run run given
  private_until_told acting_exact.finds (acting_exact.spends _) run start silent
    (outsiders_uninformed given step.2 outside)

/-- **So nobody outside sends anything there.** -/
theorem outsiders_send_nothing (run : acting.Run system (before ++ ρ :: after) next)
    (given : ∀ n, hidden n → n < system.nextPid)
    (start : ∀ x ∈ parts system, ¬ Told (Has hidden) (Outside among) x)
    (silent : ∀ σ ∈ before, ¬ Makes (Told (Has hidden) (Outside among)) σ) (outside : ∀ x ∈ ρ.redex, Outside among x)
    {m : Envelope Value} (sends : .sent m ∈ ρ.make) : ¬ hidden m.key.receiver := fun receiver =>
  (identity_private_until_told run given start silent outside).2 _ sends fun without =>
    Value.pid_without.mp without.1 receiver

/-- **Whoever has it was told, by one that had it.** -/
theorem told_by_one_who_had_it (run : acting.Run system (before ++ ρ :: after) next)
    (given : ∀ n, hidden n → n < system.nextPid)
    (start : ∀ x ∈ parts system, ¬ Told (Has hidden) (Outside among) x) (outside : ∀ x ∈ ρ.redex, Outside among x)
    (gets : ∃ x ∈ ρ.redex + ρ.make, Has hidden x) :
    ∃ σ ∈ before, Makes (Told (Has hidden) (Outside among)) σ ∧ ∃ x ∈ σ.redex, Has hidden x := by
  obtain ⟨_, _, given', step⟩ := step_in_run run given
  refine told_by_one_who_knew acting_exact.finds (acting_exact.spends _) run start (fun σ member => ?_)
    (outsiders_uninformed given' step.2 outside) gets
  obtain ⟨first, last, rfl⟩ := List.append_of_mem member
  obtain ⟨m, early, _⟩ := Run.append_iff.mp run
  obtain ⟨_, _, given', step⟩ := step_in_run early given
  exact none_made_up given' step.2

/-- **How it is told first**: a process inside sends it to one outside, or starts one outside that has it. -/
theorem first_told (step : acting.Step system ρ next) (given : ∀ n, hidden n → n < system.nextPid)
    (start : ∀ x ∈ parts system, ¬ Told (Has hidden) (Outside among) x)
    (tells : Makes (Told (Has hidden) (Outside among)) ρ) :
    (∃ p after m, ρ = turn p after {.sent m} ∧ among p.identity ∧ Has hidden (.sent m) ∧ ¬ among m.key.receiver) ∨
      ∃ p after child, ρ = birth p after child ∧ among p.identity ∧ Has hidden (.process child) ∧
        ¬ among child.identity := by
  obtain ⟨x, makes, has, outside⟩ := tells
  obtain ⟨n, uses, made⟩ := step.2.of_one
  have inside : among n := by
    by_contra out
    have untold : ∀ y ∈ ρ.redex, ¬ Has hidden y := fun y used here =>
      start y (Multiset.mem_of_le (acting_exact step).1.1 used) ⟨here, fun into => out (uses y used ▸ into)⟩
    exact none_made_up given step.2 untold x makes has
  rcases made with own | ⟨p, after, m, rfl, rfl, same⟩ | ⟨p, after, child, rfl, rfl, same⟩
  · exact absurd (own x makes ▸ inside) outside
  · rcases (by simpa [turn] using makes : x = .process after ∨ x = .sent m) with rfl | rfl
    · exact absurd (same ▸ inside : among after.identity) outside
    · exact .inl ⟨_, _, _, rfl, inside, has, outside⟩
  · rcases (by simpa [birth] using makes : x = .process after ∨ x = .process child) with rfl | rfl
    · exact absurd (same ▸ inside : among after.identity) outside
    · exact .inr ⟨_, _, _, rfl, inside, has, outside⟩

end Laws

/-! ## A new process -/

section New

variable {system next : ActorSystem} {before after : List (Rule Part)} {ρ : Rule Part}
  {process mine child : LocalProcess}

/-- Only a start asks that an identity is nowhere, and it asks this of the next one. -/
theorem asks_next (acts : Acts system ρ next) {n : ℕ} (asks : ρ.closed (.sent ⟨⟨0, n⟩, .literal .nil⟩) = true) :
    n = system.nextPid := by
  cases acts with
  | starts =>
      by_contra other
      refine of_decide_eq_true asks ⟨Value.pid_without.mpr other, ?_⟩
      exact (without_byParts _).literal _
  | goesOn => cases asks
  | sends => cases asks
  | arrives => cases asks

/-- What a start excludes: everything that has the identity of the new process. -/
theorem birth_excludes (step : acting.Step system (birth process mine child) next) {x : Part}
    (has : Has (· = child.identity) x) : Excludes (birth process mine child) x := by
  have identity : child.identity = system.nextPid :=
    asks_next step.2 (decide_eq_true fun all => Value.pid_without.mp all.1 rfl)
  refine ⟨decide_eq_true has, fun uses => ?_⟩
  have there := Multiset.mem_of_le (acting_exact step).1.1 uses
  refine has ((step.1 x there).mono fun _ => Value.Without.mono fun n same => ?_)
  exact Nat.le_of_eq (identity.symm.trans (Eq.symm same))

/-- **A new process has a new identity**: after the start only the new process and the one that started it have it. -/
theorem new_identity (step : acting.Step system (birth process mine child) next) {x : Part} (there : x ∈ parts next)
    (has : Has (· = child.identity) x) : x = .process mine ∨ x = .process child := by
  have made := acting_exact.asksNow.new_name (fun x _ => acting_exact.spends _) step
    (fun _ => birth_excludes step) there has
  simpa [birth] using made

/-- **A new process is private until its identity is told.** The identity may go round among the process that started
it, the new one, and whom else one likes. -/
theorem new_identity_private {among : ℕ → Prop}
    (run : acting.Run system (birth process mine child :: (before ++ ρ :: after)) next)
    (parent : among mine.identity) (own : among child.identity)
    (silent : ∀ σ ∈ before, ¬ Makes (Told (Has (· = child.identity)) (Outside among)) σ)
    (outside : ∀ x ∈ ρ.redex, Outside among x) :
    (∀ x ∈ ρ.redex, ¬ Has (· = child.identity) x) ∧ ∀ x ∈ ρ.make, ¬ Has (· = child.identity) x := by
  obtain ⟨m, step, rest⟩ := Run.cons_iff.mp run
  refine new_name_private (seen := Outside among) acting_exact.asksNow acting_exact.finds
    (fun _ _ => acting_exact.spends _) run (fun _ => birth_excludes step) (fun σ member => ?_) ?_
  · rcases List.mem_cons.mp member with rfl | later
    · rintro ⟨x, makes, -, out⟩
      rcases (by simpa [birth] using makes : x = .process mine ∨ x = .process child) with rfl | rfl
      · exact out parent
      · exact out own
    · exact silent σ later
  · have there : .process child ∈ parts m := by
      have result : parts m = _ := (acting_exact step).2
      rw [result, Rule.result]
      exact Multiset.mem_add.mpr (.inr (by simp [birth]))
    have given : child.identity < m.nextPid := by
      by_contra late
      exact Value.pid_without.mp (Counted.step step _ there).1 (Nat.le_of_not_lt late)
    obtain ⟨_, _, given, here⟩ := step_in_run rest (hidden := (· = child.identity)) fun n same => same ▸ given
    exact outsiders_uninformed given here.2 outside

end New

/-! ## Examples, and what each condition is for -/

namespace Controls

/-- A program with one function, which returns the empty list. -/
def program : Program := ⟨#[.literal .nil, .lambda 0 0], 0⟩

/-- A process that waits for a message. -/
def waiting (identity : ℕ) : LocalProcess := ⟨identity, .request .waitInfinity [], {}⟩

/-- A process that has returned one value and has nothing else to do. -/
def having (identity : ℕ) (value : Value) : LocalProcess := ⟨identity, .returned [value] [], {}⟩

/-- A process that is about to send a message. -/
def sending (identity receiver : ℕ) (message : Value) : LocalProcess :=
  ⟨identity, .request (.send receiver message) [], {}⟩

/-- A process that is about to start another one. -/
def starting (identity : ℕ) : LocalProcess := ⟨identity, .request (.spawn (.closure 0 (.lambda 1) [])) [], {}⟩

theorem waiting_has {hidden : ℕ → Prop} {n : ℕ} : Has hidden (.process (waiting n)) ↔ hidden n := by
  simp [Has, Part.All, waiting, MachineState.All, ActorRequest.All, Value.pid_without, Mailbox.contents, Mailbox.unread]

theorem having_has {hidden : ℕ → Prop} {n : ℕ} {v : Value} :
    Has hidden (.process (having n v)) ↔ hidden n ∨ ¬ v.Without hidden := by
  simp [Has, Part.All, having, MachineState.All, Value.pid_without, Mailbox.contents, Mailbox.unread,
    or_iff_not_imp_left]

theorem sending_has {hidden : ℕ → Prop} {n m : ℕ} {v : Value} :
    Has hidden (.process (sending n m v)) ↔ hidden n ∨ hidden m ∨ ¬ v.Without hidden := by
  simp [Has, Part.All, sending, MachineState.All, ActorRequest.All, Value.pid_without, Mailbox.contents, Mailbox.unread,
    or_iff_not_imp_left]

theorem starting_has {hidden : ℕ → Prop} {n : ℕ} : Has hidden (.process (starting n)) ↔ hidden n := by
  simp [Has, Part.All, starting, MachineState.All, ActorRequest.All, Value.pid_without, Mailbox.contents,
    Mailbox.unread, (without_byParts hidden).closure]

theorem sent_has {hidden : ℕ → Prop} {m : Envelope Value} :
    Has hidden (.sent m) ↔ hidden m.key.receiver ∨ ¬ m.payload.Without hidden := by
  simp [Has, Part.All, Value.pid_without, or_iff_not_imp_left]

/-- What is there where these are the processes and nothing is on its way. -/
theorem in_parts {processes : List LocalProcess} {n : ℕ} {x : Part} :
    x ∈ parts ⟨program, processes, [], n⟩ ↔ ∃ p ∈ processes, Part.process p = x := by simp [parts]

/-- Nobody has an identity from `n` on, and nothing is on its way: then the next identity can be `n`. -/
theorem counted_of {processes : List LocalProcess} {n : ℕ} (none : ∀ p ∈ processes, ¬ Has (n ≤ ·) (.process p)) :
    Counted ⟨program, processes, [], n⟩ := by
  intro x there
  obtain ⟨p, member, rfl⟩ := in_parts.mp there
  exact not_not.mp (none p member)

/-! ### Told, and then used -/

/-- The process 0 is about to send its identity to the process 1, which waits. -/
def tells : ActorSystem := ⟨program, [sending 0 1 (.pid 0), waiting 1], [], 2⟩

/-- **Until somebody tells.** Nobody outside has the identity 0. The process 0 sends it to the process 1, and the next
step, of the process 1, uses it. The first step, of the process 0 itself, uses it too: the law is only about those
outside. -/
theorem private_needs_silence : ∃ σ ρ next, acting.Run tells [σ, ρ] next ∧
    (∀ x ∈ parts tells, ¬ Told (Has (· = 0)) (Outside (· = 0)) x) ∧ (∃ x ∈ σ.redex, Has (· = 0) x) ∧
      (∀ x ∈ ρ.redex, Outside (· = 0) x) ∧ ∃ x ∈ ρ.redex, Has (· = 0) x := by
  have counted : Counted tells := counted_of (by simp [sending_has, waiting_has, Value.pid_without])
  have first := Acts.sends (system := tells) (index := 0) rfl rfl
  have second := Acts.arrives (index := 0) (system := {tells.replace 0 (resume (sending 0 1 (.pid 0)) [.pid 0] []) with
    network := Network.send ⟨⟨0, 1⟩, .pid 0⟩ tells.network}) rfl
  refine ⟨_, _, _, .cons ⟨counted, first⟩ (.cons ⟨Counted.step ⟨counted, first⟩, second⟩ (.nil _)), ?_, ?_, ?_, ?_⟩
  · intro x there
    obtain ⟨p, member, rfl⟩ := in_parts.mp there
    rcases (by simpa using member : p = sending 0 1 (.pid 0) ∨ p = waiting 1) with rfl | rfl
    · exact fun told => told.2 rfl
    · exact fun told => absurd (waiting_has.mp told.1) (by decide)
  · exact ⟨.process (sending 0 1 (.pid 0)), by simp [turn, Rule.redex], sending_has.mpr (.inl rfl)⟩
  · intro x uses
    rcases (by simpa [delivery, Rule.redex] using uses) with rfl | ⟨p, ⟨_, reached⟩, rfl⟩
    · exact fun same => absurd same (by decide)
    · exact fun same => absurd ((owner_of_reached reached).symm.trans same) (by decide)
  · exact ⟨.sent ⟨⟨0, 1⟩, .pid 0⟩, by simp [delivery, Rule.redex], sent_has.mpr (.inr (by simp [Value.pid_without]))⟩

/-- **At the beginning nothing outside may have it**: here a message with it is on its way already. -/
theorem private_needs_start : ∃ system ρ next, acting.Step system ρ next ∧ (∀ x ∈ ρ.redex, Outside (· = 0) x) ∧
    ∃ x ∈ ρ.redex, Has (· = 0) x := by
  let system : ActorSystem := ⟨program, [waiting 0, waiting 1], [⟨⟨0, 1⟩, .pid 0⟩], 2⟩
  have counted : Counted system := by
    intro x there
    rcases (by simpa [parts, system] using there : (x = .process (waiting 0) ∨ x = .process (waiting 1)) ∨
        x = .sent ⟨⟨0, 1⟩, .pid 0⟩) with (rfl | rfl) | rfl
    · exact not_not.mp (waiting_has.not.mpr (by decide))
    · exact not_not.mp (waiting_has.not.mpr (by decide))
    · exact ⟨Value.pid_without.mpr (by decide), Value.pid_without.mpr (by decide)⟩
  refine ⟨system, _, _, ⟨counted, .arrives (index := 0) rfl⟩, ?_, ?_⟩
  · intro x uses
    rcases (by simpa [delivery, Rule.redex] using uses) with rfl | ⟨p, ⟨_, reached⟩, rfl⟩
    · exact fun same => absurd same (by decide)
    · exact fun same => absurd ((owner_of_reached reached).symm.trans same) (by decide)
  · exact ⟨.sent ⟨⟨0, 1⟩, .pid 0⟩, by simp [delivery, Rule.redex], sent_has.mpr (.inr (by simp [Value.pid_without]))⟩

/-- **The identity has to be given already.** Nobody has the identity 2 and nobody is told. It is the next one, and a
process outside gets it, by starting another process. -/
theorem private_needs_given : ∃ system ρ next, acting.Step system ρ next ∧ (∀ x ∈ parts system, ¬ Has (· = 2) x) ∧
    (∀ x ∈ ρ.redex, Outside (· = 2) x) ∧ ∃ x ∈ ρ.make, Has (· = 2) x := by
  let system : ActorSystem := ⟨program, [starting 1], [], 2⟩
  have counted : Counted system := counted_of (by simp [starting_has])
  refine ⟨system, _, _, ⟨counted, .starts (index := 0) rfl rfl rfl rfl⟩, ?_, ?_, ?_⟩
  · intro x there
    obtain ⟨p, member, rfl⟩ := in_parts.mp there
    obtain rfl : p = starting 1 := by simpa using member
    exact starting_has.not.mpr (by decide)
  · intro x uses
    obtain rfl : x = .process (starting 1) := by simpa [birth, Rule.redex] using uses
    exact fun same => absurd same (by decide)
  · exact ⟨.process (having 1 (.pid 2)), by simp [birth, resume, starting, having, system],
      having_has.mpr (.inr (by simp [Value.pid_without]))⟩

/-- **A new identity is new only if the counter is past all others.** Here the process 1 has the identity 2 already,
although no process has been given it. The start doesn't notice that. -/
theorem new_needs_counted : ∃ system process mine child next, Acts system (birth process mine child) next ∧
    ∃ x ∈ parts next, Has (· = child.identity) x ∧ x ≠ .process mine ∧ x ≠ .process child := by
  let system : ActorSystem := ⟨program, [starting 0, having 1 (.pid 2)], [], 2⟩
  refine ⟨system, _, _, _, _, .starts (index := 0) rfl rfl rfl rfl, .process (having 1 (.pid 2)), ?_, ?_, ?_, ?_⟩
  · simp [parts, system, starting]
  · exact having_has.mpr (.inr (by simp [Value.pid_without, system]))
  · simp [having, resume, starting]
  · simp [having]

/-- **Who started it and the new one have the identity**, and use it in their next steps. So the law for a new process
can only be about steps outside a circle that has these two. -/
theorem new_private_needs_both : ∃ system mine child,
    (∃ ρ next, acting.Run system [birth (starting 0) mine child, ρ] next ∧
      .process mine ∈ ρ.redex ∧ Has (· = child.identity) (.process mine)) ∧
    ∃ ρ next, acting.Run system [birth (starting 0) mine child, ρ] next ∧
      .process child ∈ ρ.redex ∧ Has (· = child.identity) (.process child) := by
  let system : ActorSystem := ⟨program, [starting 0], [], 1⟩
  have counted : Counted system := counted_of (by simp [starting_has])
  have start := Acts.starts (system := system) (index := 0) rfl rfl rfl rfl
  have first := Acts.goesOn (index := 0) (after := ⟨0, .halted (.ok [.pid 1]), {}⟩) (system := {system with
    processes := [having 0 (.pid 1), ⟨1, .evaluate 0 [] [], {}⟩], nextPid := 2}) rfl rfl
  have second := Acts.goesOn (index := 1) (after := having 1 (.literal .nil)) (system := {system with
    processes := [having 0 (.pid 1), ⟨1, .evaluate 0 [] [], {}⟩], nextPid := 2}) rfl rfl
  have later := Counted.step ⟨counted, start⟩
  refine ⟨system, having 0 (.pid 1), ⟨1, .evaluate 0 [] [], {}⟩,
    ⟨_, _, .cons ⟨counted, start⟩ (.cons ⟨later, first⟩ (.nil _)), by simp [turn, Rule.redex], ?_⟩,
    _, _, .cons ⟨counted, start⟩ (.cons ⟨later, second⟩ (.nil _)), by simp [turn, Rule.redex], ?_⟩
  · exact having_has.mpr (.inr (by simp [Value.pid_without]))
  · exact fun without => Value.pid_without.mp without.1 rfl

/-- **What it would mean to make an identity up.** A step that turned the number 0 into the identity 0 would use nothing
that has the identity, and make something that has it. So it is none of those that the law is about. -/
theorem made_up : let step := turn (having 1 (.literal (.integer 0))) (having 1 (.pid 0)) 0
    (∀ x ∈ step.redex, Outside (· = 0) x ∧ ¬ Has (· = 0) x) ∧ (∃ x ∈ step.make, Has (· = 0) x) ∧
      ¬ Uninformed (Has (· = 0)) (Outside (· = 0)) step := by
  have none : ¬ Has (· = 0) (.process (having 1 (.literal (.integer 0)))) := by
    rw [having_has]
    rintro (same | mentions)
    · exact absurd same (by decide)
    · exact mentions ((without_byParts _).literal _)
  have has : Has (· = 0) (.process (having 1 (.pid 0))) := having_has.mpr (.inr (by simp [Value.pid_without]))
  have uses : ∀ x ∈ (turn (having 1 (.literal (.integer 0))) (having 1 (.pid 0)) 0).redex,
      x = .process (having 1 (.literal (.integer 0))) := by simp [turn, Rule.redex]
  refine ⟨fun x used => ?_, ⟨_, by simp [turn], has⟩, fun who => ?_⟩
  · obtain rfl := uses x used
    exact ⟨fun same => absurd same (by decide), none⟩
  · exact who.builds (fun x used => uses x used ▸ none) _ (by simp [turn]) has

/-! ### Among those inside -/

/-- The process 2 is about to send its identity to the process 0. The process 1 has the identity 0. -/
def reports : ActorSystem := ⟨program, [waiting 0, having 1 (.pid 0), sending 2 0 (.pid 2)], [], 3⟩

/-- **A message to one inside tells nobody else**, even if others know the way to it: only the process 0 looks at what
is sent there. In a calculus of channels whoever has the name of a channel can receive on it. -/
theorem inside_is_not_told : ∃ ρ next, acting.Step reports ρ next ∧ .sent ⟨⟨2, 0⟩, .pid 2⟩ ∈ ρ.make ∧
    Has (· = 2) (.sent ⟨⟨2, 0⟩, .pid 2⟩) ∧ ¬ Makes (Told (Has (· = 2)) (Outside fun n => n = 0 ∨ n = 2)) ρ ∧
      ∃ x ∈ parts next, Outside (fun n => n = 0 ∨ n = 2) x ∧ Has (· = 0) x := by
  have counted : Counted reports := counted_of (by simp [waiting_has, having_has, sending_has, Value.pid_without])
  refine ⟨_, _, ⟨counted, .sends (index := 2) rfl rfl⟩, by simp [turn, sending], ?_, ?_, ?_⟩
  · exact sent_has.mpr (.inr (by simp [Value.pid_without]))
  · rintro ⟨x, makes, -, out⟩
    rcases (by simpa [turn] using makes) with rfl | rfl
    · exact out (.inr rfl)
    · exact out (.inl rfl)
  · refine ⟨.process (having 1 (.pid 0)), by simp [parts, reports, ActorSystem.replace], ?_, ?_⟩
    · exact fun same => absurd same (by simp [Part.owner, having])
    · exact having_has.mpr (.inr (by simp [Value.pid_without]))

/-! ### A whole program -/

section Introduction

open Assembly

/-- A process that looks for a message, takes it for an identity, and sends a word there. -/
def answers : Expression :=
  letValues 2 (actor .peekMessage []) (actor .send [variableRef 0, atom "hello"])

/-- A program that starts such a process, and then another one, and sends something to the first. In what it sends,
the variable 0 is the identity of the second. -/
def introduces (something : Expression) : Program := assemble <|
  letValues 1 (actor .spawn [lambda 0 answers]) <|
  letValues 1 (actor .spawn [lambda 0 nil]) <|
  actor .send [variableRef 1, something]

/-- The first process has its turns until it has sent, the message is delivered, and the process that got it has its
turns. -/
def schedule : List ActorChoice :=
  List.replicate 18 (.execute 0) ++ .deliver 0 :: List.replicate 10 (.execute 1)

/-- **Introduced**: the identity of the process 2 is sent to the process 1, and that sends its word there. -/
theorem introduced : ∃ next, ActorSystem.runChoices schedule (ActorSystem.begin (introduces (variableRef 0))) =
    .ok next ∧
    next.network = [⟨⟨1, 2⟩, .literal (.atom "hello")⟩] :=
  ⟨_, rfl, rfl⟩

/-- **Not introduced**: it is sent something else, and can't send its word. -/
theorem not_introduced : ∃ next, ActorSystem.runChoices schedule (ActorSystem.begin (introduces (atom "nobody"))) =
    .ok next ∧
    next.network = [] ∧ (next.processes.map LocalProcess.machine)[1]? = some (.halted (.error .badarg)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- Both are runs of the interaction, from the beginning of the program. -/
theorem introduced_run : ∃ steps next, acting.Run (ActorSystem.begin (introduces (variableRef 0))) steps next ∧
    .sent ⟨⟨1, 2⟩, .literal (.atom "hello")⟩ ∈ parts next := by
  obtain ⟨next, accepted, network⟩ := introduced
  obtain ⟨steps, run⟩ := schedule_run (Counted.begin _) schedule accepted
  exact ⟨steps, next, run, by simp [parts, network]⟩

end Introduction

end Controls

#print axioms execute_cases
#print axioms acts_iff
#print axioms Acts.values
#print axioms Acts.of_one
#print axioms acting_exact
#print axioms Counted.step
#print axioms schedule_run
#print axioms identity_private_until_told
#print axioms outsiders_send_nothing
#print axioms told_by_one_who_had_it
#print axioms first_told
#print axioms new_identity
#print axioms new_identity_private
#print axioms Controls.private_needs_silence
#print axioms Controls.private_needs_start
#print axioms Controls.private_needs_given
#print axioms Controls.new_needs_counted
#print axioms Controls.new_private_needs_both
#print axioms Controls.made_up
#print axioms Controls.inside_is_not_told
#print axioms Controls.introduced
#print axioms Controls.not_introduced
#print axioms Controls.introduced_run

end Mettapedia.GSLT.Coordination.InteractionLaws.ErlangIdentities
