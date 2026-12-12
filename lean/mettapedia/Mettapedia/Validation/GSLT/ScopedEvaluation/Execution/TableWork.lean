module

import Batteries.Tactic.OpenPrivate
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.ClauseWork
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.TableRunner
import all Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.TableRunner
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.ClauseWork

/-! # Work bounds on the live compiled caller

Registrations and reply reads keep a table's publication count. The
clock charges a reply scan separately, even if its answer cannot match.
A semantic publication bound and a bound for guest probes then supply
the other two contracts needed by the body analysis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.TableWork

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open PrivateCalls.Execution.ClauseWork (Meter Within Spends Costs Qualified DirectRanked directWork)
open PrivateCalls.Execution.TableRunner (Machine Program Stored Tape LiveM demand activate)
open Mettapedia.Machines.Storage.Interning (Pool)
open PrivateCalls.Execution.Operands (Operand)
open PrivateCalls.Execution.Clauses (modeName runBodies)
open PrivateCalls.Schedule
open PrivateCalls.Execution.TableRunner (emit charge current intern makeKey publish operations)
open private tally_same tally_add from Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda


def PublishedAtMost (bound : Nat) (state : State) : Prop :=
  ∀ table ∈ state.tables, table.publicationCount ≤ bound

def meter (limit : Nat) (initial : Pool Stored) (bound : Nat) : Meter (Machine limit initial) where
  clock state := ⟨limit,state.tape.work,state.tape.schedule.denied⟩
  trace state := state.tape.events.toList
  admitted state := PublishedAtMost bound state.tape.schedule

variable {limit bound : Nat} {initial : Pool Stored}

private theorem Within.ofTape {A : Type} {action : LiveM limit initial A}
    (same : ∀ {before result after}, action.run before = .ok (result,after) → after.tape = before.tape) :
    Within (meter limit initial bound) 0 action := by
  intro before after result admitted ran
  have kept := same ran
  exact ⟨⟨by simpa only [meter,kept] using admitted,by simp [meter,kept],rfl,
    by simp only [meter,kept,Nat.add_zero,Nat.le_refl],fun clear _ => by simpa only [meter,kept] using clear⟩,trivial⟩

private theorem get_within :
    Within (meter limit initial bound) 0 (get : LiveM limit initial (Machine limit initial)) :=
  Within.ofTape fun ran => congrArg Machine.tape (Prod.mk.inj (Except.ok.inj ran)).2.symm

private theorem current_within :
    Within (meter limit initial bound) 0 (current : LiveM limit initial Table) := by
  apply Within.bind (c := 0) (d := 0) get_within
  intro state
  cases state.tape.schedule.tables.head? with
  | none => exact Within.error _
  | some table => exact Within.pure table trivial

private theorem intern_within (value : PrivateCalls.Execution.TableRunner.Stored) :
    Within (meter limit initial bound) 0 (intern value : LiveM limit initial Nat) := by
  apply Within.ofTape
  intro before result after ran
  have same := (Prod.mk.inj (Except.ok.inj ran)).2.symm
  rw [same]

private theorem operand_within (handle : Nat) :
    Within (meter limit initial bound) 0 (PrivateCalls.Execution.TableRunner.operand handle : LiveM limit initial Operand) := by
  apply Within.bind (c := 0) (d := 0) get_within
  intro state
  split
  · exact Within.pure _ trivial
  · exact Within.error _

private theorem reply_within (handle : Nat) :
    Within (meter limit initial bound) 0 (PrivateCalls.Execution.TableRunner.reply handle : LiveM limit initial (List Operand)) := by
  apply Within.bind (c := 0) (d := 0) get_within
  intro state
  split
  · exact Within.pure _ trivial
  · exact Within.error _

private theorem listMap_within {A B : Type} {f : A → LiveM limit initial B}
    (items : List A) (run : ∀ item, Within (meter limit initial bound) 0 (f item)) :
    Within (meter limit initial bound) 0 (items.mapM f) := by
  induction items with
  | nil => exact Within.pure [] trivial
  | cons item rest ih =>
    rw [List.mapM_cons]
    apply Within.bind (c := 0) (d := 0) (run item)
    intro result
    exact Within.bind (c := 0) (d := 0) ih fun results => Within.pure (result :: results) trivial

private theorem key_within (mode width : Nat) (args : List Operand) :
    Within (meter limit initial bound) 0 (makeKey mode width args : LiveM limit initial Key) := by
  unfold makeKey
  split
  · exact Within.bind (c := 0) (d := 0) (listMap_within args (fun item => intern_within (.operand item)))
      fun fields => Within.pure (Key.mk mode 0 fields) trivial
  · intro before after result admitted ran
    cases ran

private theorem Tape.push_step (event : Event) {before after : Tape limit}
    (ran : before.push event = .ok after) :
    advance limit before.work before.events.size before.schedule event = .ok after.schedule ∧
      after.work = before.work + event.cost ∧ after.events = before.events.push event := by
  unfold Tape.push at ran
  split at ran
  · contradiction
  · rename_i state stepped
    cases ran
    refine ⟨?_,rfl,rfl⟩
    simpa [replayFrom,Except.bind] using stepped

private theorem emitted {event : Event} {before after : Machine limit initial} {result : Unit}
    (ran : (emit event : LiveM limit initial Unit).run before = .ok (result,after)) :
    advance limit before.tape.work before.tape.events.size before.tape.schedule event = .ok after.tape.schedule ∧
      after.tape.work = before.tape.work + event.cost ∧ after.tape.events = before.tape.events.push event := by
  unfold emit at ran
  obtain ⟨seen,middle,entered,continued⟩ := Within.run_bind_ok ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj entered)
  obtain ⟨tape,updated,stepped,last⟩ := Within.run_bind_ok continued
  change ((StateT.lift (before.tape.push event)).run before) = .ok (tape,updated) at stepped
  rw [StateT.run_lift] at stepped
  cases pushed : before.tape.push event with
  | error reason => rw [pushed] at stepped; cases stepped
  | ok saved =>
    rw [pushed] at stepped
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj stepped)
    have same : {before with tape := saved} = after := (Prod.mk.inj (Except.ok.inj last)).2
    subst after
    exact Tape.push_step event pushed

private theorem publish_read_count {before after : Table} {slot seen : Nat}
    (ran : Table.read before slot seen = .ok after) :
    after.publicationCount = before.publicationCount := by
  cases stored : before.entries[slot]? with
  | none => simp [Table.read,stored,throw] at ran
  | some entry =>
    by_cases count : entry.answers.length = seen
    · cases phase : before.phase with
      | ready =>
        cases initial : (slot == 0 && before.entries.size == 1) <;>
          simp only [Table.read,stored,count,beq_self_eq_true,↓reduceIte,phase,initial,
            bind,Except.bind,pure,Except.pure] at ran <;> simp [throw] at ran
        subst after
        rfl
      | active caller =>
        simp [Table.read,stored,count,phase,pure,Except.pure] at ran
        subst after
        let listen := fun row : Request => {row with callers := appendOnce row.callers caller}
        let noteRead := fun row : Request => {row with reads := (slot,seen) :: row.reads}
        change tally ((before.entries.modify slot listen).modify caller noteRead) (·.answers.length) =
          tally before.entries (·.answers.length)
        exact (tally_same _ _ noteRead caller (fun _ => rfl)).trans
          (tally_same _ _ listen slot (fun _ => rfl))
      | selected _ | drained => simp [Table.read,stored,count,phase,throw] at ran
    · simp [Table.read,stored,count,bind,Except.bind,throw] at ran

private theorem inside_count {before after : State} {act : Table → Except String Table}
    (monotone : ∀ {a b}, act a = .ok b → a.publicationCount ≤ b.publicationCount)
    (ran : State.inside before act = .ok after) (capped : PublishedAtMost bound after) :
    PublishedAtMost bound before := by
  obtain ⟨head,parents,changed,stack,step,rfl⟩ := State.inside_state ran
  intro table present
  rw [stack] at present
  rcases List.mem_cons.mp present with rfl | earlier
  · exact (monotone step).trans (capped changed (by simp))
  · exact capped table (by simp [earlier])

private theorem capped_read {state next : State} {spent index slot seen : Nat}
    (ran : advance limit spent index state (.read slot seen) = .ok next)
    (capped : PublishedAtMost bound next) : PublishedAtMost bound state :=
  inside_count (fun h => Nat.le_of_eq (publish_read_count h).symm) ran capped

private theorem capped_request {state next : State} {spent index slot : Nat} {key : Key}
    (ran : advance limit spent index state (.request slot key) = .ok next)
    (capped : PublishedAtMost bound next) : PublishedAtMost bound state := by
  apply inside_count _ ran capped
  intro before after read
  split at read
  · have step : Table.read {before with entries := before.entries.push {key},queue := before.queue ++ [slot]}
        slot 0 = .ok after := read
    rw [publish_read_count step]
    simp [Table.publicationCount,tally]
  · contradiction

private theorem capped_yield {state next : State} {spent index slot answer : Nat}
    (ran : advance limit spent index state (.yield slot answer) = .ok next)
    (capped : PublishedAtMost bound next) : PublishedAtMost bound state := by
  apply inside_count _ ran capped
  intro before after done
  obtain ⟨entry,registered,rfl⟩ := Table.yield_state done
  let update := fun row : Request => {row with answers := row.answers ++ [answer]}
  change before.publicationCount ≤ tally (before.entries.modify slot update) (·.answers.length)
  have increased : tally (before.entries.modify slot update) (·.answers.length) =
      before.publicationCount + 1 := tally_add registered (by simp [update])
  rw [increased]
  exact Nat.le_succ _

private theorem capped_tick {state next : State} {spent index : Nat} {allowed : Bool}
    (ran : advance limit spent index state (.tick allowed) = .ok next)
    (capped : PublishedAtMost bound next) : PublishedAtMost bound state := by
  rw [advance] at ran
  split at ran
  · rename_i valid
    split at ran
    · rename_i table parents stack
      split at ran
      · rename_i slot phase
        split at ran
        · apply inside_count _ ran capped
          intro before after started
          unfold Table.start at started
          split at started
          · simp only [pure,Except.pure] at started
            have same := Except.ok.inj started
            subst after
            exact Nat.le_of_eq
              (tally_same before.entries (·.answers.length)
                (fun row => {row with reads := [],scans := row.scans + 1}) slot (fun _ => rfl)).symm
          · contradiction
        · have nextState : next = {state with denied := true} := (Except.ok.inj ran).symm
          simpa [nextState,PublishedAtMost] using capped
      · have nextState : next = {state with denied := state.denied || !allowed} := (Except.ok.inj ran).symm
        simpa [nextState,PublishedAtMost] using capped
      · contradiction
    · contradiction
  · contradiction

private theorem emit_within (event : Event) (cost : Nat) (charge : event.cost ≤ cost)
    (earlier : ∀ before after : Machine limit initial,
      advance limit before.tape.work before.tape.events.size before.tape.schedule event = .ok after.tape.schedule →
      PublishedAtMost bound after.tape.schedule → PublishedAtMost bound before.tape.schedule)
    (paid : ∀ (before : Machine limit initial), before.tape.schedule.denied = false →
      before.tape.work + cost ≤ limit → event ≠ .tick false) :
    Within (meter limit initial bound) cost (emit event : LiveM limit initial Unit) := by
  intro before after result admitted ran
  obtain ⟨stepped,work,events⟩ := emitted ran
  refine ⟨⟨earlier before after stepped admitted,⟨[event],by simp [meter,events]⟩,rfl,?_,?_⟩,trivial⟩
  · change after.tape.work ≤ before.tape.work + cost
    rw [work]
    exact Nat.add_le_add_left charge _
  · intro clear enough
    exact (advance_uncut ⟨clear,replay_closed_tables before.tape.replayed clear⟩
      (paid before clear enough) stepped).1

private theorem charge_within :
    Within (meter limit initial bound) 1 (charge : LiveM limit initial Bool) := by
  intro before after result admitted ran
  let allowed := !before.tape.schedule.denied && before.tape.work < limit
  have didEmit : (emit (.tick allowed) : LiveM limit initial Unit).run before = .ok ((),after) := by
    unfold charge at ran
    obtain ⟨seen,middle,entered,continued⟩ := Within.run_bind_ok ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj entered)
    obtain ⟨⟨⟩,later,emitted,ret⟩ := Within.run_bind_ok continued
    have same := (Prod.mk.inj (Except.ok.inj ret)).2
    subst later
    exact emitted
  obtain ⟨stepped,work,events⟩ := emitted didEmit
  refine ⟨⟨capped_tick stepped admitted,⟨[.tick allowed],by simp [meter,events]⟩,rfl,?_,?_⟩,trivial⟩
  · change after.tape.work ≤ before.tape.work + 1
    rw [work]
    exact Nat.add_le_add_left (by cases allowed <;> simp [Event.cost]) _
  · intro clear enough
    have room : before.tape.work < limit := by
      change before.tape.work + 1 ≤ limit at enough
      omega
    have accepted : allowed = true := by
      change before.tape.schedule.denied = false at clear
      simp [allowed,clear,room]
    rw [accepted] at stepped
    exact (advance_uncut ⟨clear,replay_closed_tables before.tape.replayed clear⟩ (by decide) stepped).1

private theorem current_run {before after : Machine limit initial} {table : Table}
    (ran : (current : LiveM limit initial Table).run before = .ok (table,after)) :
    before = after ∧ before.tape.schedule.tables.head? = some table := by
  unfold current at ran
  obtain ⟨seen,middle,entered,lookedUp⟩ := Within.run_bind_ok ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj entered)
  cases stored : before.tape.schedule.tables.head? with
  | none => rw [stored] at lookedUp; cases lookedUp
  | some present =>
    rw [stored] at lookedUp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj lookedUp)
    exact ⟨rfl,rfl⟩

private theorem entry_publications {table : Table} {index : Nat} {entry : Request}
    (found : table.entries[index]? = some entry) : entry.answers.length ≤ table.publicationCount := by
  have present : entry ∈ table.entries.toList := List.mem_of_getElem? (by simpa using found)
  change entry.answers.length ≤ (table.entries.toList.map (·.answers.length)).sum
  exact List.le_sum_of_mem (List.mem_map_of_mem present)

/-- Seeing a reply prefix does not pay for the producer. Registration
also costs no work and initially supplies an empty reply prefix. -/
theorem demand_within (key : Key) :
    Within (meter limit initial bound) 0 (demand key : LiveM limit initial (List Nat)) (fun ids => ids.length ≤ bound) := by
  intro before after ids bounded ran
  unfold demand at ran
  obtain ⟨table,middle,entered,read⟩ := Within.run_bind_ok ran
  obtain ⟨rfl,head⟩ := current_run entered
  cases event : table.requestEvent key with
  | request slot key =>
    rw [event] at read
    have allowed : Within (meter limit initial bound) 0 (emit (.request slot key) : LiveM limit initial Unit) :=
      emit_within _ 0 (Nat.le_refl 0) (fun _ _ => capped_request) (by intro _ _ _ impossible; cases impossible)
    exact (Within.bind (c := 0) (d := 0) allowed
      (fun _ => Within.pure (post := fun ids : List Nat => ids.length ≤ bound) [] (Nat.zero_le bound))) bounded read
  | read slot seen =>
    rw [event] at read
    obtain ⟨entry,registered,_,_⟩ := Table.requestEvent_read event
    change (show LiveM limit initial (List Nat) from do
      let some request := table.entries[slot]? | throw "demand selected an unregistered caller slot"
      emit (.read slot seen)
      return request.answers).run before = .ok (ids,after) at read
    rw [registered] at read
    obtain ⟨⟨⟩,later,emitted,ret⟩ := Within.run_bind_ok read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ret)
    have allowed : Within (meter limit initial bound) 0 (emit (.read slot seen) : LiveM limit initial Unit) :=
      emit_within _ 0 (Nat.le_refl 0) (fun _ _ => capped_read) (by intro _ _ _ impossible; cases impossible)
    have movement := (allowed bounded emitted).1
    have tableBound := movement.admitted table (List.mem_of_head? head)
    exact ⟨movement,(entry_publications registered).trans tableBound⟩
  | _ =>
    rw [event] at read
    cases read

private theorem publication_event {table : Table} {slot answer : Nat} {event : Event}
    (emitted : table.publicationEvent slot answer = some event) : event = .yield slot answer := by
  unfold Table.publicationEvent at emitted
  split at emitted
  · contradiction
  · split at emitted
    · contradiction
    · exact (Option.some.inj emitted).symm

private theorem publish_within (slot width : Nat) (values : List Operand) :
    Within (meter limit initial bound) 0 (publish slot width values : LiveM limit initial Unit) := by
  unfold publish
  split
  · apply Within.bind (c := 0) (d := 0) (intern_within (.reply values))
    intro handle
    apply Within.bind (c := 0) (d := 0) current_within
    intro table
    cases found : table.publicationEvent slot handle with
    | none => exact Within.pure () trivial
    | some event =>
      have same := publication_event found
      subst event
      exact emit_within _ 0 (Nat.le_refl 0) (fun _ _ => capped_yield) (by intro _ _ _ impossible; cases impossible)
  · intro before after value bounded ran
    cases ran

def costs (program : Program) (rank : String → Nat) (replies probe : Nat) : Costs where
  replies _ := replies
  direct mode := directWork program.clauses (rank mode + 1) mode
  probe := probe

private theorem operations_qualified (program : Program) (rank : String → Nat)
    (ranked : DirectRanked program.clauses rank) (slot width probe : Nat) (miss : Pattern → LiveM limit initial Bool)
    (probeBound : ∀ raw, Within (meter limit initial bound) probe (miss raw)) :
    Qualified (meter limit initial bound) (costs program rank bound probe)
      (operations program slot width miss) program.clauses where
  charge := charge_within
  denied := Within.bind (c := 0) (d := 0) get_within fun state => Within.pure state.tape.schedule.denied trivial
  demand premise args := by
    apply Within.liftBind
    intro mode _
    cases program.modes[mode]? with
    | none => exact Within.error _
    | some spec =>
      apply Within.bind (c := 0) (d := 0) (key_within mode spec.inputs args)
      intro key
      exact (demand_within key).mapResult (fun ids => (mode,ids)) fun _ fit => fit
  reply _ handle := reply_within handle
  miss := probeBound
  publish := publish_within slot width
  direct mode args := ranked.within charge_within ((args.map PrivateCalls.Execution.Clauses.operandNodes).sum + 1) mode args

def activationWork (program : Program) (caps : Costs) : Nat :=
  1 + ((program.modes.toList.map fun spec => (program.clauses.map (caps.clause (modeName spec.name))).sum).max?).getD 0

/-- The default live path runs the certified schedule. Its body bound
comes from that schedule, the finite table publication support, and
the cost of an isolated probe. This includes nested reply loops. -/
theorem activate_within (program : Program) (rank : String → Nat)
    (ranked : DirectRanked program.clauses rank) (probe slot : Nat) (miss : Pattern → LiveM limit initial Bool)
    (scheduled : program.emitted = none)
    (probeBound : ∀ raw, Within (meter limit initial bound) probe (miss raw)) :
    Within (meter limit initial bound) (activationWork program (costs program rank bound probe) - 1)
      (activate program miss slot) := by
  unfold activate
  let caps := costs program rank bound probe
  let body := (program.modes.toList.map fun spec => (program.clauses.map (caps.clause (modeName spec.name))).sum).max?.getD 0
  have fuel : activationWork program caps - 1 = body := by simp [activationWork,body]
  rw [fuel,← Nat.zero_add body]
  apply Within.bind current_within
  intro table
  cases table.entries[slot]? with
  | none => exact Within.error _
  | some request =>
    dsimp only
    cases known : program.modes[request.key.mode]? with
    | none => exact Within.error _
    | some spec =>
      rw [← Nat.zero_add body]
      apply Within.bind (listMap_within request.key.arguments operand_within)
      intro args
      simp only [scheduled]
      apply (PrivateCalls.Execution.ClauseWork.runBodies_within
        (operations_qualified program rank ranked slot spec.outputs probe miss probeBound) (modeName spec.name) args).widen
      apply List.le_max?_getD_of_mem
      have member : spec ∈ program.modes.toList := List.mem_of_getElem? (by simpa using known)
      exact List.mem_map_of_mem member

/-- A successful live activation supplies its own scheduler suffix.
The cap includes the already paid starting tick. The sufficient-work
premise guarantees a clear clock at the end of the body. -/
theorem activation_suffix (program : Program) (rank : String → Nat)
    (ranked : DirectRanked program.clauses rank) (probe slot : Nat) (miss : Pattern → LiveM limit initial Bool)
    (scheduled : program.emitted = none) (probeBound : ∀ raw, Within (meter limit initial bound) probe (miss raw))
    {before after : Machine limit initial} (ran : (activate program miss slot).run before = .ok ((),after))
    (supported : PublishedAtMost bound after.tape.schedule) (clear : before.tape.schedule.denied = false)
    (enough : before.tape.work + (activationWork program (costs program rank bound probe) - 1) ≤ limit) :
    ∃ suffix, after.tape.events.toList = before.tape.events.toList ++ suffix ∧
      replayFrom limit before.tape.work before.tape.events.size before.tape.schedule suffix = .ok after.tape.schedule ∧
      1 + Event.work suffix ≤ activationWork program (costs program rank bound probe) ∧ after.tape.schedule.denied = false := by
  have bounded := (activate_within program rank ranked probe slot miss scheduled probeBound supported ran).1
  obtain ⟨suffix,appended⟩ := bounded.appended
  have layout : after.tape.events.toList = before.tape.events.toList ++ suffix := appended.symm
  have beforeRun : replayFrom limit 0 0 {} before.tape.events.toList = .ok before.tape.schedule := before.tape.replayed
  have beforeWork := before.tape.exactWork
  have tail := after.tape.replayed
  rw [layout,replay,replayFrom_append,beforeRun] at tail
  refine ⟨suffix,layout,?_,?_,bounded.clear clear enough⟩
  · simpa only [Except.bind,Nat.zero_add,Array.length_toList,beforeWork] using tail
  · have total := after.tape.exactWork
    rw [layout,Event.work_append,beforeWork] at total
    have spent := bounded.spent
    change after.tape.work ≤ before.tape.work + (activationWork program (costs program rank bound probe) - 1) at spent
    unfold activationWork at spent ⊢
    omega

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.TableWork
