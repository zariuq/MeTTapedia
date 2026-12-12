module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.SharedCalls
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-! # Demand-driven tables for scoped calls

Scanning a body against a table collects the requests it reaches and the
conclusions supported by its available replies. A table is closed when
all those requests and conclusions are present. At a demanded request,
a supported closed table has exactly the least-model answers.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

open CallReturn

variable {Request Value Test RuleId : Type}

structure Scan (Request Value : Type) where
  requests : List Request
  replies : List Value

private def plainControl : Control Request Value Test → Control Request Value Test
  | .run body => .run (withoutFresh body)
  | focus => focus

/-- A readout folds the completed local path. Each invoked premise supplies
its table key. A readout can retain that key without expanding its proofs. -/
structure Readout (Request Value Test Result : Type) where
  yield : Value → Result
  check : Test → Result → Result
  invoke : Request → Value → Result → Result

def scanWith {Result : Type} (out : Readout Request Value Test Result)
    (test : Test → Bool) (read : Request → List Value) :
    Body Request Value Test → Scan Request Result
  | .refuse | .fresh _ _ => ⟨[], []⟩
  | .yield value => ⟨[], [out.yield value]⟩
  | .check guard tail => if test guard then
      let found := scanWith out test read tail
      ⟨found.requests, found.replies.map (out.check guard)⟩
    else ⟨[], []⟩
  | .invoke request resume =>
    let remaining := (read request).map fun v => (v, scanWith out test read (resume v))
    ⟨request :: remaining.flatMap (fun entry => entry.2.requests),
      remaining.flatMap (fun entry => entry.2.replies.map (out.invoke request entry.1))⟩

def scanBody (test : Test → Bool) (read : Request → List Value) (body : Body Request Value Test) :
    Scan Request Value :=
  scanWith ⟨id, fun _ => id, fun _ _ => id⟩ test read body

theorem scanBody_check (test : Test → Bool) (read : Request → List Value)
    (guard : Test) (tail : Body Request Value Test) :
    scanBody test read (.check guard tail) = if test guard then scanBody test read tail else ⟨[], []⟩ := by
  cases evaluated : test guard <;> simp [scanBody, scanWith, evaluated]

theorem scanBody_invoke (test : Test → Bool) (read : Request → List Value)
    (request : Request) (resume : Value → Body Request Value Test) :
    scanBody test read (.invoke request resume) =
      let remaining := (read request).map fun v => scanBody test read (resume v)
      ⟨request :: remaining.flatMap Scan.requests, remaining.flatMap Scan.replies⟩ := by
  simp [scanBody, scanWith, List.flatMap_map]

/-- Which call a body can demand when each already returned premise is
justified. A call is demanded as soon as its input is ready, including
when it has no reply. This interpretation concerns bodies without fresh
name openings. -/
def Demands (holds : Test → Prop) (replies : Request → Value → Prop) (asked : Request) :
    Body Request Value Test → Prop
  | .refuse | .yield _ | .fresh _ _ => False
  | .check guard tail => holds guard ∧ Demands holds replies asked tail
  | .invoke request resume => asked = request ∨
      ∃ reply, replies request reply ∧ Demands holds replies asked (resume reply)

theorem demands_mono {holds : Test → Prop} {before after : Request → Value → Prop}
    (more : ∀ q v, before q v → after q v) {asked : Request} {body : Body Request Value Test}
    (found : Demands holds before asked body) : Demands holds after asked body := by
  induction body with
  | refuse | yield | fresh => cases found
  | check _ _ ih => exact ⟨found.1,ih found.2⟩
  | invoke req _ ih =>
    rcases found with direct | ⟨reply,available,tail⟩
    · exact .inl direct
    · exact .inr ⟨reply,more req reply available,ih reply tail⟩

theorem scan_requests_iff (test : Test → Bool) (read : Request → List Value)
    (body : Body Request Value Test) (asked : Request) :
    asked ∈ (scanBody test read body).requests ↔
      Demands (fun g => test g = true) (fun q v => v ∈ read q) asked body := by
  induction body with
  | refuse | yield | fresh => simp [scanBody, scanWith, Demands]
  | check guard tail ih => cases evaluated : test guard <;> simp [scanBody_check,Demands,evaluated,ih]
  | invoke request resume ih => simp [scanBody_invoke,Demands,ih]

theorem scan_reply_iff (test : Test → Bool) (read : Request → List Value)
    (body : Body Request Value Test) (value : Value) :
    value ∈ (scanBody test read body).replies ↔
      (withoutFresh body).holdsIn (fun g => test g = true) (fun q v => v ∈ read q) value := by
  induction body with
  | refuse | fresh => simp [scanBody, scanWith, withoutFresh, Body.holdsIn]
  | yield v =>
    change value ∈ [v] ↔ v = value
    rw [List.mem_singleton]
    exact eq_comm
  | check guard tail ih =>
    cases evaluated : test guard <;> simp [scanBody_check, withoutFresh, Body.holdsIn, evaluated, ih]
  | invoke request resume ih => simp [scanBody_invoke, withoutFresh, Body.holdsIn, ih]

/-- Changing a table outside the requests actually reached by the body
preserves both its footprint and its returns. -/
theorem scan_frame (test : Test → Bool) (before after : Request → List Value)
    (body : Body Request Value Test)
    (same : ∀ q ∈ (scanBody test before body).requests, after q = before q) :
    scanBody test after body = scanBody test before body := by
  induction body with
  | refuse | yield | fresh => rfl
  | check guard tail ih =>
    cases evaluated : test guard <;> simp_all [scanBody_check]
  | invoke request resume ih =>
    have sameInput : after request = before request := same request (by simp [scanBody_invoke])
    have sameTail : (before request).map (fun v => scanBody test after (resume v)) =
        (before request).map (fun v => scanBody test before (resume v)) := by
      apply List.map_congr_left
      intro reply known
      apply ih reply
      intro q reached
      exact same q (by
        simp only [scanBody_invoke, List.mem_cons, List.mem_flatMap, List.mem_map]
        exact .inr ⟨_, ⟨reply, known, rfl⟩, reached⟩)
    simp only [scanBody_invoke, sameInput, sameTail]

variable {P : Program Request Value Test RuleId}

def scan (plan : SharedCalls.Effective P) (read : Request → List Value) (request : Request) : Scan Request Value :=
  let visits := (plan.entries request).map fun (_, body) => scanBody plan.test read body
  ⟨visits.flatMap Scan.requests, visits.flatMap Scan.replies⟩

theorem request_frame (plan : SharedCalls.Effective P) (before after : Request → List Value)
    (request : Request) (same : ∀ q ∈ (scan plan before request).requests, after q = before q) :
    scan plan after request = scan plan before request := by
  have visits : (plan.entries request).map (fun (_,b) => scanBody plan.test after b) =
      (plan.entries request).map (fun (_,b) => scanBody plan.test before b) := by
    apply List.map_congr_left
    rintro ⟨id,body⟩ entered
    apply scan_frame
    intro q reached
    exact same q (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem entered, reached⟩)
  simp only [scan, visits]

theorem scan_reply (plan : SharedCalls.Effective P) (read : Request → List Value) (request : Request)
    (value : Value) : value ∈ (scan plan read request).replies ↔
      ∃ id body, P.entry request id body ∧ (withoutFresh body).holdsIn P.holds (fun q v => v ∈ read q) value := by
  have tests : (fun g => plan.test g = true) = P.holds := by
    funext g
    exact propext plan.test_iff
  simp [scan, scan_reply_iff, tests, plan.entry_iff]

theorem scan_demand (plan : SharedCalls.Effective P) (read : Request → List Value) (request asked : Request) :
    asked ∈ (scan plan read request).requests ↔
      ∃ id body, P.entry request id body ∧ Demands P.holds (fun q v => v ∈ read q) asked body := by
  have tests : (fun g => plan.test g = true) = P.holds := by
    funext g
    exact propext plan.test_iff
  simp [scan,scan_requests_iff,tests,plan.entry_iff]

structure Snapshot (Request Value : Type) where
  requests : List Request
  publications : List (Request × Value)

namespace Snapshot

def empty : Snapshot Request Value := ⟨[], []⟩

structure Registry (table : Snapshot Request Value) : Prop where
  requests : table.requests.Nodup
  publications : table.publications.Nodup
  registered : ∀ row ∈ table.publications, row.1 ∈ table.requests

theorem empty_registry : (empty (Request := Request) (Value := Value)).Registry := by
  exact ⟨List.nodup_nil,List.nodup_nil,by simp [empty]⟩

def read [DecidableEq Request] (table : Snapshot Request Value) (request : Request) : List Value :=
  table.publications.reverse.filterMap fun row => if row.1 = request then some row.2 else none

theorem mem_read [DecidableEq Request] (table : Snapshot Request Value) (q : Request) (v : Value) :
    v ∈ table.read q ↔ (q,v) ∈ table.publications := by
  constructor
  · intro found
    obtain ⟨⟨request, value⟩, present, selected⟩ := List.mem_filterMap.mp found
    by_cases same : request = q
    · subst request
      have eq : value = v := by simpa using selected
      simpa [eq] using present
    · simp [same] at selected
  · intro present
    exact List.mem_filterMap.mpr ⟨(q,v), by simpa using present, by simp⟩

theorem Registry.read_unique [DecidableEq Request] {table : Snapshot Request Value}
    (registry : table.Registry) (q : Request) : (table.read q).Nodup := by
  let decode := fun (row : Request × Value) => if row.1 = q then some row.2 else none
  change (table.publications.reverse.filterMap decode).Nodup
  apply (List.nodup_reverse.mpr registry.publications).filterMap
  rintro ⟨left,v⟩ ⟨right,w⟩ output fromLeft fromRight
  by_cases leftKey : left = q <;> by_cases rightKey : right = q <;>
    simp_all [decode]

end Snapshot

inductive Entry (Request Value : Type) where
  | demand (request : Request)
  | publish (request : Request) (value : Value)

section Replay

variable [DecidableEq Request] [DecidableEq Value]

def accept (plan : SharedCalls.Effective P) (table : Snapshot Request Value) :
    Entry Request Value → Option (Snapshot Request Value)
  | .demand q =>
    if q ∈ table.requests then none else some { table with requests := q :: table.requests }
  | .publish q v =>
    if q ∈ table.requests ∧ (q,v) ∉ table.publications ∧ v ∈ (scan plan table.read q).replies then
      some { table with publications := (q,v) :: table.publications }
    else none

def replayFrom (plan : SharedCalls.Effective P) : Snapshot Request Value → List (Entry Request Value) →
    Option (Snapshot Request Value)
  | table, [] => some table
  | table, entry :: rest => (accept plan table entry).bind fun next => replayFrom plan next rest

def replay (plan : SharedCalls.Effective P) (journal : List (Entry Request Value)) : Option (Snapshot Request Value) :=
  replayFrom plan Snapshot.empty journal

def Supported (P : Program Request Value Test RuleId) (table : Snapshot Request Value) : Prop :=
  ∀ q v, v ∈ table.read q → ∃ trace, Evaluation P (.call q) v trace

theorem accept_registry (plan : SharedCalls.Effective P) {before after : Snapshot Request Value}
    (registry : before.Registry) {entry : Entry Request Value} (read : accept plan before entry = some after) :
    after.Registry := by
  cases entry with
  | demand request =>
    by_cases present : request ∈ before.requests
    · simp [accept,present] at read
    · simp [accept,present] at read
      subst after
      exact ⟨List.nodup_cons.mpr ⟨present,registry.requests⟩,registry.publications,
        fun row known => List.mem_cons_of_mem _ (registry.registered row known)⟩
  | publish request value =>
    by_cases permitted : request ∈ before.requests ∧ (request,value) ∉ before.publications ∧
        value ∈ (scan plan before.read request).replies
    · simp [accept,permitted] at read
      subst after
      refine ⟨registry.requests,List.nodup_cons.mpr ⟨permitted.2.1,registry.publications⟩,?_⟩
      intro row observed
      rcases List.mem_cons.mp observed with rfl | earlier
      · exact permitted.1
      · exact registry.registered row earlier
    · simp [accept,permitted] at read

theorem accept_supported (plan : SharedCalls.Effective P) {before after : Snapshot Request Value}
    (sound : Supported P before) {entry : Entry Request Value} (read : accept plan before entry = some after) :
    Supported P after := by
  cases entry with
  | demand request =>
    by_cases present : request ∈ before.requests
    · simp [accept, present] at read
    · simp [accept, present] at read
      subst after
      exact sound
  | publish request value =>
    by_cases permitted : request ∈ before.requests ∧ (request,value) ∉ before.publications ∧
        value ∈ (scan plan before.read request).replies
    · simp [accept, permitted] at read
      subst after
      intro q v present
      rw [Snapshot.mem_read, List.mem_cons] at present
      rcases present with equal | older
      · cases equal
        obtain ⟨id, body, entry, holds⟩ := (scan_reply plan before.read request value).mp permitted.2.2
        obtain ⟨_, trace⟩ := evaluation_of_withoutFresh P _ sound holds
        exact ⟨_, .enter entry trace⟩
      · exact sound _ _ ((Snapshot.mem_read before ..).mpr older)
    · simp [accept, permitted] at read

theorem replayFrom_supported (plan : SharedCalls.Effective P) {before after : Snapshot Request Value}
    (initial : Supported P before) {journal : List (Entry Request Value)}
    (read : replayFrom plan before journal = some after) : Supported P after := by
  induction journal generalizing before with
  | nil => cases read; exact initial
  | cons entry rest ih =>
    obtain ⟨next, accepted, later⟩ := Option.bind_eq_some_iff.mp read
    exact ih (accept_supported plan initial accepted) later

theorem replay_supported (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    {journal : List (Entry Request Value)} (read : replay plan journal = some table) : Supported P table :=
  replayFrom_supported plan (fun _ _ found => by simp [Snapshot.read, Snapshot.empty] at found) read

def checkClosed (plan : SharedCalls.Effective P) (table : Snapshot Request Value) : Bool :=
  table.requests.all fun q =>
    let scanned := scan plan table.read q
    scanned.requests.all (table.requests.contains ·) && scanned.replies.all ((table.read q).contains ·)

theorem closed_at (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    (closed : checkClosed plan table = true) {q : Request} (present : q ∈ table.requests) :
    (∀ sub ∈ (scan plan table.read q).requests, sub ∈ table.requests) ∧
      ∀ value ∈ (scan plan table.read q).replies, value ∈ table.read q := by
  simpa [checkClosed] using (List.all_eq_true.mp closed q present)

private def BodyCovered (plan : SharedCalls.Effective P) (table : Snapshot Request Value)
    (body : Body Request Value Test) : Prop :=
  ∀ q ∈ (scanBody plan.test table.read body).requests, q ∈ table.requests

private def Covered (plan : SharedCalls.Effective P) (table : Snapshot Request Value) :
    Control Request Value Test → Prop
  | .call request => request ∈ table.requests
  | .run body => BodyCovered plan table body
  | .returned _ => True

private theorem complete (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    (closed : checkClosed plan table = true) {control : Control Request Value Test} {value trace}
    (evaluation : Evaluation P control value trace) (ready : Covered plan table control) :
    (plainControl control).holdsIn P.holds (fun q v => v ∈ table.read q) value := by
  induction evaluation with
  | @enter request id body value trace entered _ ih =>
    have qReady := closed_at plan closed ready
    have bodyReady : Covered plan table (.run body) := by
      intro q reached
      apply qReady.1 q
      exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (plan.entry_iff.mpr entered), reached⟩
    exact qReady.2 _ ((scan_reply plan _ _ _).mpr ⟨_, _, entered, ih bodyReady⟩)
  | check holds _ ih =>
    exact ⟨holds, ih (by simpa [Covered, BodyCovered, scanBody_check, plan.test_iff.mpr holds] using ready)⟩
  | invoke _ _ child rest =>
    have first := child (ready _ (by simp [scanBody_invoke]))
    exact ⟨_, first, rest (fun sub reached => ready sub (by
      simp only [scanBody_invoke, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact .inr ⟨_, ⟨_, first, rfl⟩, reached⟩))⟩
  | fresh enabled _ _ _ _ _ => simp [plan.opensNames] at enabled
  | yield | returned => rfl

theorem exact_at_supported (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    (supported : Supported P table)
    (closed : checkClosed plan table = true) {q : Request} (present : q ∈ table.requests) (value : Value) :
    value ∈ table.read q ↔ ∃ trace, Walk P ⟨.call q, []⟩ trace ⟨.returned value, []⟩ := by
  constructor
  · intro found
    obtain ⟨trace, source⟩ := supported q value found
    exact ⟨trace, (walk_iff P).mpr source⟩
  · rintro ⟨_, ran⟩
    exact complete plan closed ((walk_iff P).mp ran) present

/-- A checked closed journal computes exactly the completed private walks
at any retained request. -/
theorem exact_at (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    {journal : List (Entry Request Value)} (read : replay plan journal = some table)
    (closed : checkClosed plan table = true) {q : Request} (present : q ∈ table.requests) (value : Value) :
    value ∈ table.read q ↔ ∃ trace, Walk P ⟨.call q, []⟩ trace ⟨.returned value, []⟩ :=
  exact_at_supported plan (replay_supported plan read) closed present value

/-- A sound, closed table returns precisely the least-model answers at
its demanded requests. -/
theorem tabled_iff_leastModel (effective : SharedCalls.Effective P)
    {table : Snapshot Request Value} (sound : Supported P table)
    (closed : checkClosed effective table = true) {q : Request}
    (demanded : q ∈ table.requests) (value : Value) :
    value ∈ table.read q ↔ P.leastModel q value := by
  rw [exact_at_supported effective sound closed demanded, P.leastModel_iff_derivable, Program.derivable]
  exact exists_congr fun _ => walk_iff P

end Replay

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
