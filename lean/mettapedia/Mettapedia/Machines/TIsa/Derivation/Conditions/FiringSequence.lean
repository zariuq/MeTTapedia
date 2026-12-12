module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSelection
public import Mettapedia.GSLT.Contracts.OccurrenceExecution
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Composing compiled firing schedules

A schedule whose commands were consumed and whose endpoint is a new search can hand that
search to the next schedule. Exhaustion and a still-pending command are not such boundaries.
Every finite source firing path has a compiled schedule with exactly its ordered sequence
of post-publication stores. The per-poll fuel can be chosen once for that path.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

open Mettapedia.GSLT
open IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes nodes_chain batches completed readCompleted reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result Trace observe)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open FiringSchedule (Select Publication follow Packet event)

variable {F T V B : Type}

/-- Concatenate at a returned search, not merely at a value with no further commands. For
example, a refused publication can consume its command and still end exhausted. -/
theorem append_after_search (seek : FiringCursor.Poll F T V B) (fuel : Nat)
    (grant : Publication V → Bool) (earlier later : List Select) (start : Config F T V B)
    (a : Nat) (store : Store V)
    (concluded : (follow seek fuel grant earlier start).rest = .run a store)
    (consumed : (follow seek fuel grant earlier start).todo = []) :
    let left := follow seek fuel grant earlier start
    let right := follow seek fuel grant later (.run a store)
    follow seek fuel grant (earlier ++ later) start =
      { right with effects := left.effects ++ right.effects, used := left.used + right.used } := by
  induction earlier generalizing start with
  | nil =>
    have initial : start = .run a store := concluded
    subst start
    simp [follow]
  | cons command rest ih =>
    dsimp only
    cases polled : (seek fuel start).1 with
    | succeed allowance world sk chosen fk =>
      cases sk with
      | goals => simp [follow, polled] at consumed
      | fire =>
        cases command with
        | pass =>
          have combined := ih (.fail allowance world fk)
            (by simpa only [follow, polled] using concluded) (by simpa only [follow, polled] using consumed)
          simp only [List.cons_append, follow, polled]
          rw [combined]
          simp [Nat.add_assoc]
        | publish =>
          cases allowance with
          | zero => simp [follow, polled] at concluded
          | succ allowance =>
            by_cases allowed : grant (event world chosen) = true
            · have combined := ih (.run allowance (event world chosen).after)
                (by simpa only [follow, polled, allowed, if_true] using concluded)
                (by simpa only [follow, polled, allowed, if_true] using consumed)
              simp only [List.cons_append, follow, polled, allowed, if_true]
              rw [combined]
              simp [Nat.add_assoc]
            · simp [follow, polled, allowed] at consumed
    | run | rules | solve | scan | ask | fail | taking | making | halt => simp [follow, polled] at consumed

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
  (P : List (RuleWithCondition F T))

def system : GSLT := equalityGSLT (Store V) (Fires M A P)

/-- The chronological publication record retains the firing that licenses each effect and the
connection between the store before that effect and the store after the previous one. -/
inductive Recorded : Store V → List (Publication V) → Store V → Prop
  | nil (store : Store V) : Recorded store [] store
  | commit {store finish : Store V} {tail : List (Publication V)} (rule : RuleWithCondition F T)
      (chosen : PointedMatch V B) (member : (rule, chosen) ∈ firings M A P store)
      (rest : Recorded (event store chosen).after tail finish) :
      Recorded store (event store chosen :: tail) finish

theorem Recorded.path {store finish : Store V} {effects : List (Publication V)}
    (record : Recorded M A P store effects finish) :
    ∃ path : ExecutionPath (system M A P) store finish, nodes path = store :: effects.map Publication.after := by
  induction record with
  | nil s => exact ⟨.refl s, rfl⟩
  | @commit s final tail rule chosen member rest ih =>
    obtain ⟨path, formed⟩ := ih
    have fired : Fires M A P s (event s chosen).after := (fires_iff M A P _ _).mpr ⟨(rule, chosen), member, rfl⟩
    exact ⟨.cons ⟨fired⟩ path, congrArg (fun ts : List (Store V) => s :: ts) formed⟩

omit [DecidableEq V] in
private theorem batches_cons {View : Type*} {Answer : Type} (emit : View → View → List Answer)
    (a b : View) (tail : List View) : batches emit (a :: b :: tail) = emit a b :: batches emit (b :: tail) := rfl

theorem Recorded.trace {store finish : Store V} {effects : List (Publication V)}
    (record : Recorded M A P store effects finish) {View : Type*} {Answer : Type}
    (read : Store V → View) (emit : View → View → List Answer) :
    batches emit ((store :: effects.map Publication.after).map read) =
      effects.map (fun e => emit (read e.before) (read e.after)) := by
  induction record with
  | nil => rfl
  | @commit s final tail rule chosen member rest ih =>
    exact (batches_cons emit (read s) (read (event s chosen).after) _).trans
      (congrArg (fun trace => emit (read s) (read (event s chosen).after) :: trace) ih)

open FiringFrontier (AtStore)

/-- A paused selection belongs to a single committed store. Even when allowance is exhausted,
no intermediate state of a take/make sequence is exposed as the last published store. -/
def AtPublished (store : Store V) (c : Config F T V B) : Prop :=
  (∃ capacity, AtStore capacity store c) ∨ c = .halt (.exhausted store)

omit [DecidableEq V] in
theorem AtPublished.run {store finish : Store V} {capacity : Nat}
    (here : AtPublished (F := F) (T := T) (B := B) store (.run capacity finish)) : store = finish := by
  rcases here with ⟨_, same | impossible⟩ | impossible
  · exact (Prod.mk.inj (Option.some.inj same)).2.symm
  · cases impossible
  · cases impossible

/-- Reflect every emitted prefix, also when the remaining request is denied or not yet settled.
The pending matches must come from this store; an arbitrary forged search continuation is not
covered. Passing consumes a match but makes no publication. -/
theorem follows_recorded_from (fuel : Nat) (grant : Publication V → Bool) (choices : List Select)
    {capacity : Nat} {store : Store V} {state : Config F T V B} (live : AtStore capacity store state)
    (licensed : ∀ m ∈ state.pending M A P, ∃ rule, (rule, m) ∈ firings M A P store) :
    let packet := follow (FiringCursor.ordinary M A P) fuel grant choices state
    ∃ finish, Recorded M A P store packet.effects finish ∧ AtPublished finish packet.rest := by
  induction choices generalizing capacity store state with
  | nil => exact ⟨store, .nil store, .inl ⟨capacity, live⟩⟩
  | cons command tail ih =>
    have ⟨unchanged, pending⟩ := FiringFrontier.slice_sound M A P fuel state live
    change AtStore capacity store (FiringCursor.ordinary M A P fuel state).1 at unchanged
    change (FiringCursor.ordinary M A P fuel state).1.pending M A P = state.pending M A P at pending
    dsimp only
    cases polled : (FiringCursor.ordinary M A P fuel state).1 with
    | succeed a s sk m fk =>
      rw [polled] at unchanged pending
      cases sk with
      | goals =>
        simp only [follow, polled]
        exact ⟨store, .nil store, .inl ⟨capacity, unchanged⟩⟩
      | fire =>
        have same : a = capacity ∧ s = store := by
          rcases unchanged with atStore | impossible
          · exact Prod.mk.inj (Option.some.inj atStore)
          · cases impossible
        obtain ⟨rfl, rfl⟩ := same
        have split : m :: (.fail a s fk : Config F T V B).pending M A P = state.pending M A P := pending
        cases command with
        | pass =>
          have tailLicensed : ∀ n ∈ (.fail a s fk : Config F T V B).pending M A P,
              ∃ rule, (rule, n) ∈ firings M A P s := by
            intro n inside
            exact licensed n (split ▸ List.mem_cons_of_mem _ inside)
          simpa only [follow, polled] using ih (.inl rfl) tailLicensed
        | publish =>
          cases a with
          | zero =>
            simp only [follow, polled]
            exact ⟨s, .nil s, .inr rfl⟩
          | succ a =>
            by_cases allowed : grant (event s m) = true
            · obtain ⟨rule, member⟩ := licensed m (split ▸ List.mem_cons_self)
              let next := (event s m).after
              have fresh : ∀ n ∈ (.run a next : Config F T V B).pending M A P,
                  ∃ r, (r, n) ∈ firings M A P next := by
                intro n inside
                obtain ⟨⟨r, found⟩, inFirings, equal⟩ := List.mem_map.mp inside
                cases equal
                exact ⟨r, inFirings⟩
              obtain ⟨finish, recorded, position⟩ := ih (.inl rfl) fresh
              simp only [follow, polled, allowed, if_true]
              exact ⟨finish, .commit rule m member recorded, position⟩
            · simp only [follow, polled, allowed]
              exact ⟨s, .nil s, .inl ⟨a + 1, unchanged⟩⟩
    | run | rules | solve | scan | ask | fail | taking | making | halt =>
      rw [polled] at unchanged
      simp only [follow, polled]
      exact ⟨store, .nil store, .inl ⟨capacity, unchanged⟩⟩

/-- Run the selection cursor until the requested publication.
No publication is returned for a short poll, a missing choice, or refusal. -/
def selectPublicationBy (poll : FiringCursor.Poll F T V B)
    (fuel : Nat) (grant : Publication V → Bool) (skip : Nat) (store : Store V) :
    Option (Publication V) :=
  (follow poll fuel grant (FiringSelection.commands skip) (.run 1 store)).effects.head?

def selectPublication (fuel : Nat) (grant : Publication V → Bool) (skip : Nat) (store : Store V) :
    Option (Publication V) :=
  selectPublicationBy (FiringCursor.ordinary M A P) fuel grant skip store

theorem selectPublication_sound (fuel : Nat) (grant : Publication V → Bool) (skip : Nat)
    {store : Store V} {written : Publication V} (ran : selectPublication M A P fuel grant skip store = some written) :
    written.before = store ∧ Fires M A P store written.after ∧ grant written = true := by
  have licensed : ∀ m ∈ (Config.run 1 store : Config F T V B).pending M A P,
      ∃ rule, (rule, m) ∈ firings M A P store := by
    intro candidate found
    obtain ⟨firing, listed, rfl⟩ := List.mem_map.mp found
    exact ⟨firing.1, listed⟩
  obtain ⟨last, record, _⟩ := follows_recorded_from M A P fuel grant (FiringSelection.commands skip)
    (store := store) (state := .run 1 store) (.inl rfl) licensed
  let packet := follow (FiringCursor.ordinary M A P) fuel grant (FiringSelection.commands skip) (.run 1 store)
  change packet.effects.head? = some written at ran
  have authorized : grant written = true :=
    FiringSchedule.published_authorized _ fuel grant _ _ written (List.mem_of_head? ran)
  change Recorded M A P store packet.effects last at record
  generalize packet.effects = effects at ran record
  cases record with
  | nil => cases ran
  | commit rule selected member _ =>
    obtain rfl : event store selected = written := Option.some.inj ran
    exact ⟨rfl, (fires_iff M A P _ _).mpr ⟨(rule, selected), member, rfl⟩, authorized⟩

theorem selectPublication_complete (grant : Publication V → Bool) {store : Store V}
    {rule : RuleWithCondition F T} {selected : PointedMatch V B}
    (member : (rule, selected) ∈ firings M A P store) (allowed : grant (event store selected) = true) :
    ∃ skip lower, ∀ fuel, lower ≤ fuel →
      selectPublication M A P fuel grant skip store = some (event store selected) := by
  obtain ⟨skip, lower, runs⟩ := FiringSelection.selectable M A P 0 store (.run 1 store) selected grant allowed
    (.inl rfl) (List.mem_map.mpr ⟨(rule, selected), member, rfl⟩)
  exact ⟨skip, lower, fun fuel enough => by
    simp only [selectPublication, selectPublicationBy, (runs fuel enough).1, List.head?_cons]⟩

theorem follows_recorded [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    (fuel : Nat) (grant : Publication V → Bool) (choices : List Select) (capacity : Nat) (store : Store V) :
    let packet := follow (FiringCursor.compiled M A P plan) fuel grant choices (.run capacity store)
    ∃ finish, Recorded M A P store packet.effects finish ∧ AtPublished finish packet.rest := by
  rw [FiringCursor.compiled_eq]
  apply follows_recorded_from M A P fuel grant choices (.inl rfl)
  intro n inside
  obtain ⟨⟨rule, found⟩, inFirings, equal⟩ := List.mem_map.mp inside
  cases equal
  exact ⟨rule, inFirings⟩

/-- Read the source's completion test at a settled publication boundary. A search that merely
ran out of selectable firings is not enough, nor is a pending or refused command. -/
def report? {View : Type*} {Answer : Type} (packet : Packet F T V B) (read : Store V → View)
    (finished : View → Bool) (emit : View → View → List Answer) (demand : Demand) : Option (Result Answer demand) :=
  match packet.rest, packet.todo with
  | .run _ final, [] =>
    if finished (read final) then some (observe demand (packet.effects.map fun e => emit (read e.before) (read e.after)))
    else none
  | _, _ => none

omit [DecidableEq V] in
/-- A report carries evidence of its settled endpoint and of the exact observation of its effects. -/
theorem report?_exact {View : Type*} {Answer : Type} (packet : Packet F T V B) (read : Store V → View)
    (finished : View → Bool) (emit : View → View → List Answer) (demand : Demand) (answer : Result Answer demand) :
    report? packet read finished emit demand = some answer ↔
      ∃ allowance final, packet.rest = .run allowance final ∧ packet.todo = [] ∧ finished (read final) = true ∧
        observe demand (packet.effects.map fun e => emit (read e.before) (read e.after)) = answer := by
  cases endState : packet.rest <;> cases remaining : packet.todo <;> simp [report?, endState, remaining]

theorem realizes_path_ordinary {start finish : Store V} (path : ExecutionPath (system M A P) start finish)
    (reserve : Nat) : ∃ choices cap, ∀ fuel, cap ≤ fuel →
      let result := follow (FiringCursor.ordinary M A P) fuel (fun _ => true) choices (.run (reserve + path.length) start)
      result.rest = .run reserve finish ∧ result.todo = [] ∧ result.effects.map Publication.after = (nodes path).drop 1 := by
  induction path with
  | refl store =>
    refine ⟨[], 0, fun _ _ => ?_⟩
    exact ⟨rfl, rfl, rfl⟩
  | @cons before middle finish first rest ih =>
    have source : Fires M A P before middle := first.down
    obtain ⟨firing, belongs, published⟩ := (fires_iff M A P _ _).mp source
    have candidate : firing.2 ∈ (Config.run (reserve + rest.length + 1) before : Config F T V B).pending M A P :=
      List.mem_map.mpr ⟨firing, belongs, rfl⟩
    obtain ⟨skip, headBound, headRun⟩ := FiringSelection.selectable M A P (reserve + rest.length) before
      (.run (reserve + rest.length + 1) before) firing.2 (fun _ => true) rfl (.inl rfl) candidate
    obtain ⟨later, laterBound, laterRun⟩ := ih
    refine ⟨FiringSelection.commands skip ++ later, max headBound laterBound, ?_⟩
    intro fuel large
    have ⟨oneEvent, leftEnd, leftDone⟩ := headRun fuel ((Nat.le_max_left _ _).trans large)
    have middleReached := leftEnd.trans (congrArg (Config.run (reserve + rest.length)) published.symm)
    have ⟨last, done, sequence⟩ := laterRun fuel ((Nat.le_max_right _ _).trans large)
    have joined := append_after_search (FiringCursor.ordinary M A P) fuel (fun _ => true)
      (FiringSelection.commands skip) later (.run (reserve + rest.length + 1) before)
      (reserve + rest.length) middle middleReached leftDone
    dsimp only at joined
    change
      let result := follow (FiringCursor.ordinary M A P) fuel (fun _ => true)
        (FiringSelection.commands skip ++ later) (.run (reserve + rest.length + 1) before)
      result.rest = .run reserve finish ∧ result.todo = [] ∧ result.effects.map Publication.after = nodes rest
    rw [joined]
    refine ⟨last, done, ?_⟩
    change List.map Publication.after (_ ++ _) = nodes rest
    rw [oneEvent, List.map_append]
    refine (congrArg (fun tail : List (Store V) => [(event before firing.2).after] ++ tail) sequence).trans ?_
    obtain ⟨tail, snapshot, _, _⟩ := nodes_chain rest
    have eventHead : (event before firing.2).after = middle := published.symm
    let states : List (Store V) := nodes rest
    calc
      [(event before firing.2).after] ++ states.drop 1 = [middle] ++ states.drop 1 :=
        congrArg (fun head : Store V => [head] ++ states.drop 1) eventHead
      _ = middle :: tail := congrArg (fun states : List (Store V) => [middle] ++ states.drop 1) snapshot
      _ = states := snapshot.symm

theorem realizes_path [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    {start finish : Store V} (path : ExecutionPath (system M A P) start finish) (reserve : Nat) :
    ∃ choices cap, ∀ fuel, cap ≤ fuel →
      let result := follow (FiringCursor.compiled M A P plan) fuel (fun _ => true) choices (.run (reserve + path.length) start)
      result.rest = .run reserve finish ∧ result.todo = [] ∧ result.effects.map Publication.after = (nodes path).drop 1 := by
  rw [FiringCursor.compiled_eq]
  exact realizes_path_ordinary M A P path reserve

/-- A checked reading of an actual executable schedule. A port may have an injective
encoding without an executable decoder; the observations are then given by its existing
read relation on the published stores. Unconsumed requests do not certify completion. -/
def ScheduledRead [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    {View : Type*} {Answer : Type} (read : Store V → View → Prop) (done : View → Prop)
    (emit : View → View → List Answer) (start : Store V) (word : Trace Answer) : Prop :=
  ∃ capacity fuel choices remaining final views,
    let packet := follow (FiringCursor.compiled M A P plan) fuel (fun _ => true) choices (.run capacity start)
    packet.rest = .run remaining final ∧ packet.todo = [] ∧
      List.Forall₂ read (start :: packet.effects.map Publication.after) views ∧
      (∃ reached, read final reached ∧ done reached) ∧ batches emit views = word

theorem compiled_readCompleted_iff [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    {View : Type*} {Answer : Type} (read : Store V → View → Prop) (done : View → Prop)
    (emit : View → View → List Answer) (start : Store V) (word : Trace Answer) :
    readCompleted (sys := system M A P) read done emit start word ↔
      ScheduledRead M A P plan read done emit start word := by
  constructor
  · rintro ⟨final, path, views, readings, ended, traced⟩
    obtain ⟨choices, fuel, schedules⟩ := realizes_path M A P plan path 0
    have ran := schedules fuel le_rfl
    obtain ⟨tail, states, _, _⟩ := nodes_chain path
    have reads := readings
    rw [states] at reads
    refine ⟨0 + path.length, fuel, choices, 0, final, views, ran.1, ran.2.1, ?_, ended, traced⟩
    rw [ran.2.2, states]
    exact reads
  · rintro ⟨capacity, fuel, choices, remaining, final, views, settled, _, readings, ended, traced⟩
    obtain ⟨found, recorded, there⟩ := follows_recorded M A P plan fuel (fun _ => true) choices capacity start
    rw [settled] at there
    obtain rfl := AtPublished.run there
    obtain ⟨path, wordExact⟩ := recorded.path M A P
    exact ⟨_, path, views, wordExact.symm ▸ readings, ended, traced⟩

/-- A compiled report has a source execution, and each completed source execution can be
scheduled on the compiled driver. Both directions observe the ordered publication ticks,
not the number of administrative or compiled dispatches. -/
theorem compiled_reports_iff [DecidableEq F] [DecidableEq T] [DecidableEq B] (plan : SpecializedAsks M A)
    {View : Type*} {Answer : Type} (read : Store V → View) (finished : View → Bool)
    (emit : View → View → List Answer) (start : Store V) (demand : Demand) (answer : Result Answer demand) :
    reports (completed (sys := system M A P) read (fun view => finished view = true) emit start) demand answer ↔
      ∃ capacity fuel choices,
        report? (follow (FiringCursor.compiled M A P plan) fuel (fun _ => true) choices (.run capacity start))
          read finished emit demand = some answer := by
  constructor
  · rintro ⟨trace, ⟨last, path, done, calculated⟩, observed⟩
    obtain ⟨choices, fuel, schedule⟩ := realizes_path M A P plan path 0
    let capacity := 0 + path.length
    let packet := follow (FiringCursor.compiled M A P plan) fuel (fun _ => true) choices (.run capacity start)
    have runs : packet.rest = .run 0 last ∧ packet.todo = [] ∧
        packet.effects.map Publication.after = (nodes path).drop 1 := schedule fuel le_rfl
    obtain ⟨physical, record, _⟩ := follows_recorded M A P plan fuel (fun _ => true) choices capacity start
    obtain ⟨tail, represented, _, _⟩ := nodes_chain path
    have sameTail : packet.effects.map Publication.after = tail :=
      runs.2.2.trans (congrArg (fun states : List (Store V) => states.drop 1) represented)
    have whole : nodes path = start :: packet.effects.map Publication.after :=
      represented.trans (congrArg (fun states : List (Store V) => start :: states) sameTail.symm)
    have effects : packet.effects.map (fun e => emit (read e.before) (read e.after)) = trace := by
      exact (record.trace M A P read emit).symm.trans
        ((congrArg (fun states : List (Store V) => batches emit (states.map read)) whole).symm.trans calculated)
    exact ⟨capacity, fuel, choices, (report?_exact packet read finished emit demand answer).mpr
      ⟨0, last, runs.1, runs.2.1, done, by rw [effects]; exact observed⟩⟩
  · rintro ⟨capacity, fuel, choices, reportsHere⟩
    let packet := follow (FiringCursor.compiled M A P plan) fuel (fun _ => true) choices (.run capacity start)
    obtain ⟨reserve, finish, endpoint, _, done, observed⟩ :=
      (report?_exact packet read finished emit demand answer).mp reportsHere
    obtain ⟨last, record, there⟩ := follows_recorded M A P plan fuel (fun _ => true) choices capacity start
    change AtPublished last packet.rest at there
    rw [endpoint] at there
    have same : last = finish := AtPublished.run there
    obtain ⟨path, formed⟩ := record.path M A P
    refine ⟨packet.effects.map (fun e => emit (read e.before) (read e.after)), ⟨last, path, ?_, ?_⟩, observed⟩
    · exact same.symm ▸ done
    · exact (congrArg (fun states : List (Store V) => batches emit (states.map read)) formed).trans
        (record.trace M A P read emit)

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
