module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Fin.VecNotation

/-!
# A line in which sharers look together and takers look alone

Those who wait at one shared state stand in a line, each with a number; who has waited longer has the
smaller one. When its turn comes, somebody looks at the state, decides, and may take something. Those
who take nothing (**sharers**) may look at the same time; whoever takes (**a taker**) looks alone; and
nobody passes who has waited longer. Any number of workers give the turns. Do they decide as one
worker would, who gives one turn after the other?

## Model

* `Turns`: for each number, whether its turn shares, and what the turn does with the state and decides,
  as a function of the state it sees. Nothing else is said about a turn, so it stands for a rule of
  any shape.
* `Line`: the state, the numbers that are ready, and of the turns that are under way those that have
  begun, those that have looked, and those that have done what they decided.
* `Label`: a turn starts, looks, commits and finishes; numbers are told and become ready; and the state
  changes from outside, which tells some numbers in the same act.
* `First`: the admission rule. The smallest ready number may start if nobody is under way, or if it
  shares and all that are under way share.
* Any number of turns may be under way, so a run is a run of any number of workers. In a run that is
  `OneByOne` every turn is over before the next label.

## As one worker would

* `one_worker`: every run of the line has a run of one worker from the same line, with the same changes
  and turns in the same order, in which every turn decides the same, and which ends with the same state
  and the same numbers ready. The hypothesis is that changes from outside are `Calm`: none falls
  between the start of a turn and its look, and one that falls between a look and its commit could as
  well have come after the commit.
* `same_order`: so of two such runs with the same starts and changes in the same order every turn decides
  the same, however long each takes and whoever gives it.
* `decides_by_order`: as long as nothing comes from outside, every decision is determined by the line:
  number `t` decides from the state that the turns of the smaller ready numbers leave, one after the
  other. No timing and no number of workers changes it.

## Nobody starves

* `starts_smaller`: while a number is ready and has not started, only smaller numbers start.
* `starts_le`: at most one turn starts for each smaller number that was ready, and one for each time that a
  smaller number is told since. If those who come later get larger numbers, there are thus no more turns
  before that of a ready number than there were smaller ones ready, however many come
  (`starts_le_older`).
* `line_goes_on`: as long as somebody is ready or under way, some turn can go on or start.

## What each condition is for

* `Controls.sharer_passes`, `Controls.taker_passes`: if a sharer may pass a taker that waits, or a taker
  a taker, a turn decides what in the line it cannot.
* `Controls.change_before_look`: a change that falls between start and look is seen by a turn that began
  before it, although an older one that waits for it has just been told: no run of one worker does this.
* `Controls.stolen_during_turn`: if what a turn has seen is changed before it commits, so that its commit
  could not have come first, its decision is one that no run of one worker makes.
  `Controls.arrival_during_turn`: an arrival at that moment does no harm.
* `Controls.told_in_two_acts`: the same happens without any change during a turn if a change tells those
  whom it concerns one after the other and somebody starts in between.
* `Controls.place_lost`: it happens also if somebody who is told while it looks in vain stands again with
  a further number, behind those who came after it, instead of keeping its place.
* `Controls.sharers_starve_taker`: if sharers may pass, a taker can wait through any number of turns of
  sharers that came after it, where in the line it waits for one.
* `Controls.retold_starves`: if somebody who looks in vain is told again and keeps its place, whoever stands
  behind it can wait through any number of turns, even with one worker.

The admission rule is that of a fair lock for readers and writers, with the line's order in the place of
the order of arrival at the lock. Courtois, Heymans and Parnas (*Concurrent control with "readers" and
"writers"*, 1971) gave the two rules under which one side may pass the other, one with the least delay for
readers and one that writes as early as possible; under each of them the other side can starve. The proof
of `one_worker` lets each turn take effect at one moment between its beginning and its end, here at its
start, which is the idea of linearizability (Herlihy and Wing, *Linearizability: a correctness condition
for concurrent objects*, 1990).

## Scope

One state and one line. What a turn writes elsewhere, what follows from its decision, and turns that wait
for something outside while they look are not part of the model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Notification.WaitingLine

universe u v

/-- What the turn of each number does: whether it shares, and, from the state it sees, what it does to
the state and what it decides. A turn that shares does nothing to the state. -/
structure Turns (State : Type u) (Answer : Type v) where
  shares : ℕ → Prop
  turn : ℕ → State → (State → State) × Answer
  quiet : ∀ t s, shares t → (turn t s).1 = id

/-- One thing that happens at the line. A change from outside is a function on the states at which it
may happen, and tells some numbers in the same act. -/
inductive Label (State : Type u) where
  | change (may : State → Prop) (f : State → State) (told : Finset ℕ)
  | tell (told : Finset ℕ)
  | start (t : ℕ)
  | look (t : ℕ)
  | commit (t : ℕ)
  | finish (t : ℕ)

/-- The state, the numbers that are ready, the turns under way, and what was decided. -/
structure Line (State : Type u) (Answer : Type v) where
  state : State
  ready : Finset ℕ
  begun : Finset ℕ
  looked : Finset ℕ
  resting : Finset ℕ
  /-- The state that a turn saw when it looked. -/
  saw : ℕ → State
  log : List (ℕ × Answer)

variable {State : Type u} {Answer : Type v}

/-- The turns that are under way. -/
def Line.inside (l : Line State Answer) : Finset ℕ := l.begun ∪ l.looked ∪ l.resting

/-- Nobody is under way. -/
structure Line.Idle (l : Line State Answer) : Prop where
  begun : l.begun = ∅
  looked : l.looked = ∅
  resting : l.resting = ∅

/-- A line at which nothing has happened yet. -/
def Line.of (s : State) (ready : Finset ℕ) : Line State Answer := ⟨s, ready, ∅, ∅, ∅, fun _ => s, []⟩

theorem Line.of_idle (s : State) (ready : Finset ℕ) : (Line.of (Answer := Answer) s ready).Idle :=
  ⟨rfl, rfl, rfl⟩

theorem Line.Idle.inside {l : Line State Answer} (idle : l.Idle) : l.inside = ∅ := by
  simp [Line.inside, idle.begun, idle.looked, idle.resting]

namespace Turns

variable (T : Turns State Answer)

/-- What the state is after the turn `t` alone. -/
def result (t : ℕ) (s : State) : State := (T.turn t s).1 s

/-- What a label makes of the line. -/
def step (l : Line State Answer) : Label State → Line State Answer
  | .change _ f told => { l with state := f l.state, ready := l.ready ∪ told }
  | .tell told => { l with ready := l.ready ∪ told }
  | .start t => { l with ready := l.ready.erase t, begun := insert t l.begun }
  | .look t =>
      { l with
        begun := l.begun.erase t
        looked := insert t l.looked
        saw := Function.update l.saw t l.state
        log := l.log ++ [(t, (T.turn t l.state).2)] }
  | .commit t =>
      { l with
        state := (T.turn t (l.saw t)).1 l.state
        looked := l.looked.erase t
        resting := insert t l.resting }
  | .finish t => { l with resting := l.resting.erase t }

/-- The line after some labels. -/
def after (l : Line State Answer) (labels : List (Label State)) : Line State Answer :=
  labels.foldl T.step l

/-- **The admission rule**: the smallest ready number, if nobody is under way, or if it shares and all
that are under way share. -/
def First (l : Line State Answer) (t : ℕ) : Prop :=
  t ∈ l.ready ∧ (∀ r ∈ l.ready, t ≤ r) ∧ t ∉ l.inside ∧
    (l.inside = ∅ ∨ T.shares t ∧ ∀ i ∈ l.inside, T.shares i)

/-- What can happen at a line, under a rule that says who may start. -/
def Can (admits : Line State Answer → ℕ → Prop) (l : Line State Answer) : Label State → Prop
  | .change may _ _ => may l.state
  | .tell _ => True
  | .start t => admits l t
  | .look t => t ∈ l.begun
  | .commit t => t ∈ l.looked
  | .finish t => t ∈ l.resting

/-- Each label can happen where it does. -/
def Valid (admits : Line State Answer → ℕ → Prop) : Line State Answer → List (Label State) → Prop
  | _, [] => True
  | l, x :: rest => Can admits l x ∧ Valid admits (T.step l x) rest

/-- A change does not disturb the turns under way: nobody has begun without having looked, and what those
who have looked are about to do could as well be done before the change. -/
def Undisturbed (l : Line State Answer) : Label State → Prop
  | .change may f _ => l.begun = ∅ ∧ ∀ t ∈ l.looked,
      may ((T.turn t (l.saw t)).1 l.state) ∧
        (T.turn t (l.saw t)).1 (f l.state) = f ((T.turn t (l.saw t)).1 l.state)
  | _ => True

/-- No change disturbs a turn. -/
def Calm : Line State Answer → List (Label State) → Prop
  | _, [] => True
  | l, x :: rest => T.Undisturbed l x ∧ Calm (T.step l x) rest

theorem after_append (l : Line State Answer) (xs ys : List (Label State)) :
    T.after l (xs ++ ys) = T.after (T.after l xs) ys := by simp [after]

theorem valid_append {admits : Line State Answer → ℕ → Prop} {l : Line State Answer}
    {xs ys : List (Label State)} :
    T.Valid admits l (xs ++ ys) ↔ T.Valid admits l xs ∧ T.Valid admits (T.after l xs) ys := by
  induction xs generalizing l with
  | nil => simp [Valid, after]
  | cons x xs ih =>
      simp only [List.cons_append, Valid, ih, and_assoc]
      exact Iff.rfl

end Turns

/-! ## One worker -/

/-- One whole turn. -/
def alone (t : ℕ) : List (Label State) := [.start t, .look t, .commit t, .finish t]

/-- The labels of one worker: every turn is over before anything else happens. -/
inductive OneByOne : List (Label State) → Prop
  | nil : OneByOne []
  | change (may : State → Prop) (f : State → State) (told : Finset ℕ) {rest : List (Label State)} :
      OneByOne rest → OneByOne (.change may f told :: rest)
  | tell (told : Finset ℕ) {rest : List (Label State)} : OneByOne rest → OneByOne (.tell told :: rest)
  | turn (t : ℕ) {rest : List (Label State)} : OneByOne rest → OneByOne (alone t ++ rest)

/-- The turns that start, in order. -/
def starts : List (Label State) → List ℕ
  | [] => []
  | .start t :: rest => t :: starts rest
  | _ :: rest => starts rest

/-- The changes and tellings, and the starts between them: what happens to the line, without how long the
turns take. -/
def outline : List (Label State) → List (Label State)
  | [] => []
  | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => outline rest
  | x :: rest => x :: outline rest

/-- The run in which one worker gives each turn at the moment at which it starts. -/
def serial : List (Label State) → List (Label State)
  | [] => []
  | .start t :: rest => alone t ++ serial rest
  | .change may f told :: rest => .change may f told :: serial rest
  | .tell told :: rest => .tell told :: serial rest
  | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => serial rest

theorem serial_oneByOne : ∀ labels : List (Label State), OneByOne (serial labels)
  | [] => .nil
  | .start t :: rest => .turn t (serial_oneByOne rest)
  | .change may f told :: rest => .change may f told (serial_oneByOne rest)
  | .tell told :: rest => .tell told (serial_oneByOne rest)
  | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => serial_oneByOne rest

theorem outline_serial : ∀ labels : List (Label State), outline (serial labels) = outline labels
  | [] => rfl
  | .start t :: rest => by
      simp only [serial, alone, List.cons_append, List.nil_append, outline]
      rw [outline_serial rest]
  | .change may f told :: rest => by simp only [serial, outline]; rw [outline_serial rest]
  | .tell told :: rest => by simp only [serial, outline]; rw [outline_serial rest]
  | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => by
      simp only [serial, outline]; exact outline_serial rest

theorem serial_outline : ∀ labels : List (Label State), serial (outline labels) = serial labels
  | [] => rfl
  | .start t :: rest => by simp only [outline, serial]; rw [serial_outline rest]
  | .change may f told :: rest => by simp only [serial, outline]; rw [serial_outline rest]
  | .tell told :: rest => by simp only [serial, outline]; rw [serial_outline rest]
  | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => by
      simp only [serial, outline]; exact serial_outline rest

namespace Turns

variable (T : Turns State Answer)

/-- A whole turn at a line where nobody is under way. -/
theorem after_alone {m : Line State Answer} (idle : m.Idle) (t : ℕ) :
    T.after m (alone t) =
      ⟨T.result t m.state, m.ready.erase t, ∅, ∅, ∅, Function.update m.saw t m.state,
        m.log ++ [(t, (T.turn t m.state).2)]⟩ := by
  simp [after, alone, step, idle.begun, idle.looked, idle.resting, result]

theorem valid_alone {m : Line State Answer} (t : ℕ) :
    T.Valid T.First m (alone t) ↔ T.First m t := by
  simp [alone, Valid, Can, step]

/-- At an idle line the smallest ready number can start. -/
theorem first_of_idle {m : Line State Answer} (idle : m.Idle) {t : ℕ} (ready : t ∈ m.ready)
    (least : ∀ r ∈ m.ready, t ≤ r) : T.First m t :=
  ⟨ready, least, by simp [idle.inside], .inl idle.inside⟩

/-! ## The run of many and the run of one -/

/-- `m` is where one worker is who gives each turn at its start, while the line of many is at `l`: the
turns that have begun are over in `m`. -/
structure Follows (l m : Line State Answer) : Prop where
  idle : m.Idle
  ready : m.ready = l.ready
  log : (m.log : Multiset (ℕ × Answer)) =
    l.log + l.begun.val.map fun t => (t, (T.turn t l.state).2)
  shared : (∀ t ∈ l.begun ∪ l.looked, T.shares t) → m.state = l.state
  begun : ∀ t ∈ l.begun, ¬ T.shares t → m.state = (T.turn t l.state).1 l.state
  looked : ∀ t ∈ l.looked, ¬ T.shares t → m.state = (T.turn t (l.saw t)).1 l.state
  exclusive : ∀ t ∈ l.inside, ¬ T.shares t → ∀ i ∈ l.inside, i = t
  apart : ∀ t ∈ l.begun, t ∉ l.looked

theorem Follows.refl {l : Line State Answer} (idle : l.Idle) : T.Follows l l where
  idle := idle
  ready := rfl
  log := by simp [idle.begun]
  shared := fun _ => rfl
  begun := by simp [idle.begun]
  looked := by simp [idle.looked]
  exclusive := by simp [idle.inside]
  apart := by simp [idle.begun]

variable {T}

theorem Follows.start {l m : Line State Answer} (follows : T.Follows l m) {t : ℕ} (first : T.First l t) :
    T.First m t ∧ T.Follows (T.step l (.start t)) (T.after m (alone t)) := by
  obtain ⟨ready, least, outside, company⟩ := first
  have sameState : m.state = l.state := by
    refine follows.shared fun i member => ?_
    have within : i ∈ l.inside := by
      simp only [Line.inside, Finset.mem_union] at member ⊢
      exact .inl member
    rcases company with empty | ⟨-, share⟩
    · simp [empty] at within
    · exact share i within
  have notBegun : t ∉ l.begun := fun member => outside (by simp [Line.inside, member])
  refine ⟨T.first_of_idle follows.idle (follows.ready ▸ ready) (follows.ready ▸ least), ?_⟩
  rw [T.after_alone follows.idle, sameState]
  refine ⟨⟨rfl, rfl, rfl⟩, by simp [step, follows.ready], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Multiset.coe_add, follows.log]
    simp only [step, Finset.insert_val_of_notMem notBegun, Multiset.map_cons]
    rw [add_assoc]
    congr 1
    rw [Multiset.coe_singleton, add_comm, Multiset.singleton_add]
  · intro share
    have mine : T.shares t := share t (by simp [step])
    simp [step, result, T.quiet t l.state mine]
  · intro i member takes
    rcases Finset.mem_insert.mp member with rfl | member
    · rfl
    · rcases company with empty | ⟨-, share⟩
      · have within : i ∈ l.inside := by simp [Line.inside, member]
        simp [empty] at within
      · exact absurd (share i (by simp [Line.inside, member])) takes
  · intro i member takes
    have within : i ∈ l.inside := by
      have : i ∈ l.looked := member
      simp [Line.inside, this]
    rcases company with empty | ⟨-, share⟩
    · simp [empty] at within
    · exact absurd (share i within) takes
  · have inside' : (T.step l (.start t)).inside = insert t l.inside := by
      simp [Line.inside, step, Finset.insert_union]
    rw [inside']
    intro i member takes j other
    rcases company with empty | ⟨mine, share⟩
    · rw [empty] at member other
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at member other
      rw [member, other]
    · rcases Finset.mem_insert.mp member with rfl | member
      · exact absurd mine takes
      · exact absurd (share i member) takes
  · intro i member
    rcases Finset.mem_insert.mp member with rfl | member
    · exact fun also => outside (by simp [Line.inside, show i ∈ l.looked from also])
    · exact follows.apart i member

theorem Follows.look {l m : Line State Answer} (follows : T.Follows l m) {t : ℕ} (begun : t ∈ l.begun) :
    T.Follows (T.step l (.look t)) m := by
  have inside' : (T.step l (.look t)).inside = l.inside := by
    ext i
    simp only [Line.inside, step, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases same : i = t
    · subst same; simp [begun]
    · simp [same]
  refine ⟨follows.idle, follows.ready, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [follows.log]
    simp only [step]
    rw [← Multiset.coe_add, add_assoc]
    congr 1
    conv_lhs => rw [← Finset.insert_erase begun]
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase t l.begun), Multiset.map_cons,
      Multiset.coe_singleton, Multiset.singleton_add]
  · intro share
    refine follows.shared fun i member => share i ?_
    simp only [step, Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at member ⊢
    by_cases same : i = t
    · exact .inr (.inl same)
    · exact member.elim (fun member => .inl ⟨same, member⟩) fun member => .inr (.inr member)
  · exact fun i member takes => follows.begun i (Finset.mem_of_mem_erase member) takes
  · intro i member takes
    simp only [step]
    by_cases same : i = t
    · subst same
      rw [Function.update_self]
      exact follows.begun i begun takes
    · rw [Function.update_of_ne same]
      exact follows.looked i ((Finset.mem_insert.mp member).resolve_left same) takes
  · rw [inside']; exact follows.exclusive
  · intro i member
    have still := Finset.mem_erase.mp member
    exact fun also => (Finset.mem_insert.mp also).elim still.1 (follows.apart i still.2)

theorem Follows.commit {l m : Line State Answer} (follows : T.Follows l m) {t : ℕ} (looked : t ∈ l.looked) :
    T.Follows (T.step l (.commit t)) m := by
  have within : t ∈ l.inside := by simp [Line.inside, looked]
  have inside' : (T.step l (.commit t)).inside = l.inside := by
    ext i
    simp only [Line.inside, step, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases same : i = t
    · subst same; simp [looked]
    · simp [same]
  by_cases mine : T.shares t
  · have sameState : (T.step l (.commit t)).state = l.state := by simp [step, T.quiet t _ mine]
    refine ⟨follows.idle, follows.ready, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [follows.log, sameState]; rfl
    · intro share
      rw [sameState]
      refine follows.shared fun i member => ?_
      by_cases same : i = t
      · exact same ▸ mine
      · refine share i ?_
        simp only [step, Finset.mem_union, Finset.mem_erase] at member ⊢
        exact member.imp id fun member => ⟨same, member⟩
    · intro i member takes
      rw [sameState]
      exact follows.begun i member takes
    · intro i member takes
      rw [sameState]
      exact follows.looked i (Finset.mem_of_mem_erase member) takes
    · rw [inside']; exact follows.exclusive
    · exact fun i member also => follows.apart i member (Finset.mem_of_mem_erase also)
  · have only := follows.exclusive t within mine
    have nobodyBegun : l.begun = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i member => ?_
      have same := only i (by simp [Line.inside, member])
      exact follows.apart i member (same ▸ looked)
    have nobodyLooked : l.looked.erase t = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i member => ?_
      obtain ⟨other, member⟩ := Finset.mem_erase.mp member
      exact other (only i (by simp [Line.inside, member]))
    have sameState : m.state = (T.step l (.commit t)).state := follows.looked t looked mine
    refine ⟨follows.idle, follows.ready, ?_, fun _ => sameState, ?_, ?_, ?_, ?_⟩
    · rw [follows.log]
      simp [step, nobodyBegun]
    · intro i member
      have : i ∈ l.begun := member
      simp [nobodyBegun] at this
    · intro i member
      have : i ∈ l.looked.erase t := member
      simp [nobodyLooked] at this
    · rw [inside']; exact follows.exclusive
    · intro i member
      have : i ∈ l.begun := member
      simp [nobodyBegun] at this

theorem Follows.finish {l m : Line State Answer} (follows : T.Follows l m) (t : ℕ) :
    T.Follows (T.step l (.finish t)) m := by
  have fewer : (T.step l (.finish t)).inside ⊆ l.inside := by
    intro i member
    simp only [Line.inside, step, Finset.mem_union, Finset.mem_erase] at member ⊢
    exact member.imp id And.right
  exact ⟨follows.idle, follows.ready, follows.log, follows.shared, follows.begun, follows.looked,
    fun i member takes j other => follows.exclusive i (fewer member) takes j (fewer other), follows.apart⟩

theorem Follows.tell {l m : Line State Answer} (follows : T.Follows l m) (told : Finset ℕ) :
    T.Follows (T.step l (.tell told)) (T.step m (.tell told)) :=
  ⟨⟨follows.idle.begun, follows.idle.looked, follows.idle.resting⟩,
    by simp only [step, follows.ready], follows.log, follows.shared, follows.begun, follows.looked,
    follows.exclusive, follows.apart⟩

theorem Follows.change {l m : Line State Answer} (follows : T.Follows l m) {may : State → Prop}
    {f : State → State} (told : Finset ℕ) (possible : may l.state)
    (undisturbed : T.Undisturbed l (.change may f told)) :
    may m.state ∧ T.Follows (T.step l (.change may f told)) (T.step m (.change may f told)) := by
  obtain ⟨nobodyBegun, harmless⟩ := undisturbed
  have cases : m.state = l.state ∨ ∃ t ∈ l.looked, ¬ T.shares t := by
    by_cases share : ∀ t ∈ l.begun ∪ l.looked, T.shares t
    · exact .inl (follows.shared share)
    · obtain ⟨t, member, takes⟩ : ∃ t ∈ l.begun ∪ l.looked, ¬ T.shares t := by
        simpa only [not_forall, exists_prop] using share
      rw [nobodyBegun, Finset.empty_union] at member
      exact .inr ⟨t, member, takes⟩
  have possible' : may m.state := by
    rcases cases with same | ⟨t, member, takes⟩
    · exact same ▸ possible
    · rw [follows.looked t member takes]
      exact (harmless t member).1
  refine ⟨possible', ⟨follows.idle.begun, follows.idle.looked, follows.idle.resting⟩,
    by simp only [step, follows.ready], ?_, ?_, ?_, ?_, follows.exclusive, follows.apart⟩
  · change (m.log : Multiset (ℕ × Answer)) = _
    rw [follows.log]
    simp [step, nobodyBegun]
  · intro share
    simp only [step]
    rw [follows.shared share]
  · intro i member
    have : i ∈ l.begun := member
    simp [nobodyBegun] at this
  · intro i member takes
    simp only [step]
    rw [follows.looked i member takes]
    exact (harmless i member).2.symm

/-- The run of one worker who gives each turn at its start keeps up with every calm run. -/
theorem Follows.run {l m : Line State Answer} (follows : T.Follows l m) {labels : List (Label State)}
    (valid : T.Valid T.First l labels) (calm : T.Calm l labels) :
    T.Valid T.First m (serial labels) ∧ T.Follows (T.after l labels) (T.after m (serial labels)) := by
  induction labels generalizing l m with
  | nil => exact ⟨trivial, follows⟩
  | cons x rest ih =>
      obtain ⟨can, valid⟩ := valid
      obtain ⟨undisturbed, calm⟩ := calm
      cases x with
      | change may f told =>
          obtain ⟨possible, next⟩ := follows.change told can undisturbed
          obtain ⟨valid', follows'⟩ := ih next valid calm
          exact ⟨⟨possible, valid'⟩, follows'⟩
      | tell told =>
          obtain ⟨valid', follows'⟩ := ih (follows.tell told) valid calm
          exact ⟨⟨trivial, valid'⟩, follows'⟩
      | start t =>
          obtain ⟨first, next⟩ := follows.start can
          obtain ⟨valid', follows'⟩ := ih next valid calm
          refine ⟨T.valid_append.mpr ⟨(T.valid_alone t).mpr first, valid'⟩, ?_⟩
          rw [serial, T.after_append]
          exact follows'
      | look t => exact ih (follows.look can) valid calm
      | commit t => exact ih (follows.commit can) valid calm
      | finish t => exact ih (follows.finish t) valid calm

variable (T)

/-- **On any number of workers the line decides as one worker would.** From a line at which nobody is
under way, take any run in which nobody passes who has waited longer, sharers look together and takers
alone, and which no change disturbs, up to a moment at which every turn that has begun has committed.
Then one worker, who gives the same turns in the same order between the same changes, reaches the same
state with the same numbers ready, and every turn decides the same. -/
theorem one_worker {l : Line State Answer} (idle : l.Idle) {labels : List (Label State)}
    (valid : T.Valid T.First l labels) (calm : T.Calm l labels)
    (over : (T.after l labels).begun = ∅ ∧ (T.after l labels).looked = ∅) :
    ∃ one : List (Label State), OneByOne one ∧ outline one = outline labels ∧ T.Valid T.First l one ∧
      (T.after l one).state = (T.after l labels).state ∧
      (T.after l one).ready = (T.after l labels).ready ∧
      (T.after l one).log.Perm (T.after l labels).log := by
  obtain ⟨valid', follows⟩ := (Follows.refl T idle).run valid calm
  refine ⟨serial labels, serial_oneByOne labels, outline_serial labels, valid', ?_, follows.ready, ?_⟩
  · exact follows.shared fun t member => by simp [over.1, over.2] at member
  · have := follows.log
    rw [over.1] at this
    simpa using this

/-- **Only the order counts.** Two runs with the same starts and the same changes in the same order, both
undisturbed and over, end with the same state, the same numbers ready and the same decisions, however
many workers there are and however long each of them takes. -/
theorem same_order {l : Line State Answer} (idle : l.Idle) {labels labels' : List (Label State)}
    (same : outline labels = outline labels')
    (valid : T.Valid T.First l labels) (calm : T.Calm l labels)
    (over : (T.after l labels).begun = ∅ ∧ (T.after l labels).looked = ∅)
    (valid' : T.Valid T.First l labels') (calm' : T.Calm l labels')
    (over' : (T.after l labels').begun = ∅ ∧ (T.after l labels').looked = ∅) :
    (T.after l labels).state = (T.after l labels').state ∧
      (T.after l labels).ready = (T.after l labels').ready ∧
      (T.after l labels).log.Perm (T.after l labels').log := by
  have one := ((Follows.refl T idle).run valid calm).2
  have other := ((Follows.refl T idle).run valid' calm').2
  rw [← serial_outline labels', ← same, serial_outline] at other
  have log := one.log
  have log' := other.log
  rw [over.1] at log
  rw [over'.1] at log'
  refine ⟨(one.shared fun t member => by simp [over.1, over.2] at member).symm.trans
    (other.shared fun t member => by simp [over'.1, over'.2] at member), one.ready.symm.trans other.ready, ?_⟩
  refine List.Perm.trans (l₂ := (T.after l (serial labels)).log) ?_ ?_
  · exact List.Perm.symm (by simpa using log)
  · simpa using log'

/-- While a taker is under way nobody else is. -/
theorem taker_alone {l : Line State Answer} (idle : l.Idle) {labels : List (Label State)}
    (valid : T.Valid T.First l labels) (calm : T.Calm l labels) {t : ℕ}
    (inside : t ∈ (T.after l labels).inside) (takes : ¬ T.shares t) :
    ∀ i ∈ (T.after l labels).inside, i = t :=
  ((Follows.refl T idle).run valid calm).2.exclusive t inside takes

end Turns

/-! ## The line decides -/

/-- What comes from outside: the changes and the tellings. -/
def outside : List (Label State) → List (Label State)
  | [] => []
  | .change may f told :: rest => .change may f told :: outside rest
  | .tell told :: rest => .tell told :: outside rest
  | .start _ :: rest | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => outside rest

theorem outside_serial : ∀ labels : List (Label State), outside (serial labels) = outside labels
  | [] => rfl
  | .start t :: rest => by
      simp only [serial, alone, List.cons_append, List.nil_append, outside]; exact outside_serial rest
  | .change may f told :: rest => by simp only [serial, outside]; rw [outside_serial rest]
  | .tell told :: rest => by simp only [serial, outside]; rw [outside_serial rest]
  | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => by
      simp only [serial, outside]; exact outside_serial rest

namespace Turns

variable (T : Turns State Answer)

theorem calm_of_outside_nil : ∀ {l : Line State Answer} {labels : List (Label State)},
    outside labels = [] → T.Calm l labels
  | _, [], _ => trivial
  | _, .start _ :: _, quiet | _, .look _ :: _, quiet | _, .commit _ :: _, quiet
  | _, .finish _ :: _, quiet => ⟨trivial, calm_of_outside_nil quiet⟩
  | _, .change _ _ _ :: _, quiet | _, .tell _ :: _, quiet => by simp [outside] at quiet

/-- The state that the turns of the smaller ready numbers leave, one after the other. -/
def before (l : Line State Answer) (t : ℕ) : State :=
  ((l.ready.filter (· < t)).sort (· ≤ ·)).foldl (fun s r => T.result r s) l.state

theorem before_least {l : Line State Answer} {t : ℕ} (least : ∀ r ∈ l.ready, t ≤ r) :
    T.before l t = l.state := by
  have nobody : l.ready.filter (· < t) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun r member => not_lt.mpr (least r member)
  simp [before, nobody]

theorem before_next {l l' : Line State Answer} {t u : ℕ} (ready : t ∈ l.ready)
    (least : ∀ r ∈ l.ready, t ≤ r) (after : t < u) (state : l'.state = T.result t l.state)
    (rest : l'.ready = l.ready.erase t) : T.before l' u = T.before l u := by
  have split : l.ready.filter (· < u) = insert t ((l.ready.erase t).filter (· < u)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases same : r = t
    · subst same; simp [ready, after]
    · simp [same]
  have smaller : ∀ r ∈ (l.ready.erase t).filter (· < u), t ≤ r := fun r member =>
    least r (Finset.mem_of_mem_erase (Finset.mem_filter.mp member).1)
  have new : t ∉ (l.ready.erase t).filter (· < u) := by simp
  rw [before, before, state, rest, split, Finset.sort_insert (· ≤ ·) smaller new, List.foldl_cons]

theorem serial_decides {m : Line State Answer} (idle : m.Idle) {labels : List (Label State)}
    (valid : T.Valid T.First m (serial labels)) (quiet : outside labels = []) {t : ℕ} {a : Answer}
    (decided : (t, a) ∈ (T.after m (serial labels)).log) :
    (t, a) ∈ m.log ∨ t ∈ m.ready ∧ a = (T.turn t (T.before m t)).2 := by
  induction labels generalizing m with
  | nil => exact .inl decided
  | cons x rest ih =>
      cases x with
      | change may f told => simp [outside] at quiet
      | tell told => simp [outside] at quiet
      | start s =>
          rw [serial, T.valid_append, T.valid_alone] at valid
          obtain ⟨⟨ready, least, -, -⟩, valid⟩ := valid
          rw [serial, T.after_append] at decided
          have here := T.after_alone idle s
          have idle' : (T.after m (alone s)).Idle := by rw [here]; exact ⟨rfl, rfl, rfl⟩
          rcases ih idle' valid quiet decided with old | ⟨later, value⟩
          · rw [here] at old
            rcases List.mem_append.mp old with old | new
            · exact .inl old
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp new)
              exact .inr ⟨ready, by rw [T.before_least least]⟩
          · have still : t ∈ m.ready.erase s := by rw [here] at later; exact later
            obtain ⟨other, member⟩ := Finset.mem_erase.mp still
            refine .inr ⟨member, ?_⟩
            rw [value, T.before_next ready least (lt_of_le_of_ne (least t member) (Ne.symm other))
              (by rw [here]) (by rw [here])]
      | look s => exact ih idle valid quiet decided
      | commit s => exact ih idle valid quiet decided
      | finish s => exact ih idle valid quiet decided

/-- **As long as nothing comes from outside, the line determines every decision**: a turn decides from
the state that the turns of the smaller ready numbers leave, one after the other. Neither the number of
workers nor how long a turn takes has a part in it. -/
theorem decides_by_order {l : Line State Answer} (idle : l.Idle) {labels : List (Label State)}
    (valid : T.Valid T.First l labels) (quiet : outside labels = []) {t : ℕ} {a : Answer}
    (decided : (t, a) ∈ (T.after l labels).log) :
    (t, a) ∈ l.log ∨ t ∈ l.ready ∧ a = (T.turn t (T.before l t)).2 := by
  obtain ⟨valid', follows⟩ := (Follows.refl T idle).run valid (T.calm_of_outside_nil quiet)
  refine T.serial_decides idle valid' quiet ?_
  have more : ((T.after l labels).log : Multiset (ℕ × Answer)) ≤
      ((T.after l (serial labels)).log : Multiset (ℕ × Answer)) := by
    rw [follows.log]
    exact Multiset.le_add_right _ _
  exact Multiset.mem_coe.mp (Multiset.mem_of_le more (Multiset.mem_coe.mpr decided))

/-! ## Nobody starves -/

/-- **While a number is ready and has not started, only smaller ones start.** -/
theorem starts_smaller {l : Line State Answer} {labels : List (Label State)}
    (valid : T.Valid T.First l labels) {t : ℕ} (ready : t ∈ l.ready) (waits : t ∉ starts labels) :
    ∀ s ∈ starts labels, s < t := by
  induction labels generalizing l with
  | nil => simp [starts]
  | cons x rest ih =>
      obtain ⟨can, valid⟩ := valid
      cases x with
      | start s =>
          simp only [starts, List.mem_cons, not_or] at waits ⊢
          have still : t ∈ (T.step l (.start s)).ready := Finset.mem_erase.mpr ⟨waits.1, ready⟩
          rintro u (rfl | later)
          · exact lt_of_le_of_ne (can.2.1 t ready) (Ne.symm waits.1)
          · exact ih valid still waits.2 u later
      | change may f told => exact ih valid (Finset.mem_union_left _ ready) waits
      | tell told => exact ih valid (Finset.mem_union_left _ ready) waits
      | look s => exact ih valid ready waits
      | commit s => exact ih valid ready waits
      | finish s => exact ih valid ready waits

/-- How often a number smaller than `t` is told. -/
def toldBefore (t : ℕ) : List (Label State) → ℕ
  | [] => 0
  | .change _ _ told :: rest | .tell told :: rest =>
      (told.filter (· < t)).card + toldBefore t rest
  | .start _ :: rest | .look _ :: rest | .commit _ :: rest | .finish _ :: rest => toldBefore t rest

/-- **How long a ready number waits**: at most for one turn of each smaller number that was ready, and
one for each time that a smaller number is told since. -/
theorem starts_le {l : Line State Answer} {labels : List (Label State)}
    (valid : T.Valid T.First l labels) {t : ℕ} (ready : t ∈ l.ready) (waits : t ∉ starts labels) :
    (starts labels).length ≤ (l.ready.filter (· < t)).card + toldBefore t labels := by
  induction labels generalizing l with
  | nil => simp [starts]
  | cons x rest ih =>
      have smaller := T.starts_smaller valid ready waits
      obtain ⟨can, valid⟩ := valid
      have grows : ∀ told : Finset ℕ, ((l.ready ∪ told).filter (· < t)).card ≤
          (l.ready.filter (· < t)).card + (told.filter (· < t)).card := fun told => by
        rw [Finset.filter_union]; exact Finset.card_union_le _ _
      cases x with
      | start s =>
          have less : s < t := smaller s (by simp [starts])
          simp only [starts, List.mem_cons, not_or] at waits
          have still : t ∈ (T.step l (.start s)).ready := Finset.mem_erase.mpr ⟨waits.1, ready⟩
          have bound := ih valid still waits.2
          have one : ((l.ready.erase s).filter (· < t)).card + 1 = (l.ready.filter (· < t)).card := by
            rw [Finset.filter_erase]
            exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨can.1, less⟩)
          simp only [step, starts, toldBefore, List.length_cons] at bound ⊢
          omega
      | change may f told =>
          have bound := ih valid (Finset.mem_union_left _ ready) waits
          have := grows told
          simp only [step, starts, toldBefore] at bound ⊢
          omega
      | tell told =>
          have bound := ih valid (Finset.mem_union_left _ ready) waits
          have := grows told
          simp only [step, starts, toldBefore] at bound ⊢
          omega
      | look s => exact ih (l := T.step l (.look s)) valid ready waits
      | commit s => exact ih (l := T.step l (.commit s)) valid ready waits
      | finish s => exact ih (l := T.step l (.finish s)) valid ready waits

/-- **Nobody starves.** If whoever is told while `t` waits has a larger number, then at most as many turns
start before that of `t` as there were smaller ready numbers, however many come. -/
theorem starts_le_older {l : Line State Answer} {labels : List (Label State)}
    (valid : T.Valid T.First l labels) {t : ℕ} (ready : t ∈ l.ready) (waits : t ∉ starts labels)
    (younger : toldBefore t labels = 0) :
    (starts labels).length ≤ (l.ready.filter (· < t)).card := by
  simpa [younger] using T.starts_le valid ready waits

/-- **The line goes on**: as long as somebody is ready or under way, some turn can go on or start, and
nothing from outside is needed for it. -/
theorem line_goes_on {l : Line State Answer} (some : l.ready.Nonempty ∨ l.inside.Nonempty) :
    ∃ x, Can T.First l x ∧ outside [x] = [] := by
  rcases l.inside.eq_empty_or_nonempty with nobody | ⟨t, member⟩
  · have ready : l.ready.Nonempty := some.resolve_right fun inside => by simp [nobody] at inside
    exact ⟨.start (l.ready.min' ready), ⟨l.ready.min'_mem ready, fun r member => l.ready.min'_le r member,
      by simp [nobody], .inl nobody⟩, rfl⟩
  · simp only [Line.inside, Finset.mem_union] at member
    rcases member with (begun | looked) | resting
    · exact ⟨.look t, begun, rfl⟩
    · exact ⟨.commit t, looked, rfl⟩
    · exact ⟨.finish t, resting, rfl⟩

end Turns

/-! ## Controls -/

namespace Controls

open Turns

/-- One atom, there or not. A turn that shares reads it and any other takes it; both say whether it was
there. -/
def atom (shares : ℕ → Prop) [DecidablePred shares] : Turns Bool Bool where
  shares := shares
  turn t s := (if shares t then id else fun _ => false, s)
  quiet t s share := by simp [share]

/-- The atom arrives and tells `told`. -/
def arrival (told : Finset ℕ) : Label Bool := .change (fun _ => True) (fun _ => true) told

/-- Two sharers look at the same time, the second before the first. -/
theorem sharers_overlap :
    (atom fun t => t < 2).Valid (atom fun t => t < 2).First (Line.of true {0, 1})
      [.start 0, .start 1, .look 1, .look 0] := by
  simp [Valid, Can, First, step, Line.of, Line.inside, atom]

/-- An admission rule under which a sharer may join sharers although a smaller number waits. -/
def Passing (T : Turns State Answer) (l : Line State Answer) (t : ℕ) : Prop :=
  T.First l t ∨
    t ∈ l.ready ∧ t ∉ l.inside ∧ T.shares t ∧ l.inside.Nonempty ∧ ∀ i ∈ l.inside, T.shares i

/-- An admission rule under which anybody may start when nobody is under way. -/
def Anyone (l : Line State Answer) (t : ℕ) : Prop := t ∈ l.ready ∧ l.inside = ∅

/-- **A sharer that passes a waiting taker** finds the atom, which in the line it cannot: by its turn the
taker has taken it. -/
theorem sharer_passes :
    let T := atom fun t => t ≠ 1
    let l : Line Bool Bool := .of true {0, 1, 2}
    (∃ labels, T.Valid (Passing T) l labels ∧ outside labels = [] ∧
        (2, true) ∈ (T.after l labels).log) ∧
      ∀ labels, T.Valid T.First l labels → outside labels = [] → (2, true) ∉ (T.after l labels).log := by
  intro T l
  constructor
  · refine ⟨[.start 0, .start 2, .look 2], ⟨.inl ?_, .inr ?_, ?_, trivial⟩, rfl, ?_⟩
    · simp [First, l, Line.of, Line.inside]
    · simp [step, l, T, atom, Line.of, Line.inside]
    · simp [Can, step, l, Line.of]
    · simp [after, step, l, T, atom, Line.of]
  · intro labels valid quiet decided
    have sorted : (({0, 1, 2} : Finset ℕ).filter (· < 2)) = insert 0 {1} := by decide
    have seen : T.before l 2 = false := by
      rw [before, show l.ready = {0, 1, 2} from rfl, sorted,
        Finset.sort_insert (· ≤ ·) (by simp) (by simp), Finset.sort_singleton]
      rfl
    rcases T.decides_by_order (Line.of_idle _ _) valid quiet decided with old | ⟨-, value⟩
    · simp [Line.of] at old
    · rw [seen] at value
      exact absurd value (by decide)

/-- **A taker that passes an older one** gets the atom, which in the line it cannot. -/
theorem taker_passes :
    let T := atom fun _ => False
    let l : Line Bool Bool := .of true {0, 1}
    (∃ labels, T.Valid Anyone l labels ∧ outside labels = [] ∧ (1, true) ∈ (T.after l labels).log) ∧
      ∀ labels, T.Valid T.First l labels → outside labels = [] → (1, true) ∉ (T.after l labels).log := by
  intro T l
  constructor
  · refine ⟨[.start 1, .look 1], ⟨?_, ?_, trivial⟩, rfl, ?_⟩
    · simp [Can, Anyone, l, Line.of, Line.inside]
    · simp [Can, step, l, Line.of]
    · simp [after, step, l, T, atom, Line.of]
  · intro labels valid quiet decided
    have sorted : (({0, 1} : Finset ℕ).filter (· < 1)) = {0} := by decide
    have seen : T.before l 1 = false := by
      rw [before, show l.ready = {0, 1} from rfl, sorted, Finset.sort_singleton]
      rfl
    rcases T.decides_by_order (Line.of_idle _ _) valid quiet decided with old | ⟨-, value⟩
    · simp [Line.of] at old
    · rw [seen] at value
      exact absurd value (by decide)

/-- One worker and one atom for which all are takers: if number `0` is ready whenever the atom is there and
is told of each arrival, nobody else ever takes it. -/
theorem oldest_takes {m : Line Bool Bool} (idle : m.Idle) (there : m.state = true → 0 ∈ m.ready)
    {one : List (Label Bool)} (single : OneByOne one)
    (valid : (atom fun _ => False).Valid (atom fun _ => False).First m one)
    (told : ∀ x ∈ outside one, ∃ who, x = arrival who ∧ 0 ∈ who) {t : ℕ} (other : t ≠ 0)
    (took : (t, true) ∈ ((atom fun _ => False).after m one).log) : (t, true) ∈ m.log := by
  induction single generalizing m with
  | nil => exact took
  | @change may f who rest _ ih =>
      obtain ⟨who', same, zero⟩ := told (.change may f who) (by simp [outside])
      unfold arrival at same
      injection same with sameMay sameFun sameWho
      subst sameMay sameFun sameWho
      exact ih (m := (atom fun _ => False).step m (arrival who)) ⟨idle.begun, idle.looked, idle.resting⟩
        (fun _ => Finset.mem_union_right _ zero) valid.2
        (fun x member => told x (by simp [outside, member])) took
  | @tell who rest _ ih =>
      obtain ⟨who', same, -⟩ := told (.tell who) (by simp [outside])
      unfold arrival at same
      cases same
  | @turn u rest _ ih =>
      obtain ⟨first, valid⟩ := (valid_append _).mp valid
      obtain ⟨-, least, -, -⟩ := (valid_alone _ u).mp first
      rw [after_append] at took
      have here := after_alone (atom fun _ => False) idle u
      rw [here] at took valid
      have before := ih (m := _) ⟨rfl, rfl, rfl⟩ (by simp [result, atom]) valid
        (fun x member => told x (by simpa [alone, outside] using member)) took
      rcases List.mem_append.mp before with old | new
      · exact old
      · obtain ⟨rfl, value⟩ := Prod.mk.inj (List.mem_singleton.mp new)
        have zero := least 0 (there value.symm)
        exact absurd (Nat.le_zero.mp zero) other

/-- **A change between a start and its look.** Number `1` starts, the atom arrives and tells `0`, which has
waited longer, and `1` looks and takes it. No run of one worker with the same arrival does this. -/
theorem change_before_look :
    let T := atom fun _ => False
    let l : Line Bool Bool := .of false {1}
    (∃ labels, T.Valid T.First l labels ∧ outside labels = [arrival {0}] ∧
        (1, true) ∈ (T.after l labels).log) ∧
      ∀ one, OneByOne one → outside one = [arrival {0}] → T.Valid T.First l one →
        (1, true) ∉ (T.after l one).log := by
  intro T l
  constructor
  · refine ⟨[.start 1, arrival {0}, .look 1], ⟨?_, trivial, ?_, trivial⟩, rfl, ?_⟩
    · simp [Can, First, l, Line.of, Line.inside]
    · simp [Can, step, l, Line.of, arrival]
    · simp [after, step, l, T, atom, Line.of, arrival]
  · intro one single came valid took
    have none := oldest_takes (Line.of_idle _ _) (by simp [Line.of]) single valid
      (fun x member => ⟨{0}, List.mem_singleton.mp (came ▸ member), by decide⟩) (by decide) took
    simp [Line.of] at none

/-- **A change that tells one after the other.** The atom arrives and tells `1`, which starts and takes it
before `0` is told. When the arrival tells both in one act, no run of one worker does this. -/
theorem told_in_two_acts :
    let T := atom fun _ => False
    let l : Line Bool Bool := .of false ∅
    (∃ labels, T.Valid T.First l labels ∧ T.Calm l labels ∧ outside labels = [arrival {1}, .tell {0}] ∧
        (1, true) ∈ (T.after l labels).log) ∧
      ∀ one, OneByOne one → outside one = [arrival {0, 1}] → T.Valid T.First l one →
        (1, true) ∉ (T.after l one).log := by
  intro T l
  constructor
  · refine ⟨[arrival {1}, .start 1, .look 1, .commit 1, .finish 1, .tell {0}],
      ⟨trivial, ?_, ?_, ?_, ?_, trivial, trivial⟩,
      ⟨⟨rfl, by simp [l, Line.of]⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩, rfl, ?_⟩
    · simp [Can, First, step, l, Line.of, Line.inside, arrival]
    · simp [Can, step]
    · simp [Can, step]
    · simp [Can, step]
    · simp [after, step, l, T, atom, Line.of, arrival]
  · intro one single came valid took
    have none := oldest_takes (Line.of_idle _ _) (by simp [Line.of]) single valid
      (fun x member => ⟨{0, 1}, List.mem_singleton.mp (came ▸ member), by decide⟩) (by decide) took
    simp [Line.of] at none

/-- Two atoms, each there or not. Number `1` takes the first. Every other number takes both, and only if
both are there. Each says whether it took something. -/
def pair : Turns (Bool × Bool) Bool where
  shares _ := False
  turn t s :=
    if t = 1 then (fun s => (false, s.2), s.1)
    else if s.1 = true ∧ s.2 = true then (fun _ => (false, false), true)
    else (id, false)
  quiet _ _ impossible := impossible.elim

/-- The first of the two atoms arrives and tells `told`. -/
def firstArrives (told : Finset ℕ) : Label (Bool × Bool) :=
  .change (fun _ => True) (fun s => (true, s.2)) told

/-- One worker, and one arrival of the first atom, which tells number `0`: number `1` never takes it. -/
theorem kept_place {m : Line (Bool × Bool) Bool} (idle : m.Idle) {one : List (Label (Bool × Bool))}
    (single : OneByOne one) (valid : pair.Valid pair.First m one)
    (due : (outside one = [] ∧ (m.state.1 = true → m.state.2 = true ∧ 0 ∈ m.ready)) ∨
      (outside one = [firstArrives {0, 1}] ∧ m.state = (false, true)))
    (took : (1, true) ∈ (pair.after m one).log) : (1, true) ∈ m.log := by
  induction single generalizing m with
  | nil => exact took
  | @change may f who rest _ ih =>
      rcases due with ⟨came, -⟩ | ⟨came, state⟩
      · simp [outside] at came
      · obtain ⟨same, over⟩ := List.cons.inj came
        unfold firstArrives at same
        injection same with sameMay sameFun sameWho
        subst sameMay sameFun sameWho
        exact ih (m := pair.step m (firstArrives {0, 1})) ⟨idle.begun, idle.looked, idle.resting⟩
          valid.2 (.inl ⟨over, fun _ => ⟨by simp [firstArrives, step, state], by simp [firstArrives, step]⟩⟩)
          took
  | @tell who rest _ ih =>
      rcases due with ⟨came, -⟩ | ⟨came, -⟩
      · simp [outside] at came
      · simp [outside, firstArrives] at came
  | @turn u rest _ ih =>
      obtain ⟨start, valid⟩ := (valid_append _).mp valid
      obtain ⟨-, least, -, -⟩ := (valid_alone _ u).mp start
      rw [after_append, after_alone pair idle u] at took
      rw [after_alone pair idle u] at valid
      rw [show outside (alone u ++ rest) = outside rest by simp [alone, outside]] at due
      have before := ih (m := _) ⟨rfl, rfl, rfl⟩ valid ?_ took
      · rcases List.mem_append.mp before with old | new
        · exact old
        · obtain ⟨rfl, value⟩ := Prod.mk.inj (List.mem_singleton.mp new)
          have there : m.state.1 = true := value.symm
          rcases due with ⟨-, keeps⟩ | ⟨-, state⟩
          · exact absurd (least 0 (keeps there).2) (by decide)
          · rw [state] at there
            exact Bool.noConfusion there
      · rcases due with ⟨over, keeps⟩ | ⟨comes, state⟩
        · refine .inl ⟨over, fun there => ?_⟩
          simp only [result, pair] at there
          split_ifs at there with one both
          exact absurd ⟨there, (keeps there).1⟩ both
        · refine .inr ⟨comes, ?_⟩
          simp only [result, pair, state]
          split_ifs with one both
          · rfl
          · exact both.1.elim
          · rfl

/-- **A place that is lost by being told while looking.** Number `0` needs both atoms and looks when only
the second is there. Meanwhile the first arrives and tells it. If it then stands with the further number
`2`, it stands behind `1`, which has waited less long and takes the atom. If it keeps its number, no run of
one worker does this. -/
theorem place_lost :
    let l : Line (Bool × Bool) Bool := .of (false, true) {0}
    pair.turn 2 = pair.turn 0 ∧
      (∃ labels, pair.Valid pair.First l labels ∧ pair.Calm l labels ∧
        outside labels = [firstArrives {1, 2}] ∧ (1, true) ∈ (pair.after l labels).log) ∧
      ∀ one, OneByOne one → outside one = [firstArrives {0, 1}] → pair.Valid pair.First l one →
        (1, true) ∉ (pair.after l one).log := by
  intro l
  refine ⟨rfl, ?_, fun one single came valid took => ?_⟩
  · refine ⟨[.start 0, .look 0, firstArrives {1, 2}, .commit 0, .finish 0, .start 1, .look 1],
      ⟨?_, ?_, trivial, ?_, ?_, ?_, ?_, trivial⟩,
      ⟨trivial, trivial, ⟨?_, ?_⟩, trivial, trivial, trivial, trivial, trivial⟩, rfl, ?_⟩
    · simp [Can, First, l, Line.of, Line.inside]
    · simp [Can, step]
    · simp [Can, step, firstArrives]
    · simp [Can, step]
    · refine ⟨by simp [step, firstArrives, l, Line.of], fun r ready => ?_, ?_, .inl ?_⟩
      · simp only [step, firstArrives, l, Line.of, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton, Finset.mem_insert] at ready
        omega
      · simp [step, firstArrives, l, Line.of, Line.inside]
      · simp [step, firstArrives, l, Line.of, Line.inside]
    · simp [Can, step]
    · simp [step, l, Line.of]
    · simp [step, l, Line.of, pair]
    · simp [after, step, l, pair, Line.of, firstArrives]
  · have none := kept_place (Line.of_idle _ _) single valid (.inr ⟨came, rfl⟩) took
    simp [Line.of] at none

/-- Number `0` has its turn and is told again, `n` times. -/
def again : ℕ → List (Label Bool)
  | 0 => []
  | n + 1 => alone 0 ++ .tell {0} :: again n

/-- **Told again with its old number**, somebody who looks in vain can keep whoever stands behind it
waiting through any number of turns, even with one worker. -/
theorem retold_starves (n : ℕ) :
    ∃ labels : List (Label Bool), OneByOne labels ∧
      (atom fun _ => False).Valid (atom fun _ => False).First (.of false {0, 1}) labels ∧
      1 ∉ starts labels ∧ (starts labels).length = n := by
  have single : ∀ n, OneByOne (again n) := by
    intro n
    induction n with
    | zero => exact .nil
    | succ n ih => exact .turn 0 (.tell {0} ih)
  have goes : ∀ n (m : Line Bool Bool), m.Idle → m.ready = {0, 1} →
      (atom fun _ => False).Valid (atom fun _ => False).First m (again n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ih =>
        intro m idle ready
        rw [again, valid_append, valid_alone, after_alone _ idle]
        refine ⟨first_of_idle _ idle (by simp [ready]) (by simp [ready]), trivial, ?_⟩
        refine ih _ ⟨rfl, rfl, rfl⟩ ?_
        simp only [step, ready]
        decide
  have turns : ∀ n, 1 ∉ starts (again n) ∧ (starts (again n)).length = n := by
    intro n
    induction n with
    | zero => exact ⟨List.not_mem_nil, rfl⟩
    | succ n ih => simpa [again, alone, starts] using ih
  exact ⟨again n, single n, goes n _ (Line.of_idle _ _) rfl, turns n⟩

/-- One sharer after the other joins the one before it, which then ends its turn. -/
def relay (p : ℕ) : ℕ → List (Label Bool)
  | 0 => []
  | n + 1 => [.tell {p + 2}, .start (p + 2), .look p, .commit p, .finish p] ++ relay (p + 2) n

/-- **If sharers may pass**, a taker can wait through any number of turns of sharers that came after it. In
the line it would have its turn after that of number `0`. -/
theorem sharers_starve_taker (n : ℕ) :
    ∃ labels : List (Label Bool),
      (atom fun t => t ≠ 1).Valid (Passing (atom fun t => t ≠ 1)) (.of true {0, 1}) labels ∧
      1 ∉ starts labels ∧ toldBefore 1 labels = 0 ∧ (starts labels).length = n + 1 := by
  have goes : ∀ n p (m : Line Bool Bool), p ≠ 1 → m.begun = {p} → m.looked = ∅ → m.resting = ∅ →
      m.ready = {1} → (atom fun t => t ≠ 1).Valid (Passing (atom fun t => t ≠ 1)) m (relay p n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ => trivial
    | succ n ih =>
        intro p m shares begun looked resting ready
        refine ⟨trivial, .inr ?_, ?_, ?_, ?_, ih (p + 2) _ (by omega) ?_ ?_ ?_ ?_⟩
        · simp [step, Line.inside, begun, looked, resting, atom, shares]
        · simp [Can, step, begun]
        · simp [Can, step]
        · simp [Can, step]
        · simp only [step, begun]
          ext i
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          omega
        · simp [step, looked]
        · simp [step, resting]
        · simp only [step, ready]
          ext i
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          omega
  have turns : ∀ n p, 1 ∉ starts (relay p n) ∧ toldBefore 1 (relay p n) = 0 ∧
      (starts (relay p n)).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨List.not_mem_nil, rfl, rfl⟩
    | succ n ih =>
        intro p
        obtain ⟨waits, younger, length⟩ := ih (p + 2)
        refine ⟨?_, ?_, ?_⟩
        · simp only [relay, List.cons_append, List.nil_append, starts, List.mem_cons, not_or]
          exact ⟨by omega, waits⟩
        · simp only [relay, List.cons_append, List.nil_append, toldBefore, younger, Nat.add_zero,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_singleton]
          omega
        · simp [relay, starts, length]
  refine ⟨.start 0 :: relay 0 n, ⟨.inl ?_, goes n 0 _ (by decide) ?_ rfl rfl ?_⟩, ?_, ?_, ?_⟩
  · simp [First, Line.of, Line.inside]
  · simp [step, Line.of]
  · simp only [step, Line.of]
    decide
  · simpa [starts] using (turns n 0).1
  · simpa [toldBefore] using (turns n 0).2.1
  · simpa [starts] using (turns n 0).2.2

/-- Atoms of one kind, counted. Everybody takes one if there is one. -/
def counter : Turns ℕ Bool where
  shares _ := False
  turn _ n := if 0 < n then (fun m => m - 1, true) else (id, false)
  quiet _ _ impossible := impossible.elim

/-- An arrival between a look and its commit disturbs nobody: the atom taken was there before. -/
theorem arrival_during_turn :
    counter.Calm (.of 1 {0}) [.start 0, .look 0, .change (fun _ => True) (· + 1) ∅, .commit 0] := by
  simp [Calm, Undisturbed, step, counter, Line.of]

/-- Somebody outside takes an atom. -/
def steal : Label ℕ := .change (0 < ·) (· - 1) ∅

/-- One worker, no atom: nobody can take one from outside. -/
theorem nothing_to_steal {m : Line ℕ Bool} (idle : m.Idle) (empty : m.state = 0)
    {one : List (Label ℕ)} (single : OneByOne one) (comes : outside one = [steal]) :
    ¬ counter.Valid counter.First m one := by
  induction single generalizing m with
  | nil => simp [outside] at comes
  | @change may f who rest _ ih =>
      obtain ⟨same, -⟩ := List.cons.inj comes
      unfold steal at same
      injection same with sameMay
      subst sameMay
      intro valid
      have some : 0 < m.state := valid.1
      omega
  | @tell who rest _ ih => simp [outside, steal] at comes
  | @turn u rest _ ih =>
      rw [valid_append, after_alone counter idle u]
      rw [show outside (alone u ++ rest) = outside rest by simp [alone, outside]] at comes
      exact fun valid => ih ⟨rfl, rfl, rfl⟩ (by simp [result, counter, empty]) comes valid.2

/-- One worker, one atom, and somebody outside who takes it: then nobody in the line does. -/
theorem stolen_or_taken {m : Line ℕ Bool} (idle : m.Idle) {one : List (Label ℕ)}
    (single : OneByOne one) (valid : counter.Valid counter.First m one)
    (due : (outside one = [] ∧ m.state = 0) ∨ (outside one = [steal] ∧ m.state ≤ 1)) {t : ℕ}
    (took : (t, true) ∈ (counter.after m one).log) : (t, true) ∈ m.log := by
  induction single generalizing m with
  | nil => exact took
  | @change may f who rest _ ih =>
      rcases due with ⟨comes, -⟩ | ⟨comes, few⟩
      · simp [outside] at comes
      · obtain ⟨same, over⟩ := List.cons.inj comes
        unfold steal at same
        injection same with sameMay sameFun sameWho
        subst sameMay sameFun sameWho
        exact ih (m := counter.step m steal) ⟨idle.begun, idle.looked, idle.resting⟩ valid.2
          (.inl ⟨over, by simp only [step, steal]; omega⟩) took
  | @tell who rest _ ih =>
      rcases due with ⟨comes, -⟩ | ⟨comes, -⟩
      · simp [outside] at comes
      · simp [outside, steal] at comes
  | @turn u rest single ih =>
      obtain ⟨-, valid⟩ := (valid_append _).mp valid
      rw [after_append, after_alone counter idle u] at took
      rw [after_alone counter idle u] at valid
      rw [show outside (alone u ++ rest) = outside rest by simp [alone, outside]] at due
      have empty : m.state = 0 := by
        rcases due with ⟨-, empty⟩ | ⟨comes, few⟩
        · exact empty
        · by_contra some
          have one : m.state = 1 := by omega
          exact nothing_to_steal ⟨rfl, rfl, rfl⟩ (by simp [result, counter, one]) single comes valid
      have before := ih (m := _) ⟨rfl, rfl, rfl⟩ valid
        (due.imp (fun left => ⟨left.1, by simp [result, counter, empty]⟩)
          fun right => ⟨right.1, by simp [result, counter, empty]⟩) took
      rcases List.mem_append.mp before with old | new
      · exact old
      · obtain ⟨-, value⟩ := Prod.mk.inj (List.mem_singleton.mp new)
        simp [counter, empty] at value

/-- **A change between a look and its commit that cannot be moved behind the commit.** A turn has seen the
only atom, somebody outside takes it, and the turn decides that it has it. No run of one worker with the
same change does this. A turn must therefore keep the state until it commits, or look again. -/
theorem stolen_during_turn :
    let l : Line ℕ Bool := .of 1 {0}
    (∃ labels, counter.Valid counter.First l labels ∧ outside labels = [steal] ∧
        (0, true) ∈ (counter.after l labels).log) ∧
      ∀ one, OneByOne one → outside one = [steal] → counter.Valid counter.First l one →
        (0, true) ∉ (counter.after l one).log := by
  intro l
  constructor
  · refine ⟨[.start 0, .look 0, steal, .commit 0], ⟨?_, ?_, ?_, ?_, trivial⟩, rfl, ?_⟩
    · simp [Can, First, l, Line.of, Line.inside]
    · simp [Can, step]
    · simp [Can, step, steal, l, Line.of]
    · simp [Can, step, steal]
    · simp [after, step, steal, l, counter, Line.of]
  · intro one single comes valid took
    have none := stolen_or_taken (Line.of_idle _ _) single valid (.inr ⟨comes, le_rfl⟩) took
    simp [Line.of] at none

end Controls

end Mettapedia.GSLT.Coordination.Notification.WaitingLine
