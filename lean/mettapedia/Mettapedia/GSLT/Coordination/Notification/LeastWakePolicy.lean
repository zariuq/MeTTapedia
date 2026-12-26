module

public import Mettapedia.GSLT.Core.NonFactorization
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The least a notifier must do, and the least it must know

Parties wait until a shared state lets them proceed. They sleep, and whoever changes the state has
to tell them; a party that could proceed and is not told sleeps on: a lost wake-up. How few
messages keep every wake-up, and what must be remembered of a party to send exactly those?

## Model

* `WaitSystem`: states, the events that can happen at them, and for each waiter the states at which
  it can proceed. A state **occurs** when some run of events reaches it (`Occurs`).
* A **wake policy** says which waiters an event tells. It may look at the state at which the event
  happens, at a part of it (a `view`), or at nothing but the event.
* A run (`Step`): events happen, waiters who cannot proceed lie down, and waiters get up when they
  are told, or for no reason. A policy has **no lost wake-up** (`NoLostWakeup`) when in no run
  somebody sleeps who could proceed. A waiter who is told looks again for itself: a notification is
  a hint and not a promise, as in the monitors of Lampson and Redell (*Experience with processes and
  monitors in Mesa*, Communications of the ACM 23(2), 1980).

## What a notifier must do

* `noLostWakeup_iff`: a policy loses no wake-up exactly when it tells a waiter of every event that
  takes it, at some state that occurs, from "cannot proceed" to "can proceed".
* `needed_isLeast`: hence there is a least policy among those that see a given view of the state, and
  it is this one: tell waiter `r` of event `e` when, at some occurring state with this view, `e` lets
  `r` proceed. Two cases have names: `enables_isLeast` for a notifier that sees only the event, and
  `enablesAt_isLeast` for one that sees the whole state.
* `needed_of_finer`: whoever sees more has to tell no more.

## What a notifier must know

A notifier keeps a note of each waiter and decides from the note and the event. The note is **exact**
(`Exact`) when no wake-up is lost and nobody is told of an event that never lets them proceed.

* `Exact.same_concerns`: waiters with the same exact note are concerned by the same events.
* `concerns_exact`: remembering exactly those events is enough.
* `exists_exact_iff`: a note can be used exactly if and only if it determines them, so the set of
  events that concern a waiter is the least sufficient note (`Exact.recovers`, `Exact.card_le`). The
  argument is that of Myhill and Nerode: what is kept must separate what has different futures, and
  need separate nothing else.
* `question_exact`: when a waiter is a record of which only one part, its question, decides whether it
  can proceed, then the question alone is an exact note. What the waiter will do, who owns it and
  what executes it may be forgotten.

## The price of a coarser note

* `ofClass_isLeast`: from any note, the least policy without lost wake-up tells everybody whose note
  is also the note of somebody concerned.
* `card_told`: it tells the concerned, and in vain exactly those who share a note with somebody
  concerned and are not concerned themselves.
* `never_in_vain_iff`: it tells nobody in vain exactly when the note is sufficient.

## Scope

An event changes the state and tells its waiters in one step, and looking and lying down are one
step. Whether a waiter who has been told also gets to proceed is another question: somebody else may
have been faster.

Mathlib only, besides the general criterion for recovering a value from an observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Notification

open Mettapedia.GSLT.Core.NonFactorization

universe u v w x y

/-- A state that changes by events, and parties that wait for it. -/
structure WaitSystem (State : Type u) (Event : Type v) (Waiter : Type w) where
  /-- Where a run may begin. -/
  start : Set State
  /-- Which events can happen at a state. -/
  can : State → Event → Prop
  /-- What an event makes of a state. -/
  after : State → Event → State
  /-- Whether a waiter can proceed at a state. -/
  enabled : Waiter → State → Prop

/-- The state, and who sleeps. -/
structure Hall (State : Type u) (Waiter : Type w) where
  state : State
  asleep : Set Waiter

namespace WaitSystem

variable {State : Type u} {Event : Type v} {Waiter : Type w} (W : WaitSystem State Event Waiter)

/-- The states that some run of events reaches. -/
inductive Occurs : State → Prop
  | start {s : State} : s ∈ W.start → Occurs s
  | after {s : State} {e : Event} : Occurs s → W.can s e → Occurs (W.after s e)

/-- One step under a wake policy: an event happens and those it tells get up; a waiter who cannot
proceed lies down; or somebody gets up unasked. -/
inductive Step (tells : State → Waiter → Event → Prop) :
    Hall State Waiter → Hall State Waiter → Prop
  | happen {s : State} {A : Set Waiter} (e : Event) : W.can s e →
      Step tells ⟨s, A⟩ ⟨W.after s e, {r ∈ A | ¬ tells s r e}⟩
  | rest {s : State} {A : Set Waiter} (r : Waiter) : ¬ W.enabled r s →
      Step tells ⟨s, A⟩ ⟨s, insert r A⟩
  | rise {s : State} {A : Set Waiter} (r : Waiter) : Step tells ⟨s, A⟩ ⟨s, A \ {r}⟩

/-- What a run under a policy reaches, from a start at which everybody is up. -/
def Reached (tells : State → Waiter → Event → Prop) (h : Hall State Waiter) : Prop :=
  ∃ s ∈ W.start, Relation.ReflTransGen (W.Step tells) ⟨s, ∅⟩ h

/-- **No lost wake-up**: in no run does somebody sleep who could proceed. -/
def NoLostWakeup (tells : State → Waiter → Event → Prop) : Prop :=
  ∀ h, W.Reached tells h → ∀ r ∈ h.asleep, ¬ W.enabled r h.state

/-! ## What a notifier must do -/

/-- At this state, which occurs, the event happens and lets the waiter proceed. -/
def EnablesAt (s : State) (r : Waiter) (e : Event) : Prop :=
  W.Occurs s ∧ W.can s e ∧ ¬ W.enabled r s ∧ W.enabled r (W.after s e)

/-- What a notifier with this view of the state has to tell. -/
def Needed {V : Type x} (view : State → V) (seen : V) (r : Waiter) (e : Event) : Prop :=
  ∃ s, view s = seen ∧ W.EnablesAt s r e

/-- The event lets the waiter proceed at some state that occurs. -/
def Enables (r : Waiter) (e : Event) : Prop := ∃ s, W.EnablesAt s r e

theorem reached_awake (tells : State → Waiter → Event → Prop) {s : State} (occurs : W.Occurs s) :
    W.Reached tells ⟨s, ∅⟩ := by
  induction occurs with
  | start member => exact ⟨_, member, .refl⟩
  | @after s e _ possible reached =>
      obtain ⟨first, member, run⟩ := reached
      refine ⟨first, member, run.tail ?_⟩
      have step := Step.happen (W := W) (tells := tells) (A := (∅ : Set Waiter)) e possible
      rwa [Set.sep_empty] at step

theorem Reached.occurs {tells : State → Waiter → Event → Prop} {h : Hall State Waiter}
    (reached : W.Reached tells h) : W.Occurs h.state := by
  obtain ⟨first, member, run⟩ := reached
  induction run with
  | refl => exact .start member
  | tail _ step occurs =>
      cases step with
      | happen e possible => exact .after occurs possible
      | rest r _ => exact occurs
      | rise r => exact occurs

/-- **A policy loses no wake-up exactly when it tells a waiter of every event that lets it proceed at
some occurring state.** -/
theorem noLostWakeup_iff {tells : State → Waiter → Event → Prop} :
    W.NoLostWakeup tells ↔ ∀ s r e, W.EnablesAt s r e → tells s r e := by
  constructor
  · rintro safe s r e ⟨occurs, possible, cannot, can⟩
    by_contra silent
    obtain ⟨first, member, run⟩ := W.reached_awake tells occurs
    have asleep := (run.tail (.rest r cannot)).tail (.happen e possible)
    exact safe _ ⟨first, member, asleep⟩ r ⟨Set.mem_insert r ∅, silent⟩ can
  · rintro told h ⟨first, member, run⟩
    induction run with
    | refl => exact fun r sleeping => absurd sleeping (Set.notMem_empty r)
    | tail before step safe =>
        have occurs := Reached.occurs W ⟨first, member, before⟩
        cases step with
        | happen e possible =>
            rintro r ⟨sleeping, silent⟩ can
            exact silent (told _ r e ⟨occurs, possible, safe r sleeping, can⟩)
        | rest r cannot =>
            intro other sleeping
            rcases Set.mem_insert_iff.mp sleeping with rfl | sleeping
            · exact cannot
            · exact safe other sleeping
        | rise r => exact fun other sleeping => safe other sleeping.1

/-- Telling more keeps every wake-up. -/
theorem NoLostWakeup.mono {tells more : State → Waiter → Event → Prop}
    (safe : W.NoLostWakeup tells) (le : tells ≤ more) : W.NoLostWakeup more :=
  W.noLostWakeup_iff.mpr fun s r e needed => le s r e (W.noLostWakeup_iff.mp safe s r e needed)

/-- Telling everybody of everything loses no wake-up. -/
theorem noLostWakeup_all : W.NoLostWakeup fun _ _ _ => True :=
  W.noLostWakeup_iff.mpr fun _ _ _ _ => trivial

/-- **The least a notifier must do.** Among the policies that see only `view s` of the state `s`, the
one that tells what is needed loses no wake-up, and every other that loses none tells at least
that. -/
theorem needed_isLeast {V : Type x} (view : State → V) :
    IsLeast {tells : V → Waiter → Event → Prop | W.NoLostWakeup fun s => tells (view s)}
      (W.Needed view) := by
  constructor
  · exact W.noLostWakeup_iff.mpr fun s r e needed => ⟨s, rfl, needed⟩
  · rintro tells safe seen r e ⟨s, rfl, needed⟩
    exact W.noLostWakeup_iff.mp safe s r e needed

/-- The least policy of a notifier that sees only the event. -/
theorem enables_isLeast :
    IsLeast {tells : Waiter → Event → Prop | W.NoLostWakeup fun _ => tells} W.Enables := by
  constructor
  · exact W.noLostWakeup_iff.mpr fun s r e needed => ⟨s, needed⟩
  · rintro tells safe r e ⟨s, needed⟩
    exact W.noLostWakeup_iff.mp safe s r e needed

/-- The least policy of a notifier that sees the whole state. -/
theorem enablesAt_isLeast :
    IsLeast {tells : State → Waiter → Event → Prop | W.NoLostWakeup tells} W.EnablesAt :=
  ⟨W.noLostWakeup_iff.mpr fun _ _ _ needed => needed,
    fun _ safe s r e needed => W.noLostWakeup_iff.mp safe s r e needed⟩

/-- **Whoever sees more has to tell no more.** -/
theorem needed_of_finer {V : Type x} {V' : Type y} {fine : State → V} {coarse : State → V'}
    {forget : V → V'} (factors : ∀ s, forget (fine s) = coarse s) {s : State} {r : Waiter} {e : Event}
    (needed : W.Needed fine (fine s) r e) : W.Needed coarse (coarse s) r e := by
  obtain ⟨s', same, enables⟩ := needed
  exact ⟨s', by rw [← factors, ← factors, same], enables⟩

/-- Fewer occurring states ask for no more messages. -/
theorem Enables.of_sub {W W' : WaitSystem State Event Waiter}
    (fewer : ∀ s r e, W.EnablesAt s r e → W'.EnablesAt s r e) {r : Waiter} {e : Event}
    (enables : W.Enables r e) : W'.Enables r e :=
  enables.imp fun s => fewer s r e

/-! ## What a notifier must know -/

/-- The events that concern a waiter. -/
def concerns (r : Waiter) : Set Event := {e | W.Enables r e}

/-- Waiters that can proceed at the same states are concerned by the same events. -/
theorem concerns_congr {r r' : Waiter} (same : ∀ s, W.enabled r s ↔ W.enabled r' s) :
    W.concerns r = W.concerns r' := by
  ext e
  simp only [concerns, Set.mem_ofPred_eq, Enables, EnablesAt, same]

variable {N : Type x}

/-- A note of each waiter from which a notifier decides **exactly**: no wake-up is lost, and nobody is
told of an event that lets them proceed at no occurring state. -/
structure Exact (note : Waiter → N) (tells : N → Event → Prop) : Prop where
  keeps : W.NoLostWakeup fun _ r e => tells (note r) e
  spares : ∀ r e, tells (note r) e → W.Enables r e

theorem exact_iff {note : Waiter → N} {tells : N → Event → Prop} :
    W.Exact note tells ↔ ∀ r e, tells (note r) e ↔ W.Enables r e := by
  constructor
  · rintro exact r e
    exact ⟨exact.spares r e, fun ⟨s, needed⟩ => W.noLostWakeup_iff.mp exact.keeps s r e needed⟩
  · intro same
    exact ⟨W.noLostWakeup_iff.mpr fun s r e needed => (same r e).mpr ⟨s, needed⟩,
      fun r e => (same r e).mp⟩

variable {W}

/-- **What an exact note must separate.** Two waiters with the same note are concerned by the same
events. -/
theorem Exact.same_concerns {note : Waiter → N} {tells : N → Event → Prop}
    (exact : W.Exact note tells) {r r' : Waiter} (same : note r = note r') :
    W.concerns r = W.concerns r' := by
  ext e
  exact ((W.exact_iff.mp exact r e).symm.trans (by rw [same])).trans (W.exact_iff.mp exact r' e)

/-- From every exact note the events that concern the waiter can be recovered. -/
theorem Exact.recovers {note : Waiter → N} {tells : N → Event → Prop} (exact : W.Exact note tells) :
    Factors note W.concerns :=
  ⟨fun n => {e | tells n e}, fun r => Set.ext fun e => W.exact_iff.mp exact r e⟩

variable (W)

/-- **What is enough.** The events that concern the waiter are an exact note of it. -/
theorem concerns_exact : W.Exact W.concerns fun concerned e => e ∈ concerned :=
  W.exact_iff.mpr fun _ _ => Iff.rfl

/-- **The least sufficient note.** A notifier can decide exactly from a note if and only if the note
determines the events that concern the waiter. -/
theorem exists_exact_iff {note : Waiter → N} :
    (∃ tells, W.Exact note tells) ↔ ConstantOnFibers note W.concerns := by
  constructor
  · rintro ⟨tells, exact⟩ r r' same
    exact exact.same_concerns same
  · intro constant
    obtain ⟨recover, recovers⟩ := (factors_iff_constantOnFibers_of_nonempty note W.concerns).mpr constant
    refine ⟨fun n e => e ∈ recover n, W.exact_iff.mpr fun r e => ?_⟩
    rw [recovers r]
    exact Iff.rfl

/-- There are at least as many exact notes in use as there are sets of concerning events. -/
theorem Exact.card_le {note : Waiter → N} {tells : N → Event → Prop} (exact : W.Exact note tells)
    [Finite (Set.range note)] :
    Nat.card (Set.range W.concerns) ≤ Nat.card (Set.range note) := by
  obtain ⟨recover, recovers⟩ := exact.recovers
  refine Nat.card_le_card_of_surjective
    (fun n : Set.range note => ⟨recover n.1, n.2.imp fun r same => by rw [← recovers r, same]⟩) ?_
  rintro ⟨_, r, rfl⟩
  exact ⟨⟨note r, r, rfl⟩, Subtype.ext (recovers r)⟩

/-- The same system with waiters that are records of which one part, the question, decides whether
they can proceed. -/
def byQuestion {Record : Type y} (question : Record → Waiter) : WaitSystem State Event Record where
  start := W.start
  can := W.can
  after := W.after
  enabled r := W.enabled (question r)

theorem byQuestion_occurs {Record : Type y} (question : Record → Waiter) {s : State} :
    (W.byQuestion question).Occurs s ↔ W.Occurs s := by
  constructor <;> intro occurs <;> induction occurs with
  | start member => exact .start member
  | after _ possible before => exact .after before possible

theorem byQuestion_enables {Record : Type y} (question : Record → Waiter) {r : Record} {e : Event} :
    (W.byQuestion question).Enables r e ↔ W.Enables (question r) e := by
  simp only [Enables, EnablesAt, byQuestion_occurs]
  exact Iff.rfl

/-- **Only the question need be remembered**, whatever else a waiter is: what it will do, who owns it,
what executes it. -/
theorem question_exact {Record : Type y} (question : Record → Waiter) :
    (W.byQuestion question).Exact question W.Enables :=
  (W.byQuestion question).exact_iff.mpr fun _ _ => (W.byQuestion_enables question).symm

/-! ## The price of a coarser note -/

/-- Somebody with this note is concerned. -/
def OfClass (note : Waiter → N) (n : N) (e : Event) : Prop := ∃ r, note r = n ∧ W.Enables r e

/-- **The least policy from a given note** tells everybody who shares a note with somebody
concerned. -/
theorem ofClass_isLeast (note : Waiter → N) :
    IsLeast {tells : N → Event → Prop | W.NoLostWakeup fun _ r e => tells (note r) e}
      (W.OfClass note) := by
  constructor
  · exact W.noLostWakeup_iff.mpr fun s r e needed => ⟨r, rfl, s, needed⟩
  · rintro tells safe n e ⟨r, rfl, s, needed⟩
    exact W.noLostWakeup_iff.mp safe s r e needed

/-- It tells nobody in vain exactly when the note determines what concerns a waiter. -/
theorem never_in_vain_iff (note : Waiter → N) :
    (∀ r e, W.OfClass note (note r) e → W.Enables r e) ↔ ConstantOnFibers note W.concerns := by
  constructor
  · intro spares r r' same
    ext e
    exact ⟨fun concerned => spares r' e ⟨r, same, concerned⟩,
      fun concerned => spares r e ⟨r', same.symm, concerned⟩⟩
  · rintro constant r e ⟨r', same, concerned⟩
    have : e ∈ W.concerns r := constant r' r same ▸ concerned
    exact this

open scoped Classical in
/-- **The price, exactly.** Of the waiters present, the least policy from a note tells those who are
concerned, and in vain those who only share a note with somebody concerned. -/
theorem card_told (note : Waiter → N) (present : Finset Waiter) (e : Event) :
    (present.filter fun r => W.OfClass note (note r) e).card =
      (present.filter fun r => W.Enables r e).card +
        (present.filter fun r => W.OfClass note (note r) e ∧ ¬ W.Enables r e).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := present.filter fun r => W.OfClass note (note r) e)
    (fun r => W.Enables r e), Finset.filter_filter, Finset.filter_filter]
  congr 2
  refine Finset.filter_congr fun r _ => ⟨fun told => told.2, fun concerned => ⟨⟨r, rfl, concerned⟩, concerned⟩⟩

end WaitSystem

end Mettapedia.GSLT.Coordination.Notification
