module

public import Mettapedia.GSLT.Coordination.Notification.LeastWakePolicy
public import Mettapedia.GSLT.Dynamics.SpaceActivationPolicy
public import Mettapedia.GSLT.Contracts.ReadWindowCuts
public import Mettapedia.Logic.NonPerception

/-!
# A blocked activation, a dead activation and a local notifier

Fix the occurrence or cause, the allowed changes of state and the
policy that can actually perform the step. Dead means that no finite
continuation of those changes can enable that step. This is relative
to the chosen activity. A stored occurrence can still be readable.

A notifier can ignore changes outside its jurisdiction precisely when
no sequence of them can turn a blocked operation into an enabled one.
This is weaker than being able to decide locally that it may commit.
A remote revocation separates the two questions.

These are results about possibility. Eventual service requires a
separate scheduling or fairness condition.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Notification

open Mettapedia.Logic.NonPerception
open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.Dynamics.SpaceActivationPolicy
open Relation

universe u v w x

namespace WaitSystem

variable {State : Type u} {Event : Type v} {Waiter : Type w}
  (W : WaitSystem State Event Waiter)

/-- A state change using one of the specified events. -/
def Change (s t : State) : Prop := ∃ e, W.can s e ∧ W.after s e = t

/-- The non-perception frame of one activation. -/
def activity (r : Waiter) : Frame State where
  Future := ReflTransGen W.Change
  future_refl _ := .refl
  Perceived := W.enabled r

def Dead (r : Waiter) (s : State) : Prop := (W.activity r).Absent s

/-- To rule out an activation, give an invariant barring it under
every permitted change. The reachable set supplies the converse. -/
theorem dead_iff_invariant (r : Waiter) (s : State) :
    W.Dead r s ↔ ∃ safe : State → Prop, safe s ∧
      (∀ a e, safe a → W.can a e → safe (W.after a e)) ∧
      ∀ a, safe a → ¬ W.enabled r a := by
  constructor
  · intro dead
    exact ⟨ReflTransGen W.Change s, .refl, fun _ e p h => p.tail ⟨e, h, rfl⟩, dead⟩
  · rintro ⟨safe, start, keep, excludes⟩ t path
    change ReflTransGen W.Change s t at path
    apply excludes
    induction path with
    | refl => exact start
    | tail _ step ih =>
      obtain ⟨e, h, rfl⟩ := step
      exact keep _ e ih h

/-- The first event giving permission to proceed can be arbitrarily
far ahead. It is an enabling event of the existing notification model. -/
theorem dead_iff_no_enabling {s : State} (start : W.Occurs s) (r : Waiter) :
    W.Dead r s ↔ ¬ W.enabled r s ∧
      ∀ t e, ReflTransGen W.Change s t → ¬ W.EnablesAt t r e := by
  constructor
  · intro dead
    exact ⟨dead s .refl, fun t e path h =>
      dead _ (path.tail ⟨e, h.2.1, rfl⟩) h.2.2.2⟩
  · rintro ⟨off, quiet⟩
    refine (W.dead_iff_invariant r s).mpr
      ⟨fun t => ReflTransGen W.Change s t ∧ W.Occurs t ∧ ¬ W.enabled r t,
       ⟨.refl, start, off⟩, ?_, fun _ h => h.2.2⟩
    rintro t e ⟨path, here, blocked⟩ possible
    exact ⟨path.tail ⟨e, possible, rfl⟩, .after here possible,
      fun on => quiet t e path ⟨here, possible, blocked, on⟩⟩

/-- For an operation that is blocked but still possible, every safe
notifier must cover an enabling event reachable from here. -/
theorem doubt_requires_notice {s : State} {r : Waiter} (start : W.Occurs s)
    (doubt : (W.activity r).Doubt s) {tells : State → Waiter → Event → Prop}
    (safe : W.NoLostWakeup tells) :
    ∃ t e, ReflTransGen W.Change s t ∧ W.EnablesAt t r e ∧ tells t r e := by
  by_contra no
  apply doubt.2
  refine (W.dead_iff_no_enabling start r).mpr ⟨doubt.1, ?_⟩
  intro t e path enabled
  exact no ⟨t, e, path, enabled, W.noLostWakeup_iff.mp safe t r e enabled⟩

/-- An operation can be told of an event only if this relation holds.
It can describe ownership, subscriptions or a communication path. -/
def CanNotifyWithin (link : Waiter → Event → Prop) : Prop :=
  ∃ tells, W.NoLostWakeup tells ∧ ∀ s r e, tells s r e → link r e

def Silent (link : Waiter → Event → Prop) (r : Waiter) (s t : State) : Prop :=
  ∃ e, W.can s e ∧ ¬ link r e ∧ W.after s e = t

/-- Under a one-way change it is sufficient that readiness cannot
appear silently. It may disappear. The commit must check again. -/
theorem local_iff (link : Waiter → Event → Prop) :
    W.CanNotifyWithin link ↔ ∀ r s t, W.Occurs s →
      ReflTransGen (W.Silent link r) s t → W.enabled r t → W.enabled r s := by
  constructor
  · rintro ⟨tells, safe, routed⟩ r s t here path
    suffices W.Occurs t ∧ (W.enabled r t → W.enabled r s) from this.2
    induction path with
    | refl => exact ⟨here, id⟩
    | tail _ last ih =>
      obtain ⟨e, allowed, silent, rfl⟩ := last
      refine ⟨.after ih.1 allowed, fun ready => ih.2 ?_⟩
      by_contra stopped
      exact silent (routed _ r e (W.noLostWakeup_iff.mp safe _ r e ⟨ih.1, allowed, stopped, ready⟩))
  · intro localizes
    refine ⟨W.EnablesAt, W.enablesAt_isLeast.1, ?_⟩
    rintro s r e ⟨here, allowed, off, on⟩
    by_contra silent
    exact off (localizes r s _ here (.single ⟨e, allowed, silent, rfl⟩) on)

/-- When the states with the same local view are exactly those
connected by unreported changes, local notification is possible iff
current readiness can also be decided from that view. No assumption
of independent coordinates or a finite family of sites is needed. -/
theorem local_iff_decision {View : Type x} (view : Waiter → State → View)
    (link : Waiter → Event → Prop)
    (fibres : ∀ r s t, W.Occurs s → W.Occurs t →
      (ReflTransGen (W.Silent link r) s t ↔ view r s = view r t)) :
    W.CanNotifyWithin link ↔ ∀ r,
      Factors (fun s : {s // W.Occurs s} => view r s.val) (fun s => W.enabled r s.val) := by
  rw [W.local_iff]
  constructor
  · intro law r
    apply (factors_iff_constantOnFibers_of_nonempty _ _).mpr
    rintro ⟨s, hs⟩ ⟨t, ht⟩ same
    exact propext ⟨law r t s ht ((fibres r t s ht hs).mpr same.symm),
      law r s t hs ((fibres r s t hs ht).mpr same)⟩
  · intro exactAt r s t hs path ready
    have ht : W.Occurs t := by
      clear ready
      induction path with
      | refl => exact hs
      | tail _ step ih =>
        obtain ⟨_, allowed, _, rfl⟩ := step
        exact .after ih allowed
    exact ((exactAt r).constantOnFibers ⟨s,hs⟩ ⟨t,ht⟩
      ((fibres r s t hs ht).mp path)).mpr ready

end WaitSystem

/-- A notifier observes actual policy steps under a grant. The
environment supplies allowed changes, including changes of permission.
The carrier and visible contents are independent of this choice. -/
def activations {World : Type u} {Event : Type v} {Store : Type w}
    {Occurrence Trigger Observation Receipt : Type x}
    (policy : Policy Store Occurrence Trigger Observation Receipt)
    (contents : World → Store) (start : Set World)
    (can : World → Event → Prop) (after : World → Event → World)
    (grant : World → Cause Trigger Occurrence → Prop) :
    WaitSystem World Event (Cause Trigger Occurrence) where
  start := start
  can := can
  after := after
  enabled c s := grant s c ∧ policy.CanFire (contents s) c

namespace ActivationControls

open Mettapedia.GSLT.Dynamics.SpaceActivationPolicy.Canary

/-- An inbox and a distinct owner's permission. The examples concern
possible firings, so no winner is selected from a race. -/
abbrev World := Store × Bool

inductive Change where
  | post
  | revoke
  | grant

def waiting : World := ([.receive], true)
def ready : World := ([.send, .receive], true)
def revoked : World := ([.send, .receive], false)
def receive : Activation := .communication .send .receive

def allowed (renewable : Bool) (s : World) : Change → Prop
  | .post => s.1 = [.receive]
  | .revoke => s.2 = true
  | .grant => renewable = true ∧ s.2 = false

def change (s : World) : Change → World
  | .post => (.send :: s.1, s.2)
  | .revoke => (s.1, false)
  | .grant => (s.1, true)

def inbox (renewable : Bool) : WaitSystem World Change Activation :=
  activations communication Prod.fst {waiting} (allowed renewable) change
    (fun s _ => s.2 = true)

theorem arrived (b : Bool) : (inbox b).Occurs ready :=
  WaitSystem.Occurs.after (W := inbox b) (e := Change.post) (.start (s := waiting) rfl) rfl

theorem removed (b : Bool) : (inbox b).Occurs revoked :=
  WaitSystem.Occurs.after (W := inbox b) (e := Change.revoke) (arrived b) rfl

theorem may_receive (b : Bool) : (inbox b).enabled receive ready :=
  ⟨rfl, _, _, communication_can_fire⟩

/-- Silence at an empty inbox does not refute the receiver. -/
theorem waiting_for_message (b : Bool) : ((inbox b).activity receive).Doubt waiting := by
  constructor
  · rintro ⟨_, _, _, h⟩
    cases h.1
  · exact fun never => never ready (.single ⟨.post, rfl, rfl⟩) (may_receive b)

/-- A permanent withdrawal prevents every later receipt. -/
theorem finally_revoked : (inbox false).Dead receive revoked := by
  refine ((inbox false).dead_iff_invariant _ _).mpr
    ⟨fun s => s.2 = false, rfl, ?_, fun _ off h => Bool.false_ne_true (off.symm.trans h.1)⟩
  intro s e off possible
  cases e with
  | post => exact off
  | revoke => rfl
  | grant => exact (Bool.false_ne_true possible.1).elim

/-- The identical contents and permission give only doubt when a
new grant is possible. -/
theorem renewable_revocation : ((inbox true).activity receive).Doubt revoked := by
  exact ⟨fun h => Bool.false_ne_true h.1, fun never =>
    never ready (.single ⟨.grant, ⟨rfl, rfl⟩, rfl⟩) (may_receive true)⟩

def onMessage (_ : Activation) (e : Change) : Prop := e = .post

/-- When permission can only be lost, posting alone suffices to
avoid lost wake-ups for this example. -/
theorem messages_suffice : (inbox false).CanNotifyWithin onMessage := by
  refine ⟨(inbox false).EnablesAt, (inbox false).enablesAt_isLeast.1, ?_⟩
  rintro s c e ⟨_, possible, _, active⟩
  cases e with
  | post => rfl
  | revoke => exact (Bool.false_ne_true active.1).elim
  | grant => exact (Bool.false_ne_true possible.1).elim

/-- The same notification path loses a wake-up under renewal. -/
theorem must_hear_grant : ¬ (inbox true).CanNotifyWithin onMessage := by
  rintro ⟨tells, safe, routed⟩
  have activates : (inbox true).EnablesAt revoked receive .grant :=
    ⟨removed true, ⟨rfl, rfl⟩, fun h => Bool.false_ne_true h.1, may_receive true⟩
  cases routed _ _ _ ((inbox true).noLostWakeup_iff.mp safe _ _ _ activates)

/-- Even when notification is local, the inbox alone cannot decide
current permission. Both states in the collision are reachable. -/
theorem messages_do_not_authorize (b : Bool) :
    ¬ Factors (fun s : {s // (inbox b).Occurs s} => s.val.1)
      (fun s => (inbox b).enabled receive s.val) := by
  intro decideHere
  have same := decideHere.constantOnFibers ⟨ready, arrived b⟩ ⟨revoked, removed b⟩ rfl
  exact Bool.false_ne_true (same.mp (may_receive b)).1

/-- Data and requested evaluation can have the same visible contents.
Making the explicit request possible does not create any communication
step. Residency and an enabled flag alone do not ensure a successor. -/
theorem explicit_request :
    data.SameVisibleSubstrate evaluation ∧
    ¬ data.CanFire [.thunk] (.requested () .thunk) ∧
    evaluation.CanFire [.thunk] (.requested () .thunk) ∧
    ¬ evaluation.CanFire [.send, .receive] receive ∧
    evaluation.enabled [.thunk, .thunk] (.requested () .thunk) ∧
    ¬ evaluation.CanFire [.thunk, .thunk] (.requested () .thunk) := by
  refine ⟨data_is_below_evaluation.sameVisible, data_cannot_fire _ _,
    ⟨_, _, evaluation_can_fire⟩, ?_, ⟨rfl, by simp⟩, ?_⟩
  · rintro ⟨_, _, h⟩
    cases h.1
  · rintro ⟨_, _, h⟩
    cases h.1

end ActivationControls

/-! ## Choosing the sources to watch at one pause

Each alternative tests finitely many independent locations. Their
contents can have different types. One failing test blocks an entire
alternative. If every alternative has such a test under observation,
a change elsewhere cannot enable the request. The converse needs
independent replacement of unobserved values. A correlated store can
require fewer notifications.
-/

namespace Alternatives

variable {Key : Type u} [DecidableEq Key] {Value : Key → Type v}
  {Request : Type w} {Arm : Request → Type x}

/-- An alternative can require presence, absence, or any other
predicate of a location. Its support is finite even if the set of
alternatives is infinite. -/
structure Tests (Value : Key → Type v) (Arm : Request → Type x) where
  needs : ∀ r, Arm r → Finset Key
  accepts : ∀ r, Arm r → ∀ k, Value k → Prop

abbrev Store (Value : Key → Type v) := ∀ k, Value k

variable (T : Tests Value Arm)

def Pass (r : Request) (a : Arm r) (s : Store Value) : Prop :=
  ∀ k ∈ T.needs r a, T.accepts r a k (s k)

/-- All single-location replacements that actually change a value. -/
def system (initial : Store Value) : WaitSystem (Store Value) (Sigma Value) Request where
  start := {initial}
  can s e := s e.1 ≠ e.2
  after s e := Function.update s e.1 e.2
  enabled r s := ∃ a, Pass T r a s

/-- Starting here, can this request become ready while the chosen
subscriptions stay silent? Include the empty path to cover a waiter
that was already ready and should never have gone to sleep. -/
def MayMiss (r : Request) (s : Store Value) (watch : Set Key) : Prop :=
  ∃ t, ReflTransGen ((system T s).Silent (fun _ e => e.1 ∈ watch) r) s t ∧
    (system T s).enabled r t

/-- Waiting on one failing predicate per feasible alternative.
Different alternatives can share a witness. -/
def Covers (r : Request) (s : Store Value) (watch : Set Key) : Prop :=
  ∀ a : Arm r, (∃ t, Pass T r a t) →
    ∃ k ∈ T.needs r a, k ∈ watch ∧ ¬ T.accepts r a k (s k)

private theorem fill (r : Request) (s target : Store Value) (watch : Set Key)
    (keys : Finset Key) :
    ∃ t, ReflTransGen ((system T s).Silent (fun _ e => e.1 ∈ watch) r) s t ∧
      (∀ j ∈ keys, j ∉ watch → t j = target j) ∧ (∀ j ∈ watch, t j = s j) := by
  induction keys using Finset.induction_on with
  | empty => exact ⟨s, .refl, by simp, fun _ _ => rfl⟩
  | @insert k rest _ ih =>
    obtain ⟨t, path, done, keep⟩ := ih
    by_cases edit : k ∉ watch ∧ t k ≠ target k
    · refine ⟨Function.update t k (target k),
        path.tail ⟨⟨k, target k⟩, edit.2, edit.1, rfl⟩, ?_, ?_⟩
      · intro j hj live
        by_cases same : j = k
        · subst j
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne same]
          exact done j ((Finset.mem_insert.mp hj).resolve_left same) live
      · intro j hj
        have h : j ≠ k := fun he => edit.1 (he ▸ hj)
        rw [Function.update_of_ne h]
        exact keep j hj
    · refine ⟨t, path, ?_, keep⟩
      intro j hj live
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact Classical.byContradiction fun diff => edit ⟨live, diff⟩
      · exact done j h live

/-- Exact, for the current state. The subscription may be replaced
after a wake and a fresh inspection. -/
theorem safe_iff (r : Request) (s : Store Value) (watch : Set Key) :
    ¬ MayMiss T r s watch ↔ Covers T r s watch := by
  constructor
  · intro safe a feasible
    obtain ⟨goal, passed⟩ := feasible
    obtain ⟨t, path, put, keep⟩ := fill T r s goal watch (T.needs r a)
    by_contra missing
    apply safe
    refine ⟨t, path, a, ?_⟩
    intro k hk
    by_cases here : k ∈ watch
    · rw [keep k here]
      exact Classical.byContradiction fun bad => missing ⟨k, hk, here, bad⟩
    · rw [put k hk here]
      exact passed k hk
  · rintro covers ⟨t, path, a, passed⟩
    obtain ⟨k, needed, here, bad⟩ := covers a ⟨t, passed⟩
    have same : t k = s k := by
      clear passed
      induction path with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨⟨j, v⟩, _, silent, rfl⟩ := step
        have ne : k ≠ j := fun h => silent (h ▸ here)
        exact (Function.update_of_ne ne _ _).trans ih
    apply bad
    rw [← same]
    exact passed k needed

/-- With independent replacements, failure at every possible future
is equivalent to infeasibility of every arm. A single witness entails
a finite path, even for an infinite store. -/
theorem dead_iff (r : Request) (s : Store Value) :
    (system T s).Dead r s ↔ ∀ a t, ¬ Pass T r a t := by
  constructor
  · intro dead a t passed
    have safe : ¬ MayMiss T r s ∅ := by
      rintro ⟨u, path, on⟩
      apply dead u _ on
      clear on
      change ReflTransGen (system T s).Change s u
      induction path with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨e, allowed, _, rfl⟩ := step
        exact ih.tail ⟨e, allowed, rfl⟩
    obtain ⟨_, _, h, _⟩ := (safe_iff ..).mp safe a ⟨_, passed⟩
    exact h
  · rintro never t _ ⟨a, passed⟩
    exact never a t passed

/-- Two independent sources can be a join or a choice. On the empty
store a single subscription suffices for the join. The identical
subscription loses a wake-up for the choice. -/
inductive Need
  | both
  | either

def Need.arms : Need → Type
  | .both => Fin 1
  | .either => Bool

def two : Tests (fun _ : Bool => Bool) Need.arms where
  needs
    | .both, _ => {false, true}
    | .either, k => {k}
  accepts _ _ _ b := b = true

theorem join_or_choice :
    ¬ MayMiss two .both (fun _ => false) {false} ∧
    MayMiss two .either (fun _ => false) {false} ∧
    ¬ MayMiss two .either (fun _ => false) {false, true} := by
  refine ⟨(safe_iff ..).mpr ?_, ?_, (safe_iff ..).mpr ?_⟩
  · exact fun _ _ => ⟨false, by simp [two], rfl, Bool.false_ne_true⟩
  · by_contra safe
    have ok : Pass two .either true (fun _ => true) := fun _ _ => rfl
    obtain ⟨j, need, heard, _⟩ := (safe_iff ..).mp safe true ⟨_, ok⟩
    have right : j = true := Finset.mem_singleton.mp (show j ∈ ({true} : Finset Bool) from need)
    exact Bool.false_ne_true ((show j = false from heard).symm.trans right)
  · intro a _
    change Bool at a
    exact ⟨a, Finset.mem_singleton_self a, by cases a <;> simp, Bool.false_ne_true⟩

end Alternatives

/-! ## Preparing to sleep while the sources can change

A process can inspect different keys at different times. Record the
versions for a key before asking it a question, then compare them at
the visit. A possible enabling change between failure and installing
the wait cannot go unnoticed. The result uses one bracket per key.
It permits overlapping footprints and conservative version changes.
-/

namespace Registration

open Mettapedia.GSLT.Contracts.ReadWindowCuts
open Alternatives

variable {Key Value Region Stamp Request : Type*} [DecidableEq Key] [PartialOrder Stamp]
    {Arm : Request → Type*} {steps : Nat}
    {view : Cut steps → Key → Value} {footprint : Key → Set Region}
    {stamp : Cut steps → Region → Stamp}
    (T : Tests (fun _ : Key => Value) Arm)

omit [DecidableEq Key] in
/-- Only a previously failing test in the selected alternative can be
needed to demonstrate a change. The windows are per key. A revealed
value at a visit need not remain available for publication. -/
theorem notice (law : Discipline view footprint stamp) (r : Request)
    (w : Key → Window (Cut steps)) (watch : Set Key)
    (miss : Covers T r (fun k => view (w k).sample k) watch)
    (now : Cut steps) (bracket : ∀ k ∈ watch, (w k).Contains now)
    (a : Arm r) (on : Pass T r a (view now)) :
    ∃ k ∈ T.needs r a, k ∈ watch ∧
      ¬ T.accepts r a k (view (w k).sample k) ∧
      ∃ region ∈ footprint k, stamp (w k).start region < stamp (w k).finish region := by
  obtain ⟨k, needed, looked, failed⟩ := miss a ⟨_, on⟩
  refine ⟨k, needed, looked, failed, ?_⟩
  by_contra silent
  have stable : Set.EqOn (stamp (w k).start) (stamp (w k).finish) (footprint k) := by
    intro region member
    have inside := bracket k looked
    have mono := law.stamp_mono region (inside.1.trans inside.2)
    exact mono.eq_or_lt.resolve_right fun lt => silent ⟨region, member, lt⟩
  apply failed
  change T.accepts r a k (view (w k).sample k)
  rw [← law.stable_in_window k (w k) stable (bracket k looked)]
  exact on k needed

/-- After a quiet visit the initial subscription still suffices.
Unobserved keys may have changed arbitrarily. -/
theorem rearm (law : Discipline view footprint stamp) (r : Request)
    (w : Key → Window (Cut steps)) (watch : Set Key)
    (miss : Covers T r (fun k => view (w k).sample k) watch)
    (now : Cut steps) (bracket : ∀ k ∈ watch, (w k).Contains now)
    (quiet : ∀ k ∈ watch, Set.EqOn (stamp (w k).start) (stamp (w k).finish) (footprint k)) :
    ¬ MayMiss T r (view now) watch := by
  apply (safe_iff ..).mpr
  intro a possible
  obtain ⟨k, needed, looked, failed⟩ := miss a possible
  exact ⟨k, needed, looked, by rwa [law.stable_in_window k (w k) (quiet k looked)
    (bracket k looked)]⟩

/-- A message arrives between the failed inspection and a late
sample of the clock. At the next visit neither clock has advanced
since that late sample, although a pair is ready. -/
def inbox (i : Cut 2) (key : Bool) : Bool := key || decide (0 < i.val)
def clock (i : Cut 2) (key : Bool) : ℕ := if inbox i key then 1 else 0
def region (k : Bool) : Set Bool := {k}

theorem follows : Discipline inbox region clock where
  advance := by
    intro i k
    fin_cases i <;> cases k <;> decide
  frame := by
    intro i k agree
    have eq := agree (show k ∈ region k from rfl)
    unfold clock at eq
    cases l : inbox i.castSucc k <;> cases r : inbox i.succ k <;> simp_all

theorem late_sample :
    ¬ (system two (inbox 0)).enabled .both (inbox 0) ∧
    (system two (inbox 0)).enabled .both (inbox 2) ∧
    clock 1 = clock 2 ∧ clock 0 false < clock 2 false := by
  refine ⟨?_, ⟨(0 : Fin 1), ?_⟩, ?_, by decide⟩
  · rintro ⟨a, pass⟩
    exact Bool.false_ne_true (pass false (by simp [two]))
  · intro k _
    cases k <;> rfl
  · funext k
    cases k <;> rfl

end Registration

#print axioms Registration.notice
#print axioms Registration.rearm
#print axioms Registration.late_sample

#print axioms Alternatives.safe_iff
#print axioms Alternatives.dead_iff
#print axioms Alternatives.join_or_choice

#print axioms WaitSystem.dead_iff_no_enabling
#print axioms WaitSystem.doubt_requires_notice
#print axioms WaitSystem.local_iff
#print axioms WaitSystem.local_iff_decision
#print axioms ActivationControls.waiting_for_message
#print axioms ActivationControls.finally_revoked
#print axioms ActivationControls.renewable_revocation
#print axioms ActivationControls.messages_suffice
#print axioms ActivationControls.must_hear_grant
#print axioms ActivationControls.messages_do_not_authorize
#print axioms ActivationControls.explicit_request

end Mettapedia.GSLT.Coordination.Notification
