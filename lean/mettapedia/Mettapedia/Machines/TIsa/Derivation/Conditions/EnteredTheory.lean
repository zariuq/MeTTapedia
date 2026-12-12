module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedAsks
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
public import Mettapedia.GSLT.Core.PolicyFamilyContextClosure

/-!
# Replace an entered computation without changing its read view

An activation owns a read snapshot, an ordered publication prefix and a resumable packet.
An edit changes the live snapshot but not those three things. Cached questions validate
against the snapshot the activation actually reads. The permission to publish is computed
separately, from the live snapshot and the actual proposed firing. Entering a new activation
uses the live snapshot instead.

The program rule list is fixed. Changes represented here are changes to the data and theory
read by computed conditions in the declared snapshot region, not edits to the machine itself.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result)
open Mettapedia.GSLT.Core (PolicyFamily)
open Mettapedia.GSLT.Core.PolicyFamily.ContextClosure
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition Tabulation)
open VersionedValidation FiringSchedule

variable {F T V B Key Cell Class : Type} {steps : Nat}

inductive Route where
  | ordinary | compiled
  deriving DecidableEq

structure Entered (steps : Nat) (F T V B : Type) where
  snapshot : Cut steps
  live : Cut steps
  route : Route
  packet : Packet F T V B

/-- `rest`, not a new `.run` from the entry store, is what a later invocation of the scheduler uses. -/
def begin (cut : Cut steps) (route : Route) (start : Config F T V B) (commands : List Select) : Entered steps F T V B :=
  ⟨cut, cut, route, ⟨[], start, commands, 0⟩⟩

def handback (state : Entered steps F T V B) : Entered steps F T V B := { state with route := .ordinary }

/-- A history can advance but no later observer can sample a time before the current one. -/
def edit (state : Entered steps F T V B) (next : Cut steps) : Entered steps F T V B :=
  if state.live ≤ next then { state with live := next } else state

theorem edit_retains (state : Entered steps F T V B) (next : Cut steps) :
    (edit state next).snapshot = state.snapshot ∧ (edit state next).packet = state.packet := by
  unfold edit
  split <;> exact ⟨rfl, rfl⟩

/-- If a dialect embeds its theory in the start configuration, it must build that
configuration at the new entry snapshot too. -/
def nextCall (state : Entered steps F T V B) (route : Route) (startAt : Cut steps → Config F T V B)
    (commands : List Select) : Entered steps F T V B :=
  begin state.live route (startAt state.live) commands

structure World (steps : Nat) (F T V B Key Cell Class : Type) [DecidableEq Class] where
  matcher : Matcher T V B
  table : Tabulation F T
  rules : List (RuleWithCondition F T)
  query : Query F T B V Key Cell
  history : History steps Key Cell
  classOf : Key → Class
  version : Cut steps → Class → Nat
  discipline : IsVersioning history classOf version
  compiledAt : Cut steps
  cache : StampedAsks (M := matcher) (table := table) query history classOf version compiledAt
  permit : Cut steps → Publication V → Bool

namespace World

variable [DecidableEq Class] (world : World steps F T V B Key Cell Class)

def service (snapshot : Cut steps) : Answers F T V B := snapshotAnswers world.table world.query (world.history snapshot)

/-- Retain only the blocks whose dependency stamps still match the selected view. A view
older than the cache's construction uses ordinary execution. -/
def planAt (snapshot : Cut steps) : SpecializedAsks world.matcher (world.service snapshot) :=
  if forward : world.compiledAt ≤ snapshot then world.cache.retain world.discipline forward
  else ⟨[], by simp⟩

variable [DecidableEq F] [DecidableEq T] [DecidableEq V] [DecidableEq B]

def poll (route : Route) (snapshot : Cut steps) : FiringCursor.Poll F T V B :=
  match route with
  | .ordinary => FiringCursor.ordinary world.matcher (world.service snapshot) world.rules
  | .compiled => FiringCursor.compiled world.matcher (world.service snapshot) world.rules (world.planAt snapshot)

theorem poll_exact (route : Route) (snapshot : Cut steps) :
    world.poll route snapshot = FiringCursor.ordinary world.matcher (world.service snapshot) world.rules := by
  cases route with
  | ordinary => rfl
  | compiled => exact FiringCursor.compiled_eq _ _ _ _

def slice (fuel : Nat) (more : List Select) (state : Entered steps F T V B) : Packet F T V B :=
  follow (world.poll state.route state.snapshot) fuel (world.permit state.live)
    (state.packet.todo ++ more) state.packet.rest

def appendPacket (prior suffix : Packet F T V B) : Packet F T V B :=
  { suffix with effects := prior.effects ++ suffix.effects, used := prior.used + suffix.used }

def advance (fuel : Nat) (more : List Select) (state : Entered steps F T V B) : Entered steps F T V B :=
  { state with packet := appendPacket state.packet (world.slice fuel more state) }

theorem advance_effects (fuel : Nat) (more : List Select) (state : Entered steps F T V B) :
    (world.advance fuel more state).packet.effects =
      state.packet.effects ++ (world.slice fuel more state).effects := rfl

theorem slice_exact (fuel : Nat) (more : List Select) (state : Entered steps F T V B) :
    world.slice fuel more state =
      follow (FiringCursor.ordinary world.matcher (world.service state.snapshot) world.rules) fuel
        (world.permit state.live) (state.packet.todo ++ more) state.packet.rest := by
  unfold slice
  rw [world.poll_exact]

theorem advance_reaches (fuel : Nat) (more : List Select) (state : Entered steps F T V B) :
    Relation.ReflTransGen (Move world.matcher (world.service state.snapshot) world.rules)
      state.packet.rest (world.advance fuel more state).packet.rest := by
  change Relation.ReflTransGen _ _ (world.slice fuel more state).rest
  rw [world.slice_exact]
  exact follow_reaches ..

theorem new_publication_authorized (fuel : Nat) (more : List Select) (state : Entered steps F T V B)
    (publication : Publication V) (new : publication ∈ (world.slice fuel more state).effects) :
    world.permit state.live publication = true :=
  published_authorized _ _ _ _ _ _ new

theorem handback_same_packet (fuel : Nat) (more : List Select) (state : Entered steps F T V B) :
    (world.advance fuel more (handback state)).packet = (world.advance fuel more state).packet := by
  unfold advance
  simp only [world.slice_exact, handback]

end World

/-! ## The declared observation and operation context -/

inductive Scope (steps : Nat) where
  | activation

inductive Operation (steps : Nat) where
  | advance (fuel : Nat) (commands : List Select)
  | edit (cut : Cut steps)
  | handback

instance {steps : Nat} : Quiver (Scope steps) where
  Hom := fun _ _ => Operation steps

abbrev State (steps : Nat) (F T V B : Type) (_ : Scope steps) := Entered steps F T V B

inductive Observe where
  | result (demand : Demand)
  | pending
  | debit

section Context

variable [DecidableEq Class] [DecidableEq F] [DecidableEq T] [DecidableEq V] [DecidableEq B]
  (world : World steps F T V B Key Cell Class)
  {Answer : Type} (report : (d : Demand) → Packet F T V B → Option (Result Answer d))

def execute {a b : Scope steps} (op : a ⟶ b) (state : State steps F T V B a) : State steps F T V B b :=
  match op with
  | .advance fuel commands => world.advance fuel commands state
  | .edit cut => edit state cut
  | .handback => handback state

theorem execute_reaches {a b : Scope steps} (op : a ⟶ b) (state : State steps F T V B a) :
    let next := execute world op state
    next.snapshot = state.snapshot ∧ Relation.ReflTransGen
      (Move world.matcher (world.service state.snapshot) world.rules) state.packet.rest next.packet.rest := by
  cases op with
  | advance fuel commands => exact ⟨rfl, world.advance_reaches fuel commands state⟩
  | edit cut =>
    obtain ⟨snapshot, packet⟩ := edit_retains state cut
    exact ⟨snapshot, by change Relation.ReflTransGen _ _ (edit state cut).packet.rest; rw [packet]⟩
  | handback => exact ⟨rfl, .refl⟩

/-- Edits and changes of route insert no source transitions. All execution along a
finite permitted path is from the same entered view. -/
theorem path_reaches {a b : Scope steps} (path : Quiver.Path a b) (state : State steps F T V B a) :
    let next := runPath (execute world) path state
    next.snapshot = state.snapshot ∧ Relation.ReflTransGen
      (Move world.matcher (world.service state.snapshot) world.rules) state.packet.rest next.packet.rest := by
  induction path with
  | nil => exact ⟨rfl, .refl⟩
  | cons previous op ih =>
    have ⟨snapshot, reached⟩ := ih
    have ⟨retains, onward⟩ := execute_reaches world op (runPath (execute world) previous state)
    rw [snapshot] at onward
    exact ⟨retains.trans snapshot, reached.trans onward⟩

/-- The dialect decides what a completed report is. For example, PeTTa also checks for
a returned invocation: a drained firing cursor does not by itself prove evaluation.
If using `Packet.report?`, the timed view counts publication batches, not raw dispatches. -/
def observation (scope : Scope steps) : PolicyFamily (State steps F T V B scope) where
  Policy := Observe
  Result
    | .result demand => Option (Result Answer demand)
    | .pending => List Select
    | .debit => Nat
  decide policy state := match policy with
    | .result demand => report demand state.packet
    | .pending => state.packet.todo
    | .debit => state.packet.used

def checkpoint (state : Entered steps F T V B) : Cut steps × Cut steps × Packet F T V B :=
  (state.snapshot, state.live, state.packet)

theorem advance_keeps_checkpoint (fuel : Nat) (more : List Select) {first second : Entered steps F T V B}
    (same : checkpoint first = checkpoint second) :
    checkpoint (world.advance fuel more first) = checkpoint (world.advance fuel more second) := by
  simp only [checkpoint, Prod.mk.injEq] at same
  obtain ⟨snap, live, packet⟩ := same
  simp only [checkpoint, World.advance, world.slice_exact]
  rw [snap, live, packet]

/-- The choice of execution route is unobservable under all finite sequences of the
declared edits, resumption budgets and handbacks, not merely the next present answer. -/
theorem contextual_of_checkpoint {scope : Scope steps} {first second : State steps F T V B scope}
    (same : checkpoint first = checkpoint second) :
    (family (execute world) (observation report) scope).PolicyEquivalent first second := by
  apply greatest (execute world) (observation report) (fun _ p q => checkpoint p = checkpoint q) ?_ ?_ same
  · intro scope first second equal policy
    have packet : first.packet = second.packet := congrArg (fun triple => triple.2.2) equal
    cases policy <;> simp [observation, packet]
  · intro a b op first second equal
    cases op with
    | advance fuel commands => exact advance_keeps_checkpoint world fuel commands equal
    | handback => exact equal
    | edit cut =>
      simp only [checkpoint, Prod.mk.injEq] at equal
      obtain ⟨snap, live, packet⟩ := equal
      change checkpoint (edit first cut) = checkpoint (edit second cut)
      by_cases forward : first.live ≤ cut
      · have after : second.live ≤ cut := live ▸ forward
        simp only [edit, forward, after, if_true, checkpoint]
        rw [snap, packet]
      · have after : ¬ second.live ≤ cut := live ▸ forward
        simp only [edit, after, if_false, checkpoint, snap, live, packet]

theorem handback_contextual (scope : Scope steps) (state : State steps F T V B scope) :
    (family (execute world) (observation report) scope).PolicyEquivalent state (handback state) :=
  contextual_of_checkpoint world report rfl

def restore (saved : Cut steps × Cut steps × Packet F T V B) : Entered steps F T V B :=
  ⟨saved.1, saved.2.1, .ordinary, saved.2.2⟩

/-- The checkpoint without the specialization mode can answer every permitted follow-up
by restoring the ordinary machine. It is sufficient, not asserted to be minimal. -/
def checkpointRealization (scope : Scope steps) : (family (execute world) (observation report) scope).ReadoutRealization checkpoint :=
  (family (execute world) (observation report) scope).readoutRealizationOfSection checkpoint restore
    (fun ⟨_before, _live, _packet⟩ => rfl)
    (fun _ _ same => contextual_of_checkpoint world report same)

end Context

end Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory
