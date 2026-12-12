module

public import Mettapedia.Machines.DeterministicTail.Ordered
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-!
# Ordered deterministic tail regions of the conditions machine

A register layout may replace the search loop when every represented store has no firing or
exactly one firing occurrence. Its arithmetic update must represent that firing's publication.
The loop returns the same store and the same ordered log. No assertion about an arbitrary store,
or about two distinct occurrences with the same result, is made by this lowering.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterTail

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation)
open Mettapedia.Machines.DeterministicTail
open FiringSchedule (Publication event)

variable {F T V B Register : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {P : List (RuleWithCondition F T)}

/-- Reference tail action from the ordinary rule evaluator. A successful transition records the
same publication used by the firing machine. -/
def sourceAction (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T)) :
    Ordered.Action (Store V) (Publication V) (Store V) := fun s =>
  match (firings M A P s).map Prod.snd with
  | [] => .inl s
  | m :: _ => .inr ((event s m).after, [event s m])

/-- This is a layout for a particular region, not a proposed replacement interpreter. The first
law checks the *whole* candidate list; a first-only witness would allow lost occurrences. -/
structure Layout (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T))
    (Register : Type) where
  store : Register → Store V
  jump : Register → Option (Register × PointedMatch V B)
  exactFirings : ∀ r, (firings M A P (store r)).map Prod.snd = (jump r).toList.map Prod.snd
  exactStore : ∀ r next m, jump r = some (next, m) → store next = publish (store r) m.base

def Layout.action (layout : Layout M A P Register) : Ordered.Action Register (Publication V) (Store V) :=
  fun r =>
    match layout.jump r with
    | none => .inl (layout.store r)
    | some (next, m) => .inr (next, [event (layout.store r) m])

theorem Layout.loop_exact (layout : Layout M A P Register) (fuel : Nat) (r : Register) :
    Ordered.loop layout.action fuel r = Ordered.run (sourceAction M A P) fuel (layout.store r) := by
  rw [Ordered.loop_exact]
  induction fuel generalizing r with
  | zero => rfl
  | succ fuel ih =>
    cases jumped : layout.jump r with
    | none => simp [Ordered.run, Layout.action, sourceAction, layout.exactFirings, jumped]
    | some pair =>
      obtain ⟨next, matched⟩ := pair
      have target : (event (layout.store r) matched).after = layout.store next :=
        (layout.exactStore r next matched jumped).symm
      simp [Ordered.run, Layout.action, sourceAction, layout.exactFirings, jumped, target, ih]

theorem sourceAction_fires (s : Store V) (next : Store V) (out : List (Publication V))
    (fires : sourceAction M A P s = .inr (next, out)) : Fires M A P s next := by
  unfold sourceAction at fires
  cases available : (firings M A P s).map Prod.snd with
  | nil => rw [available] at fires; cases fires
  | cons found rest =>
    rw [available] at fires
    cases fires
    have inSource : found ∈ (firings M A P s).map Prod.snd := by
      rw [available]
      exact List.mem_cons_self ..
    obtain ⟨f, belongs, rfl⟩ := List.mem_map.mp inSource
    exact (fires_iff M A P _ _).2 ⟨f, belongs, rfl⟩

/-! ## A counter loop on the same take, condition and make -/

namespace Countdown

inductive Slot where
  | input
  | output

abbrev Registers := Option Nat × Option Nat

def getSlot (registers : Registers) : Slot → Option Nat
  | .input => registers.1
  | .output => registers.2

def putSlot (registers : Registers) (value : Nat) : Slot → Registers
  | .input => (some value, registers.2)
  | .output => (registers.1, some value)

def matcher : Matcher Slot Nat Registers :=
  ⟨(none, none), fun registers slot value =>
    match getSlot registers slot with
    | none => some (putSlot registers value slot)
    | some old => if old = value then some registers else none,
    getSlot⟩

/-- The condition computes the predecessor. At zero it returns no candidate. -/
def answers : Answers Nat Slot Nat Registers where
  table := ⟨fun _ _ result => result⟩
  list := fun _ registers =>
    match registers.1 with
    | some (n + 1) => [n]
    | _ => []

def rule : RuleWithCondition Nat Slot :=
  ⟨⟨PUnit.unit, ⟨[.input], [], [], [], [.output]⟩, []⟩, [⟨.output, 0, [.input]⟩]⟩

structure Counter where
  value : Nat
  identity : Nat
  fresh : Nat

def asStore (r : Counter) : Store Nat := ⟨[(r.identity, r.value)], r.fresh⟩

def ready (r : Counter) (n : Nat) : PointedMatch Nat Registers :=
  ⟨⟨(some (n + 1), some n), [r.identity], [], [], [n]⟩, [n]⟩

/-- The loop holds the counter and its occurrence names in registers. Its increment in the
fresh-name register is the ordinary allocation of the new occurrence, not a reuse of the old one. -/
def jump (r : Counter) : Option (Counter × PointedMatch Nat Registers) :=
  match r.value with
  | 0 => none
  | n + 1 => some (⟨n, r.fresh, r.fresh + 1⟩, ready r n)

def layout : Layout matcher answers [rule] Counter where
  store := asStore
  jump := jump
  exactFirings := by
    rintro ⟨n, id, fresh⟩
    cases n <;> rfl
  exactStore := by
    rintro ⟨n, id, fresh⟩ next m jumped
    cases n with
    | zero => cases jumped
    | succ n =>
      cases jumped
      simp [asStore, ready, publish, Store.takeAll, Store.makeAll, Store.remove, Store.add]

def expected : Nat → List (List Nat)
  | 0 => []
  | n + 1 => [n] :: expected n

/-- A full run exists for each initial counter. The observations are descending in order, and
there is one final occurrence carrying zero, not a bag of all the old registers. -/
theorem runs_to_zero (n id fresh : Nat) :
    ∃ result, Ordered.loop layout.action (n + 1) ⟨n, id, fresh⟩ = some result ∧
      result.2.map Publication.made = expected n ∧ result.1.occurrences.map Prod.snd = [0] := by
  induction n generalizing id fresh with
  | zero => exact ⟨(asStore ⟨0, id, fresh⟩, []), rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨tail, ran, log, final⟩ := ih fresh (fresh + 1)
    rw [Ordered.loop_exact] at ran
    let r : Counter := ⟨n+1, id, fresh⟩
    refine ⟨(tail.1, event (asStore r) (ready r n) :: tail.2), ?_, ?_, final⟩
    · rw [Ordered.loop_exact]
      have edge : layout.action r = .inr (⟨n, fresh, fresh + 1⟩, [event (asStore r) (ready r n)]) := rfl
      change Ordered.run layout.action (n + 1 + 1) r = _
      rw [Ordered.run, edge]
      simp only [ran, Option.map_some, List.singleton_append]
    · change [n] :: tail.2.map Publication.made = [n] :: expected n
      rw [log]

theorem reversing_changes_the_ordered_answer : (expected 2).reverse ≠ expected 2 := by decide +kernel

end Countdown

end Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterTail
