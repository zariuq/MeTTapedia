module

public import Mettapedia.Machines.HEProducerCompletion

/-!
# First-answer demand at a producer's actual return boundaries

A provider can expose several events in one indivisible advance. The
receiver can stop after that advance, but cannot undo events within it.
The offered value includes any occurrence and binding information the
receiver is entitled to observe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.PaidFirstAnswer

variable {Event Value Effect : Type}

def through (ready : Event → Bool) : List Event → List Event
  | [] => []
  | event :: rest => event :: if ready event then [] else through ready rest

/-- The producer pays a whole block before the receiver sees its offers. -/
def paid (ready : Event → Bool) : List (List Event) → List Event
  | [] => []
  | block :: rest => block ++ if block.any ready then [] else paid ready rest

private theorem through_append_miss (ready : Event → Bool) (xs ys : List Event)
    (miss : xs.any ready = false) :
    through ready (xs ++ ys) = xs ++ through ready ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hit : ready x with
    | true => simp [hit] at miss
    | false =>
      have tail : xs.any ready = false := by simpa [hit] using miss
      simp [through, hit, ih tail]

private theorem through_append_hit (ready : Event → Bool) (xs ys : List Event)
    (hit : xs.any ready = true) :
    through ready (xs ++ ys) = through ready xs := by
  induction xs with
  | nil => simp at hit
  | cons x xs ih =>
    cases here : ready x with
    | true => simp [through, here]
    | false =>
      have tail : xs.any ready = true := by simpa [here] using hit
      simp [through, here, ih tail]

theorem through_paid (ready : Event → Bool) (blocks : List (List Event)) :
    through ready (paid ready blocks) = through ready blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    cases hit : block.any ready with
    | true =>
      simpa [paid, hit] using (through_append_hit ready block rest.flatten hit).symm
    | false =>
      simp only [paid, hit, Bool.false_eq_true, ite_false, List.flatten_cons]
      rw [through_append_miss ready block (paid ready rest) hit,
        through_append_miss ready block rest.flatten hit, ih]

private theorem find_through (ready : Event → Bool) (events : List Event) :
    (through ready events).find? ready = events.find? ready := by
  induction events with
  | nil => rfl
  | cons event rest ih => cases hit : ready event <;> simp [through, hit, ih]

def wins (offer : Event → Option Value) (isError : Value → Bool) (event : Event) : Bool :=
  (offer event).any (fun value => !isError value)

/-- All paid and unvisited blocks may be flattened when computing the
*winning occurrence*. This does not authorize evaluating those blocks. -/
theorem winning_occurrence (offer : Event → Option Value) (isError : Value → Bool)
    (blocks : List (List Event)) :
    ((paid (wins offer isError) blocks).filterMap offer).find? (fun value => !isError value) =
      (blocks.flatten.filterMap offer).find? (fun value => !isError value) := by
  have same := congrArg (fun events => events.find? (wins offer isError))
    (through_paid (wins offer isError) blocks)
  simp only [find_through] at same
  rw [List.find?_filterMap, List.find?_filterMap]
  exact congrArg (·.bind offer) same

/-- Selecting by the paid prefix retains the specified fallback on real
exhaustion. A stopped producer must not use this closing operation. -/
theorem exhausted_preferred_answer (isError : Value → Bool) (values : List Value) :
    (values.find? (fun v => !isError v)).or values.head? =
      (HEProducerCompletion.reference isError true values).head? := by
  cases found : values.find? (fun v => !isError v) with
  | none =>
    have hn : values.any (fun v => !isError v) = false := by
      simpa only [found, Option.isSome_none] using
        (List.isSome_find? (xs := values) (f := fun v => !isError v)).symm
    simp [HEProducerCompletion.reference, hn]
  | some v =>
    have hy : values.any (fun v => !isError v) = true := by
      simpa only [found, Option.isSome_some] using
        (List.isSome_find? (xs := values) (f := fun v => !isError v)).symm
    simp [HEProducerCompletion.reference, found, hy]

private theorem through_prefix (ready : Event → Bool) (events : List Event) :
    through ready events <+: events := by
  induction events with
  | nil => exact List.prefix_rfl
  | cons event rest ih =>
    cases hit : ready event
    · simpa [through, hit, List.cons_prefix_iff] using ih
    · simp [through, hit, List.cons_prefix_iff]

/-- The effects paid *after* the first success but before the winning
block yields. Effects beyond that block are not needed even for this
coarse provider. -/
def overrun (ready : Event → Bool) (blocks : List (List Event)) : List Event :=
  (paid ready blocks).drop (through ready blocks.flatten).length

theorem paid_decomposes (ready : Event → Bool) (blocks : List (List Event)) :
    through ready blocks.flatten ++ overrun ready blocks = paid ready blocks := by
  have incl := through_prefix ready (paid ready blocks)
  rw [through_paid] at incl
  exact List.prefix_iff_eq_append.mp incl

/-- A correct first result does not suffice for effect-trace correctness.
The paid excess must contain no effect observed by this receiver. -/
theorem effects_exact_iff (ready : Event → Bool) (effect : Event → Option Effect)
    (blocks : List (List Event)) :
    (paid ready blocks).filterMap effect =
      (through ready blocks.flatten).filterMap effect ↔
        (overrun ready blocks).filterMap effect = [] := by
  conv_lhs => rw [← paid_decomposes ready blocks, List.filterMap_append]
  constructor
  · intro eq
    have size := congrArg List.length eq
    simpa using size
  · intro empty
    simp [empty]

/-- Source charges, not the native instructions of an implementation. -/
def charge (price : Event → Nat) (events : List Event) : Nat :=
  (events.map price).sum

theorem paid_charge (ready : Event → Bool) (price : Event → Nat)
    (blocks : List (List Event)) :
    charge price (paid ready blocks) =
      charge price (through ready blocks.flatten) + charge price (overrun ready blocks) := by
  conv_lhs => rw [← paid_decomposes ready blocks]
  simp [charge]

/-- The observer can distinguish an otherwise silent overrun by choosing
the exact cost of the successful prefix as its allowance. -/
theorem budgets_exact_iff (ready : Event → Bool) (price : Event → Nat)
    (blocks : List (List Event)) :
    (∀ budget, charge price (paid ready blocks) ≤ budget ↔
      charge price (through ready blocks.flatten) ≤ budget) ↔
        charge price (overrun ready blocks) = 0 := by
  have split := paid_charge ready price blocks
  constructor
  · intro agrees
    have atPrefix := (agrees (charge price (through ready blocks.flatten))).mpr (Nat.le_refl _)
    omega
  · intro noExtra budget
    rw [split, noExtra, Nat.add_zero]

theorem observed_paid_prefix_exact_iff (ready : Event → Bool) (price : Event → Nat)
    (effect : Event → Option Effect) (blocks : List (List Event)) :
    ((paid ready blocks).filterMap effect =
      (through ready blocks.flatten).filterMap effect ∧
      ∀ budget, charge price (paid ready blocks) ≤ budget ↔
        charge price (through ready blocks.flatten) ≤ budget) ↔
      ((overrun ready blocks).filterMap effect = [] ∧
        charge price (overrun ready blocks) = 0) := by
  rw [effects_exact_iff, budgets_exact_iff]

def offer : Sum Nat String → Option Nat
  | .inl n => some n
  | .inr _ => none

def effect : Sum Nat String → Option String
  | .inl _ => none
  | .inr msg => some msg

def ready := wins offer (· == 0)

theorem separate_yields_skip_later_body :
    (paid ready [[.inr "error-prefix", .inl 0],
      [.inr "success-body", .inl 1], [.inr "later-body", .inl 1]]).filterMap effect =
      ["error-prefix", "success-body"] := by decide

theorem grouped_effect_is_not_retractable :
    let blocks := [[Sum.inr "error-prefix", Sum.inl 0],
      [Sum.inr "success-body", Sum.inl 1, Sum.inr "later-body", Sum.inl 1]]
    ((paid ready blocks).filterMap offer).find? (· != 0) = some 1 ∧
      (overrun ready blocks).filterMap effect = ["later-body"] := by
  decide

inductive Metered where
  | print (message : String)
  | deliver (answer : Nat)
  | search (units : Nat)

def meteredAnswer : Metered → Option Nat
  | .deliver n => some n
  | _ => none

def meteredEffect : Metered → Option String
  | .print msg => some msg
  | _ => none

def meteredPrice : Metered → Nat
  | .search units => units
  | _ => 1

theorem singleton_and_quiet_tail_do_not_license_paid_completion :
    let isReady := wins meteredAnswer (· == 0)
    let block := [Metered.print "reached", .deliver 17, .search 9]
    let blocks := [block]
    block.filterMap meteredAnswer = [17] ∧
      (paid isReady blocks).filterMap meteredEffect =
        (through isReady blocks.flatten).filterMap meteredEffect ∧
      charge meteredPrice (through isReady blocks.flatten) ≤ 2 ∧
      ¬ charge meteredPrice (paid isReady blocks) ≤ 2 := by decide

theorem zero_priced_bookkeeping_preserves_observations :
    let isReady := wins meteredAnswer (· == 0)
    let blocks := [[Metered.print "reached", .deliver 17, .search 0]]
    (paid isReady blocks).filterMap meteredEffect =
      (through isReady blocks.flatten).filterMap meteredEffect ∧
      ∀ budget, charge meteredPrice (paid isReady blocks) ≤ budget ↔
        charge meteredPrice (through isReady blocks.flatten) ≤ budget := by
  dsimp only
  apply (observed_paid_prefix_exact_iff _ _ _ _).mpr
  decide

end Mettapedia.Machines.StoreAndDemand.PaidFirstAnswer
