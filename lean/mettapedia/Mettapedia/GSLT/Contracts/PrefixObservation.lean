module

public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.GSLT.Contracts.ObservationExecutors

/-! # Earliest exact replies to occurrence queries

A producer publishes a batch at each tick and may certify completion.
The result concerns completed traces compatible with that information.
An uncertified prefix admits every finite continuation, including an empty
continuation and another silent tick. A producer with fewer admissible runs
can qualify additional answers through its own compatibility relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Contracts.PrefixObservation

open OccurrenceObservers
open PrefixVerdicts (guaranteed)

variable {A : Type}

def Compatible (finished : Bool) (past run : Trace A) : Prop :=
  if finished then run = past else ∃ tail, run = past ++ tail

/-- Without a completion signal, the current history is itself one
possible completed run. Appending any further batches is also possible. -/
theorem guaranteed_iff_extensions {B : Type*} (observe : Trace A → B) (past : Trace A) (answer : B) :
    answer ∈ guaranteed (Compatible false) (fun run => {observe run}) past ↔
      observe past = answer ∧ ∀ tail, observe (past ++ tail) = observe past := by
  constructor
  · intro allowed
    have initial := Set.mem_singleton_iff.mp (allowed past ⟨[], (List.append_nil _).symm⟩)
    exact ⟨initial.symm, fun tail =>
      (Set.mem_singleton_iff.mp (allowed _ ⟨tail,rfl⟩)).symm.trans initial⟩
  · rintro ⟨rfl, fixed⟩ run ⟨tail,rfl⟩
    exact Set.mem_singleton_iff.mpr (fixed tail).symm

private def Fixed (d : Demand) (past : Trace A) : Prop :=
  ∀ tail, observe d (past ++ tail) = observe d past

private theorem fixed_of_determines {d e : Demand} {past : Trace A}
    (h : Determines d e) (settled : Fixed d past) : Fixed e past :=
  fun tail => h _ _ (settled tail)

private theorem timed_varies (past : Trace A) : ¬ Fixed .timed past := by
  intro h
  have longer := congrArg List.length (h [[]])
  simp [observe] at longer

private theorem count_varies (a : A) (past : Trace A) : ¬ Fixed .count past := by
  intro h
  have longer := h [[a]]
  change (past ++ [[a]]).flatten.length = past.flatten.length at longer
  simp at longer

private theorem presence_varies (a : A) {past : Trace A} (empty : past.flatten = []) :
    ¬ Fixed .presence past := by
  intro h
  have different := h [[a]]
  simp [observe, empty] at different

private theorem first_fixed {past : Trace A} (seen : past.flatten ≠ []) : Fixed .first past := by
  intro tail
  change (past ++ tail).flatten.head? = past.flatten.head?
  obtain ⟨x, xs, split⟩ := List.exists_cons_of_ne_nil seen
  simp [List.flatten_append, split]

private theorem list_empty (absent : ¬ Nonempty A) (xs : List A) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a _ => exact (absent ⟨a⟩).elim

private theorem ordered_fixed_empty (absent : ¬ Nonempty A) (past : Trace A) : Fixed .ordered past := by
  intro tail
  show (past ++ tail).flatten = past.flatten
  rw [list_empty absent (past ++ tail).flatten, list_empty absent past.flatten]

/-- The alphabet can be empty. A silent tick is still distinguishable by
a timed observer even when the producer cannot publish any occurrence. -/
def settled (d : Demand) (inhabited seen : Bool) : Bool :=
  match d with
  | .timed => false
  | .ordered | .bag | .count => !inhabited
  | .first | .presence | .absence => !inhabited || seen

private theorem settled_iff [Decidable (Nonempty A)] (d : Demand) (past : Trace A) :
    settled d (decide (Nonempty A)) (!past.flatten.isEmpty) = true ↔ Fixed d past := by
  by_cases nonempty : Nonempty A
  · obtain ⟨a⟩ := nonempty
    have nonempty : Nonempty A := ⟨a⟩
    have cannotCount (e : Demand) (det : covers e .count = true) : ¬ Fixed e past :=
      fun stable => count_varies a past (fixed_of_determines ((determines_iff _ _).mpr det) stable)
    have choose (e : Demand) (fromFirst : covers .first e = true) (toPresence : covers e .presence = true) :
        (!past.flatten.isEmpty) = true ↔ Fixed e past := by
      by_cases empty : past.flatten = []
      · have no : ¬ Fixed e past := fun stable =>
          presence_varies a empty (fixed_of_determines ((determines_iff _ _).mpr toPresence) stable)
        simp [empty, no]
      · have yes : Fixed e past := fixed_of_determines ((determines_iff _ _).mpr fromFirst) (first_fixed empty)
        simp [empty, yes]
    cases d with
    | timed => simp [settled, timed_varies]
    | ordered => simp [settled, nonempty, cannotCount .ordered rfl]
    | bag => simp [settled, nonempty, cannotCount .bag rfl]
    | count => simp [settled, nonempty, cannotCount .count rfl]
    | first => simpa [settled, nonempty] using choose .first rfl rfl
    | presence => simpa [settled, nonempty] using choose .presence rfl rfl
    | absence => simpa [settled, nonempty] using choose .absence rfl rfl
  · have stable (e : Demand) (coversIt : covers .ordered e = true) : Fixed e past :=
      fixed_of_determines ((determines_iff _ _).mpr coversIt) (ordered_fixed_empty nonempty past)
    cases d with
    | timed => simp [settled, timed_varies]
    | ordered => simp [settled, nonempty, stable .ordered rfl]
    | bag => simp [settled, nonempty, stable .bag rfl]
    | count => simp [settled, nonempty, stable .count rfl]
    | first => simp [settled, nonempty, stable .first rfl]
    | presence => simp [settled, nonempty, stable .presence rfl]
    | absence => simp [settled, nonempty, stable .absence rfl]

/-- Return the final demand value exactly when every compatible completed
trace gives that value. The outer option distinguishes waiting from a
settled first-answer query whose result is itself `none`. -/
def reply [Decidable (Nonempty A)] (d : Demand) (finished : Bool) (past : Trace A) :
    Option (Result A d) :=
  if finished || settled d (decide (Nonempty A)) (!past.flatten.isEmpty)
  then some (observe d past) else none

theorem reply_iff [Decidable (Nonempty A)] (d : Demand) (finished : Bool) (past : Trace A)
    (answer : Result A d) :
    reply d finished past = some answer ↔
      answer ∈ guaranteed (Compatible finished) (fun run => {observe d run}) past := by
  cases finished with
  | true =>
    simp [reply, guaranteed, Compatible, eq_comm]
  | false =>
    rw [guaranteed_iff_extensions]
    change _ ↔ observe d past = answer ∧ Fixed d past
    by_cases stable : Fixed d past
    · simp [reply, (settled_iff d past).mpr stable, stable]
    · have no := mt (settled_iff d past).mp stable
      simp [reply, Bool.eq_false_iff.mpr no, stable]

/-- Every early return of an executor that computes the requested result
on completed traces is included in this decision. -/
theorem accepts_executor_reply [Decidable (Nonempty A)] {State : Type} {d : Demand}
    (e : ObservationExecutors.Executor A State (Result A d))
    (correct : ∀ run, e.run run = observe d run) {past : Trace A} {answer : Result A d}
    (early : e.stopIn e.start past = some answer) : reply d false past = some answer := by
  apply (reply_iff d false past answer).mpr
  rintro run ⟨tail,rfl⟩
  exact Set.mem_singleton_iff.mpr
    ((ObservationExecutors.Executor.runFrom_append_of_stopIn early tail).symm.trans (correct _))

/-- The first k occurrences in publication order, retaining multiplicities. -/
def firstK (k : Nat) (past : Trace A) := past.flatten.take k

def replyFirstK [Decidable (Nonempty A)] (k : Nat) (finished : Bool) (past : Trace A) :
    Option (List A) :=
  if finished || decide (k ≤ past.flatten.length ∨ ¬ Nonempty A) then some (firstK k past) else none

theorem replyFirstK_iff [Decidable (Nonempty A)] (k : Nat) (finished : Bool) (past : Trace A)
    (answer : List A) :
    replyFirstK k finished past = some answer ↔
      answer ∈ guaranteed (Compatible finished) (fun run => {firstK k run}) past := by
  cases finished with
  | true => simp [replyFirstK, guaranteed, Compatible, eq_comm]
  | false =>
    rw [guaranteed_iff_extensions]
    by_cases enough : k ≤ past.flatten.length ∨ ¬ Nonempty A
    · have stable (tail : Trace A) : firstK k (past ++ tail) = firstK k past := by
        rcases enough with long | empty
        · simpa only [firstK, List.flatten_append] using
            (List.take_append_of_le_length (l₂ := tail.flatten) long)
        · simp [firstK, list_empty empty (past ++ tail).flatten, list_empty empty past.flatten]
      have read : replyFirstK k false past = some (firstK k past) := by
        simp only [replyFirstK, decide_eq_true enough, Bool.false_or, ↓reduceIte]
      simp [read, stable]
    · have changes : ¬ ∀ tail, firstK k (past ++ tail) = firstK k past := by
        intro stable
        obtain ⟨a⟩ := Classical.byContradiction fun absent => enough (Or.inr absent)
        have short : past.flatten.length < k := Nat.lt_of_not_ge fun h => enough (Or.inl h)
        have lengths := congrArg List.length (stable [[a]])
        simp only [firstK, List.length_take, List.flatten_append, List.length_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.length_singleton] at lengths
        omega
      have read : replyFirstK k false past = none := by
        simp only [replyFirstK, decide_eq_false enough, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      simp [read, changes]

section Controls
local instance : Decidable (Nonempty Nat) := isTrue ⟨0⟩
local instance : Decidable (Nonempty Empty) := isFalse fun ⟨x⟩ => nomatch x

example : reply (A := Nat) .first false [[4, 9]] = some (some 4) ∧
    reply (A := Nat) .absence false [[4, 9]] = some false ∧
    reply (A := Nat) .count false [[4, 9]] = none ∧
    reply (A := Nat) .count true [[4, 9]] = some (2 : Nat) := ⟨rfl, rfl, rfl, rfl⟩
example : reply .first false ([[]] : Trace Nat) = none ∧
    reply .first true ([[]] : Trace Nat) = some none := ⟨rfl, rfl⟩
example : reply .count false ([[]] : Trace Empty) = some (0 : Nat) ∧
    reply .timed false ([[]] : Trace Empty) = none := ⟨rfl, rfl⟩
example : replyFirstK 2 false [[4], [], [4,9]] = some [4,4] ∧
    replyFirstK (A := Nat) 3 false [[4,4]] = none ∧
    replyFirstK (A := Nat) 0 false [] = some [] := ⟨rfl, rfl, rfl⟩
end Controls

end Mettapedia.GSLT.Contracts.PrefixObservation
