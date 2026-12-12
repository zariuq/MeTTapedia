module

public import Mettapedia.GSLT.Dynamics.RegionRecipeComposition
public import Mettapedia.GSLT.Contracts.ObservationExecutors

/-!
# Recipes for completed data producers

Reading a first answer from data need not visit the remaining atoms.
Counting a data producer need not build its publication trace. Both
use the same source, including the final store. A producer represented
by computations does not have the data template's purity certificate.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes.ObservationRecipes

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result observe covers)
open Mettapedia.GSLT.Contracts.ObservationExecutors (Evaluation dataTemplate published perform perform_of_effectless)
open Mettapedia.Machines.AnswerCardinality (Grade Allows ofCount ofCount_sound)

inductive Producer (A S : Type) where
  | data (answers : List A)
  | computed (evaluations : List (Evaluation A S))

variable {A S : Type}

abbrev Input (A S : Type) := Producer A S × S

def evaluations : Producer A S → List (Evaluation A S)
  | .data answers => dataTemplate id answers
  | .computed steps => steps

def ordinary (input : Input A S) :
    Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace A × S :=
  (published (evaluations input.1), perform (evaluations input.1) input.2)

private theorem data_flatten (answers : List A) :
    (published (dataTemplate (S := S) id answers)).flatten = answers := by
  induction answers with
  | nil => rfl
  | cons answer tail ih =>
    change answer :: (published (dataTemplate (S := S) id tail)).flatten = answer :: tail
    rw [ih]

private theorem data_store (answers : List A) (store : S) :
    perform (dataTemplate id answers) store = store := by
  apply perform_of_effectless
  intro evaluation member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

inductive Method where
  | first | count
  deriving DecidableEq

def Method.licence : Method → Demand
  | .first => .first
  | .count => .count

/-- This reads only the list, not a trace of evaluated goals. In the first
and presence cases it inspects at most the first list constructor. -/
def firstRead (demand : Demand) (licensed : covers .first demand = true) (answers : List A) :
    Result A demand := by
  cases demand
  case first => exact answers.head?
  case presence => exact !answers.isEmpty
  case absence => exact answers.isEmpty
  all_goals cases licensed

def countRead (demand : Demand) (licensed : covers .count demand = true) (answers : List A) :
    Result A demand := by
  cases demand
  case count => exact answers.length
  case presence => exact !answers.isEmpty
  case absence => exact answers.isEmpty
  all_goals cases licensed

def Method.read (method : Method) (demand : Demand) (licensed : covers method.licence demand = true)
    (answers : List A) : Result A demand :=
  match method with
  | .first => firstRead demand licensed answers
  | .count => countRead demand licensed answers

private theorem method_exact (method : Method) (demand : Demand) (licensed : covers method.licence demand = true)
    (answers : List A) (store : S) :
    (method.read demand licensed answers, store) = (boundary ordinary demand).reference (.data answers, store) := by
  have after := data_store answers store
  have flatten := data_flatten (S := S) answers
  change (method.read demand licensed answers, store) =
    (observe demand (published (dataTemplate (S := S) id answers)), perform (dataTemplate id answers) store)
  rw [after]
  cases method <;> cases demand
  all_goals first
    | change false = true at licensed; cases licensed
    | simp [Method.read, firstRead, countRead, observe, flatten]

def dataShape (input : Input A S) : Bool :=
  match input.1 with
  | .data _ => true
  | .computed _ => false

def candidate (method : Method) (requested : Demand) (licensed : covers method.licence requested = true) :
    Candidate (boundary (ordinary (A := A) (S := S)) requested) Method where
  region :=
    { regime := method
      Artifact := Report A S requested
      attempt := fun input => match input.1 with
        | .data answers => .committed (method.read requested licensed answers, input.2)
        | .computed _ => .declined input
      decode := id
      restores := by
        rintro ⟨producer, store⟩ prior failed
        cases producer with
        | data _ => cases failed
        | computed _ => cases failed; rfl
      exact := by
        rintro ⟨producer, store⟩ artifact accepted
        cases producer with
        | data answers =>
          cases accepted
          exact method_exact method requested licensed answers store
        | computed _ => cases accepted }
  estimate input :=
    match input.1, method, requested with
    | .data answers, .count, .count => ⟨answers.length, 0⟩
    | _, _, _ => ⟨1, 0⟩
  ordinal := if method = .first then 0 else 1

def recipe (method : Method) : Recipe (ordinary (A := A) (S := S)) Method where
  licence := method.licence
  shape := dataShape
  side := fun _ => true
  grade := none
  candidate := candidate method

def atMostOne : GradeGuard (ordinary (A := A) (S := S)) where
  infer := fun input => match h : input.1 with
    | .computed _ => none
    | .data answers => some ⟨ofCount answers.length, by
        change Allows (ofCount answers.length) (published (evaluations input.1)).flatten.length
        rw [h]
        change Allows (ofCount answers.length) (published (dataTemplate (S := S) id answers)).flatten.length
        rw [data_flatten]
        exact ofCount_sound answers.length⟩
  allowed grade := grade == .zero || grade == .one || grade == .optional

namespace Examples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.ReadOnlyQuery (Program)
open Mettapedia.Machines.VersionedValidation

def fields (changed : Bool) : History 1 Bool Nat :=
  fun cut key => if cut.val = 0 then (if key then 10 else 4)
    else if key = changed then 9 else if key then 10 else 4

def inputFor (key : Bool) : Program Bool Nat (Input Nat (List Nat)) :=
  .read key fun value => .pure (.data [value, value], [])

def saved (changed key : Bool) :=
  let history := fields changed
  prepare inputFor history id (countingVersion history id) key (0 : Cut 1)

theorem unrelated_edit_retains_both_presence_choices :
    (catalogue [recipe .first, recipe .count] (saved true false) 1 .presence).length = 2 := by
  decide +kernel

theorem first_recipe_is_not_a_count :
    (catalogue [recipe .first] (saved true false) 1 .count).isEmpty = true := by
  decide +kernel

theorem stale_footprint_declines_and_fallback_reads_the_edit :
    (catalogue [recipe .first] (saved false false) 1 .first).isEmpty = true ∧
      execute [recipe .first] (saved false false) 1 .first = (some (9 : Nat), []) := by
  exact ⟨by decide +kernel, rfl⟩

theorem equal_answers_are_not_a_single_occurrence :
    atMostOne.check ordinary ((.data [4, 4], []) : Input Nat (List Nat)) = false ∧
      atMostOne.check ordinary ((.data [4], []) : Input Nat (List Nat)) = true := by
  decide +kernel

theorem write_overlap_declines_simultaneous_admission :
    ¬ Independent (saved true true) (saved true false) {false} {false} := by
  decide +kernel

theorem disjoint_writes_admit :
    Independent (saved true true) (saved true false) {true} {false} := by
  decide +kernel

private theorem true_edit_framed : ChangesWithin (fields true) id 0 1 {true} := by
  apply ChangesWithin.of_single_class
  intro i _ _ key different
  have zero : i = 0 := Subsingleton.elim _ _
  subst i
  cases key
  · exact (different rfl).elim
  · exact Finset.mem_singleton_self _

theorem disjoint_refresh_keeps_the_second_realization :
    let left := candidate (A := Nat) (S := List Nat) .count .count rfl
    let right := candidate (A := Nat) (S := List Nat) .first .first rfl
    (recipe .first).offer (saved true false) 1 .first = some right ∧
      (left.region.execute (saved true true).input, right.region.execute (saved true false).input) =
        (((2 : Nat), []), (some (4 : Nat), [])) := by
  dsimp only
  exact compose_disjoint (saved true true) (saved true false) {true} {false} disjoint_writes_admit
    (after := 1) (by decide) true_edit_framed countingVersion_isVersioning countingVersion_isExact
    (recipe .count) (recipe .first) .count .first (candidate .count .count rfl) (candidate .first .first rfl) rfl rfl

theorem conflicting_updates_are_not_order_independent :
    let state := fields true 0
    let setFour := fun field : Bool → Nat => Function.update field false 4
    let setNine := fun field : Bool → Nat => Function.update field false 9
    ¬ Independent (saved true true) (saved true false) {false} {false} ∧
      setFour (setNine state) false ≠ setNine (setFour state) false := by
  exact ⟨write_overlap_declines_simultaneous_admission, by decide +kernel⟩

def effectful : Input Nat (List Nat) :=
  (.computed [⟨[4], id⟩, ⟨[4], fun store => store ++ [9]⟩], [])

theorem computed_effects_are_not_data :
    (recipe .first).eligible effectful = false ∧ (boundary ordinary .first).reference effectful = (some 4, [9]) := by
  exact ⟨rfl, rfl⟩

end Examples

end Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes.ObservationRecipes
