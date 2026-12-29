module

public import Mettapedia.OSLF.MeTTaIL.ArgumentSpines
public import Mettapedia.OSLF.MeTTaIL.PassageCollections

/-!
# Separating examples for dependency calculations

Two swaps cancel. Leaving the nearest binder is safe at exactly the
occurrences independent of it. One repeated input argument blocks a
recovery, while repeating an argument in the result can be meaningful.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies.Controls

open Syntax Match RuleBinding ReferenceStep

def person : TypeExpr := .base "Person"
def two := [person, person]
def straight : List Pattern := [.bvar 0, .bvar 1]
def exchanged : List Pattern := [.bvar 1, .bvar 0]
def duplicate : List Pattern := [.bvar 0, .bvar 0]

def cancelled : Passage := .apply two 2 exchanged 2 exchanged 0
def swapped : Passage := .apply two 2 exchanged 2 straight 0
def shorten : Passage := .apply [person] 2 [.bvar 1] 1 [.bvar 0] 0
def blocked : Passage := .apply two 2 duplicate 2 exchanged 0
def copied : Passage := .apply two 2 straight 2 duplicate 0

theorem cancelled_all : ∀ t, cancelled.act t = some t := by
  intro t
  rw [(transports_iff cancelled 2 2).mp (by decide) t]
  simp [moveBVars, Substitution.liftBVars_zero]

theorem shorten_all : ∀ t, shorten.act t = moveBVars 2 1 t :=
  (transports_iff shorten 2 1).mp (by decide)

theorem role_matters : transports swapped 2 2 = false := by decide
theorem nearest_blocked : shorten.act (.bvar 0) = none := by decide
theorem discard_unused : shorten.act (.bvar 1) = some (.bvar 0) := by decide
theorem ambient_preserved :
    shorten.act (.lambda none (.bvar 3)) = some (.lambda none (.bvar 2)) := by decide
theorem repeated_output :
    copied.act (.collection .hashBag straight none) = some (.collection .hashBag duplicate none) := by decide

/-- No member asks for the malformed input spine. Moving the entire
empty collection still checks that spine. -/
theorem empty_input_separates :
    ([] : List Pattern).mapM blocked.act = some [] ∧
      blocked.act (.collection .vec [] none) = none ∧ ¬ ready blocked := by decide

theorem conflict_visible :
    moveConflict 2 2 (.lambda none (.bvar 2))
      (occurrenceAssignment 2 2 exchanged) (occurrenceAssignment 2 2 straight) = some 1 := by decide

/-- A second observation is needed in addition to testing individual
indices. Both passages require a context reaching the third slot. -/
def highLeft : Passage := .apply [person] 1 [.bvar 0] 1 [.bvar 2] 0
def highRight : Passage := .apply [person] 1 [.bvar 0] 1 [.apply "mark" [.bvar 2]] 0

theorem same_on_variables (i : ℕ) : highLeft.act (.bvar i) = highRight.act (.bvar i) := by
  have a : analyse highLeft = some (Analysis.applying 1 1 [0] [.bvar 2] 0) := by rfl
  have b : analyse highRight = some (Analysis.applying 1 1 [0] [.apply "mark" [.bvar 2]] 0) := by rfl
  rw [← analyse_exact, ← analyse_exact highRight, a, b]
  cases i with
  | zero => rfl
  | succ i =>
    change (Analysis.applying _ _ _ _ _).act _ = (Analysis.applying _ _ _ _ _).act _
    rw [Analysis.act, Analysis.act]
    change (if 3 ≤ i + 1 + 1 then (application 1 1 [0] [.bvar 2]).act (.bvar (i+1)) else none) =
      (if 3 ≤ i + 1 + 1 then (application 1 1 [0] [.apply "mark" [.bvar 2]]).act (.bvar (i+1)) else none)
    rw [application_ambient _ _ (by omega), application_ambient _ _ (by omega)]

def separating : Pattern := .collection .vec [.bvar 3, .bvar 0] none

theorem needs_pair : difference highLeft highRight = some separating := by decide

theorem pair_differs : highLeft.act separating ≠ highRight.act separating :=
  difference_some needs_pair

/-- A declaration addresses two different arguments of the same
premise. Both occurrences are at the rest slot after zero members. -/
def template : Pattern := .multiLambda 2 [] (.collection .hashBag [] (some "votes"))

def spec : RuleBindingSpec where
  dependencies := [("votes",two)]
  occurrences := [
    ⟨"votes", .left, [0,0], exchanged⟩,
    ⟨"votes", .premise 0 0 0, [0,0], exchanged⟩,
    ⟨"votes", .premise 0 0 1, [0,0], straight⟩,
    ⟨"votes", .right, [0,0], straight⟩]

def rule : RewriteRule where
  name := "Exchange"
  typeContext := [("votes", .collection .hashBag person)]
  premises := [.relationQuery "compare" [template, template]]
  left := template
  right := template
  bindings := some spec

def frame : Frame := ⟨template, Address.start rule, 0⟩

def first : Pattern := .collection .hashBag [.bvar 0, .bvar 0, .bvar 1] none
def second : Pattern := .collection .hashBag [.bvar 1, .bvar 1, .bvar 0] none
def replies : Bindings := [("votes",first)]

theorem addresses : admittedFor rule spec = true := by decide
theorem first_port_exact : ArgumentSpines.active frame template "votes" [0,0] 2 0 = true := by decide
theorem second_port_needs_exchange :
    ArgumentSpines.active frame template "votes" [0,0] 2 1 = false := by decide

theorem both_ports :
    frame.instantiate 0 replies [] 0 template = some (.multiLambda 2 [] first) ∧
    frame.instantiate 1 replies [] 0 template = some (.multiLambda 2 [] second) ∧
    frame.finish replies [] 0 template = some (.multiLambda 2 [] second) ∧
    applyBindingsMoved? template replies 0 template = some (.multiLambda 2 [] first) := by decide

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies.Controls
