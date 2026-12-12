module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedAsks

/-!
# Which edits affect a compiled question?

An undefined head is still a dependency. Here the question looks through one scoped alias before
reading a definition. An unrelated edit keeps the cached failure; defining the head or giving it
an alias to an existing definition invalidates that failure.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedAskExamples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation)
open VersionedValidation

/-- The scoped equation cell, the cold head, the warm head, and an unrelated head. -/
abbrev Key := Fin 4

def theory : Key → List Nat
  | 0 => []
  | 1 => []
  | 2 => [11]
  | 3 => [99]

def history (changed : Key) (value : List Nat) : History 1 Key (List Nat) :=
  fun snapshot => if snapshot.val = 0 then theory else Function.update theory changed value

/-- For head `1`, the equation cell can redirect the lookup to head `2`. The argumentless
question has no answer until its head or its alias has a definition. -/
def query : Query Nat Nat Nat Nat Key (List Nat) := fun key =>
  if key.condition.name = 1 then
    .read 0 fun aliases => .read (if aliases.contains 2 then 2 else 1) .pure
  else .read 3 .pure

def matcher : Matcher Nat Nat Nat :=
  ⟨0, fun register pattern value => if pattern = value then some register else none, fun _ v => some v⟩

def table : Tabulation Nat Nat := ⟨fun _ _ value => value⟩

def question : Condition Nat Nat := ⟨11, 1, []⟩

def rule : RuleWithCondition Nat Nat :=
  ⟨⟨PUnit.unit, ⟨[], [], [], [], [11]⟩, []⟩, [question]⟩

def past : Cut 1 := 0
def now : Cut 1 := 1

def reuse (key : Key) (value : List Nat) :=
  let world := history key value
  let version := countingVersion world id
  let compiled := SpecializedAsks.compile matcher (snapshotAnswers table query (world past))
    (fun _ => true) [(rule, 0)]
  let captured := StampedAsks.capture (classOf := id) (version := version) (before := past) compiled
  captured.retain (current := now) (countingVersion_isVersioning (store := world) (cls := id)) (by decide)

def resolved (key : Key) (value : List Nat) : Option (StaticAsk Nat Nat) :=
  ((reuse key value).resolve? question 0).map Subtype.val

def actual (key : Key) (value : List Nat) : List Nat :=
  (snapshotAnswers table query (history key value now)).list question 0

theorem unrelated_edit_keeps_absence : resolved 3 [100] = some (.miss 0) ∧ actual 3 [100] = [] := by
  decide +kernel

theorem newly_defined_head_expires_absence : resolved 1 [11] = none ∧ actual 1 [11] = [11] := by
  decide +kernel

theorem alias_edit_expires_absence_without_touching_raw_head :
    resolved 0 [2] = none ∧ actual 0 [2] = [11] ∧ history 0 [2] now 1 = theory 1 := by
  decide +kernel

end Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedAskExamples
