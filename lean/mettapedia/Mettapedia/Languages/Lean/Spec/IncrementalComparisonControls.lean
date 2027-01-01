module

public import Mettapedia.Languages.Lean.Spec.IncrementalComparison
public import Mettapedia.Languages.Lean.Spec.OpenReuseControls

/-!
# Changes to a lookup, a tactic and a private proof

A preferred provider can appear where a search previously failed.
The new provider asks for a different tactic body. Its first answer
moves a previously checked expression past a new local assumption.
A further edit changes the result. The earlier fallback and the
private proof used by an audit have distinct dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms.Incremental.Examples

open Mettapedia.Machines ReadOnlyQuery IncrementalInspection
open Controls (small larger)

inductive Cell where
  | preferred
  | fallback
  | code
  | proof
  deriving DecidableEq

inductive Job where
  | client
  | audit
  deriving DecidableEq

def jobs : Finset Job := {.client, .audit}

def pair := together small larger

def oldGoal : Goal pair.table :=
  ⟨small, pair.left, (joint small larger).1, .bvar 1, .bvar 1⟩

def sameGoal : Goal pair.table :=
  ⟨larger, pair.right, (joint small larger).2, .bvar 2, .bvar 2⟩

def changedGoal : Goal pair.table :=
  ⟨larger, pair.right, (joint small larger).2, .bvar 0, .bvar 0⟩

def produce : Job → Program Cell (Option Bool) (Goal pair.table)
  | .client => .read .preferred fun
    | none => .read .fallback fun _ => .pure oldGoal
    | some _ => .read .code fun code =>
      .pure (if code = some true then changedGoal else sameGoal)
  | .audit => .read .proof fun _ => .pure oldGoal

def before : Cell → Option Bool
  | .preferred => none
  | _ => some false

def inserted : Cell → Option Bool
  | .preferred => some true
  | k => before k

def edited : Cell → Option Bool
  | .code => some true
  | k => inserted k

def first := fresh jobs produce before
def second := refresh produce first inserted {.preferred}
def third := refresh produce second edited {.code}

theorem addition : Edits before inserted {.preferred} := by
  intro k
  cases k <;> decide

theorem replacement : Edits inserted edited {.code} := by
  intro k
  cases k <;> decide

theorem two_edits : Describes jobs produce edited third :=
  updated jobs produce (updated jobs produce (fresh_correct jobs produce before) addition) replacement

theorem different_producers_same_call :
    affected first {.preferred} = {.client} ∧
    first.users .fallback = {.client} ∧ first.users .code = ∅ ∧
    second.users .fallback = ∅ ∧ second.users .code = {.client} ∧
    comparisons first second {.preferred} = ∅ := by decide +kernel

theorem existing_result (theory : Theory) :
    compare theory (first.results .client).answer =
      compare theory (second.results .client).answer :=
  agree theory (by decide +kernel)

theorem later_change :
    affected second {.code} = {.client} ∧ comparisons second third {.code} = {.client} ∧
    affected second {.fallback} = ∅ ∧ affected second {.proof} = {.audit} := by
  decide +kernel

/-- Two changed addresses can lead to only one affected job. -/
theorem overlapping_postings :
    (affected second {.preferred, .code}).card = 1 ∧
      (second.users .preferred).card + (second.users .code).card = 2 := by decide +kernel

end Mettapedia.Languages.Lean.Spec.OpenTerms.Incremental.Examples
