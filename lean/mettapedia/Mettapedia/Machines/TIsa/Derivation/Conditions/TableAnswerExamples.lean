module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableAnswers
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows
public import Mettapedia.Machines.TIsa.Derivation.Conditions.PendingObservation

/-! Examples of multiplicity, refusal, and first-answer sensitivity for tabled conditions. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableAnswerExamples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition Tabulation)
open NamesOnTheStep (Expr)
open AnswerTable
open Rows (Bindings matcher)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (observe atFuel)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- There are two proofs of key `0`. The second key uses it independently twice. -/
def product : List (Clause 2) := [⟨0, []⟩, ⟨0, []⟩, ⟨1, [0, 0]⟩]

theorem four_occurrences : TableAnswers.completedReply product 2 [1] (fun _ => 7) = some [7, 7, 7, 7] := by
  decide +kernel

theorem count_without_expansion : TableAnswers.total [1] (counts product 2) = 4 := by decide +kernel

theorem not_yet_a_reply : TableAnswers.completedReply product 1 [1] (fun _ => 7) = none := by
  decide +kernel

def stopsEmpty : List (Clause 2) := []

theorem complete_absence_is_a_reply : TableAnswers.completedReply stopsEmpty 0 [1] (fun _ => 7) = some [] := by
  decide +kernel

/-- Record the chosen value in the first-order binding used by the make. -/
def chosen : Condition Nat RTm := ⟨.var 0, 1, []⟩

def table : Tabulation Nat RTm := ⟨fun _ _ output => output⟩

def candidates (rows : List Expr) : List (PointedMatch Expr Bindings) :=
  let service : Answers Nat RTm Expr Bindings := ⟨table, fun _ _ => rows⟩
  let goals : List (Goal Nat RTm) := [.condition chosen, .determinate (.produce (.var 0))]
  Conditions.solve matcher service ⟨[], 0⟩ goals (PointedMatch.start matcher)

def candidateTrace (rows : List Expr) : List (List Expr) :=
  (candidates rows).map (fun m => m.base.made)

def forward : List (List Expr) := candidateTrace [.sym 7, .sym 8]
def backward : List (List Expr) := candidateTrace [.sym 8, .sym 7]

/-- Grouping may permute the prospective productions. A one-step observer of the candidate
stream can distinguish them; neither equal counts nor equal bags licenses that replacement. -/
theorem reordered_replies_change_first_and_timing :
    observe .count forward = observe .count backward ∧
    observe .bag forward = observe .bag backward ∧
    observe .first forward ≠ observe .first backward ∧
    observe .ordered forward ≠ observe .ordered backward ∧ atFuel 1 forward ≠ atFuel 1 backward := by
  decide +kernel

open PendingObservation

def noQueries : Answers Nat RTm Expr Bindings := ⟨table, fun _ _ => []⟩

def keepSevens : Action Nat RTm Expr .openSearch .openSearch :=
  .refine ⟨[], 0⟩ [.determinate (.check (.equal (.var 0) (Rows.toGround (.sym 7)).toTerm))]

def leftMatches := candidates [.sym 7, .sym 7]
def rightMatches := candidates [.sym 7, .sym 8]

theorem guard_distinguishes_same_count : leftMatches.length = rightMatches.length ∧
    (execute matcher noQueries keepSevens leftMatches).length = 2 ∧
    (execute matcher noQueries keepSevens rightMatches).length = 1 := by
  decide +kernel

theorem count_is_not_a_resumable_readout :
    ¬ (contextual matcher noQueries .openSearch).SupportsReadout List.length := by
  let _ : Quiver Scope := ⟨Action Nat RTm Expr⟩
  intro ⟨reader⟩
  let check : (contextual matcher noQueries .openSearch).Policy :=
    ⟨.openSearch, Quiver.Path.cons .nil keepSevens, ()⟩
  have left := reader.agrees check leftMatches
  have right := reader.agrees check rightMatches
  change _ = (execute matcher noQueries keepSevens leftMatches).length at left
  change _ = (execute matcher noQueries keepSevens rightMatches).length at right
  rw [guard_distinguishes_same_count.1, guard_distinguishes_same_count.2.1] at left
  rw [guard_distinguishes_same_count.2.2] at right
  exact (by decide : (2 : Nat) ≠ 1) (left.symm.trans right)

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableAnswerExamples
