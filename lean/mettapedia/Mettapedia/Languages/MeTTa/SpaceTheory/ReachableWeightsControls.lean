module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeightsFacts
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeightsQuery

/-!
# An unchanged weighted head with a changing admission test

For this reading, a guard asks for one direct type assignment. Adding a
single assignment changes the weighted answer without changing the
weighted posting list. Its extra cost is charged to the nested read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Reachable (Bucket read indexedPrice charge Outside)
open ProfiledRuleReads (RuleForms)
open WeightedAnswerAlgebra (Ans)
open Atoms (Content)

def subject : Atom := .symbol "Ada"
def license : Atom := .symbol "Allowed"
def permission : Atom := (Content.assignment subject license).syntax
def request : Atom := .expression [.symbol "coin"]
def value : Atom := .symbol "heads"
def grade : Atom := .grounded (.int 2)
def row : Atom := Facts.write request value grade .weighted (some subject)

def admitted : Query.Generator Nat (Atom × Atom) String := fun x =>
  .read (.rows (.judgment subject)) fun
    | .rows rights =>
        .pure (.done (Facts.read? request
          (fun t => decide ((Content.assignment t license).syntax ∈ rights)) x).toList)
    | .classOf _ => .pure (.failed "Expected a list of declarations")

def amount (pair : Atom × Atom) := Facts.count pair.2

noncomputable def emit (pair : Atom × Atom) : Ans Nat Atom := Ans.pure pair.1

theorem grant_changes (f : RuleForms) :
    let key := Bucket.weights f "coin"
    let ask := Query.lookup key admitted amount emit
    Outside [row] [permission] (.rows key) ∧
      (run (read [row]) ask).answer = .done 0 ∧
      (run (read [row, permission]) ask).answer = .done (Finsupp.single value 2) ∧
      charge ask [row] indexedPrice = 3 ∧ charge ask [row, permission] indexedPrice = 4 := by
  intro key ask
  have yes : key.accepts row = true :=
    Facts.selected f "coin" [] value grade .weighted (some subject)
  have miss : key.accepts permission = false := rfl
  have one : [row].filter key.accepts = [row] := by simp [yes]
  have two : [row, permission].filter key.accepts = [row] := by simp [yes, miss]
  have before : Query.Finished [row] admitted ([row].filter key.accepts) (fun _ => []) := by
    rw [one]
    intro x h
    obtain rfl := List.mem_singleton.mp h
    rfl
  have after : Query.Finished [row, permission] admitted ([row, permission].filter key.accepts)
      (fun _ => [(value, grade)]) := by
    rw [two]
    intro x h
    obtain rfl := List.mem_singleton.mp h
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Reachable.Outside, miss]
  · refine (Query.done_iff ..).mpr ⟨_, before, ?_⟩
    rw [one, Query.contributions, answers_cons, answers_nil, GradedWhere.gmatch_pure]
    change 0 = Ans.bind (GradedWhere.plain (0 : Multiset (Atom × Atom))) _ + 0
    simp
  · refine (Query.done_iff ..).mpr ⟨_, after, ?_⟩
    rw [two, Query.contributions, answers_cons, answers_nil, GradedWhere.gmatch_pure]
    change _ = Ans.bind (GradedWhere.plain ((value, grade) ::ₘ (0 : Multiset (Atom × Atom)))) _ + 0
    rw [GradedWhere.plain_cons, GradedWhere.plain_zero, add_zero, add_zero, Ans.pure_bind]
    simp [emit, Ans.pure, Finsupp.smul_single]
    rfl
  · unfold ask
    rw [Query.indexed_charge _ _ _ _ _ before, one]
    rfl
  · unfold ask
    rw [Query.indexed_charge _ _ _ _ _ after, two]
    rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights.Controls
