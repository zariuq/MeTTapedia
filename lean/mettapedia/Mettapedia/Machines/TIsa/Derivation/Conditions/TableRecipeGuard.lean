module

public import Mettapedia.Machines.Specialization.ObservedPrefix
public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableWork
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableRetention

/-!
# A table recipe must witness reuse and bound its work

The conditions machine records an entered ask only when it executes that
transition. Keys use the actual captured bindings and the chosen scope.
A hit needs an earlier executed variant, not another spelling of the
current state. The work gate includes a full probe of the earlier log
as an upper bound, plus setup and the per-use table charges.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuard

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand covers)
open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open FirstOrderTerms (Bindings)
open ScopedCallTable (Request Same match? match_iff)
open Mettapedia.Machines.MachineCore.ObservedPrefix (Cursor)

variable {σ : LPSignature} {F V Scope : Type}
  [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq V] [DecidableEq F] [DecidableEq Scope]

abbrev State (σ : LPSignature) (F V : Type) := Config F (Term σ) V (Bindings σ)

def asked (scope : State σ F V → Scope) (state : State σ F V) : Option (Request σ Scope F) :=
  match state with
  | .solve _ _ (.condition condition :: _) m _ _ =>
    some (Request.ofCondition (scope state) condition m.base.bindings)
  | _ => none

variable (M : Matcher (Term σ) V (Bindings σ)) (A : Answers F (Term σ) V (Bindings σ))
  (P : List (RuleWithCondition F (Term σ))) (scope : State σ F V → Scope) (entry : State σ F V)

abbrev Calls := Cursor (core M A P) (asked scope) entry

section Repeat

def repeated (previous : List (Request σ Scope F)) (current : Request σ Scope F) : Bool :=
  previous.any fun earlier => (match? earlier current).isSome

theorem repeated_iff (previous : List (Request σ Scope F)) (current : Request σ Scope F) :
    repeated previous current = true ↔ ∃ earlier ∈ previous, Same earlier current := by
  simp only [repeated, List.any_eq_true]
  constructor
  · rintro ⟨earlier, member, hit⟩
    exact ⟨earlier, member, (match_iff _ _).mp (Option.isSome_iff_exists.mp hit)⟩
  · rintro ⟨earlier, member, same⟩
    exact ⟨earlier, member, Option.isSome_iff_exists.mpr ((match_iff _ _).mpr same)⟩

end Repeat

structure Budget where
  prices : TableWork.Prices
  factor : Nat
  probe : Nat

def Budget.check (budget : Budget) (earlier : Nat) : Bool :=
  let p := budget.prices
  decide (earlier * budget.probe + p.tableSetup + (p.validate + p.lookup + p.output) ≤
    budget.factor * (p.ordinarySearch + p.output))

def Budget.charged (budget : Budget) (earlier runs : Nat) : Nat :=
  earlier * budget.probe + (TableWork.tabled budget.prices runs).work

/-- This is a work bound in the stated price model, not a latency bound.
More uses do not amortize a per-use charge that was omitted from the guard. -/
theorem Budget.work_le (budget : Budget) (earlier runs : Nat) (atLeastOne : 1 ≤ runs)
    (guard : budget.check earlier = true) :
    budget.charged earlier runs ≤ budget.factor * (TableWork.plain budget.prices runs).work := by
  have accepted := of_decide_eq_true guard
  let p := budget.prices
  let setup := earlier * budget.probe + p.tableSetup
  let rate := p.validate + p.lookup + p.output
  have paid : setup ≤ runs * setup := by
    simpa using Nat.mul_le_mul_right setup atLeastOne
  change earlier * budget.probe + (p.tableSetup + runs * rate) ≤
    budget.factor * (runs * (p.ordinarySearch + p.output))
  rw [← Nat.add_assoc]
  calc
    setup + runs * rate ≤ runs * setup + runs * rate := Nat.add_le_add_right paid _
    _ = runs * (setup + rate) := (Nat.mul_add _ _ _).symm
    _ ≤ runs * (budget.factor * (p.ordinarySearch + p.output)) :=
      Nat.mul_le_mul_left runs accepted
    _ = _ := by ac_rfl

variable {M A P scope entry}

def eligible (budget : Budget) (demand : Demand) (cursor : Calls M A P scope entry) : Bool :=
  match asked scope cursor.state with
  | none => false
  | some query => (covers .count demand && budget.check cursor.events.length) && repeated cursor.events query

theorem eligible_witness (budget : Budget) (demand : Demand) (cursor : Calls M A P scope entry)
    (admitted : eligible budget demand cursor = true) :
    covers .count demand = true ∧
      (∀ runs, 1 ≤ runs →
        budget.charged cursor.events.length runs ≤ budget.factor * (TableWork.plain budget.prices runs).work) ∧
      ∃ query earlier before next, asked scope cursor.state = some query ∧
        Same earlier query ∧ asked scope before = some earlier ∧
        (core M A P).Steps entry before ∧ (core M A P).step before = some next ∧
        (core M A P).Steps next cursor.state := by
  cases current : asked scope cursor.state with
  | none => simp [eligible, current] at admitted
  | some query =>
    simp only [eligible, current] at admitted
    obtain ⟨preliminary, seen⟩ := Bool.and_eq_true_iff.mp admitted
    obtain ⟨licensed, budgeted⟩ := Bool.and_eq_true_iff.mp preliminary
    obtain ⟨earlier, inLog, variant⟩ := (repeated_iff _ _).mp seen
    obtain ⟨before, next, reach, fired, observed, onward⟩ := cursor.reached.event_of_edge inLog
    exact ⟨licensed, fun runs positive => budget.work_le _ runs positive budgeted,
      query, earlier, before, next, rfl, variant, observed, reach, fired, onward⟩

theorem order_demands_decline (budget : Budget) (cursor : Calls M A P scope entry) :
    eligible budget .first cursor = false ∧ eligible budget .ordered cursor = false ∧
      eligible budget .timed cursor = false := by
  cases h : asked scope cursor.state <;> simp [eligible, h, covers]

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuard
