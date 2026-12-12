module

public import Mettapedia.GSLT.Compilation.EvaluationGroundRules

/-! # Rechecking the native outcome and its work boundary

A complete ground set-store run returns one closed store. A work cut in
this interpretation returns no outcome. The executable rechecker reads
the same physical rules and validates the store as a set along with the
reported paid inspections.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.GroundRules
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationLocalWords.FiniteRounds (Meter)

def natural : Atom → Option Nat
  | .grounded (.int (.ofNat n)) => some n
  | _ => none

def readMeter (forms : List Atom) (budget : Nat) : Except String Meter := do
  let .expression (.symbol "interpretation" :: fields) :: rest := forms
    | throw "expected a native interpretation"
  let flag := fun key value => Atom.expression [.symbol key,.symbol value]
  let interpretation := [flag "version" "tcalc@0.1",flag "step" "every",flag "ask" "after-tells",
    flag "store" "set",flag "region" "all",flag "matches" "symmetric",flag "solver" "mgu-first-order",
    flag "observe" "outcomes",.expression [.symbol "budget",.grounded (.int (.ofNat budget))],flag "backend" "c"]
  unless fields.Perm interpretation do throw "the native run changed its interpretation or work budget"
  let (outcome,metrics) ← match rest with
    | [metrics] => pure (none,metrics)
    | [.expression (.symbol "outcome" :: rows),metrics] => pure (some rows,metrics)
    | _ => throw "expected at most one final snapshot and one work report"
  let .expression [.symbol "explored",.expression [.symbol "states",n],.expression [.symbol "work",w],
      .expression [.symbol "finished",.grounded (.bool done_)],.expression [.symbol "cycle",.grounded (.bool false)]] := metrics
    | throw "unexpected native work report"
  let some states := natural n | throw "invalid state count"
  let some work := natural w | throw "invalid work count"
  unless done_ = outcome.isSome do throw "the completion flag disagrees with publication"
  return ⟨states,work,outcome⟩

def sameOutcome (a b : Option (List Atom)) : Bool :=
  match a,b with
  | none,none => true
  | some xs,some ys => decide (xs.Perm ys)
  | _,_ => false

def Program.checkMeter (p : Program) (receipt : Meter) : Bool :=
  let expected := p.meter
  receipt.states == expected.states && receipt.work == expected.work && sameOutcome receipt.outcome expected.outcome

theorem Program.checked_cut (p : Program) (receipt : Meter) (ok : p.checkMeter receipt = true)
    (open_ : receipt.outcome = none) : p.meter.outcome = none ∧ receipt.work = p.meter.work := by
  simp only [Program.checkMeter,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨_,work'⟩,same⟩ := ok
  rw [open_] at same
  cases h : p.meter.outcome <;> simp_all [sameOutcome]

theorem Program.checked_outcome (p : Program) (good : p.checked = true) (receipt : Meter)
    (ok : p.checkMeter receipt = true) {rows : List Atom} (published : receipt.outcome = some rows) :
    (∃ n < p.budget, set rows = rounds p.rules (set p.initial) n ∧ round p.rules (set rows) = set rows) ∧
      receipt.work = p.meter.work := by
  simp only [Program.checkMeter,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨_,work⟩,same⟩ := ok
  rw [published] at same
  cases h : p.meter.outcome with
  | none => simp [sameOutcome,h] at same
  | some xs =>
    have permutation : rows.Perm xs := by simpa [sameOutcome,h] using same
    have sameStore : set rows = set xs := by ext a; exact permutation.mem_iff
    rw [sameStore]
    exact ⟨p.closed_outcome good h,work⟩

/-- Once a program returns an outcome, the first closing inspection
determines the exact work threshold. Every smaller budget spends its
allowance without publishing a store, while larger budgets report the
same store and cost. -/
theorem Program.work_threshold (p : Program) {rows : List Atom} (done_ : p.meter.outcome = some rows) :
    ∃ k < p.budget,
      (∀ b ≤ k, ({p with budget := b} : Program).meter = ⟨b+1,b,none⟩) ∧
      (∀ b, k < b → ({p with budget := b} : Program).meter = ⟨k+1,k+1,some rows⟩) := by
  open EvaluationLocalWords.FiniteRounds in
  obtain ⟨k,limit,last,first,contents⟩ := Observer.outcome_iff.mp done_
  refine ⟨k,limit,?_,?_⟩
  · intro b before_
    exact EvaluationLocalWords.FiniteRounds.Observer.exhausted (fun j inside => first j (inside.trans_le before_))
  · intro b after_
    have paid : k+1+(b-(k+1)) = b := by omega
    rw [contents]
    change EvaluationLocalWords.FiniteRounds.Observer.run _ [] b _ = _
    rw [← paid]
    exact EvaluationLocalWords.FiniteRounds.Observer.finishes first last _

end Mettapedia.GSLT.Compilation.GroundRules
