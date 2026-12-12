module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Work settlement for a streamed receipt

The producer finishes within its own allowance even if the receiving check
stops. The receiving meter includes both kinds of work. Only a completed
source receipt can settle the provisional receiving meter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.ReceiptBudget

inductive Charge where
  | produce (units : Nat)
  | verify (units : Nat)

def Charge.source : Charge → Nat
  | .produce n => n
  | .verify _ => 0

def Charge.total : Charge → Nat
  | .produce n | .verify n => n

def within (allowance : Nat) (used : Nat) : Option Nat :=
  if used ≤ allowance then some used else none

def spend (allowance : Nat) (used : Option Nat) (units : Nat) : Option Nat :=
  used.bind fun n => within allowance (n + units)

theorem spend_within (allowance used units : Nat) :
    spend allowance (within allowance used) units = within allowance (used + units) := by
  by_cases admissible : used ≤ allowance
  · simp [spend, within, admissible]
  · have combined : ¬ used + units ≤ allowance := by omega
    simp [spend, within, admissible, combined]

structure Meter where
  source : Option Nat
  trial : Option Nat

def Meter.advance (allowance : Nat) (meter : Meter) (charge : Charge) : Meter :=
  ⟨spend allowance meter.source charge.source, spend allowance meter.trial charge.total⟩

def run (allowance : Nat) (charges : List Charge) : Meter :=
  charges.foldl (Meter.advance allowance) ⟨some 0, some 0⟩

private theorem run_from (allowance source trial : Nat) (charges : List Charge) :
    charges.foldl (Meter.advance allowance) ⟨within allowance source, within allowance trial⟩ =
      ⟨within allowance (source + (charges.map Charge.source).sum),
       within allowance (trial + (charges.map Charge.total).sum)⟩ := by
  induction charges generalizing source trial with
  | nil => simp
  | cons charge rest ih =>
    simp only [List.foldl_cons, Meter.advance, spend_within]
    rw [ih]
    simp [Nat.add_assoc]

theorem run_exact (allowance : Nat) (charges : List Charge) :
    run allowance charges = ⟨within allowance (charges.map Charge.source).sum,
                            within allowance (charges.map Charge.total).sum⟩ := by
  simpa [run, within, Nat.zero_le] using run_from allowance 0 0 charges

inductive Phase where
  | producer
  | receiver
  deriving DecidableEq

inductive Verdict (Evidence : Type) where
  | exhausted (phase : Phase) (producerWork : Nat)
  | unavailable (producerWork : Nat)
  | refused (producerWork totalWork : Nat)
  | checked (evidence : Evidence) (producerWork totalWork : Nat)
  deriving DecidableEq

def settle {Evidence : Type} (allowance : Nat) (meter : Meter)
    (complete : Bool) (candidate : Option Evidence) : Verdict Evidence :=
  match meter.source with
  | none => .exhausted .producer allowance
  | some source =>
    if !complete then .unavailable source
    else match meter.trial with
    | none => .exhausted .receiver source
    | some total => match candidate with
      | none => .refused source total
      | some evidence => .checked evidence source total

/-- Compute the sequential observation using the full producer charge
before considering the receiving charge or the receiving verdict. -/
def staged {Evidence : Type} (allowance source total : Nat) (complete : Bool)
    (candidate : Option Evidence) : Verdict Evidence :=
  if source > allowance then .exhausted .producer allowance
  else if !complete then .unavailable source
  else if total > allowance then .exhausted .receiver source
  else match candidate with
  | none => .refused source total
  | some evidence => .checked evidence source total

theorem settle_eq_staged {Evidence : Type} (allowance : Nat) (charges : List Charge)
    (complete : Bool) (candidate : Option Evidence) :
    settle allowance (run allowance charges) complete candidate =
      staged allowance (charges.map Charge.source).sum (charges.map Charge.total).sum complete candidate := by
  rw [run_exact]
  by_cases source : (charges.map Charge.source).sum ≤ allowance
  · by_cases total : (charges.map Charge.total).sum ≤ allowance
    · simp [settle, staged, within, source, total, Nat.not_lt_of_ge]
    · simp [settle, staged, within, source, total, Nat.not_lt_of_ge, Nat.lt_of_not_ge total]
  · simp [settle, staged, within, source, Nat.lt_of_not_ge source]

theorem settle_permutation {Evidence : Type} {first second : List Charge} (perm : first.Perm second)
    (allowance : Nat) (complete : Bool) (candidate : Option Evidence) :
    settle allowance (run allowance first) complete candidate =
      settle allowance (run allowance second) complete candidate := by
  rw [settle_eq_staged, settle_eq_staged, (perm.map Charge.source).sum_eq, (perm.map Charge.total).sum_eq]

theorem checked_iff {Evidence : Type} (allowance : Nat) (charges : List Charge)
    (complete : Bool) (candidate : Option Evidence) (evidence : Evidence) (source total : Nat) :
    settle allowance (run allowance charges) complete candidate = .checked evidence source total ↔
      complete = true ∧ candidate = some evidence ∧ source = (charges.map Charge.source).sum ∧
        total = (charges.map Charge.total).sum ∧ total ≤ allowance := by
  have charged : (charges.map Charge.source).sum ≤ (charges.map Charge.total).sum := by
    induction charges with
    | nil => simp
    | cons charge rest ih => cases charge <;> simp [Charge.source, Charge.total] <;> omega
  rw [settle_eq_staged]
  by_cases producer : (charges.map Charge.source).sum > allowance
  · simp [staged, producer]
    omega
  by_cases aggregate : (charges.map Charge.total).sum > allowance
  · cases complete <;> simp [staged, producer, aggregate]; omega
  have withinLimit : (charges.map Charge.total).sum ≤ allowance := by omega
  cases complete <;> cases candidate <;> simp [staged, producer, aggregate, eq_comm]; omega

example : settle 3 (run 3 [.produce 2, .verify 3, .produce 2]) true (none : Option Unit) =
    .exhausted .producer 3 := by decide

example : settle 3 (run 3 [.produce 2, .verify 3]) false (none : Option Unit) =
    .unavailable 2 := by decide

theorem trial_alone_insufficient :
    let first := run 2 [.produce 1, .verify 1]
    let second := run 2 [.produce 2]
    first.trial = second.trial ∧
      settle 2 (first.advance 2 (.produce 1)) true (some ()) ≠
      settle 2 (second.advance 2 (.produce 1)) true (some ()) := by decide

example :
    let first := run 2 [.produce 1, .verify 1]
    let second := run 2 [.produce 2]
    first.trial = second.trial ∧
      settle 2 first false (some ()) ≠ settle 2 second false (some ()) := by decide

#print axioms run_exact
#print axioms settle_eq_staged
#print axioms settle_permutation
#print axioms checked_iff
#print axioms trial_alone_insufficient

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.ReceiptBudget
