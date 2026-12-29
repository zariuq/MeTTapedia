module

public import Mathlib.Data.List.Basic
public import Lean.Elab.Tactic.Omega

/-!
# A bounded allowance for trying a faster computation

Paid work grants a share that can be spent on attempts. An attempt can
overshoot the remaining allowance, since its cost need only be known when
it returns. At a query boundary, unused earnings expire. Outstanding costs
persist until later work pays them down.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CompilationBudget

structure Account where
  charged : ℕ
  earned : ℕ
  deriving DecidableEq, Repr

def Account.owed (a : Account) : ℕ := a.charged - a.earned
def Account.close (a : Account) : Account := ⟨a.owed,0⟩
def Account.permits (a : Account) (limit : ℕ) : Bool := decide (a.charged ≤ limit + a.earned)

theorem eligible (a : Account) (limit : ℕ) :
    a.permits limit = true ↔ a.owed ≤ limit := by
  simp only [Account.permits, decide_eq_true_eq, Account.owed]
  omega

theorem preserve_admission (a : Account) (limit : ℕ) :
    a.close.permits limit = a.permits limit := by
  rw [Bool.eq_iff_iff, eligible, eligible]
  simp [Account.close, Account.owed]

/-- With an empty credit column the carried debit is uniquely determined
by the decisions at all limits. -/
theorem unique_carry (a : Account) (n : ℕ)
    (same : ∀ limit, (Account.mk n 0).permits limit = a.permits limit) :
    n = a.owed := by
  have h (limit : ℕ) : n ≤ limit ↔ a.owed ≤ limit := by
    rw [← eligible a limit, ← same limit, eligible]
    simp [Account.owed]
  exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))

/-- Clipping earned work to the largest representable debit is exact. -/
theorem clip_credit (charged earned bound : ℕ) (fits : charged ≤ bound) :
    charged - min earned bound = charged - earned := by omega

inductive Action
  | work (grant : ℕ)
  | attempt (price : ℕ)
  | close
  deriving DecidableEq, Repr

def grant : Action → ℕ
  | .work n => n
  | _ => 0

def expense (limit : ℕ) (a : Account) : Action → ℕ
  | .attempt price => if a.permits limit then price else 0
  | _ => 0

def step (limit : ℕ) (a : Account) : Action → Account
  | .work n => ⟨a.charged,a.earned+n⟩
  | .attempt price => if a.permits limit then ⟨a.charged+price,a.earned⟩ else a
  | .close => a.close

def spent (limit : ℕ) (a : Account) : List Action → ℕ
  | [] => 0
  | x :: xs => expense limit a x + spent limit (step limit a x) xs

theorem conservation (limit : ℕ) (a : Account) (x : Action) :
    a.charged + expense limit a x + (step limit a x).earned ≤
      a.earned + grant x + (step limit a x).charged := by
  cases x with
  | work n => simp only [step, grant, expense]; omega
  | close => simp only [step, grant, expense, Account.close, Account.owed]; omega
  | attempt price =>
    cases h : a.permits limit <;> simp [step, grant, expense, h] <;> omega

theorem accumulated (limit : ℕ) (a : Account) (xs : List Action) :
    a.charged + spent limit a xs ≤
      a.earned + (xs.map grant).sum + (xs.foldl (step limit) a).owed := by
  induction xs generalizing a with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, spent, Account.owed]; omega
  | cons x xs ih =>
    have debit := conservation limit a x
    have future := ih (step limit a x)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, spent]
    omega

def price : Action → ℕ
  | .attempt n => n
  | _ => 0

theorem bounded (limit peak : ℕ) (a : Account) (xs : List Action)
    (start : a.owed ≤ limit + peak) (prices : ∀ x ∈ xs, price x ≤ peak) :
    (xs.foldl (step limit) a).owed ≤ limit + peak := by
  induction xs generalizing a with
  | nil => exact start
  | cons x xs ih =>
    have cost := prices x List.mem_cons_self
    refine ih _ ?_ (fun y hy => prices y (List.mem_cons_of_mem _ hy))
    cases x with
    | work n => simp only [Account.owed, step] at *; omega
    | close => simpa [step, Account.close, Account.owed] using start
    | attempt n =>
      simp only [step, eligible, Account.owed, price] at *
      split <;> simp <;> omega

/-- One initial allowance and at most one overshoot suffice for an entire
sequence. The bound is independent of the number of query boundaries. -/
theorem amortized (limit peak : ℕ) (xs : List Action)
    (prices : ∀ x ∈ xs, price x ≤ peak) :
    spent limit ⟨0,0⟩ xs ≤ (xs.map grant).sum + limit + peak := by
  have a := accumulated limit ⟨0,0⟩ xs
  have b := bounded limit peak ⟨0,0⟩ xs (by simp [Account.owed]) prices
  simp only [Nat.zero_add] at a
  omega

theorem resetting_only_earnings_blocks_paid_work :
    (Account.mk 8 9).close.permits 3 = true ∧ (Account.mk 8 0).permits 3 = false := by
  decide

theorem resetting_both_grants_a_second_advance :
    spent 3 ⟨0,0⟩ [.attempt 4, .close, .attempt 4] = 4 ∧
      spent 3 ⟨0,0⟩ [.attempt 4] + spent 3 ⟨0,0⟩ [.attempt 4] = 8 := by decide

end Mettapedia.Machines.CompilationBudget
