module

public import Mettapedia.Machines.TIsa.FundedLoop
public import Mettapedia.Machines.TIsa.Funding

/-!
# One decreasing measure for an open back edge

The direct semantics recurs on the remaining credit. The function
`visit` is an independent finite expansion of the ordinary word
machine, with an explicit limit on the number of entries. At a large
enough limit the results are identical, including the state at a pause.
The necessary limit is the allowance divided by the positive entry cost.
It is a proof bound. Neither an index nor a second comparison against
this bound occurs in `run`.

A separate `strict` expansion charges a failed entry in the ordinary
FUND semantics. It gives the same result on turning an unpaid pause
back into exhaustion, including the first failed debit and its receipt.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

def single : Funding.Grade := ⟨1,by decide⟩

variable (d : Funding.Grade) (body : Stmt)

theorem progress {s : State} (h : Valid s) (fits : d.units.toNat ≤ credit s)
    {t : State} (done : execute (pay s d.units) body = .continuing t) :
    Paid s t ∧ credit t + d.units.toNat ≤ credit s := by
  obtain ⟨charged,exactCost⟩ := charged d.units fits h
  have work := execute_paid body _ charged.valid
  rw [done] at work
  exact ⟨charged.trans work, (Nat.add_le_add_right work.weaken _).trans_eq exactCost⟩

theorem smaller {s : State} (h : Valid s) (fits : d.units.toNat ≤ credit s)
    {t : State} (done : execute (pay s d.units) body = .continuing t) :
    credit t < credit s :=
  (Nat.lt_add_of_pos_right d.positive_toNat).trans_le (progress d body h fits done).2

/-- The state of the back edge consists of the word machine alone. -/
def run (s : State) (h : Valid s) : Flow :=
  if fits : d.units.toNat ≤ credit s then
    match done : execute (pay s d.units) body with
    | .returned status value t => .returned status value t
    | .continuing t => run t (progress d body h fits done).1.valid
  else .continuing s
termination_by credit s
decreasing_by exact smaller d body h fits done

/-- Pay before entry, leave the unpaid entry pending. -/
def visit : ℕ → State → Flow
  | 0, s => .continuing s
  | n+1, s =>
    if d.units.toNat ≤ credit s then
      (execute s (.seq (.fund d.units) body)).thenContinue (visit n)
    else .continuing s

theorem visit_succ (n : ℕ) {s : State} (h : Valid s) (fits : d.units.toNat ≤ credit s) :
    visit d body (n+1) s =
      (execute (pay s d.units) body).thenContinue (visit d body n) := by
  rw [visit, ite_eq_left fits, execute_seq, execute_fund, debit d.units h, ite_eq_left fits]
  rfl

theorem enough (n : ℕ) (s : State) (h : Valid s)
    (bound : credit s / d.units.toNat ≤ n) :
    visit d body n s = run d body s h := by
  induction n generalizing s with
  | zero =>
    have short : ¬ d.units.toNat ≤ credit s := by
      intro fits
      have := (Nat.le_div_iff_mul_le d.positive_toNat).mpr
        (show 1 * d.units.toNat ≤ credit s by simpa using fits)
      omega
    rw [visit, run, dite_eq_right short]
  | succ n ih =>
    by_cases fits : d.units.toNat ≤ credit s
    · rw [visit_succ d body n h fits, run, dite_eq_left fits]
      split
      · rename_i _ _ t done
        rw [done]
        rfl
      · rename_i t done
        conv_lhs => rw [done]
        have work := progress d body h fits done
        apply ih t work.1.valid
        have le : credit t / d.units.toNat + 1 ≤ credit s / d.units.toNat := by
          apply (Nat.le_div_iff_mul_le d.positive_toNat).mpr
          rw [Nat.add_mul, Nat.one_mul]
          exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans work.2
        omega
    · rw [visit, ite_eq_right fits, run, dite_eq_right fits]

theorem paused {s t : State} {h : Valid s}
    (stop : run d body s h = .continuing t) :
    Paid s t ∧ credit t < d.units.toNat := by
  rw [run] at stop
  split at stop
  · rename_i fits
    split at stop
    · contradiction
    · rename_i u done
      have paid := (progress d body h fits done).1
      obtain ⟨later,short⟩ := paused stop
      exact ⟨paid.trans later,short⟩
  · cases stop
    exact ⟨Paid.refl h,by omega⟩
termination_by credit s
decreasing_by exact smaller d body h (by assumption) (by assumption)

/-- The host can request termination on an unpaid debit instead of saving
a continuation. An exit inside the body already has its own status. -/
def close (f : Flow) : Flow := f.thenContinue (fail .exhausted)

def strict : ℕ → State → Flow
  | 0, s => .continuing s
  | n+1, s => (execute s (.seq (.fund d.units) body)).thenContinue (strict n)

theorem strict_eq (n : ℕ) (s : State) (h : Valid s)
    (bound : credit s / d.units.toNat ≤ n) :
    strict d body (n+1) s = close (run d body s h) := by
  rw [← enough d body n s h bound]
  induction n generalizing s with
  | zero =>
    have short : ¬ d.units.toNat ≤ credit s := by
      intro fits
      have := (Nat.le_div_iff_mul_le d.positive_toNat).mpr
        (show 1 * d.units.toNat ≤ credit s by simpa using fits)
      omega
    rw [strict, execute_seq, execute_fund, debit d.units h, ite_eq_right short, visit]
    rfl
  | succ n ih =>
    by_cases fits : d.units.toNat ≤ credit s
    · rw [strict, visit_succ d body n h fits, execute_seq, execute_fund,
        debit d.units h, ite_eq_left fits]
      simp only [Structured.Flow.thenContinue]
      cases result : execute (pay s d.units) body with
      | returned => rfl
      | continuing t =>
        have work := progress d body h fits result
        apply ih t work.1.valid
        have le : credit t / d.units.toNat + 1 ≤ credit s / d.units.toNat := by
          apply (Nat.le_div_iff_mul_le d.positive_toNat).mpr
          rw [Nat.add_mul, Nat.one_mul]
          exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans work.2
        omega
    · rw [strict, visit, ite_eq_right fits, execute_seq, execute_fund, debit d.units h, ite_eq_right fits]
      rfl

end Mettapedia.Machines.TIsa.FundedLoop
