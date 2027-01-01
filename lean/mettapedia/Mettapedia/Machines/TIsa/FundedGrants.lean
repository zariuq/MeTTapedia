module

public import Mettapedia.Machines.TIsa.Allowance
public import Mettapedia.Machines.TIsa.FundedLeave

/-!
# Splitting the allowance of a self call

Raise the ceiling and keep the receipt. An entry with insufficient credit
has done no work, so even a partial payment left over from the first grant
can be used in the second. An exit at the first grant has already finished
and must not run again. For bodies passing the structural check in
`Allowance`, every register, byte, status and charge then agrees with
running once on the combined allowance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

theorem Valid.regrant {s : State} (h : Valid s) {b : Word}
    (larger : s.budget.toNat ≤ b.toNat) : Valid (regrant b s) :=
  Nat.le_trans h larger

theorem credit_mono {s : State} {b : Word} (larger : s.budget.toNat ≤ b.toNat) :
    credit s ≤ credit (regrant b s) := Nat.sub_le_sub_right larger _

variable (d : Funding.Grade) (code : Stmt)

/-- A new entry is allowed only with a valid receipt. -/
def entry (s : State) : Flow :=
  if h : s.spent.toNat ≤ s.budget.toNat then run d code s h else fail .invalidInput s

theorem entry_valid {s : State} (h : Valid s) : entry d code s = run d code s h :=
  dite_eq_left h

theorem paid_entry {s : State} (h : Valid s) (fits : d.units.toNat ≤ credit s) :
    run d code s h = (execute (pay s d.units) code).thenContinue (entry d code) := by
  rw [run, dite_eq_left fits]
  split
  · rename_i _ _ t done
    rw [done]
    rfl
  · rename_i t done
    conv_rhs => rw [done]
    exact (entry_valid d code (progress d _ h fits done).1.valid).symm

/-- Only a pending call is re-entered. Increase the allowance in a
returned state too, so both sides even agree on its frame slot 20. -/
def resume (b : Word) (first : Flow) : Flow :=
  (first.map (regrant b)).thenContinue (entry d code)

theorem resumed (free : independent code) {s : State} (h : Valid s)
    {b : Word} (larger : s.budget.toNat ≤ b.toNat) :
    resume d code b (run d code s h) = run d code (regrant b s) (h.regrant larger) := by
  by_cases fits : d.units.toNat ≤ credit s
  · rw [paid_entry d code h fits,
      paid_entry d code (h.regrant larger) (fits.trans (credit_mono larger))]
    have same : pay (regrant b s) d.units = regrant b (pay s d.units) := rfl
    rw [same, regrant_execute b code free]
    cases worked : execute (pay s d.units) code with
    | returned => rfl
    | continuing t =>
      have p := (progress d code h fits worked).1
      have more := p.budget ▸ larger
      change resume d code b (entry d code t) = entry d code (regrant b t)
      rw [entry_valid d code p.valid, entry_valid d code (p.valid.regrant more)]
      exact resumed free p.valid more
  · conv_lhs => rw [run, dite_eq_right fits]
    exact entry_valid d code (h.regrant larger)
termination_by credit s
decreasing_by exact smaller d code h fits worked

theorem raised {s : State} {extra : Word}
    (room : s.budget.toNat + extra.toNat < 2 ^ 64) :
    s.budget.toNat ≤ (s.budget + extra).toNat := by
  rw [BitVec.toNat_add_of_lt room]
  exact Nat.le_add_right _ _

/-- The sum law uses word addition only at a representable total. -/
theorem sum (free : independent code) {s : State} (h : Valid s) (extra : Word)
    (room : s.budget.toNat + extra.toNat < 2 ^ 64) :
    resume d code (s.budget + extra) (run d code s h) =
      run d code (regrant (s.budget + extra) s) (h.regrant (raised room)) :=
  resumed d code free h (raised room)

end Mettapedia.Machines.TIsa.FundedLoop
