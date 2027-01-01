module

public import Mettapedia.Machines.TIsa.FundedBackEdge

/-!
# One register for a loop's remaining credit

Subtract the entry price and keep the result and borrow flag together.
On success the result is the next remainder. On a pause restore the old
remainder by adding the price, even if the subtraction wrapped. At an
observation boundary, subtraction from the ceiling recovers the receipt.
The host validates the initial receipt before entering this representation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Funding

/-- Two projections of an unsigned subtract. -/
structure Trial where
  difference : Word
  borrow : Bool

def subtract (left right : Word) : Trial :=
  ⟨left - right, left.usubOverflow right⟩

def Trial.remaining (t : Trial) (price : Word) : Word :=
  if t.borrow then t.difference + price else t.difference

theorem paused_iff {budget used : Word} (ok : used.toNat ≤ budget.toNat) (d : Grade) :
    (subtract (budget - used) d.word).borrow = true ↔ charge budget used d = .exhausted := by
  rw [exhausted_iff]
  simp only [subtract, BitVec.usubOverflow, decide_eq_true_eq,
    BitVec.toNat_sub_of_le ok, Grade.word_toNat]
  omega

theorem debit_or_restore {budget used : Word} (ok : used.toNat ≤ budget.toNat) (d : Grade) :
    let t := subtract (budget - used) d.word
    if t.borrow then
      charge budget used d = .exhausted ∧ t.remaining d.word = budget - used
    else
      charge budget used d = .paid (used + d.word) ∧
        t.remaining d.word = budget - (used + d.word) := by
  dsimp only
  split
  · rename_i h
    exact ⟨(paused_iff ok d).mp h,by rw [Trial.remaining,ite_eq_left h]; exact BitVec.sub_add_cancel _ _⟩
  · rename_i h
    refine ⟨(paid_iff _ _ _ _).mpr ⟨?_,rfl⟩,?_⟩
    · have failed := mt (paused_iff ok d).mpr h
      rw [exhausted_iff] at failed
      omega
    · rw [Trial.remaining,ite_eq_right h]
      exact BitVec.sub_sub _ _ _

/-- Exit or pause can publish the receipt without maintaining a second
loop counter. A failed trial publishes the original receipt. -/
theorem recover {budget used : Word} (ok : used.toNat ≤ budget.toNat) (d : Grade) :
    let t := subtract (budget - used) d.word
    budget - t.remaining d.word = if t.borrow then used else used + d.word := by
  have work := debit_or_restore ok d
  dsimp only at work ⊢
  have recover (n : Word) : budget - (budget - n) = n :=
    BitVec.sub_eq_iff_eq_add.mpr (by rw [BitVec.add_comm, BitVec.sub_add_cancel])
  split at work <;> rename_i h <;> rw [work.2, recover] <;> simp [h]

theorem partial_payment :
    let t := subtract 2 3
    t.borrow = true ∧ t.difference = 0xffffffffffffffff ∧ t.remaining 3 = 2 ∧
      (subtract (t.remaining 3 + 1) 3).borrow = false := by decide

/-- A signed test of the result is not a borrow test on unrestricted
64-bit allowances. -/
theorem sign_misleads :
    let t := subtract 0xffffffffffffffff 1
    t.borrow = false ∧ t.difference.msb = true := by decide

end Mettapedia.Machines.TIsa.Funding
