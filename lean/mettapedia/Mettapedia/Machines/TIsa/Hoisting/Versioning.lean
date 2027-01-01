module

public import Mettapedia.Machines.TIsa.Hoisting.Pieces

/-!
# Switching to a checked alternative at loop entry

A predicate indexed by the iteration number connects a collection
of discharged pointer checks to the word loop. A failed test uses
the original loop without touching its memory or receipt. A false
guard before the body, a false guard before incrementing the index
and a return partway through the body are different cases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Hoisting

open SourceSyntax WordExecution AllowanceHoist


variable {paid : Bool} {P : ℕ → State → Prop} {x : Stmt} {u : Action}
    {idx : Reg} {n : ℕ}

private theorem guard_eq {s : State} {a b : Action} (g : Option Reg) (h : a s = b s) :
    continueLoop s g a = continueLoop s g b := by
  cases g <;> simp [continueLoop, h]

def bump (s : State) (idx : Reg) := s.write idx (s.registers idx + 1)

/-- The invariant is required only on the continuing path of a body.
No new obligation is imposed on the store returned by an exiting one. -/
theorem turns (g : Option Reg)
    (steps : ∀ i < n, Replaces paid (P i) x u)
    (advance : ∀ i < n, ∀ s t, P i s → execute s x = .continuing t → P (i+1) (bump t idx))
    (left : ℕ) {j : ℕ} (size : j + left = n) {s} (head : P j s)
    (room : Enough paid (left * x.costBound) s) :
    loop u idx g left s = loop (fun t => execute t x) idx g left s := by
  induction left generalizing j s with
  | zero => rfl
  | succ left ih =>
    rw [loop_succ, loop_succ]
    apply guard_eq
    have now : j < n := by omega
    rw [Nat.succ_mul, Nat.add_comm] at room
    have covers := room.weaken (Nat.le_add_right ..)
    rw [steps j now s head covers]
    cases ran : execute s x with
    | returned => rfl
    | continuing t =>
      simp only [Structured.Flow.thenContinue]
      apply guard_eq
      apply ih (j := j+1) (by omega) (advance j now s t head ran)
      intro on
      have bill : Within x.costBound s (execute s x).after := ((licensed x) s (covers on)).2
      rw [ran] at bill
      exact bill.remaining (room on)

def selectLoop (check : State → Bool) (x : Stmt) (u : Action) (idx bound : Reg)
    (cap : BitVec 32) (g : Option Reg) : Action := fun s =>
  let count := (s.registers bound).toNat
  if cap.toNat < count then fail .unsupported s
  else if count = 0 then .continuing (s.write idx 0)
  else if check s then loop u idx g count (s.write idx 0)
  else loop (fun t => execute t x) idx g count (s.write idx 0)

/-- Only a positive entry result needs range facts. A condition
dependent on an untaken arm may be false. -/
theorem selected (check : State → Bool) (bound : Reg) (cap : BitVec 32)
    (g : Option Reg) (s : State) (cost : Bool)
    (proof : let n := (s.registers bound).toNat
      0 < n → n ≤ cap.toNat → check s = true →
      ∃ I : ℕ → State → Prop, I 0 (s.write idx 0) ∧
        (∀ i < n, Replaces cost (I i) x u) ∧
        (∀ i < n, ∀ s t, I i s → execute s x = .continuing t → I (i+1) (bump t idx)) ∧
        Enough cost (n*x.costBound) s) :
    selectLoop check x u idx bound cap g s =
      start (fun t => execute t x) idx bound cap g s := by
  simp only [selectLoop,start]
  split
  · rfl
  · rename_i fits
    split
    · next zero => rw [zero,loop_zero]
    · rename_i pos
      split
      · next accepted =>
        obtain ⟨I,head,steps,advance,room⟩ := proof (by omega) (by omega) accepted
        exact turns g steps advance _ (Nat.zero_add _) head room
      · rfl

/-- A fixed register containing the bound, read at the beginning, can
justify the cost comparison for an arbitrary accepted price bound. -/
theorem priced {s : State} {bound : Reg} {cap : BitVec 32} {price : ℕ}
    (valid : s.spent.toNat ≤ s.budget.toNat)
    (fits : (s.registers bound).toNat ≤ cap.toNat) (small : price < 2 ^ 32)
    (limit : x.costBound ≤ price) (yes : AllowanceHoist.paid (s.registers bound) price s) :
    Enough true ((s.registers bound).toNat * x.costBound) s := by
  have room := (paid_iff valid (lt_of_le_of_lt fits cap.isLt) small).mp yes
  exact fun _ => (Nat.add_le_add_left (Nat.mul_le_mul_left _ limit) _).trans room

end Mettapedia.Machines.TIsa.Hoisting
