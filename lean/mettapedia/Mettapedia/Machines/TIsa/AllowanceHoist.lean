module

public import Mettapedia.Machines.TIsa.WordEffects

/-!
# Moving allowance tests above structured control

An early test buys permission to omit individual borrow tests while
still charging for each operation at its original position. A client
can read its receipt mid-computation. Debiting the whole upper bound
at entry would change that observation and could overcharge an exit.

The comparison here is equality of the complete word-machine result.
It includes memory, faults, early returns, the exact receipt and
the state at an invalid Boolean condition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AllowanceHoist

open SourceSyntax WordExecution

abbrev Action := State → Flow

def Covered (k : ℕ) (s : State) := s.spent.toNat + k ≤ s.budget.toNat

structure Within (k : ℕ) (s t : State) : Prop where
  budget : t.budget = s.budget
  charge : t.spent.toNat ≤ s.spent.toNat + k

/-- Agreement needs to hold only on entries that pass the early test. -/
def Licensed (k : ℕ) (fast slow : Action) : Prop :=
  ∀ s, Covered k s → fast s = slow s ∧ Within k s (slow s).after

variable {a b c d : Action} {m n : ℕ} {s t u : State}

theorem Within.weaken (h : Within m s t) (le : m ≤ n) : Within n s t :=
  ⟨h.budget, h.charge.trans (Nat.add_le_add_left le _)⟩

theorem Within.remaining (h : Within m s t) (ok : Covered (m + n) s) : Covered n t := by
  rw [Covered, h.budget]
  unfold Covered at ok
  have := h.charge
  omega

theorem Within.compose (h : Within m s t) (next : Within n t u) : Within (m + n) s u :=
  ⟨next.budget.trans h.budget, by have := h.charge; have := next.charge; omega⟩

theorem Licensed.weaken (h : Licensed m a b) (le : m ≤ n) : Licensed n a b := by
  intro s covered
  obtain ⟨same, debit⟩ := h s ((Nat.add_le_add_left le _).trans covered)
  exact ⟨same, debit.weaken le⟩

def sequence (a b : Action) : Action := fun s => (a s).thenContinue b

theorem Licensed.seq (h : Licensed m a b) (later : Licensed n c d) :
    Licensed (m + n) (sequence a c) (sequence b d) := by
  intro s ok
  obtain ⟨first, paid⟩ := h s (by unfold Covered at *; omega)
  simp only [sequence, first]
  cases result : b s with
  | returned =>
    rw [result] at paid
    exact ⟨rfl, paid.weaken (Nat.le_add_right ..)⟩
  | continuing t =>
    rw [result] at paid
    obtain ⟨same, more⟩ := later t (paid.remaining ok)
    exact ⟨same, paid.compose more⟩

theorem Licensed.guard (h : Licensed m a b) (flag : Option Reg) :
    Licensed m (fun s => continueLoop s flag a) (fun s => continueLoop s flag b) := by
  intro s ok
  cases flag with
  | none => exact h s ok
  | some r =>
    simp only [continueLoop]
    split
    · exact h s ok
    · split <;> exact ⟨rfl, rfl, Nat.le_add_right ..⟩

theorem Licensed.set (h : Licensed m a b) (r : Reg) (v : State → Word) :
    Licensed m (fun s => a (s.write r (v s))) (fun s => b (s.write r (v s))) := by
  intro s ok
  obtain ⟨same, paid⟩ := h (s.write r (v s)) ok
  exact ⟨same, paid.budget, paid.charge⟩

theorem Licensed.repeat (h : Licensed m a b) (r : Reg) (flag : Option Reg) (n : ℕ) :
    Licensed (n * m) (loop a r flag n) (loop b r flag n) := by
  induction n with
  | zero => exact fun _ _ => ⟨rfl, rfl, Nat.le_add_right ..⟩
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (h.seq ((ih.set r fun s => s.registers r + 1).guard flag)).guard flag

/-- An unchecked charge. This operation has no failure branch. -/
def spend (units : BitVec 32) : Action := fun s =>
  .continuing {s with spent := s.spent + units.zeroExtend 64}

theorem debit (units : BitVec 32) : Licensed units.toNat (spend units) (fun s => fund s units) := by
  intro s ok
  have valid : s.spent.toNat ≤ s.budget.toNat := by unfold Covered at ok; omega
  have exactCharge := fund_exact s units valid
  unfold Covered at ok
  rw [ite_eq_left ok] at exactCharge
  have charge := congrArg Prod.fst exactCharge
  have status := congrArg Prod.snd exactCharge
  change spend units s = fund s units ∧ Within units.toNat s (fund s units).after
  rw [fund_eq] at status ⊢
  split
  · next exhausted => rw [ite_eq_left exhausted] at status; cases status
  · next paid =>
    rw [fund_eq, ite_eq_right paid] at charge
    exact ⟨rfl, rfl, le_of_eq charge⟩

end Mettapedia.Machines.TIsa.AllowanceHoist
