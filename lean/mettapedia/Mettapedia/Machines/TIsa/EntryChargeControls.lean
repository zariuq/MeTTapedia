module

public import Mettapedia.Machines.TIsa.MeasuredCharge

/-!
# Sharp and conservative entry tests

A guard choosing between two charges must account for the larger
one when either outcome is possible. The sum is unnecessarily
strict. Even the maximum at each branch can be conservative if
several choices use one condition that remains unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AllowanceHoist.Examples

open SourceSyntax WordExecution

def startWith (n : ℕ) (flag : Word) : State :=
  { WordExecution.Controls.start with
    registers := fun i => if i = 3 then flag else 0
    budget := BitVec.ofNat 64 n }

def branch (a b : BitVec 32) : Stmt := .branch 3 (.fund a) (.fund b)

theorem measured (a b : BitVec 32) :
    measure (branch a b) 0 = some (max a.toNat b.toNat) := by
  simp [measure, branch]

private theorem tooLittle {k : ℕ} {a : BitVec 32} (small : k < a.toNat) (v : Word) :
    spend a (startWith k v) ≠ fund (startWith k v) a := by
  have limit := a.isLt
  have big : k < 2 ^ 64 := by omega
  have debit : (a.zeroExtend 64).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have out : (startWith k v).budget - (startWith k v).spent < a.zeroExtend 64 := by
    change BitVec.ofNat 64 k - 0#64 < _
    rw [BitVec.sub_zero, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt big, debit]
    exact small
  rw [fund, ite_eq_left out]
  exact nofun

private theorem covers_self {k : ℕ} (h : k < 2 ^ 64) (v : Word) :
    Covered k (startWith k v) := by
  change 0 + k ≤ (BitVec.ofNat 64 k).toNat
  rw [zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Every sufficient uniform charge is at least the maximum.
The two witnesses are ordinary entry states with valid flags. -/
theorem sharp (a b : BitVec 32) (k : ℕ) :
    (∀ s, Covered k s → unchecked (branch a b) s = execute s (branch a b)) ↔
      max a.toNat b.toNat ≤ k := by
  refine ⟨fun all => max_le ?_ ?_, fun sufficient s paid =>
    ((licensed (branch a b)).weaken sufficient s paid).1⟩
  · by_contra! small
    have := a.isLt
    exact tooLittle small 1 (all _ (covers_self (by omega) 1))
  · by_contra! small
    have := b.isLt
    exact tooLittle small 0 (all _ (covers_self (by omega) 0))

theorem example_cut :
    paid 10 2 (startWith 20 0) = true ∧
    paid 10 3 (startWith 20 0) = false ∧
    measure (branch 1 2) 0 = some 2 := by decide +kernel

/-- Two mutually exclusive charges along the same path. -/
def correlated : Stmt := .seq (branch 1 2) (branch 2 1)

theorem shared_flag (flag : Bool) :
    measure correlated 0 = some 4 ∧
    paid 1 4 (startWith 3 (booleanWord flag)) = false ∧
    (execute (startWith 3 (booleanWord flag)) correlated).after.spent = 3 ∧
    unchecked correlated (startWith 3 (booleanWord flag)) =
      execute (startWith 3 (booleanWord flag)) correlated := by
  cases flag <;> constructor <;> first | rfl | exact ⟨rfl, rfl, rfl⟩

theorem over_width :
    let large : Stmt := .seq (.fund 4294967295) (.fund 7)
    measure large 0 = some 4294967302 ∧
    measure (.seq large (.fund 8)) 0 = some 4294967302 ∧
    measure (.counted 2 1 4 large) 0 = none := by decide +kernel

end Mettapedia.Machines.TIsa.AllowanceHoist.Examples
