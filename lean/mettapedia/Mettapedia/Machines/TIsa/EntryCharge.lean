module

public import Mettapedia.Machines.TIsa.PrepaidRegion

/-!
# The word comparison at loop entry

One unsigned comparison suffices. The path bound counts debits on
one arm of an alternative. The loop bound used here is the original
word from the caller, even if the body later overwrites its register.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AllowanceHoist

open SourceSyntax WordExecution

variable {s : State} {n charge : ℕ}

theorem product_fits (hn : n < 2 ^ 32) (hk : charge < 2 ^ 32) : n * charge < 2 ^ 64 := by
  have max := Nat.mul_le_mul (show n ≤ 4294967295 by omega) (show charge ≤ 4294967295 by omega)
  omega

def paid (count : Word) (charge : ℕ) (s : State) : Bool :=
  decide (count * BitVec.ofNat 64 charge ≤ s.budget - s.spent)

theorem paid_iff {count : Word} (ok : s.spent.toNat ≤ s.budget.toNat)
    (hn : count.toNat < 2 ^ 32) (hk : charge < 2 ^ 32) :
    paid count charge s = true ↔ Covered (count.toNat * charge) s := by
  have fits : charge < 2 ^ 64 := by omega
  rw [paid, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_sub_of_le ok, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (product_fits hn hk), Covered]
  omega

/-- Only use the unchecked body when both tests fit the word widths.
All failed tests enter the ordinary loop before it has taken a step. -/
def enter (c : Stmt) (i n : Reg) (cap : BitVec 32) (flag : Option Reg)
    (charge : ℕ) (s : State) : Flow :=
  let count := s.registers n
  if cap.toNat < count.toNat then fail .unsupported s
  else
    let next := s.write i 0
    if charge < 2 ^ 32 ∧ paid count charge s = true then
      loop (unchecked c) i flag count.toNat next
    else
      loop (fun t => execute t c) i flag count.toNat next

theorem enter_eq (c : Stmt) (i n : Reg) (cap : BitVec 32) (flag : Option Reg)
    (bound : c.costBound ≤ charge) (valid : s.spent.toNat ≤ s.budget.toNat) :
    enter c i n cap flag charge s = start (fun t => execute t c) i n cap flag s := by
  simp only [enter, start]
  split
  · rfl
  · next le =>
    split
    · next hk =>
      have hn := lt_of_le_of_lt (Nat.le_of_not_gt le) cap.isLt
      have enough := (paid_iff valid hn hk.1).mp hk.2
      exact body_covered c i flag _ s
        ((Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _).trans enough)
    · rfl

theorem counted (c : Stmt) (i n : Reg) (cap : BitVec 32)
    (valid : s.spent.toNat ≤ s.budget.toNat) :
    enter c i n cap none c.costBound s = execute s (.counted i n cap c) :=
  enter_eq c i n cap none le_rfl valid

theorem early (c : Stmt) (i n r : Reg) (cap : BitVec 32)
    (valid : s.spent.toNat ≤ s.budget.toNat) :
    enter c i n cap (some r) c.costBound s = execute s (.early i n r cap c) :=
  enter_eq c i n cap (some r) le_rfl valid

/-- The arithmetic test accepts at least as many entries with a smaller
sufficient bound. A comparison outside the machine widths is excluded. -/
theorem cheaper {count : Word} {old new : ℕ} (ok : s.spent.toNat ≤ s.budget.toNat)
    (hn : count.toNat < 2 ^ 32) (limit : old < 2 ^ 32) (improved : new ≤ old)
    (covered : paid count old s = true) : paid count new s = true :=
  (paid_iff ok hn (lt_of_le_of_lt improved limit)).mpr
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ improved) _).trans
      ((paid_iff ok hn limit).mp covered))

end Mettapedia.Machines.TIsa.AllowanceHoist
