module

public import Mettapedia.Machines.TIsa.AllowanceHoist

/-!
# An unconditional debit inside a prepaid region

Only the tests are omitted. Each charge, loop guard, early exit,
ordinary word instruction and publication remains in program order.
A failing entry test selects the checked computation on the same state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AllowanceHoist

open SourceSyntax WordExecution

def start (body : Action) (index bound : Reg) (cap : BitVec 32)
    (guard : Option Reg) : Action := fun s =>
  if cap.toNat < (s.registers bound).toNat then fail .unsupported s
  else loop body index guard (s.registers bound).toNat (s.write index 0)

def unchecked : Stmt → Action
  | .skip => fun s => .continuing s
  | .instruction i => fun s => execute s (.instruction i)
  | .seq x y => sequence (unchecked x) (unchecked y)
  | .branch r x y => fun s =>
    if s.registers r = 1 then unchecked x s
    else if s.registers r = 0 then unchecked y s
    else fail .invalidInput s
  | .counted i n cap body => start (unchecked body) i n cap none
  | .early i n r cap body => start (unchecked body) i n cap (some r)
  | .fund k => spend k
  | .ret tag r => fun s => .returned tag (s.registers r) s

variable {fast slow : Action} {k : ℕ}

theorem Licensed.start (h : Licensed k fast slow) (i n : Reg)
    (cap : BitVec 32) (guard : Option Reg) :
    Licensed (cap.toNat * k) (start fast i n cap guard) (start slow i n cap guard) := by
  intro s ok
  simp only [AllowanceHoist.start]
  split
  · exact ⟨rfl, rfl, Nat.le_add_right ..⟩
  · next valid =>
    have bound := Nat.mul_le_mul_right k (Nat.le_of_not_gt valid)
    exact (((h.repeat i guard _).set i (fun _ => 0)).weaken bound) s ok

/-- This covers nested counted and early-exit loops. An instruction
that examines the budget or the receipt needs no special exclusion. -/
theorem licensed (c : Stmt) : Licensed c.costBound (unchecked c) (fun s => execute s c) := by
  induction c with
  | skip | ret => exact fun _ _ => ⟨rfl, rfl, Nat.le_add_right ..⟩
  | instruction i =>
    intro s _
    have same := WordEffects.uncharged (.instruction i) s rfl
    exact ⟨rfl, same.1, by rw [same.2]; exact Nat.le_add_right ..⟩
  | fund k => exact debit k
  | seq _ _ h g => exact h.seq g
  | branch r x y yes no =>
    intro s ok
    simp only [unchecked, execute]
    split
    · exact yes.weaken (le_max_left _ y.costBound) s ok
    split
    · exact no.weaken (le_max_right x.costBound _) s ok
    · exact ⟨rfl, rfl, Nat.le_add_right ..⟩
  | counted i n cap _ body => exact body.start i n cap none
  | early i n r cap _ body => exact body.start i n cap (some r)

/-- At entry the actual bound, rather than the declared cap, is known. -/
theorem body_covered (c : Stmt) (i : Reg) (flag : Option Reg) (n : ℕ) (s : State)
    (fits : Covered (n * c.costBound) s) :
    loop (unchecked c) i flag n (s.write i 0) =
      loop (fun t => execute t c) i flag n (s.write i 0) :=
  (((licensed c).repeat i flag n) (s.write i 0) fits).1

/-- A bound may be conservative. It may also be uneconomical to test
it. Both cases use the same checked implementation on a miss. -/
def dispatch (allow : State → Bool) (fast slow : Action) : Action :=
  fun s => if allow s then fast s else slow s

theorem dispatch_eq (rule : Licensed k fast slow) (allow : State → Bool)
    (sufficient : ∀ s, allow s = true → Covered k s) :
    dispatch allow fast slow = slow := by
  funext s
  rw [dispatch]
  split
  · next h => exact (rule _ (sufficient s h)).1
  · rfl

end Mettapedia.Machines.TIsa.AllowanceHoist
