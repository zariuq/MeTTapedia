module

public import Mettapedia.Machines.TIsa.EquationCompiler.CountImage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The equation counted by the emitted loop

For a nonnegative counter the remaining triangular sum plus the
accumulator is invariant. One payment buys either an update or the
final test. At a cut the two public words give the exact remaining
counter and accumulator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.CountImage

open PreparedWordGuards (Fits decode_in_range)
open Image (Known payload code)
open Examples (args count)

def triangular : Nat → Int
  | 0 => 0
  | n+1 => (n : Int) + 1 + triangular n

theorem twice (n : Nat) :
    2 * triangular n = (n : Int) * (n + 1 : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangular,Int.natCast_succ]
    calc
      _ = 2 * (n+1 : Int) + 2 * triangular n := by ring
      _ = _ := by rw [ih]; ring

theorem positive (n : Nat) : 0 ≤ triangular n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [triangular];omega

abbrev word (n : Int) := BitVec.ofInt 64 n

def entry (n : Nat) (s : Int) := args (word n) (word s)

def counting := (count Checked.reference).eval

theorem at_zero (s : Int) : counting (entry 0 s) = .answer (word s) := by
  rfl

theorem move {n : Nat} {s : Int} (counter : Fits (2^63) (n+1 : Nat))
    (start : Fits (2^63) s) (finish : Fits (2^63) (s + triangular (n+1))) :
    counting (entry (n+1) s) = .again (entry n (s + (n+1 : Nat))) := by
  have above := positive n
  rw [triangular] at finish
  have small : Fits (2^63) (n : Int) := by unfold Fits at *;omega
  have middle : Fits (2^63) (s + (n+1 : Nat)) := by unfold Fits at *;omega
  let x := word (n+1 : Nat)
  let y := word s
  have xi : x.toInt = (n+1 : Nat) := decode_in_range _ counter
  have yi : y.toInt = s := decode_in_range _ start
  have ne : x ≠ 0 := by
    intro eq
    rw [eq,show (0 : Word).toInt = 0 from rfl] at xi
    omega
  have sub : Checked.reference .minus x 1 = some (word n) := by
    rw [← Checked.on_words,Checked.exact_result,Checked.integer,xi,decode_in_range _ small]
    simp only [show (1 : Word).toInt = 1 from rfl,Int.natCast_succ]
    omega
  have add : Checked.reference .plus y x = some (word (s + (n+1 : Nat))) := by
    rw [← Checked.on_words,Checked.exact_result,Checked.integer,xi,yi,decode_in_range _ middle]
  change (count Checked.reference).eval (args x y) = _
  have f : args x y 0 = x := rfl
  have g : args x y 1 = y := rfl
  simp only [count,Body.eval,Expr.eval,f,g,beq_iff_eq,ne,↓reduceIte,together,
    Bind.bind,Option.bind_some,sub,add,pure,Result.recur]
  congr 1
  funext i
  fin_cases i <;> rfl

def expected (n : Nat) (s : Int) (budget : Nat) : Report (Fin 2) Word :=
  if n < budget then ⟨n+1,.answer (word (s+triangular n))⟩
  else ⟨budget,.pause (entry (n-budget) (s+triangular n-triangular (n-budget)))⟩

theorem numeric {n : Nat} {s : Int}
    (counter : Fits (2^63) (n : Int)) (start : Fits (2^63) s)
    (finish : Fits (2^63) (s + triangular n)) (budget : Nat) :
    calls counting budget (entry n s) = expected n s budget := by
  induction budget generalizing n s with
  | zero => simp [expected,calls]
  | succ b ih =>
    cases n with
    | zero => rw [calls,at_zero]; simp [expected,triangular]
    | succ n =>
      have nonneg := positive n
      have total : s + triangular (n+1) = s + (n+1 : Nat) + triangular n := by
        rw [triangular];omega
      have small : Fits (2^63) (n : Int) := by unfold Fits at *;omega
      have mid : Fits (2^63) (s+(n+1 : Nat)) := by unfold Fits at *;omega
      rw [calls,move counter start finish]
      rw [total] at finish
      simp only [ih small mid finish,expected,Report.charge,Nat.succ_lt_succ_iff,
        Nat.succ_sub_succ_eq_sub,total]
      split <;> simp [Nat.add_comm]

/-- The arithmetic and memory result of the generated word program,
uniformly for every representable grant. -/
theorem counted_words {n : Nat} {s : Int} (counter : Fits (2^63) (n : Int))
    (start : Fits (2^63) s) (finish : Fits (2^63) (s + triangular n)) (budget : Word) :
    let r := expected n s budget.toNat
    ∃ c t, emitted = some c ∧
      RegionWords.Code.run c (cpu budget (entry n s)) = .returned .completed (code r.stop) t ∧
      payload frame (RegionWords.snapshot regs t) r.stop ∧ t.spent.toNat = r.spent := by
  have eq := numeric counter start finish budget.toNat
  have known : Known (calls counting budget.toNat (entry n s)).stop := by
    rw [eq,expected]
    split <;> intro p <;> simp
  rw [← eq]
  exact counted _ _ known

end Mettapedia.Machines.TIsa.EquationCompiler.CountImage
