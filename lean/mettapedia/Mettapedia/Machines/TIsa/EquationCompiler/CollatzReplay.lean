module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzPlaces

/-!
# Resuming a physical visit and replaying a handoff

The only inputs for a new invocation are the pending arguments read
from the preceding frame and a fresh word of credit. Spare registers
and flags may change at every visit. The sum of the grants and the
accumulated receipt are natural numbers, even when their sum would
not fit in one machine word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Physical

structure Grant (F : Type) where
  budget : Word
  spare : Fin 16 → Word
  flags : F → Bool

variable {F : Type}

def credit : List (Grant F) → Nat
  | [] => 0
  | g :: gs => g.budget.toNat + credit gs

def Apply (g : Grant F) (before after : Report (Fin 4) Word) : Prop :=
  match before.stop with
  | .pause p => ∃ out, Observed firstTwelve (load g.budget p g.spare g.flags) out ∧
                         after = out.charge before.spent
  | _ => after = before

def Visits : List (Grant F) → Report (Fin 4) Word → Report (Fin 4) Word → Prop
  | [], before, after => after = before
  | g :: gs, before, after => ∃ r, Apply g before r ∧ Visits gs r after

theorem applies (g : Grant F) (before after : Report (Fin 4) Word) :
    Apply g before after ↔
      after = resume (body Checked.machine).eval before g.budget.toNat := by
  unfold Apply resume
  cases before.stop with
  | answer | returnToSource => rfl
  | pause p =>
    simp only [correct, ← numeric (decode_ok p), encode_decode, exists_eq_left]

theorem combined (gs : List (Grant F)) (p : Inputs Word) (prior : Nat)
    (r : Report (Fin 4) Word) :
    Visits gs (calls (body Checked.machine).eval prior p) r ↔
      r = calls (body Checked.machine).eval (prior + credit gs) p := by
  induction gs generalizing prior with
  | nil => rfl
  | cons g gs ih =>
    simp only [Visits, applies, exists_eq_left, grants, ih, credit, Nat.add_assoc]

theorem visits (gs : List (Grant F)) (p : Inputs Word) (r : Report (Fin 4) Word) :
    Visits gs ⟨0,.pause p⟩ r ↔ r = calls (body Checked.machine).eval (credit gs) p := by
  simpa only [Nat.zero_add,calls] using combined gs p 0 r

theorem integer (gs : List (Grant F)) (p : Inputs Word) (r : Report (Fin 4) Word) :
    Visits gs ⟨0,.pause p⟩ r ↔ r = encodeReport (calls walk (credit gs) (decode p)) := by
  rw [visits, ← numeric (decode_ok p), encode_decode]

/-- Visits may be regrouped and may use different layouts from the
generic turn compiler, as long as their total allowance is the same. -/
theorem slices (gs : List (Grant F)) (p : Inputs Word) (r : Report (Fin 4) Word)
    (parts : List (Slice 4 Word)) (same : credit gs = (parts.map Slice.budget).sum) :
    Visits gs ⟨0,.pause p⟩ r ↔
      r = parts.foldl (more (written Checked.machine)) ⟨0,.pause p⟩ := by
  rw [integer, same, paid_written]

def shorten : Nat → List (Grant F) → List (Grant F)
  | _, [] => []
  | k, g :: gs =>
    if k ≤ g.budget.toNat then [{g with budget := BitVec.ofNat 64 k}]
    else g :: shorten (k - g.budget.toNat) gs

theorem shorten_credit {k : Nat} {gs : List (Grant F)} (ok : k ≤ credit gs) :
    credit (shorten k gs) = k := by
  induction gs generalizing k with
  | nil => exact (Nat.eq_zero_of_le_zero ok).symm
  | cons g gs ih =>
    rw [credit] at ok
    rw [shorten]
    split
    · have := g.budget.isLt
      rw [credit,credit]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [credit,ih (by omega)]
      omega

theorem fails (p : Inputs Word) : (body Checked.machine).eval p = .elsewhere ↔ Unsafe (decode p) := by
  rw [machine_step, ← unsafe_iff (decode_ok p)]
  cases walk (decode p) <;> simp [encodeResult]

/-- Handoff after the next turn is equivalent to replay with the
original grants cut back by one payment from the actual receipt,
followed by a failing guard on exactly the parameters in that frame. -/
theorem replay (gs : List (Grant F)) (p t : Inputs Word) (k : Nat) :
    Visits gs ⟨0,.pause p⟩ ⟨k+1,.returnToSource t⟩ ↔
      k < credit gs ∧ Visits (shorten k gs) ⟨0,.pause p⟩ ⟨k,.pause t⟩ ∧ Unsafe (decode t) := by
  rw [visits,visits,← fails]
  constructor
  · intro back
    have bill := paid (body Checked.machine).eval p (credit gs)
    have facts := recover (congrArg Report.stop back.symm)
    rw [← back] at bill facts
    change k+1 ≤ credit gs at bill
    rw [shorten_credit (Nat.le_of_lt bill)]
    exact ⟨bill,facts.2.1.symm,facts.2.2⟩
  · rintro ⟨enough,prior,fault⟩
    rw [shorten_credit (Nat.le_of_lt enough)] at prior
    rw [show credit gs = k + (credit gs - (k+1) + 1) by omega, ← grants, ← prior]
    simp only [resume,calls,fault,Report.charge]

/-- A reset is safe even at the largest counter. Any split of the
allowance exposes the same failing increment at the second payment. -/
theorem resumed_overflow (gs : List (Grant F)) :
    Visits gs ⟨0,.pause (encode (args 1 3 1 largest))⟩
      ⟨2,.returnToSource (encode (args 2 3 2 largest))⟩ ↔ 2 ≤ credit gs := by
  rw [replay gs _ _ 1]
  constructor
  · exact And.left
  · intro enough
    refine ⟨enough,?_,?_⟩
    · rw [integer, shorten_credit (Nat.le_of_lt enough)]
      rfl
    · exact (unsafe_iff (decode_ok _)).mp rfl

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Physical
