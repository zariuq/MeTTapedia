module

public import Mettapedia.Machines.TIsa.EntryCharge

/-!
# Computing a bounded charge on a walk through the loop body

Use one accumulator. A sequence threads it through both components.
A branch takes the greater of two results starting at the same amount.
Once the amount has exceeded the comparison width, subsequent increments
can stop. Such a result is never used for removing a test.

The traversal below declines nested loops. The semantic theorem in
PrepaidRegion also licenses checking nested bounds when available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.AllowanceHoist

open SourceSyntax WordExecution

def measure : Stmt → ℕ → Option ℕ
  | .seq x y, k => (measure x k).bind (measure y)
  | .branch _ x y, k => do
    let a ← measure x k
    let b ← measure y k
    return max a b
  | .counted .., _ | .early .., _ => none
  | .fund d, k => some (if k < 2 ^ 32 then k + d.toNat else k)
  | _, k => some k

/-- Distinguish an unavailable calculation from an oversized one. -/
theorem measures {c : Stmt} {k f : ℕ} (yes : measure c k = some f) :
    k ≤ f ∧ (f < 2 ^ 32 → f = k + c.costBound) ∧ (k < 2 ^ 33 → f < 2 ^ 33) := by
  induction c generalizing k f with
  | skip | instruction | ret =>
    simp only [measure, Option.some.injEq] at yes
    subst f
    exact ⟨le_rfl, fun _ => rfl, id⟩
  | counted | early => cases yes
  | fund d =>
    rw [measure, Option.some.injEq] at yes
    rw [Statement.costBound]
    have := d.isLt
    split at yes <;> omega
  | seq x y first second =>
    obtain ⟨b, left, right⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨l, a, ax⟩ := first left
    obtain ⟨r, d, dy⟩ := second right
    refine ⟨l.trans r, fun small => ?_, fun limit => dy (ax limit)⟩
    rw [Statement.costBound, d small, a (lt_of_le_of_lt r small), Nat.add_assoc]
  | branch _ x y left right =>
    simp only [measure, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at yes
    obtain ⟨a, ex, b, ey, rfl⟩ := yes
    obtain ⟨l, xcost, xlimit⟩ := left ex
    obtain ⟨_, ycost, ylimit⟩ := right ey
    refine ⟨l.trans (le_max_left ..), fun small => ?_, fun limit =>
      max_lt (xlimit limit) (ylimit limit)⟩
    obtain ⟨sx, sy⟩ := max_lt_iff.mp small
    rw [Statement.costBound, xcost sx, ycost sy]
    omega

/-- The selected copy tests the budget once. A decline uses the
ordinary implementation, with the original budget and all registers. -/
def versioned (c : Stmt) (i n : Reg) (cap : BitVec 32) (flag : Option Reg) : Action :=
  match measure c 0 with
  | none => start (fun s => execute s c) i n cap flag
  | some charge =>
    if 0 < charge ∧ charge < 2 ^ 32 then enter c i n cap flag charge
    else start (fun s => execute s c) i n cap flag

theorem versioned_eq (c : Stmt) (i n : Reg) (cap : BitVec 32) (flag : Option Reg)
    (s : State) (valid : s.spent.toNat ≤ s.budget.toNat) :
    versioned c i n cap flag s = start (fun t => execute t c) i n cap flag s := by
  rw [versioned]
  cases h : measure c 0 with
  | none => rfl
  | some charge =>
    dsimp only
    split
    · next small =>
      have exactCost : charge = c.costBound := by simpa using (measures h).2.1 small.2
      exact enter_eq c i n cap flag exactCost.ge valid
    · rfl

end Mettapedia.Machines.TIsa.AllowanceHoist
