module

public import Mettapedia.Languages.Lean.Spec.IteratedAddition

/-!
# Distinguishing literal results without evaluating large powers

An opaque declaration has no defining equation in the file. A reference
implementation can still give some reserved names a literal interpretation.
The observation below excludes a proposed result only when this alternative
also fails. It grants no evaluation rule for the opaque declaration.

The count bound is a parameter of this observation. At a positive exponent
within the bound, positivity alone can exclude zero. It gives no reason
to reject a positive answer merely because exponentiation would take too
much work. For a shift, the proposed result itself bounds the work.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralComparison

open NatLitArith IteratedAddition

/-- An upper approximation. The only limit needed here is the bound on
the second operand of exponentiation. In particular every mathematically
correct shift remains possible, even for an extremely large count. -/
def Possible (limit : Nat) (op : NatOp) (a b k : Nat) : Prop :=
  (op = .pow → b ≤ limit) ∧ op.eval a b = litE k

/-- An incomplete test for disagreement. The positive-power case
does not construct the power, even transiently. -/
def excludes (limit : Nat) (op : NatOp) (a b k : Nat) : Bool :=
  match op with
  | .add => a + b != k
  | .sub => a - b != k
  | .mul => a * b != k
  | .shiftLeft => !matchesOffset a b k
  | .pow =>
    if limit < b then true
    else if b = 0 then k != 1
    else if a = 0 then k != 0
    else k == 0
  | _ => false

theorem power_of_count {limit a b k : Nat} (ok : Possible limit .pow a b k) :
    b ≤ limit ∧ a ^ b = k := by
  exact ⟨ok.1 rfl, by simpa [NatOp.eval, litE] using ok.2⟩

/-- Sound as a negative observation for every count bound. -/
theorem sound {limit : Nat} {op : NatOp} {a b k : Nat} (bad : excludes limit op a b k = true) :
    ¬ Possible limit op a b k := by
  intro ok
  cases op with
  | beq | ble => contradiction
  | add | sub | mul =>
    simp [excludes, Possible, NatOp.eval, litE] at bad ok
    exact bad ok
  | shiftLeft =>
    have heq : offset a b = k := by simpa [offset, NatOp.eval, litE] using ok.2
    simp [excludes, (matchesOffset_iff _ _ _).mpr heq] at bad
  | pow =>
    obtain ⟨count, rfl⟩ := power_of_count ok
    rw [excludes, ite_eq_right (Nat.not_lt.mpr count)] at bad
    split at bad
    · next hn => simp [hn] at bad
    · next hn =>
      split at bad
      · next hz => simp [hz, hn] at bad
      · next nz => exact (Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero nz))) (eq_of_beq bad)

/-- The four exact tests have no false negatives either. -/
theorem exact_at (limit : Nat) (op : NatOp) (a b k : Nat)
    (supported : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shiftLeft) :
    excludes limit op a b k = false ↔ Possible limit op a b k := by
  rcases supported with rfl | rfl | rfl | rfl <;>
    simp [excludes, Possible, NatOp.eval, litE, matchesOffset_iff, offset]

theorem within_width {limit a b k : Nat} (positive : a ≠ 0)
    (consistent : excludes limit .shiftLeft a b k = false) : b < k.size :=
  bound positive (by simpa [excludes] using consistent)

/-- The power test distinguishes a count refusal from a false numerical
claim. Even a plausible positive numeral still needs its own proof. -/
theorem boundaries (limit : Nat) :
    excludes limit .pow 1 (limit + 1) 1 = true ∧
    excludes limit .pow 1 limit 1 = false ∧
    excludes limit .pow 2 0 0 = true ∧
    excludes (limit + 1) .pow 2 1 3 = false ∧
    ¬ Possible (limit + 1) .pow 2 1 3 := by
  simp [excludes, Possible, NatOp.eval, litE, Nat.pow]

end Mettapedia.Languages.Lean.Spec.LiteralComparison
