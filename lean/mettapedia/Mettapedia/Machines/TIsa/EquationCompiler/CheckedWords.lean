module

public import Mettapedia.Machines.TIsa.EquationCompiler.Slices
public import Mettapedia.Machines.TIsa.SignedArithmetic
public import Mettapedia.Machines.TIsa.SignedOverflow

/-!
# Checked arithmetic at the equation boundary

The equation reads signed integers. A subexpression outside the
signed range calls for handoff, even if a surrounding expression
would return to the range. On the machine each of the three operations
has its own hardware overflow test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Checked

open PreparedWordGuards (Fits word_fits decode_in_range checkedAdd checkedSub)
open SignedOverflow

inductive Op where
  | plus | minus | times
  deriving DecidableEq, Repr

def integer : Op → Int → Int → Int
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)

def pack (v : Int) : Option Word :=
  if Fits (2^63) v then some (BitVec.ofInt 64 v) else none

theorem pack_word (x : Word) : pack x.toInt = some x := by
  rw [pack,ite_eq_left (word_fits _),BitVec.ofInt_toInt]

theorem outside {v : Int} (bad : ¬Fits (2^63) v) : pack v = none := by
  rw [pack,ite_eq_right bad]

def reference (op : Op) (a b : Word) : Option Word := pack (integer op a.toInt b.toInt)

def machine : Op → Word → Word → Option Word
  | .plus => checkedAdd
  | .minus => checkedSub
  | .times => fun a b => (SignedArithmetic.product a b).toOption

theorem on_words (op : Op) (a b : Word) : machine op a b = reference op a b := by
  cases op with
  | plus =>
    rw [machine,checkedAdd_eq]
    simp only [reference,integer]
    cases h : a.saddOverflow b with
    | true =>
      rw [outside ((add_overflow_characterized _ _).2.1.mp h)]
      rfl
    | false =>
      rw [← add_exact_of_clear _ _ h,pack_word]
      rfl
  | minus =>
    rw [machine,checkedSub_eq]
    simp only [reference,integer]
    cases h : a.ssubOverflow b with
    | true =>
      rw [outside ((sub_overflow_characterized _ _).2.1.mp h)]
      rfl
    | false =>
      rw [← sub_exact_of_clear _ _ h,pack_word]
      rfl
  | times =>
    simp only [machine,reference,integer]
    unfold pack
    split
    · rename_i h
      rw [(SignedArithmetic.product_ok _ _ _).mpr (decode_in_range _ h).symm]
      rfl
    · rename_i h
      have fail : SignedArithmetic.product a b = .error .overflow := by
        apply (SignedArithmetic.product_overflow _ _).mpr
        rintro ⟨z,eq⟩
        exact h (eq.symm ▸ word_fits z)
      rw [fail]
      rfl

theorem exact_result (op : Op) (a b c : Word) :
    machine op a b = some c ↔ integer op a.toInt b.toInt = c.toInt := by
  rw [on_words]
  unfold reference pack
  constructor
  · intro h
    split at h
    · rename_i range
      cases h
      exact (decode_in_range _ range).symm
    · contradiction
  · intro eq
    rw [eq,ite_eq_left (word_fits _),BitVec.ofInt_toInt]

abbrev Algebra := Op → Word → Word → Option Word

/-- An authored body can place its arithmetic operations under any
number of binders and branches. The operator parameters are the sole
point at which it selects an arithmetic interpretation. -/
theorem signed_runs {n : Nat} (body : Algebra → Body Word (Fin n))
    (ok : (body reference).Valid) (args : Fin n → Word) (slices : List (Slice n Word)) :
    slices.foldl (more (body machine)) ⟨0,.pause args⟩ =
      calls (body reference).eval (slices.map Slice.budget).sum args := by
  have ops : machine = reference := funext fun op => funext fun a => funext (on_words op a)
  rw [ops,runs _ ok]

theorem intermediate :
    let a : Word := BitVec.intMax 64
    machine .plus a 1 = none ∧ (a + 1 - 1) = a ∧
    machine .times (BitVec.intMin 64) (-1) = none ∧
    machine .minus (BitVec.intMin 64) 1 = none := by decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.Checked
