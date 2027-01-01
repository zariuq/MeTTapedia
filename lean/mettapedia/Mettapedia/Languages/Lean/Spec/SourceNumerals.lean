module

public import Mettapedia.Machines.NumeralDemand
public import Mettapedia.Languages.Lean.Spec.LiteralAdmission

/-!
# Resource stops and the meaning of source numerals

Admission of the equations is an obligation on the environment. The
word size, count range and byte budget constrain just the evaluation
of a particular occurrence. Failure of the latter check does not
remove an equation or imply that a proposed equality is false.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Numerals

open Lean4Lean NatLitArith
open Mettapedia.Machines.NumeralDemand

def operation : Operation → NatOp
  | .power => .pow
  | .shift => .shiftLeft

/-- Only the success branch asks for the result. -/
def reduce (p : Policy) (op : Operation) (x n : Nat) : Except Stop Nat :=
  match guard p op x n with
  | some stop => .error stop
  | none => .ok (op.value x n)

variable {E : Env} {eqs : Equation → Prop} {eqL : List Equation} {fuel U : Nat}
  {p q : Policy} {op : Operation} {x n v : Nat}

theorem reduces_iff :
    reduce p op x n = .ok v ↔ Allowed p op x n ∧ op.value x n = v := by
  rw [← passes]
  unfold reduce
  cases guard p op x n <;> simp

theorem larger (h : reduce p op x n = .ok v) (w : q.word = p.word)
    (cnt : p.count ≤ q.count) (size : p.budget ≤ q.budget) :
    reduce q op x n = .ok v := by
  obtain ⟨pay, result⟩ := reduces_iff.mp h
  exact reduces_iff.mpr ⟨passes.mp (more w cnt size (passes.mpr pay)), result⟩

/-- A resource stop cannot exclude even the exact result. The
conversion holds equally in contexts containing open variables. -/
theorem meaning (licensed : LiteralAdmission.Valid E eqs (operation op))
    (s : _root_.Lean.DefinitionSafety) (Γ : List LocalDecl) (U x n : Nat) :
    TypedDefEq true .strictNeverZero E eqs U s Γ
      (app2 (operation op).name (litE x) (litE n)) (litE (op.value x n)) natE := by
  have value := LiteralAdmission.reuse licensed U s Γ x n
  cases op <;> exact value

/-- From checked defining equations and a successful evaluation,
obtain both a typed conversion and a bound on the resulting bits. -/
theorem sound (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (yes : LiteralAdmission.check E eqL fuel (operation op))
    (answer : reduce p op x n = .ok v)
    (s : _root_.Lean.DefinitionSafety) (Γ : List LocalDecl) (U : Nat) :
    TypedDefEq true .strictNeverZero E eqs U s Γ
      (app2 (operation op).name (litE x) (litE n)) (litE v) natE ∧
    v.size ≤ max 1 (8 * p.budget) := by
  obtain ⟨pay, rfl⟩ := reduces_iff.mp answer
  exact ⟨meaning (LiteralAdmission.checked closed allowed yes) s Γ U x n,
    size_bound (passes.mpr pay)⟩

/-- The conservative estimate for this power is 24 bytes. Both
checks refer to the very same expression in the very same theory. -/
theorem stopped_conversion (licensed : LiteralAdmission.Valid E eqs .pow)
    (s : _root_.Lean.DefinitionSafety) (Γ : List LocalDecl) (U : Nat) :
    let p : Policy := ⟨8, by decide, 4294967295, 16⟩
    reduce p .power 2 3 = .error .size ∧
    reduce { p with budget := 24 } .power 2 3 = .ok 8 ∧
    TypedDefEq true .strictNeverZero E eqs U s Γ
      (app2 `Nat.pow (litE 2) (litE 3)) (litE 8) natE := by
  refine ⟨?_, ?_, meaning (op := .power) licensed s Γ U 2 3⟩
  · have stopped : guard ⟨8, by decide, 4294967295, 16⟩ .power 2 3 = some .size := by decide
    simp [reduce, stopped]
  · rw [reduces_iff]
    exact ⟨passes.mp (by decide), by decide⟩

end Mettapedia.Languages.Lean.Spec.Source.Numerals
