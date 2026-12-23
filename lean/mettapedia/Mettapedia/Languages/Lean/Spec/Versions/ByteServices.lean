module

public import Mettapedia.Languages.Lean.Spec.Versions.ByteOperations
public import Mettapedia.Languages.Lean.Spec.Versions.Opacity

/-!
# Reusing a checked byte-array operation

A successful equation check licenses the fast result for any byte
sequence over the checked alphabet, also after further declarations
have been admitted. A miss grants no equation. In particular it is
not a refusal of the input document.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes

open NatLitArith (litE natE)

inductive Operation
  | size
  | get (index : Nat)

def Operation.subject (k : Constructors) (xs : List UInt8) : Operation → Expr
  | .size => sizeOfList k (elements xs)
  | .get i => lookup k (elements xs) (litE i)

def Operation.value (xs : List UInt8) : Operation → Nat
  | .size => xs.length
  | .get i => result xs i

/-- Each license includes the constructor signature checks. -/
def authorize (v : Revision) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (fuel : Nat)
    (k : Constructors) (alphabet : List UInt8) (op : Operation) : Bool :=
  match v with
  | .v436 => false
  | .v438 => check E k && match op with
    | .size => checkSize pg E eqL fuel k alphabet
    | .get _ => checkLookup pg E eqL fuel k alphabet

def covered (alphabet xs : List UInt8) : Bool := xs.all alphabet.contains

variable {v : Revision} {pg : ProjGuardPolicy} {E E' : Env} {eqs eqs' : Equation → Prop}
    {alphabet xs : List UInt8} {eqL : List Equation} {fuel : Nat} {k : Constructors}
    {op : Operation}

theorem covered_iff : covered alphabet xs = true ↔ xs ⊆ alphabet := by
  simp [covered,List.all_eq_true,List.subset_def]

/-- Every authorized answer is an equality on the corresponding
expanded term, throughout an environment extension. -/
theorem reuse (closed : EnvClosed E eqs) (law : ∀ df ∈ eqL, eqs df)
    (allowed : authorize v pg E eqL fuel k alphabet op = true)
    (use : covered alphabet xs = true) (history : E.LE E')
    (equations : ∀ df, eqs df → eqs' df) (Γ : List LocalDecl) :
    v = .v438 ∧ elaborate v E xs = some (expand k xs) ∧
    TypedDefEq true pg E' eqs' 0 .safe Γ
      (op.subject k xs) (litE (op.value xs)) natE := by
  cases v with
  | v436 => contradiction
  | v438 =>
    obtain ⟨signature,license⟩ := Bool.and_eq_true_iff.mp allowed
    have ready := check_iff.mp signature
    refine ⟨rfl,elaborate_iff.mpr ⟨rfl,k,ready,rfl⟩,?_⟩
    apply TypedDefEq.ofView (Env.View.of_le history) equations
    apply TypedDefEq.weak0 closed _ Γ
    cases op with
    | size => exact size_sound closed law ready license (covered_iff.mp use)
    | get i => exact lookup_sound closed law ready license (covered_iff.mp use) i

/-- Checking the steps at a restricted alphabet licenses exactly
that alphabet's occurrences. Repeated positions are retained. -/
theorem repeated_covered (x : UInt8) (xs : List UInt8) :
    covered [x] (x :: x :: xs) = covered [x] xs := by
  simp [covered]

theorem uncovered_head (x y : UInt8) (ne : y ≠ x) (xs : List UInt8) :
    covered [x] (y :: xs) = false := by
  simp [covered,ne]

end Mettapedia.Languages.Lean.Spec.Revision.Bytes
