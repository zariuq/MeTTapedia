module

public import Mettapedia.Languages.Lean.Spec.LiteralContexts
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# Multiplication, with and without a surrounding observation

The implementation in this example is a closed term using Nat.rec
twice. The theory has no addition or multiplication declaration.
Only the types and recursion clauses are finite checks. The answer
on all input pairs, and the impossibility of every other numeral,
follow by induction and separation in the same judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralSeparation.Examples

open NatWeakHead NatShapeLattice NatLitArith Revision Revision.LiteralFunctions

local notation "J" => Derives natTheory 0 _root_.Lean.DefinitionSafety.safe

def fold (z step x : Expr) :=
  Expr.app (.app (.app (.app (.const natRecName [.succ .zero]) (.lam natE natE)) z) step) x

def plusTerm : Expr :=
  .lam natE (.lam natE
    (fold (.bvar 1) (.lam natE (.lam natE (succE (.bvar 0)))) (.bvar 0)))

def timesTerm : Expr :=
  .lam natE (.lam natE
    (fold zeroE (.lam natE (.lam natE (apply₂ plusTerm (.bvar 0) (.bvar 3)))) (.bvar 0)))

private theorem checked {Γ : List LocalDecl} {x y T : Expr}
    (yes : Check.check false natTheory.guard
      (HistoryControls.largeNat.records.foldl Check.extendN Env.empty).hideProofs
      [natRecZeroEq,natRecSuccEq] [] 0 .safe 40 Γ x y T = true) : J Γ x y T := by
  have visible : natTheory.visible =
      (HistoryControls.largeNat.records.foldl Check.extendN Env.empty).hideProofs := by
    change (HistoryControls.largeNat.after Env.empty).hideProofs = _
    rw [Layout.Request.after, Check.extendN_eq]
  rw [← visible] at yes
  apply Core.typed _ yes
  intro df mem
  rw [natTheory_equations_iff]
  simpa using mem

set_option maxHeartbeats 1500000 in
theorem plus_law : Plus natTheory 0 .safe [] plusTerm := by
  constructor <;> apply checked <;> decide +kernel

set_option maxHeartbeats 2400000 in
theorem times_law : Times natTheory 0 .safe [] timesTerm plusTerm := by
  constructor <;> apply checked <;> decide +kernel

theorem computed (m n : Nat) : J [] (call timesTerm m n) (litE (m * n)) natE :=
  (Laws.mul plus_law times_law).eval (basis (.refl _) natTheory_closed) m n

theorem result_iff (m n k : Nat) :
    J [] (call timesTerm m n) (litE k) natE ↔ m * n = k := by
  have proof := computed m n
  exact ⟨fun h => literal_eq .nil (.trans (.symm proof) h), fun same => same ▸ proof⟩

theorem accepted : J [] (call timesTerm 2 3) (litE 6) natE :=
  (result_iff ..).mpr (by decide)

theorem refused : ¬ J [] (call timesTerm 2 3) (litE 7) natE :=
  fun h => (by decide : 2 * 3 ≠ 7) ((result_iff ..).mp h)

/-- The ignored argument is still well typed. -/
theorem forgotten (m n k : Nat) :
    J [] (.app (.lam natE zeroE) (call timesTerm m n))
      (.app (.lam natE zeroE) (litE k)) natE := by
  have left := computed m n
  have right : J [] (litE k) (litE k) natE := (literal_iff .nil).mpr rfl
  exact .trans (.beta (A := natE) (B := natE) natZero_typed (.trans left left.symm))
    (.symm (.beta (A := natE) (B := natE) natZero_typed right))

theorem visible (m n k : Nat) :
    J [] (succE (call timesTerm m n)) (succE (litE k)) natE ↔ m * n = k := by
  have data : Basis natTheory 0 .safe [] := basis (.refl _) natTheory_closed
  have left := unary data.succ (computed m n)
  have reduced : J [] (succE (call timesTerm m n)) (litE (m*n + 1)) natE :=
    .trans left (.symm (data.constructor _))
  constructor
  · intro h
    exact Nat.succ.inj (literal_eq .nil (.trans reduced.symm (.trans h (data.constructor (k+1)).symm)))
  · intro eq
    exact unary data.succ ((result_iff ..).mpr eq)

end Mettapedia.Languages.Lean.Spec.LiteralSeparation.Examples
