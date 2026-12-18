module

public import Mettapedia.Languages.MeTTa.Relay.ReturnedEquations

/-!
# When linked recursive clients can share helpers

A change of signature directs each available call to a slot in another
signature. It can insert unused declarations, reorder slots or identify
several of them. The exact criterion depends on what the client retains:
the numerical operation or the expanded syntax of the returned function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LinkedEquations

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativeNaturalVectorFamilies

variable {h j n : ℕ} {b : Bool}

def Expr.reindex (ρ : Fin h → Fin j) : Expr h b → Expr j b
  | .input => .input
  | .act op a => .act op (a.reindex ρ)
  | .invoke i a x => .invoke (ρ i) (a.reindex ρ) (x.reindex ρ)

def Clauses.reindex (ρ : Fin h → Fin j) (p : Clauses h) : Clauses j :=
  ⟨p.start.reindex ρ, p.next.reindex ρ⟩

variable (ρ : Fin h → Fin j)

section Numerals

variable {v : Fin h → Operation} {w : Fin j → Operation}

theorem Expr.read_reindex (ok : ∀ i, w (ρ i) = v i) (e : Expr h b)
    (k : ℕ) (ih : ℕ → ℕ) (x : ℕ) :
    (e.reindex ρ).read w k ih x = e.read v k ih x := by
  induction e <;> simp_all only [read, reindex]

/-- At successor k, a client can probe an arbitrary helper at (k,x).
No restriction on the arithmetical summarizer is needed. -/
theorem numerical_iff :
    (∀ p : Clauses h, (p.reindex ρ).run w = p.run v) ↔ ∀ i, w (ρ i) = v i := by
  constructor
  · intro test i
    let probe : Clauses h := ⟨.input, .invoke i (.act .previous .input) .input⟩
    funext k x
    exact congrFun (congrFun (test probe) (k+1)) x
  · intro ok p
    funext k
    induction k with
    | zero =>
      funext x
      exact p.start.read_reindex ρ ok 0 id x
    | succ k ih =>
      funext x
      rw [Clauses.run, ih, Clauses.run]
      exact p.next.read_reindex ρ ok ..

end Numerals

section Syntax

variable {v : Fin h → Tower.Tm 0} {w : Fin j → Tower.Tm 0}

theorem Expr.emit_reindex (ok : ∀ i, w (ρ i) = v i) (e : Expr h b)
    (x k ih : Tower.Tm n) :
    (e.reindex ρ).emit w x k ih = e.emit v x k ih := by
  induction e <;> simp_all only [emit, reindex]

private theorem open_closed (t : Tower.Tm 0) :
    inst0 zeroTm (liftClosed t) = t := by
  have eq : (liftClosed t : Tower.Tm 1) = rename wk t :=
    rename_ext (rho := Fin.elim0) (xi := wk) (fun i => Fin.elim0 i) t
  rw [eq, inst0_rename_wk]

/-- Reflection can test the actual helper in the zero clause, without
calling the returned function. Equality is of nameless terms, not of
their normal forms or of their declaration labels. -/
theorem syntax_iff :
    (∀ (p : Clauses h) (k : ℕ), (p.reindex ρ).returned w k = p.returned v k) ↔
      ∀ i, w (ρ i) = v i := by
  constructor
  · intro test i
    let probe : Clauses h := ⟨.invoke i .input .input, .input⟩
    have same := test probe 0
    have eq : (liftClosed (w (ρ i)) : Tower.Tm 1) = liftClosed (v i) :=
      (Tm.app.inj (Tm.app.inj (Tm.lam.inj same)).1).1
    exact (open_closed _).symm.trans ((congrArg (inst0 zeroTm) eq).trans (open_closed _))
  · intro ok p k
    cases k <;> simp only [Clauses.returned, Clauses.heldStep, Clauses.compile,
      Clauses.base, Clauses.step, Clauses.reindex, Expr.emit_reindex ρ ok]

end Syntax

namespace Arithmetic

/-- Use the earlier addition on the recursive result and one instead
of directly constructing its successor. -/
def viaHelper : Clauses 1 :=
  ⟨.input, .invoke 0 (.act (.call .argument) .input) (.act (.succ .zero) .input)⟩

def additions := addLib.extend viaHelper

theorem helper_value (k x : ℕ) : additions.meaning 0 k x = x + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change addLib.meaning 0 (additions.meaning 0 k x) 1 = _
    rw [plus_value, ih, Nat.add_comm 1, Nat.add_assoc]

/-- Every numerical client permits identifying the two slots; some
client inspecting the unevaluated result forbids it. -/
theorem one_slot :
    (∀ p : Clauses 2,
      (p.reindex (fun _ => 0)).run addLib.meaning = p.run additions.meaning) ∧
    ¬ (∀ (p : Clauses 2) (k : ℕ),
      (p.reindex (fun _ => 0)).returned addLib.compiled k = p.returned additions.compiled k) := by
  constructor
  · apply (numerical_iff _).mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext k x
      exact (plus_value k x).trans (helper_value k x).symm
    · rw [Subsingleton.elim j 0]
      rfl
  · intro test
    have same := (syntax_iff _).mp test 0
    change plus.compile Library.empty.compiled = viaHelper.compile addLib.compiled at same
    cases same

end Arithmetic

end Mettapedia.Languages.MeTTa.Relay.LinkedEquations
