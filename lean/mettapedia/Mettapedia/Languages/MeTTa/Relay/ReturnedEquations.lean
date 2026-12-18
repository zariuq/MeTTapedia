module

public import Mettapedia.Languages.MeTTa.Relay.LinkedEquations

/-!
# Returning a function before receiving its argument

In a curried reading of a binary definition, an equation returns a
lambda. A self-call inside that lambda refers to the same module's
closed definition applied to the predecessor. In the induction step it
instead uses the induction hypothesis. These are not the same syntax.
They compute to a common function without applying either to a test input.

The statement concerns the transparent binary natural-number grammar.
No identification of arbitrary live equations and definitions is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LinkedEquations

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativeNaturalVectorFamilies
open CumulativePiSigmaId.NativePrimitiveRecursion
open EquationRecursion (Body Represents arrow)

variable {h n : ℕ} {b : Bool}

private theorem under_input (op : Body b) {x y f g : Tower.Tm n} (k : Tower.Tm n)
    (arg : Computes x y) (ih : Computes f g) :
    Computes (op.emit x k f) (op.emit y k g) := by
  induction op with
  | argument => exact arg
  | zero | previous => exact .refl
  | succ _ step => exact step.appArg (.const succName)
  | call _ step => exact (ih.appFun _).trans (step.appArg g)

/-- A single predecessor computation may feed several nested uses.
Higher-order application retains the function position as well as the operand. -/
theorem Expr.under_call (e : Expr h b) (defs : Fin h → Tower.Tm 0)
    (x k : Tower.Tm n) {f g : Tower.Tm n} (ih : Computes f g) :
    Computes (e.emit defs x k f) (e.emit defs x k g) := by
  induction e with
  | input => exact .refl
  | act op _ arg => exact under_input op k arg ih
  | invoke i _ _ a u => exact ((a.appArg _).appFun _).trans (u.appArg _)

private theorem beneath {x y : Tower.Tm n} (p : Computes x y) :
    Computes (rename wk x) (rename wk y) :=
  p.lift (rename wk) fun _ _ e => e.renameTerms wk

namespace Clauses

variable (p : Clauses h) (defs : Fin h → Tower.Tm 0)

/-- Close the predecessor and the recursive function outside the
one binder that has not received its argument yet. -/
def heldStep (k : ℕ) (recur : Tower.Tm 0) : Tower.Tm 0 :=
  .lam (p.next.emit defs (.var 0) (rename wk (numeral k)) (rename wk recur))

theorem open_step (k : ℕ) (recur : Tower.Tm 0) :
    Computes (.app (.app (p.step defs) (numeral k)) recur) (p.heldStep defs k recur) := by
  refine ((Computes.beta _ _).appFun _).trans ?_
  simp only [inst0, subst, Expr.substitute]
  refine (Computes.beta _ _).trans ?_
  simp only [inst0, subst, Expr.substitute]
  change Computes
    (.lam (p.next.emit defs (.var 0)
      (subst (liftSub (subst0 recur)) (rename wk (rename wk (numeral k))))
      (rename wk recur))) _
  rw [subst_liftSub_wk]
  rw [show subst (subst0 recur) (rename wk (numeral k)) = numeral k from
    inst0_rename_wk _ _]
  exact .refl

/-- Expand references to the original definitions inside a returned lambda.
The successor branch makes a fresh call at the predecessor. -/
def returned : ℕ → Tower.Tm 0
  | 0 => p.base defs
  | k+1 => p.heldStep defs k (.app (p.compile defs) (numeral k))

/-- The induction branch carries the unevaluated eliminator at the
predecessor. Its enclosing lambda is already a shared reduct. -/
def residual : ℕ → Tower.Tm 0
  | 0 => p.base defs
  | k+1 => p.heldStep defs k
    (CumulativePiSigmaId.NativePrimitiveRecursion.run
      (constantMotive arrow) (p.base defs) (p.step defs) k)

theorem returned_reduces (n : ℕ) :
    Computes (p.returned defs n) (p.residual defs n) := by
  cases n with
  | zero => exact .refl
  | succ k =>
    have inside := p.next.under_call defs (.var 0) (rename wk (numeral k))
      (beneath (program_applies (n := 0) (constantMotive arrow) (p.base defs) (p.step defs) k))
    exact inside.lift Tm.lam (fun _ _ reduction => .congLam reduction)

theorem induction_reduces (n : ℕ) :
    Computes (.app (p.compile defs) (numeral n)) (p.residual defs n) := by
  refine (program_applies ..).trans ?_
  cases n with
  | zero => exact run_zero ..
  | succ k => exact (run_succ ..).trans (p.open_step defs k _)

theorem returned_typed (known : Typed defs) (n : ℕ) :
    HasType rules .nil (p.returned defs n) arrow := by
  cases n with
  | zero =>
    exact .lamIntro (p.start.typed known (.var 0) zeroTm_hasType (.lamIntro (.var 0)))
  | succ k =>
    have prev := numeral_typed (n := 0) .nil k
    have self : HasType rules .nil (.app (p.compile defs) (numeral k)) arrow :=
      .appElim (p.well_typed known) prev
    exact .lamIntro (p.next.typed known (.var 0)
      (prev.weaken (extension := natTm)) (self.weaken (extension := natTm)))

theorem apply_later {lib : Fin h → Operation} (known : Matches defs lib) (n : ℕ) :
    Represents (p.returned defs n) (p.run lib n) := by
  cases n with
  | zero => exact p.base_realizes known
  | succ k =>
    intro x
    refine (Computes.beta _ _).trans ?_
    unfold inst0
    rw [Expr.substitute]
    change Computes (p.next.emit defs (numeral x)
      (inst0 (numeral x) (rename wk (numeral k)))
      (inst0 (numeral x) (rename wk (.app (p.compile defs) (numeral k))))) _
    simp only [inst0_rename_wk]
    exact p.next.realizes known k x (p.correct known k)

end Clauses

theorem Library.return_agreement (l : Library h) (p : Clauses h) (n : ℕ) :
    let returned := p.returned l.compiled n
    let checked := Tm.app (p.compile l.compiled) (numeral n)
    HasType rules .nil returned arrow ∧ HasType rules .nil checked arrow ∧
    (∃ common, Computes returned common ∧ Computes checked common) ∧
    Represents returned (p.run l.meaning n) ∧ Represents checked (p.run l.meaning n) :=
  ⟨p.returned_typed _ l.typed n, .appElim (p.well_typed l.typed) (numeral_typed .nil n),
    ⟨_, p.returned_reduces _ n, p.induction_reduces _ n⟩, p.apply_later _ l.realizes n,
    p.correct l.realizes n⟩

end Mettapedia.Languages.MeTTa.Relay.LinkedEquations
