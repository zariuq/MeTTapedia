module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativePrimitiveRecursion

/-!
# Compiling two-clause recursion with a changing parameter

The source has equations f 0 x = z and f (succ k) x = s. The step
can call f k on computed arguments, including results of other calls.
Compile the recursive occurrence to an application of an induction
hypothesis of function type. Predecessor, hypothesis and parameter
occupy three different slots.

The result concerns the binary natural-number fragment, not parsing,
pattern coverage for arbitrary families, or C implementation correctness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EquationRecursion

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativeNaturalVectorFamilies
open CumulativePiSigmaId.NativePrimitiveRecursion

/-- Only the successor clause can mention the predecessor or recur. -/
inductive Body : Bool → Type where
  | argument {b} : Body b
  | zero {b} : Body b
  | succ {b} : Body b → Body b
  | previous : Body true
  | call : Body true → Body true

variable {b : Bool} {n m : ℕ}

def Body.read {b : Bool} (k : ℕ) (earlier : ℕ → ℕ) (x : ℕ) : Body b → ℕ
  | .argument => x
  | .zero => 0
  | .succ u => u.read k earlier x + 1
  | .previous => k
  | .call u => earlier (u.read k earlier x)

def eval (z : Body false) (s : Body true) : ℕ → ℕ → ℕ
  | 0, x => z.read 0 id x
  | k+1, x => s.read k (eval z s k) x

def Body.emit {b : Bool} (x k ih : Tower.Tm n) : Body b → Tower.Tm n
  | .argument => x
  | .zero => zeroTm
  | .succ u => succApp (u.emit x k ih)
  | .previous => k
  | .call u => .app ih (u.emit x k ih)

theorem Body.substitute (body : Body b) (σ : Sub Tower.Head n m) (x k ih : Tower.Tm n) :
    subst σ (body.emit x k ih) = body.emit (subst σ x) (subst σ k) (subst σ ih) := by
  induction body <;> simp_all [Body.emit, zeroTm, succApp, subst]

def arrow : Tower.Tm n := .pi natTm natTm

def base (z : Body false) : Tower.Tm 0 :=
  .lam (z.emit (.var 0) zeroTm (.lam (.var 0)))

def step (s : Body true) : Tower.Tm 0 :=
  .lam (.lam (.lam (s.emit (.var 0) (.var 2) (.var 1))))

def compile (z : Body false) (s : Body true) : Tower.Tm 0 :=
  program (constantMotive arrow) (base z) (step s)

def Represents (t : Tower.Tm 0) (f : ℕ → ℕ) : Prop :=
  ∀ x, Computes (.app t (numeral x)) (numeral (f x))

theorem Body.realizes (body : Body b) (k x : ℕ) {ih : Tower.Tm 0} {f : ℕ → ℕ}
    (runCall : Represents ih f) :
    Computes (body.emit (numeral x) (numeral k) ih) (numeral (body.read k f x)) := by
  induction body with
  | argument | zero | previous => exact .refl
  | succ u induction => exact induction.appArg (.const succName)
  | call u induction => exact (induction.appArg ih).trans (runCall _)

theorem identity : Represents (.lam (.var 0)) id := by
  intro x
  exact Computes.beta (.var 0) (numeral x)

theorem base_realizes (z : Body false) : Represents (base z) (fun x => z.read 0 id x) := by
  intro x
  refine (Computes.beta _ _).trans ?_
  unfold inst0
  rw [Body.substitute]
  exact z.realizes 0 x identity

theorem step_realizes (s : Body true) (k : ℕ) {ih : Tower.Tm 0} {f : ℕ → ℕ}
    (calls : Represents ih f) :
    Represents (.app (.app (step s) (numeral k)) ih) (fun x => s.read k f x) := by
  intro x
  refine (((Computes.beta _ _).appFun _).appFun _).trans ?_
  simp only [inst0, subst, Body.substitute]
  refine ((Computes.beta _ _).appFun _).trans ?_
  simp only [inst0, subst, Body.substitute]
  refine (Computes.beta _ _).trans ?_
  simp only [inst0, Body.substitute]
  change Computes
    (s.emit (numeral x)
      (inst0 (numeral x) (subst (liftSub (subst0 ih)) (rename wk (rename wk (numeral k)))))
      (inst0 (numeral x) (rename wk ih))) _
  rw [subst_liftSub_wk]
  simp only [inst0_rename_wk]
  rw [show subst (subst0 ih) (rename wk (numeral k)) = numeral k from
    inst0_rename_wk _ _]
  exact s.realizes k x calls

theorem run_realizes (z : Body false) (s : Body true) (n : ℕ) :
    Represents (run (constantMotive arrow) (base z) (step s) n) (eval z s n) := by
  induction n with
  | zero =>
    intro x
    rw [eval]
    exact ((run_zero ..).appFun _).trans (base_realizes z x)
  | succ n ih =>
    intro x
    rw [eval]
    exact ((run_succ ..).appFun _).trans (step_realizes s n ih x)

theorem correct (z : Body false) (s : Body true) (n x : ℕ) :
    Computes (.app (.app (compile z s) (numeral n)) (numeral x))
      (numeral (eval z s n x)) :=
  ((program_applies ..).appFun _).trans (run_realizes z s n x)

theorem Body.typed {Γ : Tower.Ctx n} {x k ih : Tower.Tm n} (body : Body b)
    (arg : Presentation.HasType rules Γ x natTm) (prev : Presentation.HasType rules Γ k natTm) (calls : Presentation.HasType rules Γ ih arrow) :
    Presentation.HasType rules Γ (body.emit x k ih) natTm := by
  induction body with
  | argument => exact arg
  | previous => exact prev
  | zero => exact zeroTm_hasType
  | succ _ induction => exact succApp_hasType induction
  | call _ induction => exact .appElim calls induction

theorem well_typed (z : Body false) (s : Body true) :
    Presentation.HasType rules .nil (compile z s) (.pi natTm arrow) := by
  refine program_typed ?_ ?_ ?_
  · refine .cumul (.piForm natTm_hasType (.sort _) natTm_hasType (.sort _) (.sorts _ _)) ?_
    intro valuation
    exact Nat.zero_le _
  · exact .lamIntro (z.typed (.var 0) zeroTm_hasType (.lamIntro (.var 0)))
  · exact .lamIntro (.lamIntro (.lamIntro (s.typed (.var 0) (.var 2) (.var 1))))

def addition : Body true := .succ (.call .argument)
def advance : Body true := .call (.succ .argument)

theorem addition_eq (n x : ℕ) : eval .argument addition n x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem advance_eq (n x : ℕ) : eval .argument advance n x = x + n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change eval .argument advance n (x+1) = _
    rw [ih]
    omega

/-- Two well-typed slot choices can have different meanings. -/
theorem slot_counterexample :
    Presentation.HasType rules .nil (compile .argument .previous) (.pi natTm arrow) ∧
    Presentation.HasType rules .nil (compile .argument .argument) (.pi natTm arrow) ∧
    eval .argument .previous 1 4 ≠ eval .argument .argument 1 4 :=
  ⟨well_typed .., well_typed .., by decide⟩

end Mettapedia.Languages.MeTTa.Relay.EquationRecursion
