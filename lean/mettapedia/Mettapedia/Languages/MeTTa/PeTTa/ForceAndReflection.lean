module

public import Mathlib.Data.List.Basic

/-!
# Operational laws separating `Force`, `EvaluationOf`, and `ForceHE`

Formalizes the three distinct `eval` op-code semantics in `langdef/basis/`:
1. **`Force` (`Force.module`)**: double-evaluation `value(a, t), value(t, v)`
   (evaluates its argument to a term, then evaluates that term).
2. **`EvaluationOf` (`Evaluation.module`)**: code-from-data reflection
   `unevaluated(t, u), program(u, p), value(p, v)` (substitutes held bindings
   without running calls, reads the resulting data as program syntax, then
   evaluates that program — matching PeTTa's distinction between literal
   `(eval (quote (+ 1 2)))` returning `(+ 1 2)` and `(let $x (quote (+ 1 2)) (eval $x))`
   returning `3`).
3. **`ForceHE` (`Force.module`)**: single reduction step `step(a, v)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ForceAndReflection

section General

variable {Term Data : Type}

/-- `Force` (`ForceOf`): evaluate argument, then evaluate each resulting term. -/
def forceEval (eval : Term → List Term) (t : Term) : List Term :=
  (eval t).flatMap eval

/-- `EvaluationOf`: read substituted data `u` as program syntax `p` via `readProgram`,
then evaluate `p`. -/
def reflectEval (uneval : Term → List Data) (readProgram : Data → Option Term)
    (eval : Term → List Term) (t : Term) : List Term :=
  (uneval t).flatMap fun u =>
    match readProgram u with
    | some p => eval p
    | none => []

/-- `ForceHE`: perform a single reduction step. -/
def singleStepEval (step : Term → List Term) (t : Term) : List Term :=
  step t

/-- `Force` cancels quoting: if `eval (quote e) = [e]`, then `forceEval (quote e) = eval e`. -/
theorem forceEval_quote (eval : Term → List Term) (quote : Term → Term) (e : Term)
    (hquote : eval (quote e) = [e]) :
    forceEval eval (quote e) = eval e := by
  simp [forceEval, hquote]

/-- `Force` fixes any self-evaluating value (`eval v = [v]`). -/
theorem forceEval_value (eval : Term → List Term) (v : Term) (hval : eval v = [v]) :
    forceEval eval v = [v] := by
  simp [forceEval, hval]

/-- If every output of `eval` is a self-evaluating value, `forceEval` equals `eval`
and is idempotent. -/
theorem forceEval_eq_eval_of_idempotent (eval : Term → List Term)
    (hidem : ∀ t, ∀ v ∈ eval t, eval v = [v]) (t : Term) :
    forceEval eval t = eval t := by
  unfold forceEval
  have hcongr : (eval t).flatMap eval = (eval t).flatMap (fun v => [v]) :=
    List.flatMap_congr fun v hv => hidem t v hv
  rw [hcongr]
  induction (eval t) with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem forceEval_idempotent (eval : Term → List Term)
    (hidem : ∀ t, ∀ v ∈ eval t, eval v = [v]) (t : Term) :
    forceEval eval (forceEval eval t |>.headD t) =
      eval ((forceEval eval t).headD t) :=
  forceEval_eq_eval_of_idempotent eval hidem _

/-- `EvaluationOf` roundtrip: when `uneval t = [u]` and `readProgram u = some p`,
reflection executes `eval p` directly. -/
theorem reflectEval_read (uneval : Term → List Data) (readProgram : Data → Option Term)
    (eval : Term → List Term) (t : Term) (u : Data) (p : Term)
    (huneval : uneval t = [u]) (hread : readProgram u = some p) :
    reflectEval uneval readProgram eval t = eval p := by
  simp [reflectEval, huneval, hread]

/-- If `readProgram` is a left inverse to `encode`, reflecting a held encoding of `p`
agrees identically with `eval p`. -/
theorem reflectEval_encode_roundtrip (uneval : Term → List Data)
    (encode : Term → Data) (readProgram : Data → Option Term)
    (eval : Term → List Term)
    (hinv : ∀ p, readProgram (encode p) = some p)
    (t p : Term) (huneval : uneval t = [encode p]) :
    reflectEval uneval readProgram eval t = eval p :=
  reflectEval_read uneval readProgram eval t (encode p) p huneval (hinv p)

/-- Unreadable data produces an empty answer bag under `EvaluationOf` (silent inertness,
never fabricating an answer). -/
theorem reflectEval_unreadable (uneval : Term → List Data) (readProgram : Data → Option Term)
    (eval : Term → List Term) (t : Term)
    (hnone : ∀ u ∈ uneval t, readProgram u = none) :
    reflectEval uneval readProgram eval t = [] := by
  unfold reflectEval
  have hcongr :
      (uneval t).flatMap (fun u => match readProgram u with | some p => eval p | none => []) =
        (uneval t).flatMap (fun _ => []) :=
    List.flatMap_congr fun u hu => by simp [hnone u hu]
  rw [hcongr]
  induction (uneval t) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `Force` fails whenever evaluating the outer argument fails (`[]`). -/
theorem forceEval_empty (eval : Term → List Term) (t : Term) (h : eval t = []) :
    forceEval eval t = [] := by
  simp [forceEval, h]

/-- `ForceHE` agrees with `eval` on a term whose single step already reaches a normal
form, and differs when multi-step normalization is required. -/
theorem singleStep_eq_eval_of_one_step (step eval : Term → List Term) (t v : Term)
    (hstep : step t = [v]) (heval : eval t = [v]) :
    singleStepEval step t = eval t := by
  rw [singleStepEval, hstep, heval]

end General

section Controls

/-- Minimal term algebra distinguishing `Force`, `EvaluationOf`, and `ForceHE`. -/
inductive ToyTerm where
  | num (n : Nat)
  | add (a b : ToyTerm)
  | wrap (t : ToyTerm)       -- one-step wrapper `f(0) ~> (+ 1 2)`
  | quote (t : ToyTerm)      -- syntax quotation
  | heldVar (t : ToyTerm)    -- substituted held variable `$x := t`
deriving DecidableEq, Repr

def toyStep : ToyTerm → List ToyTerm
  | .wrap t => [t]
  | .add (.num a) (.num b) => [.num (a + b)]
  | .quote t => [t]
  | .heldVar t => [t]
  | other => [other]

def toyEval : ToyTerm → List ToyTerm
  | .num n => [.num n]
  | .add a b =>
      (toyEval a).flatMap fun va =>
        (toyEval b).flatMap fun vb =>
          match va, vb with
          | .num x, .num y => [.num (x + y)]
          | _, _ => [.add va vb]
  | .wrap t => toyEval t
  | .quote t => [t]
  | .heldVar t => [t]

/-- `unevaluated`: substitutes held variables without evaluating outer calls or quotes. -/
def toyUneval : ToyTerm → List ToyTerm
  | .heldVar t => [t]
  | other => [other]

/-- Three-way separation theorem (positive + negative controls):
1. On literal `(quote (+ 1 2))`:
   - `Force` evaluates twice and yields `3`;
   - `EvaluationOf` reads `(quote (+ 1 2))` as a quoted program and yields syntax `(+ 1 2)`.
2. On substituted held variable `($x := (+ 1 2))`:
   - `EvaluationOf` reads `(+ 1 2)` and evaluates it to `3`.
3. On two-step `wrap (+ 1 2)`:
   - `Force` / `toyEval` normalizes all the way to `3`;
   - `ForceHE` (`singleStepEval`) performs only one step and yields `(+ 1 2)`. -/
theorem three_eval_disciplines_distinct :
    let e := ToyTerm.add (.num 1) (.num 2)
    forceEval toyEval (.quote e) = [.num 3] ∧
      reflectEval toyUneval some toyEval (.quote e) = [e] ∧
      reflectEval toyUneval some toyEval (.heldVar e) = [.num 3] ∧
      forceEval toyEval (.wrap e) = [.num 3] ∧
      singleStepEval toyStep (.wrap e) = [e] ∧
      forceEval toyEval (.quote e) ≠ reflectEval toyUneval some toyEval (.quote e) ∧
      forceEval toyEval (.wrap e) ≠ singleStepEval toyStep (.wrap e) := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.ForceAndReflection
