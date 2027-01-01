module

public import Mettapedia.Languages.Lean.Spec.ValidateView
public import Mettapedia.Machines.TypeMemoDemandSeries

/-!
# Three kinds of inference request on a Lean binding view

The stored type may have been obtained without validating arguments.
A successful validation can fill just the checked bit. A subsequent
request for both need only compute the missing observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView.Validation

open Mettapedia.Machines
open Mettapedia.Machines.SyntaxView
open Mettapedia.Machines.TypeMemo.Demand

variable {X K A : Type} {a : Access Layer Expr X} {requests : K → Request X}

/-- A validation does not package either the input or its type. -/
def test (a : Access Layer Expr X) (requests : K → Request X) (k : K) :
    Except Failure (Option Expr) :=
  let r := requests k
  if validate r.ext r.env r.universes r.safety a r.depth r.input (localTy? r.context)
  then .ok none else .error .noResult

theorem test_eq (law : a.Accurate expose) (k : K) :
    test a requests k = TypeMemo.Demand.reference (service law requests) k .validate := by
  simp only [test, TypeMemo.Demand.reference, service, resolveAt, Ask.check, Ask.want,
    ite_true, atPlace, validate_eq]
  cases (typing (requests k).ext (requests k).env (requests k).universes (requests k).safety).run
      expose a (requests k).depth (requests k).input (localTy? (requests k).context) <;> rfl

/-- Only the observation requested at this call, on ordinary syntax. -/
def materialized (read : X → Expr) (requests : K → Request X) (q : K × Ask) :
    Except Failure (Option Expr) :=
  let r := requests q.1
  let input := read r.input
  let ty := if q.2.check then infer r.ext r.env r.universes r.safety r.depth r.context input
    else (preview r.env).direct expose r.depth input (localTy? r.context)
  match ty with
  | none => .error .noResult
  | some t => .ok (if q.2.want then some t else none)

theorem reply_eq (law : a.Accurate expose) :
    reply (service law requests) = materialized a.read requests := by
  funext q
  rcases q with ⟨k, question⟩
  cases question <;>
    simp only [reply, TypeMemo.Demand.reference, service, materialized, resolveAt, Ask.check, Ask.want,
      Bool.false_eq_true, ite_false, ite_true, infer_eq law, Procedure.through_view _ _ law]
  all_goals generalize requests k = r
  · cases (preview r.env).direct expose r.depth (a.read r.input) (localTy? r.context) <;> rfl
  · cases infer r.ext r.env r.universes r.safety r.depth r.context (a.read r.input) <;> rfl
  · cases infer r.ext r.env r.universes r.safety r.depth r.context (a.read r.input) <;> rfl

/-- Receiving a successful validation establishes an existential
typing judgment for the original term, including on a cache hit. -/
theorem success (law : a.Accurate expose) {k : K} {row : Row Expr}
    {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (good : Good (service law requests) k row)
    (ok : (resolve (service law requests) (test a requests) k .validate row).answer = .ok none) :
    let r := requests k
    ∃ t, TypedHasType r.ext pg r.env eqs r.universes r.safety r.context (a.read r.input) t := by
  rw [(resolve_spec .validate good (test_eq law k)).1, ← test_eq law k] at ok
  unfold test at ok
  dsimp only at ok
  split at ok
  · next valid => exact validate_sound law valid
  · contradiction

variable [DecidableEq K] {start : Cache K Expr}

theorem interleaving (law : a.Accurate expose) (valid : Valid (service law requests) start)
    (keep : Policy K Expr) (client : Routine K Expr Failure A) :
    let r := execute (service law requests) (test a requests) keep start client
    let obs := ReadOnlyQuery.run (materialized a.read requests) client
    r.answer = obs.answer ∧ Valid (service law requests) r.cache ∧
    r.checks ≤ count Ask.check obs.reads ∧ r.types ≤ count Ask.want obs.reads := by
  simpa only [reply_eq] using execute_spec (keep := keep) client valid (test_eq law)

end Mettapedia.Languages.Lean.Spec.ExpressionView.Validation
