module

public import Mettapedia.Languages.Lean.Spec.InferenceView
public import Mettapedia.Machines.TypeMemoCalls

/-!
# Checked and unchecked inference over binding views

A request for the result of an application may follow the function
without checking its argument. A later checked request needs the
argument even when the result type does not mention it. The two
visitors below share a cache only in the direction where every
successful answer is preserved.

The checked procedure is the syntactic fragment of `Spec.infer`.
It can leave a well-typed expression undecided. Its depth and all
inputs to the judgment belong to the question.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView

open Lean4Lean Mettapedia.Machines.SyntaxView
open Mettapedia.Machines

/-- On a product the two universes are needed. On an application the
argument is needed only for a dependent result. On a lambda the domain
is used as syntax, without checking that it is itself a type. -/
def previewRule (E : Env) (layer : Layer (Child Expr Context (Option Expr))) (Γ : Context) :
    Option Expr :=
  match layer with
  | .bvar i => Γ i
  | .sort u => some (.sort (.succ u))
  | .const c ls => (E.lookup c).map fun ci => ci.type.instL ls
  | .app f a =>
    match f.visit Γ with
    | some (.forallE _ B) => some (instantiate B a.force)
    | _ => none
  | .lam A b => (b.visit (extend Γ A.force)).map (.forallE (A.force ()))
  | .forallE A b =>
    match A.visit Γ, b.visit (extend Γ A.force) with
    | some (.sort u), some (.sort v) => some (.sort (.imax u v))
    | _, _ => none
  | .letE A v b =>
    (b.visit (extend Γ A.force)).map fun B => instantiate B v.force
  | .lit (.natVal _) => some (.const natName [])
  | .lit (.strVal _) => some (.const stringName [])
  | .proj .. => none

def preview (E : Env) : Procedure Layer Expr Context (Option Expr) :=
  ⟨fun _ => none, fun _ => previewRule E⟩

private theorem preview_step (E : Env) :
    (preview E).step = fun _ => previewRule E := rfl

variable {ext : Bool} {E : Env} {U : Nat} {safety : DefinitionSafety}

/-- Every successful checked derivation computes the preview's type.
This is one implication. There is no premise about the success or
failure of unchecked evaluation. -/
theorem preview_of_infer {fuel : Nat} {Γ : List LocalDecl} {e t : Expr}
    (ok : infer ext E U safety fuel Γ e = some t) :
    (preview E).direct expose fuel e (localTy? Γ) = some t := by
  induction fuel generalizing e Γ t with
  | zero => cases ok
  | succ n ih =>
    rw [Procedure.direct, preview_step]
    cases e with
    | bvar => exact ok
    | proj => cases ok
    | sort =>
      simp only [infer] at ok
      split at ok
      · exact ok
      · cases ok
    | const =>
      simp only [infer] at ok
      split at ok
      · next ci hit =>
        split at ok
        · simpa only [expose, Functor.map, previewRule, hit, Option.map_some] using ok
        · cases ok
      · cases ok
    | app f a =>
      simp only [infer] at ok
      split at ok
      · next A B hf =>
        split at ok
        · simp only [expose, Functor.map, previewRule, ih hf, instantiate_eq]
          exact ok
        · cases ok
      · cases ok
    | lam A b =>
      simp only [infer] at ok
      split at ok
      · obtain ⟨B, hb, rfl⟩ := Option.map_eq_some_iff.mp ok
        simp only [expose, Functor.map, previewRule, extend_domain, ih hb, Option.map_some]
      · cases ok
    | forallE A b =>
      simp only [infer] at ok
      split at ok
      · next u v hA hb =>
        simp only [expose, Functor.map, previewRule, extend_domain, ih hA, ih hb]
        exact ok
      · cases ok
    | letE A v b =>
      simp only [infer] at ok
      split at ok
      · split at ok
        · split at ok
          · obtain ⟨B, hb, rfl⟩ := Option.map_eq_some_iff.mp ok
            simp only [expose, Functor.map, previewRule, extend_let Γ A v, ih hb,
              Option.map_some, instantiate_eq]
          · cases ok
        · cases ok
      · cases ok
    | lit l =>
      cases l <;> simp only [infer] at ok <;> split at ok
      all_goals first | cases ok | split at ok <;> first | exact ok | cases ok

variable {X K A : Type} {a : Access Layer Expr X}

/-- A key may name an open term. The assignment of keys to these
questions is fixed over a run, including the supplying environment. -/
structure Request (X : Type) where
  input : X
  context : List LocalDecl
  env : Env
  ext : Bool
  universes : Nat
  safety : DefinitionSafety
  depth : Nat

inductive Failure where
  | noResult

def outcome : Option Expr → Except Failure Expr
  | none => .error .noResult
  | some t => .ok t

theorem outcome_ok {o : Option Expr} {t : Expr} :
    outcome o = .ok t ↔ o = some t := by
  cases o <;> simp [outcome]

def resolveAt (a : Access Layer Expr X) (r : Request X) (check : Bool) : Option Expr :=
  if check then atPlace r.ext r.env r.universes r.safety a r.depth r.context r.input
  else (preview r.env).run expose a r.depth r.input (localTy? r.context)

theorem preview_of_checked (law : a.Accurate expose) (r : Request X) {t : Expr}
    (ok : resolveAt a r true = some t) : resolveAt a r false = some t := by
  simp only [resolveAt, ite_true, infer_eq law] at ok
  simp only [resolveAt, Bool.false_eq_true, ite_false, Procedure.through_view _ _ law]
  exact preview_of_infer ok

def service (law : a.Accurate expose) (requests : K → Request X) :
    TypeMemo.Procedure K Expr Expr Failure where
  infer k check := outcome (resolveAt a (requests k) check)
  close k := a.read (requests k).input
  forget := by
    intro k t yes
    exact outcome_ok.mpr (preview_of_checked law _ (outcome_ok.mp yes))

/-- The materialized reference visitor, with neither a memo nor a place. -/
def reference (read : X → Expr) (requests : K → Request X) (q : TypeMemo.Query K) :
    TypeMemo.Reply Failure Expr Expr :=
  let r := requests q.key
  let e := read r.input
  let type := if q.check then infer r.ext r.env r.universes r.safety r.depth r.context e
    else (preview r.env).direct expose r.depth e (localTy? r.context)
  match type with
  | none => .error .noResult
  | some t => .ok (t, if q.value then some e else none)

theorem answer_eq (law : a.Accurate expose) (requests : K → Request X) :
    TypeMemo.answer (service law requests) = reference a.read requests := by
  funext q
  rcases q with ⟨k, check, want⟩
  cases check <;> simp only [TypeMemo.answer, TypeMemo.compute, service, reference,
    resolveAt, Bool.false_eq_true, ite_false, ite_true, infer_eq law,
    Procedure.through_view _ _ law]
  all_goals generalize requests k = r
  · cases (preview r.env).direct expose r.depth (a.read r.input) (localTy? r.context) <;> rfl
  · cases infer r.ext r.env r.universes r.safety r.depth r.context (a.read r.input) <;> rfl

variable [DecidableEq K] {requests : K → Request X} {cache : TypeMemo.Table K Expr Expr}

/-- A client may branch on any earlier response, including a failure. -/
theorem memo_run (law : a.Accurate expose) (initial : TypeMemo.Valid (service law requests) cache)
    (save : TypeMemo.Retain K Expr Expr) (p : TypeMemo.Routine K Expr Expr Failure A) :
    let r := TypeMemo.execute (service law requests) save cache p
    let direct := ReadOnlyQuery.run (reference a.read requests) p
    r.result = direct.answer ∧ TypeMemo.Valid (service law requests) r.table ∧
      r.closes ≤ r.searches ∧ r.searches ≤ direct.reads.length := by
  simpa only [answer_eq] using TypeMemo.execute_spec save p initial

/-- An accepted checked answer has the stated type in the source theory,
also when the caller never requests materialization. -/
theorem memo_typed (law : a.Accurate expose) (initial : TypeMemo.Valid (service law requests) cache)
    {k : K} {want keep : Bool} {t : Expr} {v : Option Expr}
    {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (ok : (TypeMemo.resolve (service law requests) cache ⟨k,true,want⟩ keep).reply = .ok (t,v)) :
    let r := requests k
    TypedHasType r.ext pg r.env eqs r.universes r.safety r.context (a.read r.input) t ∧
      v = if want then some (a.read r.input) else none := by
  rw [(TypeMemo.resolve_spec initial _ keep).1, answer_eq] at ok
  simp only [reference, ite_true] at ok
  split at ok
  · cases ok
  · next ty inferred =>
    cases ok
    exact ⟨infer_sound inferred, rfl⟩

end Mettapedia.Languages.Lean.Spec.ExpressionView
