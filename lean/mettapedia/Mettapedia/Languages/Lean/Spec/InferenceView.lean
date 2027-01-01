module

public import Mettapedia.Languages.Lean.Spec.ExpressionView
public import Mettapedia.Languages.Lean.Spec.InferenceSupport

/-!
# Inferring a type by visiting the input

An application visits both children. Only a use in the codomain calls for
the argument's syntax there. A let also checks its value, whether or not
that value is used in the body's type. Local lookup asks for a type, so the
value need not be materialized merely to enter this binder.

The result agrees with `Spec.infer` at each depth. That procedure compares
types syntactically and leaves projections unresolved. Failure has exactly
that meaning here as well.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView

open Lean4Lean Mettapedia.Machines.SyntaxView

/-- Even an unused binder has to be removed. References to its outer
context move down one slot. -/
def instantiate (B : Expr) (argument : Unit → Expr) : Expr :=
  if B.hasLooseBVar 0 then B.inst (argument ()) else B.inst (.sort .zero)

theorem instantiate_eq (B : Expr) (argument : Unit → Expr) :
    instantiate B argument = B.inst (argument ()) := by
  unfold instantiate
  split
  · rfl
  · next h =>
    by_cases same : Expr.sort .zero = argument ()
    · rw [same]
    exact (Expr.inst_eq_iff_unused same B 0).mpr (Bool.eq_false_iff.mpr h)

theorem ignores_argument {B : Expr} (miss : B.hasLooseBVar 0 = false) (f g : Unit → Expr) :
    instantiate B f = instantiate B g := by
  simp only [instantiate, miss, Bool.false_eq_true, ite_false]

theorem needs_argument {B : Expr} (hit : B.hasLooseBVar 0 = true)
    {f g : Unit → Expr} (different : f () ≠ g ()) : instantiate B f ≠ instantiate B g := by
  rw [instantiate_eq, instantiate_eq, ne_eq, Expr.inst_eq_iff_unused different, hit]
  decide

theorem unused_still_lowers (argument : Unit → Expr) :
    instantiate (.bvar 1) argument = .bvar 0 := rfl

abbrev Context := Nat → Option Expr

def extend (Γ : Context) (A : Unit → Expr) : Context
  | 0 => some (A ()).lift
  | i+1 => (Γ i).map Expr.lift

theorem extend_domain (Γ : List LocalDecl) (A : Expr) :
    extend (localTy? Γ) (fun _ => A) = localTy? (.cdecl A :: Γ) := by
  funext i
  cases i <;> rfl

theorem extend_let (Γ : List LocalDecl) (A v : Expr) :
    extend (localTy? Γ) (fun _ => A) = localTy? (.ldecl A v :: Γ) := by
  funext i
  cases i <;> rfl

/-- The immediate rules, with children visited at the smaller depth.
The extra recursion on ordinary syntax is used only for the two literal
expansions. -/
def rule (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (again : Expr → Context → Option Expr)
    (layer : Layer (Child Expr Context (Option Expr))) (Γ : Context) : Option Expr :=
  match layer with
  | .bvar i => Γ i
  | .sort u => if u.WF U then some (.sort (.succ u)) else none
  | .const c ls =>
    match E.lookup c with
    | some ci =>
      if constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
          ls.length = ci.uvars then some (ci.type.instL ls) else none
    | none => none
  | .app f a =>
    match f.visit Γ with
    | some (.forallE A B) =>
      if a.visit Γ = some A then some (instantiate B a.force) else none
    | _ => none
  | .lam A b =>
    match A.visit Γ with
    | some (.sort _) =>
      (b.visit (extend Γ A.force)).map fun B => .forallE (A.force ()) B
    | _ => none
  | .forallE A b =>
    match A.visit Γ, b.visit (extend Γ A.force) with
    | some (.sort u), some (.sort v) => some (.sort (.imax u v))
    | _, _ => none
  | .letE A v b =>
    if ext then
      match A.visit Γ with
      | some (.sort _) =>
        if v.visit Γ = some (A.force ()) then
          (b.visit (extend Γ A.force)).map fun B => instantiate B v.force
        else none
      | _ => none
    else none
  | .lit (.natVal n) =>
    match E.lookup natName with
    | some ci =>
      if ext = true ∧ ci.isNatInductB = true ∧
          again (natLitToConstructor n) Γ = some (.const natName []) then
        some (.const natName [])
      else none
    | none => none
  | .lit (.strVal s) =>
    match E.lookup stringName with
    | some ci =>
      if ext = true ∧ constAllowed safety ci ∧
          again (strLitToConstructor s) Γ = some (.const stringName []) then
        some (.const stringName [])
      else none
    | none => none
  | .proj _ _ _ => none

def typing (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety) :
    Procedure Layer Expr Context (Option Expr) :=
  ⟨fun _ => none, rule ext E U safety⟩

variable {ext : Bool} {E : Env} {U : Nat} {safety : DefinitionSafety}
  {X : Type} {a : Access Layer Expr X}

private theorem typing_step :
    (typing ext E U safety).step = rule ext E U safety := rfl

theorem direct_infer (fuel : Nat) (e : Expr) (Γ : List LocalDecl) :
    (typing ext E U safety).direct expose fuel e (localTy? Γ) = infer ext E U safety fuel Γ e := by
  induction fuel generalizing e Γ with
  | zero => rfl
  | succ n ih =>
    rw [Procedure.direct, typing_step]
    cases e with
    | bvar | const | sort | proj => rfl
    | app f x =>
      simp only [expose, Functor.map, rule, ih, instantiate_eq, infer]
      rfl
    | lam A b | forallE A b =>
      simp only [expose, Functor.map, rule, extend_domain, ih, infer]
      rfl
    | letE A v b =>
      simp only [expose, Functor.map, rule, extend_let Γ A v, ih, instantiate_eq, infer]
      rfl
    | lit l =>
      cases l <;> simp only [expose, Functor.map, rule, ih, infer] <;> rfl

/-- Type inference at the input, without a prior pass rebuilding the expression. -/
def atPlace (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (a : Access Layer Expr X) (fuel : Nat) (Γ : List LocalDecl) (x : X) : Option Expr :=
  (typing ext E U safety).run expose a fuel x (localTy? Γ)

theorem infer_eq (law : a.Accurate expose) (fuel : Nat) (Γ : List LocalDecl) (x : X) :
    atPlace ext E U safety a fuel Γ x = infer ext E U safety fuel Γ (a.read x) := by
  rw [atPlace, Procedure.through_view _ _ law, direct_infer]

theorem sound (law : a.Accurate expose) {fuel : Nat} {Γ : List LocalDecl}
    {x : X} {A : Expr} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (ok : atPlace ext E U safety a fuel Γ x = some A) :
    TypedHasType ext pg E eqs U safety Γ (a.read x) A :=
  infer_sound ((infer_eq law fuel Γ x).symm.trans ok)

/-- Opening a syntax tree through an environment. -/
theorem infer_place (fuel : Nat) (Γ : List LocalDecl) (e : Expr) (σ : List Expr) (n k : Nat) :
    atPlace ext E U safety (delayed syntaxTree) fuel Γ (.delayed e σ n k) =
      infer ext E U safety fuel Γ (e.substAll σ n k) :=
  infer_eq (accurate _ tree) _ _ _

/-- Visiting the original record through both a universe instance and
a term substitution. No expanded expression occurs on the left. -/
theorem infer_record {size : Nat} (rows : Rows Layer size) (i : Fin size)
    (us : List VLevel) (σ : List Expr) (n k fuel : Nat) (Γ : List LocalDecl) :
    atPlace ext E U safety (delayed (levels (rows.access build) us)) fuel Γ (.delayed i σ n k) =
      infer ext E U safety fuel Γ (((rows.decode build i).instL us).substAll σ n k) :=
  infer_eq (accurate _ (levels_accurate _ (rows.accurate expose_build) us)) _ _ _

/-- Retention is safe on the demanded images. The context, declaration
environment, universes, options and remaining depth are unchanged. -/
theorem reuse (law : a.Accurate expose) (x : X) (n k fuel : Nat) (Γ : List LocalDecl)
    {σ τ : List Expr} (len : σ.length = τ.length)
    (agree : (a.read x).AgreeOn k σ τ) :
    atPlace ext E U safety (delayed a) fuel Γ (.delayed x σ n k) =
      atPlace ext E U safety (delayed a) fuel Γ (.delayed x τ n k) := by
  rw [infer_eq (accurate a law), infer_eq (accurate a law)]
  simp only [delayed, read, (Expr.substAll_eq_iff len (a.read x) n k).mpr agree]

end Mettapedia.Languages.Lean.Spec.ExpressionView
