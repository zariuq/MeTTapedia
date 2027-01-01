module

public import Mettapedia.Languages.Lean.Spec.SortedUniverses
public import Mettapedia.Languages.Lean.Spec.ValueContexts

/-!
# Typed closure calls through a bucket of earlier texts

A collision only changes which candidates get considered. Representatives
can be selected independently for the compared terms and the expected type.
Any retained bucket, even an empty one, gives the same positive, negative
and out-of-fuel results on a fixed realized question. Instantiating a
question is a distinct operation with a directional typing law.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open Lean4Lean NatWeakHead
open NatLitArith (NatOp)

def select (bucket : List Expr) (e : Expr) :=
  (bucket.find? fun f => (code e).eqB (code f)).getD e

theorem selected (bucket : List Expr) (e : Expr) :
    key e = key (select bucket e) := by
  apply exact_key.mpr
  unfold select
  cases h : bucket.find? _ with
  | none => rfl
  | some f =>
    have hit := List.find?_some h
    exact Expr.eqB_iff.mp hit

structure Call (V : Type) where
  text : Expr
  levels : List VLevel
  values : List V

variable {V : Type}

def prepare (bucket : List Expr) (levels : List VLevel) (env : Nat → V) (e : Expr) : Call V :=
  ⟨select bucket e,levels,(ascending e).map env⟩

def Call.read (c : Call V) (draw : V → Expr) (defaultValue : Subst) :=
  fromText c.text (VLevel.inst c.levels) draw c.values defaultValue

theorem execute (bucket : List Expr) (levels : List VLevel) (env : Nat → V)
    (e : Expr) (draw : V → Expr) (other : Subst) :
    (prepare bucket levels env e).read draw other = esubst (draw ∘ env) (e.instL levels) := by
  have result := read_text (exact_key.mp (selected bucket e)) (VLevel.inst levels) draw env other
  rwa [LevelImages.structural] at result

def realize (bucket : Expr → List Expr) (levels : List VLevel) (env : Nat → V)
    (draw : V → Expr) (other : Subst) (e : Expr) :=
  (prepare (bucket e) levels env e).read draw other

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U W : Nat}
    {safety : DefinitionSafety} {Γ Δ : List LocalDecl} {ls : List VLevel}
    {env : Nat → V} {draw : V → Expr} {bucket : Expr → List Expr} {other : Subst}
    {x y T : Expr} {ext : Bool} (closed : EnvClosed E eqs)

local notation "R" => realize bucket ls env draw other

include closed in
theorem transport (well : ∀ l ∈ ls, l.WF W)
    (stable : ext = true → ProjGuardStable pg ls)
    (supplied : Supplies ext pg E eqs W safety (Γ.map (LocalDecl.instL ls)) Δ (draw ∘ env))
    (ok : TypedDefEq ext pg E eqs U safety Γ x y T) :
    TypedDefEq ext pg E eqs W safety Δ (R x) (R y) (R T) := by
  simp only [realize,execute]
  exact supplied.apply closed (ok.instL well stable)

include closed in
theorem restore_call {τ : Subst}
    (supplied : Supplies true pg E eqs W safety Γ Δ (draw ∘ env))
    (back : Supplies true pg E eqs W safety Δ Γ τ)
    (left : Restores (draw ∘ env) τ (x.instL ls))
    (right : Restores (draw ∘ env) τ (y.instL ls))
    (type : Restores (draw ∘ env) τ (T.instL ls)) :
    TypedDefEq true pg E eqs W safety Δ (R x) (R y) (R T) ↔
      TypedDefEq true pg E eqs W safety Γ (x.instL ls) (y.instL ls) (T.instL ls) := by
  simp only [realize,execute]
  exact compare_iff closed supplied back left right type

/-- All the results of a run transfer under a change of representation.
This makes no assertion about completeness of search. -/
theorem compare (rules : List Equation) (ops : List NatOp) (fuel : Nat) :
    Check.run ext pg E rules ops U safety fuel (.synth Γ (R x) (R y)) =
    Check.run ext pg E rules ops U safety fuel (.synth Γ
      (esubst (draw ∘ env) (x.instL ls)) (esubst (draw ∘ env) (y.instL ls))) := by
  simp only [realize,execute]

theorem same_question {V' : Type} {rs : List VLevel} {env' : Nat → V'} {draw' : V' → Expr}
    {bucket' : Expr → List Expr} {other' : Subst} (e : Expr) :
    R e = realize bucket' rs env' draw' other' e ↔
      (∀ i ∈ LevelImages.slots e, ls.getD i .zero = rs.getD i .zero) ∧
      (∀ i ∈ ascending e, draw (env i) = draw' (env' i)) := by
  simp only [realize,execute,structural,Function.comp_apply]

/-- A collision with the first candidate does not preclude finding a
later representative. The row contains the values from the new call. -/
theorem collision :
    let a := Expr.app (.bvar 0) (.bvar 1)
    let b := Expr.app (.bvar 1) (.bvar 0)
    let e := Expr.app (.bvar 2) (.bvar 4)
    let env := fun i => Expr.bvar (i+3)
    let issued := prepare [b,a] [] env e
    issued.text = a ∧ issued.values = [.bvar 5,.bvar 7] ∧
      issued.read id Subst.id = .app (.bvar 5) (.bvar 7) := by
  decide +kernel

/-- Instantiating two independent universe parameters by the same
level makes a previously failing comparison succeed. -/
theorem identify :
    let a := Expr.sort (.param 0)
    let b := Expr.sort (.param 1)
    let run := fun (u : Nat) (x y : Expr) =>
      Check.run true .strictNeverZero Env.empty [] [] u .safe 3 (.synth [] x y)
    let view := realize (fun _ => []) [.zero,.zero] Expr.bvar id Subst.id
    run 2 a b = .no ∧ run 0 (view a) (view b) = .ok (.sort (.succ .zero)) := by
  exact ⟨rfl,rfl⟩

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
