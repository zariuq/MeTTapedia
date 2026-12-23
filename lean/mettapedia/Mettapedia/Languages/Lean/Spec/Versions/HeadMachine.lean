module

public import Mettapedia.Machines.DelayedArguments
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# A weak-head machine for application and local definitions

This region performs beta and zeta on the function spine of a Lean
term. It stops at variables from the surrounding context, constants,
literals and projections, leaving these to the surrounding evaluator.
For example a constant at the head may still unfold outside the region.

Readback uses simultaneous substitution under binders. A fully applied
telescope takes exactly two machine transitions per binder to reach
its body with the arguments held beside it. The typed theorem below
identifies this residual term in the specification's judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine

open Mettapedia.Machines.Delayed Expr

def inspect : Expr → View Expr
  | .bvar i => .var i
  | .app f x => .app f x
  | .lam _ b => .lam b
  | .letE _ v b => .letE v b
  | _ => .other

def language : Language Expr where
  view := inspect
  apply := Expr.app
  openBody b a := b.inst a
  fill ρ depth t := t.substAll ρ 0 depth
  app_view _ _ := rfl
  app_size := by
    intro t f a h
    cases t <;> try contradiction
    cases h
    simp
    omega
  empty t := by rw [substAll_nil,liftN_zero]
  extend a ρ b := substAll_cons a ρ 0 b 0
  hit := by
    intro t i ρ a h atIndex
    cases t <;> try contradiction
    cases h
    simp [substAll_bvar,atIndex,liftN_zero]
  miss := by
    intro t i ρ h atIndex
    cases t <;> try contradiction
    cases h
    simp [substAll_bvar,atIndex,inspect]
  application := by
    intro t f x ρ h
    cases t <;> try contradiction
    cases h
    rfl
  abstraction := by
    intro t b ρ h
    cases t <;> try contradiction
    cases h
    rfl
  definition := by
    intro t v b ρ h
    cases t <;> try contradiction
    cases h
    rfl
  inert := by
    intro t ρ h
    cases t <;> first | contradiction | rfl

/-- Independent formulation of one source reduction on expressions. -/
def contract : Expr → Option Expr
  | .app (.lam _ b) a => some (b.inst a)
  | .app f a => (contract f).map (fun g => .app g a)
  | .letE _ v b => some (b.inst v)
  | _ => none

theorem next_eq (e : Expr) : language.next e = contract e := by
  induction e with
  | app f a ih =>
    rw [Language.next]
    cases f <;> first | rfl | exact congrArg (Option.map (fun g => Expr.app g a)) ih
  | _ => rw [Language.next]; rfl

theorem run_exact (x y : Expr) :
    (∃ n t, run inspect n (load x) = some t ∧ language.readback t = y) ↔
      Relation.ReflTransGen (fun t u => contract t = some u) x y ∧ contract y = none := by
  have eq := run_iff language x y
  unfold Language.Reduces at eq
  rw [funext next_eq] at eq
  exact eq

theorem spine_eq (f : Expr) (args : List Expr) :
    language.spine f args = f.appN args := by
  induction args generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app f a)

theorem lifted (As : List Expr) (b : Expr) (k j : Nat) :
    Opens inspect As.length ((lamTel As b).liftN k j) (b.liftN k (j + As.length)) := by
  induction As generalizing j with
  | nil => exact .body _
  | cons A As ih =>
    rw [List.length_cons,show j + (As.length + 1) = j + 1 + As.length by omega]
    exact .binder rfl (ih (j+1))

theorem telescope (b : Expr) (As as : List Expr) (arity : As.length = as.length) (k : Nat) :
    advance inspect (as.length + as.length) (load (((lamTel As b).liftN k).appN as)) =
      some (residual (b.liftN k as.length) as) := by
  have opens := lifted As b k 0
  rw [Nat.zero_add,arity] at opens
  rw [← spine_eq]
  exact language.telescope as opens

theorem residual_read (b : Expr) (as : List Expr) (k : Nat) :
    language.readback (residual (b.liftN k as.length) as) = b.substAll as.reverse k := by
  rw [Language.residual_read]
  change (b.liftN k _).substAll as.reverse 0 = _
  rw [substAll_eq_substArgs,substAll_eq_substArgs,liftN_zero]

open _root_.Lean (DefinitionSafety)
variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ As as Δ : List Expr} {k : Nat} {b T : Expr}

theorem length_eq {σ : List Expr}
    (args : Arguments ext pg E eqs U safety Γ k σ As as) : As.length = as.length := by
  induction args with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- The entire telescope may be admitted by one typed equation. No
normalization of the arguments is required. -/
theorem typed (closed : EnvClosed E eqs) (fits : k ≤ Γ.length)
    (domains : Domains ext pg E eqs U safety (Γ.drop k) As Δ)
    (body : TypedDefEq ext pg E eqs U safety (Δ.map .cdecl) b b T)
    (arguments : Arguments ext pg E eqs U safety Γ k [] As as) :
    ∃ t, advance inspect (as.length + as.length) (load (((lamTel As b).liftN k).appN as)) =
      some t ∧ TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) (((lamTel As b).liftN k).appN as)
        (language.readback t) (T.substAll as.reverse k) := by
  have count := length_eq arguments
  refine ⟨residual (b.liftN k as.length) as,telescope b As as count k,?_⟩
  rw [residual_read]
  exact TypedDefEq.betas closed fits domains body arguments

end Mettapedia.Languages.Lean.Spec.HeadMachine
