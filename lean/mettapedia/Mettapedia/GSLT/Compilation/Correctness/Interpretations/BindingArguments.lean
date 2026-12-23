module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionRegistry
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationContexts

/-!
# Comparing operations with abstraction arguments

A field opening `d` binders is supplied as a term with `d` leading
abstractions. Its formal argument is applied to those local variables
in order. This test uses beta conversion alone. In particular it does
not identify an arbitrary variable of function type with a lambda.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.OpenAction

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource

variable {m n : Nat}

/-- All typed arguments, or just the abstraction groups of the
declared binding signature. -/
inductive Arguments where
  | all
  | declared

namespace Arguments

def width (s : Arguments) (e : Entry) (name : DeclName) (i : Fin m) : Nat :=
  match s with
  | .all => 0
  | .declared => Option.getD (do
      let d ← OperatorSubstitution.site e name
      guard (m = d.after.arity)
      let current ← e.symbols.find? fun a =>
        a.kind == d.source.kind && a.label == d.source.label
      if h : i.val < d.after.arity then
        let k := d.change.slots.symm ⟨i.val,h⟩
        let field ← current.active.operation.arguments[k.rev.val]?
        return field.locals.length
      else none) 0

def group : Nat → {n : Nat} → Term n → Prop
  | 0,_,_ => True
  | d+1,_,.lam body => group d body
  | _+1,_,_ => False

def display : Nat → {n : Nat} → Term n → Term n
  | 0,_,x => x
  | d+1,_,x => .lam (display d (.app (rename wk x) (.var 0)))

abbrev Equivalent (x y : Term n) := Conv Tower.rules.headEq x y Tower.rules.computation

theorem display_subst (d : Nat) (σ : Assignment m n) (x : Term m) :
    subst σ (display d x) = display d (subst σ x) := by
  induction d generalizing m n with
  | zero => rfl
  | succ d ih =>
    rw [display,subst,ih,display,subst,subst_liftSub_wk]
    rfl

theorem display_congr (d : Nat) {x y : Term n} (same : Equivalent x y) :
    Equivalent (display d x) (display d y) := by
  induction d generalizing n with
  | zero => exact same
  | succ d ih =>
    exact .congLam (ih (.congApp (same.renameTerms wk) (.refl _)))

theorem display_beta (d : Nat) (x : Term n) (ok : group d x) :
    Equivalent (display d x) x := by
  induction d generalizing n with
  | zero => exact .refl _
  | succ d ih =>
    cases x <;> try contradiction
    rename_i b
    change group d b at ok
    have reduce : inst0 (.var 0) (rename (liftRen wk) b) = b := by
      rw [inst0,subst_rename]
      have id : (fun i : Fin (n+1) => subst0 (.var 0 : Term (n+1)) (liftRen wk i)) = ids := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [id,subst_ids]
    apply Conv.congLam
    refine .trans _ _ _ (display_congr d ?_) (ih b ok)
    change Equivalent (.app (.lam (rename (liftRen wk) b)) (.var 0)) b
    have step := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename (liftRen wk) b) (.var 0)
    rw [reduce] at step
    exact .rel _ _ step

def slots (s : Arguments) (e : Entry) (name : DeclName) : Assignment m m :=
  fun i => display (s.width e name i) (.var i)

def accepts (s : Arguments) (e : Entry) (name : DeclName) (σ : Assignment m n) : Prop :=
  ∀ i, group (s.width e name i) (σ i)

theorem all_accept (e : Entry) (name : DeclName) (σ : Assignment m n) :
    accepts .all e name σ := fun _ => trivial

theorem apply_slots {s : Arguments} {e : Entry} {name : DeclName} {σ : Assignment m n}
    (ok : s.accepts e name σ) (t : Term m) :
    Equivalent (subst σ (subst (s.slots e name) t)) (subst σ t) := by
  rw [subst_comp]
  apply Conv.substitutePointwise
  intro i
  rw [slots,display_subst,subst]
  exact display_beta _ _ (ok i)

#print axioms apply_slots
end Arguments
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.OpenAction
