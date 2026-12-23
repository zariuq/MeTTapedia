module

public import Mettapedia.Languages.Lean.Spec.Versions.Eta
public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# Reading dependent products under typed substitution

A domain can be changed to a definitionally equal type by weakening
under the old binder and substituting the newly introduced variable.
This handles both sides of the product congruence rule. Local let
values need formation evidence whenever their head is a product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

abbrev Judges (E : Env) (eqs : Equation → Prop) (U : Nat) :=
  TypedDefEq true .strictNeverZero E eqs U .safe

def IsType (E : Env) (eqs : Equation → Prop) (U : Nat) (Γ : List LocalDecl) (x : Expr) :=
  ∃ l, Judges E eqs U Γ x x (.sort l)

def Parts (E : Env) (eqs : Equation → Prop) (U : Nat) (Γ : List LocalDecl) (x : Expr) :=
  ∀ A B, x = .forallE A B → IsType E eqs U Γ A ∧ IsType E eqs U (.cdecl A :: Γ) B

theorem changeDomain (closed : EnvClosed E eqs) (form : Judges E eqs U Γ A B (.sort u))
    (inside : Judges E eqs U (.cdecl A :: Γ) x y C) :
    Judges E eqs U (.cdecl B :: Γ) x y C := by
  have shift : LiftCtx 1 1 (.cdecl A :: Γ) (.cdecl A.lift :: .cdecl B :: Γ) :=
    LiftCtx.succ (d := .cdecl A) LiftCtx.one
  have variableAt : Judges E eqs U (.cdecl B :: Γ) (.bvar 0) (.bvar 0) A.lift :=
    .defeqDF (TypedDefEq.weak closed (.cdecl B) form.symm) (.bvar .zeroC)
  have next := TypedDefEq.instN closed (d₀ := .cdecl A.lift) variableAt
    (TypedDefEq.weakN closed inside shift) InstCtx.zero
  rwa [Expr.inst_self_lift x 0,Expr.inst_self_lift y 0,Expr.inst_self_lift C 0] at next

theorem Parts.shift (source : Parts E eqs U Γ e) (closed : EnvClosed E eqs) (d : LocalDecl) :
    Parts E eqs U (d::Γ) e.lift := by
  intro X Y head
  cases e <;> try cases head
  rename_i a b
  obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := source a b rfl
  exact ⟨⟨j,TypedDefEq.weak closed d dom⟩,k,TypedDefEq.weakN closed cod
    (LiftCtx.succ (d := .cdecl a) (LiftCtx.one (d := d)))⟩

theorem Parts.instantiate (source : Parts E eqs U (d::Γ) e)
    (argument : Parts E eqs U Γ x) (closed : EnvClosed E eqs)
    (fits : SubstFits true .strictNeverZero E eqs U .safe Γ x d) :
    Parts E eqs U Γ (e.inst x) := by
  intro X Y head
  cases e with
  | bvar i =>
    cases i with
    | zero =>
      rw [Expr.inst_bvar_self,Expr.liftN_zero] at head
      exact argument _ _ head
    | succ i => rw [Expr.inst_bvar_succ] at head;cases head
  | forallE a b =>
    cases head
    obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := source a b rfl
    exact ⟨⟨j,TypedDefEq.instN closed fits dom InstCtx.zero⟩,k,
      TypedDefEq.instN closed fits cod (InstCtx.succ (d := .cdecl a) InstCtx.zero)⟩
  | _ => cases head

theorem Parts.levels (source : Parts E eqs U [] e) (wf : ∀ l ∈ ls, l.WF V) :
    Parts E eqs V [] (e.instL ls) := by
  intro X Y head
  cases e <;> try cases head
  rename_i a b
  obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := source a b rfl
  exact ⟨⟨j.inst ls,dom.instL_strict wf⟩,k.inst ls,cod.instL_strict wf⟩

theorem Parts.outside (source : Parts E eqs U [] e) (closed : EnvClosed E eqs)
    (scope : e.ClosedN 0) (Γ : List LocalDecl) :
    Parts E eqs U Γ e := by
  induction Γ with
  | nil => exact source
  | cons d _ ih =>
    have next := ih.shift closed d
    rwa [Expr.lift,scope.liftN_eq (Nat.le_refl 0)] at next

theorem Parts.extend (source : Parts E eqs U Γ e) (ext : E.LE F)
    (includeRules : ∀ df, eqs df → more df) :
    Parts F more U Γ e := by
  intro a b eq
  obtain ⟨⟨j,dom⟩,⟨k,cod⟩⟩ := source a b eq
  exact ⟨⟨j,dom.envMono ext.lookup includeRules⟩,k,cod.envMono ext.lookup includeRules⟩

def Locals (E : Env) (eqs : Equation → Prop) (U : Nat) (Γ : List LocalDecl) :=
  ∀ i val ty, LocalValLookup Γ i val ty → Parts E eqs U Γ val

theorem Locals.bound (prior : Locals E eqs U Γ) (closed : EnvClosed E eqs) (A : Expr) :
    Locals E eqs U (.cdecl A :: Γ) := by
  intro i val ty found
  cases found with
  | succ prev => exact (prior _ _ _ prev).shift closed _

theorem Locals.defined (prior : Locals E eqs U Γ) (closed : EnvClosed E eqs)
    (A : Expr) (value : Parts E eqs U Γ x) :
    Locals E eqs U (.ldecl A x :: Γ) := by
  intro i val ty found
  cases found with
  | zero => exact value.shift closed _
  | succ prev => exact (prior _ _ _ prev).shift closed _

theorem Locals.none (A : List Expr) : Locals E eqs U (A.map .cdecl) := by
  suffices ∀ i val ty, LocalValLookup (A.map LocalDecl.cdecl) i val ty → False by
    exact fun i val ty seen => (this i val ty seen).elim
  induction A with
  | nil => intro _ _ _ h;cases h
  | cons _ _ ih =>
    intro i val ty found
    cases found with
    | succ prev => exact ih _ _ _ prev

end Mettapedia.Languages.Lean.Spec.ProductFormation
