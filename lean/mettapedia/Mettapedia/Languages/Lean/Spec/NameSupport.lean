module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Name support of an expression and its local context

A predicate on names bounds the explicit references in an expression.
Unlike the occurrence check used during inductive admission, this also
includes the name carried by a projection. Literals carry no explicit
references. Their formation rules account for the necessary declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open _root_.Lean (Name)
open Lean4Lean (VLevel)


namespace Expr

def NamesIn (P : Name → Prop) : Expr → Prop
  | .const c _ => P c
  | .app f a | .lam f a | .forallE f a => f.NamesIn P ∧ a.NamesIn P
  | .letE t x b => t.NamesIn P ∧ x.NamesIn P ∧ b.NamesIn P
  | .proj c _ x => P c ∧ x.NamesIn P
  | .sort _ | .bvar _ | .lit _ => True

variable {P Q : Name → Prop} {e x : Expr}

theorem NamesIn.mono (h : e.NamesIn P) (sub : ∀ c, P c → Q c) : e.NamesIn Q := by
  induction e with
  | const => exact sub _ h
  | proj _ _ _ ih => exact ⟨sub _ h.1,ih h.2⟩
  | app _ _ l r | lam _ _ l r | forallE _ _ l r => exact ⟨l h.1,r h.2⟩
  | letE _ _ _ l m r => exact ⟨l h.1,m h.2.1,r h.2.2⟩
  | sort | bvar | lit => trivial

@[simp] theorem namesIn_liftN (P : Name → Prop) (e : Expr) (n k : Nat) :
    (e.liftN n k).NamesIn P ↔ e.NamesIn P := by
  induction e generalizing k <;> simp_all only [liftN,NamesIn]

@[simp] theorem namesIn_instL (P : Name → Prop) (e : Expr) (ls : List VLevel) :
    (e.instL ls).NamesIn P ↔ e.NamesIn P := by
  induction e <;> simp_all only [instL,NamesIn]

theorem NamesIn.inst (h : e.NamesIn P) (arg : x.NamesIn P) (k : Nat) :
    (e.inst x k).NamesIn P := by
  induction e generalizing k with
  | bvar i =>
    rw [inst_bvar]
    split
    · trivial
    split
    · exact (namesIn_liftN _ _ _ _).mpr arg
    · trivial
  | proj _ _ _ ih => exact ⟨h.1,ih h.2 _⟩
  | app _ _ l r | lam _ _ l r | forallE _ _ l r => exact ⟨l h.1 _,r h.2 _⟩
  | letE _ _ _ l m r => exact ⟨l h.1 _,m h.2.1 _,r h.2.2 _⟩
  | const => exact h
  | sort | lit => trivial

theorem NamesIn.fn {xs : List Expr} (h : (e.appN xs).NamesIn P) : e.NamesIn P := by
  induction xs generalizing e with
  | nil => exact h
  | cons a xs ih => exact (ih (e := .app e a) h).1

theorem NamesIn.forallTel {Δ : List Expr} (h : (Expr.forallTel Δ e).NamesIn P) :
    e.NamesIn P := by
  induction Δ with
  | nil => exact h
  | cons a as ih => exact ih h.2

end Expr

def ContextNamesIn (P : Name → Prop) : List LocalDecl → Prop
  | [] => True
  | .cdecl A :: Γ => ContextNamesIn P Γ ∧ A.NamesIn P
  | .ldecl A v :: Γ => ContextNamesIn P Γ ∧ A.NamesIn P ∧ v.NamesIn P

variable {P : Name → Prop} {Γ : List LocalDecl} {i : Nat} {A v : Expr}

theorem LocalTyLookup.namesIn (h : LocalTyLookup Γ i A) (ctx : ContextNamesIn P Γ) :
    A.NamesIn P := by
  induction h with
  | zeroC => exact (Expr.namesIn_liftN _ _ _ _).mpr ctx.2
  | zeroL => exact (Expr.namesIn_liftN _ _ _ _).mpr ctx.2.1
  | @succ d _ _ _ _ ih =>
    apply (Expr.namesIn_liftN _ _ _ _).mpr
    cases d <;> exact ih ctx.1

theorem LocalValLookup.namesIn (h : LocalValLookup Γ i v A) (ctx : ContextNamesIn P Γ) :
    v.NamesIn P ∧ A.NamesIn P := by
  induction h with
  | zero =>
    exact ⟨(Expr.namesIn_liftN _ _ _ _).mpr ctx.2.2,(Expr.namesIn_liftN _ _ _ _).mpr ctx.2.1⟩
  | @succ d _ _ _ _ _ ih =>
    simp only [Expr.lift,Expr.namesIn_liftN]
    cases d <;> exact ih ctx.1

end Mettapedia.Languages.Lean.Spec
