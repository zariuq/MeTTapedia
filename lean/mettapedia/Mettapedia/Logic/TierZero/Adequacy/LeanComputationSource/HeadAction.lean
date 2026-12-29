module

public import Mettapedia.Languages.Lean.Spec.InversionTransfer

/-!
# Changing the interpretation of constant heads

An action commutes with the term formers. Its effect on a constant
may be a closed term depending on the supplied universe arguments.
These local laws imply compatibility with substitution beneath every
binder, including the dependency test of a projected field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace HeadAction

structure Action (φ : Expr → Expr) : Prop where
  variableAt : ∀ i, φ (.bvar i) = .bvar i
  sort : ∀ l, φ (.sort l) = .sort l
  literal : ∀ v, φ (.lit v) = .lit v
  app : ∀ f x, φ (.app f x) = .app (φ f) (φ x)
  lam : ∀ a b, φ (.lam a b) = .lam (φ a) (φ b)
  pi : ∀ a b, φ (.forallE a b) = .forallE (φ a) (φ b)
  letE : ∀ a v b, φ (.letE a v b) = .letE (φ a) (φ v) (φ b)
  project : ∀ n i x, φ (.proj n i x) = .proj n i (φ x)
  bound : ∀ n ls, (φ (.const n ls)).ClosedN 0
  scope : ∀ n ls U, (∀ l ∈ ls, l.WF U) → (φ (.const n ls)).LevelWF U
  level : ∀ n ls us, φ (.const n (ls.map (VLevel.inst us))) = (φ (.const n ls)).instL us

variable {φ ψ : Expr → Expr} {x v : Expr} {i U k : Nat}

theorem Action.identity : Action id :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => trivial,fun _ _ _ wf => wf,fun _ _ _ => rfl⟩

namespace Action

variable (op : Action φ)
include op

theorem closed (bound : x.ClosedN k) : (φ x).ClosedN k := by
  induction x generalizing k with
  | bvar => rw [op.variableAt]; exact bound
  | sort => rw [op.sort]; trivial
  | lit => rw [op.literal]; trivial
  | const => exact (op.bound _ _).mono (Nat.zero_le _)
  | app _ _ fn arg => rw [op.app]; exact ⟨fn bound.1,arg bound.2⟩
  | lam _ _ dom body => rw [op.lam]; exact ⟨dom bound.1,body bound.2⟩
  | forallE _ _ dom body => rw [op.pi]; exact ⟨dom bound.1,body bound.2⟩
  | letE _ _ _ dom val body =>
    rw [op.letE]
    exact ⟨dom bound.1,val bound.2.1,body bound.2.2⟩
  | proj _ _ _ under => rw [op.project]; exact under bound

theorem valid (given : x.LevelWF U) : (φ x).LevelWF U := by
  induction x with
  | bvar => rw [op.variableAt]; trivial
  | sort => rw [op.sort]; exact given
  | lit => rw [op.literal]; trivial
  | const => exact op.scope _ _ U given
  | app _ _ fn arg => rw [op.app]; exact ⟨fn given.1,arg given.2⟩
  | lam _ _ dom body => rw [op.lam]; exact ⟨dom given.1,body given.2⟩
  | forallE _ _ dom body => rw [op.pi]; exact ⟨dom given.1,body given.2⟩
  | letE _ _ _ dom val body =>
    rw [op.letE]
    exact ⟨dom given.1,val given.2.1,body given.2.2⟩
  | proj _ _ _ under => rw [op.project]; exact under given

theorem levels (x : Expr) (ls : List VLevel) : φ (x.instL ls) = (φ x).instL ls := by
  induction x with
  | const n us => exact op.level n us ls
  | _ => simp only [Expr.instL,op.variableAt,op.sort,op.literal,op.app,op.lam,op.pi,op.letE,op.project, *]

theorem shift (x : Expr) (n k : Nat) : φ (x.liftN n k) = (φ x).liftN n k := by
  induction x generalizing k with
  | bvar => rw [op.variableAt,Expr.liftN_bvar]; split <;> rw [op.variableAt]
  | const c ls => exact ((op.bound c ls).liftN_eq (Nat.zero_le _)).symm
  | _ => simp only [Expr.liftN,op.sort,op.literal,op.app,op.lam,op.pi,op.letE,op.project, *]

theorem replace (x v : Expr) (k : Nat) : φ (x.inst v k) = (φ x).inst (φ v) k := by
  induction x generalizing k with
  | bvar =>
    rw [op.variableAt,Expr.inst_bvar,Expr.inst_bvar]
    split
    · exact op.variableAt _
    split
    · exact op.shift _ _ _
    exact op.variableAt _
  | const c ls => exact ((op.bound c ls).inst_eq' (φ v) k).symm
  | _ => simp only [Expr.inst,op.sort,op.literal,op.app,op.lam,op.pi,op.letE,op.project, *]

theorem variables (x : Expr) (k : Nat) :
    (φ x).hasLooseBVar k = x.hasLooseBVar k := by
  induction x generalizing k with
  | const c ls =>
    have gap := Expr.hasLooseBVar_liftN_gap (φ (.const c ls)) (n := k+1)
      (Nat.zero_le k) (by omega)
    rw [(op.bound c ls).liftN_eq (Nat.le_refl _)] at gap
    exact gap
  | _ => simp only [Expr.hasLooseBVar,op.variableAt,op.sort,op.literal,op.app,op.lam,op.pi,op.letE,
      op.project, *]

theorem unchanged {n : Name}
    (other : ∀ ⦃c⦄, c ≠ n → ∀ ls, φ (.const c ls) = .const c ls)
    (absent : x.mentions [n] = false) : φ x = x := by
  induction x with
  | bvar => exact op.variableAt _
  | sort => exact op.sort _
  | lit => exact op.literal _
  | const c ls =>
    apply other
    rintro rfl
    simp [Expr.mentions,nameEqB_iff.mpr rfl] at absent
  | app _ _ first second | lam _ _ first second | forallE _ _ first second =>
    rw [Expr.mentions,Bool.or_eq_false_iff] at absent
    simp only [op.app,op.lam,op.pi,first absent.1,second absent.2]
  | letE _ _ _ dom value body =>
    simp only [Expr.mentions,Bool.or_eq_false_iff] at absent
    rw [op.letE,dom absent.1.1,value absent.1.2,body absent.2]
  | proj _ _ _ under => rw [op.project,under absent]

theorem compose (inner : Action ψ) : Action (φ ∘ ψ) where
  variableAt i := by rw [Function.comp_apply,inner.variableAt,op.variableAt]
  sort l := by rw [Function.comp_apply,inner.sort,op.sort]
  literal v := by rw [Function.comp_apply,inner.literal,op.literal]
  app f x := by rw [Function.comp_apply,inner.app,op.app]; rfl
  lam a b := by rw [Function.comp_apply,inner.lam,op.lam]; rfl
  pi a b := by rw [Function.comp_apply,inner.pi,op.pi]; rfl
  letE a v b := by rw [Function.comp_apply,inner.letE,op.letE]; rfl
  project n i x := by rw [Function.comp_apply,inner.project,op.project]; rfl
  bound n ls := op.closed (inner.bound n ls)
  scope n ls U wf := op.valid (inner.scope n ls U wf)
  level n ls us := by rw [Function.comp_apply,inner.level,op.levels]; rfl

end Action
end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
