module

public import Mettapedia.Languages.Lean.Spec.ProductFormation

/-!
# A closed equation that does not license product inversion

An untyped extra equation can introduce an entire product without
introducing the domain as a type. The witness below is closed under
both variables and levels. Its exposed domain is the name of a
constant which has no declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

namespace Control

def missing : Expr := .const `Missing []
def invalid : Expr := .forallE missing (.sort .zero)
def bad : Equation := ⟨0,invalid,invalid,.sort (.succ .zero),false⟩
def supplied (e : Equation) := e = bad

private def BareFree (e : Expr) := ∀ n us, e ≠ .const n us
private def NoNames (Γ : List LocalDecl) := ∀ i value ty,
    LocalValLookup Γ i value ty → BareFree value

private theorem shifted (clear : BareFree x) : BareFree x.lift := by
  intro n us same
  cases x <;> try cases same
  exact clear _ _ rfl

private theorem substituted (clear : BareFree x) (proper : BareFree y) : BareFree (x.inst y) := by
  intro n us same
  cases x with
  | bvar i =>
    cases i with
    | zero =>
      rw [Expr.inst_bvar_self,Expr.liftN_zero] at same
      exact proper _ _ same
    | succ i => rw [Expr.inst_bvar_succ] at same;cases same
  | const => exact clear _ _ same
  | _ => cases same

private theorem under (proper : NoNames Γ) (A : Expr) : NoNames (.cdecl A :: Γ) := by
  intro i val B found
  cases found with
  | succ old => exact shifted (proper _ _ _ old)

private theorem letValue (proper : NoNames Γ) (A : Expr) (value : BareFree y) :
    NoNames (.ldecl A y :: Γ) := by
  intro i val B found
  cases found with
  | zero => exact shifted value
  | succ old => exact shifted (proper _ _ _ old)

private theorem noName (typed : Judges .empty supplied U Γ x y A) (ctx : NoNames Γ) :
    BareFree x ∧ BareFree y := by
  induction typed with
  | bvar | sortDF | appDF | lamDF | forallEDF | letDF | projDF =>
    constructor <;> intro _ _ impossible <;> cases impossible
  | constDF lookup | delta lookup => cases lookup
  | symm _ ih => exact (ih ctx).symm
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2⟩
  | defeqDF _ _ _ rest => exact rest ctx
  | beta _ _ first second =>
    exact ⟨(by intro _ _ impossible;cases impossible),
      substituted (first (under ctx _)).1 (second ctx).1⟩
  | eta _ ih | natLitDF _ _ _ ih | strLitDF _ _ _ ih =>
    exact ⟨(by intro _ _ impossible;cases impossible),(ih ctx).1⟩
  | proofIrrel _ _ _ _ a b => exact ⟨(a ctx).1,(b ctx).1⟩
  | extra registered =>
    unfold supplied at registered
    cases registered
    constructor <;> intro _ _ impossible <;> cases impossible
  | bvarZeta _ found =>
    exact ⟨(by intro _ _ impossible;cases impossible),ctx _ _ _ found⟩
  | zeta _ _ _ value body =>
    have val := (value ctx).1
    exact ⟨(by intro _ _ impossible;cases impossible),substituted (body (letValue ctx _ val)).1 val⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lhs rhs =>
    exact ⟨(lhs ctx).1,(rhs ctx).1⟩
  | structEta _ _ _ _ _ _ _ _ _ lhs rhs => exact ⟨(lhs ctx).1,(rhs ctx).1⟩

theorem closed : EnvClosed .empty supplied where
  type_closed h := by cases h
  value_closed h _ := by cases h
  eqn_closed h := by
    unfold supplied at h
    cases h
    exact ⟨⟨by trivial,by trivial⟩,⟨by trivial,by trivial⟩,by trivial⟩

theorem displayed : Judges .empty supplied 0 [] invalid invalid (.sort (.succ .zero)) :=
  .extra (df := bad) (ls := []) rfl (by simp [eqAllowed,bad])
    (by simp [bad,invalid,missing,Expr.LevelWF,VLevel.WF]) (by simp [bad,invalid,missing,Expr.LevelWF,VLevel.WF])
    (by simp [bad,Expr.LevelWF,VLevel.WF]) (by simp) rfl

theorem cannot_form : ¬ IsType .empty supplied 0 [] missing := by
  rintro ⟨_,formed⟩
  exact (noName formed (by intro _ _ _ seen;cases seen)).1 _ _ rfl

theorem insufficient : ¬ Bodies .empty supplied := by
  intro known
  exact cannot_form (product closed known displayed (Locals.none []) (.inl rfl)).1

end Control

end Mettapedia.Languages.Lean.Spec.ProductFormation
