module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.SimpleTypes
public import Mettapedia.Logic.HOL.Syntax.Term

/-!
# The page's sorts and simple types

The page has the sorts `Prop`, `Set` and functions over type variables. A simple type of Megalodon is such a sort
(`sort`): its first base type is `Set`, and its type variables and its other base types are type variables of the
page. `kind` reads a sort as a simple type; it undoes `sort` (`kind_sort`), and on the sorts that the page writes,
`PlainSort`, `sort` undoes it (`sort_kind`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.Parametric (SortExpr Ty)
open Mettapedia.Logic.HOL (Ctx)

variable {d : Nat}

/-- The type variables of the page: the kernel's type variables, and its base types except the first. -/
abbrev Params (d : Nat) := Fin d ⊕ Nat
abbrev Srt (d : Nat) := Ty H (Params d)

/-- The sort of a simple type. -/
def sort : Simple d → Srt d
  | .prop => prop
  | .base (.inl i) => .param (.inl i)
  | .base (.inr 0) => sets
  | .base (.inr (n + 1)) => .param (.inr n)
  | .arr a b => fn (sort a) (sort b)

mutual
/-- The simple type of a sort. The sorts of the framework itself, which no term of the page has, are read as the type
of propositions. -/
def simple : SortExpr (Params d) → Simple d
  | .param (.inl i) => .base (.inl i)
  | .param (.inr n) => .base (.inr (n + 1))
  | .con c args => match simpleArgs args with
    | [a, b] => .arr a b
    | _ => if c == "Set" then .base (.inr 0) else .prop
  | .arrow _ _ | .multiBinder _ | .collection _ _ => .prop
termination_by structural t => t
def simpleArgs : List (SortExpr (Params d)) → List (Simple d)
  | [] => []
  | t :: ts => simple t :: simpleArgs ts
termination_by structural ts => ts
end

/-- The simple type of a sort. -/
def kind (a : Srt d) : Simple d := simple a.expr

@[simp] theorem kind_prop : kind (prop : Srt d) = .prop := by kernel_rfl
@[simp] theorem kind_fn (a b : Srt d) : kind (fn a b) = .arr (kind a) (kind b) := by kernel_rfl

/-- **The sort of a simple type stands for this type.** -/
@[simp] theorem kind_sort : (a : Simple d) → kind (sort a) = a
  | .prop => kind_prop
  | .base (.inl _) => by kernel_rfl
  | .base (.inr 0) => by kernel_rfl
  | .base (.inr (_ + 1)) => by kernel_rfl
  | .arr a b => (kind_fn _ _).trans (by rw [kind_sort a, kind_sort b])

@[simp] theorem map_kind_sort (Γ : List (Simple d)) : (Γ.map sort).map kind = Γ := by
  rw [List.map_map]
  exact (List.map_congr_left fun a _ => kind_sort a).trans (List.map_id Γ)

/-! ## The sorts that the page writes -/

/-- The sorts that the page writes: `Prop`, `Set`, type variables, and functions between such sorts. -/
def PlainSort (a : Srt d) : Prop := ∃ τ : Simple d, sort τ = a

theorem fn_injective {a b a' b' : Srt d} (h : fn a b = fn a' b') : a = a' ∧ b = b' := by
  have h : SortExpr.con "Fun" [a.expr, b.expr] = .con "Fun" [a'.expr, b'.expr] := congrArg (·.expr) h
  injection h with _ h
  injection h with ha h
  injection h with hb _
  exact ⟨Ty.ext ha, Ty.ext hb⟩

theorem sort_injective {a b : Simple d} (h : sort a = sort b) : a = b := by
  rw [← kind_sort a, h, kind_sort]

theorem sort_eq_fn {τ : Simple d} {a b : Srt d} (h : sort τ = fn a b) :
    ∃ α β : Simple d, τ = .arr α β ∧ sort α = a ∧ sort β = b := by
  have shape : (sort τ).expr = .con "Fun" [a.expr, b.expr] := congrArg (·.expr) h
  match τ with
  | .arr α β => exact ⟨α, β, rfl, fn_injective h⟩
  | .prop => exact absurd (SortExpr.con.inj shape).1 (by decide)
  | .base (.inl _) => cases shape
  | .base (.inr 0) => exact absurd (SortExpr.con.inj shape).1 (by decide)
  | .base (.inr (_ + 1)) => cases shape

theorem sort_kind {s : Srt d} (plain : PlainSort s) : sort (kind s) = s := by
  obtain ⟨a, rfl⟩ := plain
  rw [kind_sort]

theorem plain_fn {a b : Srt d} (h : PlainSort (fn a b)) : PlainSort a ∧ PlainSort b := by
  obtain ⟨τ, h⟩ := h
  obtain ⟨α, β, rfl, first, second⟩ := sort_eq_fn h
  exact ⟨⟨α, first⟩, ⟨β, second⟩⟩

/-! ## Variables -/

/-- A variable of a context of simple types, on the page. -/
def pvar : {Δ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → HOL.Var Δ a →
    Mettapedia.OSLF.Binding.Var (Δ.map sort) (sort a)
  | _, _, .vz => .zero
  | _, _, .vs v => .succ (pvar v)

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
