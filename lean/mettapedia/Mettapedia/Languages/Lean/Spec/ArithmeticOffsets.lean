module

public import Mettapedia.Languages.Lean.Spec.NatLitArith
public import Mettapedia.Languages.Lean.Spec.OuterContext

/-!
# Comparing natural-number offsets without exposing their successors

The right argument of addition can be a large numeral while its left
argument is a projection of a variable. Two such chains need not be
expanded in order to cancel a common prefix. This file works directly
in the kernel judgment, including under local declarations. The two
series need not be of the same kind or start at the same value.

A closed table of answers does not license this operation. The
successor equation and the simultaneous predecessor equation below
are claims over open variables, as in the arithmetic recognizer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatLitArith

open _root_.Lean (Name DefinitionSafety)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "J" => TypedDefEq ext pg E eqs U safety

/-- A representation of a chain of successors in the current context. -/
structure Series (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) (f : Nat → Expr) : Prop where
  typed (i : Nat) : TypedDefEq ext pg E eqs U safety Γ (f i) (f i) natE
  next (i : Nat) : TypedDefEq ext pg E eqs U safety Γ (f (i+1)) (succE (f i)) natE

/-- A zero offset is represented by its base. -/
def offset (x : Expr) : Nat → Expr
  | 0 => x
  | n+1 => app2 `Nat.add x (litE (n+1))

namespace Setting

variable (S : Setting ext pg E eqs U safety)
include S

theorem numerals (Γ : List LocalDecl) :
    Series ext pg E eqs U safety Γ litE :=
  ⟨S.litT Γ, fun i => S.lit Γ (i+1)⟩

/-- Two arbitrary arguments may have free variables in common. Insert
the second argument under the first binder, then remove that binder. -/
theorem supply {x y a b T : Expr} (claim : J [.cdecl natE, .cdecl natE] a b T)
    (hx : J Γ x x natE) (hy : J Γ y y natE) :
    J Γ ((a.inst y.lift).inst x) ((b.inst y.lift).inst x) ((T.inst y.lift).inst x) :=
  ((claim.append Γ).inst_cdecl S.henv (hy.weak S.henv (.cdecl natE))).inst_cdecl S.henv hx

theorem addition {x : Expr} (a : ∀ c ∈ addClaims, c.Holds ext pg E eqs U safety)
    (hx : J Γ x x natE) (n : Nat) :
    J Γ (app2 `Nat.add x (litE n)) (offset x n) natE := by
  obtain ⟨fn, base, _⟩ := recClaims_holds a
  cases n with
  | zero =>
    have bz := (base.append Γ).inst_cdecl S.henv hx
    change J Γ (app2 `Nat.add (x.liftN 0) zeroE) (x.liftN 0) natE at bz
    rw [Expr.liftN_zero] at bz
    exact .trans (.appDF (.appDF (fn.append Γ) hx) (S.lit Γ 0)) bz
  | succ n => exact .appDF (.appDF (fn.append Γ) hx) (S.litT Γ (n+1))

theorem offsets {x : Expr} (a : ∀ c ∈ addClaims, c.Holds ext pg E eqs U safety)
    (hx : J Γ x x natE) :
    Series ext pg E eqs U safety Γ (offset x) := by
  obtain ⟨fn, _, step⟩ := recClaims_holds a
  constructor
  · intro n
    have link := S.addition a hx n
    exact link.symm.trans link
  · intro i
    have move := S.supply step hx (S.litT Γ i)
    change J Γ (app2 `Nat.add (x.liftN 0) (succE (litE i)))
      (succE (app2 `Nat.add (x.liftN 0) (litE i))) natE at move
    rw [Expr.liftN_zero] at move
    exact .trans (.appDF (.appDF (fn.append Γ) hx) (S.lit Γ (i+1)))
      (.trans move (.appDF (S.hsucc.append Γ) (S.addition a hx i)))

theorem diagonal {c : Name} {u v w : Bool}
    (cmp : ∀ p ∈ cmpClaims c u v w, p.Holds ext pg E eqs U safety)
    {x y : Expr} (hx : J Γ x x natE) (hy : J Γ y y natE) :
    J Γ (app2 c (succE x) (succE y)) (app2 c x y) boolE := by
  have rule := cmp ⟨[natE, natE], app2 c (succE (.bvar 1)) (succE (.bvar 0)),
    app2 c (.bvar 1) (.bvar 0), boolE⟩ (by simp [cmpClaims])
  have out := S.supply rule hx hy
  let z := (y.lift.liftN 0).inst x
  change J Γ (app2 c (succE (x.liftN 0)) (succE z)) (app2 c (x.liftN 0) z) boolE at out
  have hz : z = y := by unfold z; rw [Expr.liftN_zero, Expr.inst_lift_self y x 0]
  rwa [hz, Expr.liftN_zero] at out

theorem common {c : Name} {u v w : Bool}
    (cmp : ∀ p ∈ cmpClaims c u v w, p.Holds ext pg E eqs U safety)
    {f g : Nat → Expr} (F : Series ext pg E eqs U safety Γ f)
    (G : Series ext pg E eqs U safety Γ g) (m n k : Nat) :
    J Γ (app2 c (f (m+k)) (g (n+k))) (app2 c (f m) (g n)) boolE := by
  have fn : J Γ (.const c []) (.const c []) (binTy boolE) :=
    (cmp ⟨[], .const c [], .const c [], binTy boolE⟩ (by simp [cmpClaims])).append Γ
  induction k with
  | zero => exact .appDF (.appDF fn (F.typed m)) (G.typed n)
  | succ k ih =>
    exact .trans (.appDF (.appDF fn (F.next (m+k))) (G.next (n+k)))
      (.trans (S.diagonal cmp (F.typed (m+k)) (G.typed (n+k))) ih)

/-- All shared steps at once. The result can remain an open comparison. -/
theorem cancel {c : Name} {u v w : Bool}
    (cmp : ∀ p ∈ cmpClaims c u v w, p.Holds ext pg E eqs U safety)
    {f g : Nat → Expr} (F : Series ext pg E eqs U safety Γ f)
    (G : Series ext pg E eqs U safety Γ g) (m n : Nat) :
    J Γ (app2 c (f m) (g n)) (app2 c (f (m-n)) (g (n-m))) boolE := by
  have h := S.common cmp F G (m-n) (n-m) (min m n)
  rwa [show m - n + min m n = m by omega, show n - m + min m n = n by omega] at h

end Setting

end Mettapedia.Languages.Lean.Spec.NatLitArith
