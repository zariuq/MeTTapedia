module

public import Mettapedia.Languages.Lean.Spec.LiteralIteration
public import Mathlib.Data.Nat.Size

/-!
# Repeating a translation by composing it with itself

The equations for the function being recognized are checked in open
contexts. The first input counts doublings. The second is the argument
of the translation and occurs only at the inner call. The same constant
and the same predecessor occur at both calls.

A proposed offset supplies its own size bound. A nonzero translation is
shifted only if the result will have exactly the proposed bit length.
Zero needs no shift. No inference depends on the spelling of the function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.IteratedAddition

open Lean4Lean NatLitArith

/-- After `n` doublings, a translation by `d` translates by this amount. -/
def offset (d n : Nat) : Nat := d <<< n

theorem initial (d : Nat) : offset d 0 = d := by simp [offset]

theorem double (d n : Nat) : offset d (n+1) = offset d n + offset d n := by
  simp only [offset, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

/-- The order of the guards matters when the shift is very large. -/
def matchesOffset (d n amount : Nat) : Bool :=
  if d = 0 then amount == 0 else
    (d.size + n == amount.size) && (offset d n == amount)

theorem matchesOffset_iff (d n amount : Nat) :
    matchesOffset d n amount = true ↔ offset d n = amount := by
  by_cases zero : d = 0
  · subst d
    rw [matchesOffset, ite_eq_left rfl, beq_iff_eq, offset, Nat.zero_shiftLeft, eq_comm]
  rw [matchesOffset, ite_eq_right zero, Bool.and_eq_true_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨And.right, fun h => ⟨h ▸ (Nat.size_shiftLeft zero n).symm, h⟩⟩

theorem bound {d n amount : Nat} (positive : d ≠ 0) (ok : matchesOffset d n amount = true) :
    n < amount.size := by
  rw [← (matchesOffset_iff _ _ _).mp ok, offset, Nat.size_shiftLeft positive]
  have pos : 0 < d.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero positive)
  omega

/-- Cancellation depends on a common first argument. -/
theorem distinguish {i j : Nat} (different : i ≠ j) (m : Nat) : m + i ≠ m + j :=
  fun eq => different (Nat.add_left_cancel eq)

theorem controls :
    matchesOffset 1 19 524288 = true ∧ matchesOffset 0 4294967296 0 = true ∧
    matchesOffset 1 4294967296 0 = false ∧ matchesOffset 3 2 13 = false ∧
    (1 : Nat) + 2 = 2 + 1 := by decide

/-- The open binder at index one is the predecessor, and the innermost
binder is the argument of the function. -/
def base (g : Name) (d : Nat) : OpClaim :=
  ⟨[natE], app2 g zeroE (.bvar 0), app2 `Nat.add (.bvar 0) (litE d), natE⟩

def step (g : Name) : OpClaim :=
  ⟨[natE, natE], app2 g (succE (.bvar 1)) (.bvar 0),
    app2 g (.bvar 1) (app2 g (.bvar 1) (.bvar 0)), natE⟩

def claims (g : Name) (d : Nat) : List OpClaim :=
  litClaims ++ addClaims ++ [LiteralIteration.binary g, base g d, step g]

variable {E : Env} {eqs : Equation → Prop} {g : Name} {d U : Nat}
  {pg : ProjGuardPolicy} {s : Lean.DefinitionSafety}

/-- Application of a binary expression, possibly open in the surrounding context. -/
def applyTwo (f a b : Expr) : Expr := .app (.app f a) b

section Open

variable {Γ : List LocalDecl} {f a : Expr}

private theorem apply_congr {x y x' y' : Expr}
    (F : TypedHasType true pg E eqs U s Γ f (binTy natE))
    (X : TypedDefEq true pg E eqs U s Γ x x' natE)
    (Y : TypedDefEq true pg E eqs U s Γ y y' natE) :
    TypedDefEq true pg E eqs U s Γ (applyTwo f x y) (applyTwo f x' y') natE :=
  .appDF (.appDF F X) Y

/-- Two open equations suffice to compute a translation in *any* context.
Both functions may refer to local variables. Lifting them through the fresh
variables and substituting back prevents an accidental capture of the seed.
No syntactic property of a particular recursive definition is assumed. -/
theorem translate (S : Setting true pg E eqs U s)
    (F : TypedHasType true pg E eqs U s Γ f (binTy natE))
    (add : ∀ i j, TypedDefEq true pg E eqs U s Γ
      (applyTwo a (litE i) (litE j)) (litE (i + j)) natE)
    (atZero : TypedDefEq true pg E eqs U s (.cdecl natE :: Γ)
      (applyTwo f.lift zeroE (.bvar 0)) (applyTwo a.lift (.bvar 0) (litE d)) natE)
    (atSucc : TypedDefEq true pg E eqs U s (.cdecl natE :: .cdecl natE :: Γ)
      (applyTwo f.lift.lift (succE (.bvar 1)) (.bvar 0))
      (applyTwo f.lift.lift (.bvar 1) (applyTwo f.lift.lift (.bvar 1) (.bvar 0))) natE)
    {x y : Expr} {n m : Nat}
    (first : TypedDefEq true pg E eqs U s Γ x (litE n) natE)
    (second : TypedDefEq true pg E eqs U s Γ y (litE m) natE) :
    TypedDefEq true pg E eqs U s Γ (applyTwo f x y) (litE (m + offset d n)) natE := by
  refine .trans (apply_congr F first second) ?_
  clear first second x y
  induction n generalizing m with
  | zero =>
    rw [initial]
    have start := atZero.inst_cdecl S.henv (S.litT Γ m)
    simp only [applyTwo, Expr.lift, Expr.inst, Expr.inst_lift_self] at start
    exact .trans (apply_congr F (S.lit Γ 0) (S.litT Γ m)) (.trans start (add m d))
  | succ n ih =>
    rw [double, ← Nat.add_assoc]
    have atM := atSucc.inst_cdecl S.henv (S.litT (.cdecl natE :: Γ) m)
    simp only [applyTwo, Expr.lift, Expr.inst, Expr.inst_lift_self] at atM
    have next := atM.inst_cdecl S.henv (S.litT Γ n)
    simp only [Expr.inst, Expr.inst_lift_self] at next
    exact .trans (apply_congr F (S.lit Γ (n+1)) (S.litT Γ m))
      (.trans next (.trans (apply_congr F (S.litT Γ n) (ih (m := m))) (ih (m := m + offset d n))))

end Open

/-- Every pair of literal inputs is covered by the same finite set of
typing and equation checks. The induction hypothesis is applied first
at `m`, then at the intermediate value `m + offset d n`. -/
theorem derive (nat : E.lookup natName = some natInductInfo) (closed : EnvClosed E eqs)
    (proved : ∀ c ∈ claims g d, c.Holds true pg E eqs U s)
    (n m : Nat) :
    TypedDefEq true pg E eqs U s [] (app2 g (litE n) (litE m)) (litE (m + offset d n)) natE := by
  have S : Setting true pg E eqs U s :=
    ⟨rfl, nat, closed, proved ⟨[],zeroE,zeroE,natE⟩ (by simp [claims,litClaims]),
      proved ⟨[],succC,succC,.forallE natE natE⟩ (by simp [claims,litClaims])⟩
  have op := proved (LiteralIteration.binary g) (by simp [claims])
  have add := S.add (fun c h => proved c (by simp [claims,h]))
  exact translate (f := .const g []) (a := .const `Nat.add []) S op (fun i j => add j i)
    (proved (base g d) (by simp [claims])) (proved (step g) (by simp [claims]))
    (S.litT [] n) (S.litT [] m)

/-- Closed admission checks can be reused under binders, on open inputs
that the caller has independently converted to the specified literals. -/
theorem checked {eqL : List Equation} {fuel n m amount : Nat} {x y : Expr} {Γ : List LocalDecl}
    (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (ok : LiteralIteration.check E eqL fuel (claims g d) = .ok ())
    (size : matchesOffset d n amount = true)
    (left : TypedDefEq true .strictNeverZero E eqs U s Γ x (litE n) natE)
    (right : TypedDefEq true .strictNeverZero E eqs U s Γ y (litE m) natE) :
    TypedDefEq true .strictNeverZero E eqs U s Γ (app2 g x y) (litE (m + amount)) natE := by
  obtain ⟨nat, proved⟩ := LiteralIteration.check_sound allowed ok
  have declared : TypedHasType true .strictNeverZero E eqs 0 .safe [] (.const g []) (binTy natE) :=
    proved (LiteralIteration.binary g) (by simp [claims])
  have typed : TypedHasType true .strictNeverZero E eqs U s Γ (.const g []) (binTy natE) :=
    ((TypedDefEq.instL_strict (U' := U) (us := []) (by simp) declared).safeMono s).append Γ
  rw [← (matchesOffset_iff _ _ _).mp size]
  have here := derive nat closed proved n m
  exact .trans (.appDF (.appDF typed left) right)
    (((TypedDefEq.instL_strict (U' := U) (us := []) (by simp) here).safeMono s).append Γ)

end Mettapedia.Languages.Lean.Spec.IteratedAddition
