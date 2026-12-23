module

public import Mettapedia.Languages.Lean.Spec.Versions.Unique
public import Mettapedia.Languages.Lean.Spec.LevelEquality
import all Lean.Level

/-!
# Uniqueness under dependent function spaces

When a result type has the two-variable uniqueness proof, so does
the dependent function space. First compare the two functions on a
fresh argument and then use eta. The argument may occur in the result.
The head of either function may already be a partial application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open _root_.Lean (DefinitionSafety)
open Expr Lean4Lean

/-- A lifted binder body, supplied with the new variable of the
same depth, gives back the original body. -/
theorem Expr.inst_self_lift (b : Expr) (k : Nat) :
    (b.liftN 1 (k + 1)).inst (.bvar 0) k = b := by
  induction b generalizing k with
  | bvar i =>
    rw [liftN_bvar,inst_bvar]
    by_cases small : i < k
    · simp [small,show i < k+1 by omega]
    by_cases equal : i = k
    · subst i
      simp [liftN_bvar]
    · rw [ite_eq_right (by omega : ¬ i < k+1),ite_eq_right (by omega : ¬ i+1 < k),
        ite_eq_right (by omega : i+1 ≠ k)]
      rfl
  | app f a ihf iha => simp only [liftN,inst,ihf,iha]
  | lam d b ihd ihb | forallE d b ihd ihb => simp only [liftN,inst,ihd,ihb]
  | letE d v b ihd ihv ihb => simp only [liftN,inst,ihd,ihv,ihb]
  | proj _ _ s ih => simp only [liftN,inst,ih]
  | _ => rfl

namespace GenericPair

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {A B f g : Expr} {u : VLevel}

local notation "J" => TypedDefEq ext pg E eqs U safety

theorem at_variable (closed : EnvClosed E eqs)
    (fn : J Γ f f (.forallE A B)) :
    J (.cdecl A :: Γ) (.app f.lift (.bvar 0)) (.app f.lift (.bvar 0)) B := by
  have move := TypedDefEq.weak closed (.cdecl A) fn
  have applied := TypedDefEq.appDF (A := A.lift) (B := B.liftN 1 1) move (.bvar .zeroC)
  rwa [inst_self_lift B 0] at applied

/-- Equality in the function space at arbitrary typed functions. -/
theorem functions (closed : EnvClosed E eqs) (domain : J Γ A A (.sort u))
    (result : J (context (.cdecl A :: Γ) B) (.bvar 1) (.bvar 0) (B.liftN 2))
    (left : J Γ f f (.forallE A B)) (right : J Γ g g (.forallE A B)) :
    J Γ f g (.forallE A B) := by
  have body := specialize closed result (at_variable closed left) (at_variable closed right)
  exact .trans (.symm (.eta left)) (.trans (.lamDF domain body) (.eta right))

/-- The extra context belongs below the generic pair and below
the fresh argument. -/
theorem weaken_at (closed : EnvClosed E eqs) {n k : Nat} {Γ' : List LocalDecl}
    (generic : J (context Γ B) (.bvar 1) (.bvar 0) (B.liftN 2)) (move : LiftCtx n k Γ Γ') :
    J (context Γ' (B.liftN n k)) (.bvar 1) (.bvar 0) ((B.liftN n k).liftN 2) := by
  have lifted := LiftCtx.succ (d := .cdecl B.lift) (LiftCtx.succ (d := .cdecl B) move)
  have read := TypedDefEq.weakN closed generic lifted
  simp only [LocalDecl.liftN,lift,liftN_liftN_comm B 1 n 0 k (Nat.zero_le _),
    liftN_bvar_lt (by omega : 1 < k+1+1),liftN_bvar_lt (by omega : 0 < k+1+1),
    liftN_liftN_comm B 2 n 0 k (Nat.zero_le _)] at read
  exact read

theorem pi (closed : EnvClosed E eqs) (domain : J Γ A A (.sort u))
    (result : J (context (.cdecl A :: Γ) B) (.bvar 1) (.bvar 0) (B.liftN 2)) :
    J (context Γ (.forallE A B)) (.bvar 1) (.bvar 0) ((Expr.forallE A B).liftN 2) := by
  apply (characterization closed).mpr
  intro Δ f g left right
  have insert := LiftCtx.zero (Γ := Γ) Δ rfl
  exact functions closed (TypedDefEq.weakN closed domain insert)
    (weaken_at closed result (LiftCtx.succ insert)) left right

end GenericPair

namespace LevelEquality

/-- Cached positive level decisions persist under every level
substitution. The problem size and hence the required fuel may change. -/
def decideLevels (u v : VLevel) := same (max u.bound v.bound + 1) [] u v

theorem positive_transport {u v : VLevel} (yes : decideLevels u v = true) (us : List VLevel) :
    decideLevels (u.inst us) (v.inst us) = true := by
  apply (same_iff _ _).mpr
  rw [VLevel.equiv_def]
  intro ρ
  rw [VLevel.eval_inst,VLevel.eval_inst]
  exact VLevel.equiv_def.mp ((same_iff _ _).mp yes) _

/-- A negative decision on an open expression may turn positive
on instantiation. -/
theorem negative_control :
    decideLevels (.param 0) .zero = false ∧
    decideLevels ((VLevel.param 0).inst [.zero]) (VLevel.zero.inst [.zero]) = true := by
  decide +kernel

/-- The extra contribution of `succ u` is already covered. When
`u = 0` it is covered by the constant one, and otherwise by the imax. -/
def guardedSucc (u : VLevel) : VLevel := .max (.imax (.succ u) u) (.succ .zero)

theorem covered (u : VLevel) :
    decideLevels (guardedSucc u) (.max (guardedSucc u) (.succ u)) = true := by
  apply (same_iff _ _).mpr
  rw [VLevel.equiv_def]
  intro ρ
  by_cases zero : u.eval ρ = 0 <;> simp [guardedSucc,VLevel.eval,Lean.Nat.imax,zero]

theorem separating_pair :
    let a := guardedSucc (.param 0)
    decideLevels (.succ a) (.succ (.max a (.succ (.param 0)))) = true ∧
    decideLevels (.succ a) (.succ (.param 0)) = false := by
  decide +kernel

end LevelEquality

end Mettapedia.Languages.Lean.Spec
