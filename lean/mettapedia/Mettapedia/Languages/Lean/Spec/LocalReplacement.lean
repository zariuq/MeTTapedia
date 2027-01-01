module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Replacing local declarations by their values

A comparison can use the variable of a different local declaration
at the same position if it has the required type and, for a local
definition, is equal to the required value. This is both sufficient
and necessary for transporting every judgment below that position
in the extended calculus. No change of the later declarations or
the compared expressions is required.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LocalReplacement

open Lean4Lean

/-- Insert one slot immediately outside the observed variable,
then instantiate that variable by the new slot. -/
theorem cancel (e : Expr) (k : Nat) :
    (e.liftN 1 (k+1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.liftN_bvar]
    split
    next small =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with below|rfl
      · exact Expr.inst_bvar_lt below _
      · rw [Expr.inst_bvar_self,Expr.liftN_bvar,ite_eq_right (by omega),Nat.zero_add]
    next large => rw [Expr.inst_bvar,ite_eq_right (by omega),ite_eq_right (by omega)]; rfl
  | lit | const | sort => rfl
  | app _ _ ih jh | lam _ _ ih jh | forallE _ _ ih jh =>
    simp only [Expr.liftN,Expr.inst,ih,jh]
  | letE _ _ _ a b c => simp only [Expr.liftN,Expr.inst,a,b,c]
  | proj _ _ _ ih => simp only [Expr.liftN,Expr.inst,ih]

theorem cancel_decl (d : LocalDecl) (k : Nat) :
    (d.liftN 1 (k+1)).inst (.bvar 0) k = d := by
  cases d <;> simp only [LocalDecl.inst,LocalDecl.liftN,cancel]

theorem exchange (front Γ : List LocalDecl) (old new : LocalDecl) :
    ∃ middle, LiftCtx 1 (front.length+1) (front ++ old :: Γ) middle ∧
      InstCtx (new :: Γ) (old.liftN 1 0) (.bvar 0) front.length middle (front ++ new :: Γ) := by
  induction front with
  | nil => exact ⟨_,.succ LiftCtx.one,.zero⟩
  | cons d front ih =>
    obtain ⟨middle,prior,remove⟩ := ih
    refine ⟨_,.succ prior,?_⟩
    have next := InstCtx.succ (d := d.liftN 1 (front.length+1)) remove
    rw [cancel_decl] at next
    exact next

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {old new : LocalDecl}

def Fits (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) (old new : LocalDecl) :=
  SubstFits ext pg E eqs U safety (new :: Γ) (.bvar 0) (old.liftN 1 0)

def Moves (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) (old new : LocalDecl) :=
  ∀ (front : List LocalDecl) {x y T},
    TypedDefEq ext pg E eqs U safety (front ++ old :: Γ) x y T →
    TypedDefEq ext pg E eqs U safety (front ++ new :: Γ) x y T

variable (closed : EnvClosed E eqs)

include closed in
theorem relocate (fits : Fits ext pg E eqs U safety Γ old new) :
    Moves ext pg E eqs U safety Γ old new := by
  intro front x y T given
  obtain ⟨middle,weak,remove⟩ := exchange front Γ old new
  have above := given.weakN closed weak
  have out := TypedDefEq.instN closed fits above remove
  simpa only [cancel] using out

include closed in
theorem exact_at :
    Moves true pg E eqs U safety Γ old new ↔ Fits true pg E eqs U safety Γ old new := by
  refine ⟨?_,relocate closed⟩
  intro accepts
  cases old with
  | cdecl A => exact accepts [] (.bvar .zeroC)
  | ldecl A v => exact accepts [] (.bvarZeta rfl .zero)

include closed in
theorem domain {A B : Expr} {u : VLevel} (same : TypedDefEq ext pg E eqs U safety Γ A B (.sort u)) :
    Moves ext pg E eqs U safety Γ (.cdecl A) (.cdecl B) := by
  apply relocate closed
  exact TypedDefEq.defeqDF (TypedDefEq.symm (same.weak closed (.cdecl B))) (.bvar .zeroC)

include closed in
theorem definition {A B v w : Expr} {u : VLevel}
    (types : TypedDefEq true pg E eqs U safety Γ A B (.sort u))
    (values : TypedDefEq true pg E eqs U safety Γ v w A) :
    Moves true pg E eqs U safety Γ (.ldecl A v) (.ldecl B w) := by
  apply relocate closed
  have same := types.weak closed (.ldecl B w)
  have oldValue := values.weak closed (.ldecl B w)
  exact TypedDefEq.trans (.defeqDF (.symm same) (.bvarZeta rfl .zero)) (.symm oldValue)

include closed in
theorem domains {A B : Expr} {u : VLevel}
    (same : TypedDefEq ext pg E eqs U safety Γ A B (.sort u))
    (front : List LocalDecl) (x y T : Expr) :
    TypedDefEq ext pg E eqs U safety (front ++ .cdecl A :: Γ) x y T ↔
      TypedDefEq ext pg E eqs U safety (front ++ .cdecl B :: Γ) x y T :=
  ⟨domain closed same front,domain closed (.symm same) front⟩

include closed in
theorem definitions {A B v w : Expr} {u : VLevel}
    (types : TypedDefEq true pg E eqs U safety Γ A B (.sort u))
    (values : TypedDefEq true pg E eqs U safety Γ v w A)
    (front : List LocalDecl) (x y T : Expr) :
    TypedDefEq true pg E eqs U safety (front ++ .ldecl A v :: Γ) x y T ↔
      TypedDefEq true pg E eqs U safety (front ++ .ldecl B w :: Γ) x y T :=
  ⟨definition closed types values front,
    definition closed (.symm types) (.defeqDF types (.symm values)) front⟩

end Mettapedia.Languages.Lean.Spec.LocalReplacement
