module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Comparing inhabitants by two fresh variables

An equality of the two projections in the generic context is equivalent
to equality of all inhabitants in all extensions of the current context.
The quantification over extensions matters for open terms. In particular
a test on closed inhabitants alone need not supply the generic equality.

The argument uses only weakening and typed substitution, so it works
with either projection guard and with or without the extended rules.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Expr

namespace GenericPair

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {A a b : Expr}

local notation "J" => TypedDefEq ext pg E eqs U safety

/-- After introducing the first variable the second domain is lifted once. -/
def context (Γ : List LocalDecl) (A : Expr) : List LocalDecl :=
  .cdecl A.lift :: .cdecl A :: Γ

theorem variables (Γ : List LocalDecl) (A : Expr) :
    LocalTyLookup (context Γ A) 1 (A.liftN 2) ∧
    LocalTyLookup (context Γ A) 0 (A.liftN 2) := by
  rw [← liftN_liftN_merge A 1 1 0 0 (by decide) (by decide)]
  exact ⟨.succ .zeroC, .zeroC⟩

/-- Substitute the second inhabitant under the first binder, then
substitute the first. The type returns to the original context. -/
theorem specialize (closed : EnvClosed E eqs)
    (generic : J (context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2))
    (ha : J Γ a a A) (hb : J Γ b b A) : J Γ a b A := by
  have one := TypedDefEq.inst_cdecl closed generic (TypedDefEq.weak closed (.cdecl A) hb)
  rw [inst_bvar_succ _ 0, inst_bvar_self, liftN_zero,
    inst_liftN_gap A b.lift 1 0 0 (by decide) (by decide)] at one
  have two := TypedDefEq.inst_cdecl closed one ha
  rw [inst_bvar_self, liftN_zero, inst_lift_self, inst_lift_self] at two
  exact two

/-- Weakening inserts declarations *below* the two generic variables.
A proof used under additional binders is about the lifted type. -/
theorem weaken (closed : EnvClosed E eqs)
    (generic : J (context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2)) (Δ : List LocalDecl) :
    J (context (Δ ++ Γ) (A.liftN Δ.length)) (.bvar 1) (.bvar 0) ((A.liftN Δ.length).liftN 2) := by
  have move : LiftCtx Δ.length 2 (context Γ A) (context (Δ ++ Γ) (A.liftN Δ.length)) := by
    have insert := LiftCtx.succ (d := .cdecl A.lift) <|
      LiftCtx.succ (d := .cdecl A) <| LiftCtx.zero (Γ := Γ) Δ rfl
    simp only [LocalDecl.liftN, lift, liftN_liftN_comm A 1 Δ.length 0 0 (by decide)] at insert
    exact insert
  have h := TypedDefEq.weakN closed generic move
  rw [liftN_bvar_lt (by decide : 1 < 2),liftN_bvar_lt (by decide : 0 < 2),
    liftN_liftN_comm A 2 Δ.length 0 0 (by decide)] at h
  exact h

theorem characterization (closed : EnvClosed E eqs) :
    J (context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2) ↔
      ∀ (Δ : List LocalDecl) (x y : Expr),
        J (Δ ++ Γ) x x (A.liftN Δ.length) → J (Δ ++ Γ) y y (A.liftN Δ.length) →
        J (Δ ++ Γ) x y (A.liftN Δ.length) := by
  constructor
  · intro test Δ _ _ hx hy
    exact specialize closed (weaken closed test Δ) hx hy
  · intro h
    obtain ⟨first,second⟩ := variables Γ A
    exact h [.cdecl A.lift,.cdecl A] _ _ (.bvar first) (.bvar second)

/-- A closed type allows the generic proof to be reused in any ambient
context. Neither actual inhabitant needs to be closed. -/
theorem specialize_closed (closed : EnvClosed E eqs) (scope : A.ClosedN 0)
    (generic : J (context [] A) (.bvar 1) (.bvar 0) (A.liftN 2))
    (ha : J Γ a a A) (hb : J Γ b b A) : J Γ a b A := by
  have h := weaken closed generic Γ
  rw [List.append_nil,scope.liftN_eq (Nat.le_refl 0)] at h
  exact specialize closed h ha hb

/-- For an unannotated conversion edge, its interpretation must apply
at a common type of the two endpoints. The generic context supplies
both required typing judgments. -/
theorem of_conversion (closed : EnvClosed E eqs)
    (convert : ∀ T, J (context Γ A) (.bvar 1) (.bvar 1) T →
      J (context Γ A) (.bvar 0) (.bvar 0) T →
      J (context Γ A) (.bvar 1) (.bvar 0) T)
    (ha : J Γ a a A) (hb : J Γ b b A) : J Γ a b A := by
  obtain ⟨first,second⟩ := variables Γ A
  exact specialize closed (convert _ (.bvar first) (.bvar second)) ha hb

theorem of_proposition (closed : EnvClosed E eqs) (sort : J Γ A A (.sort .zero)) :
    J (context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2) := by
  obtain ⟨first,second⟩ := variables Γ A
  exact .proofIrrel (TypedDefEq.weakN closed sort (.zero [.cdecl A.lift,.cdecl A] rfl))
    (.bvar first) (.bvar second)

/-- A domain that uses the surrounding variable points past both
fresh binders. Omitting the lift makes the newer variable depend on
its neighbour. -/
theorem capture_control (Γ : List LocalDecl) :
    ¬ LocalTyLookup (.cdecl (.bvar 0) :: .cdecl (.bvar 0) :: Γ) 0 (.bvar 2) := by
  intro wrong
  cases wrong

end GenericPair

end Mettapedia.Languages.Lean.Spec
