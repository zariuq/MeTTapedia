module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Permissions
public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Questions
public import Lean4Lean.Theory.Typing.Telescope

/-! # Applying an entire dependent telescope

The next domain is instantiated after each argument. The same ordered
occurrences serve the authored core typing question and the revised
judgment over the extended expression language. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


open Mettapedia.Languages.Lean.Spec.Revision
open Lean4Lean (VExpr VEnv)

theorem inst_products (a : Expr) (B : Expr) (k : Nat) (Δ : List Expr) :
    (Expr.forallTel Δ B).inst a k =
      Expr.forallTel (Expr.instTel a k Δ) (B.inst a (k + Δ.length)) := by
  induction Δ generalizing k with
  | nil => rfl
  | cons x Δ ih =>
    simp only [Expr.forallTel,Expr.inst,Expr.instTel,List.length_cons,ih]
    rw [show k + 1 + Δ.length = k + (Δ.length + 1) by omega]

/-- Every checked telescope gives a spine. The converse would need to
account for the type changes that a spine can additionally express. -/
theorem args_spine {j : Block.Judgment} {U : Nat} {Γ : List Expr} {as Δ : List Expr}
    (args : j.ArgsWF U Γ as Δ) (B : Expr) :
    ApplicationSpine (j U Γ) (Expr.forallTel Δ B) as as (Expr.substArgs B as) ∧
    as.length = Δ.length := by
  induction as generalizing Δ B with
  | nil =>
    cases Δ with
    | nil => exact ⟨.nil,rfl⟩
    | cons => cases args
  | cons a xs ih =>
    cases Δ with
    | nil => cases args
    | cons A Δ =>
      obtain ⟨head,tail⟩ := args
      obtain ⟨more,len⟩ := ih tail (B.inst a xs.length)
      rw [Expr.length_instTel] at len
      refine ⟨.arg head ?_,congrArg Nat.succ len⟩
      rw [inst_products, Nat.zero_add, ← len]
      exact more

theorem apply_revised {t : Theory} {U : Nat} {s : Lean.DefinitionSafety}
    {Γ Δ as : List Expr} {f B : Expr}
    (fn : Revision.Derives t U s (Γ.map .cdecl) f f (Expr.forallTel Δ B))
    (args : (familyJ t s).ArgsWF U Γ as Δ) :
    Revision.Derives t U s (Γ.map .cdecl) (f.appN as) (f.appN as) (Expr.substArgs B as) :=
  Permissions.application t U s _ fn (args_spine args B).1

section Core

open Lean4Lean.VExpr
open LeanProofs (typesOf host typing_iff)
variable {env : VEnv} {U : Nat} {Γ : List VExpr}

/-- Each contributor answers the typing question for its actual local
goal. This is a list of questions about Lean terms, not a check of a
particular tactic or its search history. -/
def Questions (env : VEnv) (U : Nat) (Γ : List VExpr) :
    List VExpr → List VExpr → Prop
  | [], [] => True
  | a :: as, A :: Δ =>
    A ∈ typesOf (host env U) Γ a ∧ Questions env U Γ as (instTel a 0 Δ)
  | _, _ => False

variable (ordered : env.Ordered) (formed : Lean4Lean.OnCtx Γ (env.IsType U))
include ordered formed

theorem questions_iff (as Δ : List VExpr) :
    Questions env U Γ as Δ ↔ env.ArgsWF U Γ as Δ := by
  induction as generalizing Δ with
  | nil => cases Δ <;> rfl
  | cons a as ih =>
    cases Δ with
    | nil => rfl
    | cons A Δ => exact and_congr (typing_iff ordered formed a A) (ih _)

theorem apply_core {Δ as : List VExpr} {f B : VExpr}
    (fn : forallTel Δ B ∈ typesOf (host env U) Γ f) (proofs : Questions env U Γ as Δ) :
    env.HasType U Γ (appN f as) (substArgs B as) ∧
    substArgs B as ∈ typesOf (host env U) Γ (appN f as) := by
  have result := ((typing_iff ordered formed _ _).mp fn).appN_of_args
    ((questions_iff ordered formed _ _).mp proofs)
  exact ⟨result,(typing_iff ordered formed _ _).mpr result⟩

end Core

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
