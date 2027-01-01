module

public import Mettapedia.Languages.Lean.Spec.LocalReplacement
public import Mettapedia.Languages.Lean.Spec.OpenReuse
public import Mettapedia.Languages.Lean.Spec.ClosureAdmission

/-!
# Names issued from normalized declaration types

The variables of a comparison can be named in a context in which
each domain and definition has been replaced by an equal value.
The transport goes in both directions for judgments at every depth.
Only a positive verdict is transported from an algorithm run in the
normalized context to the original question.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ValueContexts

open Lean4Lean OpenTerms Closures NatWeakHead
open NatLitArith (NatOp)

inductive Related (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) : List LocalDecl → List LocalDecl → Prop where
  | same (Γ) : Related pg E eqs U safety Γ Γ
  | var {Γ Δ A B u} : Related pg E eqs U safety Γ Δ →
      TypedDefEq true pg E eqs U safety Δ A B (.sort u) →
      Related pg E eqs U safety (.cdecl A :: Γ) (.cdecl B :: Δ)
  | letE {Γ Δ A B x y u} : Related pg E eqs U safety Γ Δ →
      TypedDefEq true pg E eqs U safety Δ A B (.sort u) →
      TypedDefEq true pg E eqs U safety Δ x y A →
      Related pg E eqs U safety (.ldecl A x :: Γ) (.ldecl B y :: Δ)

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ Δ Ξ : List LocalDecl}
    {x y T : Expr} (closed : EnvClosed E eqs)

local notation "J" => TypedDefEq true pg E eqs U safety

theorem Related.length (change : Related pg E eqs U safety Γ Δ) : Γ.length = Δ.length := by
  induction change <;> simp_all

include closed in
theorem Related.prefix_iff (change : Related pg E eqs U safety Γ Δ)
    (front : List LocalDecl) (x y T : Expr) :
    J (front ++ Γ) x y T ↔ J (front ++ Δ) x y T := by
  induction change generalizing front with
  | same => exact Iff.rfl
  | @var Γ Δ A B u _ types ih =>
    have prior := ih (front ++ [.cdecl A])
    simp only [List.append_assoc,List.singleton_append] at prior
    exact prior.trans (LocalReplacement.domains closed types front x y T)
  | @letE Γ Δ A B a b u _ types values ih =>
    have prior := ih (front ++ [.ldecl A a])
    simp only [List.append_assoc,List.singleton_append] at prior
    exact prior.trans (LocalReplacement.definitions closed types values front x y T)

include closed in
theorem Related.iff (change : Related pg E eqs U safety Γ Δ) :
    J Γ x y T ↔ J Δ x y T := change.prefix_iff closed [] x y T

include closed in
theorem Related.supplies (change : Related pg E eqs U safety Γ Δ) :
    Supplies true pg E eqs U safety Γ Δ Subst.id := by
  apply necessary_values closed
  · intro i
    rw [change.length]
    rfl
  · intro a b T h
    simpa only [esubst_id] using (change.iff closed).mp h

include closed in
theorem Related.inverse (change : Related pg E eqs U safety Γ Δ) :
    Supplies true pg E eqs U safety Δ Γ Subst.id := by
  apply necessary_values closed
  · intro i
    rw [change.length]
    rfl
  · intro a b T h
    simpa only [esubst_id] using (change.iff closed).mpr h

/- A recalled answer in the normalized context can be consumed
in the original context even when its actual declaration texts differ. -/
variable {reg : Registry} {ρ τ : Nat → Nat} {rules : List Equation} {ops : List NatOp}

include closed in
theorem restore (change : Related pg E eqs U safety Γ Δ)
    (sourceNames : Assigned reg Ξ ρ) (targetNames : Assigned reg Δ τ)
    (allowed : ∀ df ∈ rules, eqs df)
    (arith : ∀ op ∈ ops, op.Family true pg E eqs U safety)
    {x' y' : Expr} (left : ren ρ x' = ren τ x) (right : ren ρ y' = ren τ y)
    {fuel : Nat} {result : Expr}
    (saved : Check.run true pg E rules ops U safety fuel (.synth Ξ x' y') = .ok result) :
    ∃ B, ren τ B = ren ρ result ∧ J Γ x y B := by
  have move := compare_named (fuel := fuel) (ext := true) (pg := pg)
    (ops := ops) (U := U) (safety := safety) closed allowed sourceNames targetNames left right
  rw [saved,map_ok] at move
  obtain ⟨B,h,eq⟩ := Check.Res.map_eq_ok move.symm
  have typed : J Δ x y B := Check.run_sound allowed arith _ _ _ h
  exact ⟨B,eq,(change.iff closed).mpr typed⟩

include closed in
theorem expected (change : Related pg E eqs U safety Γ Δ)
    (sourceNames : Assigned reg Ξ ρ) (targetNames : Assigned reg Δ τ)
    (allowed : ∀ df ∈ rules, eqs df)
    (arith : ∀ op ∈ ops, op.Family true pg E eqs U safety)
    {x' y' A : Expr} (left : ren ρ x' = ren τ x) (right : ren ρ y' = ren τ y)
    (endpoint : ren ρ A = ren τ T) {fuel : Nat}
    (saved : Check.check true pg E rules ops U safety fuel Ξ x' y' A) : J Γ x y T := by
  have move := at_type (fuel := fuel) (ext := true) (pg := pg)
    (ops := ops) (U := U) (safety := safety) closed allowed sourceNames targetNames left right endpoint
  rw [Check.check,move] at saved
  exact (change.iff closed).mpr (Check.check_sound allowed arith saved)

end Mettapedia.Languages.Lean.Spec.ValueContexts
