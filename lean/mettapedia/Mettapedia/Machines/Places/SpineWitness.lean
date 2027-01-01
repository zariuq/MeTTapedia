module

public import Mettapedia.Machines.Places.SpineDependencies

/-!
# When the type of a later argument pays for an earlier check

For a fixed application spine, changing a recent caller slot can change
the required domain exactly when one of the constructor's live operands
uses that slot. This criterion concerns literal syntax. The separate
transport rule also permits a conversion of the resulting domain.

A type returned by inference can itself contain a previously checked
application. Its argument typings are reusable. Reduction of the caller's
unchecked argument would lose the very typing one is trying to recover.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.OpenTerms
open Mettapedia.Machines.Places.SpineCongruence

variable {n m : Nat} {s : Signature n} {shape : Signature m}
    {x : Row n} {parts : Row m} {i j : Fin n} {k : Fin m}

/-- Substitution in the written operands, followed by opening the
domain at k. An operator with a closed signature needs no outer row. -/
def operandDomain (shape : Signature m) (parts : Row m) (k : Fin m) (σ : Subst) :=
  esubst (fun q => esubst σ (parts.atPrefix k.val q)) (shape.entry k)

/-- The domain depends only on the prefix precisely under the syntactic
test used by `occurrence`. The bound on slots says that the constructor's
signature is closed up to its preceding arguments. No restriction is
placed on operands whose slots are absent from this domain. -/
theorem earlier_iff {d : Nat} (scope : ∀ q ∈ slots (shape.entry k), q < k.val) :
    Earlier shape parts k d ↔
      ∀ σ τ : Subst, (∀ a, d ≤ a → σ a = τ a) →
        operandDomain shape parts k σ = operandDomain shape parts k τ := by
  constructor
  · intro h σ τ eq
    apply (read_iff ..).mpr
    intro q live
    have skip := (h q ((member ..).mpr live)).2
    apply (read_iff ..).mpr
    intro a used
    apply eq
    by_contra lf
    have gap := skip a (Nat.lt_of_not_ge lf)
    simp only [Nat.zero_add,used] at gap
    cases gap
  · intro stable q live
    refine ⟨scope q live,?_⟩
    intro a lt
    rw [Nat.zero_add]
    cases used : (parts.atPrefix k.val q).hasLooseBVar a with
    | false => rfl
    | true =>
      let σ : Subst := fun _ => .bvar 0
      let τ : Subst := fun b => .bvar (if a = b then 1 else 0)
      have same := stable σ τ (fun b hb => by
        have ne : a ≠ b := by omega
        simp [σ,τ,ne])
      have hit := (read_iff ..).mp same q ((member ..).mp live)
      have diff := (read_iff ..).mp hit a used
      simp [σ,τ] at diff

theorem application_domain (x : Row n) {F : Expr}
    (syntaxAt : s.entry j = F.appN parts.args) :
    s.opened x j = (esubst (x.atPrefix j.val) F).appN (x.expand j parts).args := by
  rw [opened_value, syntaxAt, Expr.appN_hom (esubst (x.atPrefix j.val)) (fun _ _ => rfl)]
  rfl

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {u : VLevel}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "Source" => Origin ext pg E eqs U safety Γ
local notation "Find" => infer ext E U safety

/-- Two obligations are discharged together. The inference of the
later argument selects the actual type. The independent formation of
that type exposes the earlier argument. No judgment about the earlier
argument and no typing of the assembled call is a premise. -/
theorem inferred_occurrence {F T : Expr} {argDepth depth : Nat} {v : VLevel}
    (before : i < j)
    (syntaxAt : s.entry j = F.appN parts.args)
    (position : parts.atArg k = .bvar (j.val - 1 - i.val))
    (deps : Earlier shape parts k (j.val - i.val))
    (declared : J ((s.before i.val).map .cdecl ++ Γ)
      (esubst (parts.priorTerms k (j.val - i.val)) (shape.entry k))
      (s.entry i) (.sort u))
    (argument : Find argDepth Γ (x.atArg j) = some T)
    (aligned : T = s.opened x j)
    (head : Find (depth - m) Γ (esubst (x.atPrefix j.val) F) = some shape.full)
    (formation : Find depth Γ T = some (.sort v)) :
    Source s x i ∧ Source s x j := by
  subst T
  rw [application_domain x syntaxAt] at formation
  obtain ⟨A,fn,spine⟩ := from_inference pg eqs formation
  rw [(x.expand j parts).size,head] at fn
  cases fn
  exact ⟨occurrence (inner := x.expand j parts) before position deps declared spine rfl (.refl _),
    .ordinary (infer_sound argument) (.refl _)⟩

end Mettapedia.Machines.Places.SpineDomains
