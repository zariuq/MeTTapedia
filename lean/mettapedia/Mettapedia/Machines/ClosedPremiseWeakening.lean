module

/-!
# Closed empty-context premise weakening fusion

In a contextual proof graph with explicit weakening from the empty context:
  `∅ ⊢ J  (J closed)  ==>  Γ ⊢ J`
emitting a unary `LT_WEAKEN` / `LE_WEAKEN` wrapper step every time a closed
judgment is used under a local binder telescope creates millions of redundant
proof nodes and duplicate `(Γ, a)` memo entries.

This module proves that fusing closed empty-context weakening directly into
rule premise lookup (`FusedDerives`) is sound and complete with respect to
explicit weakening (`Derives`), and includes a negative control showing that
omitting the closedness guard allows unsound variable capture.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ClosedPremiseWeakening

/-- An abstract contextual rule system whose judgments carry a closedness predicate. -/
structure RuleSystem (Ctx J : Type) where
  empty : Ctx
  closed : J → Prop
  /-- `Rule Γ ps c` says a primitive inference derives `c` in context `Γ` from
      premises `ps` (each at its own required context `Ctx × J`). -/
  Rule : Ctx → List (Ctx × J) → J → Prop

/-- Explicit-weakening derivations: every premise must match its exact required
    context, and `weaken` is an explicit unary step from `empty` to any `Γ`. -/
inductive Derives {Ctx J : Type} (S : RuleSystem Ctx J) : Ctx → J → Prop where
  | rule {Γ : Ctx} {ps : List (Ctx × J)} {c : J} :
      S.Rule Γ ps c →
      (∀ p ∈ ps, Derives S p.1 p.2) →
      Derives S Γ c
  | weaken {Γ : Ctx} {j : J} :
      S.closed j →
      Derives S S.empty j →
      Derives S Γ j

mutual
/-- Fused derivations: a premise `(Δ, j)` is satisfied either by a proof directly
    at `Δ`, or by a closed proof at `S.empty` without emitting a `weaken` node. -/
inductive FusedDerives {Ctx J : Type} (S : RuleSystem Ctx J) : Ctx → J → Prop where
  | rule {Γ : Ctx} {ps : List (Ctx × J)} {c : J} :
      S.Rule Γ ps c →
      (∀ p ∈ ps, FusedPremise S p.1 p.2) →
      FusedDerives S Γ c

inductive FusedPremise {Ctx J : Type} (S : RuleSystem Ctx J) : Ctx → J → Prop where
  | direct {Δ : Ctx} {j : J} : FusedDerives S Δ j → FusedPremise S Δ j
  | closedEmpty {Δ : Ctx} {j : J} : S.closed j → FusedDerives S S.empty j → FusedPremise S Δ j
end

mutual
/-- Soundness: every fused derivation elaborates to a valid explicit-weakening
    derivation of the exact same judgment. -/
theorem fused_sound {Ctx J : Type} {S : RuleSystem Ctx J} {Γ : Ctx} {j : J} :
    FusedDerives S Γ j → Derives S Γ j
  | .rule hr hps => Derives.rule hr (fun p hp => fusedPremise_sound (hps p hp))

theorem fusedPremise_sound {Ctx J : Type} {S : RuleSystem Ctx J} {Δ : Ctx} {j : J} :
    FusedPremise S Δ j → Derives S Δ j
  | .direct h => fused_sound h
  | .closedEmpty hcl h => Derives.weaken hcl (fused_sound h)
end

/-- Soundness of returning a closed empty-context proof directly at any `Γ`. -/
theorem closed_root_satisfies {Ctx J : Type} {S : RuleSystem Ctx J} {Γ : Ctx} {j : J}
    (hcl : S.closed j) (h : FusedDerives S S.empty j) : Derives S Γ j :=
  Derives.weaken hcl (fused_sound h)

/-- Completeness: every explicit-weakening derivation satisfies `FusedPremise`. -/
theorem fused_complete {Ctx J : Type} {S : RuleSystem Ctx J} {Γ : Ctx} {j : J}
    (h : Derives S Γ j) : FusedPremise S Γ j := by
  induction h with
  | rule hr _ ih => exact FusedPremise.direct (FusedDerives.rule hr ih)
  | weaken hcl _ ih =>
    cases ih with
    | direct hf => exact FusedPremise.closedEmpty hcl hf
    | closedEmpty _ hf => exact FusedPremise.closedEmpty hcl hf

/-! ### Controls and counterexample to omitting the closedness guard -/

namespace Controls

/-- A 2-context system where `ctx = false` is empty and `ctx = true` binds `x`.
    Judgment `j = false` is a closed fact; `j = true` is an open fact (`x : A`)
    that holds in `empty` ONLY and fails in `true`. -/
def toySystem : RuleSystem Bool Bool where
  empty := false
  closed j := j = false
  Rule Γ ps c := Γ = false ∧ ps = [] ∧ c = true

/-- Counterexample: if we omit `S.closed`, a non-closed `empty`-context judgment
    (`j = true`) would be accepted at `Γ = true`, even though `Derives toySystem true true`
    is NOT provable! -/
theorem unguarded_open_weakening_unsound :
    Derives toySystem false true ∧ ¬ Derives toySystem true true := by
  refine ⟨Derives.rule ⟨rfl, rfl, rfl⟩ (fun _ h => nomatch h), ?_⟩
  intro h
  cases h with
  | rule hr _ => exact Bool.false_ne_true hr.1.symm
  | weaken hcl _ => exact Bool.false_ne_true hcl.symm

end Controls

end Mettapedia.Machines.ClosedPremiseWeakening
