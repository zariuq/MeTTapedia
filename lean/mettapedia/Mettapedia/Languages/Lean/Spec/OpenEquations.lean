module

public import Mettapedia.Languages.Lean.Spec.OpenPatterns

/-!
# Typed computation steps and recursor arguments in named contexts
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

variable {L : List Equation}

theorem Natural.equation (h : Natural rec) (w : Embeds ρ Γ Δ)
    (hE : EnvClosed E eqs) (e : Expr) (df : Equation) (ok : eqs df) :
    eqStepAt ext pg E U safety rec Δ (ren ρ e) df =
      (eqStepAt ext pg E U safety rec Γ e df).map (both ρ) := by
  unfold eqStepAt
  rw [equation_match w.inj]
  cases eqMatch df e with
  | none => rfl
  | some p =>
    obtain ⟨ls, args⟩ := p
    have left := closed ρ ((hE.eqn_closed ok).1.instL ls)
    have right := closed ρ ((hE.eqn_closed ok).2.1.instL ls)
    have ty := closed ρ ((hE.eqn_closed ok).2.2.instL ls)
    have lhs := applications ρ (df.lhs.instL ls) args
    have rhs := applications ρ (df.rhs.instL ls) args
    have red := telescope_beta ρ (df.lhs.instL ls) args
    have follow := h.spine w (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) args
    rw [left] at lhs red
    rw [right] at rhs
    rw [left, right, ty] at follow
    simp only [Option.map_some, lhs, red, rhs, h.compare w, h.convert w, follow, h.close w hE,
      map_ite, mapped_bind, map_after_bind, map_twice, map_no, both]

theorem Natural.rewrite (h : Natural rec) (w : Embeds ρ Γ Δ)
    (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df) (e : Expr) :
    eqStep ext pg E L U safety rec Δ (ren ρ e) =
      (eqStep ext pg E L U safety rec Γ e).map (both ρ) := by
  unfold eqStep
  induction L with
  | nil => rfl
  | cons df ds ih =>
    rw [Res.findSome, Res.findSome, h.equation w hE e df (allow df (by simp)),
      ih (fun q mem => allow q (List.mem_cons_of_mem _ mem)), map_after_else]

private theorem same_guard {p q : Prop} [Decidable p] [Decidable q] {f : Expr → Expr}
    {x y : Res Expr} (hit : p ↔ q) (other : x = y.map f) :
    (if p then Res.no else x) = (if q then Res.no else y).map f := by
  by_cases test : q <;> simp [hit, test, other, map_no]

theorem Natural.constructorFor (h : Natural rec) (w : Embeds ρ Γ Δ) (p a : Expr) :
    ctorFor E rec Δ p (ren ρ a) = (ctorFor E rec Γ p a).map (ren ρ) := by
  unfold ctorFor
  rw [spine_head]
  obtain ⟨head, args⟩ := Check.spine p []
  cases head <;> try rfl
  rename_i C us
  simp only
  apply same_guard
  · cases (Check.spine a []).1 <;> rfl
  cases E.lookup C with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    rename_i c u A tn idx np nf unsafeFlag
    simp only
    cases structRec? E tn with
    | none => rfl
    | some r =>
      simp only [map_ite, map_no, h.compare w, mapped_bind, h.head w, map_after_bind]
      congr 1
      apply bind_pointwise
      intro T
      apply bind_pointwise
      intro t
      rw [spine_head]
      obtain ⟨hd, xs⟩ := Check.spine t []
      cases hd <;> try rfl
      simp only [const, List.length_map, expand, map_ite, map_ok, map_no]

theorem Natural.beta (h : Natural rec) (w : Embeds ρ Γ Δ) (f a : Expr) :
    betaJ rec Δ (ren ρ f) (ren ρ a) = (betaJ rec Γ f a).map (both ρ) := by
  cases f <;> try rfl
  rename_i A b
  simp only [lam, betaJ, h.compare (w.binder A), h.compare w, h.convert w, mapped_bind,
    map_after_bind, map_twice, both, ren_inst]

theorem delta_fixed (ρ : Nat → Nat) (hE : EnvClosed E eqs) (c : Name) (ls : List VLevel) :
    Res.ofOption (deltaJ E U safety c ls) =
      (Res.ofOption (deltaJ E U safety c ls)).map (both ρ) := by
  unfold deltaJ
  split
  · next ci hit =>
    split
    · next v val =>
      split
      · simp only [Res.ofOption, map_ok, both, closed ρ ((hE.type_closed hit).instL ls),
          closed ρ ((hE.value_closed hit val).instL ls)]
      · rfl
    · rfl
  · rfl

end Mettapedia.Languages.Lean.Spec.OpenTerms
