module

public import Mettapedia.Languages.Lean.Spec.OpenReduction

/-!
# The conversion algorithm on open terms

The equality is between runs of the actual search. It includes the order
of its alternatives, early proof irrelevance, chain exhaustion and every
return type. In particular no uniqueness of types is assumed.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

open NatLitArith (NatOp)
variable {L : List Equation} {ops : List NatOp} {tail : Task → Res Expr}

theorem Natural.left (h : Natural rec) (w : Embeds ρ Γ Δ) (t : Natural tail)
    (x T y : Expr) :
    transL rec tail Δ (ren ρ x) (ren ρ T) (ren ρ y) =
      (transL rec tail Γ x T y).map (ren ρ) := by
  simp only [transL, t.compare w, mapped_bind, h.convert w, map_after_bind, map_twice]

theorem Natural.right (h : Natural rec) (w : Embeds ρ Γ Δ) (t : Natural tail)
    (x y T : Expr) :
    transR rec tail Δ (ren ρ x) (ren ρ y) (ren ρ T) =
      (transR rec tail Γ x y T).map (ren ρ) := by
  simp only [transR, t.compare w, mapped_bind, h.convert w, map_after_bind, map_twice]

theorem possible_proof (ρ : Nat → Nat) (e : Expr) : mayBeProof (ren ρ e) = mayBeProof e := by
  cases e <;> rfl

theorem different_heads (ρ : Nat → Nat) (x y : Expr) :
    headsDiffer (ren ρ x) (ren ρ y) = headsDiffer x y := by
  unfold headsDiffer
  rw [spine_head, spine_head]
  cases (spine x []).1 <;> cases (spine y []).1 <;> rfl

theorem is_literal (ρ : Nat → Nat) (e : Expr) : literal (ren ρ e) = literal e := by
  cases e <;> rfl

theorem Natural.irrelevance (h : Natural rec) (w : Embeds ρ Γ Δ) (x y : Expr)
    {k k' : Unit → Res Expr} (other : ∀ u, k' u = (k u).map (ren ρ)) :
    irrelOrElse U rec Δ (ren ρ x) (ren ρ y) k' =
      (irrelOrElse U rec Γ x y k).map (ren ρ) := by
  rw [show k' = (fun u => (k u).map (ren ρ)) from funext other]
  simp only [irrelOrElse, possible_proof, map_ite, h.compare w, mapped_choice,
    h.proposition w, h.convert w, mapped_bind, map_after_choice, map_after_bind, map_twice]

theorem Natural.unfolding (h : Natural rec) (w : Embeds ρ Γ Δ) (t : Natural tail)
    (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df) (x y : Expr) :
    unfoldJ ext pg E L ops U safety rec tail Δ (ren ρ x) (ren ρ y) =
      (unfoldJ ext pg E L ops U safety rec tail Γ x y).map (ren ρ) := by
  simp only [unfoldJ, h.headStep w hE allow, mapped_choice, both, h.left w t, h.right w t,
    map_after_choice, map_no]

theorem Natural.whnf (h : Natural rec) (w : Embeds ρ Γ Δ) (t : Natural tail)
    (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df) (T : Expr) :
    whnfStep ext pg E L ops U safety rec tail Δ (ren ρ T) =
      (whnfStep ext pg E L ops U safety rec tail Γ T).map (ren ρ) := by
  have cmp (e : Expr) :
      ((stepJ ext pg E L ops U safety rec Δ true false (ren ρ e)).bindElse
        (fun p => (toSort rec Δ p.2).bind fun _ => tail (.whnfTy Δ p.1))
        (fun _ => .ok (ren ρ e))) =
      Res.map (ren ρ) ((stepJ ext pg E L ops U safety rec Γ true false e).bindElse
        (fun p => (toSort rec Γ p.2).bind fun _ => tail (.whnfTy Γ p.1)) (fun _ => .ok e)) := by
    simp only [h.headStep w hE allow, mapped_choice, both, h.sortOf w, t.head w,
      map_after_choice, map_after_bind, map_ok]
  cases T <;> first | rfl | exact cmp _

theorem Natural.comparison (h : Natural rec) (w : Embeds ρ Γ Δ)
    {k : Bool → Task → Res Expr} (next : ∀ ir, Natural (k ir))
    (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df) (ir : Bool) (x y : Expr) :
    synthStepAt ir ext pg E L ops U safety rec k Δ (ren ρ x) (ren ρ y) =
      (synthStepAt ir ext pg E L ops U safety rec k Γ x y).map (ren ρ) := by
  unfold synthStepAt
  simp only [ren_eqB w.inj, is_literal, map_ite, map_no, h.congruence w hE, h.headStep w hE allow,
    mapped_choice, both, h.left w (next ir), h.right w (next ir), map_after_choice]
  split
  · rfl
  split
  · rfl
  congr 1
  funext u
  congr 1
  funext v
  split
  · apply h.irrelevance w
    intro _
    simp only [different_heads, h.unfolding w (next false) hE allow, h.eta w,
      h.record w hE, map_after_else, map_ite]
  · simp only [different_heads, h.unfolding w (next false) hE allow, h.eta w,
      h.record w hE, map_after_else, map_ite]

theorem Natural.step (h : Natural rec) {k : Bool → Task → Res Expr} (next : ∀ ir, Natural (k ir))
    (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df) (ir : Bool) :
    Natural (stepAt ir ext pg E L ops U safety rec k) where
  compare w x y := h.comparison w next hE allow ir x y
  head w T := h.whnf w (next true) hE allow T

theorem no_depth : Natural (fun _ => .out) where
  compare _ _ _ := rfl
  head _ _ := rfl

theorem Natural.chain (h : Natural rec) (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (n : Nat) (ir : Bool) :
    Natural (runChainAt ext pg E L ops U safety rec n ir) := by
  induction n generalizing ir with
  | zero =>
    rw [runChainAt]
    exact h.step (fun _ => no_depth) hE allow ir
  | succ n ih =>
    rw [runChainAt]
    exact h.step ih hE allow ir

/-- All the answers of the original algorithm, including head reduction
and exhaustion, commute with an injective placement of the local context. -/
theorem natural_run (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df) (fuel : Nat) :
    Natural (run ext pg E L ops U safety fuel) := by
  induction fuel with
  | zero => exact no_depth
  | succ fuel ih =>
    change Natural (runChainAt ext pg E L ops U safety
      (run ext pg E L ops U safety fuel) (chainBudget fuel).succ true)
    exact ih.chain hE allow _ _

theorem check_ren (hE : EnvClosed E eqs) (allow : ∀ df ∈ L, eqs df)
    (w : Embeds ρ Γ Δ) (fuel : Nat) (x y T : Expr) :
    checkRes ext pg E L ops U safety fuel Δ (ren ρ x) (ren ρ y) (ren ρ T) =
      checkRes ext pg E L ops U safety fuel Γ x y T := by
  have h := natural_run (ext := ext) (pg := pg) (ops := ops) (U := U) (safety := safety)
    hE allow fuel
  simp only [checkRes, h.compare w, mapped_bind, h.convert w]

end Mettapedia.Languages.Lean.Spec.OpenTerms
