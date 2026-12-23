module

public import Lean4Lean.Theory.Typing.Telescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanPres

/-!
# Typed telescopes in a closed environment

lean4lean proves weakening and substitution for its typed equality in an environment whose declarations are
typed (`Ordered`). The proofs need only that the terms of the environment are closed. A reader of proof graphs
knows this much, so here are the two lemmas from closedness alone, and what follows from them for a function
of several arguments (`betas`).
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ClosedTelescopes

open Lean4Lean VExpr
open Mettapedia.Logic.TierZero.Adequacy (LeanCore.EnvClosed)

variable {env : VEnv} {U : Nat}

/-- **Weakening** by `n` entries below `k` others. -/
theorem weakN (closed : LeanCore.EnvClosed env) {Γ Γ' : List VExpr} {a b T : VExpr} {n k : Nat}
    (W : Ctx.LiftN n k Γ Γ') (H : env.IsDefEq U Γ a b T) :
    env.IsDefEq U Γ' (a.liftN n k) (b.liftN n k) (T.liftN n k) := by
  induction H generalizing k Γ' with
  | bvar h => exact .bvar (h.weakN W)
  | symm _ ih => exact .symm (ih W)
  | trans _ _ ih1 ih2 => exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 =>
    rw [(closed.constants _ _ h1).instL.liftN_eq (Nat.zero_le _)]
    exact .constDF h1 h2 h3 h4 h5
  | appDF _ _ ih1 ih2 => exact liftN_inst_hi .. ▸ .appDF (ih1 W) (ih2 W)
  | lamDF _ _ ih1 ih2 => exact .lamDF (ih1 W) (ih2 W.succ)
  | forallEDF _ _ ih1 ih2 => exact .forallEDF (ih1 W) (ih2 W.succ)
  | defeqDF _ _ ih1 ih2 => exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ih1 ih2 => exact liftN_inst_hi .. ▸ liftN_instN_hi .. ▸ .beta (ih1 W.succ) (ih2 W)
  | eta _ ih =>
    have := VEnv.IsDefEq.eta (ih W)
    simp [liftN]; rwa [← lift_liftN']
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | extra h1 h2 h3 =>
    have ⟨hl, hr, ht⟩ := closed.defeqs _ h1
    rw [hl.instL.liftN_eq (Nat.zero_le _), hr.instL.liftN_eq (Nat.zero_le _), ht.instL.liftN_eq (Nat.zero_le _)]
    exact .extra h1 h2 h3

/-- The whole context is its outer part with the `k` innermost entries. -/
theorem liftN_drop {Γ : List VExpr} {k : Nat} (fits : k ≤ Γ.length) : Ctx.LiftN k 0 (Γ.drop k) Γ := by
  have := Ctx.LiftN.zero (Γ := Γ.drop k) (Γ.take k) (n := k) (by simpa using fits)
  rwa [List.take_append_drop] at this

/-- What holds at the context without its `k` innermost entries holds at the whole context, with both sides and
the type lifted by `k`. -/
theorem weakened (closed : LeanCore.EnvClosed env) {Γ : List VExpr} {a b T : VExpr} {k : Nat}
    (fits : k ≤ Γ.length) (H : env.IsDefEq U (Γ.drop k) a b T) :
    env.IsDefEq U Γ (a.liftN k) (b.liftN k) (T.liftN k) := weakN closed (liftN_drop fits) H

/-- **Substitution** of a typed term for the variable `k`. -/
theorem instN (closed : LeanCore.EnvClosed env) {Γ₀ Γ₁ Γ : List VExpr} {e₀ A₀ a b T : VExpr} {k : Nat}
    (h₀ : env.HasType U Γ₀ e₀ A₀) (W : Ctx.InstN Γ₀ e₀ A₀ k Γ₁ Γ) (H : env.IsDefEq U Γ₁ a b T) :
    env.IsDefEq U Γ (a.inst e₀ k) (b.inst e₀ k) (T.inst e₀ k) := by
  induction H generalizing Γ k with
  | @bvar _ i ty h =>
    dsimp [inst]
    induction W generalizing i ty with
    | zero =>
      cases h with simp [inst_lift]
      | zero => exact h₀
      | succ h => exact .bvar h
    | succ _ ih =>
      cases h with (simp; rw [Nat.add_comm, ← liftN_instN_lo (hj := Nat.zero_le _)])
      | zero => exact .bvar .zero
      | succ h => exact weakN closed .one (ih h)
  | symm _ ih => exact .symm (ih W)
  | trans _ _ ih1 ih2 => exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 =>
    rw [(closed.constants _ _ h1).instL.instN_eq (Nat.zero_le _)]
    exact .constDF h1 h2 h3 h4 h5
  | appDF _ _ ih1 ih2 => exact inst_inst_hi .. ▸ .appDF (ih1 W) (ih2 W)
  | lamDF _ _ ih1 ih2 => exact .lamDF (ih1 W) (ih2 W.succ)
  | forallEDF _ _ ih1 ih2 => exact .forallEDF (ih1 W) (ih2 W.succ)
  | defeqDF _ _ ih1 ih2 => exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ih1 ih2 => exact inst_inst_hi .. ▸ inst_inst_hi .. ▸ .beta (ih1 W.succ) (ih2 W)
  | eta _ ih =>
    have := VEnv.IsDefEq.eta (ih W)
    rw [lift, liftN_instN_lo (hj := Nat.zero_le _), Nat.add_comm] at this
    simpa [inst]
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | extra h1 h2 h3 =>
    have ⟨hl, hr, ht⟩ := closed.defeqs _ h1
    rw [hl.instL.instN_eq (Nat.zero_le _), hr.instL.instN_eq (Nat.zero_le _), ht.instL.instN_eq (Nat.zero_le _)]
    exact .extra h1 h2 h3

theorem telWF_weakN (closed : LeanCore.EnvClosed env) : ∀ {n k : Nat} {Γ Γ' Δ : List VExpr},
    Ctx.LiftN n k Γ Γ' → env.TelWF U Γ Δ → env.TelWF U Γ' (liftTel n k Δ)
  | _, _, _, _, [], _, _ => trivial
  | _, _, _, _, _ :: _, W, ⟨⟨u, hA⟩, hΔ⟩ => ⟨⟨u, weakN closed W hA⟩, telWF_weakN closed W.succ hΔ⟩

theorem telWF_instN (closed : LeanCore.EnvClosed env) {Γ₀ : List VExpr} {a A : VExpr}
    (ha : env.HasType U Γ₀ a A) : ∀ {k : Nat} {Γ₁ Γ₂ Δ : List VExpr},
    Ctx.InstN Γ₀ a A k Γ₁ Γ₂ → env.TelWF U Γ₁ Δ → env.TelWF U Γ₂ (instTel a k Δ)
  | _, _, _, [], _, _ => trivial
  | _, _, _, _ :: _, W, ⟨⟨u, hB⟩, hΔ⟩ => ⟨⟨u, instN closed ha W hB⟩, telWF_instN closed ha W.succ hΔ⟩

/-- A function over a telescope, applied to arguments, is its body with them put in. -/
theorem appN_lamTel (closed : LeanCore.EnvClosed env) : ∀ {Γ Δ : List VExpr} {b B : VExpr} {as : List VExpr},
    env.TelWF U Γ Δ → env.HasType U (Δ.reverse ++ Γ) b B → env.ArgsWF U Γ as Δ →
    env.IsDefEq U Γ (appN (lamTel Δ b) as) (substArgs b as) (substArgs B as)
  | _, [], _, _, [], _, h, _ => h
  | Γ, A :: Δ, b, B, a :: as, ⟨_, hΔ⟩, h, ⟨ha, has⟩ => by
    have first := VEnv.IsDefEq.beta (hΔ.hasType_lamTel (by simpa using h)) ha
    rw [inst_lamTel, inst_forallTel, Nat.zero_add] at first
    have W := Ctx.InstN.tel (Ctx.InstN.zero (Γ₀ := Γ) (e₀ := a) (A₀ := A)) Δ
    rw [Nat.zero_add] at W
    have body : env.HasType U (Δ.reverse ++ A :: Γ) b B := by simpa using h
    have rest := appN_lamTel closed (telWF_instN closed ha .zero hΔ) (instN closed ha W body) has
    have length : as.length = Δ.length := by simpa using has.length_eq
    show env.IsDefEq U _ (appN (.app _ _) as) (substArgs (b.inst a as.length) as) (substArgs (B.inst a as.length) as)
    rw [length]
    exact (first.appN_congr has).trans rest
  | _, _ :: _, _, _, [], _, _, h | _, [], _, _, _ :: _, _, _, h => h.elim

/-- **A function of several arguments, applied to all of them, is its body with them put in.** The function
is typed in the context without its `k` innermost entries, the arguments in the whole context. -/
theorem betas (closed : LeanCore.EnvClosed env) {Γ As as : List VExpr} {k : Nat} {b T : VExpr}
    (fits : k ≤ Γ.length) (domains : env.TelWF U (Γ.drop k) As)
    (body : env.HasType U (As.reverse ++ Γ.drop k) b T) (args : env.ArgsWF U Γ as (liftTel k 0 As)) :
    env.IsDefEq U Γ (appN ((lamTel As b).liftN k) as) (substArgs (b.liftN k As.length) as)
      (substArgs (T.liftN k As.length) as) := by
  have W := liftN_drop fits
  rw [liftN_lamTel, Nat.zero_add]
  have inner := weakN closed (W.tel As) body
  rw [Nat.zero_add] at inner
  exact appN_lamTel closed (telWF_weakN closed W domains) inner args

end Mettapedia.Validation.Lean.ClosedTelescopes
