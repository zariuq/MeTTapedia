module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UniverseObservation

/-!
# From a finite-shape interpretation to universe visibility

Interpret the context with a valuation. For an application, raise
the argument, its type and the observation of the result to one
finite rank. In the converse direction a single value suffices to
extend the valuation under the binder. Local definitions instead
use substitution of their stored value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open NatShapeLogRel
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)
open TypeGeneration (Visibility)

namespace UniverseObservation

variable {J : Bounds} {ρ : Valuation} {x A B : Expr}

theorem Graph.product (rules : Graph J) (typed : Carries J ρ x A)
    (visible : Observed J ρ (B.inst x)) : Observed J ρ (.forallE A B) := by
  obtain ⟨n,m,read,seen⟩ := visible
  obtain ⟨w,body,arg⟩ := rules.input read
  obtain ⟨⟨j,r⟩,⟨k,d⟩,larger,_,dom,fits⟩ := typed arg
  let L := max n (max j k)
  have hn : n ≤ L := Nat.le_max_left _ _
  have hj : j ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hk : k ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have instanceAt : (r.lift L hj).HasType (d.lift L hk) := (TShape.HasType.def hj hk).mp fits
  have domain := rules.lower (TShape.lift_eqv (x := d) hk).2 dom
  have under := (Valuation.LE.refl ρ).push (TShape.le_trans larger (TShape.lift_eqv (x := r) hj).1)
  have result := rules.lower (TShape.lift_eqv (x := m) hn).2 (rules.raise under body)
  exact ⟨_,_,rules.single domain instanceAt result,Detects.product instanceAt (seen.lift hn)⟩

theorem Graph.body (rules : Graph J) (visible : Observed J ρ (.forallE A B)) :
    ∃ a x, J ρ a A ∧ x.HasType a ∧ Observed J (ρ.push x) B := by
  obtain ⟨n,m,read,seen⟩ := visible
  cases n with
  | zero =>
    obtain rfl := rules.head read
    exact (seen.2 WShape.HasType.bot_sort).elim
  | succ n =>
    rcases rules.next read seen.1 with rfl | ⟨d,f,rfl,_⟩
    · exact (seen.2 WShape.HasType.bot_sort).elim
    obtain ⟨dom,results⟩ := rules.openProduct read
    obtain ⟨x,typed,found⟩ := seen.value
    exact ⟨_,_,dom,TShape.HasType.T_iff.mpr typed,_,_,results x,found⟩

theorem Graph.proof (rules : Graph J) (small : Carries J ρ A (.sort .zero)) :
    ¬ Observed J ρ A := by
  rintro ⟨n,m,read,seen⟩
  obtain ⟨_,_,larger,_,kind,typed⟩ := small read
  have bound := rules.bound kind
  rw [vlevelNonZero_zero] at bound
  exact seen.exclude larger (TShape.HasType.mono_r bound TShape.HasType.sort_type typed)

structure Model (J : Bounds) (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) where
  fits : List LocalDecl → Valuation → Prop
  rules : Graph J
  start : ∀ ⦃Γ⦄, Entered .introduced U P t s Γ → fits Γ Valuation.nil
  bind : ∀ ⦃Γ ρ A a x⦄, fits Γ ρ → J ρ a (stripExpr Γ A) →
    TShape.HasType x a → fits (.cdecl A :: Γ) (ρ.push x)
  define : ∀ ⦃Γ ρ A v⦄, fits Γ ρ →
    Carries J ρ (stripExpr Γ v) (stripExpr Γ A) → fits (.ldecl A v :: Γ) ρ
  sound : ∀ ⦃Γ M N A⦄, Entered .introduced U P t s Γ → Revision.Derives t U s Γ M N A →
    ∀ ⦃ρ⦄, fits Γ ρ →
      (∀ ⦃m⦄, J ρ m (stripExpr Γ M) ↔ J ρ m (stripExpr Γ N)) ∧ Carries J ρ (stripExpr Γ M) (stripExpr Γ A)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {P : Name → Prop}

def Model.visibility (model : Model J t U s P) : Visibility t U s P where
  sees Γ A := ∃ ρ, model.fits Γ ρ ∧ Observed J ρ (stripExpr Γ A)
  sort := by
    intro Γ l ctx
    rw [stripExpr_sort]
    exact ⟨_,model.start ctx,0,WShape.sort (vlevelNonZero l),model.rules.sort _ l,
      WShape.HasType.sort_type,by nofun⟩
  proof := by
    rintro Γ A ctx small ⟨ρ,fit,seen⟩
    have proof := (model.sound ctx small fit).2
    rw [stripExpr_sort] at proof
    exact model.rules.proof proof seen
  along := by
    rintro Γ A B l ctx edge ⟨ρ,fit,n,m,read,seen⟩
    exact ⟨ρ,fit,n,m,(model.sound ctx edge fit).1.mpr read,seen⟩
  apply := by
    rintro Γ A B x ctx arg ⟨ρ,fit,seen⟩
    rw [stripExpr_inst_cdecl Γ A] at seen
    exact ⟨ρ,fit,model.rules.product (model.sound ctx arg fit).2 seen⟩
  bind := by
    rintro Γ A B l ctx dom ⟨ρ,fit,seen⟩
    rw [stripExpr_forallE] at seen
    obtain ⟨a,x,read,typed,body⟩ := model.rules.body seen
    exact ⟨_,model.bind fit read typed,body⟩
  letE := by
    rintro Γ A B v ctx val ⟨ρ,fit,seen⟩
    refine ⟨ρ,model.define fit (model.sound ctx val fit).2,?_⟩
    rwa [stripExpr_inst_ldecl]

end UniverseObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
