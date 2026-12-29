module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingVisibility
public import Mettapedia.Languages.Lean.Spec.NatShapeLogRel

/-!
# Detecting an observable universe in a finite shape

A witness has a sort, and that sort cannot be the proposition
universe. A product witness therefore has a value of its domain
where the codomain again has a witness. Conversely, seeing the
result at a supplied argument gives a one-entry graph witnessing
the product. The graph need only be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open NatShapeLogRel

namespace UniverseObservation

variable {n k : Nat} {m a x : WShape n} {f : WShapeFun n} {u : TShape}

def Detects (m : WShape n) := m.HasType WShape.type ∧ ¬ m.HasType (WShape.sort false)

theorem Detects.lift (seen : Detects m) (le : n ≤ k) : Detects (m.lift k le) := by
  constructor
  · have h := (WShape.HasType.lift_iff le).mpr seen.1
    simpa only [WShape.type,WShape.lift_sort] using h
  · intro h
    apply seen.2
    rw [← WShape.HasType.lift_iff le,WShape.lift_sort]
    exact h

theorem Detects.exclude (seen : Detects m) (le : m.T ≤ u)
    (small : u.HasType (TShape.sort false)) : False := by
  let k := max n u.1
  have hm : n ≤ k := Nat.le_max_left _ _
  have hu : u.1 ≤ k := Nat.le_max_right _ _
  have atK := (TShape.HasType.def hu (Nat.zero_le k)).mp small
  simp only [TShape.sort,WShape.lift_sort] at atK
  have larger := seen.lift hm
  exact larger.2 (WShape.HasType.retype ((TShape.LE.def hm hu).mp le) larger.1 atK)

theorem Detects.product (typed : x.HasType a) (seen : Detects m) :
    Detects (WShape.forallE a (WShapeFun.single x m)) := by
  constructor
  · apply WShape.HasType.forallE_sort.mpr
    refine WShape.HasTypePi.of_forall (WShape.HasDom.single typed) ?_
    intro z _
    by_cases h : x ≤ z
    · rw [WShapeFun.app_single_ge h]
      exact seen.1
    · rw [WShapeFun.app_single_not_ge h]
      exact WShape.HasType.bot_sort
  · intro small
    have low := WShape.HasType.app_pi (WShape.HasType.forallE_sort.mp small) x
    rw [WShapeFun.app_single_ge (WShape.le_refl _)] at low
    exact seen.2 low

theorem Detects.value (seen : Detects (WShape.forallE a f)) :
    ∃ x : WShape n, x.HasType a ∧ Detects (f.app x) := by
  have formed := WShape.HasType.forallE_sort.mp seen.1
  by_contra none
  apply seen.2
  exact WShape.HasType.forallE_sort.mpr (WShape.HasTypePi.of_forall formed.1 fun y typed =>
    Classical.byContradiction fun denied => none ⟨y,typed,WShape.HasType.app_pi formed y,denied⟩)

abbrev Bounds := Valuation → TShape → Expr → Prop

structure Graph (J : Bounds) : Prop where
  lower : ∀ ⦃ρ m n x⦄, m ≤ n → J ρ n x → J ρ m x
  raise : ∀ ⦃ρ σ m x⦄, Valuation.LE ρ σ → J ρ m x → J σ m x
  sort : ∀ ρ l, J ρ (TShape.sort (vlevelNonZero l)) (.sort l)
  bound : ∀ ⦃ρ m l⦄, J ρ m (.sort l) → m ≤ TShape.sort (vlevelNonZero l)
  input : ∀ ⦃ρ m B v⦄, J ρ m (B.inst v) → ∃ x, J (ρ.push x) m B ∧ J ρ x v
  single : ∀ ⦃ρ n⦄ ⦃a x m : WShape n⦄ ⦃A B⦄,
    J ρ a.T A → x.HasType a → J (ρ.push x.T) m.T B →
      J ρ (WShape.forallE a (WShapeFun.single x m)).T (.forallE A B)
  head : ∀ ⦃ρ A B⦄ ⦃m : WShape 0⦄, J ρ m.T (.forallE A B) → m = WShape.bot
  next : ∀ ⦃ρ A B n⦄ ⦃m : WShape (n+1)⦄, J ρ m.T (.forallE A B) → m.HasType WShape.type →
    m = WShape.bot ∨ ∃ d f, m = WShape.forallE d f ∧ WShape.HasTypePi f d true
  openProduct : ∀ ⦃ρ n⦄ ⦃a : WShape n⦄ ⦃f : WShapeFun n⦄ ⦃A B⦄,
    J ρ (WShape.forallE a f).T (.forallE A B) →
      J ρ a.T A ∧ ∀ x : WShape n, J (ρ.push x.T) (f.app x).T B

def Observed (J : Bounds) (ρ : Valuation) (A : Expr) :=
  ∃ n, ∃ m : WShape n, J ρ m.T A ∧ Detects m

def Carries (J : Bounds) (ρ : Valuation) (v A : Expr) :=
  ∀ ⦃m⦄, J ρ m v → ∃ x a, m ≤ x ∧ J ρ x v ∧ J ρ a A ∧ x.HasType a

end UniverseObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
