module

public import Mettapedia.Languages.Lean.Spec.SubstitutionObservations

/-!
# Which slots of a substitution can affect a term?

Slots are numbered from the innermost binder. Two simultaneous substitutions
of equal length give the same *syntax* exactly when they agree where the
expression reads them. A contiguous unused prefix admits a stronger law.
It can be removed entirely, with the remaining indices lowered in one step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Expr

/-- At depth `k`, every loose reference into the two lists has the same image. -/
def AgreeOn (e : Expr) (k : Nat) (σ τ : List Expr) : Prop :=
  ∀ i, e.hasLooseBVar (k + i) = true → σ[i]? = τ[i]?

private theorem agree_pair (f g : Expr) (k j : Nat) (σ τ : List Expr) :
    (∀ i, (f.hasLooseBVar (k + i) || g.hasLooseBVar (j + i)) = true → σ[i]? = τ[i]?) ↔
      f.AgreeOn k σ τ ∧ g.AgreeOn j σ τ := by
  simp only [AgreeOn, Bool.or_eq_true, or_imp, forall_and]

private theorem agree_var (i k : Nat) (σ τ : List Expr) :
    (bvar i).AgreeOn k σ τ ↔ (k ≤ i → σ[i - k]? = τ[i - k]?) := by
  simp only [AgreeOn, hasLooseBVar, beq_iff_eq]
  constructor
  · intro h hi
    exact h (i - k) (by omega)
  · rintro h j rfl
    simpa using h (Nat.le_add_right k j)

/-- This observation is exact for readback. A particular consumer can observe less. -/
theorem substAll_eq_iff {σ τ : List Expr} (len : σ.length = τ.length)
    (e : Expr) (n k : Nat) :
    e.substAll σ n k = e.substAll τ n k ↔ e.AgreeOn k σ τ := by
  induction e generalizing k with
  | bvar i =>
    rw [agree_var, substAll_bvar, substAll_bvar]
    by_cases small : i < k
    · simp [small, Nat.not_le.mpr small]
    simp only [small, ite_false, Nat.le_of_not_lt small, true_implies, len]
    by_cases used : i - k < τ.length
    · rw [List.getElem?_eq_getElem (by omega : i - k < σ.length),
          List.getElem?_eq_getElem used]
      simp only [Option.map_some, Option.getD_some, Option.some.injEq]
      exact (liftN_injective k 0).eq_iff
    · rw [List.getElem?_eq_none (by omega : σ.length ≤ i - k),
          List.getElem?_eq_none (by omega : τ.length ≤ i - k)]
      simp
  | app f a ihf iha =>
    simp only [substAll, app.injEq, ihf, iha]
    exact (agree_pair f a k k σ τ).symm
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [substAll, lam.injEq, forallE.injEq, ihA, ihb]
    rw [← agree_pair]
    simp only [AgreeOn, hasLooseBVar, Nat.add_right_comm k 1]
  | letE A v b ihA ihv ihb =>
    simp only [substAll, letE.injEq, ihA, ihv, ihb, AgreeOn, hasLooseBVar,
      Nat.add_right_comm k 1, Bool.or_eq_true, or_imp, forall_and, and_assoc]
  | proj _ _ s ih => simp only [substAll, proj.injEq, true_and, ih, AgreeOn, hasLooseBVar]
  | sort | lit | const => simp [substAll, AgreeOn, hasLooseBVar]

/-- An empty interval of loose indices, including under local binders. -/
def Skips (e : Expr) (k n : Nat) : Prop :=
  ∀ i, i < n → e.hasLooseBVar (k + i) = false

theorem skips_iff_lift (e : Expr) (k n : Nat) :
    e.Skips k n ↔ ∃ a : Expr, a.liftN n k = e := by
  refine ⟨?_, ?_⟩
  · induction e generalizing k with
    | bvar j =>
      intro h
      by_cases small : j < k
      · exact ⟨bvar j, liftN_bvar_lt small n⟩
      have far : k + n ≤ j := by
        apply Nat.le_of_not_lt
        intro later
        have miss := h (j - k) (by omega)
        rw [show k + (j - k) = j by omega] at miss
        simp [hasLooseBVar] at miss
      refine ⟨bvar (j - n), ?_⟩
      rw [liftN_bvar, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
    | app f a ihf iha =>
      intro h
      obtain ⟨u, rfl⟩ := ihf k fun i hi => (Bool.or_eq_false_iff.mp (h i hi)).1
      obtain ⟨v, rfl⟩ := iha k fun i hi => (Bool.or_eq_false_iff.mp (h i hi)).2
      exact ⟨app u v, rfl⟩
    | lam A b ihA ihb | forallE A b ihA ihb =>
      intro h
      obtain ⟨u, rfl⟩ := ihA k fun i hi => (Bool.or_eq_false_iff.mp (h i hi)).1
      obtain ⟨v, rfl⟩ := ihb (k + 1) fun i hi => by
        rw [Nat.add_right_comm k 1]
        exact (Bool.or_eq_false_iff.mp (h i hi)).2
      first | exact ⟨lam u v, rfl⟩ | exact ⟨forallE u v, rfl⟩
    | letE A v b ihA ihv ihb =>
      intro h
      simp only [Skips, hasLooseBVar, Bool.or_eq_false_iff, forall_and] at h
      obtain ⟨a, rfl⟩ := ihA k h.1.1
      obtain ⟨w, rfl⟩ := ihv k h.1.2
      obtain ⟨t, rfl⟩ := ihb (k + 1) fun i hi => by
        rw [Nat.add_right_comm k 1]
        exact h.2 i hi
      exact ⟨letE a w t, rfl⟩
    | proj c i s ih =>
      intro h
      obtain ⟨u, rfl⟩ := ih k h
      exact ⟨proj c i u, rfl⟩
    | sort u => exact fun _ => ⟨sort u, rfl⟩
    | const c us => exact fun _ => ⟨const c us, rfl⟩
    | lit l => exact fun _ => ⟨lit l, rfl⟩
  · rintro ⟨a, rfl⟩ i hi
    exact hasLooseBVar_liftN_gap a (Nat.le_add_right k i) (by omega)

/-- Readback cancels an inserted frame block even if its images are open. -/
theorem substAll_prepend (e : Expr) (inner outer : List Expr) (n k : Nat) :
    (e.liftN inner.length k).substAll (inner ++ outer) n k = e.substAll outer n k := by
  induction e generalizing k with
  | bvar i =>
    rw [liftN_bvar, substAll_bvar, substAll_bvar]
    split
    · simp
    · rw [ite_eq_right (by omega), List.getElem?_append_right (by omega),
          List.length_append, show i + inner.length - k - inner.length = i - k by omega,
          show i + inner.length - (inner.length + outer.length) = i - outer.length by omega]
  | app _ _ l r | lam _ _ l r | forallE _ _ l r => simp only [liftN, substAll, l, r]
  | letE _ _ _ a v b => simp only [liftN, substAll, a, v, b]
  | proj _ _ _ ih => simp only [liftN, substAll, ih]
  | sort | const | lit => rfl

end Mettapedia.Languages.Lean.Spec.Expr
