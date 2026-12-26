module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# How many alternatives must a two-goal appraisal keep?

Compare already feasible actions. Each has two expected benefits in
common units. A decision maker can change the relative weight after
seeing the forecasts. This is a linear preference model.

Certifying a *given* choice throughout a weight interval takes only
two endpoint tests per rival, even with bounded independent errors.
Preserving a *menu* for a later choice is different. Even with two
goals there is no universal finite shortlist that works exactly.
On an explicit family the cost of pruning is the squared covering
radius, giving an exact tradeoff between resolution and menu size.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.SparseAppraisal

variable {A : Type}

def value (v : A → ℚ × ℚ) (w : ℚ) (a : A) : ℚ :=
  w * (v a).1 + (1 - w) * (v a).2

/-- Errors bound the scalar forecast at the weight in use. The bounds
allow independent adverse errors for distinct alternatives. -/
def Reliable (v : A → ℚ × ℚ) (radius : A → ℚ) (l h ε : ℚ) (a : A) : Prop :=
  ∀ w, l ≤ w → w ≤ h → ∀ err : A → ℚ, (∀ i, -radius i ≤ err i ∧ err i ≤ radius i) →
    ∀ b, value v w b + err b ≤ value v w a + err a + ε

/-- An exact robust certificate. Testing a choice against itself must
not charge two error radii. All rivals, including omitted ones, matter. -/
theorem reliable_iff (v : A → ℚ × ℚ) (r : A → ℚ) (hr : ∀ i, 0 ≤ r i)
    {l h ε : ℚ} (lh : l ≤ h) (he : 0 ≤ ε) (a : A) :
    Reliable v r l h ε a ↔
      ∀ b, b ≠ a → ∀ w, w = l ∨ w = h →
        value v w b + r b ≤ value v w a - r a + ε := by
  classical
  constructor
  · intro ok b diff w ends
    let e : A → ℚ := fun i => if i = a then -r i else r i
    have budget : ∀ i, -r i ≤ e i ∧ e i ≤ r i := by
      intro i
      unfold e
      split <;> constructor <;> linarith [hr i]
    have hw : l ≤ w ∧ w ≤ h := by rcases ends with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    simpa [e, diff, sub_eq_add_neg] using ok w hw.1 hw.2 e budget b
  · intro tests w lw wh err budget b
    by_cases same : b = a
    · subst b
      linarith
    have left := tests b same l (.inl rfl)
    have right := tests b same h (.inr rfl)
    have bound : value v w b + r b ≤ value v w a - r a + ε := by
      unfold value at left right ⊢
      by_cases up : (v b).1 - (v b).2 ≥ (v a).1 - (v a).2
      · linarith only [right, mul_nonneg (sub_nonneg.mpr wh) (sub_nonneg.mpr up)]
      · linarith only [left, mul_nonneg (sub_nonneg.mpr lw) (sub_nonneg.mpr (le_of_not_ge up))]
    linarith only [bound, (budget a).1, (budget b).2]

/-- At each weight the retained menu can match any original offer to
within ε. The retained choice may depend on the weight. -/
def Covers (v : A → ℚ × ℚ) (keep : A → Prop) (ε : ℚ) : Prop :=
  ∀ w : ℚ, 0 ≤ w → w ≤ 1 → ∀ b, ∃ a, keep a ∧ value v w b ≤ value v w a + ε

abbrev UnitWeight := {w : ℚ // 0 ≤ w ∧ w ≤ 1}

/-- Both coordinates belong to [0,1]. Each offer specializes in
a different balance between the two benefits. -/
def tradeoff (a : UnitWeight) : ℚ × ℚ :=
  (1 - (1 - a.val)^2, 1 - a.val^2)

theorem loss (w a : UnitWeight) :
    value tradeoff w.val w - value tradeoff w.val a = (w.val - a.val)^2 := by
  unfold value tradeoff
  ring

theorem covers_iff (keep : UnitWeight → Prop) (ε : ℚ) :
    Covers tradeoff keep ε ↔
      ∀ w : UnitWeight, ∃ a, keep a ∧ (w.val - a.val)^2 ≤ ε := by
  constructor
  · intro menu w
    obtain ⟨a, ha, good⟩ := menu w.val w.property.1 w.property.2 w
    exact ⟨a, ha, by linarith only [loss w a, good]⟩
  · intro net x lo hi b
    let w : UnitWeight := ⟨x, lo, hi⟩
    obtain ⟨a, ha, close⟩ := net w
    refine ⟨a, ha, ?_⟩
    change value tradeoff w.val b ≤ value tradeoff w.val a + ε
    linarith only [loss w a, loss w b, close, sq_nonneg (w.val - b.val)]

/-- Already on any finite subfamily with distinct parameters, every
offer must be kept for exact reuse across arbitrary future weights. -/
theorem no_pruning (param : A → UnitWeight) (distinct : Function.Injective param)
    (keep : A → Prop) (menu : Covers (tradeoff ∘ param) keep 0) : ∀ b, keep b := by
  intro b
  obtain ⟨a, ha, good⟩ := menu (param b).val (param b).property.1 (param b).property.2 b
  change value tradeoff (param b).val (param b) ≤ value tradeoff (param b).val (param a) + 0 at good
  have zero : ((param b).val - (param a).val)^2 = 0 := by
    linarith only [loss (param b) (param a), good, sq_nonneg ((param b).val - (param a).val)]
  have eq : b = a := distinct (Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp zero)))
  exact eq.symm ▸ ha

end Mettapedia.CognitiveArchitecture.SparseAppraisal
