module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms

/-!
# Variables of magma terms

Bounds on the variables of a term (`varsLt`, `maxVar`, `varsIn`) and shifting all variables by a
number (`shift`). The value of a term depends only on the values of its variables
(`eval_congr_varsLt`, `eval_congr_varsIn`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Variables

/-! ## Variable bounds and shifting on `MagmaTerm` -/

/-- Every variable occurring in `t` is strictly below `m`. -/
def varsLt (m : ℕ) : MagmaTerm → Prop
  | .var n => n < m
  | .ap a b => varsLt m a ∧ varsLt m b

/-- Strict upper bound on all variable indices in `t`. -/
def maxVar : MagmaTerm → ℕ
  | .var n => n + 1
  | .ap a b => max (maxVar a) (maxVar b)

/-- Shift all variable indices upward by `k`. -/
def shift (k : ℕ) : MagmaTerm → MagmaTerm
  | .var n => .var (n + k)
  | .ap a b => .ap (shift k a) (shift k b)

/-- Every variable occurring in `t` lies in `[lo, hi)`. -/
def varsIn (lo hi : ℕ) : MagmaTerm → Prop
  | .var n => lo ≤ n ∧ n < hi
  | .ap a b => varsIn lo hi a ∧ varsIn lo hi b

theorem varsLt_mono {m m' : ℕ} (h : m ≤ m') : ∀ t : MagmaTerm, varsLt m t → varsLt m' t
  | .var _, ht => Nat.lt_of_lt_of_le ht h
  | .ap a b, ⟨ha, hb⟩ => ⟨varsLt_mono h a ha, varsLt_mono h b hb⟩

theorem varsLt_maxVar : ∀ t : MagmaTerm, varsLt (maxVar t) t
  | .var n => Nat.lt_succ_self n
  | .ap a b =>
      ⟨varsLt_mono (Nat.le_max_left (maxVar a) (maxVar b)) a (varsLt_maxVar a),
       varsLt_mono (Nat.le_max_right (maxVar a) (maxVar b)) b (varsLt_maxVar b)⟩

theorem eval_shift {M : Type} (op : M → M → M) (γ : ℕ → M) (k : ℕ) :
    ∀ t : MagmaTerm, (shift k t).eval op γ = t.eval op (fun n => γ (n + k))
  | .var _ => rfl
  | .ap a b => by simp only [shift, MagmaTerm.eval, eval_shift op γ k a, eval_shift op γ k b]

theorem eval_congr_varsLt {M : Type} (op : M → M → M) {γ δ : ℕ → M} {m : ℕ} :
    ∀ t : MagmaTerm, varsLt m t → (∀ n < m, γ n = δ n) → t.eval op γ = t.eval op δ
  | .var n, hn, h => h n hn
  | .ap a b, ⟨ha, hb⟩, h => by
      simp only [MagmaTerm.eval, eval_congr_varsLt op a ha h, eval_congr_varsLt op b hb h]

theorem varsIn_mono {lo lo' hi hi' : ℕ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ∀ t : MagmaTerm, varsIn lo hi t → varsIn lo' hi' t
  | .var _, ⟨h1, h2⟩ => ⟨le_trans hlo h1, lt_of_lt_of_le h2 hhi⟩
  | .ap a b, ⟨ha, hb⟩ => ⟨varsIn_mono hlo hhi a ha, varsIn_mono hlo hhi b hb⟩

theorem varsIn_shift {m : ℕ} (k : ℕ) :
    ∀ t : MagmaTerm, varsLt m t → varsIn k (k + m) (shift k t)
  | .var n, hn => ⟨Nat.le_add_left k n, by simp only [varsLt] at hn; omega⟩
  | .ap a b, ⟨ha, hb⟩ => ⟨varsIn_shift k a ha, varsIn_shift k b hb⟩

theorem eval_congr_varsIn {M : Type} (op : M → M → M) {γ δ : ℕ → M} {lo hi : ℕ} :
    ∀ t : MagmaTerm, varsIn lo hi t → (∀ n, lo ≤ n → n < hi → γ n = δ n) →
      t.eval op γ = t.eval op δ
  | .var n, ⟨h1, h2⟩, h => h n h1 h2
  | .ap a b, ⟨ha, hb⟩, h => by
      simp only [MagmaTerm.eval, eval_congr_varsIn op a ha h, eval_congr_varsIn op b hb h]

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Variables
