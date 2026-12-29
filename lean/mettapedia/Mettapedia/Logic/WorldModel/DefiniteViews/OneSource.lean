module

public import Mettapedia.Logic.WorldModel.DefiniteViews.ReflectedOrder

/-!
# Along one source the price becomes small

The bound `2 ^ q` for question `q` holds for all sources at once, and for every `m` some source makes the
agent pay it for the first `m` questions (`Opponents`).  Along any one source, however, the first answers come
to rest some day, and from then on the later ones have less to do:

* `price_along_one_source`: for every `k` there is a `t` such that answer `q ≥ k` changes at most
  `t + 2 ^ (q - k)` times;
* `sum_prices_small`: so all changes of the first `m` answers together become as small as one likes compared
  with `2 ^ m`.

Nothing here says when the first answers rest.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter

/-- All questions form one group. -/
abbrev Every : ℕ → Prop := fun _ => () = ()

/-- The places of the views with a given beginning form a block. -/
theorem place_block (x : ℕ → Bool) {k m : ℕ} (le : k ≤ m) :
    place Numbering.bool Every x k * 2 ^ (m - k) ≤ place Numbering.bool Every x m ∧
      place Numbering.bool Every x m < (place Numbering.bool Every x k + 1) * 2 ^ (m - k) := by
  induction m, le using Nat.le_induction with
  | base => simp
  | succ m le ih =>
    rw [place_succ_of_mem (B := Every) (k := m) rfl, Nat.succ_sub le, pow_succ]
    have small := reflect_lt (t := place Numbering.bool Every x m) (Numbering.bool.num_lt m (x m))
    have two : Numbering.bool.size m = 2 := rfl
    rw [two] at small ⊢
    generalize reflect 2 (place Numbering.bool Every x m) (Numbering.bool.num m (x m)) = d at small ⊢
    generalize place Numbering.bool Every x m = p at ih ⊢
    generalize place Numbering.bool Every x k = a at ih ⊢
    generalize 2 ^ (m - k) = c at ih ⊢
    obtain ⟨low, high⟩ := ih
    constructor <;> nlinarith

/-- **Once the first `k` answers rest, answer `q` changes at most `2 ^ (q - k)` times more.**  So on one source the
price of question `q` becomes small compared with `2 ^ q`. -/
theorem price_along_one_source {K : ℕ → Set (ℕ → Bool)} (shrinking : Antitone K) (nonempty : ∀ n, (K n).Nonempty)
    (k : ℕ) : ∃ t : ℕ, ∀ q, k ≤ q →
      price (fun n => firstView Numbering.bool Every (K n)) q ≤ ((t + 2 ^ (q - k) : ℕ) : ℕ∞) := by
  have mono (j : ℕ) : Monotone fun n => least Numbering.bool Every (K n) j :=
    fun _ m le => least_mono (shrinking le) (nonempty m) j
  -- the place of the first `k` answers comes to rest
  obtain ⟨a, rests⟩ : ∃ a, ∀ᶠ n in atTop, least Numbering.bool Every (K n) k = a := by
    have finite : price (A := fun _ => ℕ) (fun n _ => least Numbering.bool Every (K n) k) 0 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (ways Numbering.bool Every k))
        (encard_changes_le (mono k) fun n => (least_lt_ways (nonempty n) k).le)
    exact eventually_eq_of_price_ne_top finite
  obtain ⟨t, constant⟩ := eventually_atTop.mp rests
  refine ⟨t, fun q le => ?_⟩
  let c : ℕ := 2 ^ (q - k)
  let g (n : ℕ) : ℕ := passed 2 (least Numbering.bool Every (K n) (q + 1))
  have block (n : ℕ) (late : t ≤ n) : a * c ≤ g n ∧ g n ≤ (a + 1) * c := by
    obtain ⟨x, _, first⟩ := exists_least (N := Numbering.bool) (B := Every) (nonempty n) (q + 1)
    have inside := place_block x (show k ≤ q + 1 by omega)
    rw [first k (by omega), first (q + 1) le_rfl, constant n late, Nat.succ_sub le, pow_succ] at inside
    change a * (c * 2) ≤ _ ∧ _ < (a + 1) * (c * 2) at inside
    simp only [g, passed]
    generalize least Numbering.bool Every (K n) (q + 1) = p at inside
    have low : 2 * (a * c) ≤ p := by linarith [inside.1]
    have high : p < 2 * ((a + 1) * c) := by linarith [inside.2]
    generalize a * c = u at low ⊢
    generalize (a + 1) * c = v at high ⊢
    omega
  have g_mono : Monotone g := fun _ m le => passed_mono (by norm_num) (mono (q + 1) le)
  have few : {n | g (n + 1 + t) - a * c ≠ g (n + t) - a * c}.encard ≤ (c : ℕ) :=
    encard_changes_le (f := fun n => g (n + t) - a * c)
      (fun _ _ le => Nat.sub_le_sub_right (g_mono (Nat.add_le_add_right le t)) _) fun n => by
        have := (block (n + t) (Nat.le_add_left t n)).2
        rw [add_mul, one_mul] at this
        exact tsub_le_iff_left.mpr this
  have covered : {n | firstView Numbering.bool Every (K (n + 1)) q ≠ firstView Numbering.bool Every (K n) q} ⊆
      Iio t ∪ (fun n => n + t) '' {n | g (n + 1 + t) - a * c ≠ g (n + t) - a * c} := by
    intro n changed
    by_cases early : n < t
    · exact Or.inl early
    refine Or.inr ⟨n - t, fun same => changed ?_, by simp only; omega⟩
    have here : n - t + t = n := by omega
    have next : n - t + 1 + t = n + 1 := by omega
    rw [here, next] at same
    have below := (block n (by omega)).1
    have below' := (block (n + 1) (by omega)).1
    exact firstView_eq_of_passed_eq (N := Numbering.bool) (B := Every) (shrinking (Nat.le_succ n)) (nonempty _) rfl
      (show g (n + 1) = g n by omega)
  calc price (fun n => firstView Numbering.bool Every (K n)) q
      ≤ (Iio t).encard + ((fun n => n + t) '' {n | g (n + 1 + t) - a * c ≠ g (n + t) - a * c}).encard :=
        (encard_le_encard covered).trans (encard_union_le _ _)
    _ ≤ t + c := by
        refine add_le_add ?_ ((encard_image_le _ _).trans few)
        rw [show (Iio t : Set ℕ) = ((Finset.range t : Finset ℕ) : Set ℕ) by ext; simp,
          Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    _ = ((t + 2 ^ (q - k) : ℕ) : ℕ∞) := by push_cast; rfl

theorem le_two_pow_half (m : ℕ) : m ≤ 2 ^ (m / 2 + 1) := by
  have := (Nat.lt_two_pow_self (n := m / 2))
  rw [pow_succ]
  omega

theorem add_le_two_pow (k t : ℕ) : 2 ^ k + t ≤ 2 ^ (k + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := Nat.one_le_two_pow (n := k + t)
    rw [← Nat.add_assoc k t 1, pow_succ]
    omega

/-- **All changes of the first `m` answers together become small compared with `2 ^ m`**, along any one source. -/
theorem sum_prices_small {K : ℕ → Set (ℕ → Bool)} (shrinking : Antitone K) (nonempty : ∀ n, (K n).Nonempty) (j : ℕ) :
    ∃ M, ∀ m ≥ M, ((2 ^ j : ℕ) : ℕ∞) *
      ∑ q ∈ Finset.range m, price (fun n => firstView Numbering.bool Every (K n)) q ≤ ((2 ^ m : ℕ) : ℕ∞) := by
  let k : ℕ := j + 2
  obtain ⟨t, cheap⟩ := price_along_one_source shrinking nonempty k
  refine ⟨2 * (t + j + k + 6), fun m large => ?_⟩
  have bound (q : ℕ) : price (fun n => firstView Numbering.bool Every (K n)) q ≤ ((2 ^ k + t + 2 ^ (q - k) : ℕ) : ℕ∞) := by
    by_cases le : k ≤ q
    · exact (cheap q le).trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.le_add_left t (2 ^ k)) _))
    · have general := price_firstView_le (N := Numbering.bool) (B := Every) shrinking nonempty (q := q) rfl
      have number : (Numbering.bool.size q - 1) * ways Numbering.bool Every q = 2 ^ q := by
        simp [ways, Numbering.bool]
      rw [number] at general
      have : 2 ^ q ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
      exact general.trans (Nat.cast_le.mpr (this.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have geometric (m : ℕ) : ∑ q ∈ Finset.range m, 2 ^ (q - k) ≤ k + 2 ^ (m - k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases le : k ≤ m
      · rw [Nat.succ_sub le, pow_succ]
        omega
      · have small : ∑ q ∈ Finset.range m, 2 ^ (q - k) ≤ m := by
          calc ∑ q ∈ Finset.range m, 2 ^ (q - k) = ∑ _q ∈ Finset.range m, 1 := by
                refine Finset.sum_congr rfl fun q member => ?_
                have := Finset.mem_range.mp member
                rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
            _ = m := by simp
            _ ≤ m := le_rfl
        rw [Nat.sub_eq_zero_of_le (by omega : m ≤ k), Nat.sub_eq_zero_of_le (by omega : m + 1 ≤ k)]
        omega
  calc ((2 ^ j : ℕ) : ℕ∞) * ∑ q ∈ Finset.range m, price (fun n => firstView Numbering.bool Every (K n)) q
      ≤ ((2 ^ j : ℕ) : ℕ∞) * ∑ q ∈ Finset.range m, ((2 ^ k + t + 2 ^ (q - k) : ℕ) : ℕ∞) := by
        gcongr with q _
        exact bound q
    _ = ((2 ^ j * ∑ q ∈ Finset.range m, (2 ^ k + t + 2 ^ (q - k)) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((2 ^ m : ℕ) : ℕ∞) := by
        refine Nat.cast_le.mpr ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have linear : 2 ^ j * (m * (2 ^ k + t) + k) ≤ 2 ^ (m - 1) := by
          have one : 2 ^ k + t ≤ 2 ^ (k + t) := add_le_two_pow k t
          have half := le_two_pow_half m
          have more : k ≤ m * 2 ^ (k + t) :=
            (show k ≤ m by omega).trans (Nat.le_mul_of_pos_right m (pow_pos two_pos _))
          calc 2 ^ j * (m * (2 ^ k + t) + k) ≤ 2 ^ j * (m * 2 ^ (k + t) + m * 2 ^ (k + t)) := by gcongr
            _ = 2 ^ (j + (k + t) + 1) * m := by ring
            _ ≤ 2 ^ (j + (k + t) + 1) * 2 ^ (m / 2 + 1) := by gcongr
            _ = 2 ^ (j + (k + t) + 1 + (m / 2 + 1)) := by rw [← pow_add]
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right two_pos (by omega)
        have tail : 2 ^ j * 2 ^ (m - k) ≤ 2 ^ (m - 1) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right two_pos (by omega)
        have whole : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
          rw [← two_mul, ← pow_succ']
          congr 1
          omega
        have := geometric m
        calc 2 ^ j * (m * (2 ^ k + t) + ∑ q ∈ Finset.range m, 2 ^ (q - k))
            ≤ 2 ^ j * (m * (2 ^ k + t) + (k + 2 ^ (m - k))) := by gcongr
          _ = 2 ^ j * (m * (2 ^ k + t) + k) + 2 ^ j * 2 ^ (m - k) := by ring
          _ ≤ 2 ^ m := by omega

end Mettapedia.Logic.WorldModel.DefiniteViews
