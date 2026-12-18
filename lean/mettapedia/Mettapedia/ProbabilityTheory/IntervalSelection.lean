module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weighted selection with an unfinished bit prefix

A half-open interval represents possible thresholds. An occurrence
may be selected as soon as the whole interval lies inside its bin.
Finite equal-width slots give exact lower probabilities. The deficit
per occurrence is less than two slots, without endpoint, integrality
or distinct-label assumptions on the weights.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.ProbabilityTheory.IntervalSelection

open Finset Filter Topology

/-- Subtract whole bins until finding the bin containing the left end.
Return no selection if the right end still crosses its upper boundary. -/
def locate : List ℝ → ℝ → ℝ → Option ℕ
  | [], _, _ => none
  | w :: ws, l, h =>
    if w ≤ l then (locate ws (l - w) (h - w)).map Nat.succ
    else if h ≤ w then some 0 else none

def prefixMass (ws : List ℝ) (i : ℕ) := (ws.take i).sum

variable {ws : List ℝ} {i : ℕ} {l h : ℝ}

theorem prefix_nonneg (pos : ∀ w ∈ ws, 0 ≤ w) (i : ℕ) : 0 ≤ prefixMass ws i :=
  List.sum_nonneg fun _ hw => pos _ (List.mem_of_mem_take hw)

theorem prefix_step (hi : i < ws.length) :
    prefixMass ws (i+1) = prefixMass ws i + ws[i] := by
  unfold prefixMass
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.sum_append]
  simp

theorem prefix_le_total (pos : ∀ w ∈ ws, 0 ≤ w) (i : ℕ) :
    prefixMass ws i ≤ ws.sum := by
  have hp : 0 ≤ (ws.drop i).sum := List.sum_nonneg fun _ hw => pos _ (List.mem_of_mem_drop hw)
  unfold prefixMass
  simpa [List.sum_append] using le_add_of_nonneg_right (a := (ws.take i).sum) hp

theorem locate_iff (pos : ∀ w ∈ ws, 0 ≤ w) (start : 0 ≤ l) (width : l < h) :
    locate ws l h = some i ↔ i < ws.length ∧ prefixMass ws i ≤ l ∧ h ≤ prefixMass ws (i+1) := by
  induction ws generalizing i l h with
  | nil => simp [locate]
  | cons w tail ih =>
    have rest : ∀ v ∈ tail, 0 ≤ v := fun v hv => pos v (by simp [hv])
    cases i with
    | zero =>
      by_cases hw : w ≤ l
      · have : ¬ h ≤ w := not_le.mpr (hw.trans_lt width)
        simp [locate, hw, prefixMass, this]
      · simp [locate, hw, start, prefixMass]
    | succ i =>
      have first := prefix_nonneg rest i
      by_cases hw : w ≤ l
      · have step := ih (i := i) rest (sub_nonneg.mpr hw) (sub_lt_sub_right width w)
        simp [locate, hw, step, prefixMass, le_sub_iff_add_le, add_comm w]
      · have : ¬ (w + prefixMass tail i ≤ l) := by linarith
        simp [locate, hw, prefixMass] at this ⊢
        intro _ hle
        exact (this.not_ge hle).elim

theorem stable {l' h' : ℝ} (pos : ∀ w ∈ ws, 0 ≤ w) (start : 0 ≤ l)
    (left : l ≤ l') (hsmall : l' < h') (right : h' ≤ h) (win : locate ws l h = some i) :
    locate ws l' h' = some i := by
  obtain ⟨len, low, high⟩ :=
    (locate_iff pos start ((left.trans_lt hsmall).trans_le right)).mp win
  exact (locate_iff pos (start.trans left) hsmall).mpr ⟨len, low.trans left, right.trans high⟩

/-- Uniform random slot k out of N. With N = 2^n, k records n bits. -/
def winners (ws : List ℝ) (i N : ℕ) : Finset ℕ :=
  (range N).filter fun k =>
    locate ws (k * ws.sum / N) ((k+1 : ℝ) * ws.sum / N) = some i

def cuts (ws : List ℝ) (i N : ℕ) : ℝ := prefixMass ws i * N / ws.sum

variable {N : ℕ}

theorem cuts_nonneg (pos : ∀ w ∈ ws, 0 ≤ w) (i N : ℕ) :
    0 ≤ cuts ws i N := by
  exact div_nonneg (mul_nonneg (prefix_nonneg pos _) (by positivity)) (List.sum_nonneg pos)

theorem cuts_le (pos : ∀ w ∈ ws, 0 ≤ w) (mass : 0 < ws.sum) (i N : ℕ) :
    cuts ws i N ≤ N := by
  rw [cuts, div_le_iff₀ mass, mul_comm (N : ℝ)]
  exact mul_le_mul_of_nonneg_right (prefix_le_total pos _) (by positivity)

theorem exact_winners (pos : ∀ w ∈ ws, 0 ≤ w) (mass : 0 < ws.sum)
    (hi : i < ws.length) (hn : 0 < N) :
    winners ws i N = Ico ⌈cuts ws i N⌉₊ ⌊cuts ws (i+1) N⌋₊ := by
  ext k
  have n : (0 : ℝ) < N := by positivity
  have lower : (0 : ℝ) ≤ k * ws.sum / N := by positivity
  have upper : (k : ℝ) * ws.sum / N < (k+1 : ℝ) * ws.sum / N := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) mass) n
  simp only [winners, mem_filter, mem_range, locate_iff pos lower upper, hi, true_and,
    mem_Ico, Nat.ceil_le, Nat.lt_iff_add_one_le, Nat.le_floor_iff (cuts_nonneg pos _ _)]
  rw [cuts, cuts, div_le_iff₀ mass, le_div_iff₀ n, div_le_iff₀ n, le_div_iff₀ mass]
  push_cast
  constructor
  · exact And.right
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hl, hr⟩
    have hc := (div_le_iff₀ mass).mp (cuts_le pos mass (i+1) N)
    have h := le_of_mul_le_mul_right (hr.trans hc) mass
    exact_mod_cast h

theorem bins_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let n : ℝ := ((Ico ⌈a⌉₊ ⌊b⌋₊).card : ℝ)
    n ≤ b - a ∧ b - a - n < 2 := by
  dsimp only
  rw [Nat.card_Ico]
  have la := Nat.le_ceil a
  have ua := Nat.ceil_lt_add_one ha
  have lb := Nat.floor_le (ha.trans hab)
  have ub := Nat.lt_floor_add_one b
  by_cases h : ⌈a⌉₊ ≤ ⌊b⌋₊
  · rw [Nat.cast_sub h]
    constructor <;> linarith
  · have lt : (⌊b⌋₊ : ℝ) < ⌈a⌉₊ := by exact_mod_cast not_le.mp h
    rw [Nat.sub_eq_zero_of_le (not_le.mp h).le, Nat.cast_zero]
    constructor <;> linarith

def frequency (ws : List ℝ) (i N : ℕ) : ℝ := (winners ws i N).card / (N : ℝ)

/-- The finite observation is a lower probability. The gap vanishes
uniformly in the weights, even when some bins have zero width. -/
theorem deficit (pos : ∀ w ∈ ws, 0 ≤ w) (mass : 0 < ws.sum)
    (hi : i < ws.length) (hn : 0 < N) :
    frequency ws i N ≤ ws[i] / ws.sum ∧
      ws[i] / ws.sum - frequency ws i N < 2 / (N : ℝ) := by
  have n : (0 : ℝ) < N := by positivity
  have hw : 0 ≤ ws[i] := pos _ (List.getElem_mem hi)
  have length : cuts ws (i+1) N - cuts ws i N = ws[i] / ws.sum * N := by
    rw [cuts, cuts, prefix_step hi]
    ring
  have order : cuts ws i N ≤ cuts ws (i+1) N := by
    apply sub_nonneg.mp
    rw [length]
    positivity
  have h := bins_bound (cuts_nonneg pos i N) order
  dsimp only at h
  rw [length] at h
  rw [frequency, exact_winners pos mass hi hn, div_le_iff₀ n, lt_div_iff₀ n,
    sub_mul, div_mul_cancel₀ _ n.ne']
  exact h

theorem limit (pos : ∀ w ∈ ws, 0 ≤ w) (mass : 0 < ws.sum) (hi : i < ws.length) :
    Tendsto (fun n : ℕ => frequency ws i (2 ^ n)) atTop (𝓝 (ws[i] / ws.sum)) := by
  have err : Tendsto (fun n : ℕ => 2 / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) := by
    push_cast
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := ws[i] / ws.sum)).sub err)
    tendsto_const_nhds
  · intro n
    simpa using sub_le_comm.mp (deficit pos mass hi (N := 2 ^ n) (by positivity)).2.le
  · intro n
    exact (deficit pos mass hi (by positivity)).1

theorem pending_thirds : locate [2,1] (3/2) (9/4) = none := by
  norm_num [locate]

theorem repeated_slots :
    locate [1,1] 0 1 = some 0 ∧ locate [1,1] 1 2 = some 1 := by
  norm_num [locate]

theorem skip_zero : locate [0,2,0] 0 2 = some 1 := by
  norm_num [locate]

end Mettapedia.ProbabilityTheory.IntervalSelection
