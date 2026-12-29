module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# Following a number within bounds

Somebody has to say a number below `N`, and may be wrong by `ε`.  How much has to be kept?

* **One number, once** (`least_states_once`): `N / (2ε + 1)` states, rounded up.  Numbers that are no further apart than `2ε`
  can share a state, and the answer is the middle.
* **A number that is edited** (`least_states_followed`): `N - 2ε` states, exactly.  Every edit says how much is added or
  taken away, and the memory has to follow without looking at the number again.  Then the error saves only `2ε` states
  of all `N`, however the memory is built.

The reason is that edits repeat.  If two numbers share a state after different numbers of steps, then the same steps, taken
again and again, bring the state back while the number moves on, up to the other end.  So a memory that rounds has to
say how the rounding was, and that is as much as to know the number.  For a thousand numbers and an error of ten, `48`
states are enough for a number that rests, and `980` are needed for one that moves.

If an edit is itself known within bounds only, then bounds add up (`bounds_add`), and nothing better can be said.  So the
number has to be looked up again after some edits, and a threshold can be decided without that as long as it lies outside
of the bounds (`guardedAction_straddle_acquires`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RevisableMemory

/-- `a` says the number `x` up to an error of `ε`. -/
def Within (ε x a : ℕ) : Prop := x ≤ a + ε ∧ a ≤ x + ε

/-! ## One number, once -/

/-- **The least memory for one of `N` numbers with an error of `ε`.** -/
theorem least_states_once (N ε : ℕ) :
    IsLeast {M | ∃ (keep : Fin N → Fin M) (answer : Fin M → ℕ), ∀ x : Fin N, Within ε x (answer (keep x))} ((N + 2 * ε) / (2 * ε + 1)) := by
  constructor
  · refine ⟨fun x => ⟨x / (2 * ε + 1), ?_⟩, fun m => m * (2 * ε + 1) + ε, fun x => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have := Nat.lt_div_mul_add (a := N + 2 * ε) (b := 2 * ε + 1) (by omega)
      have := x.isLt
      omega
    · have split := Nat.div_add_mod (x : ℕ) (2 * ε + 1)
      have small := Nat.mod_lt (x : ℕ) (show 0 < 2 * ε + 1 by omega)
      rw [mul_comm] at split
      change (x : ℕ) ≤ x / (2 * ε + 1) * (2 * ε + 1) + ε + ε ∧ x / (2 * ε + 1) * (2 * ε + 1) + ε ≤ x + ε
      omega
  · rintro M ⟨keep, answer, right⟩
    -- each state is used for at most `2ε + 1` numbers
    have few (m : Fin M) : (Finset.univ.filter fun x => keep x = m).card ≤ 2 * ε + 1 := by
      have : (Finset.univ.filter fun x => keep x = m).map Fin.valEmbedding ⊆ Finset.Icc (answer m - ε) (answer m + ε) := by
        intro y inside
        obtain ⟨x, same, rfl⟩ := Finset.mem_map.mp inside
        have own := right x
        rw [(Finset.mem_filter.mp same).2] at own
        exact Finset.mem_Icc.mpr ⟨by have := own.2; simp only [Fin.valEmbedding_apply]; omega, own.1⟩
      have := Finset.card_le_card this
      rw [Finset.card_map, Nat.card_Icc] at this
      omega
    have all : N ≤ M * (2 * ε + 1) := by
      have := Finset.card_eq_sum_card_fiberwise (f := keep) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [this]
      exact (Finset.sum_le_card_nsmul _ _ _ fun m _ => few m).trans (by simp)
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
    have : M.succ * (2 * ε + 1) = M * (2 * ε + 1) + (2 * ε + 1) := Nat.succ_mul ..
    omega

/-! ## A number that is edited -/

/-- A memory with `M` states that is told how much is added to the number, and never sees the number again. -/
structure Follower (N M : ℕ) where
  start : Fin N → Fin M
  edit : Fin M → ℤ → Fin M
  answer : Fin M → ℕ

/-- After some edits, none of which has led out of the numbers below `N`, the number is `x` and the memory is in state `m`. -/
inductive Follower.At {N M : ℕ} (f : Follower N M) : ℕ → Fin M → Prop
  | start (x : Fin N) : f.At x (f.start x)
  | edit {x y : ℕ} {m : Fin M} (d : ℤ) : f.At x m → (y : ℤ) = x + d → y < N → f.At y (f.edit m d)

/-- The answer is right up to `ε`, at any time. -/
def Follower.Right {N M : ℕ} (f : Follower N M) (ε : ℕ) : Prop := ∀ x m, f.At x m → Within ε x (f.answer m)

/-- **The least memory that follows one of `N` numbers with an error of `ε` through any edits.**  Rounding saves `2ε` states and
no more. -/
theorem least_states_followed {N ε : ℕ} (enough : 2 * ε < N) : IsLeast {M | ∃ f : Follower N M, f.Right ε} (N - 2 * ε) := by
  constructor
  · -- the state is the answer, which is kept away from both ends
    let clamp (z : ℤ) : Fin (N - 2 * ε) := ⟨(min (max z ε) (N - 1 - ε)).toNat - ε, by omega⟩
    refine ⟨⟨fun x => clamp x, fun m d => clamp (m + ε + d), fun m => m + ε⟩, fun x m at_ => ?_⟩
    have inv : x < N ∧ Within ε x (m + ε) := by
      induction at_ with
      | start x =>
        have := x.isLt
        refine ⟨this, ?_⟩
        simp only [Within, clamp]
        omega
      | @edit x y m d _ next less ih =>
        refine ⟨less, ?_⟩
        simp only [Within, clamp] at ih ⊢
        omega
    exact inv.2
  · rintro M ⟨f, right⟩
    by_contra less
    rw [not_le] at less
    -- start at 0 and add one again and again
    let state (n : ℕ) : Fin M := (fun m => f.edit m 1)^[n] (f.start ⟨0, by omega⟩)
    have reached (n : ℕ) (small : n < N) : f.At n (state n) := by
      induction n with
      | zero => exact .start ⟨0, by omega⟩
      | succ n ih =>
        simp only [state, Function.iterate_succ_apply']
        exact .edit 1 (ih (by omega)) (by push_cast; rfl) small
    -- two of the first `N - 2ε` numbers share a state
    obtain ⟨i, j, differ, same⟩ : ∃ i j : Fin (N - 2 * ε), i ≠ j ∧ state i = state j := by
      by_contra none
      push Not at none
      have := Fintype.card_le_of_injective (fun i : Fin (N - 2 * ε) => state i) fun i j same => by_contra fun differ => none i j differ same
      simp only [Fintype.card_fin] at this
      omega
    wlog order : (i : ℕ) < j generalizing i j
    · exact this j i differ.symm same.symm (by have := Fin.val_ne_of_ne differ; omega)
    -- so the state comes back while the number goes on
    have again (k n : ℕ) (small : i + k * (j - i) + n < N) : f.At (i + k * (j - i) + n) (state (i + n)) := by
      have shift (n : ℕ) : state (j + n) = state (i + n) := by
        have turn (a : ℕ) : state (a + n) = (fun m => f.edit m 1)^[n] (state a) := by
          simp only [state]
          rw [add_comm a n, Function.iterate_add_apply]
        rw [turn, turn, same]
      induction k generalizing n with
      | zero => simpa using reached (i + n) (by simpa using small)
      | succ k ih =>
        have := ih (j - i + n) (by rw [add_mul, one_mul] at small; omega)
        have at_ : (i : ℕ) + (j - i + n) = j + n := by omega
        rw [at_, shift] at this
        rw [add_mul, one_mul]
        convert this using 1
        omega
    -- up to the other end
    have wide : ∃ k, N ≤ i + k * (j - i) + (j - i) ∧ i + k * (j - i) < N := by
      refine ⟨(N - 1 - i) / (j - i), ?_, ?_⟩
      · have := Nat.lt_div_mul_add (a := N - 1 - i) (b := j - i) (by omega)
        omega
      · have := Nat.div_mul_le_self (N - 1 - i) (j - i)
        have := i.isLt
        omega
    obtain ⟨k, far, inside⟩ := wide
    have low := right _ _ (reached i (by omega))
    have high := right _ _ (again k 0 (by omega))
    simp only [Within, add_zero] at low high
    have := j.isLt
    omega

/-- Without edits far less is enough: with a thousand numbers and an error of ten, `48` states against `980`. -/
example : IsLeast {M | ∃ (keep : Fin 1000 → Fin M) (answer : Fin M → ℕ), ∀ x : Fin 1000, Within 10 x (answer (keep x))} 48 ∧
    IsLeast {M | ∃ f : Follower 1000 M, f.Right 10} 980 :=
  ⟨least_states_once 1000 10, least_states_followed (by norm_num)⟩

/-- The bound `2ε < N` is needed: if every answer is near enough, one state does it. -/
example : ∃ f : Follower 3 1, f.Right 1 :=
  ⟨⟨fun _ => 0, fun _ _ => 0, fun _ => 1⟩, fun x m at_ => by
    have : x < 3 := by
      cases at_ with
      | start x => exact x.isLt
      | edit _ _ _ less => exact less
    simp only [Within]
    omega⟩

/-! ## Edits that are known within bounds -/

/-- **Bounds add up, and nothing better can be said**: these are the bounds of all sums. -/
theorem bounds_add {lo hi a b : ℤ} (some : lo ≤ hi) (some' : a ≤ b) :
    IsLeast {s | ∃ x d, lo ≤ x ∧ x ≤ hi ∧ a ≤ d ∧ d ≤ b ∧ s = x + d} (lo + a) ∧
      IsGreatest {s | ∃ x d, lo ≤ x ∧ x ≤ hi ∧ a ≤ d ∧ d ≤ b ∧ s = x + d} (hi + b) := by
  refine ⟨⟨⟨lo, a, le_rfl, some, le_rfl, some', rfl⟩, ?_⟩, ⟨⟨hi, b, some, le_rfl, some', le_rfl, rfl⟩, ?_⟩⟩
  · rintro s ⟨x, d, low, -, small, -, rfl⟩
    exact add_le_add low small
  · rintro s ⟨x, d, -, high, -, large, rfl⟩
    exact add_le_add high large

/-- So after `n` edits, each known up to `δ` in width, the bounds are wider by `n * δ`, and a promise to know the number within
`2ε` can be kept through `(2ε - width) / δ` of them without looking. -/
theorem width_after (width δ ε n : ℕ) (positive : 0 < δ) (small : width ≤ 2 * ε) :
    width + n * δ ≤ 2 * ε ↔ n ≤ (2 * ε - width) / δ := by
  rw [Nat.le_div_iff_mul_le positive]
  omega

end Mettapedia.Logic.SaturatedModels.RevisableMemory
