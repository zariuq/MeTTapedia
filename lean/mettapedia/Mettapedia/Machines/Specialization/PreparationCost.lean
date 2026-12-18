module

public import Mettapedia.GSLT.Memo.ReuseEconomics

/-!
# Paying once for a shared compilation within a validity interval

Each request quotes two nonnegative costs at entry, ordinary execution
and execution with the plan already available. Include admission, validation
and any dispatch overhead in the quotes. Preparation is shared across
requests, including requests at distinct sites. Both entries must already
be semantically qualified and the ordinary one remains available.

Decisions occur only between whole requests. At the first request whose
saving would put accumulated forgone savings above the preparation cost,
prepare before entering it. No continuation has to be replayed. A new
validity interval starts with zero credit. Results apply to exact quotes
and make no prediction about the accuracy of sampled profiles.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.PreparationCost

open Mettapedia.GSLT.Memo.ReuseEconomics
open Mettapedia.Machines.Order.RentOrBuy (breakEven opt)

abbrev Request := ℕ × ℕ

/-- Cost of the cheaper qualified entry once the plan is available. -/
def ready (xs : List Request) := (xs.map fun p => min p.1 p.2).sum

def savings (xs : List Request) := (xs.map fun p => p.1 - p.2).sum

def serve (price paid : ℕ) : List Request → ℕ
  | [] => 0
  | (a, b) :: xs =>
    if paid + (a - b) ≤ price then a + serve price (paid + (a - b)) xs
    else price + min a b + ready xs

theorem plain_split (xs : List Request) :
    (xs.map Prod.fst).sum = ready xs + savings xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [ready, savings, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem ready_le (xs : List Request) : ready xs ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    simp only [ready, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- An indivisible call can jump over the price. Deciding before it
begins costs at most the divisible walk's break-even bound. -/
theorem whole_request_bound (xs : List Request) (price paid : ℕ) (h : paid ≤ price) :
    paid + serve price paid xs ≤ ready xs + breakEven (paid + savings xs) price price := by
  induction xs generalizing paid with
  | nil => simp [serve, ready, savings, breakEven, h]
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    have warm : ready ((a, b) :: xs) = min a b + ready xs := rfl
    have saved : savings ((a, b) :: xs) = a - b + savings xs := rfl
    rw [serve, warm, saved]
    split
    · rename_i cheap
      have tail := ih _ cheap
      rw [Nat.add_assoc paid (a - b) (savings xs)] at tail
      omega
    · unfold breakEven
      split <;> omega

/-- Small workloads pay the ordinary price, even when individual calls
differ in cost or the available implementation loses on some of them. -/
theorem no_purchase (xs : List Request) (price paid : ℕ)
    (small : paid + savings xs ≤ price) :
    serve price paid xs = (xs.map Prod.fst).sum := by
  induction xs generalizing paid with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    change paid + (a - b + savings xs) ≤ price at small
    simp only [serve, List.map_cons, List.sum_cons]
    split
    · exact congrArg (a + ·) (ih _ (by omega))
    · omega

def adaptive (i : Interval) := i.cold + serve i.overhead 0 i.repeats

theorem competitive (i : Interval) :
    adaptive i ≤ 2 * min i.plain i.retain := by
  have cmp := whole_request_bound i.repeats i.overhead 0 (Nat.zero_le _)
  simp only [Nat.zero_add] at cmp
  have bound := threshold_two_competitive
    (i.cold + ready i.repeats) (savings i.repeats) i.overhead
  have le := ready_le i.repeats
  unfold adaptive Interval.plain Interval.retain
  rw [plain_split]
  unfold opt at bound
  omega

/-- An invalidation ends the current interval. Any future request for
a different program starts a fresh comparison. This bound allows the
offline strategy to choose independently at each revision. -/
theorem across_revisions (is : List Interval) (choose : Interval → Bool) :
    (is.map adaptive).sum ≤ 2 * scheduleCost is choose := by
  induction is with
  | nil => simp [scheduleCost]
  | cons i rest ih =>
    have h := competitive i
    simp only [List.map_cons, List.sum_cons, scheduleCost]
    split <;> omega

/-- Sharing a setup across two different calls can pay even when each
would individually use the ordinary entry. A slower third entry is skipped. -/
theorem shared_setup :
    serve 10 0 [(9, 3)] = 9 ∧ serve 10 0 [(8, 2)] = 8 ∧
    serve 10 0 [(9, 3), (8, 2), (1, 50)] = 22 ∧
    adaptive ⟨0, 10, [(9, 3), (8, 2), (9, 3), (1, 50)]⟩ < 9 + 8 + 9 + 1 := by
  decide

/-- Waiting for a repeat misses an arbitrarily large first call. -/
theorem one_large_request (k : ℕ) :
    serve 1 0 [(k + 2, 0)] = 1 ∧ k < (k + 2) := by
  simp [serve, ready]

end Mettapedia.Machines.Specialization.PreparationCost
