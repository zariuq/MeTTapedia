module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-!
# A limit on the waiting, or on the work

An agent starts a piece of work, such as a command, a question to somebody or a request to a model,
and sets a limit, since it does not know how long the work takes or whether it ends at all. The
limit can be one on the work: when it is reached the work is ended, and the agent may begin it
again with a longer one. Or it can be one on the waiting: when it is reached the agent gets control
back, the work goes on by itself, and its end is announced.

**A limit on the work.**

* With one fixed limit, work that takes longer is never finished, however often it is begun again
  (`never_of_constant`).
* More generally control and completion exclude each other (`control_or_completion`, `not_both`):
  if the time without control is bounded, some work that would end is never finished.
* Beginning again costs at least twice the time. Whatever the limits are, and for every `C`, the
  result of some work comes only `C` later than after twice its time, or never (`exists_twice`).
  Every factor above two can be had: limits that grow by the factor `M + 1` stay below `2 + 1 / M`
  (`growing_lt`). Limits that double stay below three (`doubling_lt`), and no smaller factor bounds
  them (`doubling_sharp`). The better the factor, the longer an attempt may keep the agent without
  control.

**A limit on the waiting.** Control is back within the limit, the result is there when the work is
done, and nothing is begun twice (`handedOver_le`). But work now goes on beside the agent, and
there can be much of it. Say the agent begins the next piece of work whenever it has control again,
which is after `w` at the latest, and no more than `m` pieces may go on at a time.

* If nothing takes longer than `m * w`, there are never more than `m`, and everything is finished
  (`running_le`).
* If something does, then, whichever pieces are ended, one of the first `m + 1` gets no more than
  `m * w` (`some_ended`).

So `m * w` is the exact bound (`all_finished_iff`). A bound on the number is a limit on the work
again, `m` times as long as the limit on the waiting. Without a bound, work that never ends piles
up: after `m * w` there are more than `m` pieces of it, for every `m` (`running_card`).

Times are natural numbers in any unit. That work which is ended and begun again does again what it
had already done is outside the model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Agent.CodingAgent.WaitLimit

open Finset

/-! ## A limit on the work -/

/-- Attempt `k` is the first one that is long enough for work that takes `d`. -/
def First (limit : ℕ → ℕ) (d k : ℕ) : Prop := d ≤ limit k ∧ ∀ j < k, limit j < d

/-- When the result is there: after the attempts that were cut, and the one that was not. -/
def elapsed (limit : ℕ → ℕ) (d k : ℕ) : ℕ := ∑ j ∈ range k, limit j + d

/-- Work that takes `d` is finished at some attempt exactly if some limit is as long as that. -/
theorem exists_first_iff (limit : ℕ → ℕ) (d : ℕ) : (∃ k, First limit d k) ↔ ∃ k, d ≤ limit k := by
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · intro h
    classical
    exact ⟨Nat.find h, Nat.find_spec h, fun j hj => not_le.mp (Nat.find_min h hj)⟩

/-- With one limit, work that takes longer is never finished, however often it is begun again. -/
theorem never_of_constant {L d : ℕ} (h : L < d) : ¬ ∃ k, First (fun _ => L) d k := by
  rw [exists_first_iff]
  simp [h]

/-- **Control or completion.** An agent is without control for as long as an attempt may last. If
it bounds that time by `w`, all work that takes longer stays unfinished. If it wants to finish
whatever takes a finite time, no bound holds. -/
theorem control_or_completion (limit : ℕ → ℕ) :
    (∀ d, ∃ k, First limit d k) ↔ ∀ w, ∃ k, w < limit k := by
  simp only [exists_first_iff]
  exact ⟨fun h w => (h (w + 1)).imp fun _ => id, fun h d => (h d).imp fun _ => le_of_lt⟩

/-- No limits on the work bound the time without control and finish all work that ends. -/
theorem not_both : ¬ ∃ (limit : ℕ → ℕ) (w : ℕ), (∀ k, limit k ≤ w) ∧ ∀ d, ∃ k, First limit d k := by
  rintro ⟨limit, w, hw, h⟩
  obtain ⟨k, hk⟩ := (control_or_completion limit).mp h w
  exact absurd (hw k) (not_le.mpr hk)

theorem exists_least {P : ℕ → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

/-- Limits without a bound have limits longer than all before them, as late as one likes. -/
theorem exists_record {limit : ℕ → ℕ} (hb : ∀ w, ∃ k, w < limit k) (n : ℕ) :
    ∃ p, 0 < limit p ∧ (∀ j ≤ p, limit j ≤ limit p) ∧ n ≤ ∑ j ∈ range p, limit j := by
  have next : ∀ v, ∃ p, v < limit p ∧ ∀ j < p, limit j ≤ v := fun v => by
    obtain ⟨p, hp, hmin⟩ := exists_least (hb v)
    exact ⟨p, hp, fun j hj => not_lt.mp (hmin j hj)⟩
  have top : ∀ {v p}, v < limit p → (∀ j < p, limit j ≤ v) → ∀ j ≤ p, limit j ≤ limit p := by
    intro v p hp hmin j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hmin j hj).trans hp.le
    · exact le_rfl
  induction n with
  | zero =>
    obtain ⟨p, hp, hmin⟩ := next 0
    exact ⟨p, hp, top hp hmin, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨p, hp0, hp, hsum⟩ := ih
    obtain ⟨q, hq, hmin⟩ := next (limit p)
    have hpq : p < q := by
      by_contra hn
      exact absurd (hq.trans_le (hp q (not_lt.mp hn))) (lt_irrefl _)
    refine ⟨q, hp0.trans hq, top hq hmin, ?_⟩
    have h1 : ∑ j ∈ range (p + 1), limit j ≤ ∑ j ∈ range q, limit j :=
      sum_le_sum_of_subset (range_subset_range.mpr hpq)
    rw [sum_range_succ] at h1
    omega

/-- **Beginning again doubles the time, and more.** For every choice of limits and every `C` there
is work whose result comes no sooner than `C` after twice its time, or never. -/
theorem exists_twice (limit : ℕ → ℕ) (C : ℕ) :
    ∃ d, 0 < d ∧ ∀ k, First limit d k → 2 * d + C ≤ elapsed limit d k := by
  by_cases hb : ∃ w, ∀ k, limit k ≤ w
  · obtain ⟨w, hw⟩ := hb
    exact ⟨w + 1, by omega, fun k hk => absurd (hk.1.trans (hw k)) (by omega)⟩
  · push Not at hb
    obtain ⟨p, _, hp, hsum⟩ := exists_record hb (C + 1)
    refine ⟨limit p + 1, by omega, fun k hk => ?_⟩
    have hpk : p < k := by
      by_contra hn
      exact absurd (hk.1.trans (hp k (not_lt.mp hn))) (by omega)
    have h1 : ∑ j ∈ range (p + 1), limit j ≤ ∑ j ∈ range k, limit j :=
      sum_le_sum_of_subset (range_subset_range.mpr hpk)
    rw [sum_range_succ] at h1
    unfold elapsed
    omega

/-- The sum of limits that grow by the factor `M + 1`. -/
theorem sum_growing (L M k : ℕ) :
    M * ∑ j ∈ range k, L * (M + 1) ^ j + L = L * (M + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ, Nat.mul_add]
    calc M * ∑ j ∈ range k, L * (M + 1) ^ j + M * (L * (M + 1) ^ k) + L
        = (M * ∑ j ∈ range k, L * (M + 1) ^ j + L) + M * (L * (M + 1) ^ k) := by ring
      _ = L * ((M + 1) ^ k * (M + 1)) := by rw [ih]; ring

/-- **Every factor above two can be had.** Limits that grow by the factor `M + 1` keep the time
below `2 + 1 / M` times what the work takes, once the first attempt was too short. By
`exists_twice` no limits reach the factor two. The larger `M`, the longer the agent is without
control where the work does not end. -/
theorem growing_lt {L M d k : ℕ} (hk : First (fun j => L * (M + 1) ^ j) d (k + 1)) :
    M * elapsed (fun j => L * (M + 1) ^ j) d (k + 1) + L < (2 * M + 1) * d := by
  have h1 := hk.2 k (by omega)
  have h2 := sum_growing L M (k + 1)
  simp only at h1
  show M * (∑ j ∈ range (k + 1), L * (M + 1) ^ j + d) + L < (2 * M + 1) * d
  have h3 : L * (M + 1) ^ (k + 1) = (M + 1) * (L * (M + 1) ^ k) := by rw [pow_succ]; ring
  have h4 : (M + 1) * (L * (M + 1) ^ k) < (M + 1) * d := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  nlinarith

/-- The sum of the limits that doubled up to the `k`-th. -/
theorem sum_doubling (L k : ℕ) : ∑ j ∈ range k, L * 2 ^ j + L = L * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have : L * (2 ^ k * 2) = L * 2 ^ k + L * 2 ^ k := by ring
    omega

/-- **Doubled limits stay below three times the time**, once the first attempt was too short. -/
theorem doubling_lt {L d k : ℕ} (hk : First (fun j => L * 2 ^ j) d (k + 1)) :
    elapsed (fun j => L * 2 ^ j) d (k + 1) + L < 3 * d := by
  have h1 := hk.2 k (by omega)
  have h2 := sum_doubling L (k + 1)
  have : L * 2 ^ (k + 1) = L * 2 ^ k + L * 2 ^ k := by rw [pow_succ]; ring
  simp only at h1
  show ∑ j ∈ range (k + 1), L * 2 ^ j + d + L < 3 * d
  omega

/-- No smaller factor bounds them: there is work for which only `L + 2` units are missing. -/
theorem doubling_sharp (L k : ℕ) (hL : 0 < L) :
    ∃ d, First (fun j => L * 2 ^ j) d (k + 1) ∧
      elapsed (fun j => L * 2 ^ j) d (k + 1) + L + 2 = 3 * d := by
  have hs : L * 2 ^ (k + 1) = L * 2 ^ k + L * 2 ^ k := by rw [pow_succ]; ring
  have hp : 0 < L * 2 ^ k := Nat.mul_pos hL (Nat.pow_pos (by norm_num))
  refine ⟨L * 2 ^ k + 1, ⟨?_, fun j hj => ?_⟩, ?_⟩
  · simp only
    omega
  · have : L * 2 ^ j ≤ L * 2 ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only
    omega
  · have := sum_doubling L (k + 1)
    show ∑ j ∈ range (k + 1), L * 2 ^ j + (L * 2 ^ k + 1) + L + 2 = 3 * (L * 2 ^ k + 1)
    omega

/-! ## A limit on the waiting -/

/-- What an agent has of a call: when it gets control back, and when the result is there. -/
structure Call where
  control : ℕ
  result : ℕ
  deriving DecidableEq

/-- The agent waits at most `w`. If the work is not finished by then, it goes on by itself, and its
end is announced. -/
def handedOver (w d : ℕ) : Call := ⟨min w d, d⟩

/-- **Control and completion.** With the limit on the waiting, control is back within `w`, and the
result is there as soon as the work takes, no later than under any limits on the work. -/
theorem handedOver_le (w d : ℕ) (limit : ℕ → ℕ) {k : ℕ} :
    (handedOver w d).control ≤ w ∧ (handedOver w d).result ≤ elapsed limit d k :=
  ⟨min_le_left _ _, Nat.le_add_left _ _⟩

/-! ## How much goes on beside the agent -/

/-- The pieces of work, among the first `n`, that go on at time `t`. Piece `i` begins at `start i`
and goes on until `stop i`, when it is finished or ended. -/
def running (start stop : ℕ → ℕ) (n t : ℕ) : Finset ℕ :=
  (range n).filter fun i => start i ≤ t ∧ t < stop i

/-- **Work piles up.** The agent begins the next piece of work after `w` at the latest. If the
first `m + 1` pieces each go on for longer than `m * w`, all of them go on at the time `m * w`. -/
theorem running_card {start stop : ℕ → ℕ} {w m : ℕ} (h0 : start 0 = 0)
    (hs : ∀ i, start (i + 1) ≤ start i + w) (hd : ∀ i ≤ m, start i + m * w < stop i) :
    #(running start stop (m + 1) (m * w)) = m + 1 := by
  have hb : ∀ i, start i ≤ i * w := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have := hs i
      rw [Nat.succ_mul]
      omega
  have : running start stop (m + 1) (m * w) = range (m + 1) := by
    refine filter_true_of_mem fun i hi => ?_
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact ⟨(hb i).trans (Nat.mul_le_mul_right w hi), (Nat.le_add_left _ _).trans_lt (hd i hi)⟩
  rw [this, card_range]

/-- **With a bound on the number, something is ended.** If no more than `m` pieces of work may go
on at a time and the agent begins the next after `w` at the latest, then one of the first `m + 1`
pieces gets no more than `m * w`, whichever are ended and whenever. -/
theorem some_ended {start stop : ℕ → ℕ} {w m : ℕ} (h0 : start 0 = 0)
    (hs : ∀ i, start (i + 1) ≤ start i + w) (hm : ∀ n t, #(running start stop n t) ≤ m) :
    ∃ i ≤ m, stop i ≤ start i + m * w := by
  by_contra hn
  push Not at hn
  have := running_card h0 hs hn
  have := hm (m + 1) (m * w)
  omega

/-- **Up to that bound everything is finished.** If no piece of work takes longer than `m * w` and
the agent begins the next only when it has control again, there are never more than `m` at a time,
though none is ended. -/
theorem running_le {start d : ℕ → ℕ} {w m : ℕ}
    (hs : ∀ i, start i + min w (d i) ≤ start (i + 1)) (hd : ∀ i, d i ≤ m * w) (n t : ℕ) :
    #(running start (fun i => start i + d i) n t) ≤ m := by
  rcases (running start (fun i => start i + d i) n t).eq_empty_or_nonempty with he | hne
  · simp [he]
  have hw : 0 < w := by
    obtain ⟨i, hi⟩ := hne
    have h1 : start i ≤ t ∧ t < start i + d i := (mem_filter.mp hi).2
    have h2 := hd i
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.mul_zero] at h2
    omega
  have hmono : Monotone start :=
    monotone_nat_of_le_succ fun i => (Nat.le_add_right _ _).trans (hs i)
  have mem : ∀ {i}, i ∈ running start (fun i => start i + d i) n t →
      start i ≤ t ∧ t < start i + d i := fun hi => (mem_filter.mp hi).2
  have apart : ∀ {i j}, i ∈ running start (fun i => start i + d i) n t →
      j ∈ running start (fun i => start i + d i) n t → i < j → start i + w ≤ start j := by
    intro i j hi hj hij
    have h1 := hs i
    have h2 : start (i + 1) ≤ start j := hmono hij
    have h3 := (mem hi).2
    have h4 := (mem hj).1
    rcases le_total w (d i) with h | h
    · rw [min_eq_left h] at h1
      omega
    · rw [min_eq_right h] at h1
      omega
  obtain ⟨f, hf, hmin⟩ := exists_min_image _ start hne
  rw [← card_range m]
  refine card_le_card_of_injOn (fun i => (start i - start f) / w) (fun i hi => ?_) ?_
  · rw [coe_range, Set.mem_Iio, Nat.div_lt_iff_lt_mul hw]
    have h1 := (mem hi).1
    have h2 := (mem hf).2
    have h3 := hd f
    have h4 := hmin i hi
    omega
  · have key : ∀ {i j}, i ∈ running start (fun i => start i + d i) n t →
        j ∈ running start (fun i => start i + d i) n t → i < j →
        (start i - start f) / w < (start j - start f) / w := by
      intro i j hi hj hij
      have h1 := apart hi hj hij
      have h2 := hmin i hi
      calc (start i - start f) / w < (start i - start f) / w + 1 := Nat.lt_succ_self _
        _ = (start i - start f + w) / w := (Nat.add_div_right _ hw).symm
        _ ≤ (start j - start f) / w := Nat.div_le_div_right (by omega)
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key hi hj h).ne
    · exact h
    · exact absurd hij (key hj hi h).ne'

/-- When an agent begins its pieces of work that waits for each as long as it takes, but at most
`w`, and then begins the next. -/
def begins (w : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => begins w d i + min w (d i)

/-- **The exact bound.** An agent that waits at most `w` and then begins the next piece of work has
at most `m` of them going on, with none ended, for all work that takes up to `D`, exactly if `D` is
at most `m * w`. -/
theorem all_finished_iff {w m D : ℕ} :
    (∀ d : ℕ → ℕ, (∀ i, d i ≤ D) →
      ∀ n t, #(running (begins w d) (fun i => begins w d i + d i) n t) ≤ m) ↔ D ≤ m * w := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := some_ended (start := begins w fun _ => D) (w := w) rfl
      (fun i => Nat.add_le_add_left (min_le_left _ _) _) (h (fun _ => D) fun _ => le_rfl)
    simp only at hi
    omega
  · intro h d hd
    exact running_le (fun _ => le_rfl) fun i => (hd i).trans h

/-! ## Numbers -/

/-- Work of 130 units under limits of 120, 240 and so on is done after 250 units. With a limit of
120 on the waiting, control is back after 120 and the result is there after 130. -/
example : First (fun j => 120 * 2 ^ j) 130 1 ∧ elapsed (fun j => 120 * 2 ^ j) 130 1 = 250 ∧
    handedOver 120 130 = ⟨120, 130⟩ := by
  refine ⟨⟨by decide, fun j hj => ?_⟩, by decide, by decide⟩
  obtain rfl : j = 0 := by omega
  decide

/-- Eight pieces of work at a time and a limit of 120 on the waiting: whatever takes up to 960 is
finished, with control back after 120 each time. With work of 961 units there can be nine. -/
example : (∀ d : ℕ → ℕ, (∀ i, d i ≤ 960) →
      ∀ n t, #(running (begins 120 d) (fun i => begins 120 d i + d i) n t) ≤ 8) ∧
    ¬ ∀ d : ℕ → ℕ, (∀ i, d i ≤ 961) →
      ∀ n t, #(running (begins 120 d) (fun i => begins 120 d i + d i) n t) ≤ 8 := by
  rw [all_finished_iff, all_finished_iff]
  decide

end Mettapedia.CognitiveArchitecture.Agent.CodingAgent.WaitLimit
