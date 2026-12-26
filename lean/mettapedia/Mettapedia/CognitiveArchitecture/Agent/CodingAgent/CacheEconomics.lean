module

public import Mettapedia.Machines.Resources.KeptDerivations
public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.SummaryRequest

/-!
# Paying for a warm prefix and for a shorter conversation

One cost unit throughout. Each rest ends in a use of the same prefix. Refreshes
succeed on time. The cold charge is the *premium* over the ordinary warm read.
A restart neither invalidates the provider's entry nor extends its lifetime.
The sequence of intervals must count elapsed time once, including downtime.

A fold replaces one old block throughout an epoch. Its one-time charge includes
the incremental rewrite above a warm read and an explicit penalty for lost
information. The same work must remain feasible in both layouts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Agent.CodingAgent.CacheEconomics

open Mettapedia.Machines.Resources.KeptDerivations
open StoredPrefixes

/-- Chunks count refreshes due between process restarts in a single rest.
Once the budget runs out the prefix goes cold and stays cold until use. -/
def refresh (save : Bool) (w r : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | left, x :: xs =>
    if x ≤ left then r * x + refresh save w r (if save then left - x else w / r) xs
    else r * left + w

theorem saved_eq (w r : ℕ) (hr : 0 < r) (left : ℕ) (xs : List ℕ) :
    refresh true w r left xs = patient w r left xs.sum := by
  induction xs generalizing left with
  | nil => simp [refresh, patient, Machines.Order.RentOrBuy.breakEven]
  | cons x xs ih =>
    simp only [refresh, List.sum_cons, ite_true, ih, patient, Machines.Order.RentOrBuy.breakEven,
      Nat.mul_le_mul_left_iff hr]
    by_cases h : x ≤ left
    · rw [ite_eq_left h, Nat.mul_add, Nat.mul_sub]
      have := Nat.mul_le_mul_left r h
      split_ifs <;> omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]

structure Rest where
  cold : ℕ
  price : ℕ
  positive : 0 < price
  chunks : List ℕ

def Rest.online (g : Rest) := refresh true g.cold g.price (g.cold / g.price) g.chunks

/-- Either pay every refresh or go cold immediately. A partial warm-up
followed by expiry can only add to the cold charge. -/
def Rest.offline (g : Rest) := best g.cold g.price g.chunks.sum

theorem Rest.bound (g : Rest) : g.online ≤ 2 * g.offline := by
  rw [online, saved_eq _ _ g.positive]
  exact patient_le_two_mul_best _ _ _ g.positive

/-- Even with fixed prices and one refresh per process, resetting a usable
budget exceeds any proposed multiplicative and additive allowances. -/
theorem forgotten_unbounded (w r : ℕ) (hr : 0 < r) (hw : r ≤ w) (factor slack : ℕ) :
    ∃ xs : List ℕ, 0 < best w r xs.sum ∧
      factor * best w r xs.sum + slack < refresh false w r (w / r) xs := by
  have enough : 1 ≤ w / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hw)
  have pay (n : ℕ) : refresh false w r (w / r) (List.replicate n 1) = r * n := by
    induction n with
    | zero => simp [refresh]
    | succ n ih =>
      rw [List.replicate_succ, refresh, ite_eq_left enough, ite_eq_right (by decide), ih, Nat.mul_succ r n]
      omega
  let n := factor * w + slack + 1
  refine ⟨List.replicate n 1, ?_, ?_⟩
  · simp only [best, Machines.Order.RentOrBuy.opt, List.sum_replicate, smul_eq_mul, mul_one]
    exact lt_min (Nat.mul_pos hr (Nat.succ_pos _)) (hr.trans_le hw)
  · rw [pay]
    have := Nat.mul_le_mul_left factor (min_le_right (r * (List.replicate n 1).sum) w)
    have := Nat.le_mul_of_pos_left n hr
    unfold best Machines.Order.RentOrBuy.opt
    dsimp [n] at *
    omega

structure Fold where
  summary : ℕ
  rewritePremium : ℕ
  loss : ℕ

def Fold.price (f : Fold) := f.summary + f.rewritePremium + f.loss

/-- The extra charge above reading the replacement at the hit price, when
all of the replacement must be written at the miss price. -/
theorem rewrite (pr : Prices) (size : ℕ) :
    pr.hit * size + (pr.miss - pr.hit) * size = pr.miss * size := by
  rw [← Nat.add_mul, Nat.add_sub_of_le pr.le]

/-- Holding work and rest costs fixed, compare folding now to never folding.
Each request extends its own stored conversation with the same new items. -/
theorem pays_iff (f : Fold) (n hit kept removed : ℕ) :
    f.price + n * (hit * kept) ≤ n * (hit * (kept + removed)) ↔
      f.price ≤ n * (hit * removed) := by
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Even granting *exact* linear reads at 14 cents per 713000 tokens and
a 140-cent summary, opposite strict decisions at 185000 tokens are possible.
One unit is 1/713000 cent. Both examples retain 100000 tokens and use the
same hypothetical 20-cent rewrite premium and 10-cent loss. -/
theorem horizon_matters :
    let f : Fold := ⟨140 * 713000, 20 * 713000, 10 * 713000⟩
    100 * (14 * 185000) < f.price + 100 * (14 * 100000) ∧
    f.price + 102 * (14 * 100000) < 102 * (14 * 185000) := by decide

/-! ## Online folding, including rests whose costs depend on the layout

A step's read savings are known before the request. The rest after it has
unknown duration, observed by the next step. At that point both layouts'
rest prices must be computable from the same elapsed time. Folding may
reduce either price. It must remain available at a fixed price throughout.
-/

structure Step where
  common : ℕ
  extraRead : ℕ
  long : Rest
  short : Rest
  cheaper : short.offline ≤ long.offline

def Step.base (x : Step) := x.common + x.short.offline
def Step.premium (x : Step) := x.long.offline - x.short.offline
def Step.extra (x : Step) := x.extraRead + x.premium

def base (xs : List Step) := (xs.map Step.base).sum
def extra (xs : List Step) := (xs.map Step.extra).sum
def premiums (xs : List Step) := (xs.map Step.premium).sum

/-- At every step the clairvoyant comparator may fold or postpone its
single fold, and may independently minimize every rest. -/
def hindsight (f : Fold) : List Step → ℕ
  | [] => 0
  | x :: xs => min (f.price + base (x :: xs))
      (x.common + x.extraRead + x.long.offline + hindsight f xs)

theorem hindsight_eq (f : Fold) (xs : List Step) :
    hindsight f xs = base xs + min (extra xs) f.price := by
  induction xs with
  | nil => simp [hindsight, base, extra]
  | cons x xs ih =>
    rw [hindsight, ih]
    simp only [base, extra, List.map_cons, List.sum_cons, Step.extra, Step.base, Step.premium]
    have := x.cheaper
    omega

def compact (xs : List Step) := (xs.map fun x => x.common + x.short.online).sum

theorem compact_bound (xs : List Step) : compact xs ≤ 2 * base xs := by
  induction xs with
  | nil => simp [compact, base]
  | cons x xs ih =>
    have := x.short.bound
    simp only [compact, base, Step.base, List.map_cons, List.sum_cons] at *
    omega

/-- Carry the unspent fold budget across steps and process restarts.
Charge the realized rest premium only after the rest. Never use a future
duration to decide whether to fold. -/
def online (f : Fold) : ℕ → List Step → ℕ
  | _, [] => 0
  | b, x :: xs =>
    if b = 0 ∨ b < x.extraRead then f.price + compact (x :: xs)
    else x.common + x.extraRead + x.long.online + online f (b - x.extra) xs

private theorem empty_budget (f : Fold) (xs : List Step) :
    online f 0 xs ≤ f.price + 2 * base xs := by
  cases xs with
  | nil => simp [online]
  | cons x xs =>
    rw [online, ite_eq_left (Or.inl rfl)]
    exact Nat.add_le_add_left (compact_bound _) _

private theorem budget_bound (f : Fold) (m : ℕ) (xs : List Step)
    (cap : ∀ x ∈ xs, x.premium ≤ m) (b : ℕ) (hb : b ≤ f.price) :
    online f b xs ≤ 2 * base xs + min (2 * extra xs + (f.price - b)) (f.price + b)
                    + min (2 * premiums xs) (b + 2 * m) := by
  induction xs generalizing b with
  | nil => simp [online]
  | cons x xs ih =>
    have hx := cap x (by simp)
    have hl : x.common + x.extraRead + x.long.online ≤
        2 * x.base + x.extraRead + 2 * x.premium := by
      have := x.long.bound
      unfold Step.base Step.premium
      omega
    have hc := compact_bound (x :: xs)
    have he : x.extra = x.extraRead + x.premium := rfl
    have h₀ := empty_budget f xs
    have ht := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy)) (b - x.extra) (by omega)
    rw [online]
    simp only [base, extra, premiums, List.map_cons, List.sum_cons] at ht hc h₀ ⊢
    split
    · omega
    · by_cases hoe : b < x.extra
      · rw [Nat.sub_eq_zero_of_le hoe.le]
        omega
      · omega

def peak : List Step → ℕ
  | [] => 0
  | x :: xs => max x.premium (peak xs)

private theorem le_peak (x : Step) (xs : List Step) (h : x ∈ xs) : x.premium ≤ peak xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl | hy
    · exact le_max_left _ _
    · exact (ih hy).trans (le_max_right _ _)

/-- The extra allowance for not knowing rest lengths. It vanishes when
both layouts have the same optimal rest charges. -/
def allowance (f : Fold) (xs : List Step) :=
  min (2 * premiums xs) (f.price + 2 * peak xs)

theorem epoch_bound (f : Fold) (xs : List Step) :
    online f f.price xs ≤ 2 * hindsight f xs + allowance f xs := by
  have := budget_bound f (peak xs) xs (fun x => le_peak x xs) f.price le_rfl
  rw [hindsight_eq, allowance]
  omega

structure Epoch where
  fold : Fold
  steps : List Step

def Epoch.run (e : Epoch) := online e.fold e.fold.price e.steps
def Epoch.opt (e : Epoch) := hindsight e.fold e.steps
def Epoch.error (e : Epoch) := allowance e.fold e.steps

/-- Independent epochs have exogenous common boundaries. Neither policy
carries a fold across such a boundary. A restart is not a boundary. -/
theorem history_bound (es : List Epoch) :
    (es.map Epoch.run).sum ≤ 2 * (es.map Epoch.opt).sum + (es.map Epoch.error).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h : e.run ≤ 2 * e.opt + e.error := epoch_bound _ _
    simp only [List.map_cons, List.sum_cons]
    omega

theorem history_same_rests (es : List Epoch)
    (same : ∀ e ∈ es, ∀ x ∈ e.steps, x.long.offline = x.short.offline) :
    (es.map Epoch.run).sum ≤ 2 * (es.map Epoch.opt).sum := by
  have zero : ∀ e ∈ es, e.error = 0 := by
    intro e he
    have non : premiums e.steps = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      simp [Step.premium, same e he x hx]
    simp [Epoch.error, allowance, non]
  have zs : (es.map Epoch.error).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact zero e he
  simpa [zs] using history_bound es

/-- A single unpredictable rest can destroy any uniform ratio for this
online rule. One read ties the fold price. The next rest is cheap in the
short layout but arbitrarily expensive in the long one. -/
theorem surprise_unbounded (k : ℕ) :
    ∃ e : Epoch, 0 < e.opt ∧ k * e.opt < e.run := by
  let n := 3 * k + 1
  let a : Rest := ⟨n, 1, by decide, [n]⟩
  let b : Rest := ⟨1, 1, by decide, [n]⟩
  have ha : a.offline = n := by
    simp [a, Rest.offline, best, Machines.Order.RentOrBuy.opt]
  have hb : b.offline = 1 := by
    simp [b, Rest.offline, best, Machines.Order.RentOrBuy.opt, n]
  have hrs : b.offline ≤ a.offline := by rw [ha, hb]; omega
  have hp : a.online = n := by
    simp [a, Rest.online, refresh]
  let x : Step := ⟨1, 1, a, b, hrs⟩
  let e : Epoch := ⟨⟨1, 0, 0⟩, [x]⟩
  have ho : e.opt = 3 := by
    simp [e, Epoch.opt, hindsight, base, Step.base, x, ha, hb, Fold.price]
    omega
  have hr : e.run = 2 + n := by
    simp [e, Epoch.run, online, x, Fold.price, hp]
  exact ⟨e, by rw [ho]; decide, by rw [ho, hr]; omega⟩

/-! ## A different comparator for repeated work at constant growth

After every fold the token count resets. Each cycle has n warm reads before
the next fold, with costs b, b + d, …, b + (n-1)d. Each fold costs the same F.
The threshold tested at the next request is reset + n * growth. This model
assumes no window limit, changing workload, or transient last cycle.
-/

def cycle (F b d n : ℕ) := F + ∑ i ∈ Finset.range n, (b + i * d)

/-- Compare average costs without rounding or division. -/
def Optimal (F b d n : ℕ) :=
  ∀ m : ℕ, 0 < m → m * cycle F b d n ≤ n * cycle F b d m

private theorem cycle_eq (F b d n : ℕ) :
    2 * cycle F b d n + n * d = 2 * F + 2 * n * b + n * n * d := by
  induction n with
  | zero => simp [cycle]
  | succ n ih =>
    unfold cycle at *
    rw [Finset.sum_range_succ]
    linarith

private theorem compare_cycles (F b d n m : ℕ) (h : n < m) :
    n * cycle F b d m + n * cycle F b d m + (m - n) * (2 * F) =
      m * cycle F b d n + m * cycle F b d n + (m - n) * (d * n * m) := by
  have a := congrArg (fun t => n * t) (cycle_eq F b d m)
  have c := congrArg (fun t => m * t) (cycle_eq F b d n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [Nat.add_sub_cancel_left]
  linarith

/-- Exact integer optimum. Checking the two neighbors certifies every
positive period, including ties. -/
theorem optimal_iff (F b d n : ℕ) (hn : 0 < n) :
    Optimal F b d n ↔ d * n * (n - 1) ≤ 2 * F ∧ 2 * F ≤ d * n * (n + 1) := by
  constructor
  · intro h
    constructor
    · by_cases hp : 0 < n - 1
      · have a := compare_cycles F b d (n - 1) n (by omega)
        rw [show n - (n - 1) = 1 by omega, one_mul, one_mul,
          Nat.mul_right_comm d (n - 1) n] at a
        have := h (n - 1) hp
        omega
      · simp [show n - 1 = 0 by omega]
    · have a := compare_cycles F b d n (n + 1) (by omega)
      rw [show n + 1 - n = 1 by omega, one_mul, one_mul] at a
      have := h (n + 1) (by omega)
      omega
  · rintro ⟨lo, hi⟩ m _
    rcases lt_trichotomy m n with h | rfl | h
    · have a := compare_cycles F b d m n h
      rw [Nat.mul_right_comm d m n] at a
      have := Nat.mul_le_mul_left (n - m)
        ((Nat.mul_le_mul_left (d * n) (show m ≤ n - 1 by omega)).trans lo)
      omega
    · exact le_rfl
    · have a := compare_cycles F b d n m h
      have := Nat.mul_le_mul_left (m - n)
        (hi.trans (Nat.mul_le_mul_left (d * n) (show n + 1 ≤ m by omega)))
      omega

/-- Same 170-cent all-in price and 14-cent read at 713000 tokens as above.
Here the reset is 101800 tokens. Growth of 400 and 800 tokens per step both
reach 185000 exactly. Only the first gives an optimal period there. -/
theorem growth_matters :
    let F := 170 * 713000
    let b := 14 * 101800
    (101800 + 208 * 400 = 185000 ∧ Optimal F b (14 * 400) 208) ∧
    (101800 + 104 * 800 = 185000 ∧ ¬ Optimal F b (14 * 800) 104) := by
  dsimp only
  rw [optimal_iff _ _ _ _ (by decide), optimal_iff _ _ _ _ (by decide)]
  decide

end Mettapedia.CognitiveArchitecture.Agent.CodingAgent.CacheEconomics
