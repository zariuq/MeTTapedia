module

public import Mettapedia.Machines.Resources.RepairedDerivations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Keeping a derivation whose price is known only within bounds

As in `RepairedDerivations` somebody derives an answer and may keep the derivation until the next question.  Now a
derivation costs between `a` and `b` units, and how many shows only when it is made.  Between two questions nothing is
learned that helps, so a policy without coins is a limit for each past: hold the derivation until this has cost so much, and
then let it go.

* `exact_factor_within_bounds`: the best factor against the least cost in hindsight.  Let `k` be the last number with
  `k (k + 1) ≤ a (b - 1)`.  The factor is the smaller one of `(k + b) / (k + 1)`, for the limit `k`, and
  `(k + 1 + a) / a`, for the limit `k + 1`.
* `factor_within_bounds_le`: it is at most `1 + √((b - 1) / a)`.  Whoever knows a price up to a factor `q` can still promise
  `1 + √q`.
* `exact_factor_known`: if the price is known, `a = b = D`, it is `2 - 1/D`, as in `RepairedDerivations.exact_factor`.
* `middle_is_no_price`: to plan with a number between the bounds as if it were the price gives a promise that does not
  hold.  Between 1 and 21 the middle 11 seems to promise less than 2, and the limit that belongs to it can pay 11 times the
  least cost.  The best limit promises 5.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Resources.UncertainDerivations

/-- From one question to the next: what it costs to hold the derivation all the time, repairs included, and what a new one
costs in the end. -/
structure Gap where
  hold : ℕ
  derive : ℕ

/-- Between the questions there is time, and the price keeps its bounds. -/
structure Gap.Within (a b : ℕ) (g : Gap) : Prop where
  time : 1 ≤ g.hold
  low : a ≤ g.derive
  high : g.derive ≤ b

/-- The least cost for somebody who knows what comes. -/
def Gap.least (g : Gap) : ℕ := min g.hold g.derive

/-- What is paid for a gap with a limit: the holding, or the limit and a new derivation. -/
def pays (limit : ℕ∞) (g : Gap) : ℕ := if (g.hold : ℕ∞) ≤ limit then g.hold else limit.toNat + g.derive

/-- What is paid for holding through a silence without end of which `s` units have passed. -/
def silence (limit : ℕ∞) (s : ℕ) : ℕ := if (s : ℕ∞) ≤ limit then s else limit.toNat

/-- A policy without coins: a limit for each past. -/
abbrev Policy := List Gap → ℕ∞

/-- What a policy pays for these gaps, one after the other. -/
def paid (π : Policy) : List Gap → List Gap → ℕ
  | _, [] => 0
  | past, g :: rest => pays (π past) g + paid π (past ++ [g]) rest

/-- **The policy keeps the factor `c`**: whatever the first derivation costs, whatever gaps follow, and however long it is
silent in the end, it pays at most `c` times the least cost in hindsight. -/
def Keeps (a b : ℕ) (π : Policy) (c : ℝ) : Prop :=
  ∀ first gaps s, a ≤ first → first ≤ b → (∀ g ∈ gaps, Gap.Within a b g) →
    ((first + paid π [] gaps + silence (π gaps) s : ℕ) : ℝ) ≤ c * (first + (gaps.map Gap.least).sum : ℕ)

variable {a b k : ℕ}

/-- What the limit `k` can promise: the worse one of a dear question right after letting go, and of a cheap one. -/
noncomputable def promise (a b k : ℕ) : ℝ := max ((k + b) / (k + 1)) ((k + a) / a)

theorem pays_le (some : 1 ≤ a) (k : ℕ) {g : Gap} (within : g.Within a b) : (pays k g : ℝ) ≤ promise a b k * g.least := by
  have real : (1 : ℝ) ≤ a := by exact_mod_cast some
  have low : (a : ℝ) ≤ g.derive := by exact_mod_cast within.low
  have high : (g.derive : ℝ) ≤ b := by exact_mod_cast within.high
  have dear : (k + b : ℝ) ≤ promise a b k * (k + 1) := by
    rw [← div_le_iff₀ (by positivity)]
    exact le_max_left _ _
  have cheap : (k + a : ℝ) ≤ promise a b k * a := by
    rw [← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  have one : (1 : ℝ) ≤ promise a b k := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have held : (0 : ℝ) ≤ g.hold := Nat.cast_nonneg _
  simp only [pays, Gap.least, Nat.cast_le, ENat.toNat_natCast]
  rcases le_total g.hold g.derive with less | more
  · rw [min_eq_left less]
    split_ifs with holds
    · nlinarith
    · have : (k + 1 : ℝ) ≤ g.hold := by exact_mod_cast not_le.mp holds
      push_cast
      nlinarith
  · rw [min_eq_right more]
    have extra : (0 : ℝ) ≤ (promise a b k - 1) * (g.derive - a) := mul_nonneg (by linarith) (by linarith)
    split_ifs with holds
    · have : (g.hold : ℝ) ≤ k := by exact_mod_cast holds
      nlinarith
    · push_cast
      nlinarith

/-- **A fixed limit keeps its promise.** -/
theorem keeps_promise (some : 1 ≤ a) (k : ℕ) : Keeps a b (fun _ => k) (promise a b k) := by
  intro first gaps s low _ within
  have real : (1 : ℝ) ≤ a := by exact_mod_cast some
  have lower : (a : ℝ) ≤ first := by exact_mod_cast low
  have cheap : (k + a : ℝ) ≤ promise a b k * a := by
    rw [← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  have one : (1 : ℝ) ≤ promise a b k := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have still : (silence (k : ℕ∞) s : ℝ) ≤ k := by
    simp only [silence, Nat.cast_le, ENat.toNat_natCast]
    split_ifs with less
    · exact_mod_cast less
    · exact le_rfl
  have start : (first + k : ℝ) ≤ promise a b k * first := by
    have : (0 : ℝ) ≤ (promise a b k - 1) * (first - a) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have each : ∀ (gaps past : List Gap), (∀ g ∈ gaps, Gap.Within a b g) →
      (paid (fun _ => (k : ℕ∞)) past gaps : ℝ) ≤ promise a b k * ((gaps.map Gap.least).sum : ℕ) := by
    intro gaps
    induction gaps with
    | nil => simp [paid]
    | cons g rest ih =>
      intro past within
      have now := pays_le some k (within g List.mem_cons_self)
      have later := ih (past ++ [g]) fun g' inside => within g' (List.mem_cons_of_mem _ inside)
      simp only [paid, List.map_cons, List.sum_cons]
      push_cast at now later ⊢
      linarith
  have := each gaps [] within
  push_cast at this ⊢
  linarith

/-- The best factor, where `k` is the last number with `k (k + 1) ≤ a (b - 1)`. -/
noncomputable def bestFactor (a b k : ℕ) : ℝ := min ((k + b) / (k + 1)) ((k + 1 + a) / a)

/-- **After every limit there is a gap that costs too much.**  If the limit is low, the next question comes right after
letting go, and the new derivation is dear.  If it is high, the derivation is cheap. -/
theorem exists_dear_gap (some : 1 ≤ a) (le : a ≤ b) (limit : ℕ∞) :
    ∃ g : Gap, g.Within a b ∧ 1 ≤ g.least ∧ bestFactor a b k * g.least ≤ pays limit g := by
  have real : (1 : ℝ) ≤ a := by exact_mod_cast some
  have more : (a : ℝ) ≤ b := by exact_mod_cast le
  have dear : bestFactor a b k * (k + 1) ≤ k + b := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_left _ _
  have cheap : bestFactor a b k * a ≤ k + 1 + a := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have positive : 0 ≤ bestFactor a b k := le_min (by positivity) (by positivity)
  induction limit using ENat.recTopCoe with
  | top =>
    -- who never lets go pays for a long silence
    refine ⟨⟨k + 1 + a, a⟩, ⟨by simp; omega, le_rfl, le⟩, by simp [Gap.least]; omega, ?_⟩
    have : min (k + 1 + a) a = a := by omega
    simp only [pays, Gap.least, le_top, ite_true, this]
    push_cast
    linarith
  | coe l =>
    have beyond : ¬ (((l + 1 : ℕ) : ℕ∞) ≤ (l : ℕ∞)) := by exact_mod_cast (by omega : ¬ l + 1 ≤ l)
    rcases le_or_gt l k with low | high
    · refine ⟨⟨l + 1, b⟩, ⟨by simp, le, le_rfl⟩, by simp [Gap.least]; omega, ?_⟩
      have small : ((min (l + 1) b : ℕ) : ℝ) ≤ l + 1 := by exact_mod_cast min_le_left _ _
      have near : (l : ℝ) ≤ k := by exact_mod_cast low
      simp only [pays, Gap.least, beyond, ite_false, ENat.toNat_natCast]
      -- the factor belongs to a limit that is not lower
      have above : bestFactor a b k ≤ b + 1 := by
        have : ((k + b : ℝ)) / (k + 1) ≤ b + 1 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
        exact (min_le_left _ _).trans this
      have key : bestFactor a b k * (l + 1) ≤ l + b := by
        have frac : ((k + b : ℝ)) / (k + 1) ≤ (l + b) / (l + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (1 : ℝ) ≤ b := real.trans more
          nlinarith
        rw [← le_div_iff₀ (by positivity)]
        exact (min_le_left _ _).trans frac
      push_cast at small ⊢
      nlinarith
    · refine ⟨⟨l + 1, a⟩, ⟨by simp, le_rfl, le⟩, by simp [Gap.least]; omega, ?_⟩
      have small : ((min (l + 1) a : ℕ) : ℝ) ≤ a := by exact_mod_cast min_le_right _ _
      have near : (k + 1 : ℝ) ≤ l := by exact_mod_cast high
      simp only [pays, Gap.least, beyond, ite_false, ENat.toNat_natCast]
      push_cast at small ⊢
      nlinarith

/-- **The exact factor if a price is known only within bounds.**  A derivation costs between `a` and `b` units, and `k` is the
last number with `k (k + 1) ≤ a (b - 1)`. -/
theorem exact_factor_within_bounds (some : 1 ≤ a) (le : a ≤ b) (last : k * (k + 1) ≤ a * (b - 1))
    (next : a * (b - 1) < (k + 1) * (k + 2)) :
    IsLeast {c : ℝ | ∃ π : Policy, Keeps a b π c} (bestFactor a b k) := by
  have real : (1 : ℝ) ≤ a := by exact_mod_cast some
  have more : (a : ℝ) ≤ b := by exact_mod_cast le
  have last' : (k * (k + 1) : ℝ) ≤ a * (b - 1) := by
    have : ((b - 1 : ℕ) : ℝ) = b - 1 := by push_cast [Nat.cast_sub (some.trans le)]; ring
    rw [← this]
    exact_mod_cast last
  have next' : (a * (b - 1) : ℝ) < (k + 1) * (k + 2) := by
    have : ((b - 1 : ℕ) : ℝ) = b - 1 := by push_cast [Nat.cast_sub (some.trans le)]; ring
    rw [← this]
    exact_mod_cast next
  constructor
  · -- one of the two limits attains it
    rcases min_choice ((k + b : ℝ) / (k + 1)) ((k + 1 + a) / a) with is | is
    · refine ⟨fun _ => (k : ℕ), ?_⟩
      have same : bestFactor a b k = promise a b k := by
        rw [bestFactor, is, promise, max_eq_left]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [same]
      exact keeps_promise some k
    · refine ⟨fun _ => (k + 1 : ℕ), ?_⟩
      have same : bestFactor a b k = promise a b (k + 1) := by
        rw [bestFactor, is, promise, max_eq_right]
        · push_cast; rfl
        · push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      rw [same]
      exact keeps_promise some (k + 1)
  · rintro c ⟨π, keeps⟩
    -- one dear gap after the other
    have many (m : ℕ) : ∀ past, ∃ gaps : List Gap, (∀ g ∈ gaps, Gap.Within a b g) ∧ m ≤ (gaps.map Gap.least).sum ∧
        bestFactor a b k * ((gaps.map Gap.least).sum : ℕ) ≤ paid π past gaps := by
      induction m with
      | zero => exact fun _ => ⟨[], by simp, by simp, by simp [paid]⟩
      | succ m ih =>
        intro past
        obtain ⟨g, within, one, dear⟩ := exists_dear_gap (k := k) some le (π past)
        obtain ⟨rest, all, enough, dear'⟩ := ih (past ++ [g])
        refine ⟨g :: rest, fun g' inside => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp inside with rfl | later
          · exact within
          · exact all g' later
        · rw [List.map_cons, List.sum_cons]
          omega
        · rw [List.map_cons, List.sum_cons, paid]
          push_cast at dear dear' ⊢
          linarith
    by_contra less
    have gap : 0 < bestFactor a b k - c := by linarith [not_le.mp less]
    obtain ⟨m, large⟩ := exists_nat_gt (c * a / (bestFactor a b k - c))
    rw [div_lt_iff₀ gap] at large
    obtain ⟨gaps, all, enough, dear⟩ := many m []
    have good := keeps a gaps 0 le_rfl le all
    have none : silence (π gaps) 0 = 0 := by simp [silence]
    rw [none, Nat.add_zero] at good
    have enough' : (m : ℝ) ≤ ((gaps.map Gap.least).sum : ℕ) := by exact_mod_cast enough
    push_cast at good dear enough'
    nlinarith

/-- **Whoever knows a price up to a factor `q` can promise `1 + √q`.** -/
theorem factor_within_bounds_le (some : 1 ≤ a) (le : a ≤ b) (k : ℕ) : bestFactor a b k ≤ 1 + √((b - 1) / a) := by
  have real : (1 : ℝ) ≤ a := by exact_mod_cast some
  have more : (a : ℝ) ≤ b := by exact_mod_cast le
  -- the product of the two excesses is `(b - 1) / a`
  have first : bestFactor a b k - 1 ≤ (b - 1) / (k + 1) := by
    have : ((k + b : ℝ)) / (k + 1) - 1 = (b - 1) / (k + 1) := by field_simp; ring
    rw [← this]
    exact sub_le_sub_right (min_le_left _ _) _
  have second : bestFactor a b k - 1 ≤ (k + 1) / a := by
    have : ((k + 1 + a : ℝ)) / a - 1 = (k + 1) / a := by field_simp; ring
    rw [← this]
    exact sub_le_sub_right (min_le_right _ _) _
  have excess : 0 ≤ bestFactor a b k - 1 := by
    rw [sub_nonneg]
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have product : (bestFactor a b k - 1) * (bestFactor a b k - 1) ≤ (b - 1) / a := by
    calc (bestFactor a b k - 1) * (bestFactor a b k - 1) ≤ (b - 1) / (k + 1) * ((k + 1) / a) :=
          mul_le_mul first second excess (excess.trans first)
      _ = (b - 1) / a := by field_simp
  have := Real.le_sqrt' (x := bestFactor a b k - 1) (y := (b - 1 : ℝ) / a)
  linarith [Real.le_sqrt_of_sq_le (show (bestFactor a b k - 1) ^ 2 ≤ (b - 1 : ℝ) / a by rw [sq]; exact product)]

/-- **If the price is known** this is `2 - 1/D`, for the limit `D - 1`. -/
theorem exact_factor_known {D : ℕ} (positive : 1 ≤ D) :
    IsLeast {c : ℝ | ∃ π : Policy, Keeps D D π c} (2 - 1 / D) := by
  have real : (1 : ℝ) ≤ D := by exact_mod_cast positive
  have exact_ := exact_factor_within_bounds (k := D - 1) positive le_rfl
    (by rw [Nat.sub_add_cancel positive, Nat.mul_comm])
    (by
      have : D - 1 + 2 = D + 1 := by omega
      rw [Nat.sub_add_cancel positive, this]
      nlinarith [Nat.sub_le D 1])
  convert exact_ using 1
  have cast : ((D - 1 : ℕ) : ℝ) = D - 1 := by push_cast [Nat.cast_sub positive]; ring
  rw [bestFactor, cast, min_eq_left]
  · field_simp; ring
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- **The middle is no price.**  Between 1 and 21, plan with 11 as if it were the price: the limit is 10, and for a price of 11
it promises less than 2.  What this limit can really promise is 11, and the best limit, 4, promises 5. -/
theorem middle_is_no_price : promise 11 11 10 < 2 ∧ promise 1 21 10 = 11 ∧ promise 1 21 4 = 5 ∧
    IsLeast {c : ℝ | ∃ π : Policy, Keeps 1 21 π c} 5 := by
  refine ⟨by norm_num [promise], by norm_num [promise], by norm_num [promise], ?_⟩
  have := exact_factor_within_bounds (a := 1) (b := 21) (k := 4) (by omega) (by omega) (by omega) (by omega)
  convert this using 1
  norm_num [bestFactor]

end Mettapedia.Machines.Resources.UncertainDerivations
