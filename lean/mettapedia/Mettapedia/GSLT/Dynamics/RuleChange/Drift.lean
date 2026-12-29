module

public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Keeping something only nearly, through many changes

`Recheck` is about what is kept exactly. Often a change keeps a thing only nearly: the answers get a little worse, a
habit a little weaker. One such change does little harm. What do many of them do?

Say how far the system is off from what it is to keep, as a number: `0` when all is well. Each change adds at most `d`.

## Without a repair the losses add up

After `k` changes the system may be off by `k * d`, and no smaller bound holds (`without_repair_iff`). Each of the
changes was within its limit.

It does not help to make the limit smaller, if each version is only compared with the last one: in small steps one gets
everywhere, however small they are (`everywhere_in_small_steps`). Compared with the first version each time, the system
stays near it (`near_the_first`).

## With a repair there is a bound, for ever

A repair leaves at most the part `c` of what the system is off, with `c < 1`. Let at most `k` changes come between two
repairs. Then the system is never off by more than `k * d / (1 - c)`, however many changes and repairs there will be,
and no smaller bound holds (`with_repair_iff`). From a good state it gets as near to the bound as you like, and
doesn't reach it (`below_the_bound`). A system that is already off can be there again and again
(`round_at_the_bound`). The bound holds for every system in which each rule does no harm, or is such a change, or is
such a repair (`never_far_off`).

So the number of changes does not matter. What matters is how many of them come between two repairs, what each may
lose, and how much a repair leaves. A repair need not be good, any `c < 1` gives a bound. But it has to pull towards
what is to be kept, and so somebody has to have kept that.

The bound is the one of the recurrence `u (n + 1) ≤ c * u n + d`, a discrete form of Grönwall's inequality
(`Mathlib.Analysis.ODE.DiscreteGronwall`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v

/-- What happens to a system that is to keep something. -/
inductive Care
  /-- Ordinary work, which does no harm. -/
  | work
  /-- A change, which may do a little. -/
  | change
  /-- A repair, which undoes a part of it. -/
  | repair
  deriving DecidableEq

/-- **Changes that lose at most `d`, and repairs that leave at most the part `c`.** The state says how far the system is
off, and how many changes have come since the last repair. There may be at most `k`. -/
def drifting (d c : ℝ) (k : ℕ) : Book Care (ℝ × ℕ)
  | .work, x, y => 0 ≤ y.1 ∧ y.1 ≤ x.1 ∧ y.2 = x.2
  | .change, x, y => 0 ≤ y.1 ∧ y.1 ≤ x.1 + d ∧ y.2 = x.2 + 1 ∧ x.2 < k
  | .repair, x, y => 0 ≤ y.1 ∧ y.1 ≤ c * x.1 ∧ y.2 = 0

namespace Drift

variable {d c b : ℝ} {k : ℕ}

/-- `n` changes, each of which loses as much as it may. -/
theorem changes (positive : 0 ≤ d) {A : Set Care} (may : .change ∈ A) {e : ℝ} (off : 0 ≤ e) :
    ∀ n ≤ k, (drifting d c k).Reach A (e, 0) (e + n * d, n) := by
  intro n
  induction n with
  | zero => intro _; simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      intro le
      refine (ih (by omega)).tail ⟨.change, may, ?_, ?_, rfl, by omega⟩
      · have : (0 : ℝ) ≤ (n + 1 : ℕ) * d := by positivity
        linarith
      · push_cast
        linarith

/-- **Without a repair the losses add up**: `k * d` is the least bound for `k` changes. -/
theorem without_repair_iff (positive : 0 ≤ d) :
    (drifting d c k).Never {.work, .change} (fun x => b < x.1) (0, 0) ↔ k * d ≤ b := by
  constructor
  · intro never
    have := never _ (changes positive (A := {.work, .change}) (.inr rfl) le_rfl k le_rfl)
    simpa using this
  · intro bound
    refine Book.never_of_keeps (I := fun x => x.1 ≤ x.2 * d ∧ x.2 ≤ k) ?_ (by simp) fun x inside => ?_
    · rintro _ (rfl | rfl) x y fired ⟨le, few⟩
      · obtain ⟨-, less, same⟩ := fired
        exact ⟨same ▸ less.trans le, same ▸ few⟩
      · obtain ⟨-, less, next, more⟩ := fired
        refine ⟨?_, by omega⟩
        rw [next]
        push_cast
        linarith
    · have : (x.2 : ℝ) * d ≤ k * d := mul_le_mul_of_nonneg_right (by exact_mod_cast inside.2) positive
      exact not_lt.mpr (inside.1.trans (this.trans bound))

/-- `n` rounds of `k` changes and a repair, each as bad as it may be. -/
theorem rounds (positive : 0 ≤ d) (part : 0 ≤ c) :
    ∀ n, (drifting d c k).Reach Set.univ (0, 0) (c * (k * d * ∑ i ∈ Finset.range n, c ^ i), 0) := by
  intro n
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      have off : 0 ≤ c * (k * d * ∑ i ∈ Finset.range n, c ^ i) := by positivity
      refine (ih.trans (changes positive trivial off k le_rfl)).tail ⟨.repair, trivial, by positivity, ?_, rfl⟩
      rw [geom_sum_succ]
      exact le_of_eq (by ring)

/-- What a repair leaves of the bound, and `k` changes: together the bound again. -/
theorem balance (less : c < 1) : c * (k * d / (1 - c)) + k * d = k * d / (1 - c) := by
  have rest : 0 < 1 - c := sub_pos.mpr less
  field_simp
  ring

/-- **With a repair after at most `k` changes the system is never off by more than `k * d / (1 - c)`**, for ever, and
this is the least bound. -/
theorem with_repair_iff (positive : 0 ≤ d) (part : 0 ≤ c) (less : c < 1) :
    (drifting d c k).Never Set.univ (fun x => b < x.1) (0, 0) ↔ k * d / (1 - c) ≤ b := by
  have rest : 0 < 1 - c := sub_pos.mpr less
  constructor
  · intro never
    have each : ∀ n, k * d * ∑ i ∈ Finset.range (n + 1), c ^ i ≤ b := by
      intro n
      have off : 0 ≤ c * (k * d * ∑ i ∈ Finset.range n, c ^ i) := by positivity
      have := not_lt.mp (never _ ((rounds positive part n).trans (changes positive trivial off k le_rfl)))
      rw [geom_sum_succ]
      linarith
    have limit : Tendsto (fun n => k * d * ∑ i ∈ Finset.range (n + 1), c ^ i) atTop (𝓝 (k * d * (1 - c)⁻¹)) :=
      (((hasSum_geometric_of_lt_one part less).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul _
    rw [div_eq_mul_inv]
    exact le_of_tendsto' limit each
  · intro bound
    have most : 0 ≤ k * d / (1 - c) := by positivity
    refine Book.never_of_keeps (I := fun x => x.1 ≤ c * (k * d / (1 - c)) + x.2 * d ∧ x.2 ≤ k) ?_
      ⟨by simpa using mul_nonneg part most, Nat.zero_le _⟩ fun x inside => ?_
    · have few : ∀ {n : ℕ}, n ≤ k → (n : ℝ) * d ≤ k * d := fun le =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast le) positive
      rintro (_ | _ | _) - x y fired ⟨le, changes⟩
      · obtain ⟨-, less', same⟩ := fired
        exact ⟨same ▸ less'.trans le, same ▸ changes⟩
      · obtain ⟨-, less', next, more⟩ := fired
        refine ⟨?_, by omega⟩
        rw [next]
        push_cast
        linarith
      · obtain ⟨-, less', none⟩ := fired
        refine ⟨?_, by omega⟩
        rw [none]
        have := mul_le_mul_of_nonneg_left (le.trans (add_le_add_right (few changes) _)) part
        rw [balance less] at this
        simpa using less'.trans this
    · have few : (x.2 : ℝ) * d ≤ k * d := mul_le_mul_of_nonneg_right (by exact_mod_cast inside.2) positive
      exact not_lt.mpr ((inside.1.trans ((add_le_add_right few _).trans (balance less).le)).trans bound)

/-- **From a good state the bound is approached and never reached**, if a repair always leaves something. -/
theorem below_the_bound (some : 0 < k) (loses : 0 < d) (leaves : 0 < c) (less : c < 1) :
    (drifting d c k).Never Set.univ (fun x => k * d / (1 - c) ≤ x.1) (0, 0) := by
  have most : 0 < k * d / (1 - c) := div_pos (mul_pos (by exact_mod_cast some) loses) (sub_pos.mpr less)
  have few : ∀ {n : ℕ}, n ≤ k → (n : ℝ) * d ≤ k * d := fun le =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le) loses.le
  refine Book.never_of_keeps (I := fun x => x.1 < c * (k * d / (1 - c)) + x.2 * d ∧ x.2 ≤ k) ?_
    ⟨by simpa using mul_pos leaves most, Nat.zero_le _⟩ fun x inside => ?_
  · rintro (_ | _ | _) - x y fired ⟨lt, changes⟩
    · obtain ⟨-, less', same⟩ := fired
      exact ⟨same ▸ less'.trans_lt lt, same ▸ changes⟩
    · obtain ⟨-, less', next, more⟩ := fired
      refine ⟨?_, by omega⟩
      rw [next]
      push_cast
      linarith
    · obtain ⟨-, less', none⟩ := fired
      refine ⟨?_, by omega⟩
      rw [none]
      have := mul_lt_mul_of_pos_left (lt.trans_le ((add_le_add_right (few changes) _).trans (balance less).le)) leaves
      simpa using less'.trans_lt this
  · exact not_le.mpr (inside.1.trans_le ((add_le_add_right (few inside.2) _).trans (balance less).le))

/-- **A system that is already off gets there, again and again.** From what a repair leaves of the bound `k` changes
lead up to it, and the next repair leads back to where they began. -/
theorem round_at_the_bound (positive : 0 ≤ d) (part : 0 ≤ c) (less : c < 1) :
    (drifting d c k).Reach Set.univ (c * (k * d / (1 - c)), 0) (k * d / (1 - c), k) ∧
      (drifting d c k).Reach Set.univ (k * d / (1 - c), k) (c * (k * d / (1 - c)), 0) := by
  have most : 0 ≤ k * d / (1 - c) := div_nonneg (by positivity) (sub_pos.mpr less).le
  refine ⟨?_, .single ⟨.repair, trivial, mul_nonneg part most, le_rfl, rfl⟩⟩
  have up := changes (c := c) positive (A := Set.univ) trivial (mul_nonneg part most) k le_rfl
  rwa [balance less] at up

/-- **Every system in which each rule does no harm, or is a change that loses at most `d`, or a repair that leaves at
most the part `c`**, with at most `k` changes between two repairs. `off` says how far a state is off, and `since` how
many changes have come since the last repair. -/
theorem never_far_off {Rule : Type u} {State : Type v} {fires : Book Rule State} {A : Set Rule} {s : State}
    (positive : 0 ≤ d) (part : 0 ≤ c) (less : c < 1) (off : State → ℝ) (since : State → ℕ) (kind : Rule → Care)
    (does : ∀ r ∈ A, ∀ s t, fires r s t → drifting d c k (kind r) (off s, since s) (off t, since t))
    (well : off s = 0) (start : since s = 0) : fires.Never A (fun t => k * d / (1 - c) < off t) s := by
  intro t run far
  refine (with_repair_iff positive part less).mpr le_rfl (off t, since t) ?_ far
  have seen : (drifting d c k).Reach Set.univ (off s, since s) (off t, since t) :=
    run.lift (fun s => (off s, since s)) fun a b ⟨r, inA, fired⟩ => ⟨kind r, trivial, does r inA a b fired⟩
  rwa [well, start] at seen

/-! ## Compared with the last version, or with the first -/

/-- Every version is near the one before it. -/
def nearLast (d : ℝ) : Book Unit ℝ := fun _ x y => |y - x| ≤ d

/-- Every version is near the first one, `0`. -/
def nearFirst (d : ℝ) : Book Unit ℝ := fun _ _ y => |y| ≤ d

/-- **In small steps one gets everywhere**, however small they are. -/
theorem everywhere_in_small_steps (positive : 0 < d) (x y : ℝ) : (nearLast d).Reach Set.univ x y := by
  obtain ⟨n, enough⟩ := exists_nat_ge (|y - x| / d)
  rw [div_le_iff₀ positive] at enough
  induction n generalizing x with
  | zero =>
      have : y - x = 0 := abs_nonpos_iff.mp (by simpa using enough)
      obtain rfl : y = x := sub_eq_zero.mp this
      exact .refl
  | succ n ih =>
      push_cast at enough
      by_cases near : |y - x| ≤ d
      · exact .single ⟨(), trivial, near⟩
      · push Not at near
        rcases le_total 0 (y - x) with up | down
        · rw [abs_of_nonneg up] at enough near
          refine .head (b := x + d) ⟨(), trivial, by simp [nearLast, abs_of_pos positive]⟩ (ih (x + d) ?_)
          rw [abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos down] at enough near
          refine .head (b := x - d) ⟨(), trivial, by simp [nearLast, abs_of_pos positive]⟩ (ih (x - d) ?_)
          rw [abs_of_nonpos (by linarith)]
          linarith

/-- **Compared with the first version, the system stays near it.** -/
theorem near_the_first (positive : 0 ≤ d) : (nearFirst d).Never Set.univ (fun y => d < |y|) 0 :=
  Book.never_of_keeps (I := fun y => |y| ≤ d) (fun _ _ _ _ near _ => near) (by simpa using positive)
    fun _ near => not_lt.mpr near

end Drift

#print axioms Drift.without_repair_iff
#print axioms Drift.with_repair_iff
#print axioms Drift.below_the_bound
#print axioms Drift.round_at_the_bound
#print axioms Drift.never_far_off
#print axioms Drift.everywhere_in_small_steps
#print axioms Drift.near_the_first

end Mettapedia.GSLT.Dynamics.RuleChange
