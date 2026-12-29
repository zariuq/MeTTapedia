module

public import Mathlib.Data.ENat.Monoid
public import Mettapedia.Machines.CreditSimulation

/-!
# Attempts on credit

Something else than the machine itself may try to find out where the machine will be: a compiled
function, a table, a calculation. Some attempts find it, and the machine goes on from there. Others
give up, however late, and the machine has to make all its steps itself. And what an attempt reads
and finds may have to be copied, which has nothing to do with the number of steps that it saves.
How long may all this take together?

## The idea

There is one account. Each step of the machine puts something into it, and so does each step that an
attempt has saved. Copying takes out what is copied, and an attempt that was given up takes out
everything that it has used. **Nothing is copied that the account does not hold**, and in debt there
are no attempts. The time that an attempt uses for what it saves is not taken from the account,
since the machine would have needed it, too.

So an attempt may be begun without knowing how it ends, whether it ends, or how much there will be
to copy. All that has to be known at each moment is that the machine itself has still enough steps
to make before anything is seen (`Machine.Still`). An attempt that never ends exists only where the
machine never ends either, and shows nothing.

**Everything is compared with the machine alone**, as if there had never been an attempt: a step
that was saved pays as much as one that was made. So whoever copies a list and then walks through it
is never refused, once the account holds one such list (`Examples.walks_never_refused`). Whoever
copies a list and saves one step may do so only now and then.

The machine `M` that makes the attempts need not be the machine `F` that one talks about. It may be
any machine that goes on for `F` by a simulation with credit: one with stacks, with compiled code,
with steps in between that nobody sees. What an attempt finds is a state of `M`, and what it uses is
paid by steps of `F`.

## What is proved

* `Simulates.with_attempts`: a machine that makes attempts in this way, whatever it is that decides
  when, does the same as `F`, and is at most a constant factor slower, from the first step to every
  moment at which anything is seen or the machine stops. If a step of `M` costs `step` units, a step
  of `F` pays for `s` steps of `M` and puts `share` units into the account, and an attempt uses
  `pace` units for each step of `F` that it gets through, then the factor is
  `pace + share + s * step` units for each step of `F`. The constant is what the account holds in
  the beginning.
* `trying_simulates`: the machine that makes the attempts of a plan and looks at the account before
  each unit of time does it. The plan may say anything, as long as what it says is right; some of
  its attempts may go on forever. `trying_simulates_self` is the case `M = F`.
* `remembering_simulates`, `remembering_simulates_self`: plan and account may also depend on a
  memory of all that has happened before. So the machine may learn from the attempts that have
  failed, and wait until the account holds what the last one of the kind would have needed.
* `trying_ends_within`, `trying_ends_within_self`: all the work together, steps, attempts, copying
  and what was lost, is at most this factor times the steps that `F` alone makes, and the constant.
* `walks_never_refused`: attempts that copy a list and save as many steps as it is long all succeed,
  if the account holds the list once; the machine makes no step of its own. `walks_starve`: if it
  does not hold it, and copying is begun all the same, the account never grows, and no attempt
  succeeds. `walks_after_waiting`: it is enough to wait until the account holds a given sum.
* `lost_attempts_need_an_account`, `copies_need_an_account`: with the same plans, but without the
  look at the account, no factor and no constant are enough. In the first example nothing is copied,
  and every attempt is given up at the last step; in the second every attempt finds what it looks
  for, and copies one long list for it.
* `only_what_is_saved_earns`: the account does not help either if attempts put more into it than the
  shares of what they save.

## What is assumed

`Machine.Onward`: what the machine has shown is never taken back. So everything between two moments
at which the same has been shown is silent.

`share ≤ pace` is no restriction, since an attempt may be counted as slower than it is.

## What is not covered

What the units are. If one unit is a machine instruction, `step`, `share` and `pace` are numbers to
be measured. Memory, and what is copied without being counted.

## Related

`Machines.Order.RentOrBuy` and `Machines.TierUpReplayCost` compare two ways to do one piece of work
whose size is not known. There a loss is bounded for each piece. Here the pieces share an account,
since no bound for each of them is possible: an attempt may be lost at the last step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CreditSimulation

universe u v w w'

variable {X : Type u} {A : Type w} {V : Type v} {F : Machine X V} {M : Machine A V}

/-! ## The account -/

/-- What the work is counted as. -/
structure Tariff where
  /-- A step of the machine that makes the attempts costs at most `step` units, the look at the
  account included. -/
  step : ℕ
  /-- It puts `share` units into the account. -/
  share : ℕ
  /-- An attempt uses at most `pace` units for each step that it gets through. -/
  pace : ℕ
  /-- An attempt may be counted as slower than it is. -/
  fair : share ≤ pace

/-- How many units there are at most for one step. -/
def Tariff.factor (T : Tariff) : ℕ := T.pace + T.share + T.step

/-- The same for a step that is worth `s` steps of the machine that makes the attempts. -/
def Tariff.scaled (T : Tariff) (s : ℕ) : Tariff := ⟨s * T.step, T.share, T.pace, T.fair⟩

theorem Tariff.factor_scaled (T : Tariff) (s : ℕ) :
    (T.scaled s).factor = T.pace + T.share + s * T.step := rfl

theorem Tariff.pace_le (T : Tariff) : T.pace ≤ T.factor := by
  unfold Tariff.factor
  omega

/-- Where a machine stands that makes attempts: at the state `place` of the machine without them,
where `left` units of the last step are still to be done; the present attempt has used `spent`
units, and `balance` is in the account. -/
structure WithAccount (A : Type w) where
  place : A
  left : ℕ
  spent : ℕ
  balance : ℤ

/-! ## Why it is enough

The machine with an account is compared with a run of the machine without attempts. While an attempt
is going on, that run goes ahead, silently, by as few steps as pay for the time. If the attempt is
given up, the machine has to make these steps, too; meanwhile the other run waits. There are fewer
of them than it takes to get out of debt. -/

section Why

variable {T : Tariff} {k k₁ J j spent : ℕ} {b b' : ℤ} {x x' x₁ y : X}

/-- In an attempt: the other run is `J` steps ahead. -/
structure Trying (F : Machine X V) (T : Tariff) (k : ℕ) (x : X) (spent : ℕ) (b : ℤ) (y : X)
    (J k₁ : ℕ) (x₁ : X) : Prop where
  ran : F.run J x = some x₁
  silent : F.seen x₁ = F.seen x
  goes : GoesOnFor F F 1 k₁ x₁ y
  paid : (spent : ℤ) ≤ b + (T.pace * J : ℕ)
  least : ∀ i, J = i + 1 → b + (T.pace * i : ℕ) < spent
  enough : b - spent + (T.factor * (J + k₁) : ℕ) ≤ k

/-- Outside of attempts: the other run is `j` steps ahead, and until it is reached there is debt. -/
structure Walking (F : Machine X V) (T : Tariff) (k : ℕ) (x : X) (b : ℤ) (y : X) (j k₁ : ℕ)
    (x₁ : X) : Prop where
  ran : F.run j x = some x₁
  silent : F.seen x₁ = F.seen x
  goes : GoesOnFor F F 1 k₁ x₁ y
  debt : ∀ i, j = i + 1 → b + (T.share * i : ℕ) < 0
  enough : max b 0 + ((T.share + T.step) * j + T.factor * k₁ : ℕ) ≤ k

/-- An attempt begins. -/
theorem Walking.trying (walk : Walking F T k x b y j k₁ x₁) (may : 0 ≤ b) :
    Trying F T k x 0 b y 0 k₁ x₁ := by
  obtain ⟨ran, silent, goes, debt, enough⟩ := walk
  rcases j with _ | i
  · refine ⟨ran, silent, goes, by omega, nofun, ?_⟩
    rw [Nat.zero_add]
    omega
  · have := debt i rfl
    omega

/-- It goes on: the other run makes another step if this is needed to pay for the time. -/
theorem Trying.goOn (onward : F.Onward) (now : Trying F T k x spent b y J k₁ x₁) {n copied : ℕ}
    (may : (copied : ℤ) ≤ b) (still : F.Still n x) (worth : spent < T.pace * n + copied) :
    ∃ m y' k' J' k₂ x₂, F.run m y = some y' ∧ Trying F T k' x (spent + 1) b y' J' k₂ x₂ ∧
      k' + 1 ≤ k + T.factor * m := by
  obtain ⟨ran, silent, goes, paid, least, enough⟩ := now
  by_cases more : (spent : ℤ) + 1 ≤ b + (T.pace * J : ℕ)
  · have wide : T.pace * J ≤ T.factor * (J + k₁) := Nat.mul_le_mul T.pace_le (Nat.le_add_right ..)
    refine ⟨0, y, k - 1, J, k₁, x₁, rfl, ⟨ran, silent, goes, by omega, fun i same => ?_, by omega⟩,
      by omega⟩
    have := least i same
    omega
  · have further : T.pace * J < T.pace * n := by omega
    have positive : 0 < T.pace := Nat.pos_of_ne_zero fun zero => by simp [zero] at further
    obtain ⟨x₂, ran₂, silent₂, -⟩ := still.part onward
      (show J + 1 ≤ n from Nat.lt_of_mul_lt_mul_left further)
    obtain ⟨_, first, one⟩ := Machine.run_split ran₂
    obtain rfl := Option.some.inj (ran.symm.trans first)
    obtain ⟨m, y', k₂, ran', goes', paid'⟩ := goes.after one
    have scaled := Nat.mul_le_mul_left T.factor (show J + 1 + k₂ ≤ J + k₁ + m by omega)
    rw [Nat.mul_add T.factor (J + k₁) m] at scaled
    have wide : T.pace * (J + 1) ≤ T.factor * (J + 1 + k₂) :=
      Nat.mul_le_mul T.pace_le (Nat.le_add_right ..)
    have next : T.pace * (J + 1) = T.pace * J + T.pace := Nat.mul_succ ..
    refine ⟨m, y', k + T.factor * m - 1, J + 1, k₂, x₂, ran', ⟨ran₂, silent₂, goes', by omega,
      fun i same => ?_, by omega⟩, by omega⟩
    obtain rfl : J = i := by omega
    omega

/-- It has found where the machine will be. What was copied is taken out of the account, the shares
of `saved` steps are put in, if it has saved as many, and `e` units may be used for something
else. -/
theorem Trying.taken (now : Trying F T k x spent b y J k₁ x₁) {n copied saved e : ℕ}
    (may : (copied : ℤ) ≤ b) (saves : F.Saves n x x') (earned : saved ≤ n)
    (worth : spent + e < T.pace * n + copied) :
    ∃ m y' k' k₂, F.run m y = some y' ∧
      Walking F T k' x' (b - copied + (T.share * saved : ℕ)) y' 0 k₂ x' ∧
        k' + 1 + e ≤ k + T.factor * m := by
  obtain ⟨ran, silent, goes, paid, least, enough⟩ := now
  have ahead : J ≤ n := by
    rcases J with _ | i
    · exact Nat.zero_le _
    · have := least i rfl
      exact Nat.lt_of_mul_lt_mul_left (a := T.pace) (by omega)
  obtain ⟨m, y₂, k₀, ran₂, goes₂, paid₂⟩ := GoesOnFor.after saves (F.run_delayed 0 n x')
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show J ≤ m by omega)
  obtain ⟨_, first, rest⟩ := Machine.run_split ran₂
  obtain rfl := Option.some.inj (ran.symm.trans first)
  obtain ⟨m', y', k₂, ran', goes', paid'⟩ := goes.after rest
  have scaled := Nat.mul_le_mul_left T.factor (show k₀ + k₂ + n ≤ J + k₁ + m' by omega)
  rw [Nat.mul_add T.factor (k₀ + k₂) n, Nat.mul_add T.factor (J + k₁) m'] at scaled
  have wide : T.factor * n = T.pace * n + T.share * n + T.step * n := by
    unfold Tariff.factor
    ring
  have shares : T.share * saved ≤ T.share * n := Nat.mul_le_mul_left _ earned
  exact ⟨m', y', k + T.factor * m' - (1 + e), k₀ + k₂, ran', ⟨rfl, rfl,
    (goes₂.arrived.trans goes').mono le_rfl (Nat.add_le_add_left (Nat.one_mul k₂).le k₀), nofun,
      by omega⟩, by omega⟩

/-- It is given up. All that it has used is taken out of the account. -/
theorem Trying.walking (now : Trying F T k x spent b y J k₁ x₁) :
    Walking F T k x (b - spent) y J k₁ x₁ := by
  obtain ⟨ran, silent, goes, paid, least, enough⟩ := now
  have parts : T.factor * (J + k₁) =
      T.pace * J + (T.share + T.step) * J + T.factor * k₁ := by
    unfold Tariff.factor
    ring
  refine ⟨ran, silent, goes, fun i same => ?_, by omega⟩
  have fair := Nat.mul_le_mul_right i T.fair
  have := least i same
  omega

/-- The machine makes a step, and puts something into the account. -/
theorem Walking.step (onward : F.Onward) (now : Walking F T k x b y j k₁ x₁)
    (one : F.next x = some x') :
    ∃ m y' k' j' k₂ x₂, F.run m y = some y' ∧ Walking F T k' x' (b + T.share) y' j' k₂ x₂ ∧
      k' + T.step ≤ k + T.factor * m := by
  obtain ⟨ran, silent, goes, debt, enough⟩ := now
  have moved : F.run 1 x = some x' := (F.run_one x).trans one
  have whole : T.factor = T.pace + T.share + T.step := rfl
  rcases j with _ | i
  · obtain rfl := Option.some.inj ran
    obtain ⟨m, y', k₂, ran', goes', paid'⟩ := goes.after moved
    have scaled := Nat.mul_le_mul_left T.factor (show 1 + k₂ ≤ k₁ + m by omega)
    rw [Nat.mul_add T.factor 1 k₂, Nat.mul_one, Nat.mul_add T.factor k₁ m] at scaled
    exact ⟨m, y', k + T.factor * m - T.step, 0, k₂, x', ran', ⟨rfl, rfl, goes', nofun, by omega⟩,
      by omega⟩
  · have rest : F.run i x' = some x₁ := by
      rw [Machine.run_succ, one] at ran
      exact ran
    have parts : (T.share + T.step) * (i + 1) = (T.share + T.step) * i + (T.share + T.step) :=
      Nat.mul_succ ..
    refine ⟨0, y, k - T.step, i, k₁, x₁, rfl, ⟨rest, silent.trans (onward moved rest silent).symm,
      goes, fun i' same => ?_, by omega⟩, by omega⟩
    have debt := debt i rfl
    subst same
    have next : T.share * (i' + 1) = T.share * i' + T.share := Nat.mul_succ ..
    omega

/-- And several. -/
theorem Walking.run (onward : F.Onward) {c : ℕ} (ran : F.run c x = some x')
    (now : Walking F T k x b y j k₁ x₁) :
    ∃ m y' k' j' k₂ x₂, F.run m y = some y' ∧
      Walking F T k' x' (b + (T.share * c : ℕ)) y' j' k₂ x₂ ∧
        k' + T.step * c ≤ k + T.factor * m := by
  induction c generalizing x b y k j k₁ x₁ with
  | zero =>
      obtain rfl := Option.some.inj ran
      refine ⟨0, y, k, j, k₁, x₁, rfl, ?_, by omega⟩
      rwa [Nat.mul_zero, Nat.cast_zero, add_zero]
  | succ c ih =>
      obtain ⟨z, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨m, y', k', j', k₂, x₂, ran₁, walk, paid⟩ := now.step onward one
      obtain ⟨m', y'', k'', j'', k₃, x₃, ran₂, walk', paid'⟩ := ih rest walk
      refine ⟨m + m', y'', k'', j'', k₃, x₃, Machine.run_trans ran₁ ran₂, ?_, ?_⟩
      · rwa [show b + (T.share * (c + 1) : ℕ) = b + T.share + (T.share * c : ℕ) by
          push_cast
          ring]
      · rw [Nat.mul_succ, Nat.mul_add]
        omega

theorem Walking.poorer (now : Walking F T k x b y j k₁ x₁) (less : b' ≤ b) :
    Walking F T k x b' y j k₁ x₁ := by
  obtain ⟨ran, silent, goes, debt, enough⟩ := now
  refine ⟨ran, silent, goes, fun i same => ?_, by omega⟩
  have := debt i same
  omega

/-- **The relation behind the account**, for a machine that makes the steps of `F`: it is at `x`,
and the other run at `y`. -/
def Covered (F : Machine X V) (T : Tariff) (k : ℕ) (x : X) (spent : ℕ) (b : ℤ) (y : X) : Prop :=
  (0 ≤ b ∧ ∃ J k₁ x₁, Trying F T k x spent b y J k₁ x₁) ∨
    (spent = 0 ∧ ∃ j k₁ x₁, Walking F T k x b y j k₁ x₁)

theorem Covered.trying (covered : Covered F T k x spent b y) (may : 0 ≤ b) :
    ∃ J k₁ x₁, Trying F T k x spent b y J k₁ x₁ := by
  rcases covered with ⟨-, now⟩ | ⟨rfl, j, k₁, x₁, walk⟩
  · exact now
  · exact ⟨0, k₁, x₁, walk.trying may⟩

theorem Covered.walking (covered : Covered F T k x spent b y) :
    ∃ j k₁ x₁, Walking F T k x (b - spent) y j k₁ x₁ := by
  rcases covered with ⟨-, J, k₁, x₁, now⟩ | ⟨rfl, j, k₁, x₁, walk⟩
  · exact ⟨J, k₁, x₁, now.walking⟩
  · exact ⟨j, k₁, x₁, by rwa [Nat.cast_zero, sub_zero]⟩

theorem Covered.seen (covered : Covered F T k x spent b y) : F.seen x = F.seen y := by
  obtain ⟨j, k₁, x₁, walk⟩ := covered.walking
  exact walk.silent.symm.trans walk.goes.seen

/-- Some steps are made, and at most the shares of these are put into the account. -/
theorem Covered.run (onward : F.Onward) (covered : Covered F T k x spent b y) {c : ℕ}
    (ran : F.run c x = some x') (less : b' ≤ b - spent + (T.share * c : ℕ)) :
    ∃ m y' k', F.run m y = some y' ∧ Covered F T k' x' 0 b' y' ∧
      k' + T.step * c ≤ k + T.factor * m := by
  obtain ⟨j, k₁, x₁, walk⟩ := covered.walking
  obtain ⟨m, y', k', j', k₂, x₂, ran', walk', paid⟩ := walk.run onward ran
  exact ⟨m, y', k', ran', .inr ⟨rfl, j', k₂, x₂, walk'.poorer less⟩, paid⟩

theorem Covered.stop (covered : Covered F T k x spent b y) (stopped : F.next x = none) :
    ∃ m y', F.run m y = some y' ∧ F.next y' = none ∧ F.seen y' = F.seen y := by
  obtain ⟨j, k₁, x₁, walk⟩ := covered.walking
  obtain rfl : x₁ = x := by
    have ran := walk.ran
    rcases j with _ | j
    · exact (Option.some.inj ran).symm
    · rw [Machine.run_stopped stopped] at ran
      cases ran
  exact walk.goes.stop stopped

variable (F) (T) in
/-- In the beginning, with `b` units in the account. -/
theorem Covered.start (x : X) (b : ℕ) : Covered F T b x 0 b x :=
  .inr ⟨rfl, 0, 0, x, rfl, rfl, .refl F x, nofun, by omega⟩

end Why

/-! ## A machine that goes on for another, and makes attempts -/

section Attempts

variable {s : ℕ} {R : ℕ → A → X → Prop} {T : Tariff}

/-- What `M` does between `a` and `a'` is at least one step of `F`, and not only something in
between that nobody sees. -/
def Advances (F : Machine X V) (s : ℕ) (R : ℕ → A → X → Prop) (a a' : A) : Prop :=
  ∀ ⦃κ x⦄, R κ a x →
    ∃ c x' κ', 0 < c ∧ F.run c x = some x' ∧ R κ' a' x' ∧ κ' + 1 ≤ κ + s * c

variable (F M s R T) in
/-- **What a machine with an account may do in one unit of time**, if without the account it is `M`,
and goes on for `F` by the relation `R`. -/
inductive WithAccount.Goes : WithAccount A → WithAccount A → Prop
  /-- It goes on with the step that it is in. -/
  | busy {a : A} {left : ℕ} {b : ℤ} : Goes ⟨a, left + 1, 0, b⟩ ⟨a, left, 0, b⟩
  /-- It makes a step of `M`. If there was an attempt, it is given up, and all that it has used is
  taken out of the account. -/
  | step {a a' : A} {left spent : ℕ} {b : ℤ} : M.next a = some a' → left + 1 ≤ T.step →
      Goes ⟨a, 0, spent, b⟩ ⟨a', left, 0, b - spent⟩
  /-- Such a step puts something into the account if it is a step of `F`, too. -/
  | fills {a a' : A} {left spent : ℕ} {b : ℤ} : M.next a = some a' → left + 1 ≤ T.step →
      Advances F s R a a' → Goes ⟨a, 0, spent, b⟩ ⟨a', left, 0, b - spent + T.share⟩
  /-- It begins an attempt or goes on with it. The account holds what has been copied, and `F` would
  have to make `n` steps before anything is seen. -/
  | tries {a : A} {spent copied : ℕ} {b : ℤ} : (copied : ℤ) ≤ b →
      (∀ ⦃κ x⦄, R κ a x → ∃ n, F.Still n x ∧ spent < T.pace * n + copied) →
        Goes ⟨a, 0, spent, b⟩ ⟨a, 0, spent + 1, b⟩
  /-- The attempt has found where `F` will be. What was copied is taken out, and the shares of
  `saved` steps are put in, if as many steps of `F` are saved. The state that is found may bring `d`
  units of new credit. -/
  | taken {a a' : A} {spent copied saved : ℕ} {b : ℤ} : (copied : ℤ) ≤ b →
      (∀ ⦃κ x⦄, R κ a x → ∃ n x' κ' d, F.Saves n x x' ∧ saved ≤ n ∧ R κ' a' x' ∧ κ' ≤ κ + d ∧
        spent + T.step * d < T.pace * n + copied) →
          Goes ⟨a, 0, spent, b⟩ ⟨a', 0, 0, b - copied + (T.share * saved : ℕ)⟩

/-- **The relation behind the account**: the state of `M` stands for a state of `F`, and from there
on it is as if `F` made the attempts. -/
def Covers (F : Machine X V) (T : Tariff) (s : ℕ) (R : ℕ → A → X → Prop) (k : ℕ)
    (z : WithAccount A) (y : X) : Prop :=
  ∃ κ x k₀, R κ z.place x ∧ Covered F (T.scaled s) k₀ x z.spent z.balance y ∧
    z.left + T.step * κ + k₀ ≤ k

variable {k : ℕ} {z z' : WithAccount A} {y : X}

theorem Covers.next (sim : Simulates M F s R) (onward : F.Onward) (covers : Covers F T s R k z y)
    (goes : z.Goes F M s R T z') :
    ∃ m y' k', F.run m y = some y' ∧ Covers F T s R k' z' y' ∧
      k' + 1 ≤ k + (T.scaled s).factor * m := by
  obtain ⟨κ, x, k₀, related, covered, enough⟩ := covers
  /- A step of `M` that is `c` steps of `F`. -/
  have walks : ∀ {a' : A} {left c κ' : ℕ} {x' : X} {b' : ℤ}, left + 1 ≤ T.step →
      F.run c x = some x' → R κ' a' x' → κ' + 1 ≤ κ + s * c →
        b' ≤ z.balance - z.spent + (T.share * c : ℕ) →
          ∃ m y' k', F.run m y = some y' ∧ Covers F T s R k' ⟨a', left, 0, b'⟩ y' ∧
            k' + 1 ≤ k + (T.scaled s).factor * m := by
    intro a' left c κ' x' b' cost ran related' paid less
    obtain ⟨m, y', k', ranY, covered', paid'⟩ := covered.run onward ran less
    refine ⟨m, y', left + T.step * κ' + k', ranY, ⟨κ', x', k', related', covered', le_rfl⟩, ?_⟩
    have scaled := Nat.mul_le_mul_left T.step paid
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm T.step s] at scaled
    change k' + s * T.step * c ≤ _ at paid'
    omega
  cases goes with
  | busy =>
      dsimp only at enough
      exact ⟨0, y, k - 1, rfl, ⟨κ, x, k₀, related, covered, by
        dsimp only
        omega⟩, by omega⟩
  | step one cost =>
      obtain ⟨c, x', κ', ran, related', paid⟩ := sim.next related one
      exact walks cost ran related' paid (by
        dsimp only
        omega)
  | fills one cost advances =>
      obtain ⟨c, x', κ', positive, ran, related', paid⟩ := advances related
      have more : T.share * 1 ≤ T.share * c := Nat.mul_le_mul_left _ positive
      exact walks cost ran related' paid (by
        dsimp only
        omega)
  | @tries a spent copied b may still =>
      obtain ⟨n, still, worth⟩ := still related
      have here : Covered F (T.scaled s) k₀ x spent b y := covered
      obtain ⟨J, k₁, x₁, now⟩ := here.trying (by omega)
      obtain ⟨m, y', k', J', k₂, x₂, ran, now', paid⟩ := now.goOn onward may still worth
      dsimp only at enough
      exact ⟨m, y', T.step * κ + k', ran, ⟨κ, x, k', related,
        .inl ⟨by
          dsimp only
          omega, J', k₂, x₂, now'⟩, by
          dsimp only
          omega⟩, by omega⟩
  | @taken a a' spent copied saved b may saves =>
      obtain ⟨n, x', κ', d, saves, earned, related', credit, worth⟩ := saves related
      have here : Covered F (T.scaled s) k₀ x spent b y := covered
      obtain ⟨J, k₁, x₁, now⟩ := here.trying (by omega)
      obtain ⟨m, y', k', k₂, ran, walk, paid⟩ := now.taken may saves earned worth
      have scaled := Nat.mul_le_mul_left T.step credit
      rw [Nat.mul_add] at scaled
      dsimp only at enough
      exact ⟨m, y', T.step * κ' + k', ran, ⟨κ', x', k', related', .inr ⟨rfl, 0, k₂, _, walk⟩, by
        dsimp only
        omega⟩, by omega⟩

theorem Covers.seen (sim : Simulates M F s R) (covers : Covers F T s R k z y) :
    M.seen z.place = F.seen y :=
  let ⟨_, _, _, related, covered, _⟩ := covers
  (sim.seen related).trans covered.seen

theorem Covers.stop (sim : Simulates M F s R) (onward : F.Onward) (covers : Covers F T s R k z y)
    (stopped : M.next z.place = none) :
    ∃ m y', F.run m y = some y' ∧ F.next y' = none ∧ F.seen y' = F.seen y := by
  obtain ⟨κ, x, k₀, related, covered, -⟩ := covers
  obtain ⟨c, x', ran, stoppedF, same⟩ := sim.stop related stopped
  obtain ⟨m, y', k', ran', covered', -⟩ := covered.run onward ran le_rfl
  obtain ⟨m', y'', ran'', stopped', same'⟩ := covered'.stop stoppedF
  exact ⟨m + m', y'', Machine.run_trans ran' ran'', stopped',
    same'.trans (covered'.seen.symm.trans (same.trans covered.seen))⟩

/-- In the beginning, with `b` units in the account. -/
theorem Covers.start {κ : ℕ} {a : A} {x : X} (related : R κ a x) (b : ℕ) :
    Covers F T s R (b + T.step * κ) ⟨a, 0, 0, b⟩ x :=
  ⟨κ, x, b, related, .start .., by
    dsimp only
    omega⟩

/-- **Attempts on credit.** Let `M` go on for `F`, by a simulation in which each step of `F` pays
for `s` steps of `M`. A machine that makes attempts beside the steps of `M`, and does in each unit
of time one of the things that the account allows, goes on for `F`, too, in the same time but for
the factor `pace + share + s * step` and what the account holds in the beginning. `stands` reads its
states, which may hold anything else that it needs to decide what to do, and `P` is any fact about
them that it keeps. -/
theorem Simulates.with_attempts {Z : Type w'} {F' : Machine Z V} {P : Z → Prop}
    {stands : Z → WithAccount A} (sim : Simulates M F s R) (onward : F.Onward)
    (seen : ∀ {z}, P z → F'.seen z = M.seen (stands z).place)
    (next : ∀ {z z'}, P z → F'.next z = some z' → P z' ∧ (stands z).Goes F M s R T (stands z'))
    (stop : ∀ {z}, P z → F'.next z = none → M.next (stands z).place = none) :
    Simulates F' F (T.scaled s).factor fun k z y => P z ∧ Covers F T s R k (stands z) y where
  seen := fun ⟨holds, covers⟩ => (seen holds).trans (covers.seen sim)
  next := by
    rintro k z y z' ⟨holds, covers⟩ one
    obtain ⟨holds', goes⟩ := next holds one
    obtain ⟨m, y', k', ran, covers', paid⟩ := covers.next sim onward goes
    exact ⟨m, y', k', ran, ⟨holds', covers'⟩, paid⟩
  stop := fun ⟨holds, covers⟩ stopped => covers.stop sim onward (stop holds stopped)

/-! ## A machine that keeps the account -/

/-- An attempt. After `i` units of time it has copied `copied i`. After `work` units it has found a
state from which the machine may go on, and says how many steps this saves at least; or it has found
nothing. Or it goes on forever, with `work = ⊤`; nobody can know this when it begins. -/
structure Attempt (A : Type w) where
  work : ℕ∞
  copied : ℕ → ℕ
  result : Option (A × ℕ)

/-- **When an attempt at the state `a` is right**: it uses its time only on copying, and on steps
that would have to be made anyway before anything is seen; and what it finds stands for a state from
which `F` does the same and is not later, and as many steps are saved as it says. `P` is a fact that
has to hold there, too. -/
structure Attempt.Right (F : Machine X V) (T : Tariff) (R : ℕ → A → X → Prop) (P : A → Prop) (a : A)
    (t : Attempt A) : Prop where
  inTime : ∀ ⦃i : ℕ⦄, i < t.work → ∀ ⦃κ x⦄, R κ a x →
    ∃ n, F.Still n x ∧ i < T.pace * n + t.copied (i + 1)
  found : ∀ ⦃i : ℕ⦄, t.work = i → ∀ ⦃a' saved⦄, t.result = some (a', saved) →
    P a' ∧ ∀ ⦃κ x⦄, R κ a x → ∃ n x' κ' d, F.Saves n x x' ∧ saved ≤ n ∧ R κ' a' x' ∧ κ' ≤ κ + d ∧
      i + T.step * d < T.pace * n + t.copied (i + 1)

/-- A step of `M`, from a state in which an attempt may have been given up. -/
def WithAccount.steps (M : Machine A V) (T : Tariff) (fills : A → Bool) (z : WithAccount A) :
    Option (WithAccount A) :=
  (M.next z.place).map fun a =>
    ⟨a, T.step - 1, 0, z.balance - z.spent + cond (fills z.place) (T.share : ℤ) 0⟩

/-- **The machine that makes the attempts of a plan beside the steps of `M`.** Before each unit of
time of an attempt it asks whether the account holds what will then have been copied. If it does
not, the attempt is given up. `fills` says which steps of `M` put something into the account. An
attempt that has found something puts in the shares of the steps that it has saved. -/
def Machine.trying (M : Machine A V) (T : Tariff) (fills : A → Bool) (allowed : ℤ → ℕ → Bool)
    (plan : A → Option (Attempt A)) : Machine (WithAccount A) V where
  next z :=
    match z.left, (plan z.place).filter fun t => allowed z.balance (t.copied (z.spent + 1)) with
    | left + 1, _ => some ⟨z.place, left, z.spent, z.balance⟩
    | 0, none => z.steps M T fills
    | 0, some t =>
        if z.spent < t.work then some ⟨z.place, 0, z.spent + 1, z.balance⟩
        else match t.result with
          | none => z.steps M T fills
          | some (a, saved) =>
              some ⟨a, 0, 0, z.balance - t.copied (z.spent + 1) + (T.share * saved : ℕ)⟩
  seen z := M.seen z.place

section Plans

variable {P : A → Prop} {fills : A → Bool} {allowed : ℤ → ℕ → Bool} {plan : A → Option (Attempt A)}

variable (plan) in
/-- No attempt is going on, or the one that the plan makes here, and it has not used more than its
time. -/
def WithAccount.Follows (z : WithAccount A) : Prop :=
  z.spent = 0 ∨ z.left = 0 ∧ ∃ t, plan z.place = some t ∧ z.spent ≤ t.work

/-- If an attempt goes on after `i` units, it takes one more. -/
theorem succ_le_work {i : ℕ} {work : ℕ∞} (more : i < work) : (i + 1 : ℕ) ≤ work := by
  cases work with
  | top => exact le_top
  | coe w => exact Nat.cast_le.mpr (Nat.cast_lt.mp more)

theorem WithAccount.steps_goes (kept : M.Keeps P) (positive : 0 < T.step)
    (filled : ∀ {a a'}, P a → fills a = true → M.next a = some a' → Advances F s R a a') {a : A}
    (now : P a) {spent : ℕ} {b : ℤ} {z' : WithAccount A}
    (one : (⟨a, 0, spent, b⟩ : WithAccount A).steps M T fills = some z') :
    (P z'.place ∧ z'.Follows plan) ∧ (⟨a, 0, spent, b⟩ : WithAccount A).Goes F M s R T z' := by
  obtain ⟨a', moved, rfl⟩ := Option.map_eq_some_iff.mp one
  refine ⟨⟨kept now moved, .inl rfl⟩, ?_⟩
  cases full : fills a with
  | true => exact .fills moved (by omega) (filled now full moved)
  | false =>
      have goes : Goes F M s R T ⟨a, 0, spent, b⟩ ⟨a', T.step - 1, 0, b - spent⟩ :=
        .step moved (by omega)
      rw [← add_zero (b - (spent : ℤ))] at goes
      exact goes

/-- **What the machine does in one unit of time, the account allows**, if the plan is right. -/
theorem trying_goes (kept : M.Keeps P) (positive : 0 < T.step)
    (holds : ∀ {b c}, allowed b c = true → (c : ℤ) ≤ b)
    (filled : ∀ {a a'}, P a → fills a = true → M.next a = some a' → Advances F s R a a')
    (right : ∀ {a t}, P a → plan a = some t → t.Right F T R P a) {z z' : WithAccount A}
    (now : P z.place) (follows : z.Follows plan)
    (one : (M.trying T fills allowed plan).next z = some z') :
    (P z'.place ∧ z'.Follows plan) ∧ z.Goes F M s R T z' := by
  obtain ⟨a, left, spent, b⟩ := z
  dsimp only at now
  simp only [Machine.trying] at one
  split at one
  · obtain rfl := Option.some.inj one
    obtain rfl : spent = 0 := follows.resolve_right fun busy => Nat.succ_ne_zero _ busy.1
    exact ⟨⟨now, .inl rfl⟩, .busy⟩
  · exact WithAccount.steps_goes kept positive filled now one
  · next t chosen =>
      obtain ⟨planned, may⟩ := Option.filter_eq_some_iff.mp chosen
      have enough := holds may
      have right := right now planned
      have inTime : spent ≤ t.work := by
        rcases follows with none | ⟨-, t', same, le⟩
        · rw [show spent = 0 from none, Nat.cast_zero]
          exact zero_le
        · obtain rfl := Option.some.inj (planned.symm.trans same)
          exact le
      split at one
      · next more =>
          obtain rfl := Option.some.inj one
          exact ⟨⟨now, .inr ⟨rfl, _, planned, succ_le_work more⟩⟩,
            .tries enough (right.inTime more)⟩
      · next ended =>
          split at one
          · exact WithAccount.steps_goes kept positive filled now one
          · next a' saved same =>
              obtain rfl := Option.some.inj one
              obtain ⟨there, saves⟩ := right.found (le_antisymm (not_lt.mp ended) inTime) same
              exact ⟨⟨there, .inl rfl⟩, .taken enough saves⟩

/-- It stops only where `M` stops. -/
theorem trying_stops {z : WithAccount A}
    (stopped : (M.trying T fills allowed plan).next z = none) : M.next z.place = none := by
  obtain ⟨a, left, spent, b⟩ := z
  have none_left : ∀ {z : WithAccount A}, z.steps M T fills = none → M.next z.place = none :=
    fun stopped => Option.map_eq_none_iff.mp stopped
  simp only [Machine.trying] at stopped
  split at stopped
  · cases stopped
  · exact none_left stopped
  · split at stopped
    · cases stopped
    · split at stopped
      · exact none_left stopped
      · cases stopped

/-- **A plan that is right may be followed as far as the account allows it.** The machine does the
same as `F`, and is not slower than by the factor `pace + share + s * step` and by what the account
holds in the beginning. The plan may use any fact `P` that `M` keeps. -/
theorem trying_simulates (sim : Simulates M F s R) (onward : F.Onward) (kept : M.Keeps P)
    (positive : 0 < T.step) (holds : ∀ {b c}, allowed b c = true → (c : ℤ) ≤ b)
    (filled : ∀ {a a'}, P a → fills a = true → M.next a = some a' → Advances F s R a a')
    (right : ∀ {a t}, P a → plan a = some t → t.Right F T R P a) :
    Simulates (M.trying T fills allowed plan) F (T.scaled s).factor fun k z y =>
      (P z.place ∧ z.Follows plan) ∧ Covers F T s R k z y :=
  sim.with_attempts (stands := id) onward (fun _ => rfl)
    (fun ⟨now, follows⟩ one => trying_goes kept positive holds filled right now follows one)
      fun _ stopped => trying_stops stopped

/-- When `F` stops after `m` steps, the machine with attempts stops, too, having shown the same,
after at most `(pace + share + s * step) * m` units, what the account holds in the beginning, and
the credit with which `M` began. -/
theorem trying_ends_within (sim : Simulates M F s R) (onward : F.Onward) (kept : M.Keeps P)
    (positive : 0 < T.step) (holds : ∀ {b c}, allowed b c = true → (c : ℤ) ≤ b)
    (filled : ∀ {a a'}, P a → fills a = true → M.next a = some a' → Advances F s R a a')
    (right : ∀ {a t}, P a → plan a = some t → t.Right F T R P a) {κ m : ℕ} {a : A} {x x' : X}
    (now : P a) (related : R κ a x) (ran : F.run m x = some x') (stopped : F.next x' = none)
    (b : ℕ) :
    ∃ n ≤ b + T.step * κ + (T.scaled s).factor * m, ∃ z,
      (M.trying T fills allowed plan).run n ⟨a, 0, 0, b⟩ = some z ∧
        (M.trying T fills allowed plan).next z = none ∧ M.seen z.place = F.seen x' :=
  (trying_simulates sim onward kept positive holds filled right).ends_within
    ⟨⟨now, .inl rfl⟩, Covers.start related b⟩ ran stopped

/-- An attempt that is allowed takes its time. -/
theorem trying_spends {a : A} {t : Attempt A} {b : ℤ} (planned : plan a = some t) {i j : ℕ}
    (may : ∀ i' < i + j, allowed b (t.copied (i' + 1)) = true) (le : (i + j : ℕ) ≤ t.work) :
    (M.trying T fills allowed plan).run j ⟨a, 0, i, b⟩ = some ⟨a, 0, i + j, b⟩ := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
      have chosen : (plan a).filter (fun t => allowed b (t.copied (i + 1))) = some t :=
        Option.filter_eq_some_iff.mpr ⟨planned, may i (by omega)⟩
      have one : (M.trying T fills allowed plan).next ⟨a, 0, i, b⟩ = some ⟨a, 0, i + 1, b⟩ := by
        simp only [Machine.trying, chosen]
        exact ite_eq_left (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) le)
      rw [Machine.run_succ, one, show i + (j + 1) = i + 1 + j by omega]
      exact ih (fun i' less => may i' (by omega)) (by rwa [show i + 1 + j = i + (j + 1) by omega])

end Plans

/-! ### A machine that remembers -/

section Memory

variable {N : Type*} {P : A → Prop} {fills : A → Bool} {allowed : N → ℤ → ℕ → Bool}
  {plan : N → A → Option (Attempt A)} {learn : N → WithAccount A → WithAccount A → N}

variable (M T fills allowed plan learn) in
/-- **The machine with a memory.** What is tried, and how much the account has to hold for it, may
depend on all that has happened before: which attempts have failed at this place, how much they
would have needed, how long they took. `learn` says what is remembered after each step and at the
end of each attempt. While an attempt is going on, the memory stays as it is. -/
def Machine.remembering : Machine (WithAccount A × N) V where
  next z := ((M.trying T fills (allowed z.2) (plan z.2)).next z.1).map fun z' =>
    (z', if z'.spent = 0 then learn z.2 z.1 z' else z.2)
  seen z := M.seen z.1.place

/-- **Plans that are right may be followed as far as the account allows it, whatever is
remembered.** The machine does the same as `F`, in the same time as without a memory. -/
theorem remembering_simulates (sim : Simulates M F s R) (onward : F.Onward) (kept : M.Keeps P)
    (positive : 0 < T.step) (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (filled : ∀ {a a'}, P a → fills a = true → M.next a = some a' → Advances F s R a a')
    (right : ∀ {n a t}, P a → plan n a = some t → t.Right F T R P a) :
    Simulates (M.remembering T fills allowed plan learn) F (T.scaled s).factor fun k z y =>
      (P z.1.place ∧ z.1.Follows (plan z.2)) ∧ Covers F T s R k z.1 y := by
  refine sim.with_attempts (stands := Prod.fst) onward (fun _ => rfl) ?_ ?_
  · rintro ⟨z, n⟩ _ ⟨now, follows⟩ one
    obtain ⟨z', step, rfl⟩ := Option.map_eq_some_iff.mp one
    obtain ⟨⟨there, follows'⟩, goes⟩ :=
      trying_goes kept positive holds filled right now follows step
    refine ⟨⟨there, ?_⟩, goes⟩
    dsimp only
    split
    · next ended => exact .inl ended
    · exact follows'
  · rintro ⟨z, n⟩ - stopped
    exact trying_stops (Option.map_eq_none_iff.mp stopped)

end Memory

end Attempts

/-! ### Attempts beside the steps of the machine itself -/

section Itself

variable {T : Tariff} {P : X → Prop} {allowed : ℤ → ℕ → Bool} {plan : X → Option (Attempt X)}

/-- For the machine itself, an attempt is right if it finds only what is so, and uses its time only
on copying and on steps that have to be made. -/
theorem Attempt.Right.of_self {x : X} {t : Attempt X}
    (inTime : ∀ i : ℕ, i < t.work → ∃ n, F.Still n x ∧ i < T.pace * n + t.copied (i + 1))
    (found : ∀ i : ℕ, t.work = i → ∀ x' saved, t.result = some (x', saved) →
      P x' ∧ ∃ n, F.Saves n x x' ∧ saved ≤ n ∧ i < T.pace * n + t.copied (i + 1)) :
    t.Right F T (fun _ a x => a = x) P x where
  inTime := by
    rintro i more κ _ rfl
    exact inTime i more
  found i ended x' saved same := by
    obtain ⟨there, n, saves, earned, worth⟩ := found i ended x' saved same
    refine ⟨there, ?_⟩
    rintro κ _ rfl
    exact ⟨n, x', κ, 0, saves, earned, rfl, le_rfl, by rwa [Nat.mul_zero, Nat.add_zero]⟩

theorem factor_scaled_one : (T.scaled 1).factor = T.factor :=
  congrArg (T.pace + T.share + ·) (Nat.one_mul T.step)

/-- For the machine itself, every step is one of its steps. -/
theorem advances_self {x x' : X} (one : F.next x = some x') :
    Advances F 1 (fun _ a x => a = x) x x' := by
  rintro κ _ rfl
  exact ⟨1, x', κ, Nat.one_pos, (Machine.run_one ..).trans one, rfl, by omega⟩

/-- **A machine may make attempts beside its own steps**, by any plan that is right, as far as the
account allows it. Each step puts something into the account. The machine does the same as without
attempts, and is not slower than by the factor `pace + share + step` and by what the account holds
in the beginning. -/
theorem trying_simulates_self (onward : F.Onward) (kept : F.Keeps P) (positive : 0 < T.step)
    (holds : ∀ {b c}, allowed b c = true → (c : ℤ) ≤ b)
    (right : ∀ {x t}, P x → plan x = some t → t.Right F T (fun _ a x => a = x) P x) :
    Simulates (F.trying T (fun _ => true) allowed plan) F T.factor fun k z y =>
      (P z.place ∧ z.Follows plan) ∧ Covers F T 1 (fun _ a x => a = x) k z y :=
  factor_scaled_one (T := T) ▸ trying_simulates (fills := fun _ => true) (Simulates.refl F) onward
    kept positive holds (fun _ _ one => advances_self one) right

/-- The same with a memory. -/
theorem remembering_simulates_self {N : Type*} {allowed : N → ℤ → ℕ → Bool}
    {plan : N → X → Option (Attempt X)} {learn : N → WithAccount X → WithAccount X → N}
    (onward : F.Onward) (kept : F.Keeps P) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (right : ∀ {n x t}, P x → plan n x = some t → t.Right F T (fun _ a x => a = x) P x) :
    Simulates (F.remembering T (fun _ => true) allowed plan learn) F T.factor fun k z y =>
      (P z.1.place ∧ z.1.Follows (plan z.2)) ∧ Covers F T 1 (fun _ a x => a = x) k z.1 y :=
  factor_scaled_one (T := T) ▸ remembering_simulates (fills := fun _ => true) (Simulates.refl F)
    onward kept positive holds (fun _ _ one => advances_self one) right

/-- When the machine stops after `m` steps, the machine with attempts stops, too, having shown the
same, after at most `T.factor * m` units and what the account holds in the beginning. -/
theorem trying_ends_within_self (onward : F.Onward) (kept : F.Keeps P) (positive : 0 < T.step)
    (holds : ∀ {b c}, allowed b c = true → (c : ℤ) ≤ b)
    (right : ∀ {x t}, P x → plan x = some t → t.Right F T (fun _ a x => a = x) P x) {m : ℕ}
    {x x' : X} (now : P x) (ran : F.run m x = some x') (stopped : F.next x' = none) (b : ℕ) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (F.trying T (fun _ => true) allowed plan).run n ⟨x, 0, 0, b⟩ = some z ∧
        (F.trying T (fun _ => true) allowed plan).next z = none ∧ F.seen z.place = F.seen x' :=
  (trying_simulates_self onward kept positive holds right).ends_within
    ⟨⟨now, .inl rfl⟩, Covers.start (κ := 0) rfl b⟩ ran stopped

end Itself

/-! ## What the account is good for

One machine that makes `n` steps and shows nothing before it stops, and three plans for it. All are
right. With the look at the account the machine that follows them needs at most `3 * n` units and
the constant. Without it, two of them need more than any factor and any constant. The third one
earns at least what it copies, and is never refused. -/

namespace Examples

/-- A loop that shows nothing: `p(N) :- N > 0, M is N - 1, p(M).` -/
def countdown : Machine ℕ Unit where
  next
    | 0 => none
    | n + 1 => some n
  seen _ := ()

/-- One unit for everything. -/
def even : Tariff := ⟨1, 1, 1, le_rfl⟩

/-- An attempt goes on only while the account holds what it copies. -/
def careful (b : ℤ) (copied : ℕ) : Bool := decide ((copied : ℤ) ≤ b)

/-- And none is begun before the account holds `enough`. -/
def patient (enough : ℕ) (b : ℤ) (copied : ℕ) : Bool :=
  decide ((copied : ℤ) ≤ b ∧ (enough : ℤ) ≤ b)

/-- Nobody looks at the account. -/
def eager (_ : ℤ) (_ : ℕ) : Bool := true

/-- **Every attempt is lost.** It runs through the whole loop, and finds something at the bottom
that it cannot do. -/
def lost : ℕ → Option (Attempt ℕ)
  | 0 => none
  | n + 1 => some ⟨(n + 1 : ℕ), fun _ => 0, none⟩

/-- **Every attempt copies a list of the length `L`**, one cell after the other, to save one step:
`first([H|_], H)`, called in a loop with one long list. It says that it has saved `claimed`
steps. -/
def copying (L claimed : ℕ) : ℕ → Option (Attempt ℕ)
  | 0 => none
  | n + 1 => some ⟨L, fun i => min i L, some (n, claimed)⟩

/-- **Every attempt copies a list of the length `L` and then walks through it**: `member/2` as a
condition, called in a loop with one long list. The call and the walk are `L + 1` steps, and these
are saved. -/
def walking (L n : ℕ) : Option (Attempt ℕ) :=
  if L < n then some ⟨(2 * L : ℕ), fun i => min i L, some (n - (L + 1), L + 1)⟩ else none

/-- The loop, with the attempts of a plan. -/
abbrev counting (allowed : ℤ → ℕ → Bool) (plan : ℕ → Option (Attempt ℕ)) :
    Machine (WithAccount ℕ) Unit :=
  countdown.trying even (fun _ => true) allowed plan

theorem countdown_run (n m : ℕ) : countdown.run n (n + m) = some m := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
      rw [show n + 1 + m = n + m + 1 by omega]
      exact ih

theorem countdown_onward : countdown.Onward := fun _ _ _ _ _ _ _ _ => rfl

theorem countdown_keeps (N : ℕ) : countdown.Keeps (· ≤ N) := by
  rintro (_ | n) x' le one
  · cases one
  · obtain rfl := Option.some.inj one
    exact (Nat.le_succ n).trans le

theorem lost_right {N n : ℕ} {t : Attempt ℕ} (planned : lost n = some t) :
    t.Right countdown even (fun _ a x => a = x) (· ≤ N) n := by
  cases n with
  | zero => cases planned
  | succ n =>
      obtain rfl := Option.some.inj planned
      refine .of_self (fun i more => ⟨n + 1, ⟨n + 1, 0, le_rfl, countdown_run (n + 1) 0, rfl⟩, ?_⟩)
        fun _ _ _ _ found => nomatch found
      exact (Nat.cast_lt.mp more).trans_eq (Nat.one_mul _).symm

/-- It is right as long as it does not claim more than the step that it saves. -/
theorem copying_right {L claimed N n : ℕ} {t : Attempt ℕ} (honest : claimed ≤ 1) (le : n ≤ N)
    (planned : copying L claimed n = some t) :
    t.Right countdown even (fun _ a x => a = x) (· ≤ N) n := by
  cases n with
  | zero => cases planned
  | succ n =>
      obtain rfl := Option.some.inj planned
      refine .of_self (fun i more => ⟨0, .zero _, ?_⟩) fun i ended x' saved same => ?_
      · have less : i < L := Nat.cast_lt.mp more
        dsimp only
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
        have equal : L = i := Nat.cast_injective ended
        refine ⟨(Nat.le_succ n).trans le, 1, .of_run ((Machine.run_one ..).trans rfl) rfl, honest,
          ?_⟩
        change i < 1 * 1 + min (i + 1) L
        omega

theorem walking_right {L N n : ℕ} {t : Attempt ℕ} (le : n ≤ N) (planned : walking L n = some t) :
    t.Right countdown even (fun _ a x => a = x) (· ≤ N) n := by
  unfold walking at planned
  split at planned
  · next more =>
      obtain rfl := Option.some.inj planned
      obtain ⟨r, rfl⟩ : ∃ r, n = L + 1 + r := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt more)
      have ran := countdown_run (L + 1) r
      refine .of_self (fun i before => ⟨L + 1, ⟨L + 1, r, le_rfl, ran, rfl⟩, ?_⟩)
        fun i ended x' saved same => ?_
      · have less : i < 2 * L := Nat.cast_lt.mp before
        change i < 1 * (L + 1) + min (i + 1) L
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
        have equal : 2 * L = i := Nat.cast_injective ended
        rw [Nat.add_sub_cancel_left]
        refine ⟨by omega, L + 1, .of_run ran rfl, le_rfl, ?_⟩
        change i < 1 * (L + 1) + min (i + 1) L
        omega
  · cases planned

/-- With the look at the account, the attempts that are lost cost little. -/
theorem lost_attempts_within (n b : ℕ) :
    ∃ m ≤ b + 3 * n, ∃ z, (counting careful lost).run m ⟨n, 0, 0, b⟩ = some z ∧
      (counting careful lost).next z = none := by
  obtain ⟨m, le, z, ran, stopped, -⟩ := trying_ends_within_self (T := even) (allowed := careful)
    countdown_onward (countdown_keeps n) Nat.one_pos of_decide_eq_true (fun _ => lost_right)
      le_rfl (countdown_run n 0) rfl b
  exact ⟨m, le, z, ran, stopped⟩

/-- With the look at the account, copying costs little. An attempt that finds what it looks for
takes `L + 1` units, so there is time for at most `(b + 3 * n) / (L + 1)` of them in a loop with `n`
calls. -/
theorem copies_within (L n b : ℕ) :
    ∃ m ≤ b + 3 * n, ∃ z, (counting careful (copying L 1)).run m ⟨n, 0, 0, b⟩ = some z ∧
      (counting careful (copying L 1)).next z = none := by
  obtain ⟨m, le, z, ran, stopped, -⟩ := trying_ends_within_self (T := even) (allowed := careful)
    countdown_onward (countdown_keeps n) Nat.one_pos of_decide_eq_true
      (copying_right (L := L) le_rfl) le_rfl (countdown_run n 0) rfl b
  exact ⟨m, le, z, ran, stopped⟩

/-! ### Who walks through what he has copied -/

/-- Each call leaves in the account at least what it has found there. -/
theorem walks_go {allowed : ℤ → ℕ → Bool} {L : ℕ} {b : ℤ}
    (may : ∀ b', b ≤ b' → ∀ i, allowed b' (min i L) = true) (q : ℕ) :
    (counting allowed (walking L)).run (q * (2 * L + 1)) ⟨q * (L + 1), 0, 0, b⟩ =
      some ⟨0, 0, 0, b + q⟩ := by
  induction q generalizing b with
  | zero =>
      rw [Nat.zero_mul, Nat.zero_mul, Nat.cast_zero, add_zero]
      rfl
  | succ q ih =>
      have planned : walking L (L + 1 + q * (L + 1)) =
          some ⟨(2 * L : ℕ), fun i => min i L, some (q * (L + 1), L + 1)⟩ := by
        unfold walking
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      have spends : (counting allowed (walking L)).run (2 * L) ⟨L + 1 + q * (L + 1), 0, 0, b⟩ =
          some ⟨L + 1 + q * (L + 1), 0, 0 + 2 * L, b⟩ :=
        trying_spends planned (fun _ _ => may b le_rfl _) (Nat.cast_le.mpr (Nat.zero_add _).le)
      have found : (counting allowed (walking L)).next ⟨L + 1 + q * (L + 1), 0, 0 + 2 * L, b⟩ =
          some ⟨q * (L + 1), 0, 0, b + 1⟩ := by
        have chosen : (walking L (L + 1 + q * (L + 1))).filter
            (fun t => allowed b (t.copied (2 * L + 1))) =
              some ⟨(2 * L : ℕ), fun i => min i L, some (q * (L + 1), L + 1)⟩ :=
          Option.filter_eq_some_iff.mpr ⟨planned, may b le_rfl _⟩
        rw [Nat.zero_add]
        simp only [Machine.trying, chosen]
        rw [ite_eq_right (lt_irrefl _), Nat.min_eq_right (by omega)]
        have earned : ((even.share * (L + 1) : ℕ) : ℤ) = L + 1 := by
          change ((1 * (L + 1) : ℕ) : ℤ) = _
          push_cast
          ring
        rw [earned, ← add_assoc, sub_add_cancel]
      have whole := Machine.run_trans (Machine.run_trans spends ((Machine.run_one ..).trans found))
        (ih fun b' more => may b' (by omega))
      rw [show (q + 1) * (2 * L + 1) = 2 * L + 1 + q * (2 * L + 1) by ring,
        show (q + 1) * (L + 1) = L + 1 + q * (L + 1) by ring,
        show b + ((q + 1 : ℕ) : ℤ) = b + 1 + q by push_cast; ring]
      exact whole

/-- **Whoever walks through what he has copied is never refused**, once the account holds the list.
In a loop of `q` calls every call is saved, and the machine makes no step of its own. -/
theorem walks_never_refused {L : ℕ} {b : ℤ} (holds : (L : ℤ) ≤ b) (q : ℕ) :
    (counting careful (walking L)).run (q * (2 * L + 1)) ⟨q * (L + 1), 0, 0, b⟩ =
      some ⟨0, 0, 0, b + q⟩ :=
  walks_go (fun _ more i => decide_eq_true
    ((Int.ofNat_le.mpr (Nat.min_le_right i L)).trans (holds.trans more))) q

/-- **But an account that is emptied again and again never grows.** Whoever begins to copy without
knowing whether the account holds all of it loses what was there. If one unit is left in it, no list
of two cells is ever copied to its end, however long the loop is. -/
theorem walks_starve {L n : ℕ} (two : 2 ≤ L) (more : L ≤ n) (d : ℕ) :
    (counting careful (walking L)).run (2 * d) ⟨n + d, 0, 0, 1⟩ = some ⟨n, 0, 0, 1⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have planned : walking L (n + d + 1) =
          some ⟨(2 * L : ℕ), fun i => min i L, some (n + d + 1 - (L + 1), L + 1)⟩ :=
        ite_eq_left (by omega)
      have begins : (counting careful (walking L)).run 1 ⟨n + d + 1, 0, 0, 1⟩ =
          some ⟨n + d + 1, 0, 0 + 1, 1⟩ :=
        trying_spends planned (fun i less => decide_eq_true (by dsimp only; omega))
          (Nat.cast_le.mpr (by omega))
      have refused : (counting careful (walking L)).next ⟨n + d + 1, 0, 0 + 1, 1⟩ =
          some ⟨n + d, 0, 0, 1⟩ := by
        have none_left : (walking L (n + d + 1)).filter
            (fun t => careful 1 (t.copied (0 + 1 + 1))) = none := by
          rw [planned, Option.filter_some]
          exact ite_eq_right fun holds => by
            have := of_decide_eq_true holds
            dsimp only at this
            omega
        simp only [Machine.trying, none_left]
        simp [WithAccount.steps, countdown, even]
      rw [show 2 * (d + 1) = 1 + 1 + 2 * d by ring]
      exact Machine.run_trans (Machine.run_trans begins ((Machine.run_one ..).trans refused)) ih

/-- **It helps to wait.** If nothing is tried before the account holds `enough` units, it comes to
hold them, and from then on no call with a list of at most `enough` cells is refused. -/
theorem walks_after_waiting {L enough : ℕ} (short : L ≤ enough) (q : ℕ) :
    (counting (patient enough) (walking L)).run (enough + q * (2 * L + 1))
      ⟨enough + q * (L + 1), 0, 0, 0⟩ = some ⟨0, 0, 0, enough + q⟩ := by
  have waits : ∀ d c n : ℕ, c + d = enough →
      (counting (patient enough) (walking L)).run d ⟨d + n, 0, 0, c⟩ =
        some ⟨n, 0, 0, enough⟩ := by
    intro d
    induction d with
    | zero =>
        intro c n sum
        obtain rfl : c = enough := by omega
        rw [Nat.zero_add]
        rfl
    | succ d ih =>
        intro c n sum
        have one : (counting (patient enough) (walking L)).next ⟨d + 1 + n, 0, 0, c⟩ =
            some ⟨d + n, 0, 0, (c + 1 : ℕ)⟩ := by
          have refused : (walking L (d + 1 + n)).filter
              (fun t => patient enough c (t.copied (0 + 1))) = none :=
            Option.filter_eq_none_iff.mpr fun t _ holds => by
              have := (of_decide_eq_true holds).2
              omega
          simp only [Machine.trying, refused]
          rw [show d + 1 + n = d + n + 1 by omega]
          simp [WithAccount.steps, countdown, even]
        rw [Machine.run_succ, one]
        exact ih (c + 1) n (by omega)
  exact Machine.run_trans (waits enough 0 (q * (L + 1)) (Nat.zero_add _))
    (walks_go (fun _ more i => decide_eq_true
      ⟨(Int.ofNat_le.mpr ((Nat.min_le_right i L).trans short)).trans more, more⟩) q)

/-! ### Without the account, or without honesty -/

theorem lost_lasts (s d : ℕ) (b : ℤ) :
    ∃ z, (counting eager lost).run ((s + 1) * d) ⟨s + d, 0, 0, b⟩ = some z := by
  induction d generalizing b with
  | zero => exact ⟨_, rfl⟩
  | succ d ih =>
      obtain ⟨z, ran⟩ := ih (b - (s + d + 1 : ℕ) + 1)
      have spends : (counting eager lost).run (s + d + 1) ⟨s + d + 1, 0, 0, b⟩ =
          some ⟨s + d + 1, 0, 0 + (s + d + 1), b⟩ :=
        trying_spends (t := ⟨(s + d + 1 : ℕ), fun _ => 0, none⟩) rfl (fun _ _ => rfl)
          (Nat.cast_le.mpr (Nat.zero_add _).le)
      have gives_up : (counting eager lost).next ⟨s + d + 1, 0, 0 + (s + d + 1), b⟩ =
          some ⟨s + d, 0, 0, b - (s + d + 1 : ℕ) + 1⟩ := by
        rw [Nat.zero_add]
        simp [Machine.trying, lost, eager, WithAccount.steps, countdown, even, Option.filter]
      have whole := Machine.run_trans (Machine.run_trans spends
        ((Machine.run_one ..).trans gives_up)) ran
      rw [show s + d + 1 + 1 + (s + 1) * d = (s + 1) * (d + 1) + (d + 1) by ring] at whole
      obtain ⟨z', first, -⟩ := Machine.run_split whole
      exact ⟨z', first⟩

/-- **Attempts that are lost need an account**, even if nothing is copied. Whatever factor and
whatever constant one allows, some loop takes longer. -/
theorem lost_attempts_need_an_account (s k b : ℕ) :
    ∃ n, ∀ m z, (counting eager lost).run m ⟨n, 0, 0, b⟩ = some z →
      (counting eager lost).next z = none → s * n + k < m := by
  refine ⟨s + (s * s + k + 1), fun m z ran stopped => ?_⟩
  obtain ⟨z', lasts⟩ := lost_lasts s (s * s + k + 1) b
  refine lt_of_lt_of_le ?_ (Machine.le_of_stopped ran stopped lasts)
  rw [show s * (s + (s * s + k + 1)) + k = s * (s * s + k + 1) + (s * s + k) by ring,
    show (s + 1) * (s * s + k + 1) = s * (s * s + k + 1) + (s * s + k) + 1 by ring]
  exact Nat.lt_succ_self _

/-- If the account allows all of them, every call of `first/2` takes `L + 1` units. -/
theorem copying_lasts {allowed : ℤ → ℕ → Bool} {L claimed : ℕ} (n : ℕ) (b : ℤ)
    (may : ∀ j i : ℕ, allowed (b + j * ((claimed : ℤ) - L)) (min i L) = true) :
    (counting allowed (copying L claimed)).run ((L + 1) * n) ⟨n, 0, 0, b⟩ =
      some ⟨0, 0, 0, b + n * ((claimed : ℤ) - L)⟩ := by
  induction n generalizing b with
  | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      rfl
  | succ n ih =>
      have now : ∀ i, allowed b (min i L) = true := fun i => by
        have first := may 0 i
        rwa [Nat.cast_zero, zero_mul, add_zero] at first
      have spends : (counting allowed (copying L claimed)).run L ⟨n + 1, 0, 0, b⟩ =
          some ⟨n + 1, 0, 0 + L, b⟩ :=
        trying_spends (t := ⟨L, fun i => min i L, some (n, claimed)⟩) rfl (fun _ _ => now _)
          (Nat.cast_le.mpr (Nat.zero_add _).le)
      have found : (counting allowed (copying L claimed)).next ⟨n + 1, 0, 0 + L, b⟩ =
          some ⟨n, 0, 0, b + ((claimed : ℤ) - L)⟩ := by
        have chosen : (copying L claimed (n + 1)).filter
            (fun t => allowed b (t.copied (L + 1))) =
              some ⟨L, fun i => min i L, some (n, claimed)⟩ :=
          Option.filter_eq_some_iff.mpr ⟨rfl, now _⟩
        have earned : ((even.share * claimed : ℕ) : ℤ) = claimed :=
          congrArg Nat.cast (Nat.one_mul claimed)
        rw [Nat.zero_add]
        simp only [Machine.trying, chosen]
        rw [ite_eq_right (lt_irrefl _), Nat.min_eq_right (by omega), earned, sub_add_eq_add_sub,
          add_sub_assoc]
      have whole := Machine.run_trans (Machine.run_trans spends
        ((Machine.run_one ..).trans found)) (ih (b + ((claimed : ℤ) - L)) fun j i => by
          have later := may (j + 1) i
          rwa [show b + ((j + 1 : ℕ) : ℤ) * ((claimed : ℤ) - L) =
            b + ((claimed : ℤ) - L) + j * ((claimed : ℤ) - L) by push_cast; ring] at later)
      rw [show (L + 1) * (n + 1) = L + 1 + (L + 1) * n by ring,
        show b + ((n + 1 : ℕ) : ℤ) * ((claimed : ℤ) - L) =
          b + ((claimed : ℤ) - L) + n * ((claimed : ℤ) - L) by push_cast; ring]
      exact whole

/-- **Copying needs an account**, even if every attempt finds what it looks for. Whatever factor and
whatever constant one allows, a loop with a list that is as long as the loop takes longer. -/
theorem copies_need_an_account (s k b : ℕ) :
    ∃ n, ∀ m z, (counting eager (copying n 1)).run m ⟨n, 0, 0, b⟩ = some z →
      (counting eager (copying n 1)).next z = none → s * n + k < m := by
  refine ⟨s + k + 1, fun m z ran stopped => ?_⟩
  refine lt_of_lt_of_le ?_ (Machine.le_of_stopped ran stopped
    (copying_lasts (allowed := eager) (s + k + 1) b fun _ _ => rfl))
  nlinarith [Nat.zero_le (k * s), Nat.zero_le (k * k), Nat.zero_le s]

/-- **Only what is saved may be put in.** If every call of `first/2` says that it has saved as many
steps as the list is long, the account never gets smaller, and no look at it helps. Whatever factor
and whatever constant one allows, some loop with some list takes longer, although the account holds
no more than the list in the beginning. -/
theorem only_what_is_saved_earns (s k : ℕ) :
    ∃ L n : ℕ, ∀ m z, (counting careful (copying L L)).run m ⟨n, 0, 0, L⟩ = some z →
      (counting careful (copying L L)).next z = none → L + s * n + k < m := by
  refine ⟨s + 1, k + s + 2, fun m z ran stopped => ?_⟩
  refine lt_of_lt_of_le ?_ (Machine.le_of_stopped ran stopped
    (copying_lasts (allowed := careful) (k + s + 2) _ fun j i => decide_eq_true (by
      rw [sub_self, mul_zero, add_zero]
      exact Int.ofNat_le.mpr (Nat.min_le_right _ _))))
  have parts : (s + 1 + 1) * (k + s + 2) = s * (k + s + 2) + 2 * (k + s + 2) := by ring
  omega

end Examples

#print axioms Simulates.with_attempts
#print axioms trying_simulates
#print axioms trying_ends_within
#print axioms trying_simulates_self
#print axioms Examples.lost_attempts_within
#print axioms Examples.copies_within
#print axioms Examples.walks_never_refused
#print axioms Examples.walks_starve
#print axioms Examples.walks_after_waiting
#print axioms Examples.lost_attempts_need_an_account
#print axioms Examples.copies_need_an_account
#print axioms Examples.only_what_is_saved_earns

end Mettapedia.Machines.CreditSimulation
