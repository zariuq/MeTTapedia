module

public import Mathlib.Tactic

/-!
# Going on as another machine

A general machine runs every program. A faster one runs some programs, or some stretches of a run.
When may the faster one go on from a state of the general one, when may the general one take over
again, and what do these changes cost?

## The idea

Two states, of any two machines, may stand for each other if whoever is looking sees the same from
them on. A relation `R k x y` says so state by state: the machine `F` in the state `x` may go on for
`G` in the state `y`, and has a credit of `k` steps. One local condition (`Simulates`) is enough:

* related states have shown the same;
* one step of `F` is some number `c` of steps of `G`, also none, and leads to related states again.
  The step costs one unit of credit, and each step of `G` pays `s` units: `k' + 1 ≤ k + s * c`;
* when `F` has stopped, `G` stops too without showing anything more.

The one inequality says both things that are needed about time: `F` cannot go on forever without
making steps of `G`, and it is never more than the factor `s` and the constant `k` slower.

## What is proved

* `Simulates.follows`, `Simulates.passes`: every state of `F` stands for a state that `G` comes to,
  and `F` gets beyond every state of `G`, after `n` steps with `n ≤ k + s * m` for `m` steps of `G`.
* `Simulates.sees_iff`, `Simulates.ends_iff`, `Simulates.ends_within`: `F` and `G` answer every
  question alike that once true stays true, and every question about the end; and `F` ends in time.
* `Simulates.comp`: simulations compose, and the factors multiply.
* `GoesOnFor`: what a caller may rely on when one machine goes on for another, without the relation
  that shows it. It holds of the later states too (`GoesOnFor.after`), and it composes.
* `Simulates.union`, `simulates_mayGoOnFor`: any number of simulations together are one. So there is
  a largest one, also inside a condition on the states.
* `Machine.Keeps`, `Simulates.given`: a fact about the states that every step keeps may be used in
  the local condition. That it is kept is one look at each step; who proposed the fact plays no
  part. Facts may support each other (`Machine.keeps_all`).
* `Simulates.watch`: who asks less allows more.
* `Simulates.deciding`: machines that go on for `G` under one relation may take turns, on any
  ground, also one that lies outside their states.
* `mixed_follows`, `mixed_sees`, `mixed_ends`: a run may change between any number of machines at
  any moment, also in the middle of what one of them does, and directly from one fast machine to
  another. It costs what the changes cost and nothing else.
* `Rule`, `Rule.Sound.simulates`: a machine that makes the fast steps while a test holds, leaves the
  other steps to the general machine, and goes back as soon as it can. The proof is about the rule;
  at run time only the test runs. The result is again a machine, so that a rule can be applied to it
  (`Simulates.comp`), and two rules for one machine are one rule (`Rule.either`).

## What is assumed

The machines are deterministic, and one state holds everything that a step reads. A shared memory is
part of the state of the whole machine.

## What is not covered

What one step costs, and other resources than steps. Machines that wait for something from outside.
Whether a particular test holds often enough to be worth making.

## Related work

Relations indexed by a credit that a process can spend are the amortised bisimulations of A. Kiehn
and S. Arun-Kumar, *Amortised Bisimulations*, FORTE 2005, LNCS 3731. That versions of a program are
exchangeable in the middle of a run if they are bisimilar is shown for speculative optimizations by
O. Flückiger, G. Scherer, M.-H. Yee, A. Goel, A. Ahmed and J. Vitek, *Correctness of Speculative
Optimizations with Dynamic Deoptimization*, POPL 2018, with weak bisimulations and without a bound
on time; and by D. C. D'Elia and C. Demetrescu, *On-Stack Replacement à la Carte*, 2017
(arXiv:1708.02512), whose bisimulations agree on the live variables and run in lockstep. Here one
credit gives the bound on time, also when the machine changes any number of times.

`Machines.TierDeoptimization` treats the change of machines over a fixed stream of instructions, one
step for one, with a finer account of what the changes cost.
`GSLT.Dynamics.RepresentationSwitching` treats changes of representation along a fixed plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CreditSimulation

universe u u' u'' v w

/-! ## Machines and their runs -/

/-- A machine that runs by itself: the state after the next step, or none if it has stopped, and
what it has shown so far. -/
structure Machine (X : Type u) (V : Type v) where
  next : X → Option X
  seen : X → V

namespace Machine

variable {X : Type u} {V : Type v} {W : Type w} (F : Machine X V)

/-- The state after `n` steps, or none if the machine stops before. -/
def run : ℕ → X → Option X
  | 0, x => some x
  | n + 1, x => (F.next x).bind (run n)

@[simp] theorem run_zero (x : X) : F.run 0 x = some x := rfl

theorem run_succ (n : ℕ) (x : X) : F.run (n + 1) x = (F.next x).bind (F.run n) := rfl

@[simp] theorem run_one (x : X) : F.run 1 x = F.next x := by
  rw [run_succ]
  cases F.next x <;> rfl

theorem run_add (m n : ℕ) (x : X) : F.run (m + n) x = (F.run m x).bind (F.run n) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      rw [show m + 1 + n = m + n + 1 by omega, run_succ, run_succ]
      cases F.next x with
      | none => rfl
      | some z => exact ih z

variable {F}

theorem run_trans {m n : ℕ} {x y z : X} (first : F.run m x = some y) (second : F.run n y = some z) :
    F.run (m + n) x = some z := by
  rw [run_add, first]
  exact second

/-- A run passes all the states before its last. -/
theorem run_split {m n : ℕ} {x z : X} (ran : F.run (m + n) x = some z) :
    ∃ y, F.run m x = some y ∧ F.run n y = some z := by
  rw [run_add] at ran
  exact Option.bind_eq_some_iff.mp ran

theorem run_stopped {x : X} (stopped : F.next x = none) (n : ℕ) : F.run (n + 1) x = none := by
  rw [run_succ, stopped]
  rfl

/-- No run is longer than one that ends where the machine has stopped. -/
theorem le_of_stopped {m n : ℕ} {x y z : X} (ran : F.run m x = some y) (stopped : F.next y = none)
    (other : F.run n x = some z) : n ≤ m := by
  by_contra longer
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp longer)
  rw [Nat.add_assoc, run_add, ran] at other
  change F.run (d + 1) y = some z at other
  rw [run_stopped stopped] at other
  cases other

/-- A machine stops in one state only. -/
theorem stopped_unique {m n : ℕ} {x y z : X} (ran : F.run m x = some y) (stopped : F.next y = none)
    (other : F.run n x = some z) (stopped' : F.next z = none) : n = m ∧ z = y := by
  obtain rfl := Nat.le_antisymm (le_of_stopped ran stopped other) (le_of_stopped other stopped' ran)
  rw [ran] at other
  exact ⟨rfl, (Option.some.inj other).symm⟩

variable (F)

/-- A machine makes `n` steps, or stops before. -/
theorem run_or_stops (n : ℕ) (x : X) :
    (∃ y, F.run n x = some y) ∨ ∃ m < n, ∃ y, F.run m x = some y ∧ F.next y = none := by
  induction n with
  | zero => exact .inl ⟨x, rfl⟩
  | succ n ih =>
      rcases ih with ⟨y, ran⟩ | ⟨m, less, y, ran, stopped⟩
      · cases one : F.next y with
        | none => exact .inr ⟨n, n.lt_succ_self, y, ran, one⟩
        | some z => exact .inl ⟨z, run_trans ran (by rw [run_one, one])⟩
      · exact .inr ⟨m, less.trans n.lt_succ_self, y, ran, stopped⟩

/-! ### What is seen from outside -/

/-- At some moment `q` is true of what the machine has shown. -/
def Sees (x : X) (q : V → Prop) : Prop := ∃ n x', F.run n x = some x' ∧ q (F.seen x')

/-- The machine stops, and then `q` is true of what it has shown. -/
def Ends (x : X) (q : V → Prop) : Prop :=
  ∃ n x', F.run n x = some x' ∧ F.next x' = none ∧ q (F.seen x')

/-- Once `q` is true of what the machine has shown it stays true. -/
def Lasting (q : V → Prop) : Prop := ∀ ⦃x x'⦄, F.next x = some x' → q (F.seen x) → q (F.seen x')

variable {F}

theorem Lasting.run {q : V → Prop} (lasting : F.Lasting q) {n : ℕ} {x x' : X}
    (ran : F.run n x = some x') (true_before : q (F.seen x)) : q (F.seen x') := by
  induction n generalizing x with
  | zero => cases ran; exact true_before
  | succ n ih =>
      obtain ⟨y, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      exact ih rest (lasting one true_before)

variable (F)

/-- The same machine, for someone who looks at less. -/
def watch (look : V → W) : Machine X W := ⟨F.next, look ∘ F.seen⟩

@[simp] theorem watch_run (look : V → W) (n : ℕ) (x : X) : (F.watch look).run n x = F.run n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg (Option.bind (F.next x)) (funext ih)

/-! ### Facts that every step keeps -/

/-- A fact about the states that every step keeps. This is one look at each step. -/
def Keeps (P : X → Prop) : Prop := ∀ ⦃x x'⦄, P x → F.next x = some x' → P x'

variable {F}

theorem Keeps.run {P : X → Prop} (kept : F.Keeps P) {n : ℕ} {x x' : X} (holds : P x)
    (ran : F.run n x = some x') : P x' := by
  induction n generalizing x with
  | zero => cases ran; exact holds
  | succ n ih =>
      obtain ⟨y, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      exact ih (kept holds one) rest

/-- **Facts may support each other**: each has to be kept only while all of them hold. -/
theorem keeps_all {ι : Type*} {P : ι → X → Prop}
    (kept : ∀ i ⦃x x'⦄, (∀ j, P j x) → F.next x = some x' → P i x') :
    F.Keeps fun x => ∀ i, P i x := fun _ _ all one i => kept i all one

end Machine

/-! ## Simulations with credit -/

variable {X : Type u} {Y : Type u'} {Z : Type u''} {V : Type v} {W : Type w}

/-- **A simulation with credit.** `R k x y`: the machine `F` in the state `x` may go on for the
machine `G` in the state `y`, with a credit of `k` steps. A step of `F` costs one, and is `c` steps
of `G`, which pay `s` each. -/
structure Simulates (F : Machine X V) (G : Machine Y V) (s : ℕ) (R : ℕ → X → Y → Prop) : Prop where
  seen : ∀ {k x y}, R k x y → F.seen x = G.seen y
  next : ∀ {k x y x'}, R k x y → F.next x = some x' →
    ∃ c y' k', G.run c y = some y' ∧ R k' x' y' ∧ k' + 1 ≤ k + s * c
  stop : ∀ {k x y}, R k x y → F.next x = none →
    ∃ c y', G.run c y = some y' ∧ G.next y' = none ∧ G.seen y' = G.seen y

namespace Simulates

variable {F : Machine X V} {G : Machine Y V} {H : Machine Z V} {s : ℕ} {R : ℕ → X → Y → Prop}

/-- **Every state of `F` stands for a state that `G` comes to**, and the time is accounted for. -/
theorem follows (sim : Simulates F G s R) {n k : ℕ} {x x' : X} {y : Y} (related : R k x y)
    (ran : F.run n x = some x') :
    ∃ m y' k', G.run m y = some y' ∧ R k' x' y' ∧ n + k' ≤ k + s * m := by
  induction n generalizing k x y with
  | zero => cases ran; exact ⟨0, y, k, rfl, related, by omega⟩
  | succ n ih =>
      obtain ⟨x₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨c, y₁, k₁, ran₁, related₁, paid₁⟩ := sim.next related one
      obtain ⟨m, y', k', ran₂, related', paid₂⟩ := ih related₁ rest
      exact ⟨c + m, y', k', Machine.run_trans ran₁ ran₂, related', by rw [Nat.mul_add]; omega⟩

/-- **`F` gets beyond every state of `G`**, in time, or stops where `G` stops. -/
theorem passes (sim : Simulates F G s R) {k : ℕ} {x : X} {y : Y} (related : R k x y) (m : ℕ) :
    ∃ n ≤ k + s * m + 1, ∃ x' m' y' k', F.run n x = some x' ∧ G.run m' y = some y' ∧
      R k' x' y' ∧ n + k' ≤ k + s * m' ∧ (m < m' ∨ n ≤ k + s * m ∧ F.next x' = none) := by
  rcases F.run_or_stops (k + s * m + 1) x with ⟨x', ran⟩ | ⟨n, less, x', ran, stopped⟩
  · obtain ⟨m', y', k', ran', related', paid⟩ := sim.follows related ran
    refine ⟨_, le_rfl, x', m', y', k', ran, ran', related', paid, .inl ?_⟩
    by_contra behind
    have := Nat.mul_le_mul_left s (not_lt.mp behind)
    omega
  · obtain ⟨m', y', k', ran', related', paid⟩ := sim.follows related ran
    exact ⟨n, by omega, x', m', y', k', ran, ran', related', paid, .inr ⟨by omega, stopped⟩⟩

/-- **Every question that stays true once it is true has the same answer** at both machines. -/
theorem sees_iff (sim : Simulates F G s R) {k : ℕ} {x : X} {y : Y} (related : R k x y)
    {q : V → Prop} (lasting : G.Lasting q) : F.Sees x q ↔ G.Sees y q := by
  constructor
  · rintro ⟨n, x', ran, holds⟩
    obtain ⟨m, y', k', ran', related', -⟩ := sim.follows related ran
    exact ⟨m, y', ran', sim.seen related' ▸ holds⟩
  · rintro ⟨m, y', ran, holds⟩
    obtain ⟨n, -, x', m', y'', k', ranF, ranG, related', -, beyond | ⟨-, stopped⟩⟩ :=
      sim.passes related m
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt beyond
      rw [Nat.add_assoc] at ranG
      obtain ⟨y₁, first, rest⟩ := Machine.run_split ranG
      obtain rfl := Option.some.inj (first.symm.trans ran)
      exact ⟨n, x', ranF, (sim.seen related').symm ▸ lasting.run rest holds⟩
    · obtain ⟨c, z, more, stoppedG, same⟩ := sim.stop related' stopped
      have total := Machine.run_trans ranG more
      obtain ⟨d, sum⟩ := Nat.exists_eq_add_of_le (Machine.le_of_stopped total stoppedG ran)
      rw [sum] at total
      obtain ⟨y₁, first, rest⟩ := Machine.run_split total
      obtain rfl := Option.some.inj (first.symm.trans ran)
      exact ⟨n, x', ranF, (sim.seen related').symm ▸ same ▸ lasting.run rest holds⟩

/-- **When `G` stops, `F` stops too**, having shown the same, and in time. -/
theorem ends_within (sim : Simulates F G s R) {k m : ℕ} {x : X} {y y' : Y} (related : R k x y)
    (ran : G.run m y = some y') (stopped : G.next y' = none) :
    ∃ n ≤ k + s * m, ∃ x', F.run n x = some x' ∧ F.next x' = none ∧ F.seen x' = G.seen y' := by
  obtain ⟨n, -, x', m', y'', k', ranF, ranG, related', -, beyond | ⟨inTime, stoppedF⟩⟩ :=
    sim.passes related m
  · exact absurd (Machine.le_of_stopped ran stopped ranG) (not_le.mpr beyond)
  · obtain ⟨c, z, more, stoppedG, same⟩ := sim.stop related' stoppedF
    obtain ⟨-, rfl⟩ := Machine.stopped_unique ran stopped (Machine.run_trans ranG more) stoppedG
    exact ⟨n, inTime, x', ranF, stoppedF, (sim.seen related').trans same.symm⟩

/-- **Every question about the end has the same answer** at both machines. -/
theorem ends_iff (sim : Simulates F G s R) {k : ℕ} {x : X} {y : Y} (related : R k x y)
    {q : V → Prop} : F.Ends x q ↔ G.Ends y q := by
  constructor
  · rintro ⟨n, x', ran, stopped, holds⟩
    obtain ⟨m, y', k', ran', related', -⟩ := sim.follows related ran
    obtain ⟨c, z, more, stoppedG, same⟩ := sim.stop related' stopped
    exact ⟨m + c, z, Machine.run_trans ran' more, stoppedG, same ▸ sim.seen related' ▸ holds⟩
  · rintro ⟨m, y', ran, stopped, holds⟩
    obtain ⟨n, -, x', ranF, stoppedF, same⟩ := sim.ends_within related ran stopped
    exact ⟨n, x', ranF, stoppedF, same.symm ▸ holds⟩

/-! ### Making simulations -/

theorem mono {s' : ℕ} (sim : Simulates F G s R) (more : s ≤ s') : Simulates F G s' R where
  seen := sim.seen
  next related one := by
    obtain ⟨c, y', k', ran, related', paid⟩ := sim.next related one
    have larger := Nat.mul_le_mul_right c more
    exact ⟨c, y', k', ran, related', by omega⟩
  stop := sim.stop

variable (F) in
/-- A machine goes on for itself. -/
theorem refl : Simulates F F 1 fun _ x y => x = y where
  seen same := congrArg F.seen same
  next := by
    rintro k x _ x' rfl one
    exact ⟨1, x', k, by rw [Machine.run_one, one], rfl, by omega⟩
  stop := by
    rintro k x _ rfl stopped
    exact ⟨0, x, rfl, stopped, rfl⟩

/-- A machine whose states can be read as states of the other. `cost x` is the number of steps of
the other machine that the next step is, and `credit` what may be spent on steps that are none. -/
theorem of_read {read : X → Y} {Good : X → Prop} {cost credit : X → ℕ}
    (seen : ∀ x, Good x → F.seen x = G.seen (read x))
    (step : ∀ x x', Good x → F.next x = some x' →
      Good x' ∧ G.run (cost x) (read x) = some (read x') ∧ credit x' + 1 ≤ credit x + s * cost x)
    (stop : ∀ x, Good x → F.next x = none → G.next (read x) = none) :
    Simulates F G s fun k x y => Good x ∧ read x = y ∧ credit x ≤ k where
  seen := by
    rintro k x _ ⟨good, rfl, -⟩
    exact seen x good
  next := by
    rintro k x _ x' ⟨good, rfl, enough⟩ one
    obtain ⟨good', ran, paid⟩ := step x x' good one
    exact ⟨cost x, read x', credit x', ran, ⟨good', rfl, le_rfl⟩, by omega⟩
  stop := by
    rintro k x _ ⟨good, rfl, -⟩ stopped
    exact ⟨0, read x, rfl, stop x good stopped, rfl⟩

/-- **Who asks less allows more**: a simulation is one for everybody who sees less. -/
theorem watch (sim : Simulates F G s R) (look : V → W) :
    Simulates (F.watch look) (G.watch look) s R where
  seen related := congrArg look (sim.seen related)
  next related one := by simpa using sim.next related one
  stop related stopped := by
    obtain ⟨c, y', ran, stoppedG, same⟩ := sim.stop related stopped
    exact ⟨c, y', by simpa using ran, stoppedG, congrArg look same⟩

/-- **Any number of simulations together are one.** -/
theorem union {ι : Type*} {R : ι → ℕ → X → Y → Prop} (sim : ∀ i, Simulates F G s (R i)) :
    Simulates F G s fun k x y => ∃ i, R i k x y where
  seen := fun ⟨i, related⟩ => (sim i).seen related
  next := by
    rintro k x y x' ⟨i, related⟩ one
    obtain ⟨c, y', k', ran, related', paid⟩ := (sim i).next related one
    exact ⟨c, y', k', ran, ⟨i, related'⟩, paid⟩
  stop := fun ⟨i, related⟩ => (sim i).stop related

/-- **Facts may be used.** A simulation has to be checked only at the states of which the facts
hold, if every step keeps them. -/
theorem given {P : X → Prop} {Q : Y → Prop} (keptF : F.Keeps P) (keptG : G.Keeps Q)
    (seen : ∀ {k x y}, P x → Q y → R k x y → F.seen x = G.seen y)
    (next : ∀ {k x y x'}, P x → Q y → R k x y → F.next x = some x' →
      ∃ c y' k', G.run c y = some y' ∧ R k' x' y' ∧ k' + 1 ≤ k + s * c)
    (stop : ∀ {k x y}, P x → Q y → R k x y → F.next x = none →
      ∃ c y', G.run c y = some y' ∧ G.next y' = none ∧ G.seen y' = G.seen y) :
    Simulates F G s fun k x y => P x ∧ Q y ∧ R k x y where
  seen := fun ⟨p, q, related⟩ => seen p q related
  next := by
    rintro k x y x' ⟨p, q, related⟩ one
    obtain ⟨c, y', k', ran, related', paid⟩ := next p q related one
    exact ⟨c, y', k', ran, ⟨keptF p one, keptG.run q ran, related'⟩, paid⟩
  stop := fun ⟨p, q, related⟩ => stop p q related

/-- Two simulations one after the other. The credit against `G` counts for `s₁` times as much. -/
def Through (s₁ : ℕ) (R₁ : ℕ → X → Y → Prop) (R₂ : ℕ → Y → Z → Prop) (k : ℕ) (x : X) (z : Z) :
    Prop := ∃ y k₁ k₂, R₁ k₁ x y ∧ R₂ k₂ y z ∧ k₁ + s₁ * k₂ ≤ k

/-- **Simulations compose**, and the factors multiply. -/
theorem comp {s₁ s₂ : ℕ} {R₁ : ℕ → X → Y → Prop} {R₂ : ℕ → Y → Z → Prop}
    (first : Simulates F G s₁ R₁) (second : Simulates G H s₂ R₂) :
    Simulates F H (s₁ * s₂) (Through s₁ R₁ R₂) where
  seen := fun ⟨_, _, _, related₁, related₂, _⟩ => (first.seen related₁).trans (second.seen related₂)
  next := by
    rintro k x z x' ⟨y, k₁, k₂, related₁, related₂, enough⟩ one
    obtain ⟨c, y', k₁', ran, related₁', paid₁⟩ := first.next related₁ one
    obtain ⟨m, z', k₂', ran', related₂', paid₂⟩ := second.follows related₂ ran
    refine ⟨m, z', _, ran', ⟨y', k₁', k₂', related₁', related₂', le_rfl⟩, ?_⟩
    have scaled := Nat.mul_le_mul_left s₁ paid₂
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at scaled
    omega
  stop := by
    rintro k x z ⟨y, k₁, k₂, related₁, related₂, -⟩ stopped
    obtain ⟨c, y', ran, stoppedG, same⟩ := first.stop related₁ stopped
    obtain ⟨m, z', k₂', ran', related₂', -⟩ := second.follows related₂ ran
    obtain ⟨d, z'', more, stoppedH, same'⟩ := second.stop related₂' stoppedG
    refine ⟨m + d, z'', Machine.run_trans ran' more, stoppedH, ?_⟩
    rw [same', ← second.seen related₂', same, second.seen related₂]

end Simulates

/-! ### What a caller may rely on -/

/-- **`F` in the state `x` goes on for `G` in the state `y`**, at most `s` times as long and `k`
steps: some simulation relates the two states. How the simulation comes about is left out. -/
def GoesOnFor (F : Machine X V) (G : Machine Y V) (s k : ℕ) (x : X) (y : Y) : Prop :=
  ∃ R k₀, Simulates F G s R ∧ R k₀ x y ∧ k₀ ≤ k

theorem Simulates.goesOnFor {F : Machine X V} {G : Machine Y V} {s k : ℕ} {R : ℕ → X → Y → Prop}
    {x : X} {y : Y} (sim : Simulates F G s R) (related : R k x y) : GoesOnFor F G s k x y :=
  ⟨R, k, sim, related, le_rfl⟩

namespace GoesOnFor

variable {F : Machine X V} {G : Machine Y V} {H : Machine Z V} {s s' k k' : ℕ} {x : X} {y : Y}
  {z : Z}

variable (F) (x) in
theorem refl : GoesOnFor F F 1 0 x x := (Simulates.refl F).goesOnFor rfl

theorem mono (goes : GoesOnFor F G s k x y) (more : s ≤ s') (later : k ≤ k') :
    GoesOnFor F G s' k' x y :=
  let ⟨R, k₀, sim, related, enough⟩ := goes
  ⟨R, k₀, sim.mono more, related, enough.trans later⟩

/-- One after the other: the factors multiply. -/
theorem trans (first : GoesOnFor F G s k x y) (second : GoesOnFor G H s' k' y z) :
    GoesOnFor F H (s * s') (k + s * k') x z := by
  obtain ⟨R₁, k₁, sim₁, related₁, enough₁⟩ := first
  obtain ⟨R₂, k₂, sim₂, related₂, enough₂⟩ := second
  exact ⟨_, k + s * k', sim₁.comp sim₂, ⟨y, k₁, k₂, related₁, related₂,
    Nat.add_le_add enough₁ (Nat.mul_le_mul_left s enough₂)⟩, le_rfl⟩

theorem watch (goes : GoesOnFor F G s k x y) (look : V → W) :
    GoesOnFor (F.watch look) (G.watch look) s k x y :=
  let ⟨R, k₀, sim, related, enough⟩ := goes
  ⟨R, k₀, sim.watch look, related, enough⟩

/-- They have shown the same. -/
theorem seen (goes : GoesOnFor F G s k x y) : F.seen x = G.seen y :=
  let ⟨_, _, sim, related, _⟩ := goes
  sim.seen related

/-- **It goes on for `G` at any later moment too**, from a state that `G` comes to. -/
theorem after (goes : GoesOnFor F G s k x y) {n : ℕ} {x' : X} (ran : F.run n x = some x') :
    ∃ m y' k', G.run m y = some y' ∧ GoesOnFor F G s k' x' y' ∧ n + k' ≤ k + s * m := by
  obtain ⟨R, k₀, sim, related, enough⟩ := goes
  obtain ⟨m, y', k', ran', related', paid⟩ := sim.follows related ran
  exact ⟨m, y', k', ran', sim.goesOnFor related', by omega⟩

/-- Every question that stays true once it is true has the same answer. -/
theorem sees_iff (goes : GoesOnFor F G s k x y) {q : V → Prop} (lasting : G.Lasting q) :
    F.Sees x q ↔ G.Sees y q :=
  let ⟨_, _, sim, related, _⟩ := goes
  sim.sees_iff related lasting

/-- Every question about the end has the same answer. -/
theorem ends_iff (goes : GoesOnFor F G s k x y) {q : V → Prop} : F.Ends x q ↔ G.Ends y q :=
  let ⟨_, _, sim, related, _⟩ := goes
  sim.ends_iff related

/-- When `G` stops, `F` stops in time, having shown the same. -/
theorem ends_within (goes : GoesOnFor F G s k x y) {m : ℕ} {y' : Y} (ran : G.run m y = some y')
    (stopped : G.next y' = none) :
    ∃ n ≤ k + s * m, ∃ x', F.run n x = some x' ∧ F.next x' = none ∧ F.seen x' = G.seen y' := by
  obtain ⟨R, k₀, sim, related, enough⟩ := goes
  obtain ⟨n, inTime, rest⟩ := sim.ends_within related ran stopped
  exact ⟨n, by omega, rest⟩

/-- When `F` stops, `G` stops without showing anything more. -/
theorem stop (goes : GoesOnFor F G s k x y) (stopped : F.next x = none) :
    ∃ c y', G.run c y = some y' ∧ G.next y' = none ∧ G.seen y' = G.seen y :=
  let ⟨_, _, sim, related, _⟩ := goes
  sim.stop related stopped

/-- **To show it, one may stop where it is known.** Each step leads to states that are related
again, or that are known to go on for each other. -/
theorem of_steps {R : ℕ → X → Y → Prop} (seen : ∀ {k x y}, R k x y → F.seen x = G.seen y)
    (next : ∀ {k x y x'}, R k x y → F.next x = some x' → ∃ c y' k', G.run c y = some y' ∧
      (R k' x' y' ∨ GoesOnFor F G s k' x' y') ∧ k' + 1 ≤ k + s * c)
    (stop : ∀ {k x y}, R k x y → F.next x = none →
      ∃ c y', G.run c y = some y' ∧ G.next y' = none ∧ G.seen y' = G.seen y)
    (related : R k x y) : GoesOnFor F G s k x y := by
  refine Simulates.goesOnFor (R := fun k x y => R k x y ∨ GoesOnFor F G s k x y) ⟨?_, ?_, ?_⟩
    (.inl related)
  · rintro k x y (related | goes)
    · exact seen related
    · exact goes.seen
  · rintro k x y x' (related | goes) one
    · exact next related one
    · obtain ⟨m, y', k', ran, goes', paid⟩ := goes.after (n := 1) ((F.run_one x).trans one)
      exact ⟨m, y', k', ran, .inr goes', by omega⟩
  · rintro k x y (related | goes) stopped
    · exact stop related stopped
    · exact goes.stop stopped

/-- `G` may first make steps that show nothing. They pay for the credit. -/
theorem before {n : ℕ} {y' : Y} (goes : GoesOnFor F G s k x y') (ran : G.run n y = some y')
    (silent : G.seen y' = G.seen y) : GoesOnFor F G s (k - s * n) x y := by
  refine of_steps (R := fun k₁ x₁ y₁ => k₁ = k - s * n ∧ x₁ = x ∧ y₁ = y) ?_ ?_ ?_ ⟨rfl, rfl, rfl⟩
  · rintro _ _ _ ⟨-, rfl, rfl⟩
    exact goes.seen.trans silent
  · rintro _ _ _ x' ⟨rfl, rfl, rfl⟩ one
    obtain ⟨m, y'', k', ran', goes', paid⟩ := goes.after (n := 1) ((F.run_one _).trans one)
    exact ⟨n + m, y'', k', Machine.run_trans ran ran', .inr goes', by rw [Nat.mul_add]; omega⟩
  · rintro _ _ _ ⟨-, rfl, rfl⟩ stopped
    obtain ⟨c, y'', ran', stopped', same⟩ := goes.stop stopped
    exact ⟨n + c, y'', Machine.run_trans ran ran', stopped', same.trans silent⟩

end GoesOnFor

/-! ### Deciding before every step -/

/-- **Two machines on the same states, and a decision between them before every step.** `note` is
what is decided by beside the state: a count of calls, a clock, a list of decisions made
elsewhere. -/
def Machine.deciding {N : Type*} (F F' : Machine X V) (use : N → X → Bool) (after : N → X → N) :
    Machine (N × X) V where
  next z := (if use z.1 z.2 then F.next z.2 else F'.next z.2).map fun x => (after z.1 z.2, x)
  seen z := F.seen z.2

/-- **Any ground will do.** Machines that go on for `G` under the same relation may take turns,
whatever it is that decides. -/
theorem Simulates.deciding {N : Type*} {F F' : Machine X V} {G : Machine Y V} {s : ℕ}
    {R : ℕ → X → Y → Prop} (sim : Simulates F G s R) (sim' : Simulates F' G s R)
    (use : N → X → Bool) (after : N → X → N) :
    Simulates (F.deciding F' use after) G s fun k z y => R k z.2 y where
  seen related := sim.seen related
  next := by
    rintro k ⟨note, x⟩ y ⟨note', x'⟩ related one
    simp only [Machine.deciding, Option.map_eq_some_iff, Prod.mk.injEq] at one
    obtain ⟨x₁, one, -, rfl⟩ := one
    split at one
    · exact sim.next related one
    · exact sim'.next related one
  stop := by
    rintro k ⟨note, x⟩ y related stopped
    simp only [Machine.deciding, Option.map_eq_none_iff] at stopped
    split at stopped
    · exact sim.stop related stopped
    · exact sim'.stop related stopped

/-! ### The largest simulation -/

/-- `F` in the state `x` may go on for `G` in the state `y` with the credit `k`, by some simulation
that stays inside the condition `L`. -/
def MayGoOnFor (F : Machine X V) (G : Machine Y V) (s : ℕ) (L : X → Y → Prop) (k : ℕ) (x : X)
    (y : Y) : Prop :=
  ∃ R, Simulates F G s R ∧ (∀ k x y, R k x y → L x y) ∧ R k x y

/-- **There is a largest simulation inside every condition on the states.** -/
theorem simulates_mayGoOnFor (F : Machine X V) (G : Machine Y V) (s : ℕ) (L : X → Y → Prop) :
    Simulates F G s (MayGoOnFor F G s L) where
  seen := fun ⟨_, sim, _, related⟩ => sim.seen related
  next := by
    rintro k x y x' ⟨R, sim, inside, related⟩ one
    obtain ⟨c, y', k', ran, related', paid⟩ := sim.next related one
    exact ⟨c, y', k', ran, ⟨R, sim, inside, related'⟩, paid⟩
  stop := fun ⟨_, sim, _, related⟩ => sim.stop related

theorem mayGoOnFor_inside {F : Machine X V} {G : Machine Y V} {s : ℕ} {L : X → Y → Prop} {k : ℕ}
    {x : X} {y : Y} (may : MayGoOnFor F G s L k x y) : L x y :=
  let ⟨_, _, inside, related⟩ := may
  inside _ _ _ related

/-! ## Changing machines in the middle -/

section Changes

variable {ι : Type*} {X : ι → Type u} {F : ∀ i, Machine (X i) V} {G : Machine Y V} {s K : ℕ}
  {R : ∀ i, ℕ → X i → Y → Prop} {change : (Σ i, X i) → (Σ i, X i) → Prop}

variable (F) (change) in
/-- **A run that may change the machine at any moment**: `n` steps and `h` changes lead from the
first state to this one. -/
inductive Mixed (first : Σ i, X i) : ℕ → ℕ → (Σ i, X i) → Prop
  | start : Mixed first 0 0 first
  | step {n h : ℕ} {i : ι} {x x' : X i} :
      Mixed first n h ⟨i, x⟩ → (F i).next x = some x' → Mixed first (n + 1) h ⟨i, x'⟩
  | change {n h : ℕ} {p q : Σ i, X i} : Mixed first n h p → change p q → Mixed first n (h + 1) q

variable (G) (s) (R) (change) (K) in
/-- A change of machines is sound if the new state may go on wherever the old one may. It may bring
up to `K` units of new credit, and `G` may have to make some steps first. -/
def SoundChange : Prop :=
  ∀ {i j : ι} {x : X i} {x' : X j} {k : ℕ} {y : Y}, change ⟨i, x⟩ ⟨j, x'⟩ → R i k x y →
    ∃ c y' k', G.run c y = some y' ∧ R j k' x' y' ∧ k' ≤ k + s * c + K

/-- **However often the machine changes, and wherever**: the state stands for a state that `G` comes
to, and the time is that of `G` and `K` for each change. -/
theorem mixed_follows (sim : ∀ i, Simulates (F i) G s (R i)) (sound : SoundChange G s K R change)
    {i : ι} {x : X i} {k : ℕ} {y : Y} (related : R i k x y) {n h : ℕ} {p : Σ i, X i}
    (mixed : Mixed F change ⟨i, x⟩ n h p) :
    ∃ m y' k', G.run m y = some y' ∧ R p.1 k' p.2 y' ∧ n + k' ≤ k + s * m + K * h := by
  induction mixed with
  | start => exact ⟨0, y, k, rfl, related, by omega⟩
  | step _ one ih =>
      obtain ⟨m, y₁, k₁, ran, related₁, paid⟩ := ih
      obtain ⟨c, y', k', ran', related', paid'⟩ := (sim _).next related₁ one
      exact ⟨m + c, y', k', Machine.run_trans ran ran', related', by rw [Nat.mul_add]; omega⟩
  | change _ changed ih =>
      obtain ⟨m, y₁, k₁, ran, related₁, paid⟩ := ih
      obtain ⟨c, y', k', ran', related', paid'⟩ := sound changed related₁
      exact ⟨m + c, y', k', Machine.run_trans ran ran', related', by
        rw [Nat.mul_add, Nat.mul_add]; omega⟩

/-- What a run with changes shows, `G` shows. -/
theorem mixed_sees (sim : ∀ i, Simulates (F i) G s (R i)) (sound : SoundChange G s K R change)
    {i : ι} {x : X i} {k : ℕ} {y : Y} (related : R i k x y) {n h : ℕ} {p : Σ i, X i}
    (mixed : Mixed F change ⟨i, x⟩ n h p) {q : V → Prop} (holds : q ((F p.1).seen p.2)) :
    G.Sees y q := by
  obtain ⟨m, y', k', ran, related', -⟩ := mixed_follows sim sound related mixed
  exact ⟨m, y', ran, (sim _).seen related' ▸ holds⟩

/-- When a run with changes has stopped, `G` stops too and has shown the same. -/
theorem mixed_ends (sim : ∀ i, Simulates (F i) G s (R i)) (sound : SoundChange G s K R change)
    {i : ι} {x : X i} {k : ℕ} {y : Y} (related : R i k x y) {n h : ℕ} {p : Σ i, X i}
    (mixed : Mixed F change ⟨i, x⟩ n h p) (stopped : (F p.1).next p.2 = none) {q : V → Prop}
    (holds : q ((F p.1).seen p.2)) : G.Ends y q := by
  obtain ⟨m, y', k', ran, related', -⟩ := mixed_follows sim sound related mixed
  obtain ⟨c, z, more, stoppedG, same⟩ := (sim _).stop related' stopped
  exact ⟨m + c, z, Machine.run_trans ran more, stoppedG, same ▸ (sim _).seen related' ▸ holds⟩

/-- A run with changes that is long enough has got beyond every state of `G`: of `n` steps, all but
`k + K * h` count. -/
theorem mixed_passes (sim : ∀ i, Simulates (F i) G s (R i)) (sound : SoundChange G s K R change)
    {i : ι} {x : X i} {k : ℕ} {y : Y} (related : R i k x y) {n h m : ℕ} {p : Σ i, X i}
    (mixed : Mixed F change ⟨i, x⟩ n h p) (long : k + s * m + K * h < n) :
    ∃ m' > m, ∃ y' k', G.run m' y = some y' ∧ R p.1 k' p.2 y' := by
  obtain ⟨m', y', k', ran, related', paid⟩ := mixed_follows sim sound related mixed
  refine ⟨m', ?_, y', k', ran, related'⟩
  by_contra behind
  have := Nat.mul_le_mul_left s (not_lt.mp behind)
  omega

end Changes

/-! ## Rules with a test -/

/-- **A rule with a test**, for the machine `G`: another machine, how to go over to it from a state
of `G` if that is possible, the test that says whether it may make the next step, and the state from
which `G` goes on if it may not. -/
structure Rule (G : Machine Y V) where
  /-- The states of the other machine. -/
  State : Type u
  fast : Machine State V
  enter : Y → Option State
  test : State → Bool
  leave : State → Y

namespace Rule

variable {G : Machine Y V}

/-- **The machine that a rule makes of `G`.** It makes the fast steps while the test holds. A step
for which it fails is made by `G`, which goes on until the rule can be entered again. -/
def machine (rule : Rule.{u} G) : Machine (rule.State ⊕ Y) V where
  next
    | .inl x =>
        if rule.test x then (rule.fast.next x).map .inl else (G.next (rule.leave x)).map .inr
    | .inr y => match rule.enter y with
        | some x => some (.inl x)
        | none => (G.next y).map .inr
  seen := Sum.elim rule.fast.seen G.seen

/-- **Why a rule may be used.** The fast steps are steps of `G` where the test holds. Where it
fails, the machine has to be able to give `G` a state that `G` comes to. What is entered may go on,
with a credit of at most `K`. -/
structure Sound (rule : Rule.{u} G) (s K : ℕ) (R : ℕ → rule.State → Y → Prop) : Prop where
  seen : ∀ {k x y}, R k x y → rule.fast.seen x = G.seen y
  next : ∀ {k x y x'}, rule.test x = true → R k x y → rule.fast.next x = some x' →
    ∃ c y' k', G.run c y = some y' ∧ R k' x' y' ∧ k' + 1 ≤ k + s * c
  stop : ∀ {k x y}, rule.test x = true → R k x y → rule.fast.next x = none →
    ∃ c y', G.run c y = some y' ∧ G.next y' = none ∧ G.seen y' = G.seen y
  leave : ∀ {k x y}, rule.test x = false → R k x y → ∃ c, G.run c y = some (rule.leave x)
  /-- Leaving shows nothing. -/
  silent : ∀ {k x y}, rule.test x = false → R k x y → G.seen (rule.leave x) = G.seen y
  enter : ∀ {x y}, rule.enter y = some x → ∃ k ≤ K, R k x y

/-- The states of the machine of a rule, as states of `G`. -/
def Standing (rule : Rule.{u} G) (K : ℕ) (R : ℕ → rule.State → Y → Prop) (k : ℕ) :
    rule.State ⊕ Y → Y → Prop
  | .inl x, y => ∃ k₀, R k₀ x y ∧ k₀ + 1 ≤ k
  | .inr z, y => z = y ∧ K + 2 ≤ k

/-- **A rule that is sound may be used on every state**, however often its test fails. The machine
is never slower than by the factor `max s (K + 2)`, and a constant for the first time it is
entered. -/
theorem Sound.simulates {rule : Rule.{u} G} {s K : ℕ} {R : ℕ → rule.State → Y → Prop}
    (sound : rule.Sound s K R) : Simulates rule.machine G (max s (K + 2)) (rule.Standing K R) where
  seen := by
    rintro k (x | z) y related
    · obtain ⟨k₀, related, -⟩ := related
      exact sound.seen related
    · exact congrArg G.seen related.1
  next := by
    rintro k (x | z) y p related one
    · obtain ⟨k₀, related, enough⟩ := related
      cases holds : rule.test x with
      | true =>
          simp only [machine, holds, ite_true, Option.map_eq_some_iff] at one
          obtain ⟨x', one, rfl⟩ := one
          obtain ⟨c, y', k', ran, related', paid⟩ := sound.next holds related one
          have more := Nat.mul_le_mul_right c (le_max_left s (K + 2))
          exact ⟨c, y', k' + 1, ran, ⟨k', related', le_rfl⟩, by omega⟩
      | false =>
          simp only [machine, holds, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at one
          obtain ⟨y', one, rfl⟩ := one
          obtain ⟨c, ran⟩ := sound.leave holds related
          refine ⟨c + 1, y', K + 2, Machine.run_trans ran (by rw [Machine.run_one, one]),
            ⟨rfl, le_rfl⟩, ?_⟩
          have more := Nat.mul_le_mul (le_max_right s (K + 2)) (Nat.le_add_left 1 c)
          omega
    · obtain ⟨rfl, enough⟩ := related
      cases entered : rule.enter z with
      | some x =>
          simp only [machine, entered, Option.some.injEq] at one
          subst one
          obtain ⟨k₀, bound, related⟩ := sound.enter entered
          exact ⟨0, z, k₀ + 1, rfl, ⟨k₀, related, le_rfl⟩, by omega⟩
      | none =>
          simp only [machine, entered, Option.map_eq_some_iff] at one
          obtain ⟨y', one, rfl⟩ := one
          have more := le_max_right s (K + 2)
          exact ⟨1, y', k, by rw [Machine.run_one, one], ⟨rfl, enough⟩, by omega⟩
  stop := by
    rintro k (x | z) y related stopped
    · obtain ⟨k₀, related, -⟩ := related
      cases holds : rule.test x with
      | true =>
          simp only [machine, holds, ite_true, Option.map_eq_none_iff] at stopped
          exact sound.stop holds related stopped
      | false =>
          simp only [machine, holds, Bool.false_eq_true, ite_false, Option.map_eq_none_iff]
            at stopped
          obtain ⟨c, ran⟩ := sound.leave holds related
          exact ⟨c, _, ran, stopped, sound.silent holds related⟩
    · obtain ⟨rfl, -⟩ := related
      cases entered : rule.enter z with
      | some x => simp [machine, entered] at stopped
      | none =>
          simp only [machine, entered, Option.map_eq_none_iff] at stopped
          exact ⟨0, z, rfl, stopped, rfl⟩

/-- **Two rules for one machine are one rule**: the second is tried where the first cannot be
entered. -/
def either (first second : Rule.{u} G) : Rule.{u} G where
  State := first.State ⊕ second.State
  fast :=
    { next := Sum.elim (fun x => (first.fast.next x).map .inl) fun x =>
        (second.fast.next x).map .inr
      seen := Sum.elim first.fast.seen second.fast.seen }
  enter y := ((first.enter y).map .inl).or ((second.enter y).map .inr)
  test := Sum.elim first.test second.test
  leave := Sum.elim first.leave second.leave

/-- Nothing has to be known about two rules to use both. -/
theorem Sound.either {first second : Rule.{u} G} {s₁ s₂ K₁ K₂ : ℕ}
    {R₁ : ℕ → first.State → Y → Prop} {R₂ : ℕ → second.State → Y → Prop}
    (sound₁ : first.Sound s₁ K₁ R₁) (sound₂ : second.Sound s₂ K₂ R₂) :
    (first.either second).Sound (max s₁ s₂) (max K₁ K₂)
      fun k => Sum.elim (R₁ k) (R₂ k) where
  seen := by
    rintro k (x | x) y related
    · exact sound₁.seen related
    · exact sound₂.seen related
  next := by
    rintro k (x | x) y p holds related one
    · obtain ⟨x', goes, rfl⟩ := Option.map_eq_some_iff.mp
        (show (first.fast.next x).map (Sum.inl (β := second.State)) = some p from one)
      obtain ⟨c, y', k', ran, related', paid⟩ := sound₁.next holds related goes
      have more := Nat.mul_le_mul_right c (le_max_left s₁ s₂)
      exact ⟨c, y', k', ran, related', by omega⟩
    · obtain ⟨x', goes, rfl⟩ := Option.map_eq_some_iff.mp
        (show (second.fast.next x).map (Sum.inr (α := first.State)) = some p from one)
      obtain ⟨c, y', k', ran, related', paid⟩ := sound₂.next holds related goes
      have more := Nat.mul_le_mul_right c (le_max_right s₁ s₂)
      exact ⟨c, y', k', ran, related', by omega⟩
  stop := by
    rintro k (x | x) y holds related stopped
    · simp only [Rule.either, Sum.elim_inl, Option.map_eq_none_iff] at stopped
      exact sound₁.stop holds related stopped
    · simp only [Rule.either, Sum.elim_inr, Option.map_eq_none_iff] at stopped
      exact sound₂.stop holds related stopped
  leave := by
    rintro k (x | x) y fails related
    · exact sound₁.leave fails related
    · exact sound₂.leave fails related
  silent := by
    rintro k (x | x) y fails related
    · exact sound₁.silent fails related
    · exact sound₂.silent fails related
  enter := by
    rintro p y entered
    rcases Option.or_eq_some_iff.mp entered with first | ⟨-, second⟩
    · obtain ⟨x, here, rfl⟩ := Option.map_eq_some_iff.mp first
      obtain ⟨k, bound, related⟩ := sound₁.enter here
      exact ⟨k, bound.trans (le_max_left _ _), related⟩
    · obtain ⟨x, here, rfl⟩ := Option.map_eq_some_iff.mp second
      obtain ⟨k, bound, related⟩ := sound₂.enter here
      exact ⟨k, bound.trans (le_max_right _ _), related⟩

end Rule

#print axioms Simulates.follows
#print axioms Simulates.passes
#print axioms Simulates.sees_iff
#print axioms Simulates.ends_within
#print axioms Simulates.ends_iff
#print axioms Simulates.of_read
#print axioms Simulates.union
#print axioms Simulates.given
#print axioms Simulates.comp
#print axioms GoesOnFor.trans
#print axioms GoesOnFor.after
#print axioms GoesOnFor.ends_within
#print axioms GoesOnFor.of_steps
#print axioms GoesOnFor.before
#print axioms simulates_mayGoOnFor
#print axioms mixed_follows
#print axioms mixed_sees
#print axioms mixed_ends
#print axioms mixed_passes
#print axioms Rule.Sound.simulates
#print axioms Rule.Sound.either

end Mettapedia.Machines.CreditSimulation
