module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# What bounded observers know about an iteration

Consider the program that applies its supplied endomorphism repeatedly
to an initial point. Two lengths are observationally equal at a state
bound exactly when a saturating counter and all clocks up to that bound
agree. The result uses the actual orbit, not the size of the monoid of
all state transformations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.FiniteIteration

open Function

structure Probe where
  State : Type
  finite : Finite State
  tick : State → State
  start : State

attribute [instance] Probe.finite

def run (p : Probe) (n : ℕ) := p.tick^[n] p.start

noncomputable def size (p : Probe) := Nat.card p.State

@[simp] theorem run_zero (p : Probe) : run p 0 = p.start := rfl

theorem run_succ (p : Probe) (n : ℕ) :
    run p (n+1) = p.tick (run p n) := Function.iterate_succ_apply' ..

theorem size_pos (p : Probe) : 0 < size p := by
  let : Nonempty p.State := ⟨p.start⟩
  exact Nat.card_pos

def counter (k : ℕ) : Probe where
  State := Fin (k+1)
  finite := inferInstance
  start := 0
  tick x := ⟨min (x.val+1) k, Nat.lt_succ_of_le (min_le_right ..)⟩

def clock (d : ℕ) (pos : 0 < d) : Probe where
  State := Fin d
  finite := inferInstance
  start := ⟨0,pos⟩
  tick x := ⟨(x.val+1)%d,Nat.mod_lt _ pos⟩

@[simp] theorem size_counter (k : ℕ) : size (counter k) = k+1 := by
  change Nat.card (Fin (k+1)) = _
  simp

@[simp] theorem size_clock (d : ℕ) (pos : 0 < d) : size (clock d pos) = d := by
  change Nat.card (Fin d) = _
  simp

theorem counter_value (k n : ℕ) : (run (counter k) n : Fin (k+1)).val = min n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ]
    change min ((run (counter k) n : Fin (k+1)).val + 1) k = _
    rw [ih]
    omega

theorem clock_value (d : ℕ) (pos : 0 < d) (n : ℕ) :
    (run (clock d pos) n : Fin d).val = n % d := by
  induction n with
  | zero => exact (Nat.zero_mod _).symm
  | succ n ih =>
    rw [run_succ]
    change ((run (clock d pos) n : Fin d).val + 1) % d = _
    rw [ih, Nat.mod_add_mod]

/-- A transient and a positive return period together fit in the
state budget. Neither is assumed to be minimal. -/
theorem orbit (p : Probe) :
    ∃ a d, 0 < d ∧ a + d ≤ size p ∧ IsPeriodicPt p.tick d (run p a) := by
  let _ := Fintype.ofFinite p.State
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin (size p+1) => run p x.val)
    (by rw [Fintype.card_fin, size, Nat.card_eq_fintype_card]; exact Nat.lt_succ_self _)
  have pick (x y : Fin (size p+1)) (h : x < y) (eq : run p x.val = run p y.val) :
      ∃ a d, 0 < d ∧ a + d ≤ size p ∧ IsPeriodicPt p.tick d (run p a) := by
    refine ⟨x.val,y.val-x.val,by omega,by omega,?_⟩
    change p.tick^[y.val-x.val] (p.tick^[x.val] p.start) = _
    rw [← iterate_add_apply, Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp h.le)]
    exact eq.symm
  rcases ne.lt_or_gt with lt | gt
  · exact pick i j lt same
  · exact pick j i gt same.symm

theorem later {p : Probe} {a d n k : ℕ} (period : IsPeriodicPt p.tick d (run p a))
    (large : a ≤ n) (late : a ≤ k) (congruent : Nat.ModEq d n k) :
    run p n = run p k := by
  have eq : (n-a)%d = (k-a)%d := Nat.ModEq.sub large late congruent (Nat.ModEq.refl a)
  have cut (j : ℕ) (h : a ≤ j) :
      run p j = p.tick^[(j-a)%d] (run p a) := by
    rw [period.iterate_mod_apply]
    unfold run
    rw [← iterate_add_apply, Nat.sub_add_cancel h]
  rw [cut n large, cut k late, eq]

def Same (budget n k : ℕ) : Prop :=
  ∀ p : Probe, size p ≤ budget → run p n = run p k

theorem same_iff (budget n k : ℕ) :
    Same budget n k ↔ min n (budget-1) = min k (budget-1) ∧
      ∀ d, 0 < d → d ≤ budget → n % d = k % d := by
  constructor
  · intro test
    constructor
    · by_cases h : budget = 0
      · simp [h]
      have r := test (counter (budget-1)) (by rw [size_counter]; omega)
      exact (counter_value _ n).symm.trans ((congrArg Fin.val r).trans (counter_value _ k))
    · intro d pos le
      have r := test (clock d pos) (by rwa [size_clock])
      rw [← clock_value d pos n, ← clock_value d pos k,r]
  · rintro ⟨cut,clocks⟩ p fits
    by_cases h : n = k
    · rw [h]
    obtain ⟨a,d,pos,space,period⟩ := orbit p
    exact later period (by omega) (by omega) (clocks d pos (by omega))

/-- The least common clock is computable without generating a state
space of endomorphisms. -/
def period (d : ℕ) := (Finset.range d).lcm Nat.succ

theorem period_pos (d : ℕ) : 0 < period d := Nat.pos_of_ne_zero
  (Finset.lcm_ne_zero_iff.mpr (fun x _ => Nat.succ_ne_zero x))

theorem divides_period {p d : ℕ} (pos : 0 < p) (le : p ≤ d) : p ∣ period d := by
  cases p with
  | zero => omega
  | succ p => exact Finset.dvd_lcm (f := Nat.succ) (Finset.mem_range.mpr le)

theorem clocks_iff (d n k : ℕ) :
    (∀ p, 0 < p → p ≤ d → n % p = k % p) ↔ Nat.ModEq (period d) n k := by
  constructor
  · intro test
    rcases Nat.le_total n k with le | le
    · exact (Nat.modEq_iff_dvd' le).mpr (Finset.lcm_dvd fun p mem =>
        (Nat.modEq_iff_dvd' le).mp (test (p+1) (by omega) (Finset.mem_range.mp mem)))
    · exact ((Nat.modEq_iff_dvd' le).mpr (Finset.lcm_dvd (f := Nat.succ) fun p mem =>
        (Nat.modEq_iff_dvd' le).mp (test (p+1) (by omega) (Finset.mem_range.mp mem)).symm)).symm
  · exact fun h _ pos le => h.of_dvd (divides_period pos le)

theorem criterion (d n k : ℕ) :
    Same d n k ↔ min n (d-1) = min k (d-1) ∧ Nat.ModEq (period d) n k := by
  rw [same_iff, clocks_iff]

def width (d : ℕ) := d - 1 + period d

def compress (d n : ℕ) :=
  if n < d - 1 then n else d - 1 + (n - (d - 1)) % period d

theorem small (d n : ℕ) : compress d n < width d := by
  have bound := Nat.mod_lt (n - (d-1)) (period_pos d)
  unfold compress width
  split <;> omega

theorem compress_sound (d n : ℕ) : Same d (compress d n) n := by
  rw [criterion, compress]
  split
  · exact ⟨rfl,Nat.ModEq.refl _⟩
  · rename_i h
    refine ⟨by omega,?_⟩
    have eq := (Nat.mod_modEq (n - (d - 1)) (period d)).add_left (d-1)
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at eq

theorem minimal {d n k : ℕ} (same : Same d n k) : compress d n ≤ k := by
  obtain ⟨cap, eq⟩ := (criterion d _ _).mp same
  obtain ⟨bound, smallEq⟩ := (criterion d _ _).mp (compress_sound d n)
  have short := small d n
  unfold width at short
  by_cases h : k < d - 1
  · omega
  · exact (smallEq.trans eq).le_of_lt_add (by omega)

theorem code_fixed {d n : ℕ} (h : n < width d) : compress d n = n := by
  have ⟨cap,eq⟩ := (criterion d _ _).mp (compress_sound d n)
  have short := small d n
  unfold width at short h
  by_cases early : n < d - 1
  · omega
  · exact Nat.le_antisymm (eq.le_of_lt_add (by omega)) (eq.symm.le_of_lt_add (by omega))

theorem compress_eq_iff (d n k : ℕ) :
    compress d n = compress d k ↔ Same d n k := by
  constructor
  · intro eq p le
    have a := compress_sound d n p le
    rw [eq] at a
    exact a.symm.trans (compress_sound d k p le)
  · intro h
    exact le_antisymm (minimal fun p le => (h p le).trans (compress_sound d k p le).symm)
      (minimal fun p le => (h p le).symm.trans (compress_sound d n p le).symm)

/-- Every sufficient memory, including one that stores learned
procedures rather than lengths, must represent at least this many
states. The compression attains the bound. -/
theorem capacity {M : Type*} [Finite M] (d : ℕ) (key : ℕ → M)
    (ok : ∀ n k, key n = key k → Same d n k) : width d ≤ Nat.card M := by
  let f : Fin (width d) → M := fun i => key i.val
  have inj : Function.Injective f := by
    intro i j h
    have eq := (compress_eq_iff d _ _).mpr (ok i j h)
    rw [code_fixed i.isLt,code_fixed j.isLt] at eq
    exact Fin.ext eq
  simpa using Nat.card_le_card_of_injective f inj

def key (d n : ℕ) : Fin (width d) := ⟨compress d n,small d n⟩

theorem tight (d n k : ℕ) : key d n = key d k ↔ Same d n k :=
  Fin.ext_iff.trans (compress_eq_iff d n k)

theorem reached (d : ℕ) : Function.Surjective (key d) :=
  fun i => ⟨i.val,Fin.ext (code_fixed i.isLt)⟩

theorem four_states :
    width 4 = 15 ∧ compress 4 1000000 = 4 ∧ Same 4 3 15 ∧
      ¬ Same 4 2 14 ∧ ¬ Same 4 3 4 := by
  simp only [← compress_eq_iff]
  decide +kernel

theorem cannot_refine :
    ¬ ∃ decode : Fin (width 4) → Fin (width 5), ∀ n, decode (key 4 n) = key 5 n := by
  rintro ⟨decode,correct⟩
  have eq := congrArg decode ((tight ..).mpr four_states.2.2.1)
  rw [correct,correct] at eq
  have beyond := (tight ..).mp eq
  have cap := ((criterion ..).mp beyond).1
  exact (by decide : min 3 (5 - 1) ≠ min 15 (5 - 1)) cap

theorem Same.weaken {b d n k : ℕ} (same : Same d n k) (le : b ≤ d) :
    Same b n k :=
  fun p h => same p (le_trans h le)

theorem Same.add_right {d n k : ℕ} (same : Same d n k) (i : ℕ) :
    Same d (n+i) (k+i) := by
  intro p h
  have eq := same p h
  unfold run at eq ⊢
  rw [Nat.add_comm n, Nat.add_comm k, iterate_add_apply, iterate_add_apply, eq]

theorem Same.add {d n k m j : ℕ} (a : Same d n k) (b : Same d m j) :
    Same d (n+m) (k+j) := by
  intro p h
  exact (a.add_right m p h).trans (by simpa only [Nat.add_comm _ k] using b.add_right k p h)

theorem Same.mul_right {d n k : ℕ} (same : Same d n k) (i : ℕ) :
    Same d (n*i) (k*i) := by
  induction i with
  | zero => intro p h; simp
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.add same

theorem Same.mul {d n k m j : ℕ} (a : Same d n k) (b : Same d m j) :
    Same d (n*m) (k*j) := by
  intro p h
  exact (a.mul_right m p h).trans (by simpa only [Nat.mul_comm _ k] using b.mul_right k p h)

theorem truncate {b d : ℕ} (le : b ≤ d) (n : ℕ) :
    compress b (compress d n) = compress b n :=
  (compress_eq_iff ..).mpr ((compress_sound d n).weaken le)

theorem split_at_next (d : ℕ) (pos : 0 < d) :
    Same d (d-1) (width d) ∧ ¬ Same (d+1) (d-1) (width d) := by
  have clockLarge := period_pos d
  constructor
  · rw [criterion, width]
    refine ⟨by omega,?_⟩
    simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (period d))).symm.add_left (d-1)
  · intro test
    have cap := ((criterion ..).mp test).1
    unfold width at cap
    omega

end Mettapedia.Computability.FiniteIteration
