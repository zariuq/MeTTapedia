module

public import Mettapedia.Computability.FiniteIteration

/-!
# Compatible finite observations of a Church iterator

A family coherent under maps of pointed endomorphisms need not be
one finite iteration. Every finite panel of tests is nonetheless
explained by one length. Count a transient and record clock phases
to distinguish honest lengths from coherent extra points.

The comparison is at the level of sets and actions. No topological
isomorphism or effective choice of arbitrary families is asserted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.FiniteIteration

open Function

abbrev Response := ∀ p : Probe, p.State

def Uniform (x : Response) : Prop :=
  ∀ p q : Probe, ∀ f : p.State → q.State, f p.start = q.start →
    Semiconj f p.tick q.tick → f (x p) = x q

def Fits (x : Response) : Prop :=
  ∀ {J : Type} [Finite J] (tests : J → Probe), ∃ n, ∀ j, x (tests j) = run (tests j) n

def numeral (n : ℕ) : Response := fun p => run p n

theorem numeral_uniform (n : ℕ) : Uniform (numeral n) := by
  intro p q f starts step
  unfold numeral run
  rw [step.iterate_right n p.start,starts]

variable {x : Response}

theorem Uniform.fits (h : Uniform x) : Fits x := by
  intro J finite tests
  let states := ∀ j, (tests j).State
  let tuple (n : ℕ) : states := fun j => run (tests j) n
  let move (s : states) : states := fun j => (tests j).tick (s j)
  let orbitSet := Set.range tuple
  have closed (s : orbitSet) : move s.val ∈ orbitSet := by
    obtain ⟨s,n,rfl⟩ := s
    exact ⟨n+1,funext fun j => run_succ _ _⟩
  let panel : Probe :=
    ⟨orbitSet, inferInstance,fun s => ⟨move s.val,closed s⟩,⟨tuple 0,0,rfl⟩⟩
  let output : orbitSet := x panel
  obtain ⟨n,eq⟩ := output.property
  refine ⟨n,fun j => ?_⟩
  have projects := h panel (tests j) (fun s => (s : orbitSet).val j) rfl (fun _ => rfl)
  exact projects.symm.trans (congrFun eq j).symm

theorem Fits.uniform (h : Fits x) : Uniform x := by
  intro p q f starts step
  obtain ⟨n, eq⟩ := h (fun i : Bool => if i then p else q)
  have a : x p = run p n := eq true
  have b : x q = run q n := eq false
  rw [a,b]
  exact numeral_uniform n p q f starts step

theorem uniform_iff : Uniform x ↔ Fits x := ⟨Uniform.fits,Fits.uniform⟩

theorem numeral_injective : Injective numeral := by
  intro i j h
  let k := i+j+1
  have cap := congrArg (fun y : Response => (y (counter k) : Fin (k+1)).val) h
  change (run (counter k) i : Fin (k+1)).val = (run (counter k) j : Fin (k+1)).val at cap
  rw [counter_value,counter_value] at cap
  unfold k at cap
  omega

def prefixAt (x : Response) (k : ℕ) : ℕ :=
  (x (counter k) : Fin (k+1)).val

def phase (x : Response) (k : ℕ) (pos : 0 < k) : Fin k := x (clock k pos)

theorem Uniform.pair (h : Uniform x) (p q : Probe) :
    ∃ n, x p = run p n ∧ x q = run q n := by
  obtain ⟨n,eq⟩ := h.fits (fun i : Bool => if i then p else q)
  exact ⟨n,eq true,eq false⟩

/-- A single unsaturated counter determines the response on every
finite machine, regardless of its size. -/
theorem Uniform.recognize (h : Uniform x) {k : ℕ} (seen : prefixAt x k < k) :
    x = numeral (prefixAt x k) := by
  funext p
  obtain ⟨n,here,there⟩ := h.pair (counter k) p
  have cap : prefixAt x k = min n k := by rw [prefixAt,here,counter_value]
  have eq : n = prefixAt x k := by omega
  exact there.trans (congrArg (run p) eq)

theorem Uniform.definable_iff (h : Uniform x) :
    (∃! n, x = numeral n) ↔ ∃ k, prefixAt x k < k := by
  constructor
  · rintro ⟨n,rfl,_⟩
    refine ⟨n+1,?_⟩
    rw [prefixAt,numeral,counter_value]
    omega
  · rintro ⟨k, seen⟩
    exact ⟨_,h.recognize seen,fun _ e => numeral_injective (e.symm.trans (h.recognize seen))⟩

/-- Bounded per-test witnesses can be promoted to a single witness.
The bound is on the length of an explanation, not on the number of
states the observer may have. -/
theorem Uniform.bounded_iff (h : Uniform x) :
    (∃ n, x = numeral n) ↔
      ∃ bound, ∀ p : Probe, ∃ n ≤ bound, x p = run p n := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,fun p => ⟨n,le_rfl,rfl⟩⟩
  · rintro ⟨b, ability⟩
    obtain ⟨n,small,e⟩ := ability (counter (b+1))
    have cap : prefixAt x (b+1) = min n (b+1) := by rw [prefixAt,e,counter_value]
    exact ⟨_, h.recognize (k := b+1) (by omega)⟩

def resolution (d : ℕ) : Probe where
  State := Fin (width d)
  finite := inferInstance
  start := key d 0
  tick i := key d (i.val+1)

theorem simulated (d n : ℕ) : run (resolution d) n = key d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih]
    exact (tight d _ _).mpr ((compress_sound d n).add_right 1)

def atBound (x : Response) (d : ℕ) : Fin (width d) := x (resolution d)

theorem Uniform.predict (h : Uniform x) {d : ℕ} (p : Probe) (fits : size p ≤ d) :
    x p = run p (atBound x d).val := by
  obtain ⟨n,hp,hd⟩ := h.pair p (resolution d)
  rw [hp,atBound,hd,simulated]
  exact (compress_sound d n p fits).symm

structure Limit where
  level : ∀ d, Fin (width d)
  restrict : ∀ {a b : ℕ}, a ≤ b → key a (level b).val = level a

def readLimit (x : Response) (h : Uniform x) : Limit where
  level := atBound x
  restrict := by
    intro a b le
    obtain ⟨n,ha,hb⟩ := h.pair (resolution a) (resolution b)
    rw [atBound,atBound,ha,hb,simulated,simulated]
    exact Fin.ext (truncate le n)

noncomputable def Limit.observe (l : Limit) : Response :=
  fun p => run p (l.level (size p)).val

theorem Limit.observe_eq (l : Limit) {d : ℕ} (p : Probe) (h : size p ≤ d) :
    l.observe p = run p (l.level d).val := by
  rw [Limit.observe, ← l.restrict h]
  exact compress_sound _ _ p le_rfl

theorem Limit.uniform (l : Limit) : Uniform l.observe := by
  intro p q f starts step
  let d := max (size p) (size q)
  rw [l.observe_eq (d := d) p (le_max_left ..),l.observe_eq (d := d) q (le_max_right ..)]
  exact numeral_uniform _ p q f starts step

theorem Limit.read_back (l : Limit) : readLimit l.observe l.uniform = l := by
  have eq (d : ℕ) : (readLimit l.observe l.uniform).level d = l.level d := by
    let r := max d (size (resolution d))
    change l.observe (resolution d) = _
    rw [l.observe_eq (d := r) _ (le_max_right ..), simulated]
    exact l.restrict (le_max_left ..)
  have ext : ∀ l' l'' : Limit, l'.level = l''.level → l' = l'' := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    congr
  exact ext _ _ (funext eq)

noncomputable def equivalence : {x : Response // Uniform x} ≃ Limit where
  toFun x := readLimit x.val x.property
  invFun l := ⟨l.observe,l.uniform⟩
  left_inv x := Subtype.ext (funext fun p => (x.property.predict p le_rfl).symm)
  right_inv := Limit.read_back

theorem Uniform.least_length (h : Uniform x) (d : ℕ) {n : ℕ}
    (explains : ∀ p : Probe, size p ≤ d → x p = run p n) :
    (atBound x d).val ≤ n := by
  have fit : Same d (atBound x d).val n :=
    fun p le => (h.predict p le).symm.trans (explains p le)
  have short := minimal fit
  rwa [code_fixed (atBound x d).isLt] at short

theorem Uniform.limit_bounded_iff (h : Uniform x) :
    (∃ n, x = numeral n) ↔ ∃ k, ∀ d, (atBound x d).val ≤ k := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,fun d => h.least_length d (fun _ _ => rfl)⟩
  · rintro ⟨k,cap⟩
    exact h.bounded_iff.mpr ⟨k,fun p => ⟨_,cap _,h.predict p le_rfl⟩⟩

theorem survey (hx : Uniform x) {y : Response} (hy : Uniform y) :
    x = y ↔
      (∀ k, prefixAt x k = prefixAt y k) ∧ (∀ d h, phase x d h = phase y d h) := by
  constructor
  · intro eq
    rw [eq]; exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  · rintro ⟨counterEq,clockEq⟩
    funext p
    have pos := size_pos p
    have h : Same (size p) (atBound x (size p)).val (atBound y (size p)).val := by
      apply (same_iff ..).mpr
      constructor
      · let k := size p - 1
        have fits : size (counter k) ≤ size p := by simp only [size_counter,k]; omega
        have eq := counterEq k
        rw [prefixAt,prefixAt,hx.predict _ fits,hy.predict _ fits,counter_value,counter_value] at eq
        exact eq
      · intro d hd le
        have fits : size (clock d hd) ≤ size p := by rwa [size_clock]
        have eq := congrArg Fin.val (clockEq d hd)
        unfold phase at eq
        rw [hx.predict _ fits,hy.predict _ fits,clock_value,clock_value] at eq
        exact eq
    exact (hx.predict p le_rfl).trans ((h p le_rfl).trans (hy.predict p le_rfl).symm)

/-- Residues indexed by all positive moduli, ordered by divisibility. -/
structure Phases where
  digit : ∀ d : ℕ, 0 < d → Fin d
  consistent : ∀ d k hd hk, d ∣ k →
    (digit k hk).val % d = (digit d hd).val

@[ext] theorem Phases.ext {a b : Phases} (same : ∀ d hd, a.digit d hd = b.digit d hd) :
    a = b := by
  have eq : a.digit = b.digit := funext fun d => funext (same d)
  cases a
  cases b
  congr

def phasesOf (x : Response) (h : Uniform x) : Phases where
  digit := phase x
  consistent d k hd hk divides := by
    obtain ⟨n,here,there⟩ := h.pair (clock d hd) (clock k hk)
    unfold phase
    rw [here,there,clock_value,clock_value,Nat.mod_mod_of_dvd _ divides]

namespace Phases

variable (r : Phases)

def lengthAt (d : ℕ) := period d + (r.digit (period d) (period_pos d)).val

theorem large (d : ℕ) : d ≤ r.lengthAt d := by
  have le : d ≤ period d := by
    cases d with
    | zero => exact Nat.zero_le _
    | succ k => exact Nat.le_of_dvd (period_pos _) (divides_period (by omega) le_rfl)
  exact le_trans le (Nat.le_add_right ..)

theorem at_clock {d k : ℕ} (pos : 0 < k) (le : k ≤ d) :
    r.lengthAt d % k = (r.digit k pos).val := by
  have h := divides_period pos le
  rw [lengthAt, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]
  exact r.consistent _ _ _ _ h

def limit : Limit where
  level d := key d (r.lengthAt d)
  restrict {a b} le := by
    refine Fin.ext ((truncate le _).trans ((compress_eq_iff ..).mpr ?_))
    have ha := r.large a
    have hb := r.large b
    rw [same_iff]
    exact ⟨by omega,fun d pos fits =>
      (r.at_clock pos (le_trans fits le)).trans (r.at_clock pos fits).symm⟩

noncomputable def response : Response := r.limit.observe

theorem at_probe (p : Probe) (d : ℕ) (fits : size p ≤ d) :
    r.response p = run p (r.lengthAt d) :=
  (r.limit.observe_eq p fits).trans (compress_sound d _ p fits)

theorem capped (k : ℕ) : prefixAt r.response k = k := by
  rw [prefixAt, r.at_probe _ (k+1) (by simp), counter_value]
  exact min_eq_right ((Nat.le_succ k).trans (r.large _))

theorem reads_phase {k : ℕ} (pos : 0 < k) : phase r.response k pos = r.digit k pos := by
  apply Fin.ext
  rw [phase, r.at_probe _ k (by simp), clock_value]
  exact r.at_clock pos le_rfl

theorem not_finite (n : ℕ) : r.response ≠ numeral n := by
  intro eq
  have full := r.capped (n+1)
  rw [eq,prefixAt,numeral,counter_value] at full
  omega

theorem response_injective : Injective response := by
  intro a b eq
  apply Phases.ext
  intro k pos
  rw [← reads_phase,← reads_phase,eq]

end Phases

noncomputable def realize : ℕ ⊕ Phases → {x : Response // Uniform x}
  | .inl n => ⟨numeral n,numeral_uniform n⟩
  | .inr r => ⟨r.response,r.limit.uniform⟩

theorem realize_injective : Injective realize := by
  rintro (n|r) (k|s) e
  · exact congrArg Sum.inl (numeral_injective (congrArg Subtype.val e))
  · exact (s.not_finite n (congrArg Subtype.val e.symm)).elim
  · exact (r.not_finite k (congrArg Subtype.val e)).elim
  · exact congrArg Sum.inr (Phases.response_injective (congrArg Subtype.val e))

theorem realize_surjective : Surjective realize := by
  rintro ⟨x,h⟩
  by_cases seen : ∃ k, prefixAt x k < k
  · obtain ⟨k,first⟩ := seen
    exact ⟨.inl _,Subtype.ext (h.recognize first).symm⟩
  · let r := phasesOf x h
    refine ⟨.inr r,Subtype.ext ((survey r.limit.uniform h).mpr ⟨?_,?_⟩)⟩
    · intro k
      change prefixAt r.response k = prefixAt x k
      rw [r.capped]
      exact Nat.le_antisymm (Nat.le_of_not_gt fun shorter => seen ⟨k,shorter⟩)
        (Nat.le_of_lt_succ (x (counter k) : Fin (k+1)).isLt)
    · exact fun _ hd => r.reads_phase hd

/-- Set-level classification: ordinary lengths and a disjoint
remainder with coherent residues at every positive modulus. -/
noncomputable def classification : (ℕ ⊕ Phases) ≃ {x : Response // Uniform x} :=
  Equiv.ofBijective realize ⟨realize_injective,realize_surjective⟩

def zeroPhase : Phases where
  digit _ pos := ⟨0,pos⟩
  consistent _ _ _ _ _ := Nat.zero_mod _

theorem finite_panels_without_length :
    Fits zeroPhase.response ∧ ¬ ∃ n, zeroPhase.response = numeral n :=
  ⟨zeroPhase.limit.uniform.fits,fun ⟨n,h⟩ => zeroPhase.not_finite n h⟩

end Mettapedia.Computability.FiniteIteration
