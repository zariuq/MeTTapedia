module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFounded

/-!
# Reflective challenges to the scope of care

A sphere records which *other* parties count directly for one agent. With the
agent's own inclusion held fixed, the two constant spheres express self-only
and universal concern. These bits carry no information about intensity,
treatment of recipients, or how one might infer motives from behavior.

A challenge asks why two parties have different membership. The normative
assumption that a given distinction should be removed is explicit in the
choice of relation. Unlike one-way expansion in `Ethics.CareScopeDynamics`,
repair may include or exclude. Three issues are separate.

* Equality along the challenged pairs forces constancy exactly on each
  connected component.
* Recurrent tests, repair of tested disagreements and a well-founded
  decrease on actual revisions guarantee a coherent sphere is visited.
  A separate absorption law keeps a pole once reached.
* For autonomous updates, the existence of a natural rank characterizes
  eventual settlement from every initial sphere. A rank obtained from the
  conclusion supplies no independent evidence for a particular update rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.ReflectiveCare

open Relation (EqvGen)

universe u v

/-- Membership among other parties, excluding the agent's own coordinate. -/
abbrev Sphere (Person : Type u) := Person → Bool

variable {Person : Type u} {R : Person → Person → Prop}

/-- Both constant assignments are allowed. -/
def Pole (s : Sphere Person) : Prop := ∃ b, s = fun _ => b

/-- No challenged edge crosses the boundary of the sphere. -/
def Coherent (R : Person → Person → Prop) (s : Sphere Person) : Prop :=
  ∀ x y, R x y → s x = s y

/-- Challenged distinctions still present in a sphere. -/
def boundary (R : Person → Person → Prop) (s : Sphere Person) : Set (Person × Person) :=
  {p | R p.1 p.2 ∧ s p.1 ≠ s p.2}

theorem boundary_empty_iff (s : Sphere Person) :
    boundary R s = ∅ ↔ Coherent R s := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro empty x y edge
    by_contra diff
    exact empty (x, y) ⟨edge, diff⟩
  · exact fun h p hp => hp.2 (h p.1 p.2 hp.1)

/-- Connectivity ignores edge orientation because a challenge asks for equality. -/
def Connected (R : Person → Person → Prop) : Prop :=
  ∀ x y, EqvGen R x y

/-- The included parties form a union of whole components. -/
theorem coherent_iff_componentwise (s : Sphere Person) :
    Coherent R s ↔ ∀ x y, EqvGen R x y → s x = s y := by
  constructor
  · intro h x y path
    induction path with
    | rel x y edge => exact h x y edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · exact fun h x y edge => h x y (.rel _ _ edge)

theorem Pole.coherent {s : Sphere Person} (h : Pole s) : Coherent R s := by
  obtain ⟨_, rfl⟩ := h
  exact fun _ _ _ => rfl

/-- A disconnected pair is separated by the indicator of one component. -/
theorem connected_iff_only_poles [Nonempty Person] :
    Connected R ↔ ∀ s, Coherent R s → Pole s := by
  classical
  constructor
  · intro connected s h
    obtain ⟨x⟩ := ‹Nonempty Person›
    exact ⟨s x, funext fun y => (coherent_iff_componentwise s).mp h y x (connected y x)⟩
  · intro only x y
    let s : Sphere Person := fun z => decide (EqvGen R x z)
    have h : Coherent R s := by
      intro i j edge
      exact decide_eq_decide.mpr
        ⟨fun p => .trans _ _ _ p (.rel _ _ edge),
         fun p => .trans _ _ _ p (.symm _ _ (.rel _ _ edge))⟩
    obtain ⟨b, hb⟩ := only s h
    have same : s x = s y := by rw [hb]
    exact (decide_eq_decide.mp same).mp (.refl x)

section Scheduled

variable {test : ℕ → Person → Person → Prop} {run : ℕ → Sphere Person}
variable {Rank : Type v} [LT Rank] {rank : Sphere Person → Rank}

/-- Each designated pair gets tested arbitrarily late, with no bound on delays. -/
def Fair (R : Person → Person → Prop) (test : ℕ → Person → Person → Prop) : Prop :=
  ∀ x y, R x y → ∀ n, ∃ t ≥ n, test t x y

/-- A tested disagreement is resolved on the next step. This allows other
disagreements to appear. -/
def Repairs (R : Person → Person → Prop) (test : ℕ → Person → Person → Prop)
    (run : ℕ → Sphere Person) : Prop :=
  ∀ t x y, R x y → test t x y → run t x ≠ run t y → run (t + 1) x = run (t + 1) y

/-- Only changes from incoherent spheres must strictly decrease the rank. -/
def Descends (R : Person → Person → Prop) (rank : Sphere Person → Rank)
    (run : ℕ → Sphere Person) : Prop :=
  ∀ t, ¬Coherent R (run t) → run (t + 1) ≠ run t → rank (run (t + 1)) < rank (run t)

/-- A pole, once attained, survives the next step with its polarity unchanged. -/
def AbsorbsPoles (run : ℕ → Sphere Person) : Prop :=
  ∀ t, Pole (run t) → run (t + 1) = run t

/-- The same pole is occupied at all sufficiently late times. -/
def Settles (run : ℕ → Sphere Person) : Prop :=
  ∃ n, Pole (run n) ∧ ∀ t ≥ n, run t = run n

/-- If coherence were never reached, a minimal rank along the run would
force the sphere to stop changing. Every surviving disagreement would
then be tested and repaired. This works even for infinitely many parties. -/
theorem reaches_coherence [WellFoundedLT Rank]
    (fair : Fair R test) (repairs : Repairs R test run) (drops : Descends R rank run) :
    ∃ t, Coherent R (run t) := by
  by_contra never
  obtain ⟨_, ⟨n, rfl⟩, minimal⟩ := wellFounded_lt.has_min
    (Set.range fun t => rank (run t)) ⟨_, 0, rfl⟩
  have stable (t : ℕ) (ht : n ≤ t) : run t = run n := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      refine Eq.trans ?_ ih
      by_contra changed
      have drop := drops t (fun h => never ⟨t, h⟩) changed
      rw [ih] at drop
      exact minimal _ ⟨t + 1, rfl⟩ drop
  apply never
  refine ⟨n, fun x y edge => ?_⟩
  obtain ⟨t, ht, tested⟩ := fair x y edge n
  by_contra diff
  have eq := repairs t x y edge tested (by rw [stable t ht]; exact diff)
  rw [stable _ (ht.trans (Nat.le_succ t))] at eq
  exact diff eq

theorem settles_of_hit (absorb : AbsorbsPoles run) {n : ℕ} (hit : Pole (run n)) :
    Settles run := by
  refine ⟨n, hit, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => exact (absorb t (ih.symm ▸ hit)).trans ih

/-- A uniform guarantee over all fair schedules and all runs with these
laws. Neither an individual outcome nor a preference for a pole is fixed. -/
theorem settles [Nonempty Person] [WellFoundedLT Rank]
    (connected : Connected R) (fair : Fair R test) (repairs : Repairs R test run)
    (drops : Descends R rank run) (absorb : AbsorbsPoles run) : Settles run := by
  obtain ⟨n, h⟩ := reaches_coherence fair repairs drops
  exact settles_of_hit absorb (connected_iff_only_poles.mp connected _ h)

/-- Necessity here concerns *every* run satisfying the laws, for any fixed
choice of rank. A disconnected graph admits a stationary mixed sphere
even when all its edges are tested at every step. -/
theorem connected_iff_all_settle [Nonempty Person] [WellFoundedLT Rank]
    (rank : Sphere Person → Rank) :
    Connected R ↔ ∀ test run, Fair R test → Repairs R test run →
      Descends R rank run → AbsorbsPoles run → Settles run := by
  constructor
  · exact fun h _ _ => settles h
  · intro all
    apply connected_iff_only_poles.mpr
    intro s h
    obtain ⟨_, pole, _⟩ := all (fun _ => R) (fun _ => s)
      (fun _ _ edge n => ⟨n, le_rfl, edge⟩)
      (fun _ x y edge _ _ => h x y edge)
      (fun _ _ changed => (changed rfl).elim)
      (fun _ _ => rfl)
    exact pole

/-- A concrete sufficient rule. Never break an existing agreement on a
challenged pair, and whenever the sphere changes, resolve at least one
such disagreement. The initial boundary alone needs to be finite.
No direction of repair or predetermined pole is required. -/
theorem settles_of_permanent_repairs [Nonempty Person]
    (connected : Connected R) (fair : Fair R test) (repairs : Repairs R test run)
    (finite : (boundary R (run 0)).Finite)
    (preserve : ∀ t x y, R x y → run t x = run t y → run (t + 1) x = run (t + 1) y)
    (resolve : ∀ t, run (t + 1) ≠ run t →
      ∃ x y, R x y ∧ run t x ≠ run t y ∧ run (t + 1) x = run (t + 1) y) :
    Settles run := by
  let rank : Sphere Person → {s : Set (Person × Person) // s.Finite} := fun s =>
    ⟨boundary R (run 0) ∩ boundary R s, finite.subset fun _ h => h.1⟩
  have shrink (t : ℕ) : boundary R (run (t + 1)) ⊆ boundary R (run t) :=
    fun p h => ⟨h.1, fun eq => h.2 (preserve t p.1 p.2 h.1 eq)⟩
  have initial (t : ℕ) : boundary R (run t) ⊆ boundary R (run 0) := by
    induction t with
    | zero => exact fun _ h => h
    | succ t ih => exact fun _ h => ih (shrink t h)
  apply settles (rank := rank) connected fair repairs
  · intro t _ changed
    obtain ⟨x, y, edge, diff, eq⟩ := resolve t changed
    have old : (x, y) ∈ boundary R (run t) := ⟨edge, diff⟩
    exact ⟨fun _ h => ⟨h.1, shrink t h.2⟩,
      fun back => (back (a := (x, y)) ⟨initial t old, old⟩).2.2 eq⟩
  · intro t pole
    by_contra changed
    obtain ⟨x, y, edge, diff, _⟩ := resolve t changed
    exact diff (pole.coherent x y edge)

end Scheduled

section Autonomous

/-- Least hitting times give a rank on *all* states when a deterministic map
reaches the target from everywhere. No finite-state assumption is needed. -/
theorem reaches_iff_rank {State : Type u} (step : State → State) (target : State → Prop) :
    (∀ x, ∃ n, target (step^[n] x)) ↔
      ∃ rank : State → ℕ, ∀ x, ¬target x → rank (step x) < rank x := by
  classical
  constructor
  · intro hits
    refine ⟨fun x => Nat.find (hits x), fun x hx => ?_⟩
    have eq := Nat.find_comp_succ (hits x) (hits (step x)) hx
    exact (Nat.lt_succ_self _).trans_eq eq.symm
  · rintro ⟨rank, drop⟩ x
    induction h : rank x using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases done : target x
      · exact ⟨0, done⟩
      obtain ⟨t, ht⟩ := ih _ ((drop x done).trans_eq h) (step x) rfl
      exact ⟨t + 1, ht⟩

/-- The relevant target for settlement is a pole fixed by the map. A
transient visit to a pole does not suffice. The state here is the entire
sphere, with no hidden variables influencing the next update. -/
theorem settles_everywhere_iff_rank (step : Sphere Person → Sphere Person) :
    (∀ s, Settles fun n => step^[n] s) ↔
      ∃ rank : Sphere Person → ℕ, ∀ s,
        ¬(Pole s ∧ step s = s) → rank (step s) < rank s := by
  rw [← reaches_iff_rank step (fun s => Pole s ∧ step s = s)]
  constructor
  · intro h s
    obtain ⟨n, pole, stable⟩ := h s
    exact ⟨n, pole, (Function.iterate_succ_apply' step n s).symm.trans
      (stable _ (Nat.le_succ n))⟩
  · intro h s
    obtain ⟨n, pole, fixed⟩ := h s
    refine ⟨n, pole, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    change step^[n + k] s = step^[n] s
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed fixed]

end Autonomous

namespace AlternatingRepair

/-! A connected path with two leaves and one center. At each step the
center copies the leaf being tested. Every test resolves a disagreement,
but each repair reopens the disagreement with the opposite leaf. -/

def edge (x y : Option Bool) : Prop := x = none ∧ y ≠ none

def phase : ℕ → Bool
  | 0 => false
  | n + 1 => !(phase n)

def test (t : ℕ) (x y : Option Bool) : Prop := x = none ∧ y = some (phase t)

def run (t : ℕ) : Sphere (Option Bool)
  | none => !(phase t)
  | some b => b

theorem connected : Connected edge := by
  have path (x : Option Bool) : EqvGen edge none x := by
    cases x with
    | none => exact .refl _
    | some b => exact .rel _ _ ⟨rfl, by simp⟩
  exact fun x y => .trans _ _ _ (.symm _ _ (path x)) (path y)

theorem fair : Fair edge test := by
  rintro _ y ⟨rfl, hy⟩ n
  cases y with
  | none => exact (hy rfl).elim
  | some b =>
    by_cases h : b = phase n
    · exact ⟨n, le_rfl, rfl, congrArg some h⟩
    · exact ⟨n + 1, Nat.le_succ n, rfl, congrArg some (Bool.eq_not_iff.mpr h)⟩

theorem repairs : Repairs edge test run := by
  rintro t _ _ _ ⟨rfl, rfl⟩ _
  simp [run, phase]

theorem period_two (t : ℕ) : run (t + 2) = run t ∧ run (t + 1) ≠ run t := by
  constructor
  · funext x
    cases x <;> simp [run, phase]
  · intro h
    exact Bool.not_ne_self (!(phase t)) (congrFun h none)

theorem always_incoherent (t : ℕ) : ¬Coherent edge (run t) := fun h =>
  Bool.not_ne_self (phase t) (h none (some (phase t)) ⟨rfl, by simp⟩)

/-- Absorption holds vacuously because the run never visits either pole. -/
theorem obstruction : AbsorbsPoles run ∧ ¬Settles run := by
  have never (t : ℕ) (h : Pole (run t)) := always_incoherent t h.coherent
  exact ⟨fun t h => (never t h).elim, fun ⟨t, h, _⟩ => never t h⟩

theorem no_descent {Rank : Type v} [LT Rank] [WellFoundedLT Rank]
    (rank : Sphere (Option Bool) → Rank) : ¬Descends edge rank run := by
  intro drops
  obtain ⟨t, h⟩ := reaches_coherence fair repairs drops
  exact always_incoherent t h

end AlternatingRepair

/-- Absorption has independent force. A run switching between poles can
pass every test at every time. There is no disagreement to repair. -/
theorem switching_poles [Nonempty Person] (R : Person → Person → Prop) :
    ∃ run : ℕ → Sphere Person, (∀ t, Pole (run t)) ∧
      Fair R (fun _ => R) ∧ Repairs R (fun _ => R) run ∧
      Descends R (fun _ => 0 : Sphere Person → ℕ) run ∧ ¬Settles run := by
  let run : ℕ → Sphere Person := fun t _ => AlternatingRepair.phase t
  have pole (t : ℕ) : Pole (run t) := ⟨_, rfl⟩
  refine ⟨run, pole, fun _ _ edge n => ⟨n, le_rfl, edge⟩,
    fun _ _ _ _ _ _ => rfl, fun t h _ => (h (pole t).coherent).elim, ?_⟩
  rintro ⟨t, _, stable⟩
  obtain ⟨x⟩ := ‹Nonempty Person›
  exact Bool.not_ne_self (AlternatingRepair.phase t) (congrFun (stable _ (Nat.le_succ t)) x)

end Mettapedia.CognitiveArchitecture.ReflectiveCare
