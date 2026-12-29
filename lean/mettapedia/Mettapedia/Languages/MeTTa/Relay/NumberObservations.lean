module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Equivalence
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation.SetEliminators

/-!
# Reading a natural number from its observations

The protocol used here is to offer a transition to each smaller number.
It is the membership graph of the finite ordinals in the set model.
The observations are closed OSLF formulas using only forward steps.
A representation can have several successors for the same member.

The correspondence requires the specified transitions to present exactly
the members. It makes no claim about arbitrary reductions of a term.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.Relay.NumberObservations

open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation
  (numeral numeral_succ mem_omega_iff numeral_mem_omega)

set_option autoImplicit false
universe u v

/-- A finite collection of required moves and the possible targets. -/
structure Tests where
  required : Formula 0
  targets : Formula 0

def Tests.exactly (t : Tests) (label : StepLabel) : Formula 0 :=
  .and t.required (.necessarily label t.targets)

/-- At n + 1 keep the old moves and require a move to a copy of n.
A move to any earlier number is still allowed. -/
def tests (label : StepLabel) : Nat → Tests
  | 0 => ⟨.top, .bot⟩
  | n + 1 =>
    let t := tests label n
    let this := t.exactly label
    ⟨.and t.required (.possibly label this), .or this t.targets⟩

def number (label : StepLabel) (n : Nat) := (tests label n).exactly label

theorem behavioural (label : StepLabel) (n : Nat) : (number label n).behavioural = true := by
  have pair : (tests label n).required.behavioural = true ∧
      (tests label n).targets.behavioural = true := by
    induction n with
    | zero => simp [tests, Formula.behavioural]
    | succ n ih => simp [tests, Tests.exactly, Formula.behavioural, ih.1, ih.2]
  simp [number, Tests.exactly, Formula.behavioural, pair.1, pair.2]

variable {X : Type u} {S : NativeStructure X} {label : StepLabel} {denote : X → ZFSet.{v}}

/-- A witness for each smaller value, with no restriction yet on others. -/
theorem required_iff (S : NativeStructure X) (label : StepLabel) (n : Nat) (x : X) :
    S.sat Env.closed (tests label n).required x ↔
      ∀ k < n, ∃ y, S.step x label y ∧ S.sat Env.closed (number label k) y := by
  induction n with
  | zero => simp [tests, NativeStructure.sat]
  | succ n ih =>
    simp only [tests, NativeStructure.sat, ih]
    constructor
    · rintro ⟨less, last⟩ k lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · exact less k h
      · exact last
    · exact fun all => ⟨fun k hk => all k (by omega), all n (by omega)⟩

theorem targets_iff (S : NativeStructure X) (label : StepLabel) (n : Nat) (y : X) :
    S.sat Env.closed (tests label n).targets y ↔
      ∃ k < n, S.sat Env.closed (number label k) y := by
  induction n with
  | zero => simp [tests, NativeStructure.sat]
  | succ n ih =>
    simp only [tests, NativeStructure.sat, ih]
    constructor
    · rintro (last | ⟨k, lt, h⟩)
      · exact ⟨n, by omega, last⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, lt, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hk | rfl
      · exact Or.inr ⟨k, hk, h⟩
      · exact Or.inl h

/-- Recognition is unambiguous even in a graph with no given set model. -/
theorem unique {n m : Nat} {x : X} (hn : S.sat Env.closed (number label n) x)
    (hm : S.sat Env.closed (number label m) x) : n = m := by
  have apart : ∀ i j, i < j → ∀ y, S.sat Env.closed (number label i) y →
      S.sat Env.closed (number label j) y → False := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro j lt y a b
      simp only [number, Tests.exactly, NativeStructure.sat] at a b
      obtain ⟨z, step, hz⟩ := (required_iff S label j y).mp b.1 i lt
      obtain ⟨k, hk, small⟩ := (targets_iff S label i z).mp (a.2 z step)
      exact ih k hk i hk z small hz
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => apart m n h x hm hn)
    (Nat.le_of_not_gt fun h => apart n m h x hn hm)

/-- Every observed target denotes a member, and every member is observable. -/
def Presents (S : NativeStructure X) (label : StepLabel) (denote : X → ZFSet.{v}) : Prop :=
  ∀ x z, z ∈ denote x ↔ ∃ y, S.step x label y ∧ denote y = z

private theorem exact_set (p : Presents S label denote) (t : Tests) (a : ZFSet.{v})
    (lo : ∀ x, S.sat Env.closed t.required x ↔ a ⊆ denote x)
    (hi : ∀ x, S.sat Env.closed t.targets x ↔ denote x ∈ a) (x : X) :
    S.sat Env.closed (t.exactly label) x ↔ denote x = a := by
  simp only [Tests.exactly, NativeStructure.sat, lo, hi]
  constructor
  · rintro ⟨lower, upper⟩
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, step, rfl⟩ := (p x z).mp hz
      exact upper y step
    · exact fun hz => lower hz
  · intro h
    refine ⟨fun z hz => h.symm ▸ hz, fun y step => ?_⟩
    rw [← h]
    exact (p x _).mpr ⟨y, step, rfl⟩

theorem tests_iff (p : Presents S label denote) (n : Nat) :
    (∀ x, S.sat Env.closed (tests label n).required x ↔ numeral n ⊆ denote x) ∧
    (∀ x, S.sat Env.closed (tests label n).targets x ↔ denote x ∈ numeral n) := by
  induction n with
  | zero => simp [tests, NativeStructure.sat, numeral, ZFSet.subset_def]
  | succ n ih =>
    have exact_n := exact_set p (tests label n) (numeral n) ih.1 ih.2
    constructor
    · intro x
      simp only [tests, NativeStructure.sat, ih.1, exact_n, numeral_succ]
      rw [← p x (numeral n)]
      constructor
      · rintro ⟨smaller, last⟩ z hz
        rcases ZFSet.mem_insert_iff.mp hz with rfl | earlier
        · exact last
        · exact smaller earlier
      · intro all
        exact ⟨fun _ h => all (ZFSet.mem_insert_iff.mpr (.inr h)),
          all (ZFSet.mem_insert_iff.mpr (.inl rfl))⟩
    · intro x
      simp only [tests, NativeStructure.sat, ih.2, exact_n, numeral_succ, ZFSet.mem_insert_iff]

theorem number_iff (p : Presents S label denote) (n : Nat) (x : X) :
    S.sat Env.closed (number label n) x ↔ denote x = numeral n :=
  exact_set p _ _ (tests_iff p n).1 (tests_iff p n).2 x

/-- The union of the finite tests gives the semantic type of natural numbers. -/
theorem natural_iff (p : Presents S label denote) (x : X) :
    (∃ n, S.sat Env.closed (number label n) x) ↔ denote x ∈ ZFSet.omega := by
  simp only [number_iff p, mem_omega_iff, eq_comm]

/-- A behavioural identification preserves the value of a natural.
The premise is about transitions, stronger than sharing a spelling. -/
theorem transport (p : Presents S label denote) {x y : X}
    (same : S.Bisimilar x y) (hx : denote x ∈ ZFSet.omega) : denote y = denote x := by
  obtain ⟨n, test⟩ := (natural_iff p x).mpr hx
  have seen := NativeStructure.sat_of_bisimilar (number label n) (behavioural label n)
    (Env.respects_closed _) same test
  exact ((number_iff p n y).mp seen).trans ((number_iff p n x).mp test).symm

/-- Every positive requirement can hold without any finite number fitting.
The additional successor at each stage matters. -/
theorem omega_separates (p : Presents S label denote) {x : X} (hx : denote x = ZFSet.omega) :
    (∀ n, S.sat Env.closed (tests label n).required x) ∧
    ¬ ∃ n, S.sat Env.closed (number label n) x := by
  refine ⟨fun n => (tests_iff p n).1 x |>.mpr ?_, ?_⟩
  · rw [hx]
    induction n with
    | zero => simp [numeral, ZFSet.subset_def]
    | succ n ih =>
      intro z hz
      rcases ZFSet.mem_insert_iff.mp hz with rfl | earlier
      · exact numeral_mem_omega n
      · exact ih earlier
  · rw [natural_iff p, hx]
    exact ZFSet.mem_irrefl _

/-- States are allowed to have several representations of the same
number. Keep their distinct set values. -/
abbrev Values (denote : X → ZFSet.{v}) :=
  {z : ZFSet.{v} // z ∈ Set.range denote ∧ z ∈ ZFSet.omega}

/-- A starting state and a way to advance any recognized state. -/
structure Counter (S : NativeStructure X) (label : StepLabel) where
  start : X
  next : X → X
  zero : S.sat Env.closed (number label 0) start
  step : ∀ x n, S.sat Env.closed (number label n) x →
    S.sat Env.closed (number label (n+1)) (next x)

variable (p : Presents S label denote) (c : Counter S label)

theorem Counter.covers (c : Counter S label) (n : Nat) :
    ∃ x, S.sat Env.closed (number label n) x := by
  induction n with
  | zero => exact ⟨c.start, c.zero⟩
  | succ n ih =>
    obtain ⟨x, h⟩ := ih
    exact ⟨c.next x, c.step x n h⟩

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation
  (natOf natOf_numeral numeral_natOf)

/-- The counter supplies the surjectivity missing from recognition alone. -/
noncomputable def coordinates (p : Presents S label denote) (c : Counter S label) :
    ℕ ≃ Values denote where
  toFun n := ⟨numeral n, by
    obtain ⟨x, test⟩ := c.covers n
    exact ⟨⟨x, (number_iff p n x).mp test⟩, numeral_mem_omega n⟩⟩
  invFun v := natOf v.val
  left_inv := natOf_numeral
  right_inv v := Subtype.ext (numeral_natOf v.property.2)

noncomputable def successor (p : Presents S label denote) (c : Counter S label)
    (x : Values denote) : Values denote :=
  coordinates p c ((coordinates p c).symm x + 1)

theorem successor_value (x : Values denote) :
    (successor p c x).val = insert x.val x.val := by
  change numeral (natOf x.val + 1) = _
  rw [numeral_succ, numeral_natOf x.property.2]

/-- The natural numbers object property in types. Every pointed
endomorphism receives exactly one map preserving zero and successor. -/
theorem unique_iteration {A : Type*} (a : A) (step : A → A) :
    ∃! f : Values denote → A,
      f (coordinates p c 0) = a ∧ ∀ x, f (successor p c x) = step (f x) := by
  let e := coordinates p c
  let iterate : ℕ → A := Nat.rec a (fun _ x => step x)
  refine ⟨fun x => iterate (e.symm x), ⟨?_, ?_⟩, ?_⟩
  · change iterate (e.symm (e 0)) = _
    rw [e.symm_apply_apply]
    rfl
  · intro x
    change iterate (e.symm (e (e.symm x + 1))) = _
    rw [e.symm_apply_apply]
  · rintro f ⟨base, advance⟩
    funext x
    obtain ⟨n, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    induction n with
    | zero => exact base
    | succ n ih =>
      have next : successor p c (e n) = e (n + 1) :=
        congrArg (fun k => e (k+1)) (e.symm_apply_apply n)
      rw [← next, advance, ih]

end Mettapedia.Languages.MeTTa.Relay.NumberObservations
