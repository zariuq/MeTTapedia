module

public import Mettapedia.GSLT.Compilation.FiniteInference.Arithmetic
public import Mettapedia.ProbabilityTheory.Hypercube.FiniteBelief

/-!
# Arithmetic programs for finite probability and belief

Finite queries expand into scalar programs over their supplied tables.
Normalization is represented by guarded division. Interpreting rational
literals as reals commutes with evaluation, including the undefined case.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference

open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal
open Mettapedia.ProbabilityTheory.BeliefFunctions
open scoped BigOperators

namespace Scalar

def castReal : Scalar ℚ → Scalar ℝ
  | .literal q => .literal (q : ℝ)
  | .apply op left right => .apply op (castReal left) (castReal right)

private theorem Operation_castReal (op : Operation) (a b : ℚ) :
    (op.execute a b).map (fun z => (z : ℝ)) = op.execute (a : ℝ) (b : ℝ) := by
  cases op
  case div => by_cases zero : b = 0 <;> simp [Operation.execute, zero]
  all_goals simp [Operation.execute]

theorem value_castReal (s : Scalar ℚ) :
    (castReal s).value = s.value.map (fun z => (z : ℝ)) := by
  induction s with
  | literal => rfl
  | apply op left right leftIH rightIH =>
    simp only [castReal, value, leftIH, rightIH]
    cases left.value <;> cases right.value
    all_goals first | rfl | exact (Operation_castReal op _ _).symm

variable {R : Type} [Field R] [LinearOrder R]

def sumOfFn {n : ℕ} (terms : Fin n → Scalar R) : Scalar R :=
  sum (List.ofFn terms)

theorem value_sumOfFn {n : ℕ} (terms : Fin n → Scalar R) (answers : Fin n → R)
    (agrees : ∀ i, (terms i).value = some (answers i)) :
    (sumOfFn terms).value = some (∑ i, answers i) := by
  have lists : (List.ofFn terms).map value = (List.ofFn answers).map some := by
    simp only [List.map_ofFn, Function.comp_def]
    exact congrArg List.ofFn (funext agrees)
  simpa [sumOfFn, List.sum_ofFn] using value_sum lists

end Scalar

section Programs

variable {R : Type} [Field R] [LinearOrder R]

/-- A column of the image under a stochastic matrix. -/
def predict {n m : ℕ} (prior : Fin n → R) (rows : Fin n → Fin m → R)
    (outcome : Fin m) : Scalar R :=
  Scalar.sumOfFn fun i => .apply .mul (.literal (prior i)) (.literal (rows i outcome))

theorem predict_value {n m : ℕ} (prior : Fin n → R) (rows : Fin n → Fin m → R)
    (outcome : Fin m) :
    (predict prior rows outcome).value = some (∑ i, prior i * rows i outcome) :=
  Scalar.value_sumOfFn _ _ fun _ => rfl

theorem predict_prob {n m : ℕ} (prior : Prob (Fin n)) (kernel : Fin n → Prob (Fin m))
    (outcome : Fin m) :
    (predict prior.1 (fun i => (kernel i).1) outcome).value =
      some ((Prob.bind prior kernel).1 outcome) := predict_value _ _ _

def eventWeight {n : ℕ} (prior : Fin n → R) (event : Finset (Fin n)) : Scalar R :=
  Scalar.sumOfFn fun i => .literal (if i ∈ event then prior i else 0)

theorem eventWeight_value {n : ℕ} (prior : Fin n → R) (event : Finset (Fin n)) :
    (eventWeight prior event).value = some (∑ i ∈ event, prior i) := by
  have filtered : Finset.univ.filter (· ∈ event) = event := by ext i; simp
  unfold eventWeight
  rw [Scalar.value_sumOfFn _ _ (fun _ => rfl), ← Finset.sum_filter, filtered]

def posterior {n : ℕ} (prior : Fin n → R) (event : Finset (Fin n)) (outcome : Fin n) :
    Scalar R :=
  .apply .div (.literal (if outcome ∈ event then prior outcome else 0)) (eventWeight prior event)

theorem posterior_prob {n : ℕ} (prior : Prob (Fin n)) (event : Finset (Fin n))
    (h : 0 < eventProbability prior event) (outcome : Fin n) :
    (posterior prior.1 event outcome).value = some ((condition prior event h).1 outcome) := by
  simp only [posterior, Scalar.value, Option.bind, eventWeight_value, Operation.execute,
    ← eventProbability_eq_sum, ite_eq_right h.ne', condition_apply]

theorem posterior_impossible {n : ℕ} (prior : Prob (Fin n)) (event : Finset (Fin n))
    (h : eventProbability prior event = 0) (outcome : Fin n) :
    (posterior prior.1 event outcome).value = none := by
  simp only [posterior, Scalar.value, Option.bind, eventWeight_value, Operation.execute,
    ← eventProbability_eq_sum, h, ↓reduceIte]

/-- Fold a nonempty collection of event probabilities to an extremum. -/
def extremum {n : ℕ} (op : Operation) (prior : Fin (n + 1) → Scalar R) : Scalar R :=
  (List.ofFn (fun i : Fin n => prior i.succ)).foldl (.apply op) (prior 0)

private theorem fold_value (op : Operation) (update : R → R → R)
    (computed : ∀ a b, op.execute a b = some (update a b))
    (exprs : List (Scalar R)) (values : List R)
    (agrees : exprs.map Scalar.value = values.map some)
    (first : Scalar R) (initial : R) (initial_value : first.value = some initial) :
    (exprs.foldl (.apply op) first).value = some (values.foldl update initial) := by
  induction exprs generalizing values first initial with
  | nil => cases values <;> simp_all
  | cons expr rest ih =>
    cases values with
    | nil => simp at agrees
    | cons value values =>
      have parts := List.cons.inj (by simpa only [List.map_cons] using agrees :
        expr.value :: rest.map Scalar.value = some value :: values.map some)
      exact ih values parts.2 (.apply op first expr) (update initial value)
        (by simp only [Scalar.value, initial_value, parts.1, Option.bind, computed])

theorem extremum_value {n : ℕ} (op : Operation) (update : R → R → R)
    (computed : ∀ a b, op.execute a b = some (update a b))
    (prior : Fin (n + 1) → Scalar R) (values : Fin (n + 1) → R)
    (agrees : ∀ i, (prior i).value = some (values i)) :
    (extremum op prior).value = some ((List.ofFn fun i : Fin n => values i.succ).foldl update (values 0)) := by
  apply fold_value op update computed
  · simp only [List.map_ofFn, Function.comp_def]
    exact congrArg List.ofFn (funext fun i => agrees i.succ)
  · exact agrees 0

/-- The direct sum over focal pairs. An arbitrary predicate on intersections
selects the rows contributing to the output. -/
def intersectionWeight {n p q : ℕ} (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Fin p → R) (b : Fin q → R) (accept : Finset (Fin n) → Bool) : Scalar R :=
  Scalar.sumOfFn fun i => Scalar.sumOfFn fun j =>
    if accept (left i ∩ right j) then .apply .mul (.literal (a i)) (.literal (b j))
    else .literal 0

theorem intersectionWeight_value {n p q : ℕ} (left : Fin p → Finset (Fin n))
    (right : Fin q → Finset (Fin n)) (a : Fin p → R) (b : Fin q → R)
    (accept : Finset (Fin n) → Bool) :
    (intersectionWeight left right a b accept).value =
      some (∑ i, ∑ j, if accept (left i ∩ right j) then a i * b j else 0) := by
  apply Scalar.value_sumOfFn
  intro i
  apply Scalar.value_sumOfFn
  intro j
  cases accept (left i ∩ right j) <;> rfl

def combineMass {n p q : ℕ} (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Fin p → R) (b : Fin q → R) (focal : Finset (Fin n)) : Scalar R :=
  .apply .div
    (intersectionWeight left right a b fun intersection =>
      decide (intersection ≠ ∅ ∧ intersection = focal))
    (intersectionWeight left right a b fun intersection => decide (intersection ≠ ∅))

end Programs

private theorem minimum_fold {R : Type} [LinearOrder R] (first : R) (tail : List R) :
    IsLeast {z | z ∈ first :: tail} (tail.foldl min first) := by
  induction tail generalizing first with
  | nil =>
    refine ⟨List.mem_cons_self, ?_⟩
    intro z member
    have equal : z = first := by simpa only [Set.mem_ofPred_eq, List.mem_singleton] using member
    subst z
    exact le_rfl
  | cons current tail ih =>
    have h := ih (min first current)
    change IsLeast {z | z ∈ first :: current :: tail} (tail.foldl min (min first current))
    constructor
    · rcases List.mem_cons.mp h.1 with value | other
      · rcases min_cases first current with ⟨equal, _⟩ | ⟨equal, _⟩
        · exact List.mem_cons.mpr (.inl (value.trans equal))
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (value.trans equal)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ other)
    · intro z member
      rcases List.mem_cons.mp member with rfl | other
      · exact (h.2 List.mem_cons_self).trans (min_le_left _ _)
      · rcases List.mem_cons.mp other with rfl | rest
        · exact (h.2 List.mem_cons_self).trans (min_le_right _ _)
        · exact h.2 (List.mem_cons_of_mem _ rest)

theorem bounds_programs {n m : ℕ} (p : Fin (n + 1) → Prob (Fin m))
    (event : Finset (Fin m)) :
    ∃ lower upper,
      (extremum .min (fun i => eventWeight (p i).1 event)).value = some lower ∧
      (extremum .max (fun i => eventWeight (p i).1 event)).value = some upper ∧
      IsLeast ((fun q => eventProbability q event) '' generated p) lower ∧
      IsGreatest ((fun q => eventProbability q event) '' generated p) upper := by
  let values := fun i => eventProbability (p i) event
  let tail := List.ofFn fun i : Fin n => values i.succ
  let lower := tail.foldl min (values 0)
  let upper := tail.foldl max (values 0)
  have list_range : {z | z ∈ values 0 :: tail} = Set.range values := by
    change {z | z ∈ values 0 :: List.ofFn (fun i : Fin n => values i.succ)} = _
    rw [← List.ofFn_succ]
    ext z
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  have lo : IsLeast (Set.range values) lower := by
    rw [← list_range]
    exact minimum_fold (values 0) tail
  have hi : IsGreatest (Set.range values) upper := by
    rw [← list_range]
    exact minimum_fold (R := ℝᵒᵈ) (values 0) tail
  have arithmetic : ∀ i, (eventWeight (p i).1 event).value = some (values i) := by
    intro i
    change (eventWeight (p i).1 event).value = some (eventProbability (p i) event)
    rw [eventWeight_value, eventProbability_eq_sum]
  have bounds : ∀ i, lower ≤ eventProbability (p i) event ∧ eventProbability (p i) event ≤ upper :=
    fun i => ⟨lo.2 ⟨i, rfl⟩, hi.2 ⟨i, rfl⟩⟩
  refine ⟨lower, upper, extremum_value .min min (fun _ _ => rfl) _ values arithmetic,
    extremum_value .max max (fun _ _ => rfl) _ values arithmetic, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := lo.1
    refine ⟨⟨p i, generated_contains _ i, hi⟩, ?_⟩
    rintro _ ⟨q, member, rfl⟩
    exact (probability_bounds_of_generators p event bounds member).1
  · obtain ⟨i, hi⟩ := hi.1
    refine ⟨⟨p i, generated_contains _ i, hi⟩, ?_⟩
    rintro _ ⟨q, member, rfl⟩
    exact (probability_bounds_of_generators p event bounds member).2

section FocalTables

variable {n p q : ℕ}

/-- Interpret a table of identifiable, nonempty focal rows as a mass function.
Repeated focal sets contribute additively. -/
noncomputable def focalTable (rows : Fin p → Finset (Fin n)) (weights : Prob (Fin p))
    (nonempty : ∀ i, (rows i).Nonempty) : MassFunction (Fin n) where
  m := (Prob.coarsen weights rows).1
  m_empty := (FiniteRV.pushforward_eq_zero_iff weights.1 weights.2.1 rows ∅).2 fun i empty =>
    ((nonempty i).ne_empty empty).elim
  m_nonneg := (Prob.coarsen weights rows).2.1
  m_sum_one := by
    simpa only [Finset.powerset_univ] using (Prob.coarsen weights rows).2.2

theorem intersectionLaw_focalTable (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Prob (Fin p)) (b : Prob (Fin q)) (ha : ∀ i, (left i).Nonempty)
    (hb : ∀ j, (right j).Nonempty) (outcome : Finset (Fin n)) :
    ((focalTable left a ha).intersectionLaw (focalTable right b hb)).1 outcome =
      ∑ i, ∑ j, if left i ∩ right j = outcome then a.1 i * b.1 j else 0 := by
  change (Prob.bind (Prob.coarsen a left) (fun A => Prob.coarsen (Prob.coarsen b right)
    (A ∩ ·))).1 outcome = _
  rw [← Prob.bind_of_coarsen]
  simp only [Function.comp_def, Prob.coarsen_comp, Prob.bind_apply, Prob.coarsen_apply,
    FiniteRV.pushforward_eq_sum_ite, Finset.mul_sum, mul_ite, mul_zero]

theorem intersectionEvent_focalTable (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Prob (Fin p)) (b : Prob (Fin q)) (ha : ∀ i, (left i).Nonempty)
    (hb : ∀ j, (right j).Nonempty) (event : Finset (Finset (Fin n))) :
    eventProbability ((focalTable left a ha).intersectionLaw (focalTable right b hb)) event =
      ∑ i, ∑ j, if left i ∩ right j ∈ event then a.1 i * b.1 j else 0 := by
  simp only [eventProbability_eq_sum, intersectionLaw_focalTable]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [eq_comm]

theorem nonconflict_focalTable (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Prob (Fin p)) (b : Prob (Fin q)) (ha : ∀ i, (left i).Nonempty)
    (hb : ∀ j, (right j).Nonempty) :
    (∑ i, ∑ j, if left i ∩ right j ≠ ∅ then a.1 i * b.1 j else 0) =
      1 - ((focalTable left a ha).intersectionLaw (focalTable right b hb)).1 ∅ := by
  rw [← MassFunction.nonconflictMass]
  simpa using (intersectionEvent_focalTable left right a b ha hb
    ((Finset.univ : Finset (Finset (Fin n))).erase ∅)).symm

theorem combineMass_undefined_iff (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Prob (Fin p)) (b : Prob (Fin q)) (ha : ∀ i, (left i).Nonempty)
    (hb : ∀ j, (right j).Nonempty) (focal : Finset (Fin n)) :
    (combineMass left right a.1 b.1 focal).value = none ↔
      (focalTable left a ha).dempster (focalTable right b hb) = none := by
  rw [MassFunction.dempster_none_iff]
  simp only [combineMass, Scalar.value, intersectionWeight_value, Option.bind, decide_eq_true_eq,
    nonconflict_focalTable left right a b ha hb, Operation.execute]
  split_ifs with test
  · exact ⟨fun _ => by linarith, fun _ => rfl⟩
  · simp only [false_iff]
    intro full
    exact test (by rw [full, sub_self])

theorem combineMass_value (left : Fin p → Finset (Fin n)) (right : Fin q → Finset (Fin n))
    (a : Prob (Fin p)) (b : Prob (Fin q)) (ha : ∀ i, (left i).Nonempty)
    (hb : ∀ j, (right j).Nonempty) {M : MassFunction (Fin n)}
    (accepted : (focalTable left a ha).dempster (focalTable right b hb) = some M)
    (focal : Finset (Fin n)) :
    (combineMass left right a.1 b.1 focal).value = some (M.m focal) := by
  let first := focalTable left a ha
  let second := focalTable right b hb
  have denominator : (∑ i, ∑ j, if left i ∩ right j ≠ ∅ then a.1 i * b.1 j else 0) =
      1 - (first.intersectionLaw second).1 ∅ :=
    nonconflict_focalTable left right a b ha hb
  have nonzero : 1 - (first.intersectionLaw second).1 ∅ ≠ 0 := by
    intro zero
    have conflict := (MassFunction.dempster_none_iff first second).2 (by linarith)
    rw [accepted] at conflict
    contradiction
  simp only [combineMass, Scalar.value, intersectionWeight_value, Option.bind, decide_eq_true_eq,
    denominator, Operation.execute, ite_eq_right nonzero]
  by_cases empty : focal = ∅
  · subst focal
    simp [M.m_empty]
  · rw [MassFunction.dempster_of_nonempty _ _ accepted (Finset.nonempty_iff_ne_empty.mpr empty)]
    congr 2
    rw [intersectionLaw_focalTable]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases equals : left i ∩ right j = focal <;> simp [equals, empty]

end FocalTables

end Mettapedia.GSLT.Compilation.FiniteInference
