module

public import Mettapedia.GSLT.Core.AnnotatedHorn
public import Mettapedia.Algebra.RationalComplexAmplitude
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.ENat.Lattice

/-!
# Least models of semiring-annotated Horn programs, and where they stop existing

A definite (positive Horn) program annotated in a commutative semiring `K` has
an immediate-consequence operator on annotations `Atom → K`:

  `step rules base a atom = base atom + Σ_{rules with head atom} Π_{body} a`.

Green, Karvounarakis and Tannen ("Provenance semirings", PODS 2007) give the
meaning of a recursive program as the least fixed point of this operator, which
exists by Kleene's theorem when `K` is an ω-continuous semiring.  This module
proves that theorem for the annotated step, proves that its order-theoretic
hypotheses are unsatisfiable for every nontrivial ring (so in particular for
complex amplitudes), and proves the replacement that does hold over rings:
programs whose dependencies are ranked have finite causal histories, and their
stages stabilise at a unique fixed point.  Together these make precise the
remark in L. G. Meredith, *Finding Mind* (draft), Remark 14.9, that over `ℂ`
there is no order and Knaster–Tarski is unavailable, so an amplitude semantics
needs either a convergence hypothesis or a budget.

## The annotated step

* `step`, `stage` — the operator and its Kleene stages `stage n = step^[n] 0`
  (the derivations of depth at most `n`: the budgeted semantics).
* `map_step`, `map_stage` — semiring homomorphisms commute with the step and
  with every stage.
* `step_natCast` — the counting step `stepCount` of `AnnotatedHorn`, cast into
  any commutative semiring, is the annotated step on cast counts: `ℕ` is the
  initial annotation.
* Controls: `map_step_control` (the cast `ℤ → Amplitude`), and `born_not_step`
  (the Born readout is multiplicative but not additive, and does not commute
  with the step: cancelling amplitudes have additive weights).

## Kleene's theorem (ω-continuous semirings)

* `OmegaContinuousSemiring` — an ω-complete partial order with `0` least and
  addition and multiplication ω-Scott-continuous.  Naturally ordered semirings
  satisfy the order part (`zero_le_of_naturallyOrdered`,
  `add_mono_of_naturallyOrdered`, `mul_mono_of_naturallyOrdered`).
* `step_ωScottContinuous`, `step_monotone`.
* `step_leastModel`, `leastModel_le_of_step_le`, `isLeast_leastModel`,
  `isLUB_stage_leastModel`, and the definition-free statement
  `exists_isLeast_fixedPoints_isLUB_stage`.
* Control in `ℕ∞`: the program `x ← fact, x ← x` has least model `⊤`
  (`leastModel_selfLoop_enat`), reached at no finite stage
  (`stage_selfLoop_enat_ne_leastModel`).

## The obstruction for rings

* `algebraicLE_of_addGroup`, `algebraicLE_antisymm_iff_subsingleton` — in an
  additive group the algebraic preorder relates every pair, so it is a partial
  order only on the trivial group.
* `subsingleton_of_forall_zero_le` — an additive group with a partial order in
  which addition is monotone and `0` is least is trivial.
* `not_naturallyOrdered`, `not_omegaContinuousSemiring`, and the instances
  `not_omegaContinuousSemiring_complex`, `not_omegaContinuousSemiring_amplitude`.
* `not_monotone_step_selfLoop` — Knaster–Tarski is unavailable too: under every
  complete-lattice order on the annotations of a nontrivial commutative ring,
  the step of `x ← fact, x ← x` is not monotone (instances
  `not_monotone_step_selfLoop_complex`, `not_monotone_step_selfLoop_amplitude`).
* Controls for the hypotheses: `nat_naturallyOrdered`, `not_algebraicLE_one_zero`,
  `nat_zero_le_nontrivial` (without inverses there is no collapse),
  `int_not_zero_le` (without `0` least there is no collapse).
* Divergence controls, for `x ← fact` with `k` copies of `x ← x`, whose step is
  `x ↦ 1 + k · x` (`step_selfLoops`): `stage_two_selfLoops` (`2ⁿ - 1`), `isFixedPt_two_selfLoops_iff` (the unique
  fixed point is `-1`), `stage_two_selfLoops_ne_fixedPoint`,
  `stage_two_selfLoops_injective`, `stage_two_selfLoops_int_unbounded`, and
  `no_fixedPt_selfLoop` (`x = 1 + x` has no solution in any nontrivial ring).

## Ranked programs: finite causal histories

* `IsRanking` — every body atom has strictly smaller rank than its head.
* `stage_eq_of_rank_lt`, `stage_eq_rankedModel`, `step_rankedModel`,
  `eq_rankedModel_of_isFixedPt`, `map_rankedModel` — in every commutative
  semiring the stages stabilise after `max rank + 1` steps at the unique fixed
  point, and homomorphisms commute with it.
* `leastModel_eq_rankedModel` — where Kleene's theorem applies it agrees.
* Controls: the two-path program with annotations `1` and `-1` has unique
  amplitude `0` at the join although it has two derivations
  (`rankedModel_twoPath_amplitude`, `twoPath_count`, `twoPath_count_amplitude`);
  `map_rankedModel_twoPath` and `leastModel_twoPath_enat` exercise the
  homomorphism and Kleene comparisons; the self loop has no ranking
  (`not_isRanking_selfLoops`), and without base facts every annotation is a
  fixed point of it (`isFixedPt_selfLoop_zero`), so uniqueness needs the ranking.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.AnnotatedHornLeastModel

open Mettapedia.GSLT.Core.AnnotatedHorn
open OmegaCompletePartialOrder
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born born_formula)

universe u v w

/-! ## The annotated step -/

section Step

variable {Atom : Type u} [DecidableEq Atom] {K : Type v} [CommSemiring K]

/-- The semiring-annotated immediate-consequence operator of a definite program:
the annotation of `atom` is its base annotation plus, for every rule deriving it,
the product of the annotations of the rule's body. -/
def step (rules : List (DefiniteRule Atom)) (base assign : Atom → K) (atom : Atom) : K :=
  base atom + ((rules.filter fun rule => decide (rule.head = atom)).map fun rule =>
    (rule.body.map assign).prod).sum

/-- The Kleene stages: `stage rules base n` is the step applied `n` times to the
zero annotation, the annotated sum over derivations of depth at most `n`. -/
def stage (rules : List (DefiniteRule Atom)) (base : Atom → K) (n : ℕ) : Atom → K :=
  (step rules base)^[n] 0

@[simp] theorem stage_zero (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    stage rules base 0 = 0 :=
  rfl

theorem stage_succ (rules : List (DefiniteRule Atom)) (base : Atom → K) (n : ℕ) :
    stage rules base (n + 1) = step rules base (stage rules base n) :=
  Function.iterate_succ_apply' _ _ _

/-- **Homomorphisms commute with the step.**  Annotating in `K` and then
mapping to `L` is annotating in `L`. -/
theorem map_step {L : Type w} [CommSemiring L] (φ : K →+* L)
    (rules : List (DefiniteRule Atom)) (base assign : Atom → K) (atom : Atom) :
    φ (step rules base assign atom) = step rules (φ ∘ base) (φ ∘ assign) atom := by
  simp [step, map_list_sum, map_list_prod, List.map_map, Function.comp_def]

/-- **Homomorphisms commute with every stage**, hence with the budgeted
semantics at every budget. -/
theorem map_stage {L : Type w} [CommSemiring L] (φ : K →+* L)
    (rules : List (DefiniteRule Atom)) (base : Atom → K) (n : ℕ) :
    φ ∘ stage rules base n = stage rules (φ ∘ base) n := by
  induction n with
  | zero => funext atom; simp
  | succ n inductionHypothesis =>
      funext atom
      rw [Function.comp_apply, stage_succ, stage_succ, map_step, inductionHypothesis]

/-- **Counting is the initial annotation.**  The `ℕ`-counting step `stepCount`,
cast into any commutative semiring, is the annotated step on the cast counts
with no base facts. -/
theorem step_natCast (rules : List (DefiniteRule Atom)) (count : Atom → ℕ) (atom : Atom) :
    step rules (0 : Atom → K) (fun other => (count other : K)) atom =
      (stepCount rules count atom : K) := by
  have zeroBase : step rules (0 : Atom → ℕ) count atom = stepCount rules count atom := by
    simp [step, stepCount]
  rw [← zeroBase]
  have := map_step (Nat.castRingHom K) rules 0 count atom
  simp only [Nat.coe_castRingHom] at this
  rw [this]
  congr 1
  funext other
  simp

end Step

/-! ### Controls for the annotated step -/

section StepControls

/-- The self-loop rule `x ← x` on the one-atom signature. -/
def selfLoop : DefiniteRule Unit :=
  { body := [()], head := () }

variable {K : Type v} [CommSemiring K]

/-- With `k` copies of `x ← x`, the step is `x ↦ base + k · x`. -/
theorem step_selfLoops (k : ℕ) (base assign : Unit → K) :
    step (List.replicate k selfLoop) base assign () = base () + k * assign () := by
  simp [step, selfLoop, List.sum_replicate, nsmul_eq_mul]

/-- Positive control for `map_step`: the cast `ℤ → Amplitude` commutes with the
step of the doubled loop. -/
theorem map_step_control (assign : Unit → ℤ) :
    (Int.castRingHom Amplitude) (step (List.replicate 2 selfLoop) 1 assign ()) =
      step (List.replicate 2 selfLoop) 1 (fun atom => (assign atom : Amplitude)) () := by
  rw [map_step]
  rfl

end StepControls

/-! ## Kleene's theorem for ω-continuous semirings -/

section Kleene

/-- An **ω-continuous semiring**: a commutative semiring with an ω-complete
partial order in which `0` is least and addition and multiplication are
ω-Scott-continuous (monotone and preserving suprema of ω-chains) in each
argument.  This is the hypothesis under which Green, Karvounarakis and Tannen
take least fixed points (Kuich's ω-continuous semirings), stated with the
weaker requirement that `0` be least rather than that the order be the natural
one; naturally ordered semirings satisfy it, see
`zero_le_of_naturallyOrdered`. -/
class OmegaContinuousSemiring (K : Type v) [CommSemiring K] [OmegaCompletePartialOrder K] :
    Prop where
  /-- The zero annotation is least. -/
  zero_le : ∀ x : K, 0 ≤ x
  /-- Translation is ω-Scott-continuous. -/
  continuous_add_left : ∀ x : K, ωScottContinuous (x + ·)
  /-- Scaling is ω-Scott-continuous. -/
  continuous_mul_left : ∀ x : K, ωScottContinuous (x * ·)

variable {K : Type v} [CommSemiring K] [OmegaCompletePartialOrder K]

omit [CommSemiring K] in
/-- A commutative binary operation that is ω-Scott-continuous in one argument is
jointly ω-Scott-continuous: the supremum of the diagonal dominates every
off-diagonal term. -/
private theorem continuous_binary {α : Type w} [OmegaCompletePartialOrder α]
    {op : K → K → K} (left : ∀ x, ωScottContinuous (op x ·))
    (comm : ∀ x y, op x y = op y x) {f g : α → K}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun z => op (f z) (g z) := by
  have right : ∀ y, ωScottContinuous (op · y) := fun y => by
    have : (fun x => op x y) = (fun x => op y x) := funext fun x => comm x y
    rw [this]
    exact left y
  have mono : Monotone fun z => op (f z) (g z) := fun a b below =>
    ((right (g a)).monotone (hf.monotone below)).trans
      ((left (f b)).monotone (hg.monotone below))
  refine ωScottContinuous.of_monotone_map_ωSup ⟨mono, fun c => le_antisymm ?_ ?_⟩
  · rw [hf.map_ωSup, (right _).map_ωSup]
    refine ωSup_le _ _ fun i => ?_
    simp only [Chain.coe_map, Function.comp_apply, OrderHom.coe_mk]
    rw [hg.map_ωSup, (left _).map_ωSup]
    refine ωSup_le _ _ fun j => ?_
    simp only [Chain.coe_map, Function.comp_apply, OrderHom.coe_mk]
    refine le_ωSup_of_le (max i j) ?_
    simp only [Chain.coe_map, Function.comp_apply, OrderHom.coe_mk]
    exact ((right _).monotone (hf.monotone (c.monotone (le_max_left i j)))).trans
      ((left _).monotone (hg.monotone (c.monotone (le_max_right i j))))
  · exact ωSup_le _ _ fun i => mono (le_ωSup c i)

variable [OmegaContinuousSemiring K]

private theorem continuous_add {α : Type w} [OmegaCompletePartialOrder α] {f g : α → K}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun z => f z + g z :=
  continuous_binary OmegaContinuousSemiring.continuous_add_left add_comm hf hg

private theorem continuous_mul {α : Type w} [OmegaCompletePartialOrder α] {f g : α → K}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun z => f z * g z :=
  continuous_binary OmegaContinuousSemiring.continuous_mul_left mul_comm hf hg

private theorem continuous_list_sum {α : Type w} [OmegaCompletePartialOrder α]
    {Item : Type u} (items : List Item) {F : Item → α → K}
    (hF : ∀ item ∈ items, ωScottContinuous (F item)) :
    ωScottContinuous fun z => (items.map fun item => F item z).sum := by
  induction items with
  | nil => simp
  | cons item items inductionHypothesis =>
      simp only [List.map_cons, List.sum_cons]
      exact continuous_add (hF item (by simp))
        (inductionHypothesis fun other mem => hF other (by simp [mem]))

private theorem continuous_list_prod {α : Type w} [OmegaCompletePartialOrder α]
    {Item : Type u} (items : List Item) {F : Item → α → K}
    (hF : ∀ item ∈ items, ωScottContinuous (F item)) :
    ωScottContinuous fun z => (items.map fun item => F item z).prod := by
  induction items with
  | nil => simp
  | cons item items inductionHypothesis =>
      simp only [List.map_cons, List.prod_cons]
      exact continuous_mul (hF item (by simp))
        (inductionHypothesis fun other mem => hF other (by simp [mem]))

variable {Atom : Type u} [DecidableEq Atom]

/-- **The annotated step is ω-Scott-continuous** on `Atom → K`. -/
theorem step_ωScottContinuous (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    ωScottContinuous (step rules base) := by
  refine ωScottContinuous.of_apply₂ fun atom => ?_
  exact continuous_add ωScottContinuous.fun_const
    (continuous_list_sum _ fun rule _ =>
      continuous_list_prod rule.body fun other _ => ωScottContinuous.apply other)

/-- The annotated step is monotone. -/
theorem step_monotone (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    Monotone (step rules base) :=
  (step_ωScottContinuous rules base).monotone

/-- The step as an ω-continuous map, the form Mathlib's Kleene theorem takes. -/
def stepHom (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    (Atom → K) →𝒄 (Atom → K) :=
  ContinuousHom.ofFun (step rules base) (step_ωScottContinuous rules base)

theorem zero_le_step (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    (0 : Atom → K) ≤ stepHom rules base 0 :=
  fun _ => OmegaContinuousSemiring.zero_le _

/-- The chain of Kleene stages. -/
def stageChain (rules : List (DefiniteRule Atom)) (base : Atom → K) : Chain (Atom → K) :=
  fixedPoints.iterateChain (stepHom rules base) 0 (zero_le_step rules base)

theorem stageChain_apply (rules : List (DefiniteRule Atom)) (base : Atom → K) (n : ℕ) :
    stageChain rules base n = stage rules base n :=
  rfl

/-- The least model: the supremum of the Kleene stages. -/
def leastModel (rules : List (DefiniteRule Atom)) (base : Atom → K) : Atom → K :=
  ωSup (stageChain rules base)

/-- The least model is a model: a fixed point of the step. -/
theorem step_leastModel (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    step rules base (leastModel rules base) = leastModel rules base :=
  fixedPoints.ωSup_iterate_mem_fixedPoint (stepHom rules base) 0 (zero_le_step rules base)

/-- The least model lies below every pre-fixed point (every annotation closed
under the rules), not only below every fixed point. -/
theorem leastModel_le_of_step_le (rules : List (DefiniteRule Atom)) (base : Atom → K)
    {model : Atom → K} (closed : step rules base model ≤ model) :
    leastModel rules base ≤ model :=
  fixedPoints.ωSup_iterate_le_prefixedPoint (stepHom rules base) 0 (zero_le_step rules base)
    closed fun _ => OmegaContinuousSemiring.zero_le _

/-- **The least model is the least fixed point.** -/
theorem isLeast_leastModel (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    IsLeast (Function.fixedPoints (step rules base)) (leastModel rules base) :=
  ⟨step_leastModel rules base, fun _ fixed => leastModel_le_of_step_le rules base fixed.le⟩

/-- **The least model is the supremum of the stages.** -/
theorem isLUB_stage_leastModel (rules : List (DefiniteRule Atom)) (base : Atom → K) :
    IsLUB (Set.range (stage rules base)) (leastModel rules base) :=
  isLUB_range_ωSup (stageChain rules base)

/-- **Kleene's theorem for annotated Horn programs.**  Over an ω-continuous
semiring, the step of every finite definite program has a least fixed point,
and it is the supremum of the stages. -/
theorem exists_isLeast_fixedPoints_isLUB_stage (rules : List (DefiniteRule Atom))
    (base : Atom → K) :
    ∃ model : Atom → K, IsLeast (Function.fixedPoints (step rules base)) model ∧
      IsLUB (Set.range (stage rules base)) model :=
  ⟨leastModel rules base, isLeast_leastModel rules base, isLUB_stage_leastModel rules base⟩

end Kleene

/-! ### The natural order -/

section NaturalOrder

/-- The algebraic (natural) preorder of an additive structure: `a` is below `b`
when `b` is `a` plus something. -/
def AlgebraicLE {K : Type v} [Add K] (a b : K) : Prop :=
  ∃ c, b = a + c

variable {K : Type v} [CommSemiring K] [PartialOrder K]

/-- In a naturally ordered semiring `0` is least. -/
theorem zero_le_of_naturallyOrdered (natural : ∀ a b : K, a ≤ b ↔ AlgebraicLE a b)
    (x : K) : 0 ≤ x :=
  (natural 0 x).2 ⟨x, (zero_add x).symm⟩

/-- In a naturally ordered semiring translation is monotone. -/
theorem add_mono_of_naturallyOrdered (natural : ∀ a b : K, a ≤ b ↔ AlgebraicLE a b)
    (x : K) : Monotone (x + ·) := by
  intro a b below
  obtain ⟨c, rfl⟩ := (natural a b).1 below
  exact (natural _ _).2 ⟨c, (add_assoc x a c).symm⟩

/-- In a naturally ordered semiring scaling is monotone. -/
theorem mul_mono_of_naturallyOrdered (natural : ∀ a b : K, a ≤ b ↔ AlgebraicLE a b)
    (x : K) : Monotone (x * ·) := by
  intro a b below
  obtain ⟨c, rfl⟩ := (natural a b).1 below
  exact (natural _ _).2 ⟨x * c, mul_add x a c⟩

end NaturalOrder

/-! ### `ℕ∞` is an ω-continuous semiring -/

section ENat

/-- `ℕ∞` is naturally ordered. -/
theorem enat_naturallyOrdered (a b : ℕ∞) : a ≤ b ↔ AlgebraicLE a b :=
  le_iff_exists_add

/-- `ℕ∞`, the counting semiring completed by `⊤`, is ω-continuous. -/
instance : OmegaContinuousSemiring ℕ∞ where
  zero_le _ := zero_le
  continuous_add_left x := ωScottContinuous.of_monotone_map_ωSup
    ⟨add_mono_of_naturallyOrdered enat_naturallyOrdered x, fun _ => ENat.add_iSup _⟩
  continuous_mul_left x := ωScottContinuous.of_monotone_map_ωSup
    ⟨mul_mono_of_naturallyOrdered enat_naturallyOrdered x, fun _ => ENat.mul_iSup x _⟩

/-- In `ℕ∞` the stages of `x ← fact, x ← x` count the derivations of depth at
most `n`. -/
theorem stage_selfLoop_enat (n : ℕ) :
    stage (List.replicate 1 selfLoop) 1 n () = (n : ℕ∞) := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      rw [stage_succ, step_selfLoops, inductionHypothesis]
      simp [add_comm]

private theorem enat_eq_top_of_one_add (x : ℕ∞) (fixed : 1 + x = x) : x = ⊤ := by
  by_contra finite
  exact one_ne_zero (α := ℕ∞)
    (WithTop.add_right_cancel finite (fixed.trans (zero_add x).symm))

/-- **Positive control for Kleene's theorem.**  In `ℕ∞` the program
`x ← fact, x ← x` has least model `⊤`: infinitely many derivations. -/
theorem leastModel_selfLoop_enat :
    leastModel (List.replicate 1 selfLoop) (1 : Unit → ℕ∞) = fun _ => ⊤ := by
  funext atom
  cases atom
  have fixed := congrFun (step_leastModel (List.replicate 1 selfLoop) (1 : Unit → ℕ∞)) ()
  rw [step_selfLoops] at fixed
  simp only [Pi.one_apply, Nat.cast_one, one_mul] at fixed
  exact enat_eq_top_of_one_add _ fixed

/-- The least model of `x ← fact, x ← x` in `ℕ∞` is reached at no finite stage:
the ω-limit is needed. -/
theorem stage_selfLoop_enat_ne_leastModel (n : ℕ) :
    stage (List.replicate 1 selfLoop) (1 : Unit → ℕ∞) n ≠
      leastModel (List.replicate 1 selfLoop) 1 := by
  intro equal
  have := congrFun equal ()
  rw [stage_selfLoop_enat, leastModel_selfLoop_enat] at this
  exact ENat.natCast_ne_top n this

end ENat

/-! ## The obstruction for rings -/

section Obstruction

/-- In an additive group the algebraic preorder relates every pair. -/
theorem algebraicLE_of_addGroup {R : Type v} [AddGroup R] (a b : R) : AlgebraicLE a b :=
  ⟨-a + b, (add_neg_cancel_left a b).symm⟩

/-- **The algebraic preorder of an additive group is antisymmetric only on the
trivial group.** -/
theorem algebraicLE_antisymm_iff_subsingleton {R : Type v} [AddGroup R] :
    (∀ a b : R, AlgebraicLE a b → AlgebraicLE b a → a = b) ↔ Subsingleton R :=
  ⟨fun antisymm => ⟨fun a b => antisymm a b (algebraicLE_of_addGroup a b)
      (algebraicLE_of_addGroup b a)⟩,
    fun _ a b _ _ => Subsingleton.elim a b⟩

/-- **An ordered additive group with `0` least is trivial.**  If addition is
monotone and `0` is least, then `0 ≤ -x` gives `x ≤ 0`. -/
theorem subsingleton_of_forall_zero_le {R : Type v} [AddGroup R] [PartialOrder R]
    [AddRightMono R] (zero_le : ∀ x : R, 0 ≤ x) : Subsingleton R := by
  have eq_zero : ∀ x : R, x = 0 := fun x =>
    le_antisymm (by simpa using add_le_add_left (zero_le (-x)) x) (zero_le x)
  exact ⟨fun a b => (eq_zero a).trans (eq_zero b).symm⟩

/-- **No nontrivial ring is naturally ordered.** -/
theorem not_naturallyOrdered {R : Type v} [Ring R] [Nontrivial R] [PartialOrder R] :
    ¬ ∀ a b : R, a ≤ b ↔ AlgebraicLE a b := by
  intro natural
  obtain ⟨a, b, different⟩ := exists_pair_ne R
  exact different (le_antisymm ((natural a b).2 (algebraicLE_of_addGroup a b))
    ((natural b a).2 (algebraicLE_of_addGroup b a)))

/-- **No nontrivial commutative ring is an ω-continuous semiring**, whatever
ω-complete partial order it carries; Kleene's construction of least models is
unavailable over it. -/
theorem not_omegaContinuousSemiring {R : Type v} [CommRing R] [Nontrivial R]
    [OmegaCompletePartialOrder R] : ¬ OmegaContinuousSemiring R := by
  intro continuous
  have : AddRightMono R := ⟨fun c a b below => by
    change a + c ≤ b + c
    rw [add_comm a c, add_comm b c]
    exact (continuous.continuous_add_left c).monotone below⟩
  exact not_subsingleton R (subsingleton_of_forall_zero_le continuous.zero_le)

/-- Complex numbers carry no ω-continuous semiring structure. -/
theorem not_omegaContinuousSemiring_complex [OmegaCompletePartialOrder ℂ] :
    ¬ OmegaContinuousSemiring ℂ :=
  not_omegaContinuousSemiring

/-- Exact amplitudes carry no ω-continuous semiring structure. -/
theorem not_omegaContinuousSemiring_amplitude [OmegaCompletePartialOrder Amplitude] :
    ¬ OmegaContinuousSemiring Amplitude :=
  not_omegaContinuousSemiring

/-- Positive control for the algebraic preorder: on `ℕ` it is the usual order. -/
theorem nat_naturallyOrdered (a b : ℕ) : a ≤ b ↔ AlgebraicLE a b :=
  le_iff_exists_add

/-- Negative control for the algebraic preorder: on `ℕ`, `1` is not below `0`. -/
theorem not_algebraicLE_one_zero : ¬ AlgebraicLE (1 : ℕ) 0 := by
  rintro ⟨c, equal⟩
  omega

/-- Control for `subsingleton_of_forall_zero_le`: without additive inverses the
conclusion fails, since `ℕ` is nontrivial with `0` least and addition monotone. -/
theorem nat_zero_le_nontrivial : (∀ x : ℕ, 0 ≤ x) ∧ AddRightMono ℕ ∧ Nontrivial ℕ :=
  ⟨Nat.zero_le, inferInstance, inferInstance⟩

/-- Control for `subsingleton_of_forall_zero_le`: without `0` least the
conclusion fails, since `ℤ` is nontrivial with addition monotone. -/
theorem int_not_zero_le : ¬ (∀ x : ℤ, 0 ≤ x) ∧ AddRightMono ℤ ∧ Nontrivial ℤ :=
  ⟨fun zero_le => absurd (zero_le (-1)) (by norm_num), inferInstance, inferInstance⟩

/-! ### Divergence over rings -/

variable {R : Type v} [CommRing R]

/-- The stages of `x ← fact, x ← x, x ← x` are `2ⁿ - 1` in every commutative
ring. -/
theorem stage_two_selfLoops (n : ℕ) :
    stage (List.replicate 2 selfLoop) (1 : Unit → R) n () = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n inductionHypothesis =>
      rw [stage_succ, step_selfLoops, inductionHypothesis]
      simp only [Pi.one_apply, Nat.cast_ofNat]
      ring

/-- The unique fixed point of `x ← fact, x ← x, x ← x` in every commutative ring
is `-1`. -/
theorem isFixedPt_two_selfLoops_iff (assign : Unit → R) :
    Function.IsFixedPt (step (List.replicate 2 selfLoop) 1) assign ↔ assign = fun _ => -1 := by
  constructor
  · intro fixed
    funext atom
    cases atom
    have := congrFun fixed ()
    rw [step_selfLoops] at this
    simp only [Pi.one_apply, Nat.cast_ofNat] at this
    linear_combination this
  · rintro rfl
    funext atom
    cases atom
    rw [step_selfLoops]
    simp only [Pi.one_apply, Nat.cast_ofNat]
    ring

private theorem two_pow_ne_zero [Nontrivial R] [CharZero R] (n : ℕ) : (2 : R) ^ n ≠ 0 := by
  have : ((2 ^ n : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero n two_ne_zero)
  simpa using this

/-- **The fixed point is not reached by iteration**: in a commutative ring of
characteristic zero no stage of `x ← fact, x ← x, x ← x` equals its unique fixed
point `-1`. -/
theorem stage_two_selfLoops_ne_fixedPoint [Nontrivial R] [CharZero R] (n : ℕ) :
    stage (List.replicate 2 selfLoop) (1 : Unit → R) n ≠ fun _ => -1 := by
  intro equal
  have := congrFun equal ()
  rw [stage_two_selfLoops, sub_eq_neg_self] at this
  exact two_pow_ne_zero n this

/-- **The stages never stabilise**: in a commutative ring of characteristic
zero the stages of `x ← fact, x ← x, x ← x` are pairwise distinct. -/
theorem stage_two_selfLoops_injective [Nontrivial R] [CharZero R] :
    Function.Injective (stage (List.replicate 2 selfLoop) (1 : Unit → R)) := by
  intro m n equal
  have := congrFun equal ()
  rw [stage_two_selfLoops, stage_two_selfLoops, sub_left_inj] at this
  have cast : ((2 ^ m : ℕ) : R) = ((2 ^ n : ℕ) : R) := by simpa using this
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective cast)

/-- Over `ℤ` the stages of `x ← fact, x ← x, x ← x` are unbounded. -/
theorem stage_two_selfLoops_int_unbounded (bound : ℤ) :
    ∃ n, bound < stage (List.replicate 2 selfLoop) (1 : Unit → ℤ) n () := by
  refine ⟨bound.toNat + 1, ?_⟩
  rw [stage_two_selfLoops]
  have grows : bound.toNat + 1 < 2 ^ (bound.toNat + 1) := Nat.lt_two_pow_self
  have cast : ((bound.toNat + 1 : ℕ) : ℤ) < ((2 ^ (bound.toNat + 1) : ℕ) : ℤ) :=
    Nat.cast_lt.2 grows
  push_cast at cast
  omega

/-- **`x ← fact, x ← x` has no model in any nontrivial ring**: `x = 1 + x` forces
`1 = 0`.  Compare `leastModel_selfLoop_enat`, where the same program has least
model `⊤`. -/
theorem no_fixedPt_selfLoop [Nontrivial R] (assign : Unit → R) :
    ¬ Function.IsFixedPt (step (List.replicate 1 selfLoop) 1) assign := by
  intro fixed
  have := congrFun fixed ()
  rw [step_selfLoops] at this
  simp only [Pi.one_apply, Nat.cast_one, one_mul, add_eq_right] at this
  exact one_ne_zero this

/-- **Knaster–Tarski is unavailable over rings.**  Under every complete-lattice
order on the annotations of a nontrivial commutative ring, the step of
`x ← fact, x ← x` fails to be monotone: a monotone map on a complete lattice has
a fixed point, and this step has none. -/
theorem not_monotone_step_selfLoop [Nontrivial R] [CompleteLattice (Unit → R)] :
    ¬ Monotone (step (List.replicate 1 selfLoop) (1 : Unit → R)) := fun monotone =>
  no_fixedPt_selfLoop _ (OrderHom.isFixedPt_lfp ⟨_, monotone⟩)

/-- Without base facts, `x ← x` is satisfied by every annotation: in the absence
of a ranking, fixed points need not be unique. -/
theorem isFixedPt_selfLoop_zero {S : Type v} [CommSemiring S] (assign : Unit → S) :
    Function.IsFixedPt (step [selfLoop] 0) assign := by
  funext atom
  cases atom
  simp [step, selfLoop]

/-- Amplitude instance of Knaster–Tarski's unavailability. -/
theorem not_monotone_step_selfLoop_amplitude [CompleteLattice (Unit → Amplitude)] :
    ¬ Monotone (step (List.replicate 1 selfLoop) (1 : Unit → Amplitude)) :=
  not_monotone_step_selfLoop

/-- Complex instance of Knaster–Tarski's unavailability. -/
theorem not_monotone_step_selfLoop_complex [CompleteLattice (Unit → ℂ)] :
    ¬ Monotone (step (List.replicate 1 selfLoop) (1 : Unit → ℂ)) :=
  not_monotone_step_selfLoop

/-- Amplitude instance of the divergence: the stages `2ⁿ - 1` never reach the
unique fixed point `-1`. -/
theorem stage_two_selfLoops_amplitude_ne_fixedPoint (n : ℕ) :
    stage (List.replicate 2 selfLoop) (1 : Unit → Amplitude) n ≠ fun _ => -1 :=
  stage_two_selfLoops_ne_fixedPoint n

/-- Amplitude instance of the missing model: `x = 1 + x` has no amplitude
solution. -/
theorem no_fixedPt_selfLoop_amplitude (assign : Unit → Amplitude) :
    ¬ Function.IsFixedPt (step (List.replicate 1 selfLoop) 1) assign :=
  no_fixedPt_selfLoop assign

end Obstruction

/-! ## Ranked programs: finite causal histories -/

section Ranked

variable {Atom : Type u} [DecidableEq Atom] {K : Type v} [CommSemiring K]

/-- A ranking of a program: every body atom of every rule has strictly smaller
rank than the rule's head, so every derivation of an atom of rank `r` has depth
at most `r + 1`. -/
def IsRanking (rules : List (DefiniteRule Atom)) (rank : Atom → ℕ) : Prop :=
  ∀ rule ∈ rules, ∀ atom ∈ rule.body, rank atom < rank rule.head

/-- The step at an atom reads only the bodies of the rules deriving it. -/
theorem step_congr {rules : List (DefiniteRule Atom)} {base first second : Atom → K}
    {atom : Atom}
    (agree : ∀ rule ∈ rules, rule.head = atom → ∀ other ∈ rule.body, first other = second other) :
    step rules base first atom = step rules base second atom := by
  unfold step
  congr 2
  refine List.map_congr_left fun rule member => ?_
  rw [List.mem_filter, decide_eq_true_iff] at member
  exact congrArg List.prod (List.map_congr_left (agree rule member.1 member.2))

variable {rules : List (DefiniteRule Atom)} {rank : Atom → ℕ}

/-- **Stages stabilise by rank**: once the budget exceeds an atom's rank, the
stage at that atom never changes again. -/
theorem stage_eq_of_rank_lt (ranking : IsRanking rules rank) (base : Atom → K) :
    ∀ {n m : ℕ} {atom : Atom}, rank atom < n → n ≤ m →
      stage rules base m atom = stage rules base n atom := by
  intro n
  induction n with
  | zero => intro m atom below; omega
  | succ n inductionHypothesis =>
      intro m atom below budget
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [stage_succ, stage_succ]
      refine step_congr fun rule member head other bodyMember => ?_
      have := ranking rule member other bodyMember
      subst head
      exact inductionHypothesis (by omega) (by omega)

/-- The model of a ranked program: each atom read at the stage just past its
rank. -/
def rankedModel (rules : List (DefiniteRule Atom)) (base : Atom → K) (rank : Atom → ℕ) :
    Atom → K :=
  fun atom => stage rules base (rank atom + 1) atom

theorem rankedModel_apply_eq_stage (ranking : IsRanking rules rank) (base : Atom → K)
    {n : ℕ} {atom : Atom} (below : rank atom < n) :
    rankedModel rules base rank atom = stage rules base n atom :=
  (stage_eq_of_rank_lt ranking base (Nat.lt_succ_self _) (le_max_right n _)).symm.trans
    (stage_eq_of_rank_lt ranking base below (le_max_left n _))

/-- **Finite causal histories.**  If every rank is below `n` (so `n` is at most
`max rank + 1`), the `n`-th stage is already the model. -/
theorem stage_eq_rankedModel (ranking : IsRanking rules rank) (base : Atom → K) {n : ℕ}
    (bound : ∀ atom, rank atom < n) :
    stage rules base n = rankedModel rules base rank :=
  funext fun atom => (rankedModel_apply_eq_stage ranking base (bound atom)).symm

/-- **The ranked model is a fixed point** of the step, in every commutative
semiring. -/
theorem step_rankedModel (ranking : IsRanking rules rank) (base : Atom → K) :
    step rules base (rankedModel rules base rank) = rankedModel rules base rank := by
  funext atom
  have reads : step rules base (rankedModel rules base rank) atom =
      step rules base (stage rules base (rank atom + 1)) atom :=
    step_congr fun rule member head other bodyMember => by
      have := ranking rule member other bodyMember
      subst head
      exact rankedModel_apply_eq_stage ranking base (by omega)
  rw [reads, ← stage_succ]
  exact stage_eq_of_rank_lt ranking base (Nat.lt_succ_self _) (by omega)

/-- **The ranked model is the unique fixed point** of the step, in every
commutative semiring: rings included. -/
theorem eq_rankedModel_of_isFixedPt (ranking : IsRanking rules rank) (base : Atom → K)
    {model : Atom → K} (fixed : Function.IsFixedPt (step rules base) model) :
    model = rankedModel rules base rank := by
  have agrees : ∀ n atom, rank atom < n → model atom = stage rules base n atom := by
    intro n
    induction n with
    | zero => intro atom below; omega
    | succ n inductionHypothesis =>
        intro atom below
        rw [← congrFun fixed atom, stage_succ]
        refine step_congr fun rule member head other bodyMember => ?_
        have := ranking rule member other bodyMember
        subst head
        exact inductionHypothesis other (by omega)
  funext atom
  exact agrees _ atom (Nat.lt_succ_self _)

/-- Homomorphisms commute with the ranked model. -/
theorem map_rankedModel {L : Type w} [CommSemiring L] (φ : K →+* L) (base : Atom → K) :
    φ ∘ rankedModel rules base rank = rankedModel rules (φ ∘ base) rank := by
  funext atom
  exact congrFun (map_stage φ rules base (rank atom + 1)) atom

/-- **Where Kleene's theorem applies, it agrees with the ranked model.** -/
theorem leastModel_eq_rankedModel {S : Type v} [CommSemiring S] [OmegaCompletePartialOrder S]
    [OmegaContinuousSemiring S] (ranking : IsRanking rules rank) (base : Atom → S) :
    leastModel rules base = rankedModel rules base rank :=
  eq_rankedModel_of_isFixedPt ranking base (step_leastModel rules base)

end Ranked

/-! ### Controls for ranked programs -/

section RankedControls

/-- Atoms of the two-path program: two sources and the atom where they join. -/
inductive PathAtom
  | first
  | second
  | joined
  deriving DecidableEq

open PathAtom

/-- The two-path program `joined ← first, joined ← second`. -/
def twoPath : List (DefiniteRule PathAtom) :=
  [{ body := [first], head := joined }, { body := [second], head := joined }]

/-- Base annotations of the two sources; the join has none of its own. -/
def twoPathBase {K : Type v} [CommSemiring K] (left right : K) : PathAtom → K
  | first => left
  | second => right
  | joined => 0

/-- The rank of the two-path program: sources at rank `0`, the join at `1`. -/
def twoPathRank : PathAtom → ℕ
  | first => 0
  | second => 0
  | joined => 1

theorem isRanking_twoPath : IsRanking twoPath twoPathRank := by
  intro rule member atom bodyMember
  simp only [twoPath, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bodyMember <;>
    subst bodyMember <;> decide

/-- In every commutative semiring the join of the two-path program carries the
sum of the source annotations, at the second stage. -/
theorem rankedModel_twoPath {K : Type v} [CommSemiring K] (left right : K) :
    rankedModel twoPath (twoPathBase left right) twoPathRank joined = left + right := by
  rw [← stage_eq_rankedModel isRanking_twoPath _ (n := 2) fun atom => by cases atom <;> decide]
  simp [stage_succ, step, twoPath, twoPathBase]

/-- **Existence control over amplitudes**: two derivations with amplitudes `1`
and `-1` cancel at the join, and this is the unique model. -/
theorem rankedModel_twoPath_amplitude :
    rankedModel twoPath (twoPathBase (1 : Amplitude) (-1)) twoPathRank joined = 0 := by
  rw [rankedModel_twoPath]
  exact add_neg_cancel 1

/-- The join of the two-path program has two derivations: its count is `2`, so
the zero amplitude is cancellation, not absence. -/
theorem twoPath_count : stepCount twoPath (fun _ => 1) joined = 2 := by
  decide

/-- Control for `step_natCast`: the cast count of the join, as an amplitude. -/
theorem twoPath_count_amplitude :
    step twoPath (0 : PathAtom → Amplitude) (fun _ => 1) joined = 2 := by
  have := step_natCast (K := Amplitude) twoPath (fun _ => 1) joined
  rw [twoPath_count] at this
  simpa using this

/-- Control for `map_rankedModel`: the integer model of the two-path program,
cast to amplitudes, is the amplitude model. -/
theorem map_rankedModel_twoPath :
    ((rankedModel twoPath (twoPathBase (1 : ℤ) (-1)) twoPathRank joined : ℤ) : Amplitude) =
      rankedModel twoPath (twoPathBase (1 : Amplitude) (-1)) twoPathRank joined := by
  have := congrFun (map_rankedModel (Int.castRingHom Amplitude) (rules := twoPath)
    (rank := twoPathRank) (twoPathBase 1 (-1))) joined
  have base : (Int.castRingHom Amplitude) ∘ twoPathBase (1 : ℤ) (-1) = twoPathBase 1 (-1) := by
    funext atom
    cases atom <;> simp [twoPathBase]
  rw [base] at this
  simpa using this

/-- Kleene's least model in `ℕ∞` agrees with the ranked model: two derivations. -/
theorem leastModel_twoPath_enat :
    leastModel twoPath (twoPathBase (1 : ℕ∞) 1) joined = 2 := by
  rw [leastModel_eq_rankedModel isRanking_twoPath, rankedModel_twoPath]
  norm_num

/-- **Negative control for `map_step`**: the Born readout is multiplicative but
not additive, and it does not commute with the step.  At the join of the
two-path program the amplitudes `1` and `-1` cancel, while their Born weights
add. -/
theorem born_not_step :
    born (step twoPath (twoPathBase (1 : Amplitude) (-1)) (twoPathBase 1 (-1)) joined) ≠
      step twoPath (fun atom => born (twoPathBase (1 : Amplitude) (-1) atom))
        (fun atom => born (twoPathBase (1 : Amplitude) (-1) atom)) joined := by
  norm_num [step, twoPath, twoPathBase, born_formula, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]

/-- **Negative control**: a program containing `x ← x` has no ranking. -/
theorem not_isRanking_selfLoops {k : ℕ} (nonempty : k ≠ 0) (rank : Unit → ℕ) :
    ¬ IsRanking (List.replicate k selfLoop) rank := by
  intro ranking
  have := ranking selfLoop (List.mem_replicate.2 ⟨nonempty, rfl⟩) () (by simp [selfLoop])
  exact lt_irrefl _ this

end RankedControls

end Mettapedia.GSLT.Core.AnnotatedHornLeastModel
