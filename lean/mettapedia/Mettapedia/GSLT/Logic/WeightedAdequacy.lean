module

public import Mettapedia.OSLF.Framework.DerivedModalities
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# Adequacy of the generated logic for weighted transition systems

A **weighted span** is a reduction span whose edges carry a label and a weight
in a commutative monoid `K`, together with atomic observations on states
(`WeightedSpan`). Its edges are derivations: two derivations with one target
are two edges, and their weights add.

The generated logic has truth, atoms, negation, conjunction and one modality
`test ℓ θ φ` per label and test: some finite set of `ℓ`-edges into `φ` has a
total weight that passes the test `θ` (`Reaches`, `sat`). A family of tests is
a parameter, `passes : Θ → K → Prop`; it fixes what the logic can see of
weights. The tests of Operational Semantics in Logical Form are the support
test, "some nonzero weight", and the thresholds "at least `r`" in the natural
preorder of `K` (`Threshold`, `thresholdTest`).

A **bisimulation** relates states with the same observations that reach every
saturated predicate under the same labels and tests (`IsBisimulation`).

* **Soundness needs no hypothesis** (`logicallyEquivalent_of_bisimilar`): any
  monoid, any tests, any branching.
* **Completeness needs only image-finiteness up to logical equivalence**
  (`logicallyEquivalent_iff_bisimilar`): the targets of the `ℓ`-edges leaving a
  state meet finitely many classes of logical equivalence. A finite cover by
  any satisfaction-preserving relation is enough
  (`imageFiniteUpTo_logicallyEquivalent_of_cover`), and so are finitely many
  edges (`imageFiniteUpTo_of_edgeFinite`). Without the hypothesis completeness
  fails (`WeightedAdequacyControls`).
* **Weights.** With finitely many edges and tests that are upward closed in
  the natural preorder, a modality reads the total weight into its predicate
  (`reaches_iff_weightInto`). If the tests also separate weights, bisimilarity
  is **weight bisimilarity**: equal total weights into every saturated
  predicate (`logicallyEquivalent_iff_weightBisimilar`).
* **Positivity.** The thresholds separate weights exactly when the natural
  preorder is antisymmetric (`separating_atLeastTest_iff`), that is, when `K`
  is positive (`Positive`). A canonically ordered monoid is positive
  (`positive_of_canonicallyOrdered`); `ℕ`, `ℝ≥0` and every canonically ordered
  semiring are instances. So over a positive monoid the threshold logic
  characterises weight bisimilarity
  (`logicallyEquivalent_iff_weightBisimilar_of_canonicallyOrdered`); over `ℤ`
  it does not (`WeightedAdequacyControls`).
* **The support logic** is the logic of the support test
  (`reaches_supportTest_iff`); its bisimulations are the step-transfer
  bisimulations (`isBisimulation_supportTest_of_transfer`,
  `transfer_of_isBisimulation_supportTest`).

The Hennessy–Milner theorem modulo equations (`HennessyMilner`), graded
adequacy for counted firings (`CountingModalities`) and the Larsen–Skou
characterisation (`Distinction.Probabilistic.System`) are instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.WeightedAdequacy

open Mettapedia.OSLF.Framework.DerivedModalities (ReductionSpan)

universe uX uK uE uL uA uT

/-! ## The natural preorder and positivity -/

section Natural

variable {K : Type uK} [AddCommMonoid K]

/-- The natural preorder of a commutative monoid: `r` is below `w` when
`w = r + c` for some `c`. -/
def NaturalLE (r w : K) : Prop := ∃ c, w = r + c

theorem naturalLE_refl (r : K) : NaturalLE r r := ⟨0, (add_zero r).symm⟩

theorem naturalLE_trans {a b c : K} (first : NaturalLE a b) (second : NaturalLE b c) :
    NaturalLE a c := by
  obtain ⟨d, rfl⟩ := first
  obtain ⟨e, rfl⟩ := second
  exact ⟨d + e, add_assoc a d e⟩

theorem zero_naturalLE (r : K) : NaturalLE 0 r := ⟨r, (zero_add r).symm⟩

/-- A commutative monoid is **positive** when its natural preorder is
antisymmetric. -/
def Positive (K : Type uK) [AddCommMonoid K] : Prop :=
  ∀ a b : K, NaturalLE a b → NaturalLE b a → a = b

/-- In a canonically ordered monoid the natural preorder is the order. -/
theorem naturalLE_iff_le [PartialOrder K] [CanonicallyOrderedAdd K] {r w : K} :
    NaturalLE r w ↔ r ≤ w :=
  le_iff_exists_add.symm

/-- **A canonically ordered monoid is positive.** -/
theorem positive_of_canonicallyOrdered [PartialOrder K] [CanonicallyOrderedAdd K] :
    Positive K :=
  fun _ _ first second => le_antisymm (naturalLE_iff_le.mp first) (naturalLE_iff_le.mp second)

/-- In a positive monoid a sum is zero only if its summands are. -/
theorem Positive.eq_zero_of_add_eq_zero (positive : Positive K) {a b : K} (sum : a + b = 0) :
    a = 0 :=
  positive a 0 ⟨b, sum.symm⟩ (zero_naturalLE a)

end Natural

/-! ## Tests on weights -/

section Tests

variable {K : Type uK} [AddCommMonoid K] {Θ : Type uT}

/-- Passing a test survives an increase in the natural preorder. -/
def UpwardClosed (passes : Θ → K → Prop) : Prop :=
  ∀ θ a b, passes θ a → NaturalLE a b → passes θ b

/-- Weights that pass the same tests are equal. -/
def Separating (passes : Θ → K → Prop) : Prop :=
  ∀ a b, (∀ θ, passes θ a ↔ passes θ b) → a = b

/-- **The support test**: some nonzero weight. -/
def supportTest (_ : Unit) (w : K) : Prop := w ≠ 0

/-- **The threshold tests**: at least `r` in the natural preorder. -/
def atLeastTest (r w : K) : Prop := NaturalLE r w

/-- The tests of Operational Semantics in Logical Form: the support test and
every threshold. -/
inductive Threshold (K : Type uK) where
  | support : Threshold K
  | atLeast (r : K) : Threshold K

/-- What each test of `Threshold` asks of a weight. -/
def thresholdTest : Threshold K → K → Prop
  | .support, w => w ≠ 0
  | .atLeast r, w => NaturalLE r w

theorem upwardClosed_atLeastTest : UpwardClosed (atLeastTest (K := K)) :=
  fun _ _ _ holds above => naturalLE_trans holds above

/-- **The thresholds separate weights exactly when the monoid is positive.** -/
theorem separating_atLeastTest_iff : Separating (atLeastTest (K := K)) ↔ Positive K := by
  constructor
  · intro separating a b ab ba
    exact separating a b fun r =>
      ⟨fun ra => naturalLE_trans ra ab, fun rb => naturalLE_trans rb ba⟩
  · intro positive a b same
    exact positive a b ((same a).mp (naturalLE_refl a)) ((same b).mpr (naturalLE_refl b))

theorem Positive.upwardClosed_supportTest (positive : Positive K) :
    UpwardClosed (supportTest (K := K)) := by
  rintro _ a b nonzero ⟨c, rfl⟩
  show a + c ≠ 0
  intro zero
  exact nonzero (positive.eq_zero_of_add_eq_zero zero)

theorem Positive.upwardClosed_thresholdTest (positive : Positive K) :
    UpwardClosed (thresholdTest (K := K)) := by
  intro θ a b holds above
  cases θ with
  | support => exact positive.upwardClosed_supportTest () a b holds above
  | atLeast _ => exact naturalLE_trans holds above

theorem Positive.separating_thresholdTest (positive : Positive K) :
    Separating (thresholdTest (K := K)) :=
  fun a b same => separating_atLeastTest_iff.mpr positive a b fun r => same (.atLeast r)

end Tests

/-! ## Weighted spans and their logic -/

set_option linter.checkUnivs false in
/-- **A weighted labelled transition system**: a reduction span whose edges
carry a label and a weight, with atomic observations on states. -/
structure WeightedSpan (X : Type uX) (K : Type uK) where
  /-- The edges, with their sources and targets. -/
  span : ReductionSpan.{uX, uE} X
  /-- The labels. -/
  Label : Type uL
  /-- The label of an edge. -/
  label : span.Edge → Label
  /-- The weight of an edge. -/
  weight : span.Edge → K
  /-- The observation set. -/
  Atom : Type uA
  /-- Atomic observations. -/
  observes : Atom → X → Prop

/-- **Formulas of the generated logic**: truth, atoms, negation, conjunction,
and `test ℓ θ φ`, "some `ℓ`-edges into `φ` carry a total weight passing
`θ`". -/
inductive Formula (Atom : Type uA) (Label : Type uL) (Θ : Type uT) :
    Type (max uA uL uT) where
  | top : Formula Atom Label Θ
  | atom (a : Atom) : Formula Atom Label Θ
  | neg (inner : Formula Atom Label Θ) : Formula Atom Label Θ
  | conj (left right : Formula Atom Label Θ) : Formula Atom Label Θ
  | test (label : Label) (θ : Θ) (inner : Formula Atom Label Θ) : Formula Atom Label Θ

namespace Formula

variable {Atom : Type uA} {Label : Type uL} {Θ : Type uT}

/-- Finite conjunction. -/
def conjList : List (Formula Atom Label Θ) → Formula Atom Label Θ
  | [] => .top
  | φ :: rest => .conj φ (conjList rest)

/-- Finite disjunction. -/
def disjList (formulas : List (Formula Atom Label Θ)) : Formula Atom Label Θ :=
  .neg (conjList (formulas.map .neg))

/-- Modal depth. -/
def depth : Formula Atom Label Θ → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg φ => depth φ
  | .conj φ ψ => max (depth φ) (depth ψ)
  | .test _ _ φ => depth φ + 1

end Formula

/-- A predicate that cannot tell related states apart. -/
def Saturated {X : Type uX} (R : X → X → Prop) (U : X → Prop) : Prop :=
  ∀ y z, R y z → (U y ↔ U z)

namespace WeightedSpan

variable {X : Type uX} {K : Type uK} [AddCommMonoid K]
  (W : WeightedSpan.{uX, uK, uE, uL, uA} X K) {Θ : Type uT} (passes : Θ → K → Prop)

/-- `F` is a finite set of `ℓ`-edges leaving `x` into `U`. -/
def Into (ℓ : W.Label) (x : X) (U : X → Prop) (F : Finset W.span.Edge) : Prop :=
  ∀ e ∈ F, W.label e = ℓ ∧ W.span.source e = x ∧ U (W.span.target e)

/-- Some finite set of `ℓ`-edges from `x` into `U` has a total weight passing
`θ`. -/
def Reaches (ℓ : W.Label) (x : X) (U : X → Prop) (θ : Θ) : Prop :=
  ∃ F, W.Into ℓ x U F ∧ passes θ (∑ e ∈ F, W.weight e)

/-- Satisfaction. -/
def sat : Formula W.Atom W.Label Θ → X → Prop
  | .top, _ => True
  | .atom a, x => W.observes a x
  | .neg φ, x => ¬ sat φ x
  | .conj φ ψ, x => sat φ x ∧ sat ψ x
  | .test ℓ θ φ, x => W.Reaches passes ℓ x (sat φ) θ

/-- Two states satisfy the same formulas. -/
def LogicallyEquivalent (x y : X) : Prop :=
  ∀ φ : Formula W.Atom W.Label Θ, W.sat passes φ x ↔ W.sat passes φ y

theorem logicallyEquivalent_refl (x : X) : W.LogicallyEquivalent passes x x :=
  fun _ => Iff.rfl

theorem logicallyEquivalent_symm {x y : X} (equivalent : W.LogicallyEquivalent passes x y) :
    W.LogicallyEquivalent passes y x :=
  fun φ => (equivalent φ).symm

theorem logicallyEquivalent_trans {x y z : X} (first : W.LogicallyEquivalent passes x y)
    (second : W.LogicallyEquivalent passes y z) : W.LogicallyEquivalent passes x z :=
  fun φ => (first φ).trans (second φ)

theorem equivalence_logicallyEquivalent : Equivalence (W.LogicallyEquivalent passes) :=
  ⟨W.logicallyEquivalent_refl passes, W.logicallyEquivalent_symm passes,
    W.logicallyEquivalent_trans passes⟩

theorem sat_conjList (x : X) :
    ∀ formulas : List (Formula W.Atom W.Label Θ),
      W.sat passes (Formula.conjList formulas) x ↔ ∀ φ ∈ formulas, W.sat passes φ x
  | [] => by simp [Formula.conjList, sat]
  | φ :: rest => by simp [Formula.conjList, sat, sat_conjList x rest]

theorem sat_disjList (x : X) (formulas : List (Formula W.Atom W.Label Θ)) :
    W.sat passes (Formula.disjList formulas) x ↔ ∃ φ ∈ formulas, W.sat passes φ x := by
  simp only [Formula.disjList, sat, sat_conjList, List.mem_map]
  constructor
  · intro notAll
    by_contra none
    exact notAll fun ψ ⟨φ, member, same⟩ => same ▸ fun holds => none ⟨φ, member, holds⟩
  · rintro ⟨φ, member, holds⟩ all
    exact all (.neg φ) ⟨φ, member, rfl⟩ holds

/-- A formula true at one state and false at a logically inequivalent one,
oriented by negation when needed. -/
theorem exists_separating {x y : X} (inequivalent : ¬ W.LogicallyEquivalent passes x y) :
    ∃ φ : Formula W.Atom W.Label Θ, W.sat passes φ x ∧ ¬ W.sat passes φ y := by
  obtain ⟨φ, disagree⟩ := not_forall.mp inequivalent
  by_cases holds : W.sat passes φ x
  · exact ⟨φ, holds, fun other => disagree ⟨fun _ => other, fun _ => holds⟩⟩
  · exact ⟨.neg φ, holds, fun notThere =>
      disagree ⟨fun here => absurd here holds, fun there => absurd there notThere⟩⟩

/-- Reaching depends only on the predicate along the edges in question. -/
theorem reaches_congr {ℓ : W.Label} {x : X} {U V : X → Prop}
    (agree : ∀ e, W.label e = ℓ → W.span.source e = x →
      (U (W.span.target e) ↔ V (W.span.target e))) (θ : Θ) :
    W.Reaches passes ℓ x U θ ↔ W.Reaches passes ℓ x V θ := by
  constructor
  · rintro ⟨F, into, holds⟩
    refine ⟨F, fun e member => ?_, holds⟩
    obtain ⟨labelled, source, inside⟩ := into e member
    exact ⟨labelled, source, (agree e labelled source).mp inside⟩
  · rintro ⟨F, into, holds⟩
    refine ⟨F, fun e member => ?_, holds⟩
    obtain ⟨labelled, source, inside⟩ := into e member
    exact ⟨labelled, source, (agree e labelled source).mpr inside⟩

/-! ## Bisimulation and soundness -/

/-- **A bisimulation**: related states have the same observations, and reach
every saturated predicate under the same labels and tests. -/
def IsBisimulation (R : X → X → Prop) : Prop :=
  (∀ x y, R x y → ∀ a, W.observes a x ↔ W.observes a y) ∧
    ∀ x y, R x y → ∀ (ℓ : W.Label) (U : X → Prop), Saturated R U → ∀ θ,
      W.Reaches passes ℓ x U θ ↔ W.Reaches passes ℓ y U θ

/-- Bisimilarity: the union of all bisimulations. -/
def Bisimilar (x y : X) : Prop := ∃ R, W.IsBisimulation passes R ∧ R x y

/-- **Soundness**: a bisimulation relates states that satisfy the same
formulas. No hypothesis on the monoid, the tests or the branching. -/
theorem sat_iff_of_isBisimulation {R : X → X → Prop} (bisimulation : W.IsBisimulation passes R) :
    ∀ (φ : Formula W.Atom W.Label Θ) {x y : X}, R x y → (W.sat passes φ x ↔ W.sat passes φ y)
  | .top, _, _, _ => Iff.rfl
  | .atom a, _, _, related => bisimulation.1 _ _ related a
  | .neg φ, _, _, related => not_congr (sat_iff_of_isBisimulation bisimulation φ related)
  | .conj φ ψ, _, _, related =>
      and_congr (sat_iff_of_isBisimulation bisimulation φ related)
        (sat_iff_of_isBisimulation bisimulation ψ related)
  | .test ℓ θ φ, _, _, related =>
      bisimulation.2 _ _ related ℓ _ (fun _ _ r => sat_iff_of_isBisimulation bisimulation φ r) θ

theorem logicallyEquivalent_of_bisimilar {x y : X} (bisimilar : W.Bisimilar passes x y) :
    W.LogicallyEquivalent passes x y := by
  obtain ⟨R, bisimulation, related⟩ := bisimilar
  exact fun φ => W.sat_iff_of_isBisimulation passes bisimulation φ related

theorem isBisimulation_eq : W.IsBisimulation passes Eq := by
  refine ⟨?_, ?_⟩
  · rintro x y rfl a
    exact Iff.rfl
  · rintro x y rfl ℓ U _ θ
    exact Iff.rfl

theorem bisimilar_refl (x : X) : W.Bisimilar passes x x :=
  ⟨Eq, W.isBisimulation_eq passes, rfl⟩

theorem isBisimulation_flip {R : X → X → Prop} (bisimulation : W.IsBisimulation passes R) :
    W.IsBisimulation passes (fun x y => R y x) := by
  refine ⟨fun x y related a => (bisimulation.1 y x related a).symm,
    fun x y related ℓ U saturated θ => ?_⟩
  exact (bisimulation.2 y x related ℓ U (fun y z r => (saturated z y r).symm) θ).symm

theorem bisimilar_symm {x y : X} (bisimilar : W.Bisimilar passes x y) :
    W.Bisimilar passes y x := by
  obtain ⟨R, bisimulation, related⟩ := bisimilar
  exact ⟨_, W.isBisimulation_flip passes bisimulation, related⟩

/-- **Bisimilarity is itself a bisimulation.** -/
theorem isBisimulation_bisimilar : W.IsBisimulation passes (W.Bisimilar passes) := by
  refine ⟨fun x y ⟨R, bisimulation, related⟩ a => bisimulation.1 x y related a,
    fun x y ⟨R, bisimulation, related⟩ ℓ U saturated θ => ?_⟩
  exact bisimulation.2 x y related ℓ U (fun y z r => saturated y z ⟨R, bisimulation, r⟩) θ

theorem bisimilar_trans {x y z : X} (first : W.Bisimilar passes x y)
    (second : W.Bisimilar passes y z) : W.Bisimilar passes x z := by
  have whole := W.isBisimulation_bisimilar passes
  refine ⟨fun a c => ∃ b, W.Bisimilar passes a b ∧ W.Bisimilar passes b c, ⟨?_, ?_⟩,
    y, first, second⟩
  · rintro a c ⟨b, ab, bc⟩ atom
    exact (whole.1 a b ab atom).trans (whole.1 b c bc atom)
  · rintro a c ⟨b, ab, bc⟩ ℓ U saturated θ
    have narrow : Saturated (W.Bisimilar passes) U :=
      fun u v related => saturated u v ⟨v, related, W.bisimilar_refl passes v⟩
    exact (whole.2 a b ab ℓ U narrow θ).trans (whole.2 b c bc ℓ U narrow θ)

theorem equivalence_bisimilar : Equivalence (W.Bisimilar passes) :=
  ⟨W.bisimilar_refl passes, W.bisimilar_symm passes, W.bisimilar_trans passes⟩

/-! ## Completeness -/

/-- The `ℓ`-successors of every state are covered by finitely many states, up
to `cover`. The covering states need not be successors. -/
def ImageFiniteUpTo (cover : X → X → Prop) : Prop :=
  ∀ (ℓ : W.Label) (x : X), ∃ T : Set X, T.Finite ∧
    ∀ e, W.label e = ℓ → W.span.source e = x → ∃ t ∈ T, cover (W.span.target e) t

omit [AddCommMonoid K] in
theorem imageFiniteUpTo_mono {first second : X → X → Prop}
    (included : ∀ y z, first y z → second y z) (finite : W.ImageFiniteUpTo first) :
    W.ImageFiniteUpTo second := by
  intro ℓ x
  obtain ⟨T, finiteT, covered⟩ := finite ℓ x
  refine ⟨T, finiteT, fun e labelled source => ?_⟩
  obtain ⟨t, member, close⟩ := covered e labelled source
  exact ⟨t, member, included _ _ close⟩

/-- A finite cover by any relation that preserves satisfaction is a finite
cover up to logical equivalence. -/
theorem imageFiniteUpTo_logicallyEquivalent_of_cover {cover : X → X → Prop}
    (respect : ∀ (φ : Formula W.Atom W.Label Θ) y z, cover y z →
      (W.sat passes φ y ↔ W.sat passes φ z))
    (finite : W.ImageFiniteUpTo cover) : W.ImageFiniteUpTo (W.LogicallyEquivalent passes) :=
  W.imageFiniteUpTo_mono (fun y z close φ => respect φ y z close) finite

/-- Finitely many `ℓ`-edges leave every state. -/
def EdgeFinite : Prop :=
  ∀ (ℓ : W.Label) (x : X), {e : W.span.Edge | W.label e = ℓ ∧ W.span.source e = x}.Finite

omit [AddCommMonoid K] in
/-- Finitely many edges give a finite cover by any reflexive relation. -/
theorem imageFiniteUpTo_of_edgeFinite (finite : W.EdgeFinite) {cover : X → X → Prop}
    (reflexive : ∀ y, cover y y) : W.ImageFiniteUpTo cover := by
  intro ℓ x
  refine ⟨W.span.target '' {e | W.label e = ℓ ∧ W.span.source e = x},
    (finite ℓ x).image _, fun e labelled source => ?_⟩
  exact ⟨W.span.target e, ⟨e, ⟨labelled, source⟩, rfl⟩, reflexive _⟩

/-- **The completeness step**: between logically equivalent states, reaching a
saturated predicate is carried, through one formula that defines the predicate
on the finitely many covering states. -/
theorem reaches_of_logicallyEquivalent
    (finite : W.ImageFiniteUpTo (W.LogicallyEquivalent passes)) {x y : X}
    (equivalent : W.LogicallyEquivalent passes x y) {U : X → Prop}
    (saturated : Saturated (W.LogicallyEquivalent passes) U) (ℓ : W.Label) (θ : Θ)
    (holds : W.Reaches passes ℓ x U θ) : W.Reaches passes ℓ y U θ := by
  classical
  obtain ⟨coverX, finiteX, coveredX⟩ := finite ℓ x
  obtain ⟨coverY, finiteY, coveredY⟩ := finite ℓ y
  let targets : Finset X := finiteX.toFinset ∪ finiteY.toFinset
  have separate : ∀ t t' : X, ∃ δ : Formula W.Atom W.Label Θ,
      U t → ¬ U t' → W.sat passes δ t ∧ ¬ W.sat passes δ t' := by
    intro t t'
    by_cases split : U t ∧ ¬ U t'
    · have inequivalent : ¬ W.LogicallyEquivalent passes t t' :=
        fun same => split.2 ((saturated t t' same).mp split.1)
      obtain ⟨δ, yes, no⟩ := W.exists_separating passes inequivalent
      exact ⟨δ, fun _ _ => ⟨yes, no⟩⟩
    · exact ⟨.top, fun inside outside => absurd ⟨inside, outside⟩ split⟩
  choose δ separates using separate
  let outside : List X := (targets.filter fun t' => ¬ U t').toList
  let ψ : Formula W.Atom W.Label Θ :=
    Formula.disjList ((targets.filter U).toList.map fun t =>
      Formula.conjList (outside.map fun t' => δ t t'))
  have agree : ∀ t ∈ targets, (U t ↔ W.sat passes ψ t) := by
    intro t member
    rw [W.sat_disjList passes]
    constructor
    · intro tU
      refine ⟨_, List.mem_map.mpr ⟨t, Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨member, tU⟩), rfl⟩, ?_⟩
      rw [W.sat_conjList passes]
      intro φ inList
      obtain ⟨t', t'In, rfl⟩ := List.mem_map.mp inList
      exact (separates t t' tU (Finset.mem_filter.mp (Finset.mem_toList.mp t'In)).2).1
    · rintro ⟨φ, inList, there⟩
      obtain ⟨t₀, t₀In, rfl⟩ := List.mem_map.mp inList
      rw [W.sat_conjList passes] at there
      by_contra notU
      have t₀U : U t₀ := (Finset.mem_filter.mp (Finset.mem_toList.mp t₀In)).2
      have tOut : t ∈ outside :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨member, notU⟩)
      exact (separates t₀ t t₀U notU).2 (there _ (List.mem_map.mpr ⟨t, tOut, rfl⟩))
  have along : ∀ (cover : Set X), (∀ t ∈ cover, t ∈ targets) → ∀ z : X,
      (∀ e, W.label e = ℓ → W.span.source e = z →
        ∃ t ∈ cover, W.LogicallyEquivalent passes (W.span.target e) t) →
      ∀ e, W.label e = ℓ → W.span.source e = z →
        (U (W.span.target e) ↔ W.sat passes ψ (W.span.target e)) := by
    intro cover inside z covered e labelled source
    obtain ⟨t, member, close⟩ := covered e labelled source
    rw [saturated _ _ close, agree t (inside t member)]
    exact (close ψ).symm
  have atX := (W.reaches_congr passes (along coverX
    (fun _ member => Finset.mem_union_left _ (finiteX.mem_toFinset.mpr member)) x coveredX) θ).mp
    holds
  have atY := (equivalent (.test ℓ θ ψ)).mp atX
  exact (W.reaches_congr passes (along coverY
    (fun _ member => Finset.mem_union_right _ (finiteY.mem_toFinset.mpr member)) y coveredY)
    θ).mpr atY

/-- Logical equivalence is a bisimulation under image-finiteness up to logical
equivalence. -/
theorem isBisimulation_logicallyEquivalent
    (finite : W.ImageFiniteUpTo (W.LogicallyEquivalent passes)) :
    W.IsBisimulation passes (W.LogicallyEquivalent passes) :=
  ⟨fun _ _ equivalent a => equivalent (.atom a), fun _ _ equivalent ℓ _ saturated θ =>
    ⟨W.reaches_of_logicallyEquivalent passes finite equivalent saturated ℓ θ,
      W.reaches_of_logicallyEquivalent passes finite
        (W.logicallyEquivalent_symm passes equivalent) saturated ℓ θ⟩⟩

/-- **Adequacy.** Under image-finiteness up to logical equivalence, two states
satisfy the same formulas exactly when they are bisimilar. Soundness, the
direction from right to left, needs no hypothesis
(`logicallyEquivalent_of_bisimilar`). -/
theorem logicallyEquivalent_iff_bisimilar
    (finite : W.ImageFiniteUpTo (W.LogicallyEquivalent passes)) (x y : X) :
    W.LogicallyEquivalent passes x y ↔ W.Bisimilar passes x y :=
  ⟨fun equivalent => ⟨_, W.isBisimulation_logicallyEquivalent passes finite, equivalent⟩,
    W.logicallyEquivalent_of_bisimilar passes⟩

/-! ## Weights -/

open Classical in
/-- **With the `ℓ`-edges leaving `x` listed, and upward-closed tests, a
modality reads the total weight into its predicate.** -/
theorem reaches_iff_of_edges (upward : UpwardClosed passes) {ℓ : W.Label} {x : X}
    (edges : Finset W.span.Edge)
    (listed : ∀ e, e ∈ edges ↔ W.label e = ℓ ∧ W.span.source e = x) (U : X → Prop) (θ : Θ) :
    W.Reaches passes ℓ x U θ ↔
      passes θ (∑ e ∈ edges.filter (fun e => U (W.span.target e)), W.weight e) := by
  constructor
  · rintro ⟨F, into, holds⟩
    have sub : F ⊆ edges.filter (fun e => U (W.span.target e)) := by
      intro e member
      obtain ⟨labelled, source, inside⟩ := into e member
      exact Finset.mem_filter.mpr ⟨(listed e).mpr ⟨labelled, source⟩, inside⟩
    exact upward θ _ _ holds
      ⟨_, (Finset.sum_sdiff sub (f := W.weight)).symm.trans (add_comm _ _)⟩
  · intro holds
    refine ⟨_, fun e member => ?_, holds⟩
    obtain ⟨inEdges, inside⟩ := Finset.mem_filter.mp member
    obtain ⟨labelled, source⟩ := (listed e).mp inEdges
    exact ⟨labelled, source, inside⟩

open Classical in
/-- **The total weight** of the `ℓ`-edges from `x` into `U`, for finitely many
edges. -/
noncomputable def weightInto (finite : W.EdgeFinite) (ℓ : W.Label) (x : X) (U : X → Prop) : K :=
  ∑ e ∈ (finite ℓ x).toFinset.filter (fun e => U (W.span.target e)), W.weight e

open Classical in
theorem weightInto_eq_of_edges (finite : W.EdgeFinite) {ℓ : W.Label} {x : X}
    (edges : Finset W.span.Edge)
    (listed : ∀ e, e ∈ edges ↔ W.label e = ℓ ∧ W.span.source e = x) (U : X → Prop) :
    W.weightInto finite ℓ x U =
      ∑ e ∈ edges.filter (fun e => U (W.span.target e)), W.weight e := by
  have same : (finite ℓ x).toFinset = edges := by
    ext e
    rw [listed e]
    exact (finite ℓ x).mem_toFinset
  unfold weightInto
  rw [same]

theorem reaches_iff_weightInto (finite : W.EdgeFinite) (upward : UpwardClosed passes)
    (ℓ : W.Label) (x : X) (U : X → Prop) (θ : Θ) :
    W.Reaches passes ℓ x U θ ↔ passes θ (W.weightInto finite ℓ x U) :=
  W.reaches_iff_of_edges passes upward _ (fun _ => (finite ℓ x).mem_toFinset) U θ

/-- **A weight bisimulation**: related states have the same observations and
the same total weight, under every label, into every saturated predicate. -/
def IsWeightBisimulation (finite : W.EdgeFinite) (R : X → X → Prop) : Prop :=
  (∀ x y, R x y → ∀ a, W.observes a x ↔ W.observes a y) ∧
    ∀ x y, R x y → ∀ (ℓ : W.Label) (U : X → Prop), Saturated R U →
      W.weightInto finite ℓ x U = W.weightInto finite ℓ y U

/-- Weight bisimilarity: the union of all weight bisimulations. -/
def WeightBisimilar (finite : W.EdgeFinite) (x y : X) : Prop :=
  ∃ R, W.IsWeightBisimulation finite R ∧ R x y

/-- Equal weights give a bisimulation for any upward-closed tests. -/
theorem isBisimulation_of_isWeightBisimulation (finite : W.EdgeFinite)
    (upward : UpwardClosed passes) {R : X → X → Prop}
    (weights : W.IsWeightBisimulation finite R) : W.IsBisimulation passes R :=
  ⟨weights.1, fun x y related ℓ U saturated θ => by
    rw [W.reaches_iff_weightInto passes finite upward, W.reaches_iff_weightInto passes finite upward,
      weights.2 x y related ℓ U saturated]⟩

/-- Separating tests see the weights of a bisimulation. -/
theorem isWeightBisimulation_of_isBisimulation (finite : W.EdgeFinite)
    (upward : UpwardClosed passes) (separating : Separating passes) {R : X → X → Prop}
    (bisimulation : W.IsBisimulation passes R) : W.IsWeightBisimulation finite R :=
  ⟨bisimulation.1, fun x y related ℓ U saturated => separating _ _ fun θ => by
    rw [← W.reaches_iff_weightInto passes finite upward,
      ← W.reaches_iff_weightInto passes finite upward]
    exact bisimulation.2 x y related ℓ U saturated θ⟩

theorem bisimilar_iff_weightBisimilar (finite : W.EdgeFinite) (upward : UpwardClosed passes)
    (separating : Separating passes) (x y : X) :
    W.Bisimilar passes x y ↔ W.WeightBisimilar finite x y :=
  ⟨fun ⟨R, bisimulation, related⟩ =>
      ⟨R, W.isWeightBisimulation_of_isBisimulation passes finite upward separating bisimulation,
        related⟩,
    fun ⟨R, weights, related⟩ =>
      ⟨R, W.isBisimulation_of_isWeightBisimulation passes finite upward weights, related⟩⟩

/-- **Adequacy for weights.** With finitely many edges and upward-closed tests
that separate weights, logical equivalence is weight bisimilarity. -/
theorem logicallyEquivalent_iff_weightBisimilar (finite : W.EdgeFinite)
    (upward : UpwardClosed passes) (separating : Separating passes) (x y : X) :
    W.LogicallyEquivalent passes x y ↔ W.WeightBisimilar finite x y := by
  rw [W.logicallyEquivalent_iff_bisimilar passes
    (W.imageFiniteUpTo_of_edgeFinite finite (W.logicallyEquivalent_refl passes))]
  exact W.bisimilar_iff_weightBisimilar passes finite upward separating x y

/-- **Adequacy of the threshold logic over a positive monoid**
(Operational Semantics in Logical Form, Theorem 18). With finitely many edges,
the logic of the support test and every threshold characterises weight
bisimilarity. -/
theorem logicallyEquivalent_iff_weightBisimilar_of_positive (positive : Positive K)
    (finite : W.EdgeFinite) (x y : X) :
    W.LogicallyEquivalent thresholdTest x y ↔ W.WeightBisimilar finite x y :=
  W.logicallyEquivalent_iff_weightBisimilar thresholdTest finite
    positive.upwardClosed_thresholdTest positive.separating_thresholdTest x y

/-- The same over every canonically ordered monoid, where the thresholds are
the order: `ℕ`, `ℝ≥0` and every canonically ordered semiring. -/
theorem logicallyEquivalent_iff_weightBisimilar_of_canonicallyOrdered [PartialOrder K]
    [CanonicallyOrderedAdd K] (finite : W.EdgeFinite) (x y : X) :
    W.LogicallyEquivalent thresholdTest x y ↔ W.WeightBisimilar finite x y :=
  W.logicallyEquivalent_iff_weightBisimilar_of_positive positive_of_canonicallyOrdered finite x y

/-! ## The support logic -/

/-- A test that asks for a nonzero weight is reached exactly through a single
edge with nonzero weight. -/
theorem reaches_iff_of_nonzeroTest {θ : Θ} (nonzeroTest : ∀ w, passes θ w ↔ w ≠ 0)
    {ℓ : W.Label} {x : X} {U : X → Prop} :
    W.Reaches passes ℓ x U θ ↔
      ∃ e, W.label e = ℓ ∧ W.span.source e = x ∧ U (W.span.target e) ∧ W.weight e ≠ 0 := by
  constructor
  · rintro ⟨F, into, holds⟩
    obtain ⟨e, member, nonzero⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero ((nonzeroTest _).mp holds)
    obtain ⟨labelled, source, inside⟩ := into e member
    exact ⟨e, labelled, source, inside, nonzero⟩
  · rintro ⟨e, labelled, source, inside, nonzero⟩
    refine ⟨{e}, fun e' member => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp member]
      exact ⟨labelled, source, inside⟩
    · rw [nonzeroTest, Finset.sum_singleton]
      exact nonzero

theorem reaches_supportTest_iff {ℓ : W.Label} {x : X} {U : X → Prop} :
    W.Reaches supportTest ℓ x U () ↔
      ∃ e, W.label e = ℓ ∧ W.span.source e = x ∧ U (W.span.target e) ∧ W.weight e ≠ 0 :=
  W.reaches_iff_of_nonzeroTest supportTest (fun _ => Iff.rfl)

/-- **Step transfer gives a bisimulation of the support logic.** -/
theorem isBisimulation_supportTest_of_transfer {R : X → X → Prop}
    (observations : ∀ x y, R x y → ∀ a, W.observes a x ↔ W.observes a y)
    (forward : ∀ x y, R x y → ∀ e, W.span.source e = x → W.weight e ≠ 0 →
      ∃ e', W.label e' = W.label e ∧ W.span.source e' = y ∧ W.weight e' ≠ 0 ∧
        R (W.span.target e) (W.span.target e'))
    (backward : ∀ x y, R x y → ∀ e', W.span.source e' = y → W.weight e' ≠ 0 →
      ∃ e, W.label e = W.label e' ∧ W.span.source e = x ∧ W.weight e ≠ 0 ∧
        R (W.span.target e) (W.span.target e')) :
    W.IsBisimulation supportTest R := by
  refine ⟨observations, fun x y related ℓ U saturated θ => ?_⟩
  cases θ
  rw [W.reaches_supportTest_iff, W.reaches_supportTest_iff]
  constructor
  · rintro ⟨e, labelled, source, inside, nonzero⟩
    obtain ⟨e', labelled', source', nonzero', related'⟩ := forward x y related e source nonzero
    exact ⟨e', labelled'.trans labelled, source', (saturated _ _ related').mp inside, nonzero'⟩
  · rintro ⟨e', labelled', source', inside', nonzero'⟩
    obtain ⟨e, labelled, source, nonzero, related'⟩ := backward x y related e' source' nonzero'
    exact ⟨e, labelled.trans labelled', source, (saturated _ _ related').mpr inside', nonzero⟩

/-- **A bisimulation of the support logic that is an equivalence transfers
steps.** -/
theorem transfer_of_isBisimulation_supportTest {R : X → X → Prop}
    (bisimulation : W.IsBisimulation supportTest R) (equivalence : Equivalence R) {x y : X}
    (related : R x y) {e : W.span.Edge} (source : W.span.source e = x) (nonzero : W.weight e ≠ 0) :
    ∃ e', W.label e' = W.label e ∧ W.span.source e' = y ∧ W.weight e' ≠ 0 ∧
      R (W.span.target e) (W.span.target e') := by
  have saturated : Saturated R (R (W.span.target e)) := fun _ _ r =>
    ⟨fun first => equivalence.trans first r,
      fun second => equivalence.trans second (equivalence.symm r)⟩
  have reached : W.Reaches supportTest (W.label e) x (R (W.span.target e)) () :=
    W.reaches_supportTest_iff.mpr ⟨e, rfl, source, equivalence.refl _, nonzero⟩
  obtain ⟨e', labelled, source', related', nonzero'⟩ :=
    W.reaches_supportTest_iff.mp ((bisimulation.2 x y related _ _ saturated ()).mp reached)
  exact ⟨e', labelled, source', nonzero', related'⟩

end WeightedSpan

end Mettapedia.GSLT.WeightedAdequacy
