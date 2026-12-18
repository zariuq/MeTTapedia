module

public import Mettapedia.GSLT.Logic.WeightedTransport
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Basic

/-!
# Controls for the adequacy of the weighted logic

**Completeness needs image-finiteness** (`InfiniteBranching`). Over `ℕ` with
the thresholds of Operational Semantics in Logical Form: one root steps to a
chain of every finite length, another to the same chains and to a loop. The
two roots satisfy the same formulas (`logicallyEquivalent_roots`), since a
formula of depth `d` cannot tell a chain of length at least `d` from the loop,
yet they are not bisimilar (`not_bisimilar_roots`): the loop is bisimilar to no
chain. So the hypothesis of `logicallyEquivalent_iff_bisimilar` fails there
(`not_imageFinite`), and it cannot be dropped.

**The weight form needs positivity** (`NonPositive`). Over `ℤ` every weight is
below every other in the natural preorder, so the thresholds see nothing. A
state with one edge of weight `1` and a state with one edge of weight `2` into
the same sink satisfy the same formulas and are bisimilar
(`bisimilar_first_second`), but their weights differ, so they are not weight
bisimilar (`not_weightBisimilar_first_second`): `ℤ` is not positive
(`not_positive`) and its thresholds do not separate weights
(`not_separating`).

**Positive examples.** `ℕ` is positive (`positive_nat`); over `ℕ` two edges of
weight `1` and one edge of weight `2` into one sink are weight bisimilar
(`Merging.weightBisimilar`), while one edge of weight `1` is told apart from
them by the threshold `2` (`Merging.not_weightBisimilar_single`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.WeightedAdequacy.Controls

open Mettapedia.GSLT.WeightedAdequacy

/-- `ℕ` is positive. -/
theorem positive_nat : Positive ℕ := positive_of_canonicallyOrdered

theorem upwardClosed_nat : UpwardClosed (thresholdTest (K := ℕ)) :=
  positive_nat.upwardClosed_thresholdTest

/-! ## Completeness needs image-finiteness -/

namespace InfiniteBranching

/-- A chain that stops after `n` steps, a loop, and two roots. -/
inductive State where
  | chain (n : ℕ)
  | loop
  | root
  | root'
  deriving DecidableEq

/-- `chain (n+1) → chain n`, `loop → loop`, `root → chain n` and
`root' → chain n` for every `n`, and `root' → loop`. -/
inductive Edge where
  | down (n : ℕ)
  | spin
  | pick (n : ℕ)
  | pick' (n : ℕ)
  | escape
  deriving DecidableEq

def source : Edge → State
  | .down n => .chain (n + 1)
  | .spin => .loop
  | .pick _ => .root
  | .pick' _ => .root'
  | .escape => .root'

def target : Edge → State
  | .down n => .chain n
  | .spin => .loop
  | .pick n => .chain n
  | .pick' n => .chain n
  | .escape => .loop

/-- Every edge has weight `1` and one label; there are no atoms. -/
abbrev system : WeightedSpan.{0, 0, 0, 0, 0} State ℕ where
  span := ⟨Edge, source, target⟩
  Label := Unit
  label _ := ()
  weight _ := 1
  Atom := Empty
  observes a _ := a.elim

abbrev Sat (φ : Formula Empty Unit (Threshold ℕ)) (x : State) : Prop :=
  system.sat thresholdTest φ x

theorem sum_weight (F : Finset Edge) : ∑ e ∈ F, system.weight e = F.card := by
  simp

open Classical in
theorem reaches_of_single {x : State} (e₀ : Edge)
    (listed : ∀ e, e ∈ ({e₀} : Finset Edge) ↔ system.label e = () ∧ system.span.source e = x)
    (U : State → Prop) (θ : Threshold ℕ) :
    system.Reaches thresholdTest () x U θ ↔
      thresholdTest θ (if U (target e₀) then 1 else 0) := by
  classical
  rw [system.reaches_iff_of_edges thresholdTest upwardClosed_nat _ listed U θ]
  by_cases holds : U (target e₀)
  · have whole : ({e₀} : Finset Edge).filter (fun e => U (system.span.target e)) = {e₀} :=
      Finset.filter_true_of_mem fun e member => by
        rw [Finset.mem_singleton.mp member]
        exact holds
    rw [whole, Finset.sum_singleton, ite_eq_left holds]
  · have none : ({e₀} : Finset Edge).filter (fun e => U (system.span.target e)) = ∅ :=
      Finset.filter_false_of_mem fun e member => by
        rw [Finset.mem_singleton.mp member]
        exact holds
    rw [none, Finset.sum_empty, ite_eq_right holds]

theorem listed_chain (m : ℕ) :
    ∀ e, e ∈ ({.down m} : Finset Edge) ↔
      system.label e = () ∧ system.span.source e = .chain (m + 1) := by
  intro e
  cases e <;> simp [system, source]

theorem listed_loop :
    ∀ e, e ∈ ({.spin} : Finset Edge) ↔ system.label e = () ∧ system.span.source e = .loop := by
  intro e
  cases e <;> simp [system, source]

open Classical in
/-- A formula of depth `d` cannot tell a chain of length at least `d` from the
loop. -/
theorem chain_iff_loop : ∀ (φ : Formula Empty Unit (Threshold ℕ)) (n : ℕ), φ.depth ≤ n →
    (Sat φ (.chain n) ↔ Sat φ .loop)
  | .top, _, _ => Iff.rfl
  | .atom a, _, _ => a.elim
  | .neg φ, n, short => not_congr (chain_iff_loop φ n short)
  | .conj φ ψ, n, short =>
      and_congr (chain_iff_loop φ n (le_of_max_le_left short))
        (chain_iff_loop ψ n (le_of_max_le_right short))
  | .test ℓ θ φ, n, short => by
      have depth : φ.depth + 1 ≤ n := short
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have inner := chain_iff_loop φ m (by omega)
      cases ℓ
      show system.Reaches thresholdTest () (.chain (m + 1)) (Sat φ) θ ↔
        system.Reaches thresholdTest () .loop (Sat φ) θ
      rw [reaches_of_single (.down m) (listed_chain m), reaches_of_single .spin listed_loop]
      show thresholdTest θ (if Sat φ (.chain m) then 1 else 0) ↔
        thresholdTest θ (if Sat φ .loop then 1 else 0)
      rw [propext inner]

/-- Swap the two kinds of root edges. -/
def swapRoots : Edge → Edge
  | .pick n => .pick' n
  | .pick' n => .pick n
  | e => e

theorem swapRoots_injective : Function.Injective swapRoots := by
  intro first second same
  cases first <;> cases second <;> simp_all [swapRoots]

/-- The index of an edge from `root'`. -/
def index : Edge → ℕ
  | .pick' n => n
  | _ => 0

/-- Move the edges of `root'` to `root`, sending the escape to the chain of
length `N`. -/
def backTo (N : ℕ) : Edge → Edge
  | .pick' n => .pick n
  | .escape => .pick N
  | e => e

theorem source_root {e : Edge} (from_ : source e = .root) : ∃ n, e = .pick n := by
  cases e <;> simp_all [source]

theorem source_root' {e : Edge} (from_ : source e = .root') :
    (∃ n, e = .pick' n) ∨ e = .escape := by
  cases e <;> simp_all [source]

/-- **The two roots reach the same predicates**, for a predicate that cannot
tell long chains from the loop. -/
theorem reaches_root_iff (U : State → Prop) (d : ℕ)
    (tail : ∀ n, d ≤ n → (U (.chain n) ↔ U .loop)) (θ : Threshold ℕ) :
    system.Reaches thresholdTest () .root U θ ↔ system.Reaches thresholdTest () .root' U θ := by
  classical
  constructor
  · rintro ⟨F, into, holds⟩
    refine ⟨F.image swapRoots, fun e member => ?_, ?_⟩
    · obtain ⟨e₀, inF, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨_, from_, inside⟩ := into e₀ inF
      obtain ⟨n, rfl⟩ := source_root from_
      exact ⟨rfl, rfl, inside⟩
    · rw [sum_weight, Finset.card_image_of_injective _ swapRoots_injective, ← sum_weight]
      exact holds
  · rintro ⟨F, into, holds⟩
    obtain ⟨N, hN⟩ : ∃ N, N = d + F.sup index + 1 := ⟨_, rfl⟩
    have fresh : ∀ n, Edge.pick' n ∈ F → n < N := fun n member => by
      have := Finset.le_sup (f := index) member
      simp only [index] at this
      omega
    have injective : Set.InjOn (backTo N) F := by
      intro first inFirst second inSecond same
      rcases source_root' (into first inFirst).2.1 with ⟨a, rfl⟩ | rfl <;>
        rcases source_root' (into second inSecond).2.1 with ⟨b, rfl⟩ | rfl
      · simpa [backTo] using same
      · have := fresh a inFirst
        simp [backTo] at same
        omega
      · have := fresh b inSecond
        simp [backTo] at same
        omega
      · rfl
    refine ⟨F.image (backTo N), fun e member => ?_, ?_⟩
    · obtain ⟨e₀, inF, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨_, from_, inside⟩ := into e₀ inF
      rcases source_root' from_ with ⟨n, rfl⟩ | rfl
      · exact ⟨rfl, rfl, inside⟩
      · refine ⟨rfl, rfl, ?_⟩
        show U (.chain N)
        exact (tail N (by omega)).mpr inside
    · rw [sum_weight, Finset.card_image_of_injOn injective, ← sum_weight]
      exact holds

/-- **The two roots satisfy the same formulas.** -/
theorem root_iff_root' : ∀ φ : Formula Empty Unit (Threshold ℕ), Sat φ .root ↔ Sat φ .root'
  | .top => Iff.rfl
  | .atom a => a.elim
  | .neg φ => not_congr (root_iff_root' φ)
  | .conj φ ψ => and_congr (root_iff_root' φ) (root_iff_root' ψ)
  | .test ℓ θ φ => by
      cases ℓ
      exact reaches_root_iff (Sat φ) φ.depth (fun n long => chain_iff_loop φ n long) θ

theorem logicallyEquivalent_roots : system.LogicallyEquivalent thresholdTest .root .root' :=
  root_iff_root'

/-- An edge of weight `1` into a predicate reaches it at threshold `1`. -/
theorem reaches_one {x : State} {U : State → Prop} (e : Edge) (from_ : source e = x)
    (inside : U (target e)) : system.Reaches thresholdTest () x U (.atLeast 1) :=
  ⟨{e}, fun e' member => by
    rw [Finset.mem_singleton.mp member]
    exact ⟨rfl, from_, inside⟩, ⟨0, by simp [system]⟩⟩

/-- Reaching at threshold `1` uses an edge. -/
theorem exists_edge_of_reaches_one {x : State} {U : State → Prop}
    (reached : system.Reaches thresholdTest () x U (.atLeast 1)) :
    ∃ e, source e = x ∧ U (target e) := by
  obtain ⟨F, into, ⟨c, total⟩⟩ := reached
  rw [sum_weight] at total
  obtain ⟨e, member⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨_, from_, inside⟩ := into e member
  exact ⟨e, from_, inside⟩

/-- **The loop is bisimilar to no chain.** -/
theorem not_bisimilar_loop_chain : ∀ n, ¬ system.Bisimilar thresholdTest .loop (.chain n) := by
  intro n bisimilar
  let B := system.Bisimilar thresholdTest
  have saturated : Saturated B (B .loop) := fun _ _ related =>
    ⟨fun first => system.bisimilar_trans thresholdTest first related,
      fun second => system.bisimilar_trans thresholdTest second
        (system.bisimilar_symm thresholdTest related)⟩
  induction n with
  | zero =>
      have reached := ((system.isBisimulation_bisimilar thresholdTest).2 _ _ bisimilar () _
        saturated (.atLeast 1)).mp
        (reaches_one .spin rfl (system.bisimilar_refl thresholdTest .loop))
      obtain ⟨e, from_, _⟩ := exists_edge_of_reaches_one reached
      cases e <;> simp [source] at from_
  | succ m previous =>
      have reached := ((system.isBisimulation_bisimilar thresholdTest).2 _ _ bisimilar () _
        saturated (.atLeast 1)).mp
        (reaches_one .spin rfl (system.bisimilar_refl thresholdTest .loop))
      obtain ⟨e, from_, inside⟩ := exists_edge_of_reaches_one reached
      cases e <;> simp [source] at from_
      subst from_
      exact previous inside

/-- **The two roots are not bisimilar.** -/
theorem not_bisimilar_roots : ¬ system.Bisimilar thresholdTest .root .root' := by
  intro bisimilar
  let B := system.Bisimilar thresholdTest
  have saturated : Saturated B (B .loop) := fun _ _ related =>
    ⟨fun first => system.bisimilar_trans thresholdTest first related,
      fun second => system.bisimilar_trans thresholdTest second
        (system.bisimilar_symm thresholdTest related)⟩
  have reached := ((system.isBisimulation_bisimilar thresholdTest).2 _ _ bisimilar () _
    saturated (.atLeast 1)).mpr
    (reaches_one .escape rfl (system.bisimilar_refl thresholdTest .loop))
  obtain ⟨e, from_, inside⟩ := exists_edge_of_reaches_one reached
  obtain ⟨n, rfl⟩ := source_root from_
  exact not_bisimilar_loop_chain n inside

/-- **Completeness fails without image-finiteness.** -/
theorem completeness_needs_imageFiniteness :
    system.LogicallyEquivalent thresholdTest .root .root' ∧
      ¬ system.Bisimilar thresholdTest .root .root' :=
  ⟨logicallyEquivalent_roots, not_bisimilar_roots⟩

theorem not_imageFinite :
    ¬ system.ImageFiniteUpTo (system.LogicallyEquivalent thresholdTest) := fun finite =>
  not_bisimilar_roots
    ((system.logicallyEquivalent_iff_bisimilar thresholdTest finite _ _).mp
      logicallyEquivalent_roots)

/-- Soundness survives infinite branching: each root is bisimilar to itself,
and bisimilar states satisfy the same formulas. -/
theorem sound_here (φ : Formula Empty Unit (Threshold ℕ)) : Sat φ .root ↔ Sat φ .root :=
  system.logicallyEquivalent_of_bisimilar thresholdTest
    (system.bisimilar_refl thresholdTest .root) φ

end InfiniteBranching

/-! ## The weight form needs positivity -/

namespace NonPositive

theorem naturalLE_int (r w : ℤ) : NaturalLE r w := ⟨w - r, by omega⟩

/-- **`ℤ` is not positive.** -/
theorem not_positive : ¬ Positive ℤ := fun positive =>
  absurd (positive 0 1 (naturalLE_int 0 1) (naturalLE_int 1 0)) (by decide)

/-- **The thresholds over `ℤ` do not separate weights.** -/
theorem not_separating : ¬ Separating (thresholdTest (K := ℤ)) := fun separating =>
  absurd (separating 1 2 fun
    | .support => by simp [thresholdTest]
    | .atLeast r => iff_of_true (naturalLE_int r 1) (naturalLE_int r 2)) (by decide)

inductive State where
  | first
  | second
  | sink
  deriving DecidableEq

inductive Edge where
  | one
  | two
  deriving DecidableEq

def source : Edge → State
  | .one => .first
  | .two => .second

/-- `first → sink` with weight `1`, `second → sink` with weight `2`. -/
abbrev system : WeightedSpan.{0, 0, 0, 0, 0} State ℤ where
  span := ⟨Edge, source, fun _ => .sink⟩
  Label := Unit
  label _ := ()
  weight
    | .one => 1
    | .two => 2
  Atom := Empty
  observes a _ := a.elim

theorem edgeFinite : system.EdgeFinite := fun _ _ =>
  (Finset.finite_toSet ({.one, .two} : Finset Edge)).subset fun e _ => by cases e <;> simp

theorem reaches_iff_sink {x : State} (e₀ : Edge) (from_ : source e₀ = x)
    (only : ∀ e, source e = x → e = e₀) (U : State → Prop) (θ : Threshold ℤ) :
    system.Reaches thresholdTest () x U θ ↔ (θ = .support → U .sink) := by
  cases θ with
  | atLeast r =>
      exact iff_of_true ⟨∅, fun _ member => absurd member (Finset.notMem_empty _),
        naturalLE_int r _⟩ (fun absurdity => by cases absurdity)
  | support =>
      rw [system.reaches_iff_of_nonzeroTest thresholdTest (θ := .support) (fun _ => Iff.rfl)]
      constructor
      · rintro ⟨e, _, _, inside, _⟩ _
        exact inside
      · intro holds
        refine ⟨e₀, rfl, from_, holds rfl, ?_⟩
        cases e₀ <;> simp

theorem logicallyEquivalent_first_second :
    system.LogicallyEquivalent thresholdTest .first .second := by
  intro φ
  induction φ with
  | top => exact Iff.rfl
  | atom a => exact a.elim
  | neg φ inner => exact not_congr inner
  | conj φ ψ left right => exact and_congr left right
  | test ℓ θ φ _ =>
      cases ℓ
      show system.Reaches thresholdTest () .first _ θ ↔ system.Reaches thresholdTest () .second _ θ
      rw [reaches_iff_sink (x := .first) .one rfl (fun e from_ => by cases e <;> simp_all [source]),
        reaches_iff_sink (x := .second) .two rfl (fun e from_ => by cases e <;> simp_all [source])]

/-- **Without positivity the logic still characterises bisimilarity**: the two
states are bisimilar. -/
theorem bisimilar_first_second : system.Bisimilar thresholdTest .first .second :=
  (system.logicallyEquivalent_iff_bisimilar thresholdTest
    (system.imageFiniteUpTo_of_edgeFinite edgeFinite
      (system.logicallyEquivalent_refl thresholdTest)) _ _).mp
    logicallyEquivalent_first_second

open Classical in
theorem weightInto_of_sink {x : State} (e₀ : Edge) (from_ : source e₀ = x)
    (only : ∀ e, source e = x → e = e₀) (U : State → Prop) (holds : U .sink) :
    system.weightInto edgeFinite () x U = system.weight e₀ := by
  rw [system.weightInto_eq_of_edges edgeFinite {e₀} (fun e => by
    constructor
    · intro member
      rw [Finset.mem_singleton.mp member]
      exact ⟨rfl, from_⟩
    · rintro ⟨_, from'⟩
      exact Finset.mem_singleton.mpr (only e from'))]
  rw [Finset.filter_true_of_mem (fun _ _ => holds), Finset.sum_singleton]

/-- **But they are not weight bisimilar**: the weights are `1` and `2`. -/
theorem not_weightBisimilar_first_second :
    ¬ system.WeightBisimilar edgeFinite .first .second := by
  rintro ⟨R, weights, related⟩
  have same := weights.2 _ _ related () (fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [weightInto_of_sink (x := .first) .one rfl (fun e from_ => by cases e <;> simp_all [source])
      _ trivial,
    weightInto_of_sink (x := .second) .two rfl (fun e from_ => by cases e <;> simp_all [source])
      _ trivial] at same
  exact absurd same (by decide)

/-- **Adequacy for weights fails over `ℤ`.** -/
theorem weight_form_needs_positivity :
    system.LogicallyEquivalent thresholdTest .first .second ∧
      ¬ system.WeightBisimilar edgeFinite .first .second :=
  ⟨logicallyEquivalent_first_second, not_weightBisimilar_first_second⟩

end NonPositive

/-! ## Weights merge across derivations, and counts are seen -/

namespace Merging

inductive State where
  | twice
  | once
  | single
  | sink
  deriving DecidableEq

/-- `twice` has two edges of weight `1` to the sink, `once` one edge of weight
`2`, and `single` one edge of weight `1`. -/
inductive Edge where
  | left
  | right
  | double
  | lone
  deriving DecidableEq

def source : Edge → State
  | .left => .twice
  | .right => .twice
  | .double => .once
  | .lone => .single

abbrev system : WeightedSpan.{0, 0, 0, 0, 0} State ℕ where
  span := ⟨Edge, source, fun _ => .sink⟩
  Label := Unit
  label _ := ()
  weight
    | .double => 2
    | _ => 1
  Atom := Empty
  observes a _ := a.elim

theorem edgeFinite : system.EdgeFinite := fun _ _ =>
  (Finset.finite_toSet ({.left, .right, .double, .lone} : Finset Edge)).subset fun e _ => by
    cases e <;> simp

open Classical in
theorem weightInto_eq {x : State} (edges : Finset Edge)
    (listed : ∀ e, e ∈ edges ↔ system.label e = () ∧ system.span.source e = x)
    (U : State → Prop) :
    system.weightInto edgeFinite () x U = if U .sink then ∑ e ∈ edges, system.weight e else 0 := by
  rw [system.weightInto_eq_of_edges edgeFinite edges listed U]
  by_cases holds : U .sink
  · rw [ite_eq_left holds, Finset.filter_true_of_mem fun _ _ => holds]
  · rw [ite_eq_right holds, Finset.filter_false_of_mem fun _ _ => holds, Finset.sum_empty]

open Classical in
theorem weightInto_twice (U : State → Prop) :
    system.weightInto edgeFinite () .twice U = if U .sink then 2 else 0 := by
  rw [weightInto_eq {.left, .right} (fun e => by cases e <;> simp [source])]
  simp

open Classical in
theorem weightInto_once (U : State → Prop) :
    system.weightInto edgeFinite () .once U = if U .sink then 2 else 0 := by
  rw [weightInto_eq {.double} (fun e => by cases e <;> simp [source])]
  simp

open Classical in
theorem weightInto_single (U : State → Prop) :
    system.weightInto edgeFinite () .single U = if U .sink then 1 else 0 := by
  rw [weightInto_eq {.lone} (fun e => by cases e <;> simp [source])]
  simp

/-- **Two edges of weight `1` weigh as much as one edge of weight `2`.** -/
theorem weightBisimilar : system.WeightBisimilar edgeFinite .twice .once := by
  refine ⟨fun x y => x = y ∨ (x = .twice ∧ y = .once) ∨ (x = .once ∧ y = .twice),
    ⟨fun _ _ _ a => a.elim, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  rintro x y related ℓ U _
  cases ℓ
  rcases related with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [weightInto_twice, weightInto_once]
  · rw [weightInto_twice, weightInto_once]

/-- **One edge of weight `1` is told apart from them.** -/
theorem not_weightBisimilar_single : ¬ system.WeightBisimilar edgeFinite .twice .single := by
  rintro ⟨R, weights, related⟩
  have same := weights.2 _ _ related () (fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [weightInto_twice, weightInto_single] at same
  simp at same

/-- The same distinction, read in the logic: the two derivations reach the sink
at threshold `2`, the single one does not. -/
theorem threshold_two_separates :
    system.sat thresholdTest (.test () (.atLeast 2) .top) .twice ∧
      ¬ system.sat thresholdTest (.test () (.atLeast 2) .top) .single := by
  have upward := positive_nat.upwardClosed_thresholdTest
  constructor
  · show system.Reaches thresholdTest () .twice _ (.atLeast 2)
    rw [system.reaches_iff_weightInto thresholdTest edgeFinite upward, weightInto_twice,
      ite_eq_left (show system.sat thresholdTest .top .sink from trivial)]
    exact naturalLE_refl 2
  · show ¬ system.Reaches thresholdTest () .single _ (.atLeast 2)
    rw [system.reaches_iff_weightInto thresholdTest edgeFinite upward, weightInto_single,
      ite_eq_left (show system.sat thresholdTest .top .sink from trivial)]
    rintro ⟨c, total⟩
    omega

end Merging

namespace Parallel

/-- Two derivations from every state to every natural number. -/
def copies : WeightedSpan ℕ ℕ where
  span := { Edge := ℕ × ℕ × Bool, source := Prod.fst, target := fun e => e.2.1 }
  Label := Unit
  label _ := ()
  weight _ := 1
  Atom := ℕ
  observes a x := x = a

def merged (w : ℕ) : WeightedSpan ℕ ℕ where
  span := { Edge := ℕ × ℕ, source := Prod.fst, target := Prod.snd }
  Label := Unit
  label _ := ()
  weight _ := w
  Atom := ℕ
  observes a x := x = a

def labels : copies.Relabeling (merged 2) id := ⟨id,id,fun _ _ => Iff.rfl⟩

theorem unbounded : ¬ copies.EdgeFinite := by
  intro finite
  have h := finite () 0
  let f : ℕ → copies.span.Edge := fun i => (0,i,false)
  have incl : ∀ i, f i ∈ {e | copies.label e = () ∧ copies.span.source e = 0} :=
    fun _ => ⟨rfl,rfl⟩
  have inj : Function.Injective f := fun _ _ e => congrArg copies.span.target e
  exact Set.infinite_range_of_injective inj (h.subset (Set.range_subset_iff.mpr incl))

/-- Each pair of copies may merge at its own destination. -/
theorem balanced (φ : Formula ℕ Unit (Threshold ℕ)) (x : ℕ) :
    copies.sat thresholdTest φ x ↔ (merged 2).sat thresholdTest φ x := by
  have same := WeightedSpan.sat_of_coupling thresholdTest labels upwardClosed_nat
  suffices copies.sat thresholdTest φ x ↔
      (merged 2).sat thresholdTest (φ.map id id) x by
    erw [Formula.map_id φ] at this
    exact this
  apply same _ φ x
  intro k y
  let p : ℕ × Bool → copies.span.Edge := fun i => (y,i)
  let q : ℕ × Bool → (merged 2).span.Edge := fun i => (y,i.1)
  refine ⟨ℕ × Bool,fun _ => 1,p,q,⟨fun _ => ⟨rfl,rfl⟩,?_⟩,⟨fun _ => ⟨rfl,rfl⟩,?_⟩,fun _ => rfl⟩
  · rintro ⟨s,u⟩ _ rfl
    refine ⟨{u},?_,?_⟩
    · simp [p,copies]
    · simp [copies]
  · rintro ⟨s,m⟩ _ rfl
    refine ⟨{(m,false),(m,true)},?_,?_⟩
    · rintro ⟨j,b⟩
      cases b <;> simp [q,merged]
    · simp [merged]

/-- Endpoints and support are unchanged if each pair is charged
only once. The threshold at a single destination detects the loss. -/
theorem undercount :
    copies.sat thresholdTest (.test () (.atLeast 2) (.atom (0 : ℕ))) 0 ∧
      ¬ (merged 1).sat thresholdTest (.test () (.atLeast 2) (.atom (0 : ℕ))) 0 := by
  constructor
  · apply (balanced (.test () (.atLeast 2) (.atom (0 : ℕ))) 0).mpr
    refine ⟨{(0,0)},?_,?_⟩
    · intro e h
      obtain rfl := Finset.mem_singleton.mp h
      exact ⟨rfl,rfl,rfl⟩
    · erw [Finset.sum_singleton]
      exact naturalLE_refl 2
  · rintro ⟨F,into,c,h⟩
    change Finset (ℕ × ℕ) at F
    have sub : F ⊆ {(0,0)} := by
      intro e live
      exact Finset.mem_singleton.mpr (Prod.ext (into e live).2.1 (into e live).2.2)
    have small : F.card ≤ 1 := (Finset.card_le_card sub).trans (by simp)
    change (∑ _ ∈ F, (1 : ℕ)) = 2 + c at h
    simp at h
    omega

#print axioms unbounded
#print axioms balanced
#print axioms undercount

end Parallel

end Mettapedia.GSLT.WeightedAdequacy.Controls
