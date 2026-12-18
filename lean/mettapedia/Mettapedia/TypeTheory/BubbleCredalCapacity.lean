module

public import Mettapedia.TypeTheory.BubbleCatalogueCapacity
public import Mettapedia.TypeTheory.BubbleWorldModel

/-!
# The cost of reporting an open interval across conversion contexts

Use all distributions on the admitted catalogue entries. A fixed
catalogue needs one more model to realize full width in every consistent
assignment context than it needs merely to refute the anchor equation.
The extra model can be shared by all those contexts. On conflicting
merges the same catalogue gives certainty instead.

The result counts models, not the size of an intensional description of
a family of models. Width refers to a specified set of distributions;
it is not a frequency or a measure of how many structures are present.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleCredalCapacity

open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel Satisfaction SatisfactionCredal
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.Enactive.CredalWeakness
open BubbleWeakness BubbleCatalogueCapacity Set

variable {U : Type*} [Fintype U] [DecidableEq U]

noncomputable def width (C : U → Model) (Γ : Set Formula) :=
  (querySystem strictSat C).upperScore (vacuous strictSat C Γ) question -
  (querySystem strictSat C).lowerScore (vacuous strictSat C Γ) question

def spans (C : U → Model) (S : Set ℕ) :=
  ∀ x, (∃ i, C i ∈ models strictSat (declare S x)) ∧ width C (declare S x) = 1

theorem spans_iff (C : U → Model) (S : Set ℕ) :
    spans C S ↔ correct (range C) S ∧
      ∀ x, ∃ i, C i ∈ models strictSat (declare S x) ∧ strictSat (C i) question := by
  rw [correct_iff]
  constructor
  · intro test
    have both (x) := (vacuous_width_eq_one_iff strictSat C (test x).1.choose_spec).mp (test x).2
    refine ⟨fun x => ?_,fun x => (both x).1⟩
    obtain ⟨i,m⟩ := (both x).2
    exact ⟨_,⟨i,rfl⟩,m⟩
  rintro ⟨no,yes⟩ x
  obtain ⟨k,inside,holds⟩ := yes x
  obtain ⟨_,⟨i,rfl⟩,m,out⟩ := no x
  exact ⟨⟨k,inside⟩,(vacuous_width_eq_one_iff strictSat C inside).mpr
    ⟨⟨k,inside,holds⟩,⟨i,m,out⟩⟩⟩

/-- Count distinct models, not the indices used to enumerate them. -/
theorem models_lower_bound {n : ℕ} (C : U → Model) (ok : spans C (initial n)) :
    2 ^ n + 1 ≤ (range C).ncard := by
  obtain ⟨test,positive⟩ := (spans_iff ..).mp ok
  obtain ⟨k,_,sat⟩ := positive (fun _ => false)
  have reduced : correct (range C \ {C k}) (initial n) := by
    apply (correct_iff ..).mpr
    intro x
    obtain ⟨m,mem,here,no⟩ := (correct_iff ..).mp test x
    refine ⟨m,⟨mem,?_⟩,here,no⟩
    intro eq
    obtain rfl := mem_singleton_iff.mp eq
    exact no sat
  rw [← Set.ncard_sdiff_singleton_add_one (Set.mem_range_self k) (Set.finite_range C)]
  exact Nat.add_le_add_right (lower_bound ((Set.finite_range C).sdiff) n reduced) _

def catalogue (n : ℕ) : Option (Fin n → Bool) → Model
  | none => total
  | some p => witness (padded p)

theorem attains (n : ℕ) : spans (catalogue n) (initial n) := by
  apply (spans_iff ..).mpr
  refine ⟨more ?_ (Set.Subset.refl _) (exact_at n),?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨some p,rfl⟩
  exact fun _ => ⟨none, fun _ _ => total_strictSat _,total_strictSat _⟩

theorem sharp (n : ℕ) : (range (catalogue n)).ncard = 2 ^ n + 1 := by
  refine Nat.le_antisymm ?_ (models_lower_bound _ (attains n))
  rw [← Set.image_univ]
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]
  simp

/-- A fixed catalogue that contains the universal congruence and
    correctly filters every assignment also decides every overlap. -/
theorem merge_width {n : ℕ} (C : U → Model) (all : total ∈ range C)
    (test : correct (range C) (initial n))
    (S T : Set ℕ) (s : S ⊆ initial n) (t : T ⊆ initial n) (x y : Stream) :
    let Γ := declare S x ∪ declare T y
    (width C Γ = 0 ↔ ∃ i ∈ S ∩ T, x i ≠ y i) ∧
    (width C Γ = 1 ↔ ∀ i ∈ S ∩ T, x i = y i) := by
  let Γ := declare S x ∪ declare T y
  obtain ⟨k,universal⟩ := all
  have inside : C k ∈ models strictSat Γ := by
    rw [universal]
    exact fun _ _ => total_strictSat _
  have top : strictSat (C k) question := universal.symm ▸ total_strictSat _
  have decide : CatalogSupports strictSat (range C) Γ question ↔ ∃ i ∈ S ∩ T, x i ≠ y i :=
    ((revision_iff ..).mpr test S s T t x y).trans (overlap S T x y)
  have unknown : width C Γ = 1 ↔ ¬ CatalogSupports strictSat (range C) Γ question := by
    rw [width,vacuous_width_eq_one_iff strictSat C inside]
    constructor
    · rintro ⟨_,i,m,h⟩ ok
      exact h (ok ⟨i,rfl⟩ m)
    intro rejected
    refine ⟨⟨k,inside,top⟩,?_⟩
    by_contra! h
    apply rejected
    rintro _ ⟨i,rfl⟩ ok
    exact h i ok
  have yes : width C Γ = 0 ↔ CatalogSupports strictSat (range C) Γ question :=
    ⟨fun z => by_contra fun no => zero_ne_one (z.symm.trans (unknown.mpr no)),
     fun ok => width_eq_zero_of_supports strictSat C (vacuous_nonempty strictSat C inside)
       (vacuous_admitted strictSat C Γ) ok⟩
  exact ⟨yes.trans decide,by simpa using unknown.trans (not_congr decide)⟩

/-- Both agents observe width one. The joint width is one or zero
    according to whether the assignments agree, even with no change of
    question or catalogue. -/
theorem individual_widths_do_not_merge :
    ¬ ∃ mix : ℝ → ℝ → ℝ, ∀ x y : Stream,
      mix (width (catalogue 1) (declare (initial 1) x))
          (width (catalogue 1) (declare (initial 1) y)) =
        width (catalogue 1) (declare (initial 1) x ∪ declare (initial 1) y) := by
  rintro ⟨mix,merges⟩
  let x : Stream := fun _ => false
  let y : Stream := fun _ => true
  have full := attains 1
  have one := merges x x
  rw [(full x).2, union_self, (full x).2] at one
  have two := merges x y
  have agree := (spans_iff ..).mp full
  have diff := (merge_width (catalogue 1) ⟨none,rfl⟩ agree.1 _ _
    (Subset.refl _) (Subset.refl _) x y).1.mpr ⟨0,⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,by decide⟩
  rw [(full x).2,(full y).2,diff,one] at two
  exact one_ne_zero two

def extendWord (k r : ℕ) (x : Stream) (tail : Fin r → Bool) : Model :=
  witness (padded (Fin.append (depth k x) tail))

theorem component {n : ℕ} (p : Fin n → Bool) (i : Fin n) : padded p i.val = p i :=
  congrFun (depth_splice p _) i

theorem suffix_injective (k r : ℕ) (x : Stream) :
    Function.Injective (extendWord k r x) := by
  intro u v eq
  have same := congrArg (depth (k+r) ∘ decode) eq
  simp only [Function.comp_apply,extendWord,read_stream,padded,depth_splice] at same
  funext i
  simpa only [Fin.append_right] using congrFun same (Fin.natAdd k i)

/-- The catalogue is fixed at resolution k+r. The context supplies
    the first k declarations. Exactly the r remaining bits are free
    in the countermodels. -/
theorem surviving_refutations (k r : ℕ) (x : Stream) :
    (answer strictSat (declare (initial k) x) question).refuting ∩
      range (catalogue (k+r)) = range (extendWord k r x) := by
  ext m
  constructor
  · rintro ⟨⟨ok,out⟩,j,rfl⟩
    cases j with
    | none => exact (out (total_strictSat _)).elim
    | some p =>
      have agrees := (paints ..).mp (show witness (padded p) ∈ models strictSat
        (declare (initial k) x) from ok)
      refine ⟨fun i => p (Fin.natAdd k i),?_⟩
      apply congrArg witness
      apply congrArg padded
      funext i
      refine Fin.addCases (fun z => ?_) (fun z => ?_) i
      · rw [Fin.append_left]
        exact (agrees z.val z.isLt).symm.trans (component p (Fin.castAdd r z))
      rw [Fin.append_right]
  rintro ⟨tail,rfl⟩
  refine ⟨⟨(paints ..).mpr ?_,separates _⟩,some (Fin.append (depth k x) tail),rfl⟩
  intro i h
  let z : Fin k := ⟨i,h⟩
  exact (component _ (Fin.castAdd r z)).trans (Fin.append_left (depth k x) tail z)

theorem sole_supporter (n : ℕ) (Γ : Set Formula) :
    (answer strictSat Γ question).supporting ∩ range (catalogue n) = {total} := by
  ext m
  constructor
  · rintro ⟨⟨_,yes⟩,j,rfl⟩
    cases j with
    | none => rfl
    | some p => exact (separates _ yes).elim
  intro mem
  obtain rfl := mem_singleton_iff.mp mem
  exact ⟨⟨fun _ _ => total_strictSat _,total_strictSat _⟩,none,rfl⟩

theorem evidence (k r : ℕ) (x : Stream) :
    counts strictSat (range (catalogue (k+r))) (declare (initial k) x) question = (1, 2 ^ r) := by
  rw [counts,sole_supporter,surviving_refutations,ncard_singleton,
    ncard_range_of_injective (suffix_injective k r x),Nat.card_eq_fintype_card]
  simp

/-- Decreasing the number of possibilities need not decrease
    vacuous width. This uses the very same catalogue for every
    prefix of a fixed total depth. -/
theorem mass_and_width (k r : ℕ) (x : Stream) :
    (models strictSat (declare (initial k) x) ∩ range (catalogue (k+r))).ncard = 1 + 2 ^ r ∧
    width (catalogue (k+r)) (declare (initial k) x) = 1 := by
  constructor
  · have eq := counts_add_up strictSat (Set.finite_range (catalogue (k+r)))
      (declare (initial k) x) question
    rw [evidence] at eq
    exact eq.symm
  have sub : initial k ⊆ initial (k+r) :=
    fun _ h => lt_of_lt_of_le h (Nat.le_add_right k r)
  have both := merge_width (catalogue (k+r)) ⟨none,rfl⟩
    ((spans_iff ..).mp (attains (k+r))).1 _ _ sub sub x x
  have yes := both.2.mpr (fun _ _ => rfl)
  rwa [Set.union_self] at yes

end Mettapedia.TypeTheory.BubbleCredalCapacity
