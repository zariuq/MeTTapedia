module

public import Mettapedia.TypeTheory.BubbleEqualityExperiments

/-!
# Every individual equation count can agree while learning differs

Two catalogues each contain three distinct strict models. For *every*
equation of the comparison core, from ground equations to equations
between expressions under binders, the numbers of supports and
refutations agree at the empty base. In one catalogue a single
permitted test decides the target. In the other no interrogation
using only permitted tests suffices.

This is an obstruction to selecting experiments from the separate
counts. Satisfaction of one equation in a fixed hidden model is not
the same as its conversion in the common base.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleCatalogueMarginals

open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel Satisfaction PositiveQueryCost
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open BubbleWeakness BubbleCatalogueCapacity BubbleEqualityExperiments Set

inductive Panel where | predictive | ambiguous
  deriving DecidableEq, Repr

def labels : Panel → Fin 3 → Fin 4 → Fin 4
  | .predictive => ![![0,0,0,1],![0,1,0,0],![0,1,2,1]]
  | .ambiguous => ![![0,0,0,0],![0,1,0,2],![0,1,2,3]]

def slot (n : ℕ) : Fin 4 := Fin.ofNat 4 n

def place : Term → Fin 4
  | .base i => slot i
  | _ => 0

def world (P : Panel) (r : Fin 3) : Model :=
  kernel (labels P r ∘ slot)

def bits (q : Formula) := (place q.1,place q.2)

def test (P : Panel) (r : Fin 3) (v : Fin 4 × Fin 4) :=
  labels P r v.1 == labels P r v.2

theorem paint (P : Panel) (r : Fin 3) (t : Term) :
    colour (labels P r ∘ slot) t = labels P r (place t) := by
  cases t <;> rfl

theorem reads (P : Panel) (r : Fin 3) (q : Formula) :
    strictSat (world P r) q ↔ test P r (bits q) = true := by
  change colour (labels P r ∘ slot) q.1 = colour (labels P r ∘ slot) q.2 ↔ _
  rw [paint,paint,test,beq_iff_eq]
  rfl

/-- Check each pair of labels, not just the two probes appearing
    in the example. -/
theorem distinguishable : ∀ P : Panel, ∀ i j : Fin 3,
    (∀ v, test P i v = test P j v) → i = j := by intro P; cases P <;> decide

theorem distinct (P : Panel) : Function.Injective (world P) := by
  intro i j e
  apply distinguishable P
  rintro ⟨a,b⟩
  have asLabel : bits (compareAt a.val b.val) = (a,b) := by
    have fixed : ∀ i : Fin 4, slot i.val = i := by decide
    exact Prod.ext (fixed a) (fixed b)
  rw [← asLabel]
  apply Bool.eq_iff_iff.mpr
  rw [← reads,← reads,e]

def positive (P : Panel) (v : Fin 4 × Fin 4) :=
  Finset.univ.filter fun r => test P r v = true

theorem balance : ∀ v, (positive .predictive v).card = (positive .ambiguous v).card := by
  decide

theorem supporters (P : Panel) (q : Formula) :
    (answer strictSat ∅ q).supporting ∩ range (world P) =
      world P '' (↑(positive P (bits q)) : Set (Fin 3)) := by
  ext m
  constructor
  · rintro ⟨⟨_,yes⟩,i,rfl⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(reads ..).mp yes⟩,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨⟨by simp,(reads ..).mpr (Finset.mem_filter.mp h).2⟩,i,rfl⟩

theorem score (P : Panel) (q : Formula) :
    counts strictSat (range (world P)) ∅ q =
      ((positive P (bits q)).card, 3 - (positive P (bits q)).card) := by
  have totalCount := counts_add_up strictSat (Set.finite_range (world P)) ∅ q
  rw [models_empty, univ_inter, Set.ncard_range_of_injective (distinct P),
    Nat.card_eq_fintype_card, Fintype.card_fin] at totalCount
  have pro : (counts strictSat (range (world P)) ∅ q).1 = (positive P (bits q)).card := by
    rw [counts,supporters,Set.ncard_image_of_injective _ (distinct P),Set.ncard_coe_finset]
  apply Prod.ext pro
  change _ = 3 - _
  omega

/-- Not an average over the questions. This equality holds
    separately at every equation of the language. -/
theorem same_counts (q : Formula) :
    counts strictSat (range (world .predictive)) ∅ q =
      counts strictSat (range (world .ambiguous)) ∅ q := by
  rw [score,score,balance]

def goal := compareAt 0 2

def allowed (q : Formula) := bits q ≠ (0,2) ∧ bits q ≠ (2,0)

theorem one_question : ∀ i, test .predictive i (1,3) = false ↔
    test .predictive i (0,2) = true := by decide

open scoped Classical

noncomputable def oracle (probe : ℕ → Formula) (m : Model) (i : ℕ) :=
  decide (strictSat m (probe i))

theorem predictive (probe : ℕ → Formula) (first : probe 0 = compareAt 1 3) :
    feasible (range (world .predictive)) (fun m => strictSat m goal)
      (oracle probe)
      {i | allowed (probe i)} 1 := by
  refine ⟨.query 0 (.answer true) (.answer false),?_⟩
  rintro _ ⟨i,rfl⟩
  have eq : strictSat (world .predictive i) goal ↔ ¬ strictSat (world .predictive i)
      (compareAt 1 3) := by
    rw [reads,reads]
    change test .predictive i (0,2) = true ↔ _
    exact (one_question i).symm.trans Bool.eq_false_iff
  have scope : allowed (compareAt 1 3) := by
    change (1,3) ≠ ((0,2) : Fin 4 × Fin 4) ∧ (1,3) ≠ ((2,0) : Fin 4 × Fin 4)
    decide
  simp [asked,DecisionTree.trace,DecisionTree.run,oracle,first,eq,scope]

theorem blind : ∀ v, v ≠ (0,2) → v ≠ (2,0) →
    test .ambiguous 1 v = test .ambiguous 2 v := by decide

theorem impossible (probe : ℕ → Formula) (n : ℕ) :
    ¬ feasible (range (world .ambiguous)) (fun m => strictSat m goal)
      (oracle probe) {i | allowed (probe i)} n := by
  rintro ⟨d,h⟩
  obtain ⟨accept,_,uses⟩ := h _ (mem_range_self 1)
  have no := (h _ (mem_range_self 2)).1
  have eq : d.run (oracle probe (world .ambiguous 2)) =
      d.run (oracle probe (world .ambiguous 1)) := by
    apply replay
    intro i mem
    have ok : allowed (probe i) := uses _ mem
    apply Bool.eq_iff_iff.mpr
    simp only [oracle,decide_eq_true_iff,reads,blind _ ok.1 ok.2]
  have yes := accept.mpr ((reads ..).mpr (by rfl))
  have falseReply := (reads ..).mp (no.mp (eq.trans yes))
  cases falseReply

/-- A *single further declared equation* breaks the equality of
    the marginal tables. It asks for the joint incidence of two facts. -/
theorem one_revision :
    CatalogSupports strictSat (range (world .ambiguous)) {compareAt 1 3} goal ∧
    ¬ CatalogSupports strictSat (range (world .predictive)) {compareAt 1 3} goal := by
  constructor
  · rintro _ ⟨i,rfl⟩ h
    have readAt := (reads _ _ (compareAt 1 3)).mp (h rfl)
    apply (reads ..).mpr
    have implication : ∀ i, test .ambiguous i (1,3) = true →
        test .ambiguous i (0,2) = true := by decide
    exact implication i readAt
  intro supported
  have wrong := supported (Set.mem_range_self 2) (by
    rintro _ h
    obtain rfl := mem_singleton_iff.mp h
    exact (reads ..).mpr rfl)
  cases (reads ..).mp wrong

theorem populated (P : Panel) :
    (range (world P) ∩ models strictSat {compareAt 1 3}).Nonempty := by
  cases P
  · refine ⟨_,Set.mem_range_self 2,?_⟩
    rintro _ m
    obtain rfl := mem_singleton_iff.mp m
    exact (reads ..).mpr rfl
  refine ⟨_,Set.mem_range_self 0,?_⟩
  rintro _ m
  obtain rfl := mem_singleton_iff.mp m
  exact (reads ..).mpr rfl

end Mettapedia.TypeTheory.BubbleCatalogueMarginals
