module

public import Mettapedia.Logic.Relation.IndependentProduct
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Splitting a multiset of independent inputs

A firing consumes one occurrence and produces a finite multiset. The
relation between that input and its products is arbitrary. It may inspect
an immutable environment, open binders, branch or have infinite runs.

Forgetting which worker owns each occurrence is a functional bisimulation
from the asynchronous product to the ordinary step. Each fibre of this
map is finite, including for an infinite alphabet. Finite fibres suffice
for reflection of reachable cycles. Consequently endpoint multisets can
be combined by addition, retaining even equal occurrences, and both
termination and existence of a cycle are componentwise questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation

open _root_.Relation
open StrategyNeed (Terminates results)
open IndependentNormalization (Cyclic)

universe u v
variable {X : Type u} {Y : Type v}

/-- A transition-preserving map with a lift for every transition
starting at the image of the current point. -/
structure FunctionalBisimulation (R : X → X → Prop) (S : Y → Y → Prop) (f : X → Y) : Prop where
  map : ∀ ⦃x y⦄, R x y → S (f x) (f y)
  lift : Fibration (Function.swap R) (Function.swap S) f

namespace FunctionalBisimulation

variable {R : X → X → Prop} {S : Y → Y → Prop} {f : X → Y}
  (b : FunctionalBisimulation R S f) {x z : X} {y : Y}

include b

theorem reach (h : ReflTransGen R x z) : ReflTransGen S (f x) (f z) :=
  ReflTransGen.lift (p := S) f b.map _ _ h

theorem lift_reach (h : ReflTransGen S (f x) y) :
    ∃ z, ReflTransGen R x z ∧ f z = y := by
  induction h with
  | refl => exact ⟨x, .refl, rfl⟩
  | tail _ step ih =>
    obtain ⟨u, path, rfl⟩ := ih
    obtain ⟨v, action, rfl⟩ := b.lift step
    exact ⟨v, path.tail action, rfl⟩

theorem lift_path (h : TransGen S (f x) y) :
    ∃ z, TransGen R x z ∧ f z = y := by
  obtain ⟨u, first, rest⟩ := TransGen.head'_iff.mp h
  obtain ⟨v, action, rfl⟩ := b.lift first
  obtain ⟨z, tail, rfl⟩ := b.lift_reach rest
  exact ⟨z, .head' action tail, rfl⟩

theorem normal_iff : IsNormal S (f x) ↔ IsNormal R x := by
  constructor
  · exact fun stop _ edge => stop _ (b.map edge)
  · intro stop _ edge
    obtain ⟨_, action, _⟩ := b.lift edge
    exact stop _ action

theorem image : results S (f x) = f '' results R x := by
  ext y
  constructor
  · rintro ⟨path, stop⟩
    obtain ⟨z, walk, rfl⟩ := b.lift_reach path
    exact ⟨z, ⟨walk, b.normal_iff.mp stop⟩, rfl⟩
  · rintro ⟨z, ⟨walk, stop⟩, rfl⟩
    exact ⟨b.reach walk, b.normal_iff.mpr stop⟩

theorem termination_iff : Terminates S (f x) ↔ Terminates R x := by
  constructor
  · intro finite
    exact Subrelation.accessible (fun edge => b.map edge) (InvImage.accessible f finite)
  · exact Acc.of_fibration f b.lift

theorem cycle (h : Cyclic R x) : Cyclic S (f x) := by
  obtain ⟨z, start, loop⟩ := h
  exact ⟨f z, b.reach start, TransGen.lift (p := S) f b.map _ _ loop⟩

/-- Each return downstairs lifts to a positive path. If no lifted
state returns to itself, the next lift must avoid that state, strictly
shrinking the finite set of remaining candidates. -/
theorem cycles_iff (finite : ∀ y, ∃ pool : Finset X, ∀ z, f z = y → z ∈ pool) :
    Cyclic S (f x) ↔ Cyclic R x := by
  classical
  refine ⟨?_, b.cycle⟩
  rintro ⟨y, path, loop⟩
  obtain ⟨z, reach, rfl⟩ := b.lift_reach path
  obtain ⟨pool, covers⟩ := finite (f z)
  suffices more : ∀ (remaining : Finset X) (p : X), ReflTransGen R x p → f p = f z →
      (∀ q, ReflTransGen R p q → f q = f z → q ∈ remaining) → Cyclic R x from
    more pool z reach rfl (fun q _ => covers q)
  intro remaining
  induction remaining using Finset.strongInductionOn with
  | _ candidates ih =>
    intro p start inFibre within
    have singleLap : TransGen S (f p) (f z) := by rw [inFibre]; exact loop
    obtain ⟨q, lap, again⟩ := b.lift_path singleLap
    by_cases returns : ReflTransGen R q p
    · exact ⟨p, start, lap.trans_left returns⟩
    · refine ih (candidates.erase p) (Finset.erase_ssubset (within p .refl inFibre))
        q (start.trans lap.to_reflTransGen) again ?_
      intro t later same
      exact Finset.mem_erase.mpr ⟨fun eq => returns (eq ▸ later),
        within t (lap.to_reflTransGen.trans later) same⟩

end FunctionalBisimulation

namespace MultisetInterleaving

variable {Item : Type u} (out : Item → Multiset Item → Prop)

/-- One actual occurrence is taken. All of its products are added. -/
def Step (s t : Multiset Item) : Prop :=
  ∃ x rest made, s = x ::ₘ rest ∧ out x made ∧ t = rest + made

def merge (pair : Multiset Item × Multiset Item) : Multiset Item := pair.1 + pair.2

theorem erase_ownership :
    FunctionalBisimulation (Prod.GameAdd (Step out) (Step out)) (Step out) merge where
  map := by
    intro p q edge
    cases edge with
    | fst left =>
      obtain ⟨x, rest, made, rfl, next, rfl⟩ := left
      exact ⟨x, _, made, Multiset.cons_add .., next, by simp only [merge, add_right_comm]⟩
    | snd right =>
      obtain ⟨x, rest, made, rfl, next, rfl⟩ := right
      exact ⟨x, _, made, Multiset.add_cons .., next, by simp only [merge, add_assoc]⟩
  lift := by
    rintro ⟨left, right⟩ _ ⟨x, rest, made, split, next, rfl⟩
    change left + right = x ::ₘ rest at split
    have member : x ∈ left + right := split.symm ▸ Multiset.mem_cons_self ..
    rcases Multiset.mem_add.mp member with l | r
    · obtain ⟨other, rfl⟩ := Multiset.exists_cons_of_mem l
      rw [Multiset.cons_add, Multiset.cons_inj_right] at split
      subst rest
      exact ⟨(other + made, right), .fst ⟨x, other, made, rfl, next, rfl⟩, add_right_comm ..⟩
    · obtain ⟨other, rfl⟩ := Multiset.exists_cons_of_mem r
      rw [Multiset.add_cons, Multiset.cons_inj_right] at split
      subst rest
      exact ⟨(left, other + made), .snd ⟨x, other, made, rfl, next, rfl⟩, (add_assoc ..).symm⟩

theorem finite_splits (s : Multiset Item) :
    ∃ pool : Finset (Multiset Item × Multiset Item), ∀ z, merge z = s → z ∈ pool := by
  classical
  refine ⟨s.powerset.toFinset ×ˢ s.powerset.toFinset, ?_⟩
  rintro ⟨left, right⟩ rfl
  simp only [Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_powerset, merge]
  exact ⟨Multiset.le_add_right .., Multiset.le_add_left ..⟩

variable (p q : Multiset Item)

/-- This equality of outcome sets includes every way of resolving a race
inside each worker. The addition on the right retains multiplicity. -/
theorem outcomes : results (Step out) (p + q) =
    merge '' (results (Step out) p ×ˢ results (Step out) q) := by
  rw [← IndependentProduct.results_eq (p := (p, q))]
  exact (erase_ownership out).image (x := (p,q))

theorem cycles : Cyclic (Step out) (p + q) ↔ Cyclic (Step out) p ∨ Cyclic (Step out) q :=
  ((erase_ownership out).cycles_iff finite_splits (x := (p,q))).trans IndependentProduct.cyclic_iff

theorem termination : Terminates (Step out) (p + q) ↔ Terminates (Step out) p ∧ Terminates (Step out) q :=
  ((erase_ownership out).termination_iff (x := (p,q))).trans IndependentProduct.terminates_iff

theorem empty_normal : IsNormal (Step out) 0 := by
  rintro _ ⟨x, _, _, eq, _⟩
  exact Multiset.notMem_zero x (eq.symm ▸ Multiset.mem_cons_self ..)

theorem empty_terminates : Terminates (Step out) 0 :=
  Acc.intro _ fun _ e => (empty_normal out _ e).elim

/-- Multiple workers may process arbitrary piles, including empty ones.
Each possible final bag is the sum of one outcome per input pile. -/
theorem combine (piles : List (Multiset Item)) (t : Multiset Item) :
    t ∈ results (Step out) piles.sum ↔
      ∃ answers, List.Forall₂ (fun u v => v ∈ results (Step out) u) piles answers ∧
        t = answers.sum := by
  induction piles generalizing t with
  | nil =>
    constructor
    · rintro ⟨path, _⟩
      rcases path.cases_head with rfl | ⟨_, action, _⟩
      · exact ⟨[], .nil, rfl⟩
      · exact (empty_normal out _ action).elim
    · rintro ⟨_, paired, rfl⟩
      cases paired
      exact ⟨.refl, empty_normal out⟩
  | cons first rest ih =>
    rw [List.sum_cons, outcomes]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨one, others⟩, rfl⟩
      obtain ⟨tail, pairs, eq⟩ := (ih b).mp others
      exact ⟨a :: tail, .cons one pairs, by simp only [merge, List.sum_cons, eq]⟩
    · rintro ⟨all, paired, rfl⟩
      cases paired with
      | @cons _ a _ tail one pairs =>
        exact ⟨(a, tail.sum), ⟨one, (ih _).mpr ⟨_, pairs, rfl⟩⟩, rfl⟩

theorem any_cycle (piles : List (Multiset Item)) :
    Cyclic (Step out) piles.sum ↔ ∃ p ∈ piles, Cyclic (Step out) p := by
  induction piles with
  | nil => simp [IndependentProduct.acyclic (empty_terminates out)]
  | cons _ _ ih => simp [cycles, ih]

theorem all_terminate (piles : List (Multiset Item)) :
    Terminates (Step out) piles.sum ↔ ∀ p ∈ piles, Terminates (Step out) p := by
  induction piles with
  | nil => simp [empty_terminates out]
  | cons _ _ ih => simp [termination, ih]

/-- Distinct chosen occurrences commute. For two equal occurrences
functionality identifies the effects, even with multiple proofs. -/
theorem diamond (determined : ∀ ⦃x a b⦄, out x a → out x b → a = b) :
    IndependentNormalization.OneStepDiamond (Step out) := by
  rintro s t u ⟨x, left, a, rfl, makeA, rfl⟩ ⟨y, right, b, same, makeB, rfl⟩
  by_cases eq : y = x
  · subst y
    rw [Multiset.cons_inj_right] at same
    exact .inl (congrArg₂ (· + ·) same (determined makeA makeB))
  · have member : y ∈ x ::ₘ left := same.symm ▸ Multiset.mem_cons_self ..
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp member).resolve_left eq)
    rw [Multiset.cons_swap, Multiset.cons_inj_right] at same
    subst right
    exact .inr ⟨rest + a + b, ⟨y, rest+a, b, Multiset.cons_add .., makeB, rfl⟩,
      ⟨x, rest+b, a, Multiset.cons_add .., makeA, add_right_comm ..⟩⟩

/-- It suffices to find one terminal outcome per pile, without a prior
termination proof or a search over possible interleavings. -/
theorem independent_results (determined : ∀ ⦃x a b⦄, out x a → out x b → a = b)
    {piles answers : List (Multiset Item)}
    (jobs : List.Forall₂ (fun u v => v ∈ results (Step out) u) piles answers) :
    results (Step out) piles.sum = {answers.sum} ∧ Terminates (Step out) piles.sum :=
  (diamond out determined).results_of_path ((combine out piles _).mpr ⟨answers, jobs, rfl⟩)

/-- A residual action selects its own consumed and produced occurrences.
The guard observes the remaining frame. It can also use its inputs,
outputs and event (for instance, a higher-order substitution). -/
structure Reactions (Item : Type u) (Event : Type v) where
  rule : Event → Multiset Item → Multiset Item → Prop
  guard : Event → Multiset Item → Multiset Item → Multiset Item → Prop

namespace Reactions

variable {Event : Type v} (other : Reactions Item Event)

def fires (s : Multiset Item) (event : Event) (t : Multiset Item) : Prop :=
  ∃ frame take make, other.rule event take make ∧ other.guard event take make frame ∧
    s = frame + take ∧ t = frame + make

def Inert (pile : Multiset Item) : Prop :=
  ∀ x ∈ pile, ∀ products, ¬ out x products

theorem normal_iff {pile : Multiset Item} :
    IsNormal (Step out) pile ↔ Inert out pile := by
  constructor
  · intro stop x inPile products action
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem inPile
    exact stop _ ⟨x, rest, products, rfl, action, rfl⟩
  · rintro inactive _ ⟨x, rest, products, rfl, action, _⟩
    exact inactive x (Multiset.mem_cons_self ..) products action

/-- A residual rule cannot take or create a selected driver. Its guard
can become enabled by the workers, but may never be disabled by them. -/
structure Compatible : Prop where
  consumes : ∀ ⦃e take make⦄, other.rule e take make → Inert out take
  produces : ∀ ⦃e take make⦄, other.rule e take make → Inert out make
  persistent : ∀ ⦃e take make x made rest⦄, other.rule e take make → out x made →
    other.guard e take make (x ::ₘ rest) → other.guard e take make (rest + made)

/-- The boundary conditions imply interchange with every residual action,
including equality of the observed event on the two paths. -/
theorem independent (determined : ∀ ⦃x a b⦄, out x a → out x b → a = b)
    (compatible : Compatible out other) :
    IndependentNormalization.Independent (Step out) other.fires where
  diamond := diamond out determined
  commute := by
    rintro s t u e ⟨x, rest, made, rfl, fired, rfl⟩ ⟨frame, take, make, rule, allowed, eq, rfl⟩
    have mem : x ∈ frame + take := eq ▸ Multiset.mem_cons_self ..
    have present : x ∈ frame := (Multiset.mem_add.mp mem).resolve_right
      (fun taken => compatible.consumes rule x taken made fired)
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem present
    rw [Multiset.cons_add, Multiset.cons_inj_right] at eq
    subst rest
    refine ⟨r + made + make, ⟨r + made, take, make, rule,
      compatible.persistent rule fired allowed, add_right_comm .., rfl⟩, ?_⟩
    exact ⟨x, r + make, made, Multiset.cons_add .., fired, add_right_comm ..⟩
  stable := by
    rintro s t e normal ⟨frame, take, make, rule, _, rfl, rfl⟩
    rw [normal_iff] at normal ⊢
    intro x member
    rcases Multiset.mem_add.mp member with remaining | product
    · exact normal x (Multiset.mem_add.mpr (.inl remaining))
    · exact compatible.produces rule x product

/-- Combine a family of terminal reports and resume unrestricted search
on the residual reactions. Each input pile and each output is a multiset. -/
theorem resume (determined : ∀ ⦃x a b⦄, out x a → out x b → a = b)
    (compatible : Compatible out other)
    {piles answers : List (Multiset Item)}
    (jobs : List.Forall₂ (fun u v => v ∈ results (Step out) u) piles answers) :
    let full := IndependentNormalization.joint (Step out) other.fires
    let rest := IndependentNormalization.residual other.fires
    results full piles.sum = results rest answers.sum ∧
    (Cyclic full piles.sum ↔ Cyclic rest answers.sum) ∧
    (Terminates full piles.sum ↔ Terminates rest answers.sum) :=
  (independent out other determined compatible).observations
    ((combine out piles _).mpr ⟨answers, jobs, rfl⟩)

end Reactions

end MultisetInterleaving
end Mettapedia.Logic.Relation
