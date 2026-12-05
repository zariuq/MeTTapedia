module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Minimal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Contention: conflict, components and maximal matchings

A candidate at a receipt site is one way of firing it: an assignment of datum occurrences to
the receipt's patterns. It consumes occurrences: the receipt's and the data's. Meredith,
*Finding Mind*, Definition 14.15: two candidates **conflict** when they share a datum or a
receipt; a **contention component** is a connected component of the conflict relation; a
**step** of a component is one of its maximal matchings, a maximal set of pairwise
non-conflicting candidates. The terminology is that of event structures (Winskel, "Event
structures", 1987).

## Results

* `conflict uses` is the conflict graph of candidates that consume the occurrences `uses σ`.
  A matching is an independent set of the graph (`SimpleGraph.IsIndepSet`), a step a maximal
  one (`IsMaximalMatching`).
* **A maximal matching is a matching that leaves no candidate unopposed**: every candidate
  outside it conflicts with a candidate inside it (`isMaximalMatching_iff`).
* **Components factor** (Proposition 14.4). For any labelling of candidates by blocks that
  conflicting candidates share, a set of candidates is a maximal matching exactly when its
  restriction to each block is a maximal matching of that block
  (`isMaximalMatching_iff_blocks`), and restriction is a bijection from the maximal matchings
  onto the choices of one maximal matching per block (`maximalMatchingEquiv`). A step chooses
  one matching per component, independently, and all of them fire.
* Connected components are such a labelling (`connectedComponentMk_respects`), and they are
  the finest: every labelling that conflicting candidates share is constant on each connected
  component (`respects_reachable`).
* Weights multiply across blocks (`prod_eq_prod_blocks`).
* **Determinacy is the absence of contention** (`maximalMatching_unique_iff`): a configuration
  has a single maximal matching exactly when no two of its candidates conflict. So a boundary
  decision keeps an interior determinate exactly when what it delivers creates no conflict, and
  in general it does not (`boundary_breaks_determinacy`, Meredith, *Finding Mind*,
  Question 66.1).

## Controls

* Two independent races have two components and `2 · 2 = 4` maximal matchings
  (`twoRaces_maximal_card`), and a maximal matching fires one candidate of each race.
* A labelling that splits one race across two blocks does not respect conflict, and the
  product of the blocks' matchings then contains a set of two conflicting candidates
  (`split_race_not_matching`).
* A receipt with two patterns and two data is one component with `2! = 2` matchings
  (`twoFoldJoin_maximal_card`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open SimpleGraph

variable {Cand Res C : Type*}

/-! ## The conflict graph -/

/-- **The conflict graph**: two distinct candidates conflict when they consume a common
occurrence. -/
def conflict (uses : Cand → Finset Res) : SimpleGraph Cand where
  Adj σ τ := σ ≠ τ ∧ ¬ Disjoint (uses σ) (uses τ)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun d => h.2 d.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem conflict_adj (uses : Cand → Finset Res) (σ τ : Cand) :
    (conflict uses).Adj σ τ ↔ σ ≠ τ ∧ ¬ Disjoint (uses σ) (uses τ) := Iff.rfl

instance [DecidableEq Cand] [DecidableEq Res] (uses : Cand → Finset Res) :
    DecidableRel (conflict uses).Adj := fun σ τ =>
  inferInstanceAs (Decidable (σ ≠ τ ∧ ¬ Disjoint (uses σ) (uses τ)))

/-! ## Maximal matchings -/

variable (G : SimpleGraph Cand)

/-- **A step**: a maximal set of pairwise non-conflicting candidates. -/
def IsMaximalMatching (M : Finset Cand) : Prop :=
  Maximal (fun N : Finset Cand => G.IsIndepSet (N : Set Cand)) M

/-- **A maximal matching of a block** `B`: a maximal set of pairwise non-conflicting
candidates of `B`. -/
def IsMaximalWithin (B M : Finset Cand) : Prop :=
  Maximal (fun N : Finset Cand => N ⊆ B ∧ G.IsIndepSet (N : Set Cand)) M

variable {G}

theorem isIndepSet_coe_iff (M : Finset Cand) :
    G.IsIndepSet (M : Set Cand) ↔ ∀ σ ∈ M, ∀ τ ∈ M, ¬ G.Adj σ τ := by
  constructor
  · intro h σ hσ τ hτ adj
    exact h (Finset.mem_coe.mpr hσ) (Finset.mem_coe.mpr hτ) (G.ne_of_adj adj) adj
  · intro h σ hσ τ hτ _
    exact h σ (Finset.mem_coe.mp hσ) τ (Finset.mem_coe.mp hτ)

/-- **Maximal within a block is independent and dominating within the block.** -/
theorem isMaximalWithin_iff [DecidableEq Cand] (B M : Finset Cand) :
    IsMaximalWithin G B M ↔
      M ⊆ B ∧ (∀ σ ∈ M, ∀ τ ∈ M, ¬ G.Adj σ τ) ∧ ∀ σ ∈ B, σ ∉ M → ∃ τ ∈ M, G.Adj σ τ := by
  unfold IsMaximalWithin
  rw [maximal_iff]
  constructor
  · rintro ⟨⟨sub, indep⟩, max⟩
    refine ⟨sub, (isIndepSet_coe_iff M).mp indep, fun σ hσB hσM => ?_⟩
    by_contra none
    simp only [not_exists, not_and] at none
    have indep' : G.IsIndepSet ((insert σ M : Finset Cand) : Set Cand) := by
      rw [isIndepSet_coe_iff]
      intro x hx y hy adj
      rcases Finset.mem_insert.mp hx with ex | hx' <;>
        rcases Finset.mem_insert.mp hy with ey | hy'
      · subst ex
        subst ey
        exact G.irrefl adj
      · subst ex
        exact none y hy' adj
      · subst ey
        exact none x hx' adj.symm
      · exact (isIndepSet_coe_iff M).mp indep x hx' y hy' adj
    have := max ⟨Finset.insert_subset hσB sub, indep'⟩ (Finset.subset_insert σ M)
    exact hσM (this ▸ Finset.mem_insert_self σ M)
  · rintro ⟨sub, indep, dom⟩
    refine ⟨⟨sub, (isIndepSet_coe_iff M).mpr indep⟩, fun N ⟨subN, indepN⟩ le => ?_⟩
    refine le_antisymm le fun σ hσN => ?_
    by_contra hσM
    obtain ⟨τ, hτM, adj⟩ := dom σ (subN hσN) hσM
    exact (isIndepSet_coe_iff N).mp indepN σ hσN τ (le hτM) adj

/-- **A maximal matching is a matching that leaves no candidate unopposed.** -/
theorem isMaximalMatching_iff [Fintype Cand] [DecidableEq Cand] (M : Finset Cand) :
    IsMaximalMatching G M ↔
      (∀ σ ∈ M, ∀ τ ∈ M, ¬ G.Adj σ τ) ∧ ∀ σ, σ ∉ M → ∃ τ ∈ M, G.Adj σ τ := by
  have whole : IsMaximalMatching G M ↔ IsMaximalWithin G Finset.univ M := by
    unfold IsMaximalMatching IsMaximalWithin
    simp only [Finset.subset_univ, true_and]
  rw [whole, isMaximalWithin_iff]
  simp

instance [Fintype Cand] [DecidableEq Cand] [DecidableRel G.Adj] :
    DecidablePred (IsMaximalMatching G) := fun M =>
  decidable_of_iff _ (isMaximalMatching_iff M).symm

instance [DecidableEq Cand] [DecidableRel G.Adj] (B : Finset Cand) :
    DecidablePred (IsMaximalWithin G B) := fun M =>
  decidable_of_iff _ (isMaximalWithin_iff B M).symm

/-! ## Components factor -/

section Blocks

variable [Fintype Cand] [DecidableEq Cand] [DecidableEq C]

/-- The candidates labelled `j`. -/
def block (comp : Cand → C) (j : C) : Finset Cand := Finset.univ.filter fun σ => comp σ = j

omit [DecidableEq Cand] in
theorem mem_block (comp : Cand → C) (j : C) (σ : Cand) : σ ∈ block comp j ↔ comp σ = j := by
  simp [block]

/-- A labelling **respects conflict** when conflicting candidates carry one label. -/
def Respects (G : SimpleGraph Cand) (comp : Cand → C) : Prop :=
  ∀ σ τ, G.Adj σ τ → comp σ = comp τ

/-- **Components factor** (Proposition 14.4). For a labelling that respects conflict, a set of
candidates is a maximal matching exactly when each of its restrictions to a block is a maximal
matching of the block. -/
theorem isMaximalMatching_iff_blocks {comp : Cand → C} (respects : Respects G comp)
    (M : Finset Cand) :
    IsMaximalMatching G M ↔
      ∀ j, IsMaximalWithin G (block comp j) (M.filter fun σ => comp σ = j) := by
  simp only [isMaximalMatching_iff, isMaximalWithin_iff, Finset.mem_filter, mem_block]
  constructor
  · rintro ⟨indep, dom⟩ j
    refine ⟨fun σ hσ => (mem_block comp j σ).mpr (Finset.mem_filter.mp hσ).2,
      fun σ hσ τ hτ => indep σ hσ.1 τ hτ.1, fun σ hσj hσM => ?_⟩
    have hσM' : σ ∉ M := fun h => hσM ⟨h, hσj⟩
    obtain ⟨τ, hτ, adj⟩ := dom σ hσM'
    exact ⟨τ, ⟨hτ, (respects σ τ adj).symm.trans hσj⟩, adj⟩
  · intro h
    refine ⟨fun σ hσ τ hτ adj => ?_, fun σ hσM => ?_⟩
    · exact (h (comp σ)).2.1 σ ⟨hσ, rfl⟩ τ ⟨hτ, (respects σ τ adj).symm⟩ adj
    · obtain ⟨τ, hτ, adj⟩ := (h (comp σ)).2.2 σ rfl fun h' => hσM h'.1
      exact ⟨τ, hτ.1, adj⟩

omit [DecidableEq Cand] in
theorem filter_subset_block (comp : Cand → C) (M : Finset Cand) (j : C) :
    (M.filter fun σ => comp σ = j) ⊆ block comp j := fun σ hσ =>
  (mem_block comp j σ).mpr (Finset.mem_filter.mp hσ).2

variable [Fintype C]

omit [Fintype Cand] in
theorem biUnion_filter (comp : Cand → C) (M : Finset Cand) :
    (Finset.univ.biUnion fun j => M.filter fun σ => comp σ = j) = M := by
  ext σ
  simp

theorem filter_biUnion {comp : Cand → C} (N : C → Finset Cand)
    (sub : ∀ i, N i ⊆ block comp i) (j : C) :
    ((Finset.univ.biUnion N).filter fun σ => comp σ = j) = N j := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, hj⟩
    have := (mem_block comp i σ).mp (sub i hi)
    rw [← hj, this]
    exact hi
  · intro hσ
    exact ⟨⟨j, hσ⟩, (mem_block comp j σ).mp (sub j hσ)⟩

/-- **A step chooses one matching per component, independently.** Restriction to the blocks is
a bijection from the maximal matchings onto the families of maximal matchings of the blocks. -/
def maximalMatchingEquiv {comp : Cand → C} (respects : Respects G comp) :
    {M // IsMaximalMatching G M} ≃ ∀ j, {N // IsMaximalWithin G (block comp j) N} where
  toFun M j := ⟨M.1.filter fun σ => comp σ = j, (isMaximalMatching_iff_blocks respects M.1).mp M.2 j⟩
  invFun N := ⟨Finset.univ.biUnion fun j => (N j).1, by
    rw [isMaximalMatching_iff_blocks respects]
    intro j
    rw [filter_biUnion (fun j => (N j).1) (fun j => (N j).2.1.1)]
    exact (N j).2⟩
  left_inv M := Subtype.ext (biUnion_filter comp M.1)
  right_inv N := funext fun j => Subtype.ext
    (filter_biUnion (fun j => (N j).1) (fun j => (N j).2.1.1) j)

omit [Fintype Cand] [DecidableEq Cand] in
/-- **Weights multiply across blocks.** -/
theorem prod_eq_prod_blocks {K : Type*} [CommMonoid K] (comp : Cand → C) (ψ : Cand → K)
    (M : Finset Cand) : ∏ σ ∈ M, ψ σ = ∏ j, ∏ σ ∈ M.filter (fun σ => comp σ = j), ψ σ :=
  (Finset.prod_fiberwise M comp ψ).symm

end Blocks

/-! ## Connected components are the finest blocks -/

/-- Connected components respect conflict. -/
theorem connectedComponentMk_respects (G : SimpleGraph Cand) :
    Respects G G.connectedComponentMk := fun _ _ adj =>
  ConnectedComponent.eq.mpr adj.reachable

/-- **Connected components are the finest blocks**: a labelling that respects conflict is
constant along reachability. -/
theorem respects_reachable {comp : Cand → C} (respects : Respects G comp) {σ τ : Cand}
    (h : G.Reachable σ τ) : comp σ = comp τ := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => rfl
  | cons adj _ ih => exact (respects _ _ adj).trans ih

/-! ## Determinacy -/

/-- **Every matching extends to a maximal matching.** -/
theorem exists_maximalMatching_ge [Fintype Cand] {N : Finset Cand}
    (h : G.IsIndepSet (N : Set Cand)) : ∃ M, N ⊆ M ∧ IsMaximalMatching G M :=
  (Set.toFinite {N : Finset Cand | G.IsIndepSet (N : Set Cand)}).exists_le_maximal (a := N) h

/-- **A configuration is determinate exactly when nothing contends**: it has a single maximal
matching if and only if no two of its candidates conflict. -/
theorem maximalMatching_unique_iff [Fintype Cand] [DecidableEq Cand] :
    (∃! M, IsMaximalMatching G M) ↔ ∀ σ τ, ¬ G.Adj σ τ := by
  constructor
  · rintro ⟨M, hM, unique⟩ σ τ adj
    have single : ∀ x : Cand, G.IsIndepSet (({x} : Finset Cand) : Set Cand) := fun x => by
      rw [isIndepSet_coe_iff]
      intro a ha b hb
      rw [Finset.mem_singleton] at ha hb
      subst ha hb
      exact G.irrefl
    obtain ⟨M₁, h₁, max₁⟩ := exists_maximalMatching_ge (single σ)
    obtain ⟨M₂, h₂, max₂⟩ := exists_maximalMatching_ge (single τ)
    have e₁ := unique M₁ max₁
    have e₂ := unique M₂ max₂
    have hσ : σ ∈ M := e₁ ▸ h₁ (Finset.mem_singleton_self σ)
    have hτ : τ ∈ M := e₂ ▸ h₂ (Finset.mem_singleton_self τ)
    exact ((isMaximalMatching_iff M).mp hM).1 σ hσ τ hτ adj
  · intro none
    refine ⟨Finset.univ, (isMaximalMatching_iff _).mpr ⟨fun σ _ τ _ => none σ τ,
      fun σ hσ => absurd (Finset.mem_univ σ) hσ⟩, fun M hM => ?_⟩
    refine Finset.eq_univ_of_forall fun σ => ?_
    by_contra hσ
    obtain ⟨τ, _, adj⟩ := ((isMaximalMatching_iff M).mp hM).2 σ hσ
    exact none σ τ adj

/-! ## Controls -/

section Controls

/-- Two independent races: candidates `0, 1` race for the receipt `0` (data `2`, `3`);
candidates `2, 3` race for the receipt `1` (data `4`, `5`). -/
def twoRacesUses : Fin 4 → Finset (Fin 6)
  | 0 => {0, 2}
  | 1 => {0, 3}
  | 2 => {1, 4}
  | 3 => {1, 5}

/-- The race of a candidate. -/
def twoRacesComp : Fin 4 → Fin 2 := fun σ => if σ.val < 2 then 0 else 1

theorem twoRaces_respects : Respects (conflict twoRacesUses) twoRacesComp := by
  unfold Respects
  decide

/-- The maximal matchings of two independent races, decidably. -/
theorem twoRaces_maximal (M : Finset (Fin 4)) :
    IsMaximalMatching (conflict twoRacesUses) M ↔ M ∈ ({{0, 2}, {0, 3}, {1, 2}, {1, 3}} :
      Finset (Finset (Fin 4))) := by
  rw [isMaximalMatching_iff]
  simp only [conflict_adj]
  revert M
  decide

/-- **Two independent races have `2 · 2` maximal matchings.** -/
theorem twoRaces_maximal_card :
    (Finset.univ.filter fun M : Finset (Fin 4) => IsMaximalMatching (conflict twoRacesUses) M).card
      = 4 := by
  have : (Finset.univ.filter fun M : Finset (Fin 4) => IsMaximalMatching (conflict twoRacesUses) M)
      = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoRaces_maximal]
  rw [this]
  decide

/-- A labelling that splits the first race across two blocks. -/
def splitComp : Fin 4 → Fin 2 := fun σ => if σ = 0 then 0 else 1

/-- **Negative control**: the split labelling does not respect conflict, and the union of a
maximal matching of each of its blocks contains two conflicting candidates. -/
theorem split_race_not_matching :
    ¬ Respects (conflict twoRacesUses) splitComp ∧
      IsMaximalWithin (conflict twoRacesUses) (block splitComp 0) {0} ∧
      IsMaximalWithin (conflict twoRacesUses) (block splitComp 1) {1, 2} ∧
      (conflict twoRacesUses).Adj 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Respects
    decide
  · rw [isMaximalWithin_iff]
    simp only [conflict_adj, block, splitComp]
    decide
  · rw [isMaximalWithin_iff]
    simp only [conflict_adj, block, splitComp]
    decide
  · rw [conflict_adj]
    decide

/-- A receipt `0` with two patterns on one channel holding the data `1`, `2`: its two
candidates are the two bijections from patterns to data, and both consume everything. -/
def twoFoldJoinUses : Fin 2 → Finset (Fin 3) := fun _ => {0, 1, 2}

/-- **A receipt with two patterns and two data is one component with `2!` matchings**, each a
single candidate. -/
theorem twoFoldJoin_maximal_card :
    (Finset.univ.filter fun M : Finset (Fin 2) =>
      IsMaximalMatching (conflict twoFoldJoinUses) M) = {{0}, {1}} := by
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMaximalMatching_iff, conflict_adj]
  revert M
  decide

/-- An interior: a receipt (occurrence `0`) and one datum on its channel (occurrence `1`). -/
def interiorUses : Fin 1 → Finset (Fin 3) := fun _ => {0, 1}

/-- The interior after a boundary firing delivered a second datum (occurrence `2`) onto the
receipt's channel: the receipt now has two candidates. -/
def deliveredUses : Fin 2 → Finset (Fin 3) := fun σ => {0, σ.succ}

/-- **Determinacy is not stable under boundary interaction** (Question 66.1): the interior is
determinate, and after the boundary delivers a datum onto its receipt's channel it races. -/
theorem boundary_breaks_determinacy :
    (∃! M, IsMaximalMatching (conflict interiorUses) M) ∧
      ¬ ∃! M, IsMaximalMatching (conflict deliveredUses) M := by
  rw [maximalMatching_unique_iff, maximalMatching_unique_iff]
  simp only [conflict_adj, interiorUses, deliveredUses]
  decide

end Controls

end Mettapedia.GSLT.Amplitude
