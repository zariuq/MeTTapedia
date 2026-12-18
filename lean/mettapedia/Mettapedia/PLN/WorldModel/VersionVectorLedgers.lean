module

public import Mettapedia.PLN.WorldModel.EvidenceContracts

/-!
# Ledgers whose sources number their observations in order: version vectors

When every source numbers its observations `0, 1, 2, …` in order (each
observation is a dot: a source with a counter), a ledger holds an initial
segment of each source's numbers.  Such a ledger is determined by its version
vector, the number of observations recorded from each source
(`prefixLedger_injective`): the causal history compresses to a version vector
(Parker et al., IEEE TSE 1983; Almeida, Shoker and Baquero, JPDC 2018).

* **A source needs only its own count to name a fresh observation**, and
  recording it keeps the ledger's shape (`next_not_mem`, `insert_next`).
* **Such ledgers are nested source by source** (`nested_bySource`).  That is
  the hypothesis of `EvidenceContracts.ledgerEvidence_union_eq_sourceMerge`, so
  merging by the source-keyed maximum is exact (`revision_by_sourceMerge`).
  The union is the ledger of the pointwise maximum (`prefixLedger_sup`), the
  join of a state-based grow-only counter, and additive revision counts the
  pointwise minimum twice (`additive_revision_counts_inf_twice`).
* **One source**: the number of recorded observations determines the ledger
  (`single_source`).
* **Counterexample: totals do not merge** once there are two sources
  (`Controls.totals_do_not_merge`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.WorldModel.VersionVectorLedgers

open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts

universe u v

variable {S : Type u} [Fintype S] [DecidableEq S]

/-- The ledger holding the first `counts s` names of each source `s`. -/
def prefixLedger (counts : S → ℕ) : Finset (S × ℕ) :=
  Finset.univ.biUnion fun s => (Finset.range (counts s)).image (Prod.mk s)

@[simp] theorem mem_prefixLedger (counts : S → ℕ) (x : S × ℕ) :
    x ∈ prefixLedger counts ↔ x.2 < counts x.1 := by
  simp only [prefixLedger, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨s, i, lt, rfl⟩
    exact lt
  · intro lt
    exact ⟨x.1, x.2, lt, rfl⟩

/-- **The version vector determines the ledger.** -/
theorem prefixLedger_injective : Function.Injective (prefixLedger (S := S)) := by
  intro first second same
  funext s
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · have member : (s, first s) ∈ prefixLedger second := (mem_prefixLedger _ _).2 lt
    rw [← same, mem_prefixLedger] at member
    exact Nat.lt_irrefl _ member
  · have member : (s, second s) ∈ prefixLedger first := (mem_prefixLedger _ _).2 gt
    rw [same, mem_prefixLedger] at member
    exact Nat.lt_irrefl _ member

/-- A source's next name is fresh. -/
theorem next_not_mem (counts : S → ℕ) (s : S) : (s, counts s) ∉ prefixLedger counts := by
  simp

/-- **Recording a source's next name keeps the ledger an initial segment of
each source.** -/
theorem insert_next (counts : S → ℕ) (s : S) :
    insert (s, counts s) (prefixLedger counts) =
      prefixLedger (Function.update counts s (counts s + 1)) := by
  ext ⟨t, i⟩
  rw [Finset.mem_insert, mem_prefixLedger, mem_prefixLedger]
  by_cases same : t = s
  · subst same
    simp only [Function.update_self, Prod.mk.injEq, true_and]
    omega
  · have other : (t, i) ≠ (s, counts s) := fun equal => same (congrArg Prod.fst equal)
    simp only [other, false_or, Function.update_of_ne same]

theorem prefixLedger_sup (first second : S → ℕ) :
    prefixLedger first ∪ prefixLedger second = prefixLedger (first ⊔ second) := by
  ext x
  simp

theorem prefixLedger_inf (first second : S → ℕ) :
    prefixLedger first ∩ prefixLedger second = prefixLedger (first ⊓ second) := by
  ext x
  simp

theorem card_prefixLedger (counts : S → ℕ) : (prefixLedger counts).card = ∑ s, counts s := by
  rw [prefixLedger, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_image_of_injective _ fun i j equal => (Prod.mk.inj equal).2, Finset.card_range]
  · intro s _ t _ different
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro x first second
    simp only [Finset.mem_image] at first second
    obtain ⟨i, _, rfl⟩ := first
    obtain ⟨j, _, equal⟩ := second
    exact different (congrArg Prod.fst equal).symm

/-- **Such ledgers are nested source by source.** -/
theorem nested_bySource (first second : S → ℕ) (s : S) :
    bySource Prod.fst (prefixLedger first) s ⊆ bySource Prod.fst (prefixLedger second) s ∨
      bySource Prod.fst (prefixLedger second) s ⊆ bySource Prod.fst (prefixLedger first) s := by
  rcases le_total (first s) (second s) with le | le
  · left
    intro x member
    simp only [bySource, Finset.mem_filter, mem_prefixLedger] at member ⊢
    obtain ⟨lt, rfl⟩ := member
    exact ⟨lt_of_lt_of_le lt le, rfl⟩
  · right
    intro x member
    simp only [bySource, Finset.mem_filter, mem_prefixLedger] at member ⊢
    obtain ⟨lt, rfl⟩ := member
    exact ⟨lt_of_lt_of_le lt le, rfl⟩

/-- **Merging by the source-keyed maximum is exact.** -/
theorem revision_by_sourceMerge {W : Type v} (world : S × ℕ → W) (φ : W → Bool)
    (first second : S → ℕ) :
    ledgerEvidence world φ (prefixLedger first ∪ prefixLedger second) =
      sourceReadout (sourceMerge
        (fun s => ledgerEvidence world φ (bySource Prod.fst (prefixLedger first) s))
        (fun s => ledgerEvidence world φ (bySource Prod.fst (prefixLedger second) s))) :=
  ledgerEvidence_union_eq_sourceMerge world φ Prod.fst _ _ (nested_bySource first second)

/-- Additive revision counts the pointwise minimum twice. -/
theorem additive_revision_counts_inf_twice {W : Type v} (world : S × ℕ → W) (φ : W → Bool)
    (first second : S → ℕ) :
    ledgerEvidence world φ (prefixLedger first) + ledgerEvidence world φ (prefixLedger second) =
      ledgerEvidence world φ (prefixLedger (first ⊔ second)) +
        ledgerEvidence world φ (prefixLedger (first ⊓ second)) := by
  rw [revision_counts_overlap_twice, prefixLedger_sup, prefixLedger_inf]

/-- **One source**: the number of recorded observations determines the ledger. -/
theorem single_source (first second : Unit → ℕ)
    (same : (prefixLedger first).card = (prefixLedger second).card) :
    prefixLedger first = prefixLedger second := by
  rw [card_prefixLedger, card_prefixLedger] at same
  congr 1
  funext source
  cases source
  simpa using same

namespace Controls

/-- One observation from the source `s` and none from the other. -/
def one (s : Bool) : Bool → ℕ := fun t => if t = s then 1 else 0

/-- **Totals do not merge**: one observation from each of two sources, or the
same observation twice, have the same totals and different unions. -/
theorem totals_do_not_merge :
    ¬ ∃ merge : ℕ → ℕ → ℕ, ∀ first second : Bool → ℕ,
      (prefixLedger first ∪ prefixLedger second).card = merge (∑ s, first s) (∑ s, second s) := by
  rintro ⟨merge, exact⟩
  have different := exact (one true) (one false)
  have same := exact (one true) (one true)
  have two : (prefixLedger (one true) ∪ prefixLedger (one false)).card = 2 := by
    rw [prefixLedger_sup, card_prefixLedger]
    decide
  have once : (prefixLedger (one true) ∪ prefixLedger (one true)).card = 1 := by
    rw [prefixLedger_sup, card_prefixLedger]
    decide
  have totalTrue : ∑ s, one true s = 1 := by decide
  have totalFalse : ∑ s, one false s = 1 := by decide
  rw [two, totalTrue, totalFalse] at different
  rw [once, totalTrue] at same
  omega

end Controls

end Mettapedia.PLN.WorldModel.VersionVectorLedgers
