module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Index.Requirements
public import Mettapedia.TypeTheory.SimpleDependentCapabilitySelection
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.FreshnessProvision

/-!
# Joint satisfiability: requirements must hold of one language definition

A candidate language belongs to the Atlas only if one language definition
satisfies every shared requirement together: the combined specification must
be consistent, i.e. jointly satisfiable (Sannella and Tarlecki, *Foundations of
Algebraic Specification*, 2012).  Requirements met separately by different
candidates do not combine; in product-line terms this is the difference between
product-based and feature-based analysis (Thüm et al., ACM Computing Surveys
2014), and a requirement pair that is satisfiable separately but not jointly is a
feature interaction.  The requirements bookkeeping used here is
`PrimeCandidates.Index.Requirements`.

* **Separate satisfaction is weaker than joint satisfaction**
  (`separately_of_jointly`, `Controls.separate_not_joint`).
* **A feature interaction among the ledger examples.**  Consider three
  requirements on a memory (an abstraction function) of evidence ledgers:
  - (a) it is no finer than the counts;
  - (b) fresh insertion descends along it;
  - (c) merging two ledgers is exact in it.

  The counts satisfy (a) and (b), and the ledger itself satisfies (c)
  (`ledger_separately_satisfied`), but no memory satisfies all three
  (`ledger_not_jointly_satisfiable`).  When every source numbers its
  observations in order, one count per source (a version vector) determines
  the ledger (`PLN.WorldModel.VersionVectorLedgers`): the exact memory becomes
  small, but only on that restricted class of states.
* **A simply typed fragment cannot host a state-dependent response type.**  The
  responses of fresh insertion vary with the ledger (two fresh identities at
  the empty ledger, one at `{0}`), so no constant family represents them and
  the dependent typing is the least sufficient choice
  (`freshResponses_need_dependent`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointSatisfiability

open Mettapedia.Languages.MeTTa.PrimeCandidates.Requirements
open Mettapedia.TypeTheory.SimpleDependentCapabilitySelection
open Mettapedia.TypeTheory.SetFamilyChangeOfBaseAdjunction
open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.Scope.InteractionStructures
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.FreshnessProvision

universe u v

/-! ## Separate and joint satisfaction -/

section Satisfaction

variable {Candidate : Type u} {Requirement : Type v}

/-- **Separate satisfaction**: each required property holds of some candidate,
possibly a different one for each. -/
def SeparatelySatisfied (spec : Specification Candidate Requirement) : Prop :=
  ∀ requirement ∈ spec.required, ∃ candidate, spec.holds requirement candidate

theorem separately_of_jointly (spec : Specification Candidate Requirement) {candidate : Candidate}
    (satisfies : spec.Satisfies candidate) : SeparatelySatisfied spec :=
  fun requirement member => ⟨candidate, satisfies requirement member⟩

end Satisfaction

namespace Controls

/-- Two requirements, each met by a different candidate. -/
def disjoint : Specification Bool Bool where
  holds requirement candidate := candidate = requirement
  required := [true, false]

/-- **Separate satisfaction does not give joint satisfaction.** -/
theorem separate_not_joint : SeparatelySatisfied disjoint ∧ ¬ ∃ candidate, disjoint.Satisfies candidate := by
  refine ⟨fun requirement _ => ⟨requirement, rfl⟩, ?_⟩
  rintro ⟨candidate, satisfies⟩
  have first : candidate = true := satisfies true (by simp [disjoint])
  have second : candidate = false := satisfies false (by simp [disjoint])
  exact absurd (first.symm.trans second) (by decide)

end Controls

/-! ## A feature interaction among the ledger examples -/

/-- A memory of the ledgers: an abstraction function into some type. -/
structure Memory where
  Carrier : Type
  view : Finset (Fin 2) → Carrier

inductive LedgerRequirement where
  /-- The memory is no finer than the counts. -/
  | fromCounts
  /-- Fresh insertions act through the memory. -/
  | insertsThrough
  /-- Two ledgers merge exactly in the memory. -/
  | mergesExactly
  deriving DecidableEq, Repr

def ledgerSpec : Specification Memory LedgerRequirement where
  holds
    | .fromCounts, memory => Factors counts memory.view
    | .insertsThrough, memory => Nonempty (Descends memory.view environmentFresh)
    | .mergesExactly, memory =>
        SquareCloses (fun pair : Finset (Fin 2) × Finset (Fin 2) => (memory.view pair.1, memory.view pair.2))
          memory.view (fun pair => pair.1 ∪ pair.2)
  required := [.fromCounts, .insertsThrough, .mergesExactly]

/-- The counts. -/
def countMemory : Memory := ⟨Evidence ℕ, counts⟩

/-- The ledger itself. -/
def ledgerMemory : Memory := ⟨Finset (Fin 2), id⟩

/-- Each requirement is met by the counts or by the ledger itself. -/
theorem ledger_separately_satisfied : SeparatelySatisfied ledgerSpec := by
  intro requirement _
  cases requirement with
  | fromCounts => exact ⟨countMemory, show Factors counts counts from ⟨id, fun _ => rfl⟩⟩
  | insertsThrough => exact ⟨countMemory, environmentFresh_descends_counts⟩
  | mergesExactly =>
      exact ⟨ledgerMemory, show SquareCloses (fun pair : Finset (Fin 2) × Finset (Fin 2) => (pair.1, pair.2))
        id (fun pair => pair.1 ∪ pair.2) from ⟨fun views => views.1 ∪ views.2, fun _ => rfl⟩⟩

/-- **No memory meets all three**: from the counts, `{0}` and `{1}` look the
same, so an exact merge makes `{0, 1}` look like `{0}`; but an insertion is
available at `{0}` and not at `{0, 1}`. -/
theorem ledger_not_jointly_satisfiable : ¬ ∃ memory, ledgerSpec.Satisfies memory := by
  rintro ⟨memory, satisfies⟩
  have fromCounts : Factors counts memory.view := satisfies .fromCounts (by simp [ledgerSpec])
  have inserts : Nonempty (Descends memory.view environmentFresh) :=
    satisfies .insertsThrough (by simp [ledgerSpec])
  have merges : SquareCloses
      (fun pair : Finset (Fin 2) × Finset (Fin 2) => (memory.view pair.1, memory.view pair.2))
      memory.view (fun pair => pair.1 ∪ pair.2) := satisfies .mergesExactly (by simp [ledgerSpec])
  obtain ⟨recover, recovers⟩ := fromCounts
  have same : memory.view {0} = memory.view {1} := by
    rw [← recovers, ← recovers, counts_singleton, counts_singleton]
  obtain ⟨merge, merged⟩ := merges
  have full : memory.view {0, 1} = memory.view {0} := by
    have both := merged ({0}, {1})
    have twice := merged ({0}, {0})
    simp only at both twice
    rw [← same] at both
    rw [both] at twice
    have union : ({0} ∪ {1} : Finset (Fin 2)) = {0, 1} := by decide
    have idem : ({0} ∪ {0} : Finset (Fin 2)) = {0} := by decide
    rw [union, idem] at twice
    exact twice
  obtain ⟨descends⟩ := inserts
  have available : descends.quotient.Action (memory.view {0}) :=
    (descends.actions {0}).symm (PLift.up (by decide : ({0} : Finset (Fin 2)).card < 2))
  rw [← full] at available
  exact absurd (PLift.down (descends.actions {0, 1} available)) (by decide)

/-! ## A simply typed fragment cannot host a state-dependent response type -/

/-- The responses of the fresh-insertion interface, indexed by the ledgers
with room. -/
def freshResponses : FamilyOver (Σ ledger : Finset (Fin 2), environmentFresh.Action ledger) :=
  ⟨fun request => environmentFresh.Response request.1 request.2⟩

/-- An isomorphism from a constant family makes every fibre equivalent to its
value type. -/
def fibreEquivOfIso {Index Value : Type u} {family : FamilyOver Index}
    (isomorphism : (constantFamilyOver Index).obj Value ≅ family) (index : Index) :
    Value ≃ family.fibre index where
  toFun := isomorphism.hom.app index
  invFun := isomorphism.inv.app index
  left_inv value := by
    have equality :=
      congrArg (fun morphism => FamilyOver.Hom.app morphism index value) isomorphism.hom_inv_id
    simpa only [constantFamilyOver, FamilyOver.comp_app, FamilyOver.id_app] using equality
  right_inv value := by
    have equality :=
      congrArg (fun morphism => FamilyOver.Hom.app morphism index value) isomorphism.inv_hom_id
    simpa only [FamilyOver.comp_app, FamilyOver.id_app] using equality

/-- **The fresh-insertion responses need dependent typing.** -/
theorem freshResponses_need_dependent : IsLeastSufficient freshResponses .dependent := by
  refine ⟨dependent_sufficient freshResponses, fun alternative sufficient => ?_⟩
  cases alternative with
  | simple =>
      obtain ⟨Value, ⟨isomorphism⟩⟩ := sufficient
      have atEmpty := fibreEquivOfIso isomorphism ⟨∅, PLift.up (by decide)⟩
      have atZero := fibreEquivOfIso isomorphism ⟨{0}, PLift.up (by decide)⟩
      have cards : Fintype.card {i : Fin 2 // i ∉ (∅ : Finset (Fin 2))} =
          Fintype.card {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} :=
        Fintype.card_congr (atEmpty.symm.trans atZero)
      exact absurd cards (by decide)
  | dependent => exact le_rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointSatisfiability
