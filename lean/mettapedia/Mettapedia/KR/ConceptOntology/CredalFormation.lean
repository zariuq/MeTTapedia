module

public import Mettapedia.KR.ConceptOntology.Formation
public import Mettapedia.ProbabilityTheory.ImpreciseProbability.ProjectiveCredal

/-!
# Credal Concept-Family Formation

This module lifts exact finite concept formation to a first imprecise interface by
allowing uncertainty over which admissible evidence gate is active.

The intended semantics is deliberately conservative:

- a concept is in the lower family if it is formed under every admissible gate
- a concept is in the upper family if it is formed under at least one gate
- the accompanying credal envelope lives over the finite gate index space
  itself, with Dirac precise completions standing for "this gate was the active
  one"

This keeps uncertainty native to the formation process rather than bolting
credal coordinates onto already-precise formed concepts after the fact.
-/

@[expose] public section

namespace Mettapedia.KR.ConceptOntology

open Mettapedia.KR.ConceptGeometry.AbstractInheritance
open Mettapedia.ProbabilityTheory.ImpreciseProbability
open Mettapedia.ProbabilityTheory.ImpreciseProbability.ProjectiveCredal
attribute [local instance] Classical.propDecidable

universe u v w z

/-- A lower/upper concept family over the same dual-concept carrier. -/
structure CredalConceptFamily (Obj : Type u) (Attr : Type v) where
  lower : Set (DualConcept Obj Attr)
  upper : Set (DualConcept Obj Attr)

section GateFamilies

variable {Obj : Type u} {Attr : Type v} {Q : Type w} {Gate : Type z}
variable [Preorder Q]
variable [Fintype Gate] [Nonempty Gate]
variable [Fintype Obj] [Fintype Attr]

/-- Concepts formed under at least one admissible evidence gate. -/
def upperConceptFamily
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    Set (DualConcept Obj Attr) :=
  { A | ∃ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M }

/-- Concepts formed under every admissible evidence gate. -/
def lowerConceptFamily
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    Set (DualConcept Obj Attr) :=
  { A | ∀ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M }

/-- Bundle the lower and upper credal formation fronts into one public
interface. -/
def credalConceptFamily
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    CredalConceptFamily Obj Attr where
  lower := lowerConceptFamily Γ M
  upper := upperConceptFamily Γ M

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_lowerConceptFamily_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ lowerConceptFamily Γ M ↔
      ∀ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M :=
  Iff.rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_upperConceptFamily_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ upperConceptFamily Γ M ↔
      ∃ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M :=
  Iff.rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_credalConceptFamily_lower_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ (credalConceptFamily Γ M).lower ↔
      ∀ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M :=
  Iff.rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_credalConceptFamily_upper_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ (credalConceptFamily Γ M).upper ↔
      ∃ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M :=
  Iff.rfl

omit [Fintype Gate] in
theorem lowerConceptFamily_subset_upperConceptFamily
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    lowerConceptFamily Γ M ⊆ upperConceptFamily Γ M := by
  intro A hA
  obtain ⟨g⟩ := ‹Nonempty Gate›
  exact ⟨g, hA g⟩

omit [Fintype Gate] in
theorem credalConceptFamily_lower_subset_upper
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    (credalConceptFamily Γ M).lower ⊆ (credalConceptFamily Γ M).upper :=
  lowerConceptFamily_subset_upperConceptFamily Γ M

omit [Fintype Gate] [Nonempty Gate] in
theorem not_mem_lowerConceptFamily_of_not_mem_at
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) (g : Gate) :
    A ∉ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M →
      A ∉ lowerConceptFamily Γ M := by
  intro hNot hLower
  exact hNot (hLower g)

omit [Fintype Gate] [Nonempty Gate] in
theorem not_mem_upperConceptFamily_of_forall_not_mem
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (∀ g : Gate, A ∉ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M) →
      A ∉ upperConceptFamily Γ M := by
  intro hAll hUpper
  rcases hUpper with ⟨g, hg⟩
  exact hAll g hg

/-- The finite upper carrier of credally formed concepts. -/
noncomputable def upperConceptFamilyFinset
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    Finset (DualConcept Obj Attr) := by
  classical
  exact Finset.univ.filter fun A => A ∈ upperConceptFamily Γ M

/-- The finite lower carrier of credally robust concepts. -/
noncomputable def lowerConceptFamilyFinset
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    Finset (DualConcept Obj Attr) := by
  classical
  exact Finset.univ.filter fun A => A ∈ lowerConceptFamily Γ M

/-- Concepts that remain formed under every admissible gate. -/
abbrev LowerFormedConcept
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :=
  { A : DualConcept Obj Attr // A ∈ lowerConceptFamily Γ M }

/-- Concepts that are formed under at least one admissible gate. -/
abbrev UpperFormedConcept
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :=
  { A : DualConcept Obj Attr // A ∈ upperConceptFamily Γ M }

omit [Nonempty Gate] in
@[simp] theorem mem_upperConceptFamilyFinset_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ upperConceptFamilyFinset Γ M ↔
      A ∈ upperConceptFamily Γ M := by
  classical
  simp [upperConceptFamilyFinset]

omit [Nonempty Gate] in
@[simp] theorem mem_lowerConceptFamilyFinset_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ lowerConceptFamilyFinset Γ M ↔
      A ∈ lowerConceptFamily Γ M := by
  classical
  simp [lowerConceptFamilyFinset]

/-- Interpretation of robust credally formed concepts by forgetting the
robust-membership proof. -/
noncomputable def lowerFormedConceptInterpretation
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    Mettapedia.KR.ConceptGeometry.AbstractInheritance.Interpretation (LowerFormedConcept Γ M) Obj Attr where
  meaning := fun A => A.1

/-- Interpretation of permissively credally formed concepts by forgetting the
upper-membership proof. -/
noncomputable def upperFormedConceptInterpretation
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    Mettapedia.KR.ConceptGeometry.AbstractInheritance.Interpretation (UpperFormedConcept Γ M) Obj Attr where
  meaning := fun A => A.1

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem lowerFormedConceptInterpretation_meaning
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : LowerFormedConcept Γ M) :
    (lowerFormedConceptInterpretation Γ M).meaning A = A.1 := rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem upperFormedConceptInterpretation_meaning
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : UpperFormedConcept Γ M) :
    (upperFormedConceptInterpretation Γ M).meaning A = A.1 := rfl

/-- A robustly formed concept can be viewed as an exact formed concept under
any admissible gate. -/
def lowerFormedConceptAt
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (g : Gate) :
    LowerFormedConcept Γ M → Mettapedia.KR.ConceptGeometry.AbstractInheritance.FormedConcept (Γ g) M :=
  fun A => ⟨A.1, A.2 g⟩

/-- An upper formed concept carries some exact gate witness. -/
noncomputable def upperFormedConceptWitness
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    UpperFormedConcept Γ M →
      Σ g : Gate, Mettapedia.KR.ConceptGeometry.AbstractInheritance.FormedConcept (Γ g) M := by
  classical
  intro A
  refine ⟨Classical.choose A.2, ?_⟩
  exact ⟨A.1, Classical.choose_spec A.2⟩

/-- A robustly formed concept can always be viewed as a permissively formed
concept with the same underlying dual concept. -/
def lowerToUpperFormedConcept
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q) :
    LowerFormedConcept Γ M → UpperFormedConcept Γ M :=
  fun A => ⟨A.1, lowerConceptFamily_subset_upperConceptFamily Γ M A.2⟩

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem lowerFormedConceptAt_val
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (g : Gate) (A : LowerFormedConcept Γ M) :
    (lowerFormedConceptAt Γ M g A).1 = A.1 := rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem upperFormedConceptWitness_val
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : UpperFormedConcept Γ M) :
    (upperFormedConceptWitness Γ M A).2.1 = A.1 := by
  classical
  simp [upperFormedConceptWitness]

omit [Fintype Gate] in
@[simp] theorem lowerToUpperFormedConcept_val
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : LowerFormedConcept Γ M) :
    (lowerToUpperFormedConcept Γ M A).1 = A.1 := rfl

section CrispRecovery

@[simp] theorem mem_upperConceptFamily_singleton_iff
    (G : EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ upperConceptFamily (Gate := PUnit) (fun _ => G) M ↔
      A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily G M := by
  simp

@[simp] theorem mem_lowerConceptFamily_singleton_iff
    (G : EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    A ∈ lowerConceptFamily (Gate := PUnit) (fun _ => G) M ↔
      A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily G M := by
  simp

theorem upperConceptFamilyFinset_singleton_eq
    (G : EvidenceGate Q) (M : Obj → Attr → Q) :
    upperConceptFamilyFinset (Gate := PUnit) (fun _ => G) M =
      Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily G M := by
  classical
  ext A
  simp

theorem lowerConceptFamilyFinset_singleton_eq
    (G : EvidenceGate Q) (M : Obj → Attr → Q) :
    lowerConceptFamilyFinset (Gate := PUnit) (fun _ => G) M =
      Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily G M := by
  classical
  ext A
  simp

/-- Singleton gate uncertainty collapses the robust credal carrier back to the
exact formed-concept carrier. -/
noncomputable def lowerFormedConceptSingletonEquiv
    (G : EvidenceGate Q) (M : Obj → Attr → Q) :
    LowerFormedConcept (Gate := PUnit) (fun _ => G) M ≃
      Mettapedia.KR.ConceptGeometry.AbstractInheritance.FormedConcept G M where
  toFun A :=
    ⟨A.1, (mem_lowerConceptFamily_singleton_iff (G := G) (M := M) A.1).mp A.2⟩
  invFun A :=
    ⟨A.1, (mem_lowerConceptFamily_singleton_iff (G := G) (M := M) A.1).mpr A.2⟩
  left_inv A := by
    cases A
    rfl
  right_inv A := by
    cases A
    rfl

/-- Singleton gate uncertainty collapses the permissive credal carrier back to
the exact formed-concept carrier. -/
noncomputable def upperFormedConceptSingletonEquiv
    (G : EvidenceGate Q) (M : Obj → Attr → Q) :
    UpperFormedConcept (Gate := PUnit) (fun _ => G) M ≃
      Mettapedia.KR.ConceptGeometry.AbstractInheritance.FormedConcept G M where
  toFun A :=
    ⟨A.1, (mem_upperConceptFamily_singleton_iff (G := G) (M := M) A.1).mp A.2⟩
  invFun A :=
    ⟨A.1, (mem_upperConceptFamily_singleton_iff (G := G) (M := M) A.1).mpr A.2⟩
  left_inv A := by
    cases A
    rfl
  right_inv A := by
    cases A
    rfl

@[simp] theorem lowerFormedConceptSingletonEquiv_val
    (G : EvidenceGate Q) (M : Obj → Attr → Q)
    (A : LowerFormedConcept (Gate := PUnit) (fun _ => G) M) :
    (lowerFormedConceptSingletonEquiv G M A).1 = A.1 := rfl

@[simp] theorem upperFormedConceptSingletonEquiv_val
    (G : EvidenceGate Q) (M : Obj → Attr → Q)
    (A : UpperFormedConcept (Gate := PUnit) (fun _ => G) M) :
    (upperFormedConceptSingletonEquiv G M A).1 = A.1 := rfl

end CrispRecovery

/-- The full credal set generated by all Dirac precise previsions on the finite
gate index space. -/
noncomputable def gateCredalSet : CredalPrevisionSet Gate :=
  Set.range PrecisePrevision.dirac

omit [Fintype Gate] in
theorem gateCredalSet_nonempty :
    (gateCredalSet (Gate := Gate)).Nonempty := by
  obtain ⟨g⟩ := ‹Nonempty Gate›
  exact ⟨PrecisePrevision.dirac g, ⟨g, rfl⟩⟩

/-- Query gamble: does the candidate dual concept remain formed under the
chosen admissible gate? -/
noncomputable def conceptFormationGamble
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) : Gamble Gate :=
  fun g =>
    if A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M then 1 else 0

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem conceptFormationGamble_apply
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) (g : Gate) :
    conceptFormationGamble Γ M A g =
      if A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M then 1 else 0 :=
  rfl

omit [Fintype Gate] [Nonempty Gate] in
theorem conceptFormationGamble_in_unit
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) (g : Gate) :
    conceptFormationGamble Γ M A g ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h :
      A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M <;>
    simp [conceptFormationGamble, h]

/-- Identity-window projective specification for gate uncertainty. -/
noncomputable def gateCredalProjectiveSpec :
    ProjectiveLocalCredalSpec PUnit Gate :=
  identityCredalProjectiveSpec (gateCredalSet (Gate := Gate))

omit [Fintype Gate] in
theorem gateCredalProjectiveSpec_hasCompatibleCompletion :
    (gateCredalProjectiveSpec (Gate := Gate)).hasCompatibleCompletion := by
  rw [gateCredalProjectiveSpec, identityCredalProjectiveSpec_hasCompatibleCompletion_iff]
  exact gateCredalSet_nonempty (Gate := Gate)

theorem lowerEnvelope_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    lowerEnvelope (gateCredalSet (Gate := Gate))
        (conceptFormationGamble Γ M A) =
      if A ∈ lowerConceptFamily Γ M then 1 else 0 := by
  classical
  by_cases hLower : A ∈ lowerConceptFamily Γ M
  · apply le_antisymm
    · rw [ite_eq_left hLower]
      obtain ⟨g₀⟩ := ‹Nonempty Gate›
      have hmem :
          PrecisePrevision.dirac g₀ ∈ gateCredalSet (Gate := Gate) :=
        ⟨g₀, rfl⟩
      have hle :=
        lowerEnvelope_le_of_mem (gateCredalSet (Gate := Gate))
          (conceptFormationGamble Γ M A)
          (finite_credalRange_bddBelow (gateCredalSet (Gate := Gate))
            (conceptFormationGamble Γ M A))
          hmem
      simpa [gateCredalSet, conceptFormationGamble, hLower g₀] using hle
    · apply le_lowerEnvelope_of_forall_le
        (gateCredalSet (Gate := Gate))
        (gateCredalSet_nonempty (Gate := Gate))
        (conceptFormationGamble Γ M A)
      intro P hP
      rcases hP with ⟨g, rfl⟩
      rw [ite_eq_left hLower]
      simp [conceptFormationGamble, hLower g]
  · have hWitness :
        ∃ g : Gate, A ∉ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M := by
      simpa [lowerConceptFamily] using hLower
    apply le_antisymm
    · rw [ite_eq_right hLower]
      rcases hWitness with ⟨g₀, hg₀⟩
      have hmem :
          PrecisePrevision.dirac g₀ ∈ gateCredalSet (Gate := Gate) :=
        ⟨g₀, rfl⟩
      have hle :=
        lowerEnvelope_le_of_mem (gateCredalSet (Gate := Gate))
          (conceptFormationGamble Γ M A)
          (finite_credalRange_bddBelow (gateCredalSet (Gate := Gate))
            (conceptFormationGamble Γ M A))
          hmem
      simpa [gateCredalSet, conceptFormationGamble, hg₀] using hle
    · apply le_lowerEnvelope_of_forall_le
        (gateCredalSet (Gate := Gate))
        (gateCredalSet_nonempty (Gate := Gate))
        (conceptFormationGamble Γ M A)
      intro P hP
      rcases hP with ⟨g, rfl⟩
      rw [ite_eq_right hLower]
      by_cases hg :
          A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M <;>
        simp [conceptFormationGamble, hg]

theorem upperEnvelope_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    upperEnvelope (gateCredalSet (Gate := Gate))
        (conceptFormationGamble Γ M A) =
      if A ∈ upperConceptFamily Γ M then 1 else 0 := by
  classical
  by_cases hUpper : A ∈ upperConceptFamily Γ M
  · rcases hUpper with ⟨g₁, hg₁⟩
    apply le_antisymm
    · apply upperEnvelope_le_of_forall_le
        (gateCredalSet (Gate := Gate))
        (gateCredalSet_nonempty (Gate := Gate))
        (conceptFormationGamble Γ M A)
      intro P hP
      rcases hP with ⟨g, rfl⟩
      rw [ite_eq_left ⟨g₁, hg₁⟩]
      by_cases hg :
          A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M <;>
        simp [conceptFormationGamble, hg]
    · have hmem :
          PrecisePrevision.dirac g₁ ∈ gateCredalSet (Gate := Gate) :=
        ⟨g₁, rfl⟩
      have hge :=
        le_upperEnvelope_of_mem (gateCredalSet (Gate := Gate))
          (conceptFormationGamble Γ M A)
          (finite_credalRange_bddAbove (gateCredalSet (Gate := Gate))
            (conceptFormationGamble Γ M A))
          hmem
      rw [ite_eq_left ⟨g₁, hg₁⟩]
      simpa [gateCredalSet, conceptFormationGamble, hg₁] using hge
  · have hAll :
        ∀ g : Gate, A ∉ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M := by
      simpa [upperConceptFamily] using hUpper
    apply le_antisymm
    · apply upperEnvelope_le_of_forall_le
        (gateCredalSet (Gate := Gate))
        (gateCredalSet_nonempty (Gate := Gate))
        (conceptFormationGamble Γ M A)
      intro P hP
      rcases hP with ⟨g, rfl⟩
      rw [ite_eq_right hUpper]
      simp [conceptFormationGamble, hAll g]
    · obtain ⟨g₀⟩ := ‹Nonempty Gate›
      have hmem :
          PrecisePrevision.dirac g₀ ∈ gateCredalSet (Gate := Gate) :=
        ⟨g₀, rfl⟩
      have hge :=
        le_upperEnvelope_of_mem (gateCredalSet (Gate := Gate))
          (conceptFormationGamble Γ M A)
          (finite_credalRange_bddAbove (gateCredalSet (Gate := Gate))
            (conceptFormationGamble Γ M A))
          hmem
      rw [ite_eq_right hUpper]
      simpa [gateCredalSet, conceptFormationGamble, hAll g₀] using hge

theorem credalEnvelopeWidth_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    credalEnvelopeWidth (gateCredalSet (Gate := Gate))
        (conceptFormationGamble Γ M A) =
      if A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M
      then 1 else 0 := by
  classical
  by_cases hLower : A ∈ lowerConceptFamily Γ M
  · have hUpper := lowerConceptFamily_subset_upperConceptFamily Γ M hLower
    rw [ite_eq_right (show ¬ (A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M) by
      simp [hLower])]
    simp [credalEnvelopeWidth, lowerEnvelope_conceptFormationGamble_eq,
      upperEnvelope_conceptFormationGamble_eq, hLower, hUpper]
  · by_cases hUpper : A ∈ upperConceptFamily Γ M
    · rw [ite_eq_left ⟨hUpper, hLower⟩]
      simp [credalEnvelopeWidth, lowerEnvelope_conceptFormationGamble_eq,
        upperEnvelope_conceptFormationGamble_eq, hLower, hUpper]
    · rw [ite_eq_right (show ¬ (A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M) by
        simp [hUpper])]
      simp [credalEnvelopeWidth, lowerEnvelope_conceptFormationGamble_eq,
        upperEnvelope_conceptFormationGamble_eq, hLower, hUpper]

theorem credalEnvelopeWidthComplement_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    credalEnvelopeWidthComplement (gateCredalSet (Gate := Gate))
        (conceptFormationGamble Γ M A) =
      if A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M
      then 0 else 1 := by
  classical
  by_cases hMixed : A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M
  · rw [ite_eq_left hMixed]
    rw [credalEnvelopeWidthComplement,
      credalEnvelopeWidth_conceptFormationGamble_eq, ite_eq_left hMixed]
    ring
  · rw [ite_eq_right hMixed]
    rw [credalEnvelopeWidthComplement,
      credalEnvelopeWidth_conceptFormationGamble_eq, ite_eq_right hMixed]
    ring

theorem credalEnvelopeMidpoint_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    credalEnvelopeMidpoint (gateCredalSet (Gate := Gate))
        (conceptFormationGamble Γ M A) =
      if A ∈ lowerConceptFamily Γ M then 1
      else if A ∈ upperConceptFamily Γ M then (1 / 2 : ℝ) else 0 := by
  classical
  by_cases hLower : A ∈ lowerConceptFamily Γ M
  · have hUpper := lowerConceptFamily_subset_upperConceptFamily Γ M hLower
    simp [credalEnvelopeMidpoint, lowerEnvelope_conceptFormationGamble_eq,
      upperEnvelope_conceptFormationGamble_eq, hLower, hUpper]
  · by_cases hUpper : A ∈ upperConceptFamily Γ M
    · simp [credalEnvelopeMidpoint, lowerEnvelope_conceptFormationGamble_eq,
        upperEnvelope_conceptFormationGamble_eq, hLower, hUpper]
    · simp [credalEnvelopeMidpoint, lowerEnvelope_conceptFormationGamble_eq,
        upperEnvelope_conceptFormationGamble_eq, hLower, hUpper]

theorem globalNaturalExtension_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalNaturalExtension
        (conceptFormationGamble Γ M A) =
      if A ∈ lowerConceptFamily Γ M then 1 else 0 := by
  simp [gateCredalProjectiveSpec, ProjectiveLocalCredalSpec.globalNaturalExtension,
    lowerEnvelope_conceptFormationGamble_eq]

theorem globalEnvelopeWidth_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeWidth
        (conceptFormationGamble Γ M A) =
      if A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M
      then 1 else 0 := by
  simp [gateCredalProjectiveSpec, ProjectiveLocalCredalSpec.globalEnvelopeWidth,
    credalEnvelopeWidth_conceptFormationGamble_eq]

omit [Fintype Gate] [Nonempty Gate] in
theorem gateCredalProjectiveSpec_determinesGlobalGamble_conceptFormationGamble_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).determinesGlobalGamble
        (conceptFormationGamble Γ M A) ↔
      ¬ (A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M) := by
  classical
  rw [gateCredalProjectiveSpec]
  unfold ProjectiveLocalCredalSpec.determinesGlobalGamble
  rw [identityCredalProjectiveSpec_projectiveLimitCredalSet]
  constructor
  · intro hDet hMixed
    rcases hMixed with ⟨hUpper, hNotLower⟩
    rcases hUpper with ⟨gTrue, hTrue⟩
    have hFalseEx :
        ∃ gFalse : Gate,
          A ∉ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ gFalse) M := by
      simpa [lowerConceptFamily] using hNotLower
    rcases hFalseEx with ⟨gFalse, hFalse⟩
    have hEq :=
      hDet (PrecisePrevision.dirac gTrue) ⟨gTrue, rfl⟩
        (PrecisePrevision.dirac gFalse) ⟨gFalse, rfl⟩
    norm_num [conceptFormationGamble, hTrue, hFalse] at hEq
  · intro hNotMixed P hP Q hQ
    rcases hP with ⟨gP, rfl⟩
    rcases hQ with ⟨gQ, rfl⟩
    by_cases hLower : A ∈ lowerConceptFamily Γ M
    · simp [conceptFormationGamble, hLower gP, hLower gQ]
    · have hNotUpper : A ∉ upperConceptFamily Γ M := by
        intro hUpper
        exact hNotMixed ⟨hUpper, hLower⟩
      have hAllNot :
          ∀ g : Gate,
            A ∉ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) M := by
        simpa [upperConceptFamily] using hNotUpper
      simp [conceptFormationGamble, hAllNot gP, hAllNot gQ]

omit [Fintype Gate] [Nonempty Gate] in
theorem gateCredalProjectiveSpec_hasStrictGlobalWidth_conceptFormationGamble_iff
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).hasStrictGlobalWidth
        (conceptFormationGamble Γ M A) ↔
      A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M := by
  classical
  rw [ProjectiveLocalCredalSpec.hasStrictGlobalWidth_iff_not_determinesGlobalGamble]
  rw [gateCredalProjectiveSpec_determinesGlobalGamble_conceptFormationGamble_iff]
  tauto

theorem globalEnvelopeWidthComplement_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeWidthComplement
        (conceptFormationGamble Γ M A) =
      if A ∈ upperConceptFamily Γ M ∧ A ∉ lowerConceptFamily Γ M
      then 0 else 1 := by
  simp [gateCredalProjectiveSpec,
    ProjectiveLocalCredalSpec.globalEnvelopeWidthComplement,
    credalEnvelopeWidthComplement_conceptFormationGamble_eq]

theorem globalEnvelopeMidpoint_conceptFormationGamble_eq
    (Γ : Gate → EvidenceGate Q) (M : Obj → Attr → Q)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeMidpoint
        (conceptFormationGamble Γ M A) =
      if A ∈ lowerConceptFamily Γ M then 1
      else if A ∈ upperConceptFamily Γ M then (1 / 2 : ℝ) else 0 := by
  simp [gateCredalProjectiveSpec, ProjectiveLocalCredalSpec.globalEnvelopeMidpoint,
    credalEnvelopeMidpoint_conceptFormationGamble_eq]

end GateFamilies

namespace ObservationEncoder

variable {Obs : Type u} {Obj : Type v} {Attr : Type w} {Q : Type z} {Gate : Type*}
variable [AddCommMonoid Q] [Preorder Q]
variable [Fintype Gate] [Nonempty Gate]
variable [Fintype Obj] [Fintype Attr]

/-- Observation-level lower/upper credal concept family induced by a finite
family of admissible gates. -/
noncomputable def credalConceptFamily
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Mettapedia.KR.ConceptOntology.CredalConceptFamily Obj Attr :=
  Mettapedia.KR.ConceptOntology.credalConceptFamily Γ (aggregate S σ)

noncomputable def lowerConceptFamily
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Set (DualConcept Obj Attr) :=
  Mettapedia.KR.ConceptOntology.lowerConceptFamily Γ (aggregate S σ)

noncomputable def upperConceptFamily
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Set (DualConcept Obj Attr) :=
  Mettapedia.KR.ConceptOntology.upperConceptFamily Γ (aggregate S σ)

/-- Robustly formed concepts induced by aggregated observations. -/
abbrev LowerFormedConcept
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :=
  Mettapedia.KR.ConceptOntology.LowerFormedConcept Γ (aggregate S σ)

/-- Permissively formed concepts induced by aggregated observations. -/
abbrev UpperFormedConcept
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :=
  Mettapedia.KR.ConceptOntology.UpperFormedConcept Γ (aggregate S σ)

noncomputable def lowerConceptFamilyFinset
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Finset (DualConcept Obj Attr) :=
  Mettapedia.KR.ConceptOntology.lowerConceptFamilyFinset Γ (aggregate S σ)

noncomputable def upperConceptFamilyFinset
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Finset (DualConcept Obj Attr) :=
  Mettapedia.KR.ConceptOntology.upperConceptFamilyFinset Γ (aggregate S σ)

/-- Interpretation of robust credally formed observation concepts. -/
noncomputable def lowerFormedConceptInterpretation
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Mettapedia.KR.ConceptGeometry.AbstractInheritance.Interpretation (LowerFormedConcept S Γ σ) Obj Attr :=
  Mettapedia.KR.ConceptOntology.lowerFormedConceptInterpretation Γ (aggregate S σ)

/-- Interpretation of permissively credally formed observation concepts. -/
noncomputable def upperFormedConceptInterpretation
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    Mettapedia.KR.ConceptGeometry.AbstractInheritance.Interpretation (UpperFormedConcept S Γ σ) Obj Attr :=
  Mettapedia.KR.ConceptOntology.upperFormedConceptInterpretation Γ (aggregate S σ)

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem lowerFormedConceptInterpretation_meaning
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : LowerFormedConcept S Γ σ) :
    (lowerFormedConceptInterpretation S Γ σ).meaning A = A.1 := rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem upperFormedConceptInterpretation_meaning
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : UpperFormedConcept S Γ σ) :
    (upperFormedConceptInterpretation S Γ σ).meaning A = A.1 := rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_lowerConceptFamily_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    A ∈ lowerConceptFamily S Γ σ ↔
      ∀ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) (aggregate S σ) := by
  simp [lowerConceptFamily]

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_upperConceptFamily_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    A ∈ upperConceptFamily S Γ σ ↔
      ∃ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) (aggregate S σ) := by
  simp [upperConceptFamily]

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_credalConceptFamily_lower_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    A ∈ (credalConceptFamily S Γ σ).lower ↔
      ∀ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) (aggregate S σ) := by
  simp [credalConceptFamily]

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem mem_credalConceptFamily_upper_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    A ∈ (credalConceptFamily S Γ σ).upper ↔
      ∃ g : Gate, A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) (aggregate S σ) := by
  simp [credalConceptFamily]

omit [Fintype Gate] in
theorem lowerConceptFamily_subset_upperConceptFamily
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    lowerConceptFamily S Γ σ ⊆ upperConceptFamily S Γ σ :=
  Mettapedia.KR.ConceptOntology.lowerConceptFamily_subset_upperConceptFamily
    Γ (aggregate S σ)

omit [Fintype Gate] in
theorem credalConceptFamily_lower_subset_upper
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    (credalConceptFamily S Γ σ).lower ⊆ (credalConceptFamily S Γ σ).upper :=
  lowerConceptFamily_subset_upperConceptFamily S Γ σ

/-- A robust observation-formed concept can be viewed as an exact formed
concept under any admissible gate. -/
noncomputable def lowerFormedConceptAt
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (g : Gate) :
    LowerFormedConcept S Γ σ → FormedConcept S (Γ g) σ :=
  Mettapedia.KR.ConceptOntology.lowerFormedConceptAt Γ (aggregate S σ) g

/-- A permissive observation-formed concept carries an exact gate witness. -/
noncomputable def upperFormedConceptWitness
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    UpperFormedConcept S Γ σ →
      Σ g : Gate, FormedConcept S (Γ g) σ :=
  Mettapedia.KR.ConceptOntology.upperFormedConceptWitness Γ (aggregate S σ)

/-- Robust observation-formed concepts are permissively formed with the same
underlying dual concept. -/
noncomputable def lowerToUpperFormedConcept
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs) :
    LowerFormedConcept S Γ σ → UpperFormedConcept S Γ σ :=
  Mettapedia.KR.ConceptOntology.lowerToUpperFormedConcept Γ (aggregate S σ)

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem lowerFormedConceptAt_val
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (g : Gate) (A : LowerFormedConcept S Γ σ) :
    (lowerFormedConceptAt S Γ σ g A).1 = A.1 := rfl

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem upperFormedConceptWitness_val
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : UpperFormedConcept S Γ σ) :
    (upperFormedConceptWitness S Γ σ A).2.1 = A.1 := by
  classical
  simp [upperFormedConceptWitness]

omit [Fintype Gate] in
@[simp] theorem lowerToUpperFormedConcept_val
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : LowerFormedConcept S Γ σ) :
    (lowerToUpperFormedConcept S Γ σ A).1 = A.1 := rfl

@[simp] theorem mem_upperConceptFamily_singleton_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    A ∈ upperConceptFamily S (Gate := PUnit) (fun _ => G) σ ↔
      A ∈ finiteConceptFamily S G σ := by
  simp [upperConceptFamily, finiteConceptFamily]

@[simp] theorem mem_lowerConceptFamily_singleton_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    A ∈ lowerConceptFamily S (Gate := PUnit) (fun _ => G) σ ↔
      A ∈ finiteConceptFamily S G σ := by
  simp [lowerConceptFamily, finiteConceptFamily]

theorem upperConceptFamilyFinset_singleton_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs) :
    upperConceptFamilyFinset S (Gate := PUnit) (fun _ => G) σ =
      finiteConceptFamily S G σ := by
  classical
  ext A
  simp [upperConceptFamilyFinset, finiteConceptFamily]

theorem lowerConceptFamilyFinset_singleton_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs) :
    lowerConceptFamilyFinset S (Gate := PUnit) (fun _ => G) σ =
      finiteConceptFamily S G σ := by
  classical
  ext A
  simp [lowerConceptFamilyFinset, finiteConceptFamily]

/-- Singleton gate uncertainty collapses robust observation-formed concepts
back to the exact observation-formed carrier. -/
noncomputable def lowerFormedConceptSingletonEquiv
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs) :
    LowerFormedConcept S (Gate := PUnit) (fun _ => G) σ ≃
      FormedConcept S G σ :=
  Mettapedia.KR.ConceptOntology.lowerFormedConceptSingletonEquiv
    G (aggregate S σ)

/-- Singleton gate uncertainty collapses permissive observation-formed concepts
back to the exact observation-formed carrier. -/
noncomputable def upperFormedConceptSingletonEquiv
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs) :
    UpperFormedConcept S (Gate := PUnit) (fun _ => G) σ ≃
      FormedConcept S G σ :=
  Mettapedia.KR.ConceptOntology.upperFormedConceptSingletonEquiv
    G (aggregate S σ)

@[simp] theorem lowerFormedConceptSingletonEquiv_val
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs)
    (A : LowerFormedConcept S (Gate := PUnit) (fun _ => G) σ) :
    (lowerFormedConceptSingletonEquiv S G σ A).1 = A.1 := rfl

@[simp] theorem upperFormedConceptSingletonEquiv_val
    (S : ObservationEncoder Obs Obj Attr Q)
    (G : EvidenceGate Q) (σ : Multiset Obs)
    (A : UpperFormedConcept S (Gate := PUnit) (fun _ => G) σ) :
    (upperFormedConceptSingletonEquiv S G σ A).1 = A.1 := rfl

noncomputable def conceptFormationGamble
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) : Gamble Gate :=
  Mettapedia.KR.ConceptOntology.conceptFormationGamble Γ (aggregate S σ) A

omit [Fintype Gate] [Nonempty Gate] in
@[simp] theorem conceptFormationGamble_apply
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) (g : Gate) :
    conceptFormationGamble S Γ σ A g =
      if A ∈ Mettapedia.KR.ConceptGeometry.AbstractInheritance.finiteConceptFamily (Γ g) (aggregate S σ)
      then 1 else 0 :=
  rfl

omit [Fintype Gate] [Nonempty Gate] in
theorem conceptFormationGamble_in_unit
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) (g : Gate) :
    conceptFormationGamble S Γ σ A g ∈ Set.Icc (0 : ℝ) 1 :=
  Mettapedia.KR.ConceptOntology.conceptFormationGamble_in_unit
    Γ (aggregate S σ) A g

theorem lowerEnvelope_conceptFormationGamble_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    lowerEnvelope (gateCredalSet (Gate := Gate))
        (conceptFormationGamble S Γ σ A) =
      if A ∈ lowerConceptFamily S Γ σ then 1 else 0 := by
  simpa [conceptFormationGamble, lowerConceptFamily] using
    Mettapedia.KR.ConceptOntology.lowerEnvelope_conceptFormationGamble_eq
      (Gate := Gate) Γ (aggregate S σ) A

theorem upperEnvelope_conceptFormationGamble_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    upperEnvelope (gateCredalSet (Gate := Gate))
        (conceptFormationGamble S Γ σ A) =
      if A ∈ upperConceptFamily S Γ σ then 1 else 0 := by
  simpa [conceptFormationGamble, upperConceptFamily] using
    Mettapedia.KR.ConceptOntology.upperEnvelope_conceptFormationGamble_eq
      (Gate := Gate) Γ (aggregate S σ) A

theorem globalNaturalExtension_conceptFormationGamble_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalNaturalExtension
        (conceptFormationGamble S Γ σ A) =
      if A ∈ lowerConceptFamily S Γ σ then 1 else 0 := by
  simpa [conceptFormationGamble, lowerConceptFamily] using
    Mettapedia.KR.ConceptOntology.globalNaturalExtension_conceptFormationGamble_eq
      (Gate := Gate) Γ (aggregate S σ) A

theorem globalEnvelopeWidth_conceptFormationGamble_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeWidth
        (conceptFormationGamble S Γ σ A) =
      if A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ then 1 else 0 := by
  simpa [conceptFormationGamble, lowerConceptFamily, upperConceptFamily] using
    Mettapedia.KR.ConceptOntology.globalEnvelopeWidth_conceptFormationGamble_eq
      (Gate := Gate) Γ (aggregate S σ) A

omit [Fintype Gate] [Nonempty Gate] in
theorem gateCredalProjectiveSpec_determinesGlobalGamble_conceptFormationGamble_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).determinesGlobalGamble
        (conceptFormationGamble S Γ σ A) ↔
      ¬ (A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ) := by
  simpa [conceptFormationGamble, lowerConceptFamily, upperConceptFamily] using
    Mettapedia.KR.ConceptOntology.gateCredalProjectiveSpec_determinesGlobalGamble_conceptFormationGamble_iff
      (Γ := Γ) (M := aggregate S σ) (A := A)

omit [Fintype Gate] [Nonempty Gate] in
theorem gateCredalProjectiveSpec_hasStrictGlobalWidth_conceptFormationGamble_iff
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).hasStrictGlobalWidth
        (conceptFormationGamble S Γ σ A) ↔
      A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ := by
  simpa [conceptFormationGamble, lowerConceptFamily, upperConceptFamily] using
    Mettapedia.KR.ConceptOntology.gateCredalProjectiveSpec_hasStrictGlobalWidth_conceptFormationGamble_iff
      (Γ := Γ) (M := aggregate S σ) (A := A)

theorem globalEnvelopeWidthComplement_conceptFormationGamble_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeWidthComplement
        (conceptFormationGamble S Γ σ A) =
      if A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ then 0 else 1 := by
  simpa [conceptFormationGamble, lowerConceptFamily, upperConceptFamily] using
    Mettapedia.KR.ConceptOntology.globalEnvelopeWidthComplement_conceptFormationGamble_eq
      (Gate := Gate) Γ (aggregate S σ) A

theorem globalEnvelopeMidpoint_conceptFormationGamble_eq
    (S : ObservationEncoder Obs Obj Attr Q)
    (Γ : Gate → EvidenceGate Q) (σ : Multiset Obs)
    (A : DualConcept Obj Attr) :
    (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeMidpoint
        (conceptFormationGamble S Γ σ A) =
      if A ∈ lowerConceptFamily S Γ σ then 1
      else if A ∈ upperConceptFamily S Γ σ then (1 / 2 : ℝ) else 0 := by
  simpa [conceptFormationGamble, lowerConceptFamily, upperConceptFamily] using
    Mettapedia.KR.ConceptOntology.globalEnvelopeMidpoint_conceptFormationGamble_eq
      (Gate := Gate) Γ (aggregate S σ) A

/-- Proof-carrying index for the observation-level credal concept-formation
interface.

The profile keeps the active post-rule-family center readable without adding a
new family of thin aliases: lower/upper membership, singleton crisp recovery,
Walley/projective readouts, and strict-width/determination boundaries all route
through the existing observation-encoder theorems above. -/
structure CredalConceptFormationProfile where
  lowerSubsetUpper :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      lowerConceptFamily S Γ σ ⊆ upperConceptFamily S Γ σ
  lowerSingleton :
    ∀ {Obs Obj Attr Q : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (G : EvidenceGate Q) → (σ : Multiset Obs) → (A : DualConcept Obj Attr) →
      A ∈ lowerConceptFamily S (Gate := PUnit.{1}) (fun _ => G) σ ↔
        A ∈ finiteConceptFamily S G σ
  upperSingleton :
    ∀ {Obs Obj Attr Q : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (G : EvidenceGate Q) → (σ : Multiset Obs) → (A : DualConcept Obj Attr) →
      A ∈ upperConceptFamily S (Gate := PUnit.{1}) (fun _ => G) σ ↔
        A ∈ finiteConceptFamily S G σ
  naturalExtension :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      (A : DualConcept Obj Attr) →
      (gateCredalProjectiveSpec (Gate := Gate)).globalNaturalExtension
          (conceptFormationGamble S Γ σ A) =
        if A ∈ lowerConceptFamily S Γ σ then 1 else 0
  envelopeWidth :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      (A : DualConcept Obj Attr) →
      (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeWidth
          (conceptFormationGamble S Γ σ A) =
        if A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ then 1 else 0
  determines :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      (A : DualConcept Obj Attr) →
      (gateCredalProjectiveSpec (Gate := Gate)).determinesGlobalGamble
          (conceptFormationGamble S Γ σ A) ↔
        ¬ (A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ)
  strictWidth :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      (A : DualConcept Obj Attr) →
      (gateCredalProjectiveSpec (Gate := Gate)).hasStrictGlobalWidth
          (conceptFormationGamble S Γ σ A) ↔
        A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ
  widthComplement :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      (A : DualConcept Obj Attr) →
      (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeWidthComplement
          (conceptFormationGamble S Γ σ A) =
        if A ∈ upperConceptFamily S Γ σ ∧ A ∉ lowerConceptFamily S Γ σ then 0 else 1
  midpoint :
    ∀ {Obs Obj Attr Q Gate : Type} [AddCommMonoid Q] [Preorder Q]
      [Fintype Gate] [Nonempty Gate] [Fintype Obj] [Fintype Attr],
      (S : ObservationEncoder Obs Obj Attr Q) →
      (Γ : Gate → EvidenceGate Q) → (σ : Multiset Obs) →
      (A : DualConcept Obj Attr) →
      (gateCredalProjectiveSpec (Gate := Gate)).globalEnvelopeMidpoint
          (conceptFormationGamble S Γ σ A) =
        if A ∈ lowerConceptFamily S Γ σ then 1
        else if A ∈ upperConceptFamily S Γ σ then (1 / 2 : ℝ) else 0

/-- Public proof-carrying handle for observation-level credal concept formation. -/
theorem credalConceptFormationProfile : CredalConceptFormationProfile := {
  lowerSubsetUpper := fun S Γ σ =>
    lowerConceptFamily_subset_upperConceptFamily S Γ σ
  lowerSingleton := fun S G σ A =>
    mem_lowerConceptFamily_singleton_iff S G σ A
  upperSingleton := fun S G σ A =>
    mem_upperConceptFamily_singleton_iff S G σ A
  naturalExtension := fun S Γ σ A =>
    globalNaturalExtension_conceptFormationGamble_eq S Γ σ A
  envelopeWidth := fun S Γ σ A =>
    globalEnvelopeWidth_conceptFormationGamble_eq S Γ σ A
  determines := fun S Γ σ A =>
    gateCredalProjectiveSpec_determinesGlobalGamble_conceptFormationGamble_iff S Γ σ A
  strictWidth := fun S Γ σ A =>
    gateCredalProjectiveSpec_hasStrictGlobalWidth_conceptFormationGamble_iff S Γ σ A
  widthComplement := fun S Γ σ A =>
    globalEnvelopeWidthComplement_conceptFormationGamble_eq S Γ σ A
  midpoint := fun S Γ σ A =>
    globalEnvelopeMidpoint_conceptFormationGamble_eq S Γ σ A

}

end ObservationEncoder

end Mettapedia.KR.ConceptOntology
