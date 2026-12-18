module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewSubstitution

/-!
# The information required to compare policies today and under substitution

Only possible answer pairs of the class-and-verdict observer are
compared. Agreement of policies is weaker than reconstructing their
outputs, and its semantic bit is not a general decision procedure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicySieve

open _root_.CategoryTheory
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService (Reply)
open ReviewImplementation (World authority)
open ScopedMotiveReview
open DependentMotiveDemand (Context Input first second Same Indistinguishable support)
open MotiveReviewObservers (reports revalidation reselection cache_implies_revisit)
open ReviewPolicyCheck (answer read)

variable {Γ Δ Θ : Context} (i : Input Γ) (ρ : Δ ⟶ i.basedContext)

def Verdicts (c d : Reply) (old now : World) (p q : Policy) :=
  answer i c d ρ old now p = answer i c d ρ old now q

def EqualOutputs := Same (first i ρ) (second i ρ)

noncomputable def bit : Bool := by
  classical
  exact decide (EqualOutputs i ρ)

theorem bit_iff : bit i ρ = true ↔ EqualOutputs i ρ := by
  classical
  exact decide_eq_true_iff

/-- A truth table on independently measured conversion and review data. -/
def compareUsing (same fixed hidden : Bool) : Policy → Policy → Bool
  | .cache, .revisit | .revisit, .cache => fixed
  | .renew, .revisit | .revisit, .renew => same && hidden
  | .renew, .cache | .cache, .renew => fixed && (same && hidden)
  | _, _ => true

theorem truth_table {A : Type*} (r : Policy → A) (same fixed hidden : Bool)
    (l : r .cache = r .revisit ↔ fixed = true)
    (u : r .revisit = r .renew ↔ (same && hidden) = true)
    (t : r .cache = r .renew ↔ (fixed && (same && hidden)) = true)
    (p q : Policy) : r p = r q ↔ compareUsing same fixed hidden p q = true := by
  cases p <;> cases q
  · exact iff_of_true rfl rfl
  · exact l
  · exact t
  · exact eq_comm.trans l
  · exact iff_of_true rfl rfl
  · exact u
  · exact eq_comm.trans t
  · exact eq_comm.trans u
  · exact iff_of_true rfl rfl

theorem computed (c d : Reply) (old now : World) (p q : Policy) :
    Verdicts i ρ c d old now p q ↔
      compareUsing (bit i ρ) (ReviewPolicyCheck.stable c d old now)
        (ReviewPolicyCheck.hidden c d old now) p q = true := by
  have two : reports i c d ρ old now .cache = reports i c d ρ old now .renew ↔
      reports i c d ρ old now .cache = reports i c d ρ old now .revisit ∧
      reports i c d ρ old now .revisit = reports i c d ρ old now .renew := by
    refine ⟨fun h => ?_,fun h => h.1.trans h.2⟩
    have left := cache_implies_revisit i c d ρ old now h
    exact ⟨left,left.symm.trans h⟩
  rw [Verdicts,read,read,Option.some.injEq]
  have l : reports i c d ρ old now .cache = reports i c d ρ old now .revisit ↔
      ReviewPolicyCheck.stable c d old now = true := by
    rw [revalidation]
    simp only [ReviewPolicyCheck.stable,Bool.and_eq_true,beq_iff_eq]
  have u : reports i c d ρ old now .revisit = reports i c d ρ old now .renew ↔
      (bit i ρ && ReviewPolicyCheck.hidden c d old now) = true := by
    rw [reselection]
    simp only [ReviewPolicyCheck.hidden,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bit_iff,EqualOutputs]
  exact truth_table (reports i c d ρ old now) _ _ _ l u
    (two.trans ((and_congr l u).trans Bool.and_eq_true_iff.symm)) p q

theorem test :
    Verdicts i ρ good bad authority revised .revisit .renew ↔ bit i ρ = true := by
  rw [computed]
  simp [compareUsing,ReviewPolicyCheck.hidden,revoked]

def Equivalent {Λ : Context} (j : Input Λ) (σ : Θ ⟶ j.basedContext) :=
  ∀ c d old now p q, Verdicts i ρ c d old now p q ↔ Verdicts j σ c d old now p q

theorem bit_exact {Λ : Context} (j : Input Λ) (σ : Θ ⟶ j.basedContext) :
    Equivalent i ρ j σ ↔ bit i ρ = bit j σ := by
  constructor
  · intro h
    have eq := (test i ρ).symm.trans ((h good bad authority revised .revisit .renew).trans
      (test j σ))
    exact Bool.eq_iff_iff.mpr eq
  · intro eq c d old now p q
    rw [computed,computed,eq]

def sieve : Sieve i.basedContext where
  arrows := fun {_} σ => EqualOutputs i σ
  downward_closed := by
    intro X Y σ h τ
    exact (DependentMotiveDemand.support_iff ..).mp (DependentMotiveDemand.supports_reindex
      i σ τ ((DependentMotiveDemand.support_iff ..).mpr h))

theorem test_sieve : (sieve i).arrows ρ ↔ Verdicts i ρ good bad authority revised .revisit .renew :=
  (bit_iff i ρ).symm.trans (test i ρ).symm

/-- Record all future permissions, not a chosen presentation of the
substitution or a search trace. -/
def future : Sieve Δ := (sieve i).pullback ρ

theorem update (τ : Θ ⟶ Δ) :
    future i (τ ≫ ρ) = (future i ρ).pullback τ := by
  apply Sieve.ext
  intro X σ
  change EqualOutputs i (σ ≫ τ ≫ ρ) ↔ EqualOutputs i ((σ ≫ τ) ≫ ρ)
  rw [Category.assoc]

theorem present : (future i ρ).arrows (𝟙 _) ↔ bit i ρ = true := by
  change EqualOutputs i (𝟙 _ ≫ ρ) ↔ _
  rw [Category.id_comp]
  exact (bit_iff ..).symm

theorem contextual {Λ : Context} (j : Input Λ) (σ : Δ ⟶ j.basedContext) :
    future i ρ = future j σ ↔
      ∀ {X : Context} (τ : X ⟶ Δ), Equivalent i (τ ≫ ρ) j (τ ≫ σ) := by
  constructor
  · intro eq X τ
    apply (bit_exact ..).mpr
    apply Bool.eq_iff_iff.mpr
    rw [bit_iff,bit_iff]
    change (future i ρ).arrows τ ↔ (future j σ).arrows τ
    rw [eq]
  · intro h
    apply Sieve.ext
    intro X τ
    change EqualOutputs i (τ ≫ ρ) ↔ EqualOutputs j (τ ≫ σ)
    rw [← bit_iff, ← bit_iff,(bit_exact ..).mp (h τ)]

/-- Any sound representation on which substitution acts already
distinguishes every pair of different permission sieves. -/
theorem coarsest (Key : Context → Type*)
    (save : ∀ {X : Context}, (X ⟶ i.basedContext) → Key X)
    (advance : ∀ {X Y : Context}, (X ⟶ Y) → Key Y → Key X)
    (readout : ∀ {X : Context}, Key X → Bool)
    (acts : ∀ {X Y : Context} (τ : X ⟶ Y) (σ : Y ⟶ i.basedContext),
      advance τ (save σ) = save (τ ≫ σ))
    (reads : ∀ {X : Context} (σ : X ⟶ i.basedContext), readout (save σ) = bit i σ)
    (σ : Δ ⟶ i.basedContext) (same : save ρ = save σ) : future i ρ = future i σ := by
  apply (contextual ..).mpr
  intro X τ
  apply (bit_exact ..).mpr
  rw [← reads,← reads,← acts,← acts,same]

section Material

open MaterialReviewSubstitution
open MaterialReviewSubstitution.Controls
open DependentMotiveDemand (openMotive)
open MaterialMotiveReview (Host)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ZFSetTypeExpressionInterpretation
  (Environment)
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetOpenMotiveReplay (valid)

universe u

def idTrees : Trees 6 := fun _ => .var

theorem identity_ok : admit (𝟙 base) idTrees = true := by decide +kernel

abbrev AllValues :=
  ∀ (h : Host.{u}) (e : Environment.{u} 6), valid h.heads h.constants e → Environment.{u} 6

noncomputable def denotation {s : Endo} {ts : Trees 6} (ok : admit s ts = true) :
    AllValues.{u} := fun h e _ => pull h ok e

theorem invisible :
    denotation.{u} identity_ok = denotation.{u} at_expansion := by
  funext h e ok
  rw [denotation,denotation,pull_expansion h e ok]
  funext k
  fin_cases k <;> rfl

theorem different_bits :
    bit openMotive (𝟙 base) = false ∧ bit openMotive expansion = true := by
  have one (s : Endo) : Permits s ↔ bit openMotive s = true :=
    (permits_iff s).trans ((DependentMotiveDemand.support_iff ..).trans (bit_iff ..).symm)
  exact ⟨Bool.eq_false_iff.mpr (mt (one _).mpr changes_policy.1),
    (one _).mp changes_policy.2⟩

theorem not_from_material (read : AllValues.{u} → Bool) :
    ¬ ∀ (s : Endo) (ts : Trees 6) (ok : admit s ts = true),
      read (denotation ok) = bit openMotive s := by
  intro valid
  have eq := (valid _ _ identity_ok).symm.trans
    ((congrArg read invisible).trans (valid _ _ at_expansion))
  rw [different_bits.1,different_bits.2] at eq
  cases eq

end Material

end Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicySieve
