module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityIff

/-!
# Reducing the interleaved alternative article

Equivalence can add projections, eta and an active recursor.
Its recursor retracts to the public constructor and projections.
No other computation is discarded. Every remaining constant type
and proof field is ranked even before restoring the quotient and
natural equations of the target.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)

namespace SmallEquality

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open IndependentSignatures (headers)
open InertShapeInversion (PropStructTheory)
open MixedArticleAgreement (publications)
open Revision.Core (result)
open BranchSchedule
open HeadAction (Reduction SourceHistory)
open TypeGeneration (Generation)
open NatWeakHead (natTheory natRecZeroEq natRecSuccEq)

noncomputable section

namespace Stage

variable {xs ys : List Command} {zs : List Event} {s : Stage} {large : Bool}

variable (good : ordered [] xs = true) (order : Shuffle s.events (publications (actions large xs)) zs)
    (support : published xs ⊆ fourTopics)
include good order support

theorem reduction :
    let t := result .empty zs
    ∃ (u : Theory) (φ : Expr → Expr), Reduction t u φ ∧ u.Valid ∧ Generation u .safe ∧
      PropStructTheory (headers u) ∧
      (s ≠ .equality → Revision.v438.Installed u.env) ∧
      (large = true ∧ Entry.standard .natural ∈ published xs → Grows natTheory u) ∧
      ∀ df, u.equations df ↔
        (s ≠ .equality ∧ df = quotEqn) ∨ (large = true ∧ Entry.standard .natural ∈ published xs ∧
          (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
  have absent := no_original support
  have source := verified good order absent
  have valid := source.history.valid
  have full := disjoint_model good order absent
  by_cases used : Entry.standard .equivalence ∈ published xs
  · obtain ⟨ys,other,smaller,plain,split⟩ := extract good support used
    have parts := division good order support other split
    have sortOrder : Shuffle s.events (publications (actions large ys))
        (s.events ++ publications (actions large ys)) := .append _ _
    have initial := verified other sortOrder (no_original smaller)
    have old := initial.history.valid
    have remove := parts
    rw [equivalence_theory] at remove
    have retreat := remove.eliminates_iff initial.history valid source.generation.types
      (fun ⦃_ _⦄ hit => fixed other sortOrder (no_original smaller) hit)
    have reduced := parts.keeping_right old
    have moved := reduced.generation (UniverseObservation.generation (equivalence_headers large))
      initial.generation
    refine ⟨_,_,.equivalence retreat,retained_valid parts.right old valid,moved,full,
      installed_in good order absent,?_,?_⟩
    · rintro ⟨level,publishedNat⟩
      have growth := numbers other smaller sortOrder ⟨level,(numbers_without_iff split).mp publishedNat⟩
      exact growth.trans (IndependentSignatures.includes parts.right)
    · intro df
      rw [IndependentSignatures.laws parts.right old,rest,signature_laws other smaller sortOrder,
        numbers_without_iff split]
      simp only [plain,false_and,false_or]
  · refine ⟨_,_,.identity valid,valid,source.generation,full,installed_in good order absent,
      numbers good support order,?_⟩
    intro df
    rw [signature_laws good support order]
    simp only [used,false_and,false_or]

theorem quotient_reduction (hasQuot : s ≠ .equality) :
    let t := result .empty zs
    SourceHistory .standard t ∧
      ∃ (u : Theory) (φ : Expr → Expr), Reduction t u φ ∧ u.Valid ∧ Generation u .safe ∧
        PropStructTheory (headers u) ∧ Revision.v438.Installed u.env ∧
        (large = true ∧ Entry.standard .natural ∈ published xs → Grows natTheory u) ∧
        ∀ df, u.equations df ↔
          df = quotEqn ∨ (large = true ∧ Entry.standard .natural ∈ published xs ∧
            (df = natRecZeroEq ∨ df = natRecSuccEq)) := by
  obtain ⟨u,φ,h,valid,gen,ranked,installed,nat,laws⟩ := reduction good order support
  exact ⟨verified good order (no_original support),u,φ,h,valid,gen,ranked,installed hasQuot,nat,
    fun df => (laws df).trans (or_congr (and_iff_right hasQuot) Iff.rfl)⟩

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
