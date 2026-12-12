module

public import Mathlib.Data.ENNReal.Basic
public import Mettapedia.PLN.Bridges.ProbabilityTheory.ConjugateEvidenceCore
public import Mettapedia.PLN.WorldModel.GenericWorldModelForgetting
public import Mettapedia.PLN.WorldModel.WorldModelOverlap
public import Mettapedia.PLN.WorldModel.WorldModelConservationPack
public import Mettapedia.PLN.WorldModel.OrderCost.PLNWorldModelOrderCostBounds
public import Mettapedia.PLN.WorldModel.Semitopology.PLNSemitopologyProvenanceBridge

/-!
# WM Audit Interface

Small audit-facing wrappers over the existing WM theorem family:

- evidence-conservation checks for revisions that forgetting erases (no
  hallucination / zero outside-scope leakage),
- non-commutative order-sensitivity signal (`SwapDefect`),
- overlap-separation criterion for safe additive recovery after overlap forgetting.
-/

@[expose] public section

namespace Mettapedia.PLN.WorldModel.Audit

open scoped ENNReal
open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Bridges.ProbabilityTheory.ConjugateEvidenceCore
open Mettapedia.PLN.WorldModel.PLNWorldModelGeneric
open Mettapedia.PLN.WorldModel.GenericWorldModelForgetting
open Mettapedia.PLN.WorldModel.WorldModelOverlap
open Mettapedia.PLN.WorldModel.OrderCost
open Mettapedia.PLN.WorldModel.Semitopology
open Mettapedia.PLN.WorldModel.Provenance
open Mettapedia.Logic.LP

section Conservation

variable {State Scope Query Ev : Type*}
variable [EvidenceType State] [AddCommMonoid Ev] [AdditiveWorldModel State Query Ev]

/-- Audit predicate: revision `Δ` contributes no evidence outside forgotten scope `S`. -/
def NoHallucinationOutsideScope
    (F : ForgettingLayer State Scope Query Ev)
    (S : Scope) (Δ : State) : Prop :=
  ∀ q, ¬ F.inScope S q →
    AdditiveWorldModel.extract
      (State := State) (Query := Query) (Ev := Ev) Δ q = 0

theorem noHallucinationOutsideScope_of_erases
    (F : ForgettingLayer State Scope Query Ev)
    (hzero : GenericWorldModelZeroPreserving (State := State) (Query := Query) (Ev := Ev))
    {S : Scope} {Δ : State}
    (herase : F.forget S Δ = 0) :
    NoHallucinationOutsideScope (State := State) (Scope := Scope) (Query := Query) (Ev := Ev)
      F S Δ := by
  intro q hout
  exact ForgettingLayer.erased_revision_supported
    (State := State) (Scope := Scope) (Query := Query) (Ev := Ev)
    F hzero herase q hout

end Conservation

section ConservationCount

variable {State Scope Query Ev : Type*}
variable [EvidenceType State] [ConjugateEvidence Ev] [AdditiveWorldModel State Query Ev]

theorem zeroLeakageOutsideScope_of_erases
    (F : ForgettingLayer State Scope Query Ev)
    (hzero : GenericWorldModelZeroPreserving (State := State) (Query := Query) (Ev := Ev))
    {S : Scope} {Δ : State}
    (herase : F.forget S Δ = 0) :
    ∀ q, ¬ F.inScope S q →
      AdditiveWorldModel.queryObservationCount
        (State := State) (Query := Query) (Ev := Ev) Δ q = 0 := by
  intro q hout
  have hEv :
      AdditiveWorldModel.extract
        (State := State) (Query := Query) (Ev := Ev) Δ q = 0 :=
    ForgettingLayer.erased_revision_supported
      (State := State) (Scope := Scope) (Query := Query) (Ev := Ev)
      F hzero herase q hout
  unfold AdditiveWorldModel.queryObservationCount
  simpa [hEv] using (ConjugateEvidence.observationCount_zero (Ev := Ev))

end ConservationCount

section OrderCost

variable {State Query Ev Ov : Type*}
variable [EvidenceType State] [ConjugateEvidence Ev] [AdditiveWorldModel State Query Ev]

/-- Order-cost signal: evidence extracted from `merge W₁ W₂` differs from
`merge W₂ W₁` at query `q`. -/
def SwapDefect
    (L : OverlapLayer State Query Ev Ov)
    (W₁ W₂ : State) (q : Query) : Prop :=
  AdditiveWorldModel.extract
      (State := State) (Query := Query) (Ev := Ev) (L.merge W₁ W₂) q ≠
    AdditiveWorldModel.extract
      (State := State) (Query := Query) (Ev := Ev) (L.merge W₂ W₁) q

/-- Layer-level order sensitivity witness. -/
def OrderSensitive
    (L : OverlapLayer State Query Ev Ov) : Prop :=
  ∃ W₁ W₂ q, SwapDefect (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q

theorem not_orderSensitive_of_commutativeMergeEvidence
    (L : OverlapLayer State Query Ev Ov)
    (hcomm :
      ∀ W₁ W₂ q,
        AdditiveWorldModel.extract
          (State := State) (Query := Query) (Ev := Ev) (L.merge W₁ W₂) q =
        AdditiveWorldModel.extract
          (State := State) (Query := Query) (Ev := Ev) (L.merge W₂ W₁) q) :
    ¬ OrderSensitive (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L := by
  intro hsens
  rcases hsens with ⟨W₁, W₂, q, hdef⟩
  exact hdef (hcomm W₁ W₂ q)

theorem swapAnomalyCount_zero_of_notSwapDefect
    (L : OverlapLayer State Query Ev Ov)
    (W₁ W₂ : State) (q : Query)
    (hdef : ¬ SwapDefect (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q) :
    Mettapedia.PLN.WorldModel.OrderCost.SwapAnomalyCount
      (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q = 0 := by
  have hEq :
      AdditiveWorldModel.extract
        (State := State) (Query := Query) (Ev := Ev) (L.merge W₁ W₂) q =
      AdditiveWorldModel.extract
        (State := State) (Query := Query) (Ev := Ev) (L.merge W₂ W₁) q :=
    not_ne_iff.mp hdef
  simpa using
    Mettapedia.PLN.WorldModel.OrderCost.swapAnomalyCount_zero_of_commutativeMergeEvidence
      (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q hEq

theorem swapAnomalyBound_zero_of_notSwapDefect
    (L : OverlapLayer State Query Ev Ov)
    (W₁ W₂ : State) (q : Query)
    (hdef : ¬ SwapDefect (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q) :
    Mettapedia.PLN.WorldModel.OrderCost.SwapAnomalyBound
      (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q 0 := by
  simpa [Mettapedia.PLN.WorldModel.OrderCost.SwapAnomalyBound] using le_of_eq
    (swapAnomalyCount_zero_of_notSwapDefect
      (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) L W₁ W₂ q hdef)

end OrderCost

section OverlapTopology

variable {σ : LPSignature} {n m : ℕ}

/-- Audit predicate encoding "safe overlap separation" used by the scoped
provenance/semitopology bridge. -/
def OverlapSeparatedAudit
    (T : Semitopology (Fin m))
    (W₁ W₂ : ScopedTrackedWhichState σ n m) (q : GroundAtom σ) : Prop :=
  ScopedSemitopologySeparatedByOverlap (σ := σ) (n := n) (m := m) T W₁ W₂ q

theorem semitopologyIndependent_of_overlapSeparatedAudit
    (T : Semitopology (Fin m))
    (W₁ W₂ : ScopedTrackedWhichState σ n m) (q : GroundAtom σ)
    (haudit : OverlapSeparatedAudit (σ := σ) (n := n) (m := m) T W₁ W₂ q) :
    Semitopology.SemitopologyIndependent
      T
      (scopedScopeSupportSet (σ := σ) (n := n) (m := m))
      (scopedRemainderLeft (σ := σ) (n := n) (m := m) W₁ W₂ q)
      (scopedRemainderRight (σ := σ) (n := n) (m := m) W₁ W₂ q)
      q :=
  semitopologyIndependent_scopedRemainders_after_forgetting_overlap
    (σ := σ) (n := n) (m := m) T W₁ W₂ q haudit

theorem additiveRecovery_of_overlapSeparatedAudit
    (T : Semitopology (Fin m))
    (W₁ W₂ : ScopedTrackedWhichState σ n m) (q : GroundAtom σ)
    (haudit : OverlapSeparatedAudit (σ := σ) (n := n) (m := m) T W₁ W₂ q) :
    AdditiveWorldModel.extract
      (State := ScopedTrackedWhichState σ n m) (Query := GroundAtom σ) (Ev := Which (Fin n))
      (forgetScopedByScope
        (scopedOverlapFootprint (σ := σ) (n := n) (m := m) W₁ W₂ q) (W₁ + W₂)) q =
    AdditiveWorldModel.extract
      (State := ScopedTrackedWhichState σ n m) (Query := GroundAtom σ) (Ev := Which (Fin n))
      (scopedRemainderLeft (σ := σ) (n := n) (m := m) W₁ W₂ q) q +
    AdditiveWorldModel.extract
      (State := ScopedTrackedWhichState σ n m) (Query := GroundAtom σ) (Ev := Which (Fin n))
      (scopedRemainderRight (σ := σ) (n := n) (m := m) W₁ W₂ q) q :=
  additive_recovery_after_forgetting_nonactionable_overlap
    (σ := σ) (n := n) (m := m) T W₁ W₂ q haudit

end OverlapTopology

end Mettapedia.PLN.WorldModel.Audit
