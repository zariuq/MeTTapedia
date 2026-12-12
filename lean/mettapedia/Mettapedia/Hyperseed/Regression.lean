module

public import Mettapedia.Hyperseed.Basic

/-!
# Hyperseed Regression

Golden PoC for the new Hyperseed front door:

- a nonempty observation trace seeds a perception query,
- Hyperseed closure derives readiness and then self-awareness,
- the underlying sufficient-statistics world model is provably nontrivial.

Positive example:
- nonempty trace => `awareReady` is discovered and the WM state has nonzero count.

Negative example:
- empty trace => `awareReady` is not in closure.
-/

@[expose] public section

namespace Mettapedia.Hyperseed.Regression

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.WorldModel.PLNWorldModelGeneric
open Mettapedia.PLN.WorldModel.WorldModelAdditive
open Mettapedia.PLN.WorldModel.Fixpoint.PLNWorldModelFixpointClosure
open Mettapedia.PLN.WorldModel.Fixpoint.PLNWorldModelFixpointCascade
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.WorldModel.SufficientStatisticEncoder
open Mettapedia.Hyperseed
open scoped ENNReal

inductive AgentObservation where
  | pulse
  deriving DecidableEq

instance : Fintype AgentObservation where
  elems := {.pulse}
  complete x := by cases x; simp

inductive AgentQuery where
  | sensedSignal
  | readyToAct
  | awareReady
  deriving DecidableEq

instance : Fintype AgentQuery where
  elems := {.sensedSignal, .readyToAct, .awareReady}
  complete x := by cases x <;> simp

inductive AgentSignal where
  | external
  | introspection
  deriving DecidableEq

instance : Fintype AgentSignal where
  elems := {.external, .introspection}
  complete x := by cases x <;> simp

def unitPositiveEvidence : BinaryEvidence :=
  { pos := 1, neg := 0 }

/-- The PoC example uses the same one-unit positive evidence for every query.
This keeps the Hyperseed example focused on observation ingestion and closure,
while still living entirely on the additive WM foundations. -/
def agentEncoder : SufficientStatisticEncoder AgentObservation AgentQuery BinaryEvidence :=
  SufficientStatisticEncoder.ofObservationMap (fun _ => unitPositiveEvidence)

theorem agentEncoder_unitObservation :
    UnitObservation agentEncoder := by
  intro o q
  change (unitPositiveEvidence : BinaryEvidence).total = 1
  simp [unitPositiveEvidence, BinaryEvidence.total]

noncomputable instance : BinaryWorldModel (Multiset AgentObservation) AgentQuery :=
  worldModelOfAtomicEvidence agentEncoder.observe

noncomputable instance : AdditiveWorldModel (Multiset AgentObservation) AgentQuery BinaryEvidence :=
  agentEncoder.inducedWorldModel

def agentFrontier (_ : AgentObservation) : Set AgentQuery :=
  { AgentQuery.sensedSignal }

theorem sensedSignal_mem_traceSeed_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.sensedSignal ∈ traceSeed agentFrontier σ := by
  obtain ⟨o, ho⟩ := Multiset.exists_mem_of_ne_zero hσ
  exact ⟨o, ho, by simp [agentFrontier]⟩

theorem agentEncoder_aggregate_independent
    (σ : Multiset AgentObservation) (q₁ q₂ : AgentQuery) :
    aggregate agentEncoder σ q₁ = aggregate agentEncoder σ q₂ := by
  rfl

theorem agentWorldModel_evidence_eq_aggregate
    (σ : Multiset AgentObservation) (q : AgentQuery) :
    BinaryWorldModel.evidence (State := Multiset AgentObservation) (Query := AgentQuery) σ q =
      aggregate agentEncoder σ q := by
  change additiveExtension agentEncoder.observe σ q = aggregate agentEncoder σ q
  exact (aggregate_eq_additiveExtension (S := agentEncoder) σ q).symm

theorem agentQueryEq
    (q₁ q₂ : AgentQuery) :
    WMQueryEq (State := Multiset AgentObservation) (Query := AgentQuery) q₁ q₂ := by
  intro σ
  calc
    BinaryWorldModel.evidence (State := Multiset AgentObservation) (Query := AgentQuery) σ q₁
        = aggregate agentEncoder σ q₁ :=
          agentWorldModel_evidence_eq_aggregate σ q₁
    _ = aggregate agentEncoder σ q₂ :=
          agentEncoder_aggregate_independent σ q₁ q₂
    _ = BinaryWorldModel.evidence (State := Multiset AgentObservation) (Query := AgentQuery) σ q₂ := by
          symm
          exact agentWorldModel_evidence_eq_aggregate σ q₂

abbrev sensedSignalToReadyRule : WMConsequenceRuleOn (Multiset AgentObservation) AgentQuery where
  side := fun σ => σ ≠ 0
  premise := AgentQuery.sensedSignal
  conclusion := AgentQuery.readyToAct
  sound := by
    intro σ hσ
    have hEq :=
      WMQueryEq.to_queryStrength
        (State := Multiset AgentObservation) (Query := AgentQuery)
        (agentQueryEq AgentQuery.sensedSignal AgentQuery.readyToAct) σ
    simp [hEq]

abbrev readyToAwareRule : WMConsequenceRuleOn (Multiset AgentObservation) AgentQuery where
  side := fun σ => σ ≠ 0
  premise := AgentQuery.readyToAct
  conclusion := AgentQuery.awareReady
  sound := by
    intro σ hσ
    have hEq :=
      WMQueryEq.to_queryStrength
        (State := Multiset AgentObservation) (Query := AgentQuery)
        (agentQueryEq AgentQuery.readyToAct AgentQuery.awareReady) σ
    simp [hEq]

def agentRules : RuleSet (Multiset AgentObservation) AgentQuery :=
  { r | r = sensedSignalToReadyRule ∨ r = readyToAwareRule }

/-- Grounded perspective on the query space: ordinary environment access reaches the
seed and first derived action query, but not the introspective one. -/
def groundedQueryPerspective : Perspective AgentQuery AgentSignal ℕ where
  signalClass := {AgentSignal.external}
  reaches s q :=
    match s, q with
    | .external, .sensedSignal => True
    | .external, .readyToAct => True
    | _, _ => False
  effort q :=
    match q with
    | .sensedSignal => 1
    | .readyToAct => 2
    | .awareReady => 3

/-- Expanded perspective: introspective access now reaches `awareReady`. -/
def expansiveQueryPerspective : Perspective AgentQuery AgentSignal ℕ where
  signalClass := {AgentSignal.external, AgentSignal.introspection}
  reaches s q :=
    match s, q with
    | .external, .sensedSignal => True
    | .external, .readyToAct => True
    | .introspection, .awareReady => True
    | _, _ => False
  effort := groundedQueryPerspective.effort

/-- Stage filtration for query accessibility by increasing effort. -/
def agentQueryStageView : StagedView (World := AgentQuery) ℕ where
  region n := { q | groundedQueryPerspective.effort q ≤ n + 1 }
  mono := by
    intro i j hij q hq
    exact le_trans hq (Nat.add_le_add_right hij 1)

/-- Regime-sensitive perspective: introspective access appears only once the
trace is nonempty, so the available region genuinely depends on state. -/
def regimeSensitiveQueryPerspective :
    StatefulPerspective (Multiset AgentObservation) AgentQuery AgentSignal ℕ where
  signalClass σ :=
    if σ = 0 then
      {AgentSignal.external}
    else
      {AgentSignal.external, AgentSignal.introspection}
  reaches σ s q :=
    match s, q with
    | .external, .sensedSignal => True
    | .external, .readyToAct => True
    | .introspection, .awareReady => σ ≠ 0
    | _, _ => False
  effort _ := groundedQueryPerspective.effort

theorem sensedSignalToReadyRule_mem_agentRules :
    sensedSignalToReadyRule ∈ agentRules := by
  simp [agentRules]

theorem readyToAwareRule_mem_agentRules :
    readyToAwareRule ∈ agentRules := by
  simp [agentRules]

theorem readyToAct_mem_availableRegion_grounded_budget2 :
    AgentQuery.readyToAct ∈
      availableRegion groundedQueryPerspective 2 Set.univ := by
  refine ⟨?_, ?_, by simp⟩
  · exact
      ⟨AgentSignal.external, by simp [groundedQueryPerspective],
        by simp [groundedQueryPerspective]⟩
  · simp [nearEurycosm, sublevelRegion, groundedQueryPerspective]

theorem awareReady_not_mem_availableRegion_grounded_budget2 :
    AgentQuery.awareReady ∉
      availableRegion groundedQueryPerspective 2 Set.univ := by
  intro h
  have hNear :
      AgentQuery.awareReady ∈ nearEurycosm groundedQueryPerspective 2 := by
    exact availableRegion_subset_nearEurycosm groundedQueryPerspective 2 Set.univ h
  simp [nearEurycosm, sublevelRegion, groundedQueryPerspective] at hNear

theorem sensedSignal_in_closure_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.sensedSignal ∈
      closureFromTrace agentEncoder agentFrontier agentRules σ := by
  exact
    seed_subset_closureFromTrace agentEncoder agentFrontier agentRules σ
      (sensedSignal_mem_traceSeed_of_nonempty hσ)

theorem readyToAct_in_closure_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.readyToAct ∈
      closureFromTrace agentEncoder agentFrontier agentRules σ := by
  have hprem := sensedSignal_in_closure_of_nonempty hσ
  exact
    leastRuleClosure_rule_closed
      (R := agentRules) (W := σ) (seed := traceSeed agentFrontier σ)
      (r := sensedSignalToReadyRule)
      sensedSignalToReadyRule_mem_agentRules hσ hprem

theorem awareReady_in_closure_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      closureFromTrace agentEncoder agentFrontier agentRules σ := by
  have hprem := readyToAct_in_closure_of_nonempty hσ
  exact
    leastRuleClosure_rule_closed
      (R := agentRules) (W := σ) (seed := traceSeed agentFrontier σ)
      (r := readyToAwareRule)
      readyToAwareRule_mem_agentRules hσ hprem

theorem awareReady_not_in_closure_of_empty :
    AgentQuery.awareReady ∉
      closureFromTrace agentEncoder agentFrontier agentRules (0 : Multiset AgentObservation) := by
  have hSub :
      closureFromTrace agentEncoder agentFrontier agentRules (0 : Multiset AgentObservation) ⊆
        (∅ : Set AgentQuery) := by
    exact
      leastRuleClosure_least_of_seed_and_rules
        (R := agentRules)
        (W := (0 : Multiset AgentObservation))
        (seed := traceSeed agentFrontier (0 : Multiset AgentObservation))
        (S := (∅ : Set AgentQuery))
        (by simp)
        (by
          intro r hr hside
          rcases hr with rfl | rfl <;> simp at hside)
  intro hmem
  exact hSub hmem

theorem readyToAct_in_availableClosure_grounded_budget2_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.readyToAct ∈
      availableClosureFromTrace
        agentEncoder agentFrontier agentRules σ groundedQueryPerspective 2 Set.univ := by
  exact ⟨readyToAct_in_closure_of_nonempty hσ, readyToAct_mem_availableRegion_grounded_budget2⟩

theorem awareReady_not_in_availableClosure_grounded_budget2
    {σ : Multiset AgentObservation} :
    AgentQuery.awareReady ∉
      availableClosureFromTrace
        agentEncoder agentFrontier agentRules σ groundedQueryPerspective 2 Set.univ := by
  intro h
  have hAvail :
      AgentQuery.awareReady ∈
        availableRegion groundedQueryPerspective 2 Set.univ := by
    exact
      availableClosureFromTrace_subset_availableRegion
        agentEncoder agentFrontier agentRules σ groundedQueryPerspective 2 Set.univ h
  exact awareReady_not_mem_availableRegion_grounded_budget2 hAvail

theorem closure_eq_availableClosure_expansive_budget3
    {σ : Multiset AgentObservation} :
    closureFromTrace agentEncoder agentFrontier agentRules σ =
      availableClosureFromTrace
        agentEncoder agentFrontier agentRules σ expansiveQueryPerspective 3 Set.univ := by
  apply
    closureFromTrace_eq_availableClosureFromTrace_of_subset_availableRegion
      agentEncoder agentFrontier agentRules σ expansiveQueryPerspective 3 Set.univ
  intro q _hq
  cases q <;> simp [availableRegion, observableUniverse, nearEurycosm,
    sublevelRegion, expansiveQueryPerspective, groundedQueryPerspective]

theorem awareReady_not_mem_availableRegionAt_regimeSensitive_empty_budget3 :
    AgentQuery.awareReady ∉
      availableRegionAt
        regimeSensitiveQueryPerspective (0 : Multiset AgentObservation) 3 Set.univ := by
  intro h
  have hObs :
      AgentQuery.awareReady ∈
        observableUniverseAt regimeSensitiveQueryPerspective (0 : Multiset AgentObservation) := by
    exact
      availableRegionAt_subset_observableUniverseAt
        regimeSensitiveQueryPerspective (0 : Multiset AgentObservation) 3 Set.univ h
  rcases hObs with ⟨s, hs, hreach⟩
  cases s <;> simp [freezePerspective, regimeSensitiveQueryPerspective] at hs hreach

theorem awareReady_in_availableRegionAt_regimeSensitive_nonempty_budget3
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      availableRegionAt regimeSensitiveQueryPerspective σ 3 Set.univ := by
  refine ⟨?_, ?_, by simp⟩
  · exact
      ⟨AgentSignal.introspection, by simp [freezePerspective, regimeSensitiveQueryPerspective, hσ],
        by simp [freezePerspective, regimeSensitiveQueryPerspective, hσ]⟩
  · simp [nearEurycosm, sublevelRegion,
      freezePerspective, regimeSensitiveQueryPerspective, groundedQueryPerspective]

theorem awareReady_in_availableCascade_expansive_budget3_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      availableCascadeFromTrace
        agentEncoder agentFrontier agentRules σ expansiveQueryPerspective 3 Set.univ
          (Fintype.card AgentQuery) := by
  have hClosure : AgentQuery.awareReady ∈
      closureFromTrace agentEncoder agentFrontier agentRules σ := by
    exact awareReady_in_closure_of_nonempty hσ
  have hAvailableClosure :
      AgentQuery.awareReady ∈
        availableClosureFromTrace
          agentEncoder agentFrontier agentRules σ expansiveQueryPerspective 3 Set.univ := by
    rw [← closure_eq_availableClosure_expansive_budget3 (σ := σ)]
    exact hClosure
  exact
    (mem_availableClosureFromTrace_iff_mem_availableCascade_card_of_finite
      agentEncoder agentFrontier agentRules σ expansiveQueryPerspective 3 Set.univ
      AgentQuery.awareReady).mp hAvailableClosure

theorem stateAvailableClosure_eq_frozenAvailableClosure_regimeSensitive
    (σ : Multiset AgentObservation) :
    stateAvailableClosureFromTrace
      agentEncoder agentFrontier agentRules σ regimeSensitiveQueryPerspective 3 Set.univ =
        availableClosureFromTrace
          agentEncoder agentFrontier agentRules σ
            (freezePerspective regimeSensitiveQueryPerspective σ) 3 Set.univ := by
  rfl

theorem awareReady_in_stateAvailableClosure_regimeSensitive_budget3_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      stateAvailableClosureFromTrace
        agentEncoder agentFrontier agentRules σ regimeSensitiveQueryPerspective 3 Set.univ := by
  exact
    ⟨awareReady_in_closure_of_nonempty hσ,
      awareReady_in_availableRegionAt_regimeSensitive_nonempty_budget3 hσ⟩

theorem awareReady_not_in_stateAvailableClosure_regimeSensitive_budget3_of_empty :
    AgentQuery.awareReady ∉
      stateAvailableClosureFromTrace
        agentEncoder agentFrontier agentRules
          (0 : Multiset AgentObservation) regimeSensitiveQueryPerspective 3 Set.univ := by
  intro h
  have hAvail :
      AgentQuery.awareReady ∈
        availableRegionAt
          regimeSensitiveQueryPerspective (0 : Multiset AgentObservation) 3 Set.univ := by
    exact
      stateAvailableClosureFromTrace_subset_availableRegionAt
        agentEncoder agentFrontier agentRules
        (0 : Multiset AgentObservation) regimeSensitiveQueryPerspective 3 Set.univ h
  exact awareReady_not_mem_availableRegionAt_regimeSensitive_empty_budget3 hAvail

theorem awareReady_in_stateAvailableCascade_regimeSensitive_budget3_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      stateAvailableCascadeFromTrace
        agentEncoder agentFrontier agentRules σ regimeSensitiveQueryPerspective 3 Set.univ
          (Fintype.card AgentQuery) := by
  exact
    (mem_stateAvailableClosureFromTrace_iff_mem_stateAvailableCascade_card_of_finite
      agentEncoder agentFrontier agentRules σ regimeSensitiveQueryPerspective 3 Set.univ
      AgentQuery.awareReady).mp
      (awareReady_in_stateAvailableClosure_regimeSensitive_budget3_of_nonempty hσ)

theorem readyToAct_in_stagedClosure_stage1_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.readyToAct ∈
      stagedClosureFromTrace agentEncoder agentFrontier agentRules σ agentQueryStageView 1 := by
  exact ⟨readyToAct_in_closure_of_nonempty hσ, by simp [agentQueryStageView, groundedQueryPerspective]⟩

theorem awareReady_not_in_stagedClosure_stage1
    {σ : Multiset AgentObservation} :
    AgentQuery.awareReady ∉
      stagedClosureFromTrace agentEncoder agentFrontier agentRules σ agentQueryStageView 1 := by
  intro h
  have hStage :
      AgentQuery.awareReady ∈ agentQueryStageView.region 1 := by
    exact stagedClosureFromTrace_subset_region
      agentEncoder agentFrontier agentRules σ agentQueryStageView 1 h
  simp [agentQueryStageView, groundedQueryPerspective] at hStage

theorem awareReady_in_stagedClosure_stage2_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      stagedClosureFromTrace agentEncoder agentFrontier agentRules σ agentQueryStageView 2 := by
  exact ⟨awareReady_in_closure_of_nonempty hσ, by simp [agentQueryStageView, groundedQueryPerspective]⟩

theorem awareReady_in_stagedCascade_stage2_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
      stagedCascadeFromTrace agentEncoder agentFrontier agentRules σ agentQueryStageView 2
        (Fintype.card AgentQuery) := by
  exact
    (mem_stagedClosureFromTrace_iff_mem_stagedCascade_card_of_finite
      agentEncoder agentFrontier agentRules σ agentQueryStageView 2
      AgentQuery.awareReady).mp
      (awareReady_in_stagedClosure_stage2_of_nonempty hσ)

/-- Golden PoC:
nonempty observation traces give bounded Hyperseed discovery of a self-aware
query, and the underlying induced WM state is certifiably nontrivial. -/
theorem selfAware_golden_poc_of_nonempty
    {σ : Multiset AgentObservation}
    (hσ : σ ≠ 0) :
    AgentQuery.awareReady ∈
        closureFromTrace agentEncoder agentFrontier agentRules σ ∧
      AgentQuery.awareReady ∈
        cascadeFromTrace agentEncoder agentFrontier agentRules σ (Fintype.card AgentQuery) ∧
      AdditiveWorldModel.queryObservationCount
          (State := Multiset AgentObservation) (Query := AgentQuery) (Ev := BinaryEvidence)
          σ AgentQuery.awareReady ≠ 0 ∧
      (σ + σ : Multiset AgentObservation) ≠ σ := by
  have hClosure := awareReady_in_closure_of_nonempty hσ
  have hCascade :
      AgentQuery.awareReady ∈
        cascadeFromTrace agentEncoder agentFrontier agentRules σ (Fintype.card AgentQuery) := by
    exact
      (mem_closureFromTrace_iff_mem_cascade_card_of_finite
        agentEncoder agentFrontier agentRules σ AgentQuery.awareReady).mp hClosure
  have hNontrivial :=
    wm_nonempty_implies_nontrivial
      (S := agentEncoder) agentEncoder_unitObservation hσ AgentQuery.awareReady
  exact ⟨hClosure, hCascade, hNontrivial.1, hNontrivial.2⟩

/-- Trivial converse packaging for the same PoC fixture:
empty observation traces are exactly the count-zero / revision-idempotent case. -/
theorem selfAware_triviality_iff
    (σ : Multiset AgentObservation) :
    letI : AdditiveWorldModel (Multiset AgentObservation) AgentQuery BinaryEvidence :=
      agentEncoder.inducedWorldModel
    σ = 0 ↔
      AdditiveWorldModel.queryObservationCount
          (State := Multiset AgentObservation) (Query := AgentQuery) (Ev := BinaryEvidence)
          σ AgentQuery.awareReady = 0 ∧
      (σ + σ : Multiset AgentObservation) = σ := by
  let : AdditiveWorldModel (Multiset AgentObservation) AgentQuery BinaryEvidence :=
    agentEncoder.inducedWorldModel
  constructor
  · intro hσ
    constructor
    · exact
        (queryObservationCount_inducedWorldModel_eq_zero_iff_empty_of_unit
          (S := agentEncoder) agentEncoder_unitObservation σ AgentQuery.awareReady).2 hσ
    · simp [hσ]
  · intro h
    exact
      (revision_idempotent_inducedWorldModel_iff_empty_of_unit
        (S := agentEncoder) agentEncoder_unitObservation σ AgentQuery.awareReady).1 h.2

/-! ## Observing inference versus restricting its premises -/

namespace VisibleInference

def localRegion : Set AgentQuery := {.sensedSignal, .readyToAct}
def terminalRegion : Set AgentQuery := {.awareReady}

theorem local_backward_closed (σ : Multiset AgentObservation) :
    BackwardClosedAt agentRules σ localRegion := by
  intro r hr _ visible
  rcases hr with rfl | rfl <;> simp_all [localRegion]

theorem local_rounds (σ : Multiset AgentObservation) (seed : Set AgentQuery) (n : ℕ) :
    immediateIter agentRules σ seed n ∩ localRegion =
      immediateIter (visibleRules agentRules localRegion) σ (seed ∩ localRegion) n :=
  immediateIter_inter_visible _ _ _ (local_backward_closed σ) seed n

theorem local_closure (σ : Multiset AgentObservation) (seed : Set AgentQuery) :
    leastRuleClosure agentRules σ seed ∩ localRegion =
      leastRuleClosure (visibleRules agentRules localRegion) σ (seed ∩ localRegion) :=
  leastRuleClosure_inter_visible _ _ _ (local_backward_closed σ) seed

/-- Forward closure does not prevent a hidden premise from implying a visible fact. -/
theorem terminal_forward_closed (σ : Multiset AgentObservation) :
    ∀ r ∈ agentRules, r.side σ → r.premise ∈ terminalRegion → r.conclusion ∈ terminalRegion := by
  intro r hr _ premise
  rcases hr with rfl | rfl <;> simp [terminalRegion] at premise

theorem terminal_not_backward_closed {σ : Multiset AgentObservation} (active : σ ≠ 0) :
    ¬ BackwardClosedAt agentRules σ terminalRegion := by
  intro closed
  have impossible := closed readyToAwareRule readyToAwareRule_mem_agentRules active (by simp [terminalRegion])
  simp [terminalRegion] at impossible

theorem terminal_backward_closed_at_empty : BackwardClosedAt agentRules 0 terminalRegion := by
  intro r hr active _
  rcases hr with rfl | rfl <;> simp at active

theorem hidden_premise_loses_visible_conclusion {σ : Multiset AgentObservation} (active : σ ≠ 0) :
    AgentQuery.awareReady ∈ leastRuleClosure agentRules σ {.readyToAct} ∩ terminalRegion ∧
      AgentQuery.awareReady ∉ leastRuleClosure (visibleRules agentRules terminalRegion) σ
        ({.readyToAct} ∩ terminalRegion) := by
  constructor
  · exact ⟨leastRuleClosure_rule_closed agentRules σ _ readyToAwareRule_mem_agentRules active
      (seed_subset_leastRuleClosure _ _ _ (by simp)), by simp [terminalRegion]⟩
  · have empty : ({AgentQuery.readyToAct} : Set AgentQuery) ∩ terminalRegion = ∅ := by
      ext q; cases q <;> simp [terminalRegion]
    rw [empty, leastRuleClosure_empty]
    exact fun h => h

theorem activation_changes_certificate :
    BackwardClosedAt agentRules 0 terminalRegion ∧
      ¬ BackwardClosedAt agentRules {AgentObservation.pulse} terminalRegion :=
  ⟨terminal_backward_closed_at_empty, terminal_not_backward_closed (by simp)⟩

theorem grounded_backward_closed (σ : Multiset AgentObservation) :
    BackwardClosedAt agentRules σ (availableRegion groundedQueryPerspective 2 Set.univ) := by
  intro r hr _ _
  rcases hr with rfl | rfl <;>
    simp [availableRegion, observableUniverse, nearEurycosm, sublevelRegion, groundedQueryPerspective]

theorem staged_backward_closed (σ : Multiset AgentObservation) :
    BackwardClosedAt agentRules σ (agentQueryStageView.region 1) := by
  intro r hr _ _
  rcases hr with rfl | rfl <;> simp [agentQueryStageView, groundedQueryPerspective]

theorem regime_backward_closed (σ : Multiset AgentObservation) :
    BackwardClosedAt agentRules σ (availableRegionAt regimeSensitiveQueryPerspective σ 3 Set.univ) := by
  intro r hr active _
  rcases hr with rfl | rfl
  all_goals
    change σ ≠ 0 at active
    simp [availableRegionAt, availableRegion, observableUniverse, nearEurycosm, sublevelRegion,
      freezePerspective, regimeSensitiveQueryPerspective, groundedQueryPerspective, active]

theorem grounded_execution (σ : Multiset AgentObservation) :
    availableClosureFromTrace agentEncoder agentFrontier agentRules σ groundedQueryPerspective 2 Set.univ =
      leastRuleClosure (visibleRules agentRules (availableRegion groundedQueryPerspective 2 Set.univ)) σ
        (traceSeed agentFrontier σ ∩ availableRegion groundedQueryPerspective 2 Set.univ) :=
  closureFromTrace_inter_visible _ _ _ _ _ (grounded_backward_closed σ)

theorem staged_execution (σ : Multiset AgentObservation) :
    stagedClosureFromTrace agentEncoder agentFrontier agentRules σ agentQueryStageView 1 =
      leastRuleClosure (visibleRules agentRules (agentQueryStageView.region 1)) σ
        (traceSeed agentFrontier σ ∩ agentQueryStageView.region 1) :=
  closureFromTrace_inter_visible _ _ _ _ _ (staged_backward_closed σ)

theorem regime_execution (σ : Multiset AgentObservation) :
    stateAvailableClosureFromTrace agentEncoder agentFrontier agentRules σ
      regimeSensitiveQueryPerspective 3 Set.univ =
      leastRuleClosure (visibleRules agentRules
        (availableRegionAt regimeSensitiveQueryPerspective σ 3 Set.univ)) σ
        (traceSeed agentFrontier σ ∩ availableRegionAt regimeSensitiveQueryPerspective σ 3 Set.univ) :=
  closureFromTrace_inter_visible _ _ _ _ _ (regime_backward_closed σ)

end VisibleInference

end Mettapedia.Hyperseed.Regression
