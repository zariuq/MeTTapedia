module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Basis
public import Mettapedia.Languages.MeTTa.TransformQuantifiers
public import Mettapedia.GSLT.Core.RegionQueries
public import Mettapedia.Languages.MeTTa.GradedWhere
public import Mettapedia.GSLT.LanguageDef.AuthoritativeMAMActivationProtocol
public import Mettapedia.GSLT.Coordination.ReplicaMerge
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.GSLTCompilation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.IndGSLTLifting

/-!
# MeTTa-IL (= GSLT-IL): Canonical Mathematical Core and Fail-Closed MAM Admission

This module defines the static classification and fail-closed admission gate
(`admitMeTTaIL?`) for MeTTa-IL (= GSLT-IL) targeting the eight execution regions
(`R0_Pure`–`R7_OptInForeign`) of the MeTTa Abstract Machine (MAM), and proves
end-to-end semantic soundness theorems connecting admitted items directly to the
underlying operational models:

1. **Six Operational Planes, Eight MAM Regions, and Non-Shadowing Guards (Section 1)**:
   `Plane`, `MAMRegion`, `MeTTaILItem`, `diagnoseMeTTaIL`, and proof-carrying
   `admitMeTTaIL?` with nine fail-closed guards (quotation erasure, active
   execution of non-active returns, non-selective eager pruning, unsealed
   negation via `requiresSealing`, `all`/`every` linear take conflicts,
   cancelling rings in monotone spaces, `R5_ProofDAG` shadowing/multiplicity
   safety, `R6_ParallelFork` safety, and opt-in foreign gating). Proves
   surjectivity of `primaryPlane` across all six planes on admitted items.
2. **Coupled Static + Runtime Activation Admission (Section 2)**:
   `admitMeTTaILWithActivation?` couples `admitMeTTaIL?` with
   `AuthoritativeMAMActivationProtocol.admitActivation?` via the region-dependent
   compatibility predicate `regionCompatibleWithCandidate`, proving that `R0_Pure`
   jointly admitted activations have at most one decoded continuation occurrence
   and zero uncommitted rollback trail entries, and rejecting incompatible pairs
   even when each side is individually valid.
3. **Quotation-vs-Execution Polarity & `RuleSyntax.Transition` Simulation (Section 3)**:
   Closed-continuation polarity core (`PolarityTerm`) with hole instantiation
   `instHole` and deterministic small-step reduction `PolarityStep`. Proves the
   four-case behavioral separation on `(* $k)`, `$k`, `(@ $k)`, `(* (@ $k))`,
   a general impossibility theorem for any `@`- or `*`-stripping erasure,
   soundness of `admitMeTTaIL?` for `QuoteLowering.lower`, and a structural
   compilation `compilePolarity` into `GSLTCompilation`'s `RuleSyntax.Transition`
   proving quoted inertness (`quoted_rule_inert`) and 1-step activation
   simulation under `hoActivationProgram`.
4. **Selective `CommSemiring` Pruning Over `GradedWhere.gmatch` (Section 4)**:
   Constructs the tropical `CommSemiring MaxNat` (`max`, `0`, `*`, `1`), proves
   exact additivity of upward-closed pruning over any selective commutative
   monoid (`selective_prune_additive`), couples `admitMeTTaIL?` to `GradedWhere.gmatch`
   via `SemiringWitness`, and proves both the `(3, 4, 5)` `ℕ`-`gmatch` counterexample
   and fail-closed refusal of eager pruning for any `ℕ`-witnessed item.
5. **Commits, Quantifiers, Proof-DAG Queries, and CALM Merge (Section 5)**:
   Extracts `MeTTaILItem` directly from real `OccurrenceCommits.Commit` values
   (`extractCommitItem`) and `TransformQuantifiers.Footprints` (`extractQuantifierItem`),
   proving end-to-end: (a) `R2_MonotoneFixpoint`-admitted commits satisfy
   `c.Monotone` and commute serially across every permutation via
   `ReplicaMerge.monotone_merge_legal`; (b) `R0`/`R1`/`R2`-admitted take-free
   commits cannot encode consuming `R3` commits (`not_encodes_of_takeFree`);
   (c) `every`/`all`-admitted footprints are enabled and functional; and
   (d) `R5_ProofDAG` multiplicity preservation requires factoring through
   `RegionQueries.collectQuery` rather than idempotent predicate queries.
6. **Staged `Ind(GSLT)` Authority Extraction & Lifting (Section 6)**:
   Extracts `MeTTaILItem` from real `StageAuthority D i k` witnesses carrying
   `IndStageSystem` and `ConeSealedFrom`, proving that admitted positive items
   lift compactly (`ind_positive_compactness`), admitted sealing-requiring items
   lift via `ind_cone_sealed_lifting`, and unsealed items are refused fail-closed
   alongside the two-stage refutation on `unsealedIndSystem`.
7. **Positive (`R0`–`R7`) & Negative Separating Controls (Section 7)**:
   Kernel-verified positive controls for every region and negative controls for
   every refusal guard, including shadowing exploits, cancelling monotone spaces,
   region/activation incompatibility, real commit double-takes/write-skew, and
   `takers` `every`-conflict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILCore

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Mettapedia.Languages.MeTTa.TransformQuantifiers
open Mettapedia.GSLT.Core.RegionQueries
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra
open Mettapedia.Languages.MeTTa.GradedWhere
open Mettapedia.GSLT.LanguageDef.AuthoritativeMAMActivationProtocol
open Mettapedia.GSLT.Coordination.ReplicaMerge
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.GSLTCompilation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.IndGSLTLifting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteHOCompilation.ChurchFrameFiniteHO

/-! ## Section 1: Six Operational Planes, Eight MAM Regions, and Fail-Closed Admission -/

/-- The six operational planes of MeTTa-IL (= GSLT-IL). -/
inductive Plane where
  | termAndBinder
  | spaceAndCommit
  | quantifierAndQuery
  | reflectionAndPolarity
  | gradingAndSelection
  | stageAndCoordination
  deriving DecidableEq, Repr

/-- The eight execution regions of the MeTTa Abstract Machine (MAM). -/
inductive MAMRegion where
  | R0_Pure
  | R1_Relational
  | R2_MonotoneFixpoint
  | R3_AtomicTransform
  | R4_HOBinderSealed
  | R5_ProofDAG
  | R6_ParallelFork
  | R7_OptInForeign
  deriving DecidableEq, Repr

/-- Space interaction discipline of a MeTTa-IL item. -/
inductive SpaceEffect where
  | pureReadFree
  | readOnlyQuery
  | monotoneGrow
  | linearTakeCommit
  deriving DecidableEq, Repr

/-- Quantifier discipline of a MeTTa-IL rule or transform. -/
inductive QuantifierKind where
  | deterministic
  | eachQuant
  | everyAllQuant
  | uniqueQuant
  deriving DecidableEq, Repr

/-- Authored quotation/execution polarity of a rule right-hand side. -/
inductive QuotePolarity where
  | bareReturn    -- `$k`
  | activeExec    -- `(* $k)`
  | quotedValue   -- `(@ $k)`
  | execOfQuoted  -- `(* (@ $k))`
  deriving DecidableEq, Repr

/-- Proposed lowering strategy for `@`/`*` quotation polarity. -/
inductive QuoteLowering where
  | preservePolarity
  | stripQuotation
  | executeQuotedAsActive
  deriving DecidableEq, Repr

/-- Scoped negation (`absent` / predicate query) authority across `Ind(GSLT)` stages. -/
inductive NegationMode where
  | noNegation
  | sealedAbsent
  | unsealedAbsent
  deriving DecidableEq, Repr

/-- Graded `where`-clause reading and pruning strategy. -/
inductive GradingPolicy where
  | ungraded
  | pointwiseGuard
  | deferredSumPruning
  | eagerPreSumPruning
  deriving DecidableEq, Repr

/-- Algebraic class of the grading semiring `K`. -/
inductive SemiringClass where
  | booleanOrSelective
  | additiveCounting
  | cancellingRing
  deriving DecidableEq, Repr

/-- Semantic descriptor of a candidate MeTTa-IL item submitted for MAM admission. -/
structure MeTTaILItem where
  spaceEffect : SpaceEffect := .pureReadFree
  quantifier : QuantifierKind := .deterministic
  hasLinearConflictInAll : Bool := false
  rhsPolarity : QuotePolarity := .bareReturn
  lowering : QuoteLowering := .preservePolarity
  hasHOBinderOrReflection : Bool := false
  negation : NegationMode := .noNegation
  grading : GradingPolicy := .ungraded
  semiring : SemiringClass := .booleanOrSelective
  retainsProofIdentity : Bool := false
  parallelForkIndependent : Bool := false
  needsForeignSearch : Bool := false
  explicitOptInForeign : Bool := false
  deriving DecidableEq, Repr

/-- Active sealing requirement: any non-positive negation mode requires stage sealing. -/
def MeTTaILItem.requiresSealing (item : MeTTaILItem) : Bool :=
  item.negation != .noNegation

/-- Features incompatible with `R5_ProofDAG` (cannot shadow destructive takes, reflection,
negation, eager multiplicity-dropping pruning, or cancelling rings). Note: `deferredSumPruning`
is permitted because it leaves the recorded proof DAG intact and applies only at final readout. -/
def MeTTaILItem.hasProofDAGConflict (item : MeTTaILItem) : Bool :=
  item.spaceEffect == .linearTakeCommit ||
  item.quantifier == .everyAllQuant ||
  item.quantifier == .uniqueQuant ||
  item.hasHOBinderOrReflection ||
  item.rhsPolarity != .bareReturn ||
  item.negation != .noNegation ||
  item.grading == .eagerPreSumPruning ||
  item.semiring == .cancellingRing

/-- Features incompatible with `R6_ParallelFork` (cannot shadow destructive takes, negation,
`unique`/`every`, cancelling rings, HO reflection, or `R5_ProofDAG`). -/
def MeTTaILItem.hasParallelForkConflict (item : MeTTaILItem) : Bool :=
  item.spaceEffect == .linearTakeCommit ||
  item.negation != .noNegation ||
  item.quantifier == .uniqueQuant ||
  item.quantifier == .everyAllQuant ||
  item.semiring == .cancellingRing ||
  item.hasHOBinderOrReflection ||
  item.rhsPolarity != .bareReturn ||
  item.retainsProofIdentity

/-- Exact fail-closed rejection causes diagnosed at MeTTa-IL admission. -/
inductive RejectionReason where
  | quotationErasureUnsound
  | quotedReturnExecutedAsActive
  | nonSelectiveEagerPruning
  | unsealedNegationRequiresSealing
  | linearConflictInAllGroup
  | cancellingRingBreaksMonotonicity
  | proofDAGIncompatible
  | parallelForkUnsafe
  | foreignSearchNotOptedIn
  deriving DecidableEq, Repr

/-- Deterministic classification of a valid MeTTa-IL item into its MAM execution region. -/
def classifyRegion (item : MeTTaILItem) : MAMRegion :=
  if item.needsForeignSearch then .R7_OptInForeign
  else if item.retainsProofIdentity then .R5_ProofDAG
  else if item.parallelForkIndependent then .R6_ParallelFork
  else if item.hasHOBinderOrReflection || item.negation == .sealedAbsent ||
      item.rhsPolarity != .bareReturn then .R4_HOBinderSealed
  else if item.spaceEffect == .linearTakeCommit ||
      item.quantifier == .everyAllQuant ||
      item.quantifier == .uniqueQuant then .R3_AtomicTransform
  else if item.spaceEffect == .monotoneGrow then .R2_MonotoneFixpoint
  else if item.spaceEffect == .readOnlyQuery ||
      item.quantifier == .eachQuant ||
      item.grading != .ungraded then .R1_Relational
  else .R0_Pure

/-- Governing operational plane of a MeTTa-IL item (surjective across all six planes). -/
def MeTTaILItem.primaryPlane (item : MeTTaILItem) : Plane :=
  match classifyRegion item with
  | .R0_Pure => .termAndBinder
  | .R1_Relational =>
      if item.grading != .ungraded then .gradingAndSelection else .quantifierAndQuery
  | .R2_MonotoneFixpoint => .stageAndCoordination
  | .R3_AtomicTransform => .spaceAndCommit
  | .R4_HOBinderSealed => .reflectionAndPolarity
  | .R5_ProofDAG => .stageAndCoordination
  | .R6_ParallelFork => .stageAndCoordination
  | .R7_OptInForeign => .quantifierAndQuery

/-- Total diagnostic admission checker returning the exact `RejectionReason` on any
violation, or `Except.ok (classifyRegion item)` when all nine guards hold. -/
def diagnoseMeTTaIL (item : MeTTaILItem) : Except RejectionReason MAMRegion :=
  if item.lowering == .stripQuotation then
    .error .quotationErasureUnsound
  else if item.lowering == .executeQuotedAsActive && item.rhsPolarity != .activeExec then
    .error .quotedReturnExecutedAsActive
  else if item.grading == .eagerPreSumPruning && item.semiring != .booleanOrSelective then
    .error .nonSelectiveEagerPruning
  else if item.requiresSealing && item.negation != .sealedAbsent then
    .error .unsealedNegationRequiresSealing
  else if item.quantifier == .everyAllQuant && item.hasLinearConflictInAll then
    .error .linearConflictInAllGroup
  else if item.spaceEffect == .monotoneGrow && item.semiring == .cancellingRing then
    .error .cancellingRingBreaksMonotonicity
  else if item.retainsProofIdentity && item.hasProofDAGConflict then
    .error .proofDAGIncompatible
  else if item.parallelForkIndependent && item.hasParallelForkConflict then
    .error .parallelForkUnsafe
  else if item.needsForeignSearch && !item.explicitOptInForeign then
    .error .foreignSearchNotOptedIn
  else
    .ok (classifyRegion item)

/-- Proof-carrying admission evidence indexed by the exact candidate `MeTTaILItem`. -/
structure AdmittedMeTTaIL (item : MeTTaILItem) where
  region : MAMRegion
  regionExact : region = classifyRegion item
  noQuotationErasure : item.lowering ≠ .stripQuotation
  polarityConsistent :
    item.lowering = .executeQuotedAsActive → item.rhsPolarity = .activeExec
  pruningSelective :
    item.grading = .eagerPreSumPruning → item.semiring = .booleanOrSelective
  sealingSatisfied : item.requiresSealing = true → item.negation = .sealedAbsent
  allConflictFree :
    item.quantifier = .everyAllQuant → item.hasLinearConflictInAll = false
  monotoneNonCancelling :
    item.spaceEffect = .monotoneGrow → item.semiring ≠ .cancellingRing
  proofDAGSound :
    item.retainsProofIdentity = true → item.hasProofDAGConflict = false
  parallelForkSound :
    item.parallelForkIndependent = true → item.hasParallelForkConflict = false
  foreignOptedIn :
    item.needsForeignSearch = true → item.explicitOptInForeign = true

/-- **Fail-closed MeTTa-IL admission (`admitMeTTaIL?`)**: checks all nine semantic guards
decidably and returns proof-carrying `AdmittedMeTTaIL item` evidence iff all hold. -/
def admitMeTTaIL? (item : MeTTaILItem) : Option (AdmittedMeTTaIL item) :=
  if h1 : item.lowering ≠ .stripQuotation then
    if h2 : item.lowering = .executeQuotedAsActive → item.rhsPolarity = .activeExec then
      if h3 : item.grading = .eagerPreSumPruning → item.semiring = .booleanOrSelective then
        if h4 : item.requiresSealing = true → item.negation = .sealedAbsent then
          if h5 : item.quantifier = .everyAllQuant → item.hasLinearConflictInAll = false then
            if h6 : item.spaceEffect = .monotoneGrow → item.semiring ≠ .cancellingRing then
              if h7 : item.retainsProofIdentity = true → item.hasProofDAGConflict = false then
                if h8 : item.parallelForkIndependent = true → item.hasParallelForkConflict = false then
                  if h9 : item.needsForeignSearch = true → item.explicitOptInForeign = true then
                    some
                      { region := classifyRegion item
                        regionExact := rfl
                        noQuotationErasure := h1
                        polarityConsistent := h2
                        pruningSelective := h3
                        sealingSatisfied := h4
                        allConflictFree := h5
                        monotoneNonCancelling := h6
                        proofDAGSound := h7
                        parallelForkSound := h8
                        foreignOptedIn := h9 }
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

/-- `diagnoseMeTTaIL` succeeds with `r` iff `admitMeTTaIL?` admits `item` into `r`. -/
theorem diagnoseMeTTaIL_ok_iff_admit (item : MeTTaILItem) (r : MAMRegion) :
    diagnoseMeTTaIL item = .ok r ↔
      ∃ adm : AdmittedMeTTaIL item, admitMeTTaIL? item = some adm ∧ adm.region = r := by
  constructor
  · intro hOk
    unfold diagnoseMeTTaIL at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    have p1 : item.lowering ≠ .stripQuotation := fun h => h1 (by simp [h])
    have p2 : item.lowering = .executeQuotedAsActive → item.rhsPolarity = .activeExec := by
      intro hL; by_contra hP; exact h2 (by simp [hL, hP])
    have p3 : item.grading = .eagerPreSumPruning → item.semiring = .booleanOrSelective := by
      intro hG; by_contra hS; exact h3 (by simp [hG, hS])
    have p4 : item.requiresSealing = true → item.negation = .sealedAbsent := by
      intro hReq; by_contra hN; exact h4 (by simp [hReq, hN])
    have p5 : item.quantifier = .everyAllQuant → item.hasLinearConflictInAll = false := by
      intro hQ; cases hC : item.hasLinearConflictInAll
      · rfl
      · exact False.elim (h5 (by simp [hQ, hC]))
    have p6 : item.spaceEffect = .monotoneGrow → item.semiring ≠ .cancellingRing := by
      intro hM hS; exact h6 (by simp [hM, hS])
    have p7 : item.retainsProofIdentity = true → item.hasProofDAGConflict = false := by
      intro hP; cases hC : item.hasProofDAGConflict
      · rfl
      · exact False.elim (h7 (by simp [hP, hC]))
    have p8 : item.parallelForkIndependent = true → item.hasParallelForkConflict = false := by
      intro hP; cases hC : item.hasParallelForkConflict
      · rfl
      · exact False.elim (h8 (by simp [hP, hC]))
    have p9 : item.needsForeignSearch = true → item.explicitOptInForeign = true := by
      intro hN; cases hE : item.explicitOptInForeign
      · exact False.elim (h9 (by simp [hN, hE]))
      · rfl
    refine ⟨{ region := classifyRegion item, regionExact := rfl,
              noQuotationErasure := p1, polarityConsistent := p2,
              pruningSelective := p3, sealingSatisfied := p4,
              allConflictFree := p5, monotoneNonCancelling := p6,
              proofDAGSound := p7, parallelForkSound := p8,
              foreignOptedIn := p9 }, ?_, Except.ok.inj hOk⟩
    unfold admitMeTTaIL?
    rw [dite_eq_left_of_eq_true (eq_true p1), dite_eq_left_of_eq_true (eq_true p2),
        dite_eq_left_of_eq_true (eq_true p3), dite_eq_left_of_eq_true (eq_true p4),
        dite_eq_left_of_eq_true (eq_true p5), dite_eq_left_of_eq_true (eq_true p6),
        dite_eq_left_of_eq_true (eq_true p7), dite_eq_left_of_eq_true (eq_true p8),
        dite_eq_left_of_eq_true (eq_true p9)]
  · rintro ⟨adm, _, rfl⟩
    have b1 : (item.lowering == .stripQuotation) = false := beq_false_of_ne adm.noQuotationErasure
    have b2 : (item.lowering == .executeQuotedAsActive && item.rhsPolarity != .activeExec) = false := by
      by_cases hL : item.lowering = .executeQuotedAsActive
      · simp [hL, adm.polarityConsistent hL]
      · simp [beq_false_of_ne hL]
    have b3 : (item.grading == .eagerPreSumPruning && item.semiring != .booleanOrSelective) = false := by
      by_cases hG : item.grading = .eagerPreSumPruning
      · simp [hG, adm.pruningSelective hG]
      · simp [beq_false_of_ne hG]
    have b4 : (item.requiresSealing && item.negation != .sealedAbsent) = false := by
      by_cases hR : item.requiresSealing = true
      · simp [hR, adm.sealingSatisfied hR]
      · simp [Bool.eq_false_iff.mpr hR]
    have b5 : (item.quantifier == .everyAllQuant && item.hasLinearConflictInAll) = false := by
      by_cases hQ : item.quantifier = .everyAllQuant
      · simp [hQ, adm.allConflictFree hQ]
      · simp [beq_false_of_ne hQ]
    have b6 : (item.spaceEffect == .monotoneGrow && item.semiring == .cancellingRing) = false := by
      by_cases hM : item.spaceEffect = .monotoneGrow
      · simp [hM, beq_false_of_ne (adm.monotoneNonCancelling hM)]
      · simp [beq_false_of_ne hM]
    have b7 : (item.retainsProofIdentity && item.hasProofDAGConflict) = false := by
      by_cases hP : item.retainsProofIdentity = true
      · simp [hP, adm.proofDAGSound hP]
      · simp [Bool.eq_false_iff.mpr hP]
    have b8 : (item.parallelForkIndependent && item.hasParallelForkConflict) = false := by
      by_cases hP : item.parallelForkIndependent = true
      · simp [hP, adm.parallelForkSound hP]
      · simp [Bool.eq_false_iff.mpr hP]
    have b9 : (item.needsForeignSearch && !item.explicitOptInForeign) = false := by
      by_cases hN : item.needsForeignSearch = true
      · simp [hN, adm.foreignOptedIn hN]
      · simp [Bool.eq_false_iff.mpr hN]
    simp only [diagnoseMeTTaIL, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      Bool.false_eq_true, ↓reduceIte, adm.regionExact]

/-- Any diagnostic error guarantees fail-closed `none` from `admitMeTTaIL?`. -/
theorem admitMeTTaIL?_eq_none_of_diagnose_error (item : MeTTaILItem) (err : RejectionReason)
    (hErr : diagnoseMeTTaIL item = .error err) :
    admitMeTTaIL? item = none := by
  cases hAdm : admitMeTTaIL? item with
  | none => rfl
  | some adm =>
      have hOk := (diagnoseMeTTaIL_ok_iff_admit item adm.region).mpr ⟨adm, hAdm, rfl⟩
      rw [hErr] at hOk
      cases hOk

/-- **Opt-In Foreign Boundary**: `R7_OptInForeign` is assigned ONLY when BOTH foreign
search is requested AND explicit opt-in is granted. -/
theorem admitMeTTaIL?_R7_requires_optIn (item : MeTTaILItem)
    (adm : AdmittedMeTTaIL item) (hR7 : adm.region = .R7_OptInForeign) :
    item.explicitOptInForeign = true ∧ item.needsForeignSearch = true := by
  have hClass : classifyRegion item = .R7_OptInForeign := adm.regionExact.symm.trans hR7
  have hNeeds : item.needsForeignSearch = true := by
    by_contra hFalse
    have hF : item.needsForeignSearch = false := Bool.eq_false_iff.mpr hFalse
    unfold classifyRegion at hClass
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hClass
    repeat (split at hClass <;> try cases hClass)
  exact ⟨adm.foreignOptedIn hNeeds, hNeeds⟩

/-- Without explicit opt-in, `admitMeTTaIL?` NEVER assigns `R7_OptInForeign`. -/
theorem admitMeTTaIL?_never_R7_without_optIn (item : MeTTaILItem)
    (hNoOpt : item.explicitOptInForeign = false) (adm : AdmittedMeTTaIL item) :
    adm.region ≠ .R7_OptInForeign := by
  intro hR7
  have hOpt := (admitMeTTaIL?_R7_requires_optIn item adm hR7).1
  rw [hNoOpt] at hOpt
  cases hOpt

/-- **Strict `R2_MonotoneFixpoint` Soundness Invariants**: any item admitted into
`R2_MonotoneFixpoint` is take-free monotone growth, negation-free, free of non-monotone
`every`/`unique` quantifiers, non-cancelling, and native (non-foreign). -/
theorem admitMeTTaIL?_R2_guarantees_monotone (item : MeTTaILItem)
    (adm : AdmittedMeTTaIL item) (hR2 : adm.region = .R2_MonotoneFixpoint) :
    item.spaceEffect = .monotoneGrow ∧
    item.negation = .noNegation ∧
    item.quantifier ≠ .everyAllQuant ∧
    item.quantifier ≠ .uniqueQuant ∧
    item.semiring ≠ .cancellingRing ∧
    item.needsForeignSearch = false := by
  have hClass : classifyRegion item = .R2_MonotoneFixpoint := adm.regionExact.symm.trans hR2
  unfold classifyRegion at hClass
  split at hClass; · cases hClass
  next hNfs =>
    split at hClass; · cases hClass
    split at hClass; · cases hClass
    split at hClass; · cases hClass
    next hHO =>
      split at hClass; · cases hClass
      next hTake =>
        split at hClass
        · next hMono =>
          have hNfsF : item.needsForeignSearch = false := Bool.eq_false_iff.mpr hNfs
          have hSeEq : item.spaceEffect = .monotoneGrow := beq_iff_eq.mp hMono
          have hNegEq : item.negation = .noNegation := by
            cases hN : item.negation
            · rfl
            · exact False.elim (hHO (by simp [hN]))
            · have hSealed := adm.sealingSatisfied (by simp [MeTTaILItem.requiresSealing, hN])
              rw [hN] at hSealed; cases hSealed
          have hQNotAll : item.quantifier ≠ .everyAllQuant := fun hA => hTake (by simp [hA])
          have hQNotUniq : item.quantifier ≠ .uniqueQuant := fun hU => hTake (by simp [hU])
          exact ⟨hSeEq, hNegEq, hQNotAll, hQNotUniq, adm.monotoneNonCancelling hSeEq, hNfsF⟩
        · split at hClass <;> cases hClass

/-- **Strict `R6_ParallelFork` Soundness Invariants**: any item admitted into
`R6_ParallelFork` is free of destructive takes, negation, `unique`/`every`, cancelling
rings, HO reflection, proof-DAG flags, and foreign search. -/
theorem admitMeTTaIL?_R6_guarantees_parallel_safe (item : MeTTaILItem)
    (adm : AdmittedMeTTaIL item) (hR6 : adm.region = .R6_ParallelFork) :
    item.parallelForkIndependent = true ∧
    item.spaceEffect ≠ .linearTakeCommit ∧
    item.negation = .noNegation ∧
    item.quantifier ≠ .uniqueQuant ∧
    item.quantifier ≠ .everyAllQuant ∧
    item.semiring ≠ .cancellingRing := by
  have hClass : classifyRegion item = .R6_ParallelFork := adm.regionExact.symm.trans hR6
  unfold classifyRegion at hClass
  split at hClass; · cases hClass
  split at hClass; · cases hClass
  split at hClass
  · next hPar =>
    have hNoConf := adm.parallelForkSound hPar
    unfold MeTTaILItem.hasParallelForkConflict at hNoConf
    refine ⟨hPar, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; simp [h] at hNoConf
    · cases hN : item.negation
      · rfl
      · simp [hN] at hNoConf
      · simp [hN] at hNoConf
    · intro h; simp [h] at hNoConf
    · intro h; simp [h] at hNoConf
    · intro h; simp [h] at hNoConf
  · repeat (split at hClass <;> try cases hClass)

/-- **Strict `R5_ProofDAG` Soundness Invariants**: any item admitted into `R5_ProofDAG`
retains proof identities without destructive takes, eager multiplicity-dropping pruning,
or cancelling rings. -/
theorem admitMeTTaIL?_R5_guarantees_proofDAG_safe (item : MeTTaILItem)
    (adm : AdmittedMeTTaIL item) (hR5 : adm.region = .R5_ProofDAG) :
    item.retainsProofIdentity = true ∧
    item.spaceEffect ≠ .linearTakeCommit ∧
    item.grading ≠ .eagerPreSumPruning ∧
    item.semiring ≠ .cancellingRing ∧
    item.negation = .noNegation := by
  have hClass : classifyRegion item = .R5_ProofDAG := adm.regionExact.symm.trans hR5
  unfold classifyRegion at hClass
  split at hClass; · cases hClass
  split at hClass
  · next hProof =>
    have hNoConf := adm.proofDAGSound hProof
    unfold MeTTaILItem.hasProofDAGConflict at hNoConf
    refine ⟨hProof, ?_, ?_, ?_, ?_⟩
    · intro h; simp [h] at hNoConf
    · intro h; simp [h] at hNoConf
    · intro h; simp [h] at hNoConf
    · cases hN : item.negation
      · rfl
      · simp [hN] at hNoConf
      · simp [hN] at hNoConf
  · repeat (split at hClass <;> try cases hClass)

/-! ## Section 2: Coupled Static + Runtime MAM Activation Admission -/

section RuntimeActivationBridge

open FiniteEnvironmentCompilation

universe uKey uValue uPosition uRoot uOccurrence uFallback uCode

variable {Key : Type uKey} {inventory : Inventory Key} {Value : Type uValue}
  {Position : Type uPosition} {Root : Type uRoot} [DecidableEq Root]
  {Occurrence : Type uOccurrence} {Fallback : Type uFallback} {Code : Type uCode}

/-- Region-to-activation semantic compatibility check coupling static MAM regions to
runtime `ActivationCandidate` structure:
- `R0_Pure`: deterministic continuation (`sourceChoices.length ≤ 1`) and zero uncommitted
  speculative undo-trail entries (`trailCheckpoint = state.trail.length`);
- `R2_MonotoneFixpoint` and `R6_ParallelFork`: monotone/parallel progress with zero
  uncommitted speculative rollback entries (`trailCheckpoint = state.trail.length`). -/
def regionCompatibleWithCandidate (r : MAMRegion)
    (candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback) : Bool :=
  match r with
  | .R0_Pure =>
      decide (candidate.sourceChoices.length ≤ 1) &&
      decide (candidate.trailCheckpoint = candidate.state.trail.length)
  | .R2_MonotoneFixpoint =>
      decide (candidate.trailCheckpoint = candidate.state.trail.length)
  | .R6_ParallelFork =>
      decide (candidate.trailCheckpoint = candidate.state.trail.length)
  | _ => true

/-- Proof-carrying joint static + runtime activation witness coupling `AdmittedMeTTaIL`,
`AdmittedActivation`, and verified region-to-candidate compatibility. -/
structure AdmittedJointActivation
    (item : MeTTaILItem)
    (candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback)
    (rootsOfValue : Value → List Root) (rootsOfChoice : Occurrence → List Root)
    (rootsOfFallback : Fallback → List Root) (compileOne : Occurrence → Option Code) where
  staticAdm : AdmittedMeTTaIL item
  runtimeAdm : AdmittedActivation candidate rootsOfValue rootsOfChoice rootsOfFallback compileOne
  compatible : regionCompatibleWithCandidate staticAdm.region candidate = true

/-- **Coupled Fail-Closed Static + Runtime Activation Admission**: rejects whenever
static MeTTa-IL admission fails, runtime activation admission fails, OR the assigned
`MAMRegion` conflicts with the candidate activation's choice branching or undo trail. -/
def admitMeTTaILWithActivation?
    (item : MeTTaILItem)
    (candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback)
    (rootsOfValue : Value → List Root) (rootsOfChoice : Occurrence → List Root)
    (rootsOfFallback : Fallback → List Root) (compileOne : Occurrence → Option Code) :
    Option (AdmittedJointActivation item candidate rootsOfValue rootsOfChoice
      rootsOfFallback compileOne) :=
  match admitMeTTaIL? item,
        admitActivation? candidate rootsOfValue rootsOfChoice rootsOfFallback compileOne with
  | some staticAdm, some runtimeAdm =>
      if hCompat : regionCompatibleWithCandidate staticAdm.region candidate = true then
        some { staticAdm := staticAdm, runtimeAdm := runtimeAdm, compatible := hCompat }
      else none
  | _, _ => none

/-- Static semantic rejection blocks joint activation unconditionally. -/
theorem admitMeTTaILWithActivation?_eq_none_of_static_rejection
    (item : MeTTaILItem)
    (candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback)
    (rootsOfValue : Value → List Root) (rootsOfChoice : Occurrence → List Root)
    (rootsOfFallback : Fallback → List Root) (compileOne : Occurrence → Option Code)
    (hReject : admitMeTTaIL? item = none) :
    admitMeTTaILWithActivation? item candidate rootsOfValue rootsOfChoice
      rootsOfFallback compileOne = none := by
  simp [admitMeTTaILWithActivation?, hReject]

/-- Omitting any semantically live runtime root rejects joint activation. -/
theorem admitMeTTaILWithActivation?_eq_none_of_missing_root
    (item : MeTTaILItem)
    (candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback)
    (rootsOfValue : Value → List Root) (rootsOfChoice : Occurrence → List Root)
    (rootsOfFallback : Fallback → List Root) (compileOne : Occurrence → Option Code)
    (root : Root)
    (rootLive : root ∈ candidate.liveRoots rootsOfValue rootsOfChoice rootsOfFallback)
    (rootMissing : root ∉ candidate.rootDescriptor.declared) :
    admitMeTTaILWithActivation? item candidate rootsOfValue rootsOfChoice
      rootsOfFallback compileOne = none := by
  have hNone := admitActivation?_eq_none_of_missing_root candidate rootsOfValue rootsOfChoice
    rootsOfFallback compileOne root rootLive rootMissing
  simp [admitMeTTaILWithActivation?, hNone]

omit [DecidableEq Root] in
/-- **Coupled `R0_Pure` Determinism & Exact Escape Theorem**:
Any jointly admitted `R0_Pure` activation has decoded continuation list equal to
`candidate.sourceChoices`, at most one decoded continuation occurrence, and zero
uncommitted undo-trail entries. -/
theorem AdmittedJointActivation.R0_deterministic_escape
    {item : MeTTaILItem}
    {candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback}
    {rootsOfValue : Value → List Root} {rootsOfChoice : Occurrence → List Root}
    {rootsOfFallback : Fallback → List Root} {compileOne : Occurrence → Option Code}
    (joint : AdmittedJointActivation item candidate rootsOfValue rootsOfChoice
      rootsOfFallback compileOne)
    (hR0 : joint.staticAdm.region = .R0_Pure)
    (decode : Code → Occurrence)
    (sound : ∀ occ code, compileOne occ = some code → decode code = occ) :
    joint.runtimeAdm.compiledChoices.map decode = candidate.sourceChoices ∧
    (joint.runtimeAdm.compiledChoices.map decode).length ≤ 1 ∧
    candidate.trailCheckpoint = candidate.state.trail.length := by
  have hDecode := joint.runtimeAdm.orderedChoices_exact decode sound
  have hCompat := joint.compatible
  rw [hR0] at hCompat
  simp only [regionCompatibleWithCandidate, Bool.and_eq_true, decide_eq_true_eq] at hCompat
  exact ⟨hDecode, hDecode ▸ hCompat.1, hCompat.2⟩

/-- **Coupled Region-Incompatibility Rejection**: an `R0_Pure` item paired with a
nondeterministic branching activation (`sourceChoices.length > 1`) is rejected fail-closed
even when both `admitMeTTaIL?` and `admitActivation?` succeed independently. -/
theorem admitMeTTaILWithActivation?_rejects_R0_branching
    (item : MeTTaILItem)
    (candidate : ActivationCandidate inventory Value Position Root Occurrence Fallback)
    (rootsOfValue : Value → List Root) (rootsOfChoice : Occurrence → List Root)
    (rootsOfFallback : Fallback → List Root) (compileOne : Occurrence → Option Code)
    (hClass : classifyRegion item = .R0_Pure)
    (hBranch : 1 < candidate.sourceChoices.length) :
    admitMeTTaILWithActivation? item candidate rootsOfValue rootsOfChoice
      rootsOfFallback compileOne = none := by
  unfold admitMeTTaILWithActivation?
  cases hS : admitMeTTaIL? item with
  | none => rfl
  | some staticAdm =>
      cases hR : admitActivation? candidate rootsOfValue rootsOfChoice
          rootsOfFallback compileOne with
      | none => rfl
      | some runtimeAdm =>
          have hReg : staticAdm.region = .R0_Pure := staticAdm.regionExact.trans hClass
          have hNotLe : ¬ candidate.sourceChoices.length ≤ 1 := Nat.not_le.mpr hBranch
          have hIncompat : regionCompatibleWithCandidate staticAdm.region candidate = false := by
            simp [hReg, regionCompatibleWithCandidate, hNotLe]
          simp [hIncompat]

end RuntimeActivationBridge

/-! ## Section 3: Quotation-vs-Execution Polarity & `RuleSyntax.Transition` Simulation -/

/-- Closed-continuation polarity core with a single continuation hole `hole` (`$k`),
ground atoms, quotation `(@ t)`, and activation `(* t)`. -/
inductive PolarityTerm where
  | atom (name : String)
  | hole
  | quote (t : PolarityTerm)
  | exec (t : PolarityTerm)
  deriving DecidableEq, Repr

namespace PolarityTerm

/-- Instantiate the single continuation hole `$k` with closed polarity term `v`. -/
def instHole (v : PolarityTerm) : PolarityTerm → PolarityTerm
  | .atom s => .atom s
  | .hole => v
  | .quote t => .quote (instHole v t)
  | .exec t => .exec (instHole v t)

/-- Number of outermost quotation wrappers `@` (`0` = active/unquoted). -/
def quoteDepth : PolarityTerm → ℕ
  | .quote t => quoteDepth t + 1
  | _ => 0

def accepted : PolarityTerm := .atom "accepted"
def rhs_exec_k : PolarityTerm := .exec .hole
def rhs_return_k : PolarityTerm := .hole
def rhs_quote_k : PolarityTerm := .quote .hole
def rhs_exec_quote_k : PolarityTerm := .exec (.quote .hole)

/-- Small-step operational semantics for `@` and `*`:
`unquote` fires `(* (@ t)) ⟶ t`; `execCong` evaluates beneath `*`, never beneath `@`. -/
inductive PolarityStep : PolarityTerm → PolarityTerm → Prop where
  | unquote (t : PolarityTerm) : PolarityStep (.exec (.quote t)) t
  | execCong {t t' : PolarityTerm} : PolarityStep t t' → PolarityStep (.exec t) (.exec t')

theorem quote_inert (t u : PolarityTerm) : ¬ PolarityStep (.quote t) u := by
  intro h; cases h

theorem atom_inert (s : String) (u : PolarityTerm) : ¬ PolarityStep (.atom s) u := by
  intro h; cases h

theorem exec_atom_stuck (s : String) (u : PolarityTerm) : ¬ PolarityStep (.exec (.atom s)) u := by
  intro h; cases h with
  | execCong hInner => exact atom_inert s _ hInner

theorem polarityStep_deterministic {t u₁ u₂ : PolarityTerm}
    (h₁ : PolarityStep t u₁) (h₂ : PolarityStep t u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | unquote t =>
      cases h₂ with
      | unquote => rfl
      | execCong hQ => exact False.elim (quote_inert t _ hQ)
  | execCong hStep ih =>
      cases h₂ with
      | unquote => exact False.elim (quote_inert _ _ hStep)
      | execCong hStep₂ => exact congrArg PolarityTerm.exec (ih hStep₂)

inductive PolaritySteps : ℕ → PolarityTerm → PolarityTerm → Prop where
  | zero (t : PolarityTerm) : PolaritySteps 0 t t
  | succ {n : ℕ} {t u v : PolarityTerm} :
      PolarityStep t u → PolaritySteps n u v → PolaritySteps (n + 1) t v

/-- Observable operational outcome: `t` normalizes to `nf` in exactly `steps` steps. -/
def PolarityOutcome (t : PolarityTerm) (steps : ℕ) (nf : PolarityTerm) : Prop :=
  PolaritySteps steps t nf ∧ ∀ u, ¬ PolarityStep nf u

theorem polarityOutcome_unique {t nf₁ nf₂ : PolarityTerm} {n₁ n₂ : ℕ}
    (h₁ : PolarityOutcome t n₁ nf₁) (h₂ : PolarityOutcome t n₂ nf₂) :
    n₁ = n₂ ∧ nf₁ = nf₂ := by
  rcases h₁ with ⟨s₁, norm₁⟩
  rcases h₂ with ⟨s₂, norm₂⟩
  induction s₁ generalizing n₂ with
  | zero _ =>
      cases s₂ with
      | zero => exact ⟨rfl, rfl⟩
      | succ hStep _ => exact False.elim (norm₁ _ hStep)
  | succ hStep₁ _ ih =>
      cases s₂ with
      | zero => exact False.elim (norm₂ _ hStep₁)
      | succ hStep₂ rest₂ =>
          have hEq := polarityStep_deterministic hStep₁ hStep₂
          subst hEq
          obtain ⟨hn, hnf⟩ := ih norm₁ rest₂
          exact ⟨congrArg Nat.succ hn, hnf⟩

/-- **Exact 4-Case Quotation-vs-Execution Separation Theorem**:
On `$k := @accepted`, the four RHSs produce three distinct final-value classes (`accepted`,
`@accepted`, `@@accepted` at quote depths `0, 1, 2`) and four distinct `(steps, nf)` traces;
probing on active `accepted` separates stuck `(* accepted)` from `(* (@ accepted)) ⟶ accepted`. -/
theorem four_rhs_behavioral_separation :
    let kQuoted := PolarityTerm.quote accepted
    PolarityOutcome (instHole kQuoted rhs_exec_k) 1 accepted ∧
    PolarityOutcome (instHole kQuoted rhs_return_k) 0 (.quote accepted) ∧
    PolarityOutcome (instHole kQuoted rhs_quote_k) 0 (.quote (.quote accepted)) ∧
    PolarityOutcome (instHole kQuoted rhs_exec_quote_k) 1 (.quote accepted) ∧
    (accepted ≠ PolarityTerm.quote accepted ∧
      PolarityTerm.quote accepted ≠ PolarityTerm.quote (PolarityTerm.quote accepted) ∧
      accepted ≠ PolarityTerm.quote (PolarityTerm.quote accepted)) ∧
    (quoteDepth accepted = 0 ∧
      quoteDepth (.quote accepted) = 1 ∧
      quoteDepth (.quote (.quote accepted)) = 2) ∧
    (PolarityOutcome (instHole accepted rhs_exec_k) 0 (.exec accepted) ∧
      PolarityOutcome (instHole accepted rhs_exec_quote_k) 1 accepted ∧
      PolarityTerm.exec accepted ≠ accepted) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨PolaritySteps.succ (PolarityStep.unquote accepted) (PolaritySteps.zero _),
      atom_inert "accepted"⟩
  · exact ⟨PolaritySteps.zero _, quote_inert accepted⟩
  · exact ⟨PolaritySteps.zero _, quote_inert (.quote accepted)⟩
  · exact ⟨PolaritySteps.succ (PolarityStep.unquote (.quote accepted)) (PolaritySteps.zero _),
      quote_inert accepted⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨⟨PolaritySteps.zero _, exec_atom_stuck "accepted"⟩,
      ⟨PolaritySteps.succ (PolarityStep.unquote accepted) (PolaritySteps.zero _),
        atom_inert "accepted"⟩,
      by decide⟩

/-- Canonical syntactic erasure stripping both `@` and `*`. -/
def erasePolarity : PolarityTerm → PolarityTerm
  | .atom s => .atom s
  | .hole => .hole
  | .quote t => erasePolarity t
  | .exec t => erasePolarity t

theorem erasePolarity_collapses_all_four :
    erasePolarity rhs_exec_k = .hole ∧
    erasePolarity rhs_return_k = .hole ∧
    erasePolarity rhs_quote_k = .hole ∧
    erasePolarity rhs_exec_quote_k = .hole :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **General Polarity-Erasure Impossibility Theorem**:
ANY map `E : PolarityTerm → α` that strips `@` OR strips `*` equates two closed terms
whose operational normal forms are provably distinct. -/
theorem polarity_erasure_unsound {α : Type*} (E : PolarityTerm → α)
    (hStrip : (∀ t, E (.quote t) = E t) ∨ (∀ t, E (.exec t) = E t)) :
    ∃ t₁ t₂ nf₁ nf₂ n₁ n₂,
      PolarityOutcome t₁ n₁ nf₁ ∧ PolarityOutcome t₂ n₂ nf₂ ∧
      nf₁ ≠ nf₂ ∧ E t₁ = E t₂ := by
  rcases hStrip with hQuote | hExec
  · refine ⟨.quote accepted, .quote (.quote accepted),
      .quote accepted, .quote (.quote accepted), 0, 0,
      ⟨PolaritySteps.zero _, quote_inert accepted⟩,
      ⟨PolaritySteps.zero _, quote_inert (.quote accepted)⟩,
      by decide, ?_⟩
    rw [hQuote (.quote accepted), hQuote accepted]
  · refine ⟨.exec (.quote accepted), .quote accepted,
      accepted, .quote accepted, 1, 0,
      ⟨PolaritySteps.succ (PolarityStep.unquote accepted) (PolaritySteps.zero _),
        atom_inert "accepted"⟩,
      ⟨PolaritySteps.zero _, quote_inert accepted⟩,
      by decide, hExec (.quote accepted)⟩

/-! ### Structural Compilation Into `GSLTCompilation` (`RuleSyntax.Transition`) -/

/-- Structural compiler mapping closed `PolarityTerm` into `GSLTCompilation`'s reflective
higher-order target signature `targetSig Sg Judg`:
- `(@ t)` compiles to the quoted 0-arg continuation `gQuotedCont0 (gQCont0 ⟦t⟧)`;
- top-level `(* (@ t))` compiles to the activation redex `gAct0 (gQCont0 ⟦t⟧)`;
- ground atoms compile via `atomVal`, and all other `.exec` forms (including stuck
  `(* atom)` and nested unnormalized `(* (* ...))`) map to inert `gOk`, matching the
  top-level 1-step `unquote` simulation in `compilePolarity_unquote_fires`. -/
def compilePolarity {Sg : HOSig} {Judg : Type}
    (atomVal : String → Mettapedia.OSLF.Binding.Term (targetSig Sg Judg) [] .atom) :
    PolarityTerm → Mettapedia.OSLF.Binding.Term (targetSig Sg Judg) [] .atom
  | .atom s => atomVal s
  | .hole => gOk
  | .quote t => gQuotedCont0 (gQCont0 (compilePolarity atomVal t))
  | .exec (.quote t) => gAct0 (gQCont0 (compilePolarity atomVal t))
  | .exec _ => gOk

/-- **Quoted Inertness Preservation**: every compiled quoted term `⟦(@ t)⟧` takes ZERO
`RuleSyntax.Transition` steps under `hoActivationProgram`. -/
theorem compilePolarity_quote_inert {Sg : HOSig} {Judg : Type}
    (atomVal : String → Mettapedia.OSLF.Binding.Term (targetSig Sg Judg) [] .atom)
    (t : PolarityTerm) :
    ∀ w', ¬ Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Transition
      (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.contextual
        (targetSig Sg Judg))
      Nat
      (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.declarations
        (targetSig Sg Judg))
      (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
      (GuardedBridge.initScopedState ⟨[], gOk⟩ [⟨[], compilePolarity atomVal (.quote t)⟩]) w' :=
  (ReflectionSeparation.quoted_rule_inert (Sg := Sg) (Judg := Judg)
    (gQCont0 (compilePolarity atomVal t))).2.2

/-- **1-Step Activation Forward Simulation**: `PolarityStep.unquote` (`(* (@ t)) ⟶ t`)
simulates faithfully in ONE genuine `RuleSyntax.Transition` step under `hoActivationProgram`,
reaching a state carrying the exact compiled bag `[⟦t⟧]`. -/
theorem compilePolarity_unquote_fires {Sg : HOSig} {Judg : Type}
    (atomVal : String → Mettapedia.OSLF.Binding.Term (targetSig Sg Judg) [] .atom)
    (t : PolarityTerm) :
    ∃ w', Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Transition
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.contextual
          (targetSig Sg Judg))
        Nat
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.declarations
          (targetSig Sg Judg))
        (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
        (GuardedBridge.initScopedState ⟨[], gOk⟩
          [⟨[], compilePolarity atomVal (.exec (.quote t))⟩]) w' ∧
      GuardedBridge.ScopedCarriesBag w'
        (Multiset.ofList [⟨[], compilePolarity atomVal t⟩]) := by
  let body := compilePolarity atomVal t
  let gFun : (i : (tFrameOf (Sg := Sg) (Judg := Judg) [([], .atom)]).Names) →
      Mettapedia.OSLF.Binding.Term (targetSig Sg Judg)
        ((tFrameOf (Sg := Sg) (Judg := Judg) [([], .atom)]).arity i).1
        ((tFrameOf (Sg := Sg) (Judg := Judg) [([], .atom)]).arity i).2
    | ⟨0, _⟩ => body
  have hMem : ReflectionSeparation.ruleAct0At (Sg := Sg) (Judg := Judg) [] ∈
      ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg) := by
    simp [ReflectionSeparation.hoActivationProgram]
  have hMStep : GuardedBridge.GuardedMultisetStep (S := targetSig Sg Judg) TargetSrt.atom
      (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
      (Multiset.ofList [⟨[], gAct0 (gQCont0 body)⟩])
      (Multiset.ofList [⟨[], body⟩]) := by
    refine ⟨ReflectionSeparation.ruleAct0At [], hMem,
      [⟨[], gAct0 (gQCont0 body)⟩], [], [⟨[], body⟩], ?_, by simp, by simp⟩
    refine ⟨mkTAssign gFun, ?_, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · simp only [ReflectionSeparation.ruleAct0At, List.map_cons, List.map_nil,
        List.cons.injEq, and_true]
      show Mettapedia.OSLF.Binding.ContextualFamily.observe
        (Mettapedia.OSLF.Binding.ContextualFamily.instantiate (mkTAssign gFun)
          (fAct0 (fQCont0 (tmv (Sg := Sg) (Judg := Judg) (arities := [([], .atom)]) ⟨0, by simp⟩)))) =
        Mettapedia.OSLF.Binding.ContextualFamily.observe
          (Mettapedia.OSLF.Binding.ContextualFamily.Rigid.includeTerm
            (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.DelimitedControl.GroundBridge.ground
              (targetSig Sg Judg)).arity (gAct0 (gQCont0 body)))
      apply congrArg Mettapedia.OSLF.Binding.ContextualFamily.observe
      simp only [Mettapedia.OSLF.Binding.ContextualFamily.instantiate,
        Mettapedia.OSLF.Binding.ContextualFamily.instantiateArgs]
      rw [Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator]
      rfl
    · simp only [ReflectionSeparation.ruleAct0At, List.map_cons, List.map_nil,
        List.cons.injEq, and_true]
      show Mettapedia.OSLF.Binding.ContextualFamily.observe
        (Mettapedia.OSLF.Binding.ContextualFamily.instantiate (mkTAssign gFun)
          (tmv (Sg := Sg) (Judg := Judg) (arities := [([], .atom)]) ⟨0, by simp⟩)) =
        Mettapedia.OSLF.Binding.ContextualFamily.observe
          (Mettapedia.OSLF.Binding.ContextualFamily.Rigid.includeTerm
            (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.DelimitedControl.GroundBridge.ground
              (targetSig Sg Judg)).arity body)
      apply congrArg Mettapedia.OSLF.Binding.ContextualFamily.observe
      rw [Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator]
      rfl
  exact GuardedBridge.guarded_bisim_forward ReflectionSeparation.hoActivationProgram_wf
    (GuardedBridge.carriesBag_initScopedState ⟨[], gOk⟩ [⟨[], gAct0 (gQCont0 body)⟩]) hMStep

/-- **Compiled 4-Case Separation in `RuleSyntax.Transition`**:
Under `atomVal _ = gDone (natTm 1)` and `$k := @accepted`, all three normal-form classes
(`accepted`, `@accepted`, `@@accepted`) compile to pairwise distinct terms in `targetSig`,
`rhs_exec_k` fires to active `gDone (natTm 1)`, `rhs_exec_quote_k` fires to inert once-quoted
`gQuotedCont0 (gQCont0 (gDone (natTm 1)))`, and both `rhs_return_k` and `rhs_quote_k` are
completely inert in `RuleSyntax.Transition`. -/
theorem compiled_four_rhs_separation {Sg : HOSig} {Judg : Type} :
    let atomVal : String → Mettapedia.OSLF.Binding.Term (targetSig Sg Judg) [] .atom :=
      fun _ => gDone (natTm 1)
    let kQuoted := PolarityTerm.quote accepted
    let cActive := compilePolarity atomVal accepted
    let cOnce := compilePolarity atomVal (.quote accepted)
    let cTwice := compilePolarity atomVal (.quote (.quote accepted))
    (cActive ≠ cOnce ∧ cOnce ≠ cTwice ∧ cActive ≠ cTwice) ∧
    (∃ w', Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Transition
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.contextual
          (targetSig Sg Judg)) Nat
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.declarations
          (targetSig Sg Judg))
        (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
        (GuardedBridge.initScopedState ⟨[], gOk⟩
          [⟨[], compilePolarity atomVal (instHole kQuoted rhs_exec_k)⟩]) w' ∧
      GuardedBridge.ScopedCarriesBag w' (Multiset.ofList [⟨[], cActive⟩])) ∧
    (∀ w', ¬ Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Transition
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.contextual
          (targetSig Sg Judg)) Nat
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.declarations
          (targetSig Sg Judg))
        (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
        (GuardedBridge.initScopedState ⟨[], gOk⟩
          [⟨[], compilePolarity atomVal (instHole kQuoted rhs_return_k)⟩]) w') ∧
    (∀ w', ¬ Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Transition
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.contextual
          (targetSig Sg Judg)) Nat
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.declarations
          (targetSig Sg Judg))
        (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
        (GuardedBridge.initScopedState ⟨[], gOk⟩
          [⟨[], compilePolarity atomVal (instHole kQuoted rhs_quote_k)⟩]) w') ∧
    (∃ w', Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Transition
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.contextual
          (targetSig Sg Judg)) Nat
        (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.declarations
          (targetSig Sg Judg))
        (ReflectionSeparation.hoActivationProgram (Sg := Sg) (Judg := Judg))
        (GuardedBridge.initScopedState ⟨[], gOk⟩
          [⟨[], compilePolarity atomVal (instHole kQuoted rhs_exec_quote_k)⟩]) w' ∧
      GuardedBridge.ScopedCarriesBag w' (Multiset.ofList [⟨[], cOnce⟩])) := by
  intro atomVal kQuoted cActive cOnce cTwice
  have hNe1 : cActive ≠ cOnce := by
    intro h
    dsimp only [cActive, cOnce, compilePolarity, atomVal, gDone, gQuotedCont0] at h
    cases h
  have hNe2 : cOnce ≠ cTwice := by
    intro h
    dsimp only [cOnce, cTwice, compilePolarity, atomVal, gDone, gQuotedCont0, gQCont0] at h
    have h1 := (Mettapedia.OSLF.Binding.Args.cons.inj
      (eq_of_heq (Mettapedia.OSLF.Binding.Term.op.inj h).2)).1
    have h2 := (Mettapedia.OSLF.Binding.Args.cons.inj
      (eq_of_heq (Mettapedia.OSLF.Binding.Term.op.inj h1).2)).1
    cases h2
  have hNe3 : cActive ≠ cTwice := by
    intro h
    dsimp only [cActive, cTwice, compilePolarity, atomVal, gDone, gQuotedCont0] at h
    cases h
  exact ⟨⟨hNe1, hNe2, hNe3⟩,
    compilePolarity_unquote_fires atomVal accepted,
    compilePolarity_quote_inert atomVal accepted,
    compilePolarity_quote_inert atomVal (.quote accepted),
    compilePolarity_unquote_fires atomVal (.quote accepted)⟩

end PolarityTerm

/-- Semantic interpretation of `QuotePolarity` as one of the four canonical `PolarityTerm` RHSs. -/
def QuotePolarity.toTerm : QuotePolarity → PolarityTerm
  | .bareReturn   => PolarityTerm.rhs_return_k
  | .activeExec   => PolarityTerm.rhs_exec_k
  | .quotedValue  => PolarityTerm.rhs_quote_k
  | .execOfQuoted => PolarityTerm.rhs_exec_quote_k

/-- Operational action of a `QuoteLowering` strategy on a `PolarityTerm` RHS. -/
def QuoteLowering.lower : QuoteLowering → PolarityTerm → PolarityTerm
  | .preservePolarity      => id
  | .stripQuotation        => PolarityTerm.erasePolarity
  | .executeQuotedAsActive => fun _ => PolarityTerm.rhs_exec_k

/-- A lowering `lw` is observationally sound for polarity `p` when instantiating `$k` with
ANY polarity term `v` produces the exact same operational normal form before and after lowering. -/
def LoweringSoundFor (lw : QuoteLowering) (p : QuotePolarity) : Prop :=
  ∀ (v : PolarityTerm) (n₁ : ℕ) (nf₁ : PolarityTerm) (n₂ : ℕ) (nf₂ : PolarityTerm),
    PolarityTerm.PolarityOutcome (PolarityTerm.instHole v p.toTerm) n₁ nf₁ →
    PolarityTerm.PolarityOutcome (PolarityTerm.instHole v (lw.lower p.toTerm)) n₂ nf₂ →
    nf₁ = nf₂

/-- **End-to-End Polarity Admission Soundness**:
Every MeTTa-IL item admitted by `admitMeTTaIL?` uses a lowering strategy that is
observationally sound on `item.rhsPolarity.toTerm` for EVERY instantiation `v : PolarityTerm`. -/
theorem admitted_lowering_sound_for_polarity (item : MeTTaILItem)
    (adm : AdmittedMeTTaIL item) :
    LoweringSoundFor item.lowering item.rhsPolarity := by
  intro v n₁ nf₁ n₂ nf₂ h₁ h₂
  cases hLw : item.lowering with
  | preservePolarity =>
      rw [hLw] at h₂
      exact (PolarityTerm.polarityOutcome_unique h₁ h₂).2
  | stripQuotation =>
      exact False.elim (adm.noQuotationErasure hLw)
  | executeQuotedAsActive =>
      have hAct := adm.polarityConsistent hLw
      rw [hLw, hAct] at h₂
      rw [hAct] at h₁
      exact (PolarityTerm.polarityOutcome_unique h₁ h₂).2

/-- **Converse Refutation & Fail-Closed Refusal**:
Executing any non-active polarity (`bareReturn`, `quotedValue`, or `execOfQuoted`) as an
active call is observationally UNSOUND (`¬ LoweringSoundFor`, witnessed at `v := @accepted`),
and `admitMeTTaIL?` refuses every item requesting it. -/
theorem unsound_executeQuotedAsActive_refused (item : MeTTaILItem)
    (hLw : item.lowering = .executeQuotedAsActive)
    (hNotActive : item.rhsPolarity ≠ .activeExec) :
    ¬ LoweringSoundFor item.lowering item.rhsPolarity ∧ admitMeTTaIL? item = none := by
  have hSep := PolarityTerm.four_rhs_behavioral_separation
  constructor
  · intro hSound
    rw [hLw] at hSound
    cases hP : item.rhsPolarity with
    | activeExec => exact hNotActive hP
    | bareReturn =>
        rw [hP] at hSound
        have hEq := hSound (.quote PolarityTerm.accepted) 0 (.quote PolarityTerm.accepted)
          1 PolarityTerm.accepted hSep.2.1 hSep.1
        exact hSep.2.2.2.2.1.1 hEq.symm
    | quotedValue =>
        rw [hP] at hSound
        have hEq := hSound (.quote PolarityTerm.accepted) 0 (.quote (.quote PolarityTerm.accepted))
          1 PolarityTerm.accepted hSep.2.2.1 hSep.1
        exact hSep.2.2.2.2.1.2.2 hEq.symm
    | execOfQuoted =>
        rw [hP] at hSound
        have hEq := hSound (.quote PolarityTerm.accepted) 1 (.quote PolarityTerm.accepted)
          1 PolarityTerm.accepted hSep.2.2.2.1 hSep.1
        exact hSep.2.2.2.2.1.1 hEq.symm
  · have hNe : (item.rhsPolarity != .activeExec) = true := bne_iff_ne.mpr hNotActive
    exact admitMeTTaIL?_eq_none_of_diagnose_error item .quotedReturnExecutedAsActive
      (by simp [diagnoseMeTTaIL, hLw, hNe])

/-! ## Section 4: Selective `CommSemiring` Pruning Over `GradedWhere.gmatch` -/

/-- An additive algebra `K` is **selective** when every sum equals one of its summands. -/
def IsSelective (K : Type*) [Add K] : Prop :=
  ∀ a b : K, a + b = a ∨ a + b = b

/-- A predicate `P` on `K` is **upward-closed** when adding another contribution preserves `P`. -/
def IsUpwardClosed {K : Type*} [Add K] (P : K → Prop) : Prop :=
  ∀ a b : K, P a → P (a + b)

/-- Predicate pruning on annotated answers `Ans K Y`. -/
noncomputable def pruneBy {K Y : Type*} [AddCommMonoid K] (P : K → Prop) [DecidablePred P]
    (A : Ans K Y) : Ans K Y :=
  A.filter fun y => P (A y)

/-- **Selective Pruning Additivity Theorem**:
Over any selective commutative monoid `K`, any upward-closed predicate pruning commutes
EXACTLY with bag union `A + B`. -/
theorem selective_prune_additive {K Y : Type*} [AddCommMonoid K]
    (hSel : IsSelective K) {P : K → Prop} [DecidablePred P] (hUp : IsUpwardClosed P)
    (A B : Ans K Y) :
    pruneBy P (A + B) = pruneBy P A + pruneBy P B := by
  ext y
  change (Finsupp.filter (fun z => P ((A + B) z)) (A + B)) y =
    (Finsupp.filter (fun z => P (A z)) A + Finsupp.filter (fun z => P (B z)) B) y
  rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.filter_apply,
    Finsupp.add_apply]
  by_cases hA : P (A y) <;> by_cases hB : P (B y)
  · have hAB : P (A y + B y) := hUp (A y) (B y) hA
    simp [hA, hB, hAB]
  · have hAB : P (A y + B y) := hUp (A y) (B y) hA
    have hEqA : A y + B y = A y := by
      rcases hSel (A y) (B y) with hL | hR
      · exact hL
      · exact False.elim (hB (hR ▸ hAB))
    simp [hA, hB, hEqA]
  · have hAB : P (A y + B y) := by rw [add_comm]; exact hUp (B y) (A y) hB
    have hEqB : A y + B y = B y := by
      rcases hSel (A y) (B y) with hL | hR
      · exact False.elim (hA (hL ▸ hAB))
      · exact hR
    simp [hA, hB, hEqB]
  · have hNotAB : ¬ P (A y + B y) := fun hAB => (selective_sum hSel P hAB).elim hA hB
    simp [hA, hB, hNotAB]

/-- Semantic witness binding a `SemiringClass` tag to an actual `Semiring K`. -/
def SemiringWitness : SemiringClass → (K : Type*) → [Semiring K] → Prop
  | .booleanOrSelective, K, _ => IsSelective K
  | .additiveCounting, K, _ => ¬ IsSelective K ∧ ∀ a b : K, a + b = 0 → a = 0 ∧ b = 0
  | .cancellingRing, K, _ => ∃ a b : K, a ≠ 0 ∧ a + b = 0

/-- **End-to-End Graded Admission Soundness Over `GradedWhere.gmatch`**:
Whenever `admitMeTTaIL?` admits an item with `grading = .eagerPreSumPruning` and `K`
witnesses `item.semiring`, upward-closed threshold pruning distributes EXACTLY over
BOTH store union `gmatch (S + S') q ψ t` AND alternative-clause union
`gmatch S q (ψ₁ + ψ₂) t`. -/
theorem admitted_eagerPruning_distributes_over_gmatch
    {K X B Y : Type*} [Semiring K]
    (item : MeTTaILItem) (adm : AdmittedMeTTaIL item)
    (hEager : item.grading = .eagerPreSumPruning)
    (hWit : SemiringWitness item.semiring K)
    {P : K → Prop} [DecidablePred P] (hUp : IsUpwardClosed P)
    (S S' : Ans K X) (q : X → Ans K B) (ψ ψ₁ ψ₂ : B → K) (t : B → Ans K Y) :
    pruneBy P (gmatch (S + S') q ψ t) =
      pruneBy P (gmatch S q ψ t) + pruneBy P (gmatch S' q ψ t) ∧
    pruneBy P (gmatch S q (fun b => ψ₁ b + ψ₂ b) t) =
      pruneBy P (gmatch S q ψ₁ t) + pruneBy P (gmatch S q ψ₂ t) := by
  have hSelTag : item.semiring = .booleanOrSelective := adm.pruningSelective hEager
  rw [hSelTag] at hWit
  exact ⟨by rw [gmatch_add_store]; exact selective_prune_additive hWit hUp _ _,
         by rw [gmatch_add]; exact selective_prune_additive hWit hUp _ _⟩

/-- Tropical `CommSemiring` `(MaxNat, max, 0, *, 1)`: concrete selective semiring for
`GradedWhere.gmatch`. -/
@[ext]
structure MaxNat where
  val : ℕ
  deriving DecidableEq, Repr

instance : CommSemiring MaxNat where
  add a b := ⟨max a.val b.val⟩
  zero := ⟨0⟩
  add_assoc a b c := by ext; exact Nat.max_assoc a.val b.val c.val
  zero_add a := by ext; exact Nat.zero_max a.val
  add_zero a := by ext; exact Nat.max_zero a.val
  add_comm a b := by ext; exact Nat.max_comm a.val b.val
  nsmul n a := if n = 0 then ⟨0⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => ext; exact (Nat.zero_max a.val).symm
    | succ _ => ext; exact (Nat.max_self a.val).symm
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  zero_mul a := by ext; exact Nat.zero_mul a.val
  mul_zero a := by ext; exact Nat.mul_zero a.val
  one_mul a := by ext; exact Nat.one_mul a.val
  mul_one a := by ext; exact Nat.mul_one a.val
  mul_assoc a b c := by ext; exact Nat.mul_assoc a.val b.val c.val
  mul_comm a b := by ext; exact Nat.mul_comm a.val b.val
  left_distrib a b c := by
    ext
    change a.val * max b.val c.val = max (a.val * b.val) (a.val * c.val)
    rcases le_total b.val c.val with h | h
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left a.val h)]
    · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left a.val h)]
  right_distrib a b c := by
    ext
    change (max a.val b.val) * c.val = max (a.val * c.val) (b.val * c.val)
    rcases le_total a.val b.val with h | h
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_right c.val h)]
    · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_right c.val h)]
  natCast n := if n = 0 then ⟨0⟩ else ⟨1⟩
  natCast_zero := rfl
  natCast_succ n := by
    cases n with
    | zero => rfl
    | succ _ => rfl

theorem maxNat_witness : SemiringWitness .booleanOrSelective MaxNat := by
  intro a b
  rcases le_total a.val b.val with h | h
  · right; ext; exact Nat.max_eq_right h
  · left; ext; exact Nat.max_eq_left h

theorem nat_witness : SemiringWitness .additiveCounting ℕ :=
  ⟨fun hSel => by rcases hSel 3 4 with h | h <;> omega,
   fun _ _ h => Nat.add_eq_zero_iff.mp h⟩

theorem int_witness : SemiringWitness .cancellingRing ℤ :=
  ⟨1, -1, by decide, by decide⟩

/-- Concrete instantiation on `MaxNat`: threshold pruning `θ ≤ ·` commutes exactly with
`GradedWhere.gmatch` across both store union and alternative-clause union. -/
theorem maxNat_gmatch_threshold_prune_sound {X B Y : Type*} (θ : ℕ)
    (S S' : Ans MaxNat X) (q : X → Ans MaxNat B) (ψ ψ₁ ψ₂ : B → MaxNat) (t : B → Ans MaxNat Y) :
    pruneBy (fun x : MaxNat => θ ≤ x.val) (gmatch (S + S') q ψ t) =
      pruneBy (fun x : MaxNat => θ ≤ x.val) (gmatch S q ψ t) +
        pruneBy (fun x : MaxNat => θ ≤ x.val) (gmatch S' q ψ t) ∧
    pruneBy (fun x : MaxNat => θ ≤ x.val) (gmatch S q (fun b => ψ₁ b + ψ₂ b) t) =
      pruneBy (fun x : MaxNat => θ ≤ x.val) (gmatch S q ψ₁ t) +
        pruneBy (fun x : MaxNat => θ ≤ x.val) (gmatch S q ψ₂ t) := by
  have hUp : IsUpwardClosed (fun x : MaxNat => θ ≤ x.val) :=
    fun a b h => le_trans h (Nat.le_max_left a.val b.val)
  exact ⟨by rw [gmatch_add_store]; exact selective_prune_additive maxNat_witness hUp _ _,
         by rw [gmatch_add]; exact selective_prune_additive maxNat_witness hUp _ _⟩

/-- **Concrete `(3, 4, 5)` Non-Additive Counterexample Directly on `GradedWhere.gmatch`**:
Two alternative clauses graded `3 < 5` and `4 < 5` sum to `7 ≥ 5` inside `gmatch`; eager
pre-sum pruning destroys the qualifying answer (`0`), whereas deferred pruning retains `7`. -/
theorem nat_gmatch_prune_3_4_5_unsound :
    let S : Ans ℕ Unit := Ans.pure ()
    let ψ₁ : Unit → ℕ := fun _ => 3
    let ψ₂ : Unit → ℕ := fun _ => 4
    prune 5 (gmatch S Ans.pure (fun b => ψ₁ b + ψ₂ b) Ans.pure) () = 7 ∧
    (prune 5 (gmatch S Ans.pure ψ₁ Ans.pure) + prune 5 (gmatch S Ans.pure ψ₂ Ans.pure)) () = 0 ∧
    prune 5 (gmatch S Ans.pure (fun b => ψ₁ b + ψ₂ b) Ans.pure) ≠
      prune 5 (gmatch S Ans.pure ψ₁ Ans.pure) + prune 5 (gmatch S Ans.pure ψ₂ Ans.pure) := by
  intro S ψ₁ ψ₂
  have hG1 : gmatch S Ans.pure ψ₁ Ans.pure = Finsupp.single () 3 := by
    rw [show S = Ans.pure () from rfl, gmatch_pure, Ans.pure_bind]
    simp [ψ₁, Ans.pure, Finsupp.smul_single]
  have hG2 : gmatch S Ans.pure ψ₂ Ans.pure = Finsupp.single () 4 := by
    rw [show S = Ans.pure () from rfl, gmatch_pure, Ans.pure_bind]
    simp [ψ₂, Ans.pure, Finsupp.smul_single]
  have hG12 : gmatch S Ans.pure (fun b => ψ₁ b + ψ₂ b) Ans.pure =
      Finsupp.single () 3 + Finsupp.single () 4 := by
    rw [gmatch_add, hG1, hG2]
  have hL : prune 5 (gmatch S Ans.pure (fun b => ψ₁ b + ψ₂ b) Ans.pure) () = 7 := by
    rw [hG12]; simp [prune]
  have hR : (prune 5 (gmatch S Ans.pure ψ₁ Ans.pure) +
      prune 5 (gmatch S Ans.pure ψ₂ Ans.pure)) () = 0 := by
    rw [hG1, hG2]; simp [prune]
  refine ⟨hL, hR, fun hEq => ?_⟩
  have hAt := DFunLike.congr_fun hEq ()
  omega

/-- **Semantic Refusal of Eager Pruning Over `ℕ`**:
ANY item requesting `eagerPreSumPruning` whose declared `SemiringClass` is witnessed by `ℕ`
is unconditionally rejected fail-closed by `admitMeTTaIL?`. -/
theorem admitMeTTaIL?_refuses_nat_eagerPruning (item : MeTTaILItem)
    (hEager : item.grading = .eagerPreSumPruning)
    (hNat : SemiringWitness item.semiring ℕ) :
    admitMeTTaIL? item = none := by
  cases hAdm : admitMeTTaIL? item with
  | none => rfl
  | some adm =>
      have hSelTag := adm.pruningSelective hEager
      rw [hSelTag] at hNat
      exact False.elim (nat_witness.1 hNat)

/-! ## Section 5: Commits, Quantifiers, Proof-DAG Queries, and CALM Merge -/

/-- Semantic extraction of a `MeTTaILItem` directly from a real `OccurrenceCommits.Commit`:
`taken`, `made`, `kept`, and `queries` determine `spaceEffect` and `negation` directly
from the commit's actual finite sets and query list (never from unverified booleans). -/
def extractCommitItem {O R : Type*} (c : Commit O R) (queriesSealed : Bool := false) :
    MeTTaILItem :=
  { spaceEffect :=
      if c.taken.card != 0 then .linearTakeCommit
      else if c.made.card != 0 then .monotoneGrow
      else if c.kept.card != 0 || !c.queries.isEmpty then .readOnlyQuery
      else .pureReadFree
    quantifier := .deterministic
    negation :=
      if c.queries.isEmpty then .noNegation
      else if queriesSealed then .sealedAbsent
      else .unsealedAbsent }

/-- **Commit-to-CALM Soundness Extraction**:
If `admitMeTTaIL? (extractCommitItem c sealed)` classifies `c` into `R2_MonotoneFixpoint`,
then the underlying `Commit` is provably monotone (`c.taken = ∅ ∧ c.queries = []`). -/
theorem extractCommitItem_R2_implies_monotone {O R : Type*} (c : Commit O R) (sealed : Bool)
    (adm : AdmittedMeTTaIL (extractCommitItem c sealed))
    (hR2 : adm.region = .R2_MonotoneFixpoint) :
    c.Monotone := by
  obtain ⟨hSe, hNeg, -, -, -, -⟩ := admitMeTTaIL?_R2_guarantees_monotone _ adm hR2
  have hTakenEmpty : c.taken = ∅ := by
    by_contra hNe
    have hPos : (c.taken.card != 0) = true := by
      simp [Finset.card_eq_zero, hNe]
    simp [extractCommitItem, hPos] at hSe
  have hQueriesEmpty : c.queries = [] := by
    cases hQ : c.queries with
    | nil => rfl
    | cons _ _ =>
        cases sealed <;> simp [extractCommitItem, hQ] at hNeg
  exact ⟨hTakenEmpty, hQueriesEmpty⟩

/-- Any commit admitted via `extractCommitItem` into `R0_Pure`, `R1_Relational`, or
`R2_MonotoneFixpoint` is provably take-free (`c.taken = ∅`). -/
theorem extractCommitItem_nonR3_implies_takeFree {O R : Type*} (c : Commit O R) (sealed : Bool)
    (adm : AdmittedMeTTaIL (extractCommitItem c sealed))
    (hReg : adm.region = .R0_Pure ∨ adm.region = .R1_Relational ∨ adm.region = .R2_MonotoneFixpoint) :
    c.taken = ∅ := by
  by_contra hNe
  have hPos : (c.taken.card != 0) = true := by simp [Finset.card_eq_zero, hNe]
  have hClass : classifyRegion (extractCommitItem c sealed) = adm.region := adm.regionExact.symm
  cases hQ : c.queries with
  | nil =>
      simp [extractCommitItem, classifyRegion, hPos, hQ] at hClass
      rcases hReg with h | h | h <;> rw [h] at hClass <;> cases hClass
  | cons _ _ =>
      cases sealed with
      | false =>
          have hS := adm.sealingSatisfied (by simp [extractCommitItem, MeTTaILItem.requiresSealing, hQ])
          simp [extractCommitItem, hQ] at hS
      | true =>
          simp [extractCommitItem, classifyRegion, hPos, hQ] at hClass
          rcases hReg with h | h | h <;> rw [h] at hClass <;> cases hClass

/-- Any commit admitted via `extractCommitItem` into `R1_Relational` is read-only: it
takes nothing, makes nothing, and leaves every occurrence store unchanged. -/
theorem extractCommitItem_R1_preserves_store {O R : Type*} [DecidableEq O]
    (c : Commit O R) (sealed : Bool) (store : Finset O)
    (adm : AdmittedMeTTaIL (extractCommitItem c sealed))
    (hR1 : adm.region = .R1_Relational) :
    fire store c = store := by
  have hTaken := extractCommitItem_nonR3_implies_takeFree c sealed adm (Or.inr (Or.inl hR1))
  have hMade : c.made = ∅ := by
    by_contra hNe
    have hTaken0 : (c.taken.card != 0) = false := by simp [hTaken]
    have hMadePos : (c.made.card != 0) = true := by simp [Finset.card_eq_zero, hNe]
    have hClass := adm.regionExact.symm.trans hR1
    cases hQ : c.queries with
    | nil => simp [extractCommitItem, classifyRegion, hTaken0, hMadePos, hQ] at hClass
    | cons _ _ =>
        cases sealed with
        | false =>
            have hS := adm.sealingSatisfied (by simp [extractCommitItem, MeTTaILItem.requiresSealing, hQ])
            simp [extractCommitItem, hQ] at hS
        | true => simp [extractCommitItem, classifyRegion, hTaken0, hMadePos, hQ] at hClass
  simp [fire, hTaken, hMade]

private theorem madeOf_perm {O R : Type*} [DecidableEq O]
    {cs cs' : List (Commit O R)} (hPerm : cs.Perm cs') :
    madeOf cs' = madeOf cs := by
  ext o
  simp only [mem_madeOf]
  exact exists_congr fun c => and_congr_left' hPerm.symm.mem_iff

private theorem globallyFresh_perm {O R : Type*} [DecidableEq O]
    {seen : Finset O} {cs cs' : List (Commit O R)}
    (hPerm : cs.Perm cs') (hFresh : GloballyFresh seen cs) :
    GloballyFresh seen cs' :=
  ⟨fun c hc => hFresh.1 c (hPerm.mem_iff.mpr hc),
   (hPerm.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mp hFresh.2⟩

/-- **End-to-End CALM Admission Theorem (`admitMeTTaIL?` → `ReplicaMerge.monotone_merge_legal`)**:
If every commit `c ∈ cs` is admitted by `admitMeTTaIL? (extractCommitItem c false)` into
`R2_MonotoneFixpoint`, then for any well-formed replica `r` where every `c ∈ cs` is enabled
with globally fresh identities, and for EVERY permutation `cs'` of `cs`:
1. Replica merge across `cs'` equals serial execution `fireList r.live cs'`, and `cs'` is
   legally executable;
2. Every execution order `cs'` reaches the exact same live store as `cs`;
3. Every replica merge order reaches the exact same merged live store. -/
theorem admitted_R2_commits_merge_serially_all_orders {O R : Type*} [DecidableEq O]
    {label : O → R} {r : Replica O} (wf : r.WellFormed)
    (cs cs' : List (Commit O R)) (hPerm : cs.Perm cs')
    (hAdmitted : ∀ c ∈ cs, ∃ adm : AdmittedMeTTaIL (extractCommitItem c false),
      admitMeTTaIL? (extractCommitItem c false) = some adm ∧ adm.region = .R2_MonotoneFixpoint)
    (enabled : ∀ c ∈ cs, Enabled label r.live c)
    (fresh : GloballyFresh r.seen cs) :
    ((mergeAll r cs').live = fireList r.live cs' ∧ Executable label r.live cs') ∧
    fireList r.live cs' = fireList r.live cs ∧
    (mergeAll r cs').live = (mergeAll r cs).live := by
  have mono : ∀ c ∈ cs, c.Monotone := by
    intro c hc
    obtain ⟨adm, _, hR2⟩ := hAdmitted c hc
    exact extractCommitItem_R2_implies_monotone c false adm hR2
  have mono' : ∀ c ∈ cs', c.Monotone := fun c hc => mono c (hPerm.mem_iff.mpr hc)
  have enab' : ∀ c ∈ cs', Enabled label r.live c := fun c hc => enabled c (hPerm.mem_iff.mpr hc)
  have fresh' : GloballyFresh r.seen cs' := globallyFresh_perm hPerm fresh
  have hOrig := monotone_merge_legal wf cs mono enabled fresh
  have hPermMerge := monotone_merge_legal wf cs' mono' enab' fresh'
  have hFireEq : fireList r.live cs' = fireList r.live cs := by
    rw [fireList_of_monotone r.live cs' mono', fireList_of_monotone r.live cs mono,
      madeOf_perm hPerm]
  exact ⟨hPermMerge, hFireEq, hPermMerge.1.trans (hFireEq.trans hOrig.1.symm)⟩

/-- **End-to-End Resource-Basis Non-Encoding Theorem**:
No commit `e` admitted into `R0_Pure`, `R1_Relational`, or `R2_MonotoneFixpoint` can encode
a consuming `R3_AtomicTransform` commit `c` that strictly shrinks a label count at an
enabled store (`OccurrenceCommits.not_encodes_of_takeFree`). -/
theorem admitted_takeFree_cannot_encode_consuming_R3 {O R : Type*} [DecidableEq O]
    {label : O → R} {store : Finset O} {c e : Commit O R} {sealed : Bool}
    (hEnab : Enabled label store c)
    (hDrop : ¬ labels label store ≤ labels label (fire store c))
    (adm : AdmittedMeTTaIL (extractCommitItem e sealed))
    (hNonR3 : adm.region = .R0_Pure ∨ adm.region = .R1_Relational ∨ adm.region = .R2_MonotoneFixpoint) :
    ¬ Encodes label c e :=
  not_encodes_of_takeFree hEnab hDrop (extractCommitItem_nonR3_implies_takeFree e sealed adm hNonR3)

/-- Semantic extraction of a `MeTTaILItem` from a real `TransformQuantifiers.Footprints`
instance at a multiset of rows `rows` and store `M`, checking whether `every`/`all` has an
overlapping linear take conflict against `M`. -/
def extractQuantifierItem {ρ α : Type*} [DecidableEq α]
    (F : Footprints ρ α) (rows : Multiset ρ) (M : Multiset α) (q : QuantifierKind) :
    MeTTaILItem :=
  { spaceEffect := .linearTakeCommit
    quantifier := q
    hasLinearConflictInAll := q == .everyAllQuant && !decide (F.totalTake rows ≤ M) }

/-- **End-to-End `every`/`all` Admission Soundness**:
If `admitMeTTaIL?` admits `extractQuantifierItem F rows M .everyAllQuant`, then the
amalgamated take fits in `M`, `F.EveryStep` is enabled and functional at `M`, and its
diamond and box modalities coincide (`TransformQuantifiers.Footprints.dia_every_iff_box_every`). -/
theorem admitted_every_enabled_and_functional {ρ α : Type*} [DecidableEq α]
    (F : Footprints ρ α) (rows : Multiset ρ) (M : Multiset α)
    (adm : AdmittedMeTTaIL (extractQuantifierItem F rows M .everyAllQuant)) :
    F.totalTake rows ≤ M ∧
    F.EveryStep rows M (M - F.totalTake rows + F.totalWrite rows) ∧
    (∀ φ : Multiset α → Prop, Dia (F.EveryStep rows) φ M ↔ Box (F.EveryStep rows) φ M) := by
  have hNoConf := adm.allConflictFree rfl
  simp only [extractQuantifierItem, beq_self_eq_true, Bool.true_and, Bool.not_eq_false',
    decide_eq_true_eq] at hNoConf
  exact ⟨hNoConf, ⟨hNoConf, rfl⟩, F.dia_every_iff_box_every hNoConf⟩

/-- Semantic readout descriptor for `RegionQueries` folds:
- `collectFold`: a multiplicity-faithful fold carrying a count-recovery readout
  `recover (query f rows) = countQuery rows` (making it impossible for any idempotent
  monoid such as `MaxNat` or `Bool` to impersonate a `collectFold`);
- `idempotentPredicate`: a dedup-invariant fold into an idempotent target (`m + m = m`). -/
inductive ReadoutKind (R M : Type) [AddCommMonoid M] where
  | collectFold (f : R → M) (recover : M → ℕ)
      (hCount : ∀ rows : Multiset R, recover (query f rows) = countQuery rows)
  | idempotentPredicate (f : R → M) (hIdem : ∀ m : M, m + m = m)

/-- Canonical `collectQuery` readout: maps each row to its singleton `{r}` in `Multiset R`,
recovering exact multiplicity via `Multiset.card`. -/
def ReadoutKind.canonicalCollect (R : Type) : ReadoutKind R (Multiset R) :=
  .collectFold (fun r => {r}) Multiset.card (fun rows => by
    change Multiset.card (collectQuery rows) = countQuery rows
    rw [collectQuery_eq, countQuery_eq_card])

/-- Extract a `MeTTaILItem` from a real `RegionQueries` readout descriptor. When
`needsMultiplicity = true`, an idempotent predicate query attempts multiplicity-dropping
eager collapse and is caught by the `R5_ProofDAG` guard. -/
def extractQueryItem {R M : Type} [AddCommMonoid M]
    (kind : ReadoutKind R M) (needsMultiplicity : Bool) : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery
    quantifier := .eachQuant
    retainsProofIdentity := needsMultiplicity
    grading := match kind with
      | .collectFold _ _ _ => .ungraded
      | .idempotentPredicate _ _ =>
          if needsMultiplicity then .eagerPreSumPruning else .pointwiseGuard }

/-- **End-to-End `R5_ProofDAG` Query Factorization & Count Recovery**:
If `admitMeTTaIL? (extractQueryItem kind true) = some adm`, then:
1. `adm.region = .R5_ProofDAG`;
2. `kind` MUST be a multiplicity-faithful `.collectFold f recover hCount`;
3. `query f` factors uniquely through `RegionQueries.collectQuery` (`collect_initial`,
   `query_eq_queryHom_collect`) AND recovers exact row multiplicity `countQuery`. -/
theorem admitted_R5_query_recovers_count {R M : Type} [AddCommMonoid M]
    (kind : ReadoutKind R M)
    (adm : AdmittedMeTTaIL (extractQueryItem kind true)) :
    adm.region = .R5_ProofDAG ∧
    ∃ (f : R → M) (recover : M → ℕ)
      (hCount : ∀ rows : Multiset R, recover (query f rows) = countQuery rows),
      kind = .collectFold f recover hCount ∧
      (∀ rows : Multiset R, query f rows = queryHom f (collectQuery rows)) ∧
      (∀ rows : Multiset R, recover (query f rows) = countQuery rows) ∧
      (∃! h : Multiset R →+ M, ∀ r, h {r} = f r) := by
  cases kind with
  | idempotentPredicate f hIdem =>
      have hNoConf := adm.proofDAGSound rfl
      simp [extractQueryItem, MeTTaILItem.hasProofDAGConflict] at hNoConf
  | collectFold f recover hCount =>
      exact ⟨adm.regionExact.trans (by simp [extractQueryItem, classifyRegion]),
        f, recover, hCount, rfl,
        fun rows => query_eq_queryHom_collect f rows,
        hCount,
        collect_initial f⟩

/-- **Idempotent Monoids Cannot Impersonate `collectFold`**:
Over any inhabited `[DecidableEq R]`, NO idempotent monoid `M` (such as `MaxNat` or `Bool`)
can supply a `ReadoutKind.collectFold` count-recovery witness (`idempotent_query_not_count`). -/
theorem idempotent_monoid_cannot_be_collectFold {R M : Type} [DecidableEq R] [AddCommMonoid M]
    (hIdem : ∀ m : M, m + m = m) (r : R) (f : R → M) :
    ¬ ∃ recover : M → ℕ, ∀ rows : Multiset R, recover (query f rows) = countQuery rows :=
  idempotent_query_not_count hIdem f r

/-- **End-to-End `R5_ProofDAG` Refusal of Idempotent Predicate Queries**:
For ANY idempotent predicate query `(f, hIdem)` over any inhabited row type `[DecidableEq R]`,
`admitMeTTaIL?` refuses admitting it for multiplicity-retaining `R5_ProofDAG` (with
`.proofDAGIncompatible`), matching `RegionQueries.idempotent_query_not_count`. -/
theorem idempotent_query_refused_for_R5 {R M : Type} [DecidableEq R] [AddCommMonoid M]
    (f : R → M) (hIdem : ∀ m : M, m + m = m) (r : R) :
    diagnoseMeTTaIL (extractQueryItem (.idempotentPredicate f hIdem) true) =
      .error .proofDAGIncompatible ∧
    admitMeTTaIL? (extractQueryItem (.idempotentPredicate f hIdem) true) = none ∧
    ¬ ∃ g : M → ℕ, ∀ rows : Multiset R, g (query f rows) = countQuery rows :=
  ⟨rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ .proofDAGIncompatible rfl,
   idempotent_query_not_count hIdem f r⟩

/-! ## Section 6: Staged `Ind(GSLT)` Authority Extraction & Lifting -/

/-- Semantic stage authority descriptor for a query at stage `i` and stratum `k` of a
real directed `IndStageSystem D`:
- `positive`: positive (stratum-0) fragment, no `absent` queries;
- `coneSealed`: stratified stratum-`k + 1` query carrying a real `ConeSealedFrom` proof;
- `unsealed`: unsealed `absent` query with NO sealing authority. -/
inductive StageAuthority {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Mettapedia.OSLF.Binding.Signature} {Judg : Type}
    (D : IndStages.IndStageSystem I S Judg) (i : I) (k : ℕ) where
  | positive
  | coneSealed (P : Judg → Prop) (includeEqRw : Bool)
      (hSeal : IndNegationAuthority.ConeSealedFrom D i P includeEqRw)
      (hAbs : IndNegationAuthority.AbsentQueriesInCone D (k + 1) P)
  | unsealed

/-- Extract a `MeTTaILItem` directly from a real `StageAuthority D i k` witness. -/
def extractStagedItem {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Mettapedia.OSLF.Binding.Signature} {Judg : Type}
    {D : IndStages.IndStageSystem I S Judg} {i : I} {k : ℕ}
    (auth : StageAuthority D i k) : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery
    quantifier := .eachQuant
    hasHOBinderOrReflection := true
    negation := match auth with
      | .positive => .noNegation
      | .coneSealed _ _ _ _ => .sealedAbsent
      | .unsealed => .unsealedAbsent }

/-- **End-to-End Positive `Ind(GSLT)` Admission & Lifting**:
Positive staged authority is admitted into `R4_HOBinderSealed` without requiring sealing,
and every positive colimit derivation is witnessed at a single finite stage and persists
across all later stages (`ind_positive_compactness`). -/
theorem admitted_staged_positive_lifts
    {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Mettapedia.OSLF.Binding.Signature} {Judg : Type}
    (D : IndStages.IndStageSystem I S Judg) (i : I) (k : ℕ) :
    (∃ adm : AdmittedMeTTaIL (extractStagedItem (StageAuthority.positive (D := D) (i := i) (k := k))),
      admitMeTTaIL? (extractStagedItem (StageAuthority.positive (D := D) (i := i) (k := k))) = some adm ∧
      adm.region = .R4_HOBinderSealed ∧
      (extractStagedItem (StageAuthority.positive (D := D) (i := i) (k := k))).requiresSealing = false) ∧
    (∀ {Γ : Mettapedia.OSLF.Binding.Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ},
      IndStages.IndColimitPosDerives D H g →
      ∃ j : I, TheoryDerives (D.stage j) 0 H g ∧
        ∀ j' : I, j ≤ j' → TheoryDerives (D.stage j') 0 H g) := by
  refine ⟨?_, fun h => IndStages.ind_positive_compactness D h⟩
  obtain ⟨adm, hAdm, hReg⟩ :=
    (diagnoseMeTTaIL_ok_iff_admit (extractStagedItem (StageAuthority.positive (D := D) (i := i) (k := k)))
      .R4_HOBinderSealed).mp rfl
  exact ⟨adm, hAdm, hReg, rfl⟩

/-- **End-to-End Sealed Negation Admission & Lifting**:
Any staged authority `auth` admitted by `admitMeTTaIL?` with `requiresSealing = true` MUST
carry a real `ConeSealedFrom` witness (it can never be `.unsealed`), and every goal `g`
whose `absent` queries lie in that cone lifts soundly and completely across all stages `j ≥ i`
and `indColimit D` (`ind_cone_sealed_lifting`). -/
theorem admitted_staged_sealed_lifts
    {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Mettapedia.OSLF.Binding.Signature} {Judg : Type}
    [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    {D : IndStages.IndStageSystem I S Judg} {i : I} {k : ℕ}
    (auth : StageAuthority D i k)
    (adm : AdmittedMeTTaIL (extractStagedItem auth))
    (hReq : (extractStagedItem auth).requiresSealing = true) :
    ∃ (P : Judg → Prop) (includeEqRw : Bool),
      IndNegationAuthority.ConeSealedFrom D i P includeEqRw ∧
      ∀ {Γ : Mettapedia.OSLF.Binding.Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
        IndStages.GoalAbsentIn P g →
        (FHOProgramDerives (compileFiniteHO (D.stage i)) D.rank (k + 1) (packHyps H) (packGoal g) →
          IndStages.IndColimitDerives D (k + 1) H g ∧
          ∀ j : I, i ≤ j →
            FHOProgramDerives (compileFiniteHO (D.stage j)) D.rank (k + 1) (packHyps H) (packGoal g)) ∧
        (IndStages.IndColimitDerives D (k + 1) H g ↔
          ∃ j : I, i ≤ j ∧
            FHOProgramDerives (compileFiniteHO (D.stage j)) D.rank (k + 1) (packHyps H) (packGoal g)) := by
  cases auth with
  | positive =>
      simp [extractStagedItem, MeTTaILItem.requiresSealing] at hReq
  | unsealed =>
      have hS := adm.sealingSatisfied hReq
      simp [extractStagedItem] at hS
  | coneSealed P includeEqRw hSeal hAbs =>
      refine ⟨P, includeEqRw, hSeal, fun H g hG => ?_⟩
      have hLift := IndNegationAuthority.ind_cone_sealed_lifting hSeal hAbs H g hG
      exact ⟨hLift.2.1, hLift.2.2⟩

/-- **Universal Fail-Closed Refusal of Unsealed Staged Negation**:
For EVERY directed `IndStageSystem D`, stage `i`, and stratum `k`, `extractStagedItem .unsealed`
is unconditionally refused by both `diagnoseMeTTaIL` and `admitMeTTaIL?`. -/
theorem admitMeTTaIL?_refuses_all_unsealed_staged
    {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Mettapedia.OSLF.Binding.Signature} {Judg : Type}
    (D : IndStages.IndStageSystem I S Judg) (i : I) (k : ℕ) :
    diagnoseMeTTaIL (extractStagedItem (StageAuthority.unsealed (D := D) (i := i) (k := k))) =
      .error .unsealedNegationRequiresSealing ∧
    admitMeTTaIL? (extractStagedItem (StageAuthority.unsealed (D := D) (i := i) (k := k))) = none :=
  ⟨rfl, admitMeTTaIL?_eq_none_of_diagnose_error _ .unsealedNegationRequiresSealing rfl⟩

/-- **Concrete 2-Stage Unsealed Negation Refutation Witness**:
On `unsealedIndSystem`, `extractStagedItem .unsealed` is refused fail-closed, adding `p(c)`
at stage `1` refutes `absent p(c)` derived at stage `0`, and `¬ StratumSealedFrom unsealedIndSystem 0 0`. -/
theorem unsealed_staged_refused_and_refuted :
    diagnoseMeTTaIL (extractStagedItem (StageAuthority.unsealed
      (D := IndNegationAuthority.unsealedIndSystem) (i := 0) (k := 0))) =
      .error .unsealedNegationRequiresSealing ∧
    admitMeTTaIL? (extractStagedItem (StageAuthority.unsealed
      (D := IndNegationAuthority.unsealedIndSystem) (i := 0) (k := 0))) = none ∧
    FHOProgramDerives (compileFiniteHO (IndNegationAuthority.unsealedIndSystem.stage 0))
      IndNegationAuthority.unsealedIndSystem.rank 1
      (packHyps (Γ := []) [])
      (packGoal (Γ := []) (.absent .p () IndNegationAuthority.atomC)) ∧
    (¬ FHOProgramDerives (compileFiniteHO (IndNegationAuthority.unsealedIndSystem.stage 1))
      IndNegationAuthority.unsealedIndSystem.rank 1
      (packHyps (Γ := []) [])
      (packGoal (Γ := []) (.absent .p () IndNegationAuthority.atomC))) ∧
    ¬ IndNegationAuthority.StratumSealedFrom IndNegationAuthority.unsealedIndSystem 0 0 := by
  have hRef := IndNegationAuthority.ind_absent_breaks_colimit_monotonicity
  exact ⟨rfl,
    admitMeTTaIL?_eq_none_of_diagnose_error _ .unsealedNegationRequiresSealing rfl,
    hRef.1, hRef.2.2.2.1, hRef.2.2.2.2.2.2.2.2⟩

/-! ## Section 7: Positive (`R0`–`R7`) & Negative Separating Controls -/

namespace Controls

def posR0_pure : MeTTaILItem :=
  { spaceEffect := .pureReadFree, quantifier := .deterministic }

def posR1_ungradedRelational : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant }

def posR1_selectiveEagerPrune : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant,
    grading := .eagerPreSumPruning, semiring := .booleanOrSelective }

def posR2_monotone : MeTTaILItem :=
  { spaceEffect := .monotoneGrow, quantifier := .deterministic, negation := .noNegation }

def posR3_atomicTake : MeTTaILItem :=
  { spaceEffect := .linearTakeCommit, quantifier := .eachQuant }

def posR4_hoSealed : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant,
    rhsPolarity := .quotedValue, lowering := .preservePolarity,
    hasHOBinderOrReflection := true, negation := .sealedAbsent }

def posR5_proofDAG : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant, retainsProofIdentity := true }

def posR6_parallelFork : MeTTaILItem :=
  { spaceEffect := .monotoneGrow, quantifier := .eachQuant, parallelForkIndependent := true }

def posR7_optInForeign : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant,
    needsForeignSearch := true, explicitOptInForeign := true }

-- Negative controls covering all 9 refusal guards, including shadowing & monotonicity exploits
def neg_stripQuotation : MeTTaILItem :=
  { rhsPolarity := .quotedValue, lowering := .stripQuotation, hasHOBinderOrReflection := true }

def neg_execQuotedReturn : MeTTaILItem :=
  { rhsPolarity := .quotedValue, lowering := .executeQuotedAsActive,
    hasHOBinderOrReflection := true }

def neg_execOfQuotedAsActive : MeTTaILItem :=
  { rhsPolarity := .execOfQuoted, lowering := .executeQuotedAsActive,
    hasHOBinderOrReflection := true }

def neg_nonSelectivePrune : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant,
    grading := .eagerPreSumPruning, semiring := .additiveCounting }

def neg_unsealedNegation : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant, negation := .unsealedAbsent }

def neg_linearConflictAll : MeTTaILItem :=
  { spaceEffect := .linearTakeCommit, quantifier := .everyAllQuant,
    hasLinearConflictInAll := true }

def neg_cancellingMonotone : MeTTaILItem :=
  { spaceEffect := .monotoneGrow, quantifier := .deterministic, semiring := .cancellingRing }

def neg_proofDAGShadowsTake : MeTTaILItem :=
  { spaceEffect := .linearTakeCommit, retainsProofIdentity := true }

def neg_proofDAGDropsMultiplicity : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, retainsProofIdentity := true,
    grading := .eagerPreSumPruning, semiring := .booleanOrSelective }

def neg_parallelForkShadowsTake : MeTTaILItem :=
  { spaceEffect := .linearTakeCommit, parallelForkIndependent := true }

def neg_parallelForkShadowsNegation : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, negation := .sealedAbsent, parallelForkIndependent := true }

def neg_unoptedForeign : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery, quantifier := .eachQuant,
    needsForeignSearch := true, explicitOptInForeign := false }

private theorem admitMeTTaIL?_isSome_of_diagnose_ok {item : MeTTaILItem} {r : MAMRegion}
    (h : diagnoseMeTTaIL item = .ok r) : (admitMeTTaIL? item).isSome = true := by
  obtain ⟨adm, hAdm, _⟩ := (diagnoseMeTTaIL_ok_iff_admit item r).mp h
  rw [hAdm]; rfl

/-- **All Six Operational Planes Are Inhabited by Admitted Items** (`primaryPlane` surjective). -/
theorem primaryPlane_surjective_on_admitted :
    ∀ p : Plane, ∃ item, ∃ adm : AdmittedMeTTaIL item,
      admitMeTTaIL? item = some adm ∧ item.primaryPlane = p := by
  intro p
  cases p with
  | termAndBinder =>
      obtain ⟨adm, hAdm, _⟩ := (diagnoseMeTTaIL_ok_iff_admit posR0_pure .R0_Pure).mp rfl
      exact ⟨posR0_pure, adm, hAdm, rfl⟩
  | spaceAndCommit =>
      obtain ⟨adm, hAdm, _⟩ := (diagnoseMeTTaIL_ok_iff_admit posR3_atomicTake .R3_AtomicTransform).mp rfl
      exact ⟨posR3_atomicTake, adm, hAdm, rfl⟩
  | quantifierAndQuery =>
      obtain ⟨adm, hAdm, _⟩ :=
        (diagnoseMeTTaIL_ok_iff_admit posR1_ungradedRelational .R1_Relational).mp rfl
      exact ⟨posR1_ungradedRelational, adm, hAdm, rfl⟩
  | reflectionAndPolarity =>
      obtain ⟨adm, hAdm, _⟩ := (diagnoseMeTTaIL_ok_iff_admit posR4_hoSealed .R4_HOBinderSealed).mp rfl
      exact ⟨posR4_hoSealed, adm, hAdm, rfl⟩
  | gradingAndSelection =>
      obtain ⟨adm, hAdm, _⟩ :=
        (diagnoseMeTTaIL_ok_iff_admit posR1_selectiveEagerPrune .R1_Relational).mp rfl
      exact ⟨posR1_selectiveEagerPrune, adm, hAdm, rfl⟩
  | stageAndCoordination =>
      obtain ⟨adm, hAdm, _⟩ := (diagnoseMeTTaIL_ok_iff_admit posR2_monotone .R2_MonotoneFixpoint).mp rfl
      exact ⟨posR2_monotone, adm, hAdm, rfl⟩

/-- **All Positive Controls Admitted Into Their Exact Target MAM Regions (`R0`–`R7`)**. -/
theorem all_positive_controls_admitted :
    diagnoseMeTTaIL posR0_pure = .ok .R0_Pure ∧
    diagnoseMeTTaIL posR1_ungradedRelational = .ok .R1_Relational ∧
    diagnoseMeTTaIL posR1_selectiveEagerPrune = .ok .R1_Relational ∧
    diagnoseMeTTaIL posR2_monotone = .ok .R2_MonotoneFixpoint ∧
    diagnoseMeTTaIL posR3_atomicTake = .ok .R3_AtomicTransform ∧
    diagnoseMeTTaIL posR4_hoSealed = .ok .R4_HOBinderSealed ∧
    diagnoseMeTTaIL posR5_proofDAG = .ok .R5_ProofDAG ∧
    diagnoseMeTTaIL posR6_parallelFork = .ok .R6_ParallelFork ∧
    diagnoseMeTTaIL posR7_optInForeign = .ok .R7_OptInForeign ∧
    (admitMeTTaIL? posR0_pure).isSome = true ∧
    (admitMeTTaIL? posR1_ungradedRelational).isSome = true ∧
    (admitMeTTaIL? posR1_selectiveEagerPrune).isSome = true ∧
    (admitMeTTaIL? posR2_monotone).isSome = true ∧
    (admitMeTTaIL? posR3_atomicTake).isSome = true ∧
    (admitMeTTaIL? posR4_hoSealed).isSome = true ∧
    (admitMeTTaIL? posR5_proofDAG).isSome = true ∧
    (admitMeTTaIL? posR6_parallelFork).isSome = true ∧
    (admitMeTTaIL? posR7_optInForeign).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl,
   admitMeTTaIL?_isSome_of_diagnose_ok rfl⟩

/-- **All 12 Negative Separating Controls (All 9 Guards + Shadowing Exploits) Refused**. -/
theorem all_negative_controls_refused :
    diagnoseMeTTaIL neg_stripQuotation = .error .quotationErasureUnsound ∧
    diagnoseMeTTaIL neg_execQuotedReturn = .error .quotedReturnExecutedAsActive ∧
    diagnoseMeTTaIL neg_execOfQuotedAsActive = .error .quotedReturnExecutedAsActive ∧
    diagnoseMeTTaIL neg_nonSelectivePrune = .error .nonSelectiveEagerPruning ∧
    diagnoseMeTTaIL neg_unsealedNegation = .error .unsealedNegationRequiresSealing ∧
    diagnoseMeTTaIL neg_linearConflictAll = .error .linearConflictInAllGroup ∧
    diagnoseMeTTaIL neg_cancellingMonotone = .error .cancellingRingBreaksMonotonicity ∧
    diagnoseMeTTaIL neg_proofDAGShadowsTake = .error .proofDAGIncompatible ∧
    diagnoseMeTTaIL neg_proofDAGDropsMultiplicity = .error .proofDAGIncompatible ∧
    diagnoseMeTTaIL neg_parallelForkShadowsTake = .error .parallelForkUnsafe ∧
    diagnoseMeTTaIL neg_parallelForkShadowsNegation = .error .parallelForkUnsafe ∧
    diagnoseMeTTaIL neg_unoptedForeign = .error .foreignSearchNotOptedIn ∧
    admitMeTTaIL? neg_stripQuotation = none ∧
    admitMeTTaIL? neg_execQuotedReturn = none ∧
    admitMeTTaIL? neg_execOfQuotedAsActive = none ∧
    admitMeTTaIL? neg_nonSelectivePrune = none ∧
    admitMeTTaIL? neg_unsealedNegation = none ∧
    admitMeTTaIL? neg_linearConflictAll = none ∧
    admitMeTTaIL? neg_cancellingMonotone = none ∧
    admitMeTTaIL? neg_proofDAGShadowsTake = none ∧
    admitMeTTaIL? neg_proofDAGDropsMultiplicity = none ∧
    admitMeTTaIL? neg_parallelForkShadowsTake = none ∧
    admitMeTTaIL? neg_parallelForkShadowsNegation = none ∧
    admitMeTTaIL? neg_unoptedForeign = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl,
   admitMeTTaIL?_eq_none_of_diagnose_error _ _ rfl⟩

/-- **Concrete End-to-End Commit & Replica Controls**:
1. Real `ReplicaMerge.Controls.sends` commits are admitted into `R2_MonotoneFixpoint` and
   merge serially in BOTH forward and reverse order to `{0, 50, 51, 52}`;
2. Real `OccurrenceCommits.Controls.taker` is classified as `R3_AtomicTransform` (never
   `R2_MonotoneFixpoint`), and double-take fails serializability;
3. Real `ReplicaMerge.Controls.pUnlessQ` (unsealed absence query) is refused fail-closed by
   `admitMeTTaIL?`, matching its write-skew obstruction. -/
theorem real_commit_admission_and_calm_controls :
    ((mergeAll Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.holdsToken
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends.reverse).live = {0, 50, 51, 52} ∧
      Executable Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.label
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.holdsToken.live
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends.reverse) ∧
    (diagnoseMeTTaIL (extractCommitItem
        Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.taker false) =
        .ok .R3_AtomicTransform ∧
      ¬ SerialAt Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.label
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.holdsToken
        Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.taker
        Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.taker₂) ∧
    (admitMeTTaIL? (extractCommitItem
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.pUnlessQ false) = none ∧
      ¬ SerialAt Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.cellLabel
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.empty
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.pUnlessQ
        Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.qUnlessP) := by
  have hCalm := admitted_R2_commits_merge_serially_all_orders
    (label := Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls.label)
    Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.holdsToken_wellFormed
    Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends
    Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends.reverse
    (List.reverse_perm _).symm
    (by
      intro c hc
      simp only [Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact (diagnoseMeTTaIL_ok_iff_admit _ .R2_MonotoneFixpoint).mp rfl
      · exact (diagnoseMeTTaIL_ok_iff_admit _ .R2_MonotoneFixpoint).mp rfl
      · exact (diagnoseMeTTaIL_ok_iff_admit _ .R2_MonotoneFixpoint).mp rfl)
    (by
      intro c hc
      simp only [Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rw [Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.holdsToken_live]
      rcases hc with rfl | rfl | rfl <;>
        exact { taken_subset := by decide, kept_subset := by decide, apart := by decide,
                fresh := by decide, queries_hold := by simp })
    ⟨by
      intro c hc
      simp only [Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.sends, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide,
     by decide⟩
  refine ⟨⟨?_, hCalm.1.2⟩,
    ⟨rfl, Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.takers_double_take.1⟩,
    ⟨admitMeTTaIL?_eq_none_of_diagnose_error _ .unsealedNegationRequiresSealing rfl,
      Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.write_skew.1⟩⟩
  rw [hCalm.2.2]
  exact Mettapedia.GSLT.Coordination.ReplicaMerge.Controls.senders_serial.1

/-- **Concrete `TransformQuantifiers` Conflict Control**:
Two buyers competing for one token under `every`/`all` are refused fail-closed by
`admitMeTTaIL?`, whereas `each` on the exact same footprints is admitted into
`R3_AtomicTransform`. -/
theorem real_quantifier_conflict_control :
    diagnoseMeTTaIL (extractQuantifierItem
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.takers
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.bothRows
      ({Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.Atom.tok} : Multiset _)
      .everyAllQuant) = .error .linearConflictInAllGroup ∧
    admitMeTTaIL? (extractQuantifierItem
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.takers
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.bothRows
      ({Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.Atom.tok} : Multiset _)
      .everyAllQuant) = none ∧
    diagnoseMeTTaIL (extractQuantifierItem
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.takers
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.bothRows
      ({Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.Atom.tok} : Multiset _)
      .eachQuant) = .ok .R3_AtomicTransform := by
  have hNotLe : ¬ Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.takers.totalTake
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.bothRows ≤
      ({Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.Atom.tok} : Multiset _) :=
    Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.every_disabled_by_conflict.2
  have hErr : diagnoseMeTTaIL (extractQuantifierItem
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.takers
      Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.bothRows
      ({Mettapedia.Languages.MeTTa.TransformQuantifiers.Controls.Atom.tok} : Multiset _)
      .everyAllQuant) = .error .linearConflictInAllGroup := by
    simp [extractQuantifierItem, diagnoseMeTTaIL, MeTTaILItem.requiresSealing, hNotLe]
  exact ⟨hErr, admitMeTTaIL?_eq_none_of_diagnose_error _ _ hErr,
    by simp [extractQuantifierItem, diagnoseMeTTaIL, MeTTaILItem.requiresSealing, classifyRegion]⟩

section CoupledActivationControls

open FiniteEnvironmentCompilation
open AuthoritativeSlotTrailCompilation
open ScopedAuthoritativeSlotCompilation

def oneReg : Inventory Unit := { keys := [()], nodup := by decide }
def rootsOfNat (n : Nat) : List Nat := [n]
def rootsOfChoice (c : Nat) : List Nat := [100 + c]
def compileChoice (c : Nat) : Option Nat := some (10 + c)
def decodeChoice (code : Nat) : Nat := code - 10

def branchingCandidate : ActivationCandidate oneReg Nat Nat Nat Nat Nat :=
  { instructionPosition := 0
    state := { slots := fun _ => some (.value 7), trail := [] }
    trailCheckpoint := 0
    rootDescriptor := { declared := [7, 101, 102, 9] }
    sourceChoices := [1, 1, 2]
    fallbackState := 9 }

/-- **Coupled Static-Runtime Incompatibility Control**:
`posR0_pure` is individually admitted AND `branchingCandidate` is individually admitted
by `admitActivation?`, yet their joint admission FAILS CLOSED (`= none`) because `R0_Pure`
forbids multi-branch continuations; pairing the same `branchingCandidate` with
`posR1_ungradedRelational` SUCCEEDS and preserves exact duplicates `[1, 1, 2]`. -/
theorem coupled_activation_region_mismatch_control :
    (admitMeTTaIL? posR0_pure).isSome = true ∧
    (admitActivation? branchingCandidate rootsOfNat rootsOfChoice rootsOfNat compileChoice).isSome = true ∧
    admitMeTTaILWithActivation? posR0_pure branchingCandidate
      rootsOfNat rootsOfChoice rootsOfNat compileChoice = none ∧
    ∃ joint,
      admitMeTTaILWithActivation? posR1_ungradedRelational branchingCandidate
        rootsOfNat rootsOfChoice rootsOfNat compileChoice = some joint ∧
      joint.runtimeAdm.compiledChoices.map decodeChoice = [1, 1, 2] := by
  have hR0Adm : (admitMeTTaIL? posR0_pure).isSome = true :=
    admitMeTTaIL?_isSome_of_diagnose_ok (r := .R0_Pure) rfl
  have hActSome : (admitActivation? branchingCandidate rootsOfNat rootsOfChoice
      rootsOfNat compileChoice).isSome = true := by decide
  have hReject : admitMeTTaILWithActivation? posR0_pure branchingCandidate
      rootsOfNat rootsOfChoice rootsOfNat compileChoice = none :=
    admitMeTTaILWithActivation?_rejects_R0_branching posR0_pure branchingCandidate
      rootsOfNat rootsOfChoice rootsOfNat compileChoice rfl (by decide)
  obtain ⟨sAdm, hSAdm, hSReg⟩ :=
    (diagnoseMeTTaIL_ok_iff_admit posR1_ungradedRelational .R1_Relational).mp rfl
  cases hRAdm : admitActivation? branchingCandidate rootsOfNat rootsOfChoice
      rootsOfNat compileChoice with
  | none => simp [hRAdm] at hActSome
  | some rAdm =>
      have hCompat : regionCompatibleWithCandidate sAdm.region branchingCandidate = true := by
        simp [hSReg, regionCompatibleWithCandidate]
      have hJoint : admitMeTTaILWithActivation? posR1_ungradedRelational branchingCandidate
          rootsOfNat rootsOfChoice rootsOfNat compileChoice =
          some { staticAdm := sAdm, runtimeAdm := rAdm, compatible := hCompat } := by
        simp [admitMeTTaILWithActivation?, hSAdm, hRAdm, hCompat]
      refine ⟨hR0Adm, hActSome, hReject,
        { staticAdm := sAdm, runtimeAdm := rAdm, compatible := hCompat }, hJoint, ?_⟩
      exact rAdm.orderedChoices_exact decodeChoice (fun occ code h => by
        simp [compileChoice] at h; subst h; simp [decodeChoice])

end CoupledActivationControls

end Controls

end Mettapedia.GSLT.LanguageDef.MeTTaILCore
