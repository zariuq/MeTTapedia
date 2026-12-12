module

public import Mettapedia.Languages.ProcessCalculi.MORK.Space

/-!
# Authored Three-Phase Protocol over MORK

This module defines one authored priority protocol that can be realized by MM2
exec atoms:

```
Phase 1 — UNFOLD  (priorities  0..31):  Spawn N sub-queries + wait token
Phase 2 — BASE    (priorities 32..63):  Resolve leaf queries directly
Phase 3 — FOLD    (priorities 64..95):  Wait + all N sub-results → assembled result
```

It formalises the phase structure and its three canonical step types.
The bridge to MQ-calculus COMM is in `MORKCommBridge.lean`.

## Spec warning

This is not the raw MM2 scheduler semantics. Upstream MORK selects the first
serialized `exec` path in PathMap order and does not assign semantic meaning to
the numeric bands below. The bands are an authored convention of a hosted
query protocol. Future protocol realizations may:
- Change priority bands or introduce more phases
- Change how sub-query IDs are constructed (`sub-0-$qid` vs `(sub $k $qid)`)
- Extend the fold protocol to support streaming/incremental results

**Canary theorems** at the bottom of this file fail to compile if this authored
protocol changes. They are not conformance canaries for raw upstream MORK.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.MORK

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-! ## Phase type -/

/-- The three phases of the authored protocol; the kernel has no phases. -/
inductive Phase where
  | unfold : Phase   -- Phase 1: spawn sub-queries
  | base   : Phase   -- Phase 2: resolve leaf cases
  | fold   : Phase   -- Phase 3: assemble sub-results
  deriving Repr, DecidableEq

/-- Priority band for each phase (inclusive on both ends). -/
def phaseRange : Phase → ℕ × ℕ
  | .unfold => (0,  31)
  | .base   => (32, 63)
  | .fold   => (64, 95)

/-- A priority falls within its phase's range. -/
def inPhase (n : ℕ) (ph : Phase) : Prop :=
  (phaseRange ph).1 ≤ n ∧ n ≤ (phaseRange ph).2

/-! ## Step types -/

/-- An UNFOLD step: query `qid` is expanded into N sub-queries and a wait token.
    Phase 1 rule fires when `(metta-query qid lhs)` is in the space.
    It removes the original query and adds N sub-queries plus a wait atom. -/
structure UnfoldStep where
  /-- The original query ID atom (e.g., `(metta-query q0 expr)`) -/
  qid      : Atom
  /-- Sub-query IDs spawned (e.g., `(sub-0 q0)`, `(sub-1 q0)`, …) -/
  subQids  : List Atom
  /-- Wait token synchronizing fold; contains context for assembling -/
  waitAtom : Atom
  /-- Priority of the unfold exec rule -/
  priority : ℕ
  /-- Priority is in the unfold phase band -/
  inUnfold : inPhase priority .unfold
  deriving Repr

/-- A BASE step: query `qid` resolves directly (leaf case).
    Phase 2 rule fires when `(metta-query qid lhs)` is in the space and lhs
    matches a base case equation.  Produces `(metta-result qid rhs)`. -/
structure BaseStep where
  /-- The query ID atom -/
  qid    : Atom
  /-- The direct result atom -/
  result : Atom
  /-- Priority of the base exec rule -/
  priority : ℕ
  /-- Priority is in the base phase band -/
  inBase : inPhase priority .base
  deriving Repr

/-- A FOLD step: the wait token plus ALL sub-results are consumed and
    assembled into the final result.
    Phase 3 rule fires when:
    - `waitAtom` is in the space
    - All `subResults` (one per sub-query) are in the space
    Produces `(metta-result qid assembled)` and removes the wait + sub-results. -/
structure FoldStep where
  /-- The original query ID -/
  qid        : Atom
  /-- Wait token (consumed) -/
  waitAtom   : Atom
  /-- Sub-results consumed (ordered: sub-0 result first) -/
  subResults : List Atom
  /-- The assembled final result -/
  assembled  : Atom
  /-- Priority of the fold exec rule -/
  priority   : ℕ
  /-- Priority is in the fold phase band -/
  inFold     : inPhase priority .fold
  /-- Aggregation strategy (default: selectAll = non-deterministic) -/
  aggregator : FoldAggregator := .selectAll
  deriving Repr

/-! ## Phase ordering lemmas -/

/-- Phase ranges are mutually disjoint. -/
theorem phase_ranges_disjoint (p q : Phase) (h : p ≠ q)
    (n : ℕ) (hp : inPhase n p) (hq : inPhase n q) : False := by
  cases p <;> cases q <;> simp_all [inPhase, phaseRange] <;> omega

/-- Unfold priorities are strictly less than base priorities. -/
theorem unfold_lt_base (nu nb : ℕ) (hu : inPhase nu .unfold) (hb : inPhase nb .base) :
    nu < nb := by
  simp [inPhase, phaseRange] at *; omega

/-- Base priorities are strictly less than fold priorities. -/
theorem base_lt_fold (nb nf : ℕ) (hb : inPhase nb .base) (hf : inPhase nf .fold) :
    nb < nf := by
  simp [inPhase, phaseRange] at *; omega

/-- Unfold priorities are strictly less than fold priorities. -/
theorem unfold_lt_fold (nu nf : ℕ) (hu : inPhase nu .unfold) (hf : inPhase nf .fold) :
    nu < nf := by
  simp [inPhase, phaseRange] at *; omega

/-- Phase priority ordering is transitive: unfold < base < fold. -/
theorem phase_priority_monotone :
    ∀ nu nb nf : ℕ,
    inPhase nu .unfold → inPhase nb .base → inPhase nf .fold →
    nu < nb ∧ nb < nf := by
  intro nu nb nf hu hb hf
  exact ⟨unfold_lt_base nu nb hu hb, base_lt_fold nb nf hb hf⟩

/-! ## Step invariants -/

/-- An unfold step must spawn at least one sub-query. -/
def UnfoldStep.isNontrivial (step : UnfoldStep) : Prop :=
  step.subQids.length ≥ 1

/-- A fold step's sub-results list matches the unfold step's sub-queries. -/
def FoldStep.isCompatibleWith (fold : FoldStep) (unfold : UnfoldStep) : Prop :=
  fold.qid = unfold.qid ∧
  fold.subResults.length = unfold.subQids.length

/-- For a binary (N=2) fold step, the sub-results list has exactly 2 entries. -/
def FoldStep.isBinary (fold : FoldStep) : Prop :=
  fold.subResults.length = 2

/-- The "zero" sub-result in a binary fold (first sub-result, index 0). -/
def FoldStep.subResult0 (fold : FoldStep) (h : fold.isBinary) : Atom :=
  fold.subResults[0]'(by simp [FoldStep.isBinary] at h; omega)

/-- The "one" sub-result in a binary fold (second sub-result, index 1). -/
def FoldStep.subResult1 (fold : FoldStep) (h : fold.isBinary) : Atom :=
  fold.subResults[1]'(by simp [FoldStep.isBinary] at h; omega)

/-! ## Space transitions -/

/-- Apply an unfold step to a space: remove original query, add sub-queries + wait. -/
def applyUnfold (s : Space) (step : UnfoldStep) : Space :=
  let s1 := s.erase step.qid
  let s2 := step.subQids.foldl (· ∪ {·}) s1
  s2 ∪ {step.waitAtom}

/-- Apply a base step to a space: remove query, add result. -/
def applyBase (s : Space) (step : BaseStep) : Space :=
  (s.erase step.qid) ∪ {step.result}

/-- Apply a fold step to a space: remove wait + sub-results, add assembled result. -/
def applyFold (s : Space) (step : FoldStep) : Space :=
  let s1 := s.erase step.waitAtom
  let s2 := step.subResults.foldl (· \ {·}) s1
  s2 ∪ {step.assembled}

/-! ## Canary theorems
    These must pass at compile time. If MORK's phase protocol changes, update here. -/

section CanaryPhases

-- Phase ranges are what the spec says
example : phaseRange .unfold = (0, 31)  := rfl
example : phaseRange .base   = (32, 63) := rfl
example : phaseRange .fold   = (64, 95) := rfl

-- Phase ranges are disjoint (proved above)
#check @phase_ranges_disjoint

-- Priority ordering is proven
#check @phase_priority_monotone

-- inPhase is decidable (for concrete priorities)
example : inPhase 10 .unfold := by simp [inPhase, phaseRange]
example : inPhase 50 .base   := by simp [inPhase, phaseRange]
example : inPhase 80 .fold   := by simp [inPhase, phaseRange]
example : ¬ inPhase 50 .unfold := by simp [inPhase, phaseRange]
example : ¬ inPhase 80 .base   := by simp [inPhase, phaseRange]

-- FoldStep.isBinary and sub-result accessors typecheck
#check @FoldStep.subResult0
#check @FoldStep.subResult1

-- FoldAggregator and applyAggregator typecheck
#check @FoldAggregator
#check @applyAggregator

end CanaryPhases

/-! ## Fold aggregator theorems -/

/-- `selectFirst` returns the first sub-result when the list is non-empty. -/
theorem applyAggregator_selectFirst (rs : List Atom) (a : Atom) (htl : List Atom)
    (hrs : rs = a :: htl) :
    applyAggregator .selectFirst rs = some a := by
  simp [applyAggregator, hrs]

/-- `count` returns the cardinality of staged result support. -/
theorem applyAggregator_count (rs : List Atom) :
    applyAggregator .count rs =
      some (.grounded (.int (resultSupport rs).card)) := by
  simp [applyAggregator]

/-- `selectAll` returns the first sub-result (same as selectFirst at this level;
    the non-determinism of selectAll is captured by `NaryFoldPicksSubResult`
    in MORKCommBridge, not by `applyAggregator`). -/
theorem applyAggregator_selectAll_eq_selectFirst (rs : List Atom) :
    applyAggregator .selectAll rs = applyAggregator .selectFirst rs := by
  simp [applyAggregator]

/-- `sum` on an empty list returns 0. -/
theorem applyAggregator_sum_nil :
    applyAggregator .sum [] = some (.grounded (.int 0)) := rfl

/-- `count` on an empty list returns 0. -/
theorem applyAggregator_count_nil :
    applyAggregator .count [] = some (.grounded (.int 0)) := rfl

/-- `count` is permutation-invariant: reordering staged rows does not change support. -/
theorem applyAggregator_count_perm (rs rs' : List Atom) (hp : rs.Perm rs') :
    applyAggregator .count rs = applyAggregator .count rs' := by
  simp [applyAggregator, resultSupport, List.toFinset_eq_of_perm rs rs' hp]

/-- Repeating an already staged row does not change support count. -/
theorem applyAggregator_count_cons_of_mem (a : Atom) (rs : List Atom)
    (hmem : a ∈ rs) :
    applyAggregator .count (a :: rs) = applyAggregator .count rs := by
  simp [applyAggregator, resultSupport, hmem]

/-- Repeating an already staged row does not change support sum. -/
theorem applyAggregator_sum_cons_of_mem (a : Atom) (rs : List Atom)
    (hmem : a ∈ rs) :
    applyAggregator .sum (a :: rs) = applyAggregator .sum rs := by
  simp [applyAggregator, supportIntSum, resultSupport, hmem]

/-- `sum` is permutation-invariant: reordering matches doesn't change the sum.
    (Int addition is commutative, and filterMap preserves permutations.) -/
theorem applyAggregator_sum_perm (rs rs' : List Atom) (hp : rs.Perm rs') :
    applyAggregator .sum rs = applyAggregator .sum rs' := by
  simp [applyAggregator, supportIntSum, resultSupport,
    List.toFinset_eq_of_perm rs rs' hp]

/-- Default aggregator is `selectAll`. -/
theorem foldStep_default_aggregator (fold : FoldStep)
    (hdef : fold.aggregator = .selectAll) :
    applyAggregator fold.aggregator fold.subResults =
      fold.subResults.head? := by
  simp [hdef, applyAggregator]

/-! ## Aggregator consistency predicate -/

/-- The assembled result is consistent with the aggregator function.
    For `.selectAll`, any sub-result is valid (non-deterministic).
    For deterministic aggregators, assembled must equal `applyAggregator`.

    This is a `Prop` hypothesis, not a structure field — callers that need
    semantic guarantees require this as a precondition.  The Rust runtime
    enforces consistency via `finalize()` in `sinks.rs`. -/
def AggregatorConsistent (fold : FoldStep) : Prop :=
  match fold.aggregator with
  | .selectAll => fold.assembled ∈ fold.subResults
  | _ => applyAggregator fold.aggregator fold.subResults = some fold.assembled

/-- `selectAll` consistency: any member of `subResults` is a valid assembled result. -/
theorem aggregatorConsistent_selectAll (fold : FoldStep)
    (hagg : fold.aggregator = .selectAll)
    (hmem : fold.assembled ∈ fold.subResults) :
    AggregatorConsistent fold := by
  simp [AggregatorConsistent, hagg, hmem]

/-- `selectFirst` consistency: assembled = head of subResults. -/
theorem aggregatorConsistent_selectFirst (fold : FoldStep)
    (hagg : fold.aggregator = .selectFirst)
    (hne : fold.subResults ≠ [])
    (hassm : fold.assembled = fold.subResults.head hne) :
    AggregatorConsistent fold := by
  simp [AggregatorConsistent, hagg, applyAggregator, List.head?_eq_some_head hne, hassm]

/-- `count` consistency: assembled = grounded cardinality of result support. -/
theorem aggregatorConsistent_count (fold : FoldStep)
    (hagg : fold.aggregator = .count)
    (hassm : fold.assembled =
      .grounded (.int (resultSupport fold.subResults).card)) :
    AggregatorConsistent fold := by
  simp [AggregatorConsistent, hagg, applyAggregator, hassm]

/-- `sum` consistency: assembled = grounded sum of distinct integer results. -/
theorem aggregatorConsistent_sum (fold : FoldStep)
    (hagg : fold.aggregator = .sum)
    (hassm : fold.assembled = .grounded (.int
      (supportIntSum fold.subResults))) :
    AggregatorConsistent fold := by
  simp [AggregatorConsistent, hagg, applyAggregator, hassm]

/-- Forward direction: if `applyAggregator` produces `assembled`, then
    `AggregatorConsistent` holds.  For `selectAll`, this uses the fact
    that `head?` returns a member of the list. -/
theorem applyAggregator_implies_consistent (fold : FoldStep)
    (h : applyAggregator fold.aggregator fold.subResults = some fold.assembled) :
    AggregatorConsistent fold := by
  unfold AggregatorConsistent
  split
  · -- selectAll: applyAggregator returns head?, which is a member
    rename_i hagg
    rw [hagg] at h
    simp [applyAggregator] at h
    exact List.mem_of_head? h
  all_goals exact h

/-- `AggregatorConsistent` is satisfiable for every aggregator when
    `subResults` is non-empty: there always exists an `assembled` value
    that makes the predicate hold. -/
theorem aggregatorConsistent_exists (agg : FoldAggregator) (rs : List Atom) (hne : rs ≠ [])
    (qid waitAtom : Atom) (priority : ℕ) (inFold : inPhase priority .fold) :
    ∃ (a : Atom), AggregatorConsistent
      ⟨qid, waitAtom, rs, a, priority, inFold, agg⟩ := by
  cases agg with
  | selectAll =>
    exact ⟨rs.head hne, List.head_mem hne⟩
  | selectFirst =>
    exact ⟨rs.head hne, by simp [AggregatorConsistent, applyAggregator, List.head?_eq_some_head hne]⟩
  | count =>
    exact ⟨.grounded (.int (resultSupport rs).card),
      by simp [AggregatorConsistent, applyAggregator]⟩
  | sum =>
    exact ⟨.grounded (.int (supportIntSum rs)),
           by simp [AggregatorConsistent, applyAggregator]⟩

/-- `AggregatorConsistent` is decidable (uses `LawfulBEq Atom`). -/
instance instDecidableAggregatorConsistent (fold : FoldStep) :
    Decidable (AggregatorConsistent fold) := by
  unfold AggregatorConsistent
  cases fold.aggregator
  · exact decidable_of_iff (fold.subResults.contains fold.assembled) List.contains_iff_mem
  all_goals infer_instance

section AggregatorCanaries

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)

-- count of 3 sub-results = 3
example : applyAggregator .count [.symbol "a", .symbol "b", .symbol "c"] =
    some (.grounded (.int 3)) := rfl

-- selectFirst of 3 sub-results = first
example : applyAggregator .selectFirst [.symbol "a", .symbol "b", .symbol "c"] =
    some (.symbol "a") := rfl

-- sum of integer sub-results
example : applyAggregator .sum
    [.grounded (.int 10), .grounded (.int 20), .grounded (.int 5)] =
    some (.grounded (.int 35)) := rfl

-- sum ignores non-integer atoms
example : applyAggregator .sum
    [.grounded (.int 10), .symbol "x", .grounded (.int 5)] =
    some (.grounded (.int 15)) := rfl

-- count stages support: three occurrences at two distinct paths = 2
example : applyAggregator .count
    [.symbol "a", .symbol "a", .symbol "b"] =
    some (.grounded (.int 2)) := by decide

-- sum stages support: duplicate integer paths are reduced once
example : applyAggregator .sum
    [.grounded (.int 5), .grounded (.int 5), .grounded (.int 7)] =
    some (.grounded (.int 12)) := by decide

-- selectAll on empty = none
example : applyAggregator .selectAll ([] : List Atom) = none := rfl

end AggregatorCanaries

end Mettapedia.Languages.ProcessCalculi.MORK
