module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ZipperLexDelta
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetIncrementalState

/-!
# Incremental match maintenance for canonical bags and sets in Huet zippers

This module characterizes what a kept match at a canonical bag or set rests on, and gives exact
survival, invalidation, and incremental-completeness laws under edits in the bag, in a sub-bag
below a member, or above the bag.

## Main results

* **Footprint taxonomy and context independence** (`MatchScope`, `KeptMatch`, `BagRule`,
  `BagRule.matchesBag_iff`, `localMatchesAt_eq_localMatches`, `bagMatches_independent_of_context`,
  `localMatches_eq_of_bagTerm_eq`, `localSetMatches_eq_of_setTerm_eq`): local rewrite matches
  classify into `handsOn taken` (resting only on `taken ≤ B`), `singleMember m` (resting only on
  `m ∈ B`), and `wholeCarrier recorded` (resting on the full carrier `B = recorded`). Every local
  rule set is independent of the enclosing zipper and determined purely by the canonical carrier
  term, justifying hash-consed term-keyed match tables.
* **Edits in the bag or set** (`handsOn_survives_iff`, `handsOn_invalidated_iff`,
  `bag_incremental_matches_eq_full`, `binaryJoin_newMatches_probe_partner_bucket`,
  `set_handsOn_survives_iff`, `set_incremental_matches_eq_full`,
  `set_incremental_matches_with_retained_eq_full`, `wholeCarrier_invalidated_on_change`): exact
  multiplicity-aware survival and invalidation, disjoint incremental decomposition for bags and
  sets (including set-rewrite member retention via the rest and idempotent zero-probe re-addition),
  key-bucket probing for binary equi-joins via `MultisetIncrementalState.bucketOf`, and necessity
  of full recomputation for `wholeCarrier` rules whenever the carrier changes.
* **Edits in a sub-bag** (`subbag_step_eq_bag_update`, `subbag_step_preserves_siblings`,
  `subbag_step_flattening_and_unit`, `subtermSet_normPlug_subset`,
  `bagSubterms_normPlug_diff_subset`, `card_normBagSpineAncestors_le`): a step inside a member
  `m ∈ B` reduces to the bag delta `T_fire = {m}`, `M_fire = openMembers spec m'`; untouched
  siblings keep their canonical terms and kept matches unchanged; and across an arbitrary zipper
  of depth `d`, newly created canonical bag terms outside `new` are bounded by the ancestor spine
  (at most `bagFrameDepth spec z ≤ d`).
* **Edits above the bag** (`change_above_preserves_intact_bag`,
  `ancestor_bag_sibling_edit_preserves_subbag_matches`,
  `disjoint_rigid_branch_preserves_sibling_subbag`, `substBVar`, `hasFreeBVar`,
  `substBVar_eq_self_of_not_hasFreeBVar`, `binder_subst_above_preserves_closed_bag`,
  `binder_subst_open_bag_delta`, `openBVar_eq_self_of_not_hasFreeBVarGe`,
  `bag_collapse_unwraps_or_unit`, `cancel_above_eliminates_enclosing_container`): disjoint edits
  and intact transport preserve kept matches without recomputation; capture-avoiding de Bruijn
  substitution above a canonical bag leaves closed bags fixed and decomposes open bags into the
  exact delta of their open members; and collapse or cancellation removes the old container site
  cleanly.
* **Concrete positive and negative controls** (`control_pos_1` through `control_pos_5`,
  `control_neg_1` through `control_neg_4`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ZipperBagMatches

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ZipperLexDelta
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetIncrementalState

/-! ## Section 1: Rule footprints, kept matches, and context independence -/

section FootprintsAndContext

/-- Footprint classification of a kept match on a collection carrier:
- `handsOn taken`: a `HandsOn.whole` rewrite resting only on the consumed multiset `taken`.
- `singleMember member`: a single-member or congruence rewrite resting only on one member.
- `wholeCarrier recorded`: a non-`HandsOn` / rest-inspecting rewrite resting on the full carrier. -/
inductive MatchScope (H : Type*) where
  | handsOn (taken : Multiset (NormTerm H))
  | singleMember (member : NormTerm H)
  | wholeCarrier (recorded : Multiset (NormTerm H))
  deriving DecidableEq

/-- A kept match record stored at a canonical bag or set carrier. -/
structure KeptMatch (H R : Type*) where
  ruleId : R
  scope : MatchScope H
  made : Multiset (NormTerm H)
  deriving DecidableEq

/-- Local rule firing relation classified by footprint kind. -/
inductive RuleKind (H : Type*) where
  | handsOn (rel : Multiset (NormTerm H) → Multiset (NormTerm H) → Prop)
  | singleMember (rel : NormTerm H → Multiset (NormTerm H) → Prop)
  | wholeCarrier (rel : Multiset (NormTerm H) → Multiset (NormTerm H) → Prop)

/-- A named local collection rewrite rule. -/
structure BagRule (H R : Type*) where
  id : R
  kind : RuleKind H

/-- A collection of local rewrite rules for a carrier. -/
abbrev BagRuleSet (H R : Type*) := List (BagRule H R)

/-- Structural footprint validity of a scope in a bag `B`. -/
def MatchScope.ValidInBag {H : Type*} (B : Multiset (NormTerm H)) : MatchScope H → Prop
  | .handsOn taken => taken ≤ B
  | .singleMember m => m ∈ B
  | .wholeCarrier recorded => recorded = B

/-- Structural footprint validity of a scope in a canonical set `S`. -/
def MatchScope.ValidInSet {H : Type*} [DecidableEq H] (S : Finset (NormTerm H)) :
    MatchScope H → Prop
  | .handsOn taken => taken.toFinset ⊆ S
  | .singleMember m => m ∈ S
  | .wholeCarrier recorded => recorded = S.val

/-- Multiset consumed from bag `B` when a kept match fires. -/
def MatchScope.takenBag {H : Type*} : MatchScope H → Multiset (NormTerm H)
  | .handsOn taken => taken
  | .singleMember m => {m}
  | .wholeCarrier recorded => recorded

/-- Local `ZipperLexDelta.LocalEdit` induced by firing a kept match on a bag `B`. -/
def bagEditOfMatch {H R : Type*} (spec : CarrierSpec H) (B : Multiset (NormTerm H))
    (μ : KeptMatch H R) : LocalEdit H :=
  .bag spec B μ.scope.takenBag μ.made

/-- Rule-local firing condition depending only on the rule and the match's own footprint. -/
def BagRule.FiresOnScope {H R : Type*} (r : BagRule H R) (μ : KeptMatch H R) : Prop :=
  μ.ruleId = r.id ∧
  match r.kind, μ.scope with
  | .handsOn rel, .handsOn taken => rel taken μ.made
  | .singleMember rel, .singleMember m => rel m μ.made
  | .wholeCarrier rel, .wholeCarrier recorded => rel recorded μ.made
  | _, _ => False

/-- Direct matching relation of rule `r` on bag `B`. -/
def BagRule.MatchesBag {H R : Type*} (r : BagRule H R) (B : Multiset (NormTerm H))
    (μ : KeptMatch H R) : Prop :=
  μ.ruleId = r.id ∧
  match r.kind, μ.scope with
  | .handsOn rel, .handsOn taken => taken ≤ B ∧ rel taken μ.made
  | .singleMember rel, .singleMember m => m ∈ B ∧ rel m μ.made
  | .wholeCarrier rel, .wholeCarrier recorded => recorded = B ∧ rel B μ.made
  | _, _ => False

/-- Direct matching relation of rule `r` on canonical set `S`. -/
def BagRule.MatchesSet {H R : Type*} [DecidableEq H] (r : BagRule H R)
    (S : Finset (NormTerm H)) (μ : KeptMatch H R) : Prop :=
  μ.ruleId = r.id ∧
  match r.kind, μ.scope with
  | .handsOn rel, .handsOn taken => taken.toFinset ⊆ S ∧ rel taken μ.made
  | .singleMember rel, .singleMember m => m ∈ S ∧ rel m μ.made
  | .wholeCarrier rel, .wholeCarrier recorded => recorded = S.val ∧ rel S.val μ.made
  | _, _ => False

/-- Fundamental footprint factorization for bags: a rule matches `B` iff the match's scope is
valid in `B` and the rule fires on that scope alone. -/
theorem BagRule.matchesBag_iff {H R : Type*} (r : BagRule H R) (B : Multiset (NormTerm H))
    (μ : KeptMatch H R) :
    r.MatchesBag B μ ↔ μ.scope.ValidInBag B ∧ r.FiresOnScope μ := by
  unfold BagRule.MatchesBag BagRule.FiresOnScope MatchScope.ValidInBag
  cases r.kind <;> cases μ.scope <;> simp only [and_false]
  · tauto
  · tauto
  · constructor
    · rintro ⟨hid, rfl, hrel⟩
      exact ⟨rfl, hid, hrel⟩
    · rintro ⟨rfl, hid, hrel⟩
      exact ⟨hid, rfl, hrel⟩

/-- Fundamental footprint factorization for sets: a rule matches `S` iff the match's scope is
valid in `S` and the rule fires on that scope alone. -/
theorem BagRule.matchesSet_iff {H R : Type*} [DecidableEq H] (r : BagRule H R)
    (S : Finset (NormTerm H)) (μ : KeptMatch H R) :
    r.MatchesSet S μ ↔ μ.scope.ValidInSet S ∧ r.FiresOnScope μ := by
  unfold BagRule.MatchesSet BagRule.FiresOnScope MatchScope.ValidInSet
  cases r.kind <;> cases μ.scope <;> simp only [and_false]
  · tauto
  · tauto
  · constructor
    · rintro ⟨hid, rfl, hrel⟩
      exact ⟨rfl, hid, hrel⟩
    · rintro ⟨rfl, hid, hrel⟩
      exact ⟨hid, rfl, hrel⟩

/-- All locally valid kept matches of `rules` on bag `B`. -/
def localMatches {H R : Type*} (rules : BagRuleSet H R) (B : Multiset (NormTerm H)) :
    Set (KeptMatch H R) :=
  { μ | ∃ r ∈ rules, r.MatchesBag B μ }

/-- All locally valid kept matches of `rules` on canonical set `S`. -/
def localSetMatches {H R : Type*} [DecidableEq H] (rules : BagRuleSet H R)
    (S : Finset (NormTerm H)) : Set (KeptMatch H R) :=
  { μ | ∃ r ∈ rules, r.MatchesSet S μ }

/-- Whether some rule in `rules` fires on `μ`'s footprint alone. -/
def RuleSetFiresOnScope {H R : Type*} (rules : BagRuleSet H R) (μ : KeptMatch H R) : Prop :=
  ∃ r ∈ rules, r.FiresOnScope μ

theorem mem_localMatches_iff {H R : Type*} {rules : BagRuleSet H R}
    {B : Multiset (NormTerm H)} {μ : KeptMatch H R} :
    μ ∈ localMatches rules B ↔ μ.scope.ValidInBag B ∧ RuleSetFiresOnScope rules μ := by
  simp only [localMatches, Set.mem_ofPred_eq, RuleSetFiresOnScope, BagRule.matchesBag_iff]
  constructor
  · rintro ⟨r, hr, hval, hfire⟩
    exact ⟨hval, r, hr, hfire⟩
  · rintro ⟨hval, r, hr, hfire⟩
    exact ⟨r, hr, hval, hfire⟩

theorem mem_localSetMatches_iff {H R : Type*} [DecidableEq H] {rules : BagRuleSet H R}
    {S : Finset (NormTerm H)} {μ : KeptMatch H R} :
    μ ∈ localSetMatches rules S ↔ μ.scope.ValidInSet S ∧ RuleSetFiresOnScope rules μ := by
  simp only [localSetMatches, Set.mem_ofPred_eq, RuleSetFiresOnScope, BagRule.matchesSet_iff]
  constructor
  · rintro ⟨r, hr, hval, hfire⟩
    exact ⟨hval, r, hr, hfire⟩
  · rintro ⟨hval, r, hr, hfire⟩
    exact ⟨r, hr, hval, hfire⟩

theorem MatchScope.takenBag_le_of_validInBag {H : Type*} {B : Multiset (NormTerm H)}
    {sc : MatchScope H} (hval : sc.ValidInBag B) : sc.takenBag ≤ B := by
  cases sc with
  | handsOn taken => exact hval
  | singleMember m => exact Multiset.singleton_le.mpr hval
  | wholeCarrier recorded =>
      simp only [MatchScope.ValidInBag] at hval
      subst hval
      exact le_rfl

/-- Canonical bag term representing multiset `B` under carrier `spec`. -/
def bagTerm {H : Type*} [LinearOrder H] (spec : CarrierSpec H) (B : Multiset (NormTerm H)) :
    NormTerm H :=
  .app spec.head (toSortedList B)

/-- Canonical set term representing finset `S` under carrier `spec`. -/
def setTerm {H : Type*} [LinearOrder H] (spec : CarrierSpec H) (S : Finset (NormTerm H)) :
    NormTerm H :=
  .app spec.head (toSortedList S.val)

theorem bagTerm_eq_iff {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    {B₁ B₂ : Multiset (NormTerm H)} :
    bagTerm spec B₁ = bagTerm spec B₂ ↔ B₁ = B₂ := by
  simp [bagTerm, toSortedList_eq_iff]

theorem setTerm_eq_iff {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    {S₁ S₂ : Finset (NormTerm H)} :
    setTerm spec S₁ = setTerm spec S₂ ↔ S₁ = S₂ := by
  simp [setTerm, toSortedList_eq_iff, Finset.val_inj]

/-- Context-embedded kept matches at a bag `B` located at zipper `z`: those local matches whose
induced move is a valid `ZipperLexDelta.ValidMove` on `rawPlug z (bagTerm spec B)`. -/
def localMatchesAt {H R : Type*} [LinearOrder H] (rules : BagRuleSet H R) (laws : NormLaws H)
    (spec : CarrierSpec H) (z : Zipper H) (B : Multiset (NormTerm H)) : Set (KeptMatch H R) :=
  { μ | μ ∈ localMatches rules B ∧
        ValidMove laws (rawPlug z (bagTerm spec B)) ⟨z, bagEditOfMatch spec B μ⟩ }

/-- Every local match of a canonical bag lifts to a valid `ZipperLexDelta.ValidMove` at any
valid enclosing zipper `z`. -/
theorem localMatch_lifts_to_validMove {H R : Type*} [LinearOrder H]
    {rules : BagRuleSet H R} {laws : NormLaws H} {spec : CarrierSpec H}
    {z : Zipper H} {B : Multiset (NormTerm H)} {μ : KeptMatch H R}
    (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    (hz : ZipperValid laws z (bagTerm spec B))
    (hμ : μ ∈ localMatches rules B)
    (hcanMade : ∀ x ∈ μ.made, IsCanonical laws x) :
    ValidMove laws (rawPlug z (bagTerm spec B)) ⟨z, bagEditOfMatch spec B μ⟩ := by
  have hval : μ.scope.ValidInBag B := (mem_localMatches_iff.mp hμ).1
  refine ⟨rfl, hz, ?_⟩
  exact ⟨hspec, hkind, MatchScope.takenBag_le_of_validInBag hval, hcanMade⟩

/-- At any valid zipper `z`, the context-embedded match set coincides identically with the pure
local match set `localMatches rules B`. -/
theorem localMatchesAt_eq_localMatches {H R : Type*} [LinearOrder H]
    {rules : BagRuleSet H R} {laws : NormLaws H} {spec : CarrierSpec H}
    {z : Zipper H} {B : Multiset (NormTerm H)}
    (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    (hz : ZipperValid laws z (bagTerm spec B))
    (hcanMade : ∀ μ ∈ localMatches rules B, ∀ x ∈ μ.made, IsCanonical laws x) :
    localMatchesAt rules laws spec z B = localMatches rules B := by
  ext μ
  simp only [localMatchesAt, Set.mem_ofPred_eq]
  constructor
  · exact And.left
  · intro hμ
    exact ⟨hμ, localMatch_lifts_to_validMove hspec hkind hz hμ (hcanMade μ hμ)⟩

/-- Hash-consed cache context invariance: the valid local matches at a canonical bag `B` do not
depend on which valid enclosing zipper `z₁` or `z₂` surrounds `B`. -/
theorem bagMatches_independent_of_context {H R : Type*} [LinearOrder H]
    {rules : BagRuleSet H R} {laws : NormLaws H} {spec : CarrierSpec H}
    {z₁ z₂ : Zipper H} {B : Multiset (NormTerm H)}
    (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    (hz₁ : ZipperValid laws z₁ (bagTerm spec B))
    (hz₂ : ZipperValid laws z₂ (bagTerm spec B))
    (hcanMade : ∀ μ ∈ localMatches rules B, ∀ x ∈ μ.made, IsCanonical laws x) :
    localMatchesAt rules laws spec z₁ B = localMatchesAt rules laws spec z₂ B := by
  rw [localMatchesAt_eq_localMatches hspec hkind hz₁ hcanMade,
    localMatchesAt_eq_localMatches hspec hkind hz₂ hcanMade]

/-- Term-key cache soundness for bags: equal canonical bag terms determine identical local match
sets. -/
theorem localMatches_eq_of_bagTerm_eq {H R : Type*} [LinearOrder H]
    (rules : BagRuleSet H R) (spec : CarrierSpec H) {B₁ B₂ : Multiset (NormTerm H)}
    (heq : bagTerm spec B₁ = bagTerm spec B₂) :
    localMatches rules B₁ = localMatches rules B₂ := by
  rw [(bagTerm_eq_iff spec).mp heq]

/-- Term-key cache soundness for sets: equal canonical set terms determine identical local match
sets. -/
theorem localSetMatches_eq_of_setTerm_eq {H R : Type*} [LinearOrder H]
    (rules : BagRuleSet H R) (spec : CarrierSpec H) {S₁ S₂ : Finset (NormTerm H)}
    (heq : setTerm spec S₁ = setTerm spec S₂) :
    localSetMatches rules S₁ = localSetMatches rules S₂ := by
  rw [(setTerm_eq_iff spec).mp heq]

end FootprintsAndContext

/-! ## Section 2: Invalidation and incremental completeness for edits in the bag or set -/

section InBagAndSetUpdates

variable {H R : Type*} [DecidableEq H]

/-- Exact survival criterion for a `handsOn` footprint `T` when removing `T_fire ≤ B` from `B`:
`T` survives in `B - T_fire` iff `T + T_fire ≤ B` (equivalently, every atom's remaining count
covers `T`). -/
theorem handsOn_survives_iff {B T T_fire : Multiset (NormTerm H)} (hT_fire : T_fire ≤ B) :
    T ≤ B - T_fire ↔ T + T_fire ≤ B := by
  rw [Multiset.le_iff_count, Multiset.le_iff_count]
  constructor
  · intro h a
    have hfa : T_fire.count a ≤ B.count a := Multiset.le_iff_count.mp hT_fire a
    have ha := h a
    rw [Multiset.count_sub] at ha
    rw [Multiset.count_add]
    omega
  · intro h a
    have ha := h a
    rw [Multiset.count_add] at ha
    rw [Multiset.count_sub]
    omega

/-- Pointwise multiplicity form of `handsOn` survival. -/
theorem handsOn_survives_iff_count {B T T_fire : Multiset (NormTerm H)} :
    T ≤ B - T_fire ↔ ∀ a, T.count a ≤ (B - T_fire).count a :=
  Multiset.le_iff_count

/-- Unconditional survival under disjointness: if `T` and `T_fire` share no atoms, then any
`T ≤ B` survives removing `T_fire`. -/
theorem handsOn_survives_of_disjoint {B T T_fire : Multiset (NormTerm H)}
    (hTB : T ≤ B) (hdisj : Disjoint T T_fire) :
    T ≤ B - T_fire := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_sub]
  by_cases ha : a ∈ T
  · have hnot : a ∉ T_fire := Multiset.disjoint_left.mp hdisj ha
    rw [Multiset.count_eq_zero_of_notMem hnot, Nat.sub_zero]
    exact Multiset.le_iff_count.mp hTB a
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-- Exact invalidation ("taken back") characterization for a `handsOn` footprint `T ≤ B`:
removing `T_fire` invalidates `T` iff some atom `a ∈ T_fire` has its multiplicity dropped strictly
below `T.count a`. -/
theorem handsOn_invalidated_iff {B T T_fire : Multiset (NormTerm H)} (hTB : T ≤ B) :
    ¬ (T ≤ B - T_fire) ↔ ∃ a ∈ T_fire, (B - T_fire).count a < T.count a := by
  rw [Multiset.le_iff_count]
  push Not
  constructor
  · rintro ⟨a, hlt⟩
    refine ⟨a, ?_, hlt⟩
    by_contra hnot
    rw [Multiset.count_sub, Multiset.count_eq_zero_of_notMem hnot, Nat.sub_zero] at hlt
    exact absurd hlt (not_lt_of_ge (Multiset.le_iff_count.mp hTB a))
  · rintro ⟨a, _, hlt⟩
    exact ⟨a, hlt⟩

/-- Multiplicity contrast for a duplicate atom: when `B` contains at least `2` copies of `a` and
`T_fire = {a}`, a match needing `{a}` survives while a match needing `{a, a}` survives iff `B` had
at least `3` copies (in particular, when `B.count a = 2`, `{a}` survives and `{a, a}` is taken
back). -/
theorem multiplicity_two_survival_vs_invalidation {B : Multiset (NormTerm H)} {a : NormTerm H}
    (hcnt : B.count a = 2) :
    ({a} : Multiset (NormTerm H)) ≤ B - {a} ∧
      ¬ (({a, a} : Multiset (NormTerm H)) ≤ B - {a}) := by
  constructor
  · rw [Multiset.le_iff_count]
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp [hcnt]
    · simp [hxa]
  · intro hle
    have ha := Multiset.le_iff_count.mp hle a
    have hpair : (({a, a} : Multiset (NormTerm H)).count a) = 2 := by
      change (a ::ₘ ({a} : Multiset (NormTerm H))).count a = 2
      simp
    rw [hpair, Multiset.count_sub, Multiset.count_singleton_self, hcnt] at ha
    omega

/-- Exact survival criterion for a `singleMember` footprint `m` when removing `T_fire` from `B`. -/
theorem singleMember_survives_iff {B T_fire : Multiset (NormTerm H)} {m : NormTerm H} :
    m ∈ B - T_fire ↔ T_fire.count m < B.count m := by
  rw [← Multiset.count_pos, Multiset.count_sub]
  omega

/-- Exact invalidation criterion for a `singleMember` footprint `m ∈ B`: removing `T_fire` takes
`m` back iff `m ∈ T_fire` and `B.count m ≤ T_fire.count m`. -/
theorem singleMember_invalidated_iff {B T_fire : Multiset (NormTerm H)} {m : NormTerm H}
    (hm : m ∈ B) :
    m ∉ B - T_fire ↔ m ∈ T_fire ∧ B.count m ≤ T_fire.count m := by
  rw [singleMember_survives_iff, not_lt]
  constructor
  · intro hle
    have hpos : 0 < B.count m := Multiset.count_pos.mpr hm
    exact ⟨Multiset.count_pos.mp (lt_of_lt_of_le hpos hle), hle⟩
  · exact And.right

/-- Exact survival predicate for a kept match across a bag update `B ↦ B - T_fire + M_fire`. -/
def survivesBagStep (B T_fire M_fire : Multiset (NormTerm H)) (μ : KeptMatch H R) : Prop :=
  match μ.scope with
  | .handsOn taken => taken ≤ B - T_fire
  | .singleMember m => m ∈ B - T_fire
  | .wholeCarrier recorded => recorded = B - T_fire + M_fire

/-- Exact incremental probe predicate: scopes that were not already valid in `B - T_fire` (or, for
`wholeCarrier`, any time the bag actually changed). -/
def newlyEnabledBagStep (B T_fire M_fire : Multiset (NormTerm H)) (μ : KeptMatch H R) : Prop :=
  match μ.scope with
  | .handsOn taken => ∃ a ∈ M_fire, (B - T_fire).count a < taken.count a
  | .singleMember m => m ∈ M_fire ∧ m ∉ B - T_fire
  | .wholeCarrier _ => B - T_fire + M_fire ≠ B

/-- Surviving subset of kept matches retained across `B ↦ B - T_fire + M_fire`. -/
def survivingBagMatches (kept : Set (KeptMatch H R))
    (B T_fire M_fire : Multiset (NormTerm H)) : Set (KeptMatch H R) :=
  { μ ∈ kept | survivesBagStep B T_fire M_fire μ }

/-- Newly probed matches touching `M_fire` (plus `wholeCarrier` recomputation when `B' ≠ B`). -/
def newBagMatchesTouching (rules : BagRuleSet H R)
    (B T_fire M_fire : Multiset (NormTerm H)) : Set (KeptMatch H R) :=
  { μ ∈ localMatches rules (B - T_fire + M_fire) | newlyEnabledBagStep B T_fire M_fire μ }

/-- Incremental bag match-table update operator. -/
def updateBagMatches (rules : BagRuleSet H R) (B : Multiset (NormTerm H))
    (kept : Set (KeptMatch H R)) (T_fire M_fire : Multiset (NormTerm H)) :
    Set (KeptMatch H R) :=
  survivingBagMatches kept B T_fire M_fire ∪ newBagMatchesTouching rules B T_fire M_fire

/-- Helper: a `handsOn` footprint valid in `B_rem + M_fire` fails to lie in `B_rem` iff some
added atom `a ∈ M_fire` exceeds `B_rem.count a` in `T`. -/
theorem handsOn_newlyEnabled_iff {B_rem M_fire T : Multiset (NormTerm H)}
    (hT : T ≤ B_rem + M_fire) :
    ¬ (T ≤ B_rem) ↔ ∃ a ∈ M_fire, B_rem.count a < T.count a := by
  rw [Multiset.le_iff_count]
  push Not
  constructor
  · rintro ⟨a, hlt⟩
    refine ⟨a, ?_, hlt⟩
    by_contra hnot
    have hle := Multiset.le_iff_count.mp hT a
    rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot, add_zero] at hle
    exact absurd hlt (not_lt_of_ge hle)
  · rintro ⟨a, _, hlt⟩
    exact ⟨a, hlt⟩

/-- Exact disjointness of surviving and newly probed bag matches. -/
theorem survivingBagMatches_disjoint_new (rules : BagRuleSet H R)
    (B T_fire M_fire : Multiset (NormTerm H)) :
    Disjoint (survivingBagMatches (localMatches rules B) B T_fire M_fire)
      (newBagMatchesTouching rules B T_fire M_fire) := by
  rw [Set.disjoint_left]
  intro μ hsurv hnew
  rcases hsurv with ⟨hμB, hsurv_sc⟩
  rcases hnew with ⟨_, hnew_sc⟩
  have hvalB : μ.scope.ValidInBag B := (mem_localMatches_iff.mp hμB).1
  cases hsc : μ.scope with
  | handsOn taken =>
      simp only [survivesBagStep, newlyEnabledBagStep, hsc] at hsurv_sc hnew_sc
      rcases hnew_sc with ⟨a, _, hlt⟩
      exact absurd hlt (not_lt_of_ge (Multiset.le_iff_count.mp hsurv_sc a))
  | singleMember m =>
      simp only [survivesBagStep, newlyEnabledBagStep, hsc] at hsurv_sc hnew_sc
      exact hnew_sc.2 hsurv_sc
  | wholeCarrier recorded =>
      simp only [survivesBagStep, newlyEnabledBagStep, hsc] at hsurv_sc hnew_sc
      simp only [MatchScope.ValidInBag, hsc] at hvalB
      exact hnew_sc (hsurv_sc.symm.trans hvalB)

/-- Exact incremental discovery and completeness for bags: retaining surviving matches and probing
only newly enabled scopes touching `M_fire` reproduces `localMatches rules ((B - T_fire) + M_fire)`
with zero false positives and zero missed matches. -/
theorem bag_incremental_matches_eq_full (rules : BagRuleSet H R)
    (B T_fire M_fire : Multiset (NormTerm H)) :
    updateBagMatches rules B (localMatches rules B) T_fire M_fire =
      localMatches rules (B - T_fire + M_fire) := by
  ext μ
  simp only [updateBagMatches, survivingBagMatches, newBagMatchesTouching,
    Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hμB, hsurv⟩ | ⟨hμB', _⟩)
    · rw [mem_localMatches_iff] at hμB ⊢
      refine ⟨?_, hμB.2⟩
      cases hsc : μ.scope with
      | handsOn taken =>
          simp only [survivesBagStep, hsc] at hsurv
          exact le_trans hsurv (Multiset.le_add_right _ _)
      | singleMember m =>
          simp only [survivesBagStep, hsc] at hsurv
          exact Multiset.mem_add.mpr (Or.inl hsurv)
      | wholeCarrier recorded =>
          simp only [survivesBagStep, hsc] at hsurv
          exact hsurv
    · exact hμB'
  · intro hμB'
    have hfact := mem_localMatches_iff.mp hμB'
    rcases hfact with ⟨hval', hfire⟩
    cases hsc : μ.scope with
    | handsOn taken =>
        simp only [MatchScope.ValidInBag, hsc] at hval'
        by_cases hrem : taken ≤ B - T_fire
        · left
          refine ⟨mem_localMatches_iff.mpr ⟨?_, hfire⟩, ?_⟩
          · simp only [MatchScope.ValidInBag, hsc]
            exact le_trans hrem (Multiset.sub_le_self B T_fire)
          · simp only [survivesBagStep, hsc]
            exact hrem
        · right
          refine ⟨hμB', ?_⟩
          simp only [newlyEnabledBagStep, hsc]
          exact (handsOn_newlyEnabled_iff hval').mp hrem
    | singleMember m =>
        simp only [MatchScope.ValidInBag, hsc] at hval'
        by_cases hrem : m ∈ B - T_fire
        · left
          refine ⟨mem_localMatches_iff.mpr ⟨?_, hfire⟩, ?_⟩
          · simp only [MatchScope.ValidInBag, hsc]
            exact Multiset.mem_of_le (Multiset.sub_le_self B T_fire) hrem
          · simp only [survivesBagStep, hsc]
            exact hrem
        · right
          refine ⟨hμB', ?_⟩
          simp only [newlyEnabledBagStep, hsc]
          rcases Multiset.mem_add.mp hval' with h | hm
          · exact absurd h hrem
          · exact ⟨hm, hrem⟩
    | wholeCarrier recorded =>
        simp only [MatchScope.ValidInBag, hsc] at hval'
        by_cases heq : B - T_fire + M_fire = B
        · left
          refine ⟨mem_localMatches_iff.mpr ⟨?_, hfire⟩, ?_⟩
          · simp only [MatchScope.ValidInBag, hsc]
            exact hval'.trans heq
          · simp only [survivesBagStep, hsc]
            exact hval'
        · right
          refine ⟨hμB', ?_⟩
          simp only [newlyEnabledBagStep, hsc]
          exact heq

/-- A rule set has no `wholeCarrier` rules (every rule is `handsOn` or `singleMember`). -/
def IsLocalRuleSet (rules : BagRuleSet H R) : Prop :=
  ∀ r ∈ rules, match r.kind with | .wholeCarrier _ => False | _ => True

/-- When `M_fire = 0` on a local (`handsOn` / `singleMember`) rule set, zero new matches are
probed: the updated match set is purely the surviving subset of kept matches. -/
theorem bag_pure_removal_zero_new_probes {rules : BagRuleSet H R}
    (hloc : IsLocalRuleSet rules) (B T_fire : Multiset (NormTerm H)) :
    newBagMatchesTouching rules B T_fire 0 = ∅ ∧
      survivingBagMatches (localMatches rules B) B T_fire 0 =
        localMatches rules (B - T_fire) := by
  have hempty : newBagMatchesTouching rules B T_fire 0 = ∅ := by
    ext μ
    simp only [newBagMatchesTouching, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hμ hnew
    rcases hμ with ⟨r, hr, hmatch⟩
    have hr_loc := hloc r hr
    cases hkind : r.kind with
    | handsOn rel =>
        cases hsc : μ.scope with
        | handsOn taken =>
            simp only [newlyEnabledBagStep, hsc] at hnew
            rcases hnew with ⟨a, ha0, _⟩
            exact Multiset.notMem_zero a ha0
        | singleMember _ | wholeCarrier _ =>
            simp [BagRule.MatchesBag, hkind, hsc] at hmatch
    | singleMember rel =>
        cases hsc : μ.scope with
        | singleMember m =>
            simp only [newlyEnabledBagStep, hsc] at hnew
            exact Multiset.notMem_zero m hnew.1
        | handsOn _ | wholeCarrier _ =>
            simp [BagRule.MatchesBag, hkind, hsc] at hmatch
    | wholeCarrier _ =>
        simp [hkind] at hr_loc
  refine ⟨hempty, ?_⟩
  have hfull := bag_incremental_matches_eq_full rules B T_fire 0
  rw [updateBagMatches, hempty, Set.union_empty, add_zero] at hfull
  exact hfull

/-- Elementary multiset left-cancellation for subtraction. -/
theorem multiset_add_sub_cancel_left {α : Type*} [DecidableEq α] (A B : Multiset α) :
    A + B - A = B := by
  refine Multiset.ext.mpr fun x => ?_
  rw [Multiset.count_sub, Multiset.count_add]
  omega

/-- If `{a, b} ≤ S`, then `b ∈ S - {a}` (including when `a = b`, where `S` has at least `2` copies). -/
theorem mem_sub_singleton_of_pair_le {α : Type*} [DecidableEq α]
    {S : Multiset α} {a b : α} (h : ({a, b} : Multiset α) ≤ S) : b ∈ S - {a} := by
  rw [← Multiset.count_pos, Multiset.count_sub]
  have hc := Multiset.le_iff_count.mp h b
  change (a ::ₘ ({b} : Multiset α)).count b ≤ S.count b at hc
  by_cases hba : b = a
  · subst hba
    simp at hc ⊢
    omega
  · simp [hba] at hc ⊢
    omega

/-- Binary equi-join incremental bucket probing: for any newly enabled pair `{a, b}` sharing
key `key a = key b` in `B' = B - T_fire + M_fire` (meaning `{a, b} ≤ B'` and
`¬ ({a, b} ≤ B - T_fire)`), at least one element of `{a, b}` lies in `M_fire` and the pair
occurs in that element's key-indexed bucket `bucketOf key (key a) B'` (equivalently, the partner
lies in `bucketOf key (key a) (B' - {x})` for the newly added element `x ∈ M_fire`). -/
theorem binaryJoin_newMatches_probe_partner_bucket {K : Type*} [DecidableEq K]
    (key : NormTerm H → K) {B T_fire M_fire : Multiset (NormTerm H)} {a b : NormTerm H}
    (hab : key a = key b)
    (hnew_valid : ({a, b} : Multiset (NormTerm H)) ≤ B - T_fire + M_fire)
    (hnot_rem : ¬ (({a, b} : Multiset (NormTerm H)) ≤ B - T_fire)) :
    ({a, b} : Multiset (NormTerm H)) ≤ bucketOf key (key a) (B - T_fire + M_fire) ∧
      ((a ∈ M_fire ∧ b ∈ bucketOf key (key a) ((B - T_fire + M_fire) - {a})) ∨
       (b ∈ M_fire ∧ a ∈ bucketOf key (key b) ((B - T_fire + M_fire) - {b}))) := by
  set B' := B - T_fire + M_fire
  have hbuck : ({a, b} : Multiset (NormTerm H)) ≤ bucketOf key (key a) B' :=
    (pair_mem_same_key_iff_bucket key hab B').mp hnew_valid
  refine ⟨hbuck, ?_⟩
  rcases (handsOn_newlyEnabled_iff hnew_valid).mp hnot_rem with ⟨x, hxM, hxlt⟩
  have hx_pair : x ∈ ({a, b} : Multiset (NormTerm H)) :=
    Multiset.count_pos.mp (Nat.zero_lt_of_lt hxlt)
  change x ∈ a ::ₘ ({b} : Multiset (NormTerm H)) at hx_pair
  rcases Multiset.mem_cons.mp hx_pair with hxa | hxb
  · rw [hxa] at hxM
    exact Or.inl ⟨hxM, mem_bucketOf.mpr ⟨mem_sub_singleton_of_pair_le hnew_valid, hab.symm⟩⟩
  · have hxeqb : x = b := Multiset.mem_singleton.mp hxb
    rw [hxeqb] at hxM
    have hcomm : ({b, a} : Multiset (NormTerm H)) ≤ B' := by
      have heq : ({b, a} : Multiset (NormTerm H)) = ({a, b} : Multiset (NormTerm H)) := by
        change b ::ₘ a ::ₘ 0 = a ::ₘ b ::ₘ 0
        exact Multiset.cons_swap b a 0
      rwa [heq]
    exact Or.inr ⟨hxM, mem_bucketOf.mpr ⟨mem_sub_singleton_of_pair_le hcomm, hab⟩⟩

omit [DecidableEq H] in
/-- Exact `wholeCarrier` invalidation: whenever `B' ≠ B`, no `wholeCarrier` match of `B` remains
valid in `B'`. -/
theorem wholeCarrier_invalidated_on_change {rules : BagRuleSet H R}
    {B B' : Multiset (NormTerm H)} (hne : B' ≠ B) {μ : KeptMatch H R}
    (hrec : ∃ recorded, μ.scope = .wholeCarrier recorded)
    (hμB : μ ∈ localMatches rules B) :
    μ ∉ localMatches rules B' := by
  rcases hrec with ⟨recorded, hsc⟩
  intro hμB'
  have h1 := (mem_localMatches_iff.mp hμB).1
  have h2 := (mem_localMatches_iff.mp hμB').1
  simp only [MatchScope.ValidInBag, hsc] at h1 h2
  exact hne (h2.symm.trans h1)

/-! ### Exact set-carrier invalidation and incremental completeness -/

/-- Set-rewrite retention reduction: when a set rewrite consumes `T_fire ⊆ S` while retaining
`T_kept ⊆ T_fire` via the rest, the remaining set `(S \ T_fire) ∪ T_kept` equals
`S \ (T_fire \ T_kept)`. -/
theorem set_sdiff_union_retained_eq {S T_fire T_kept : Finset (NormTerm H)}
    (hT_fire : T_fire ⊆ S) (hT_kept : T_kept ⊆ T_fire) :
    (S \ T_fire) ∪ T_kept = S \ (T_fire \ T_kept) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hxS, hxF⟩ | hxK)
    · exact ⟨hxS, fun h => hxF h.1⟩
    · exact ⟨hT_fire (hT_kept hxK), fun h => h.2 hxK⟩
  · rintro ⟨hxS, hnot⟩
    by_cases hxK : x ∈ T_kept
    · exact Or.inr hxK
    · exact Or.inl ⟨hxS, fun hxF => hnot ⟨hxF, hxK⟩⟩

/-- Exact survival criterion for a `handsOn` set footprint `F ⊆ S` under effective removal
`T_eff`: `F` survives in `S \ T_eff` iff `Disjoint F T_eff`. -/
theorem set_handsOn_survives_iff {S T_eff F : Finset (NormTerm H)} (hFS : F ⊆ S) :
    F ⊆ S \ T_eff ↔ Disjoint F T_eff := by
  rw [Finset.subset_iff, Finset.disjoint_left]
  constructor
  · intro h a haF
    exact (Finset.mem_sdiff.mp (h haF)).2
  · intro h a haF
    exact Finset.mem_sdiff.mpr ⟨hFS haF, h haF⟩

/-- Exact invalidation criterion for a `handsOn` set footprint `F ⊆ S`: `F` is taken back iff
some removed element `a ∈ T_eff` lies in `F`. -/
theorem set_handsOn_invalidated_iff {S T_eff F : Finset (NormTerm H)} (hFS : F ⊆ S) :
    ¬ (F ⊆ S \ T_eff) ↔ ∃ a ∈ T_eff, a ∈ F := by
  rw [set_handsOn_survives_iff hFS, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨a, haF, haT⟩; exact ⟨a, haT, haF⟩
  · rintro ⟨a, haT, haF⟩; exact ⟨a, haF, haT⟩

/-- Exact newly-enabled criterion for a `handsOn` set footprint `F ⊆ S_rem ∪ M_fire`: `F` fails
to lie in `S_rem` iff `F` intersects the effective strictly new set `M_eff = M_fire \ S_rem`. -/
theorem set_handsOn_newlyEnabled_iff {S_rem M_fire F : Finset (NormTerm H)}
    (hF : F ⊆ S_rem ∪ M_fire) :
    ¬ (F ⊆ S_rem) ↔ ∃ a ∈ M_fire \ S_rem, a ∈ F := by
  rw [Finset.subset_iff]
  push Not
  constructor
  · rintro ⟨a, haF, haNot⟩
    rcases Finset.mem_union.mp (hF haF) with haRem | haM
    · exact absurd haRem haNot
    · exact ⟨a, Finset.mem_sdiff.mpr ⟨haM, haNot⟩, haF⟩
  · rintro ⟨a, haEff, haF⟩
    exact ⟨a, haF, (Finset.mem_sdiff.mp haEff).2⟩

/-- Exact survival predicate for a kept match across a set update `S ↦ (S \ T_eff) ∪ M_fire`. -/
def survivesSetStep (S T_eff M_fire : Finset (NormTerm H)) (μ : KeptMatch H R) : Prop :=
  match μ.scope with
  | .handsOn taken => taken.toFinset ⊆ S \ T_eff
  | .singleMember m => m ∈ S \ T_eff
  | .wholeCarrier recorded => recorded = ((S \ T_eff) ∪ M_fire).val

/-- Exact incremental probe predicate on a set update: probes only matches touching
`M_eff = M_fire \ (S \ T_eff)` (plus `wholeCarrier` recomputation when `S' ≠ S`). -/
def newlyEnabledSetStep (S T_eff M_fire : Finset (NormTerm H)) (μ : KeptMatch H R) : Prop :=
  let S_rem := S \ T_eff
  let M_eff := M_fire \ S_rem
  match μ.scope with
  | .handsOn taken => ∃ a ∈ M_eff, a ∈ taken.toFinset
  | .singleMember m => m ∈ M_eff
  | .wholeCarrier _ => S_rem ∪ M_fire ≠ S

/-- Surviving subset of kept set matches across `S ↦ (S \ T_eff) ∪ M_fire`. -/
def survivingSetMatches (kept : Set (KeptMatch H R))
    (S T_eff M_fire : Finset (NormTerm H)) : Set (KeptMatch H R) :=
  { μ ∈ kept | survivesSetStep S T_eff M_fire μ }

/-- Newly probed set matches touching `M_eff = M_fire \ (S \ T_eff)`. -/
def newSetMatchesTouching (rules : BagRuleSet H R)
    (S T_eff M_fire : Finset (NormTerm H)) : Set (KeptMatch H R) :=
  { μ ∈ localSetMatches rules ((S \ T_eff) ∪ M_fire) | newlyEnabledSetStep S T_eff M_fire μ }

/-- Incremental set match-table update operator. -/
def updateSetMatches (rules : BagRuleSet H R) (S : Finset (NormTerm H))
    (kept : Set (KeptMatch H R)) (T_eff M_fire : Finset (NormTerm H)) :
    Set (KeptMatch H R) :=
  survivingSetMatches kept S T_eff M_fire ∪ newSetMatchesTouching rules S T_eff M_fire

/-- Exact disjointness of surviving and newly probed set matches. -/
theorem survivingSetMatches_disjoint_new (rules : BagRuleSet H R)
    (S T_eff M_fire : Finset (NormTerm H)) :
    Disjoint (survivingSetMatches (localSetMatches rules S) S T_eff M_fire)
      (newSetMatchesTouching rules S T_eff M_fire) := by
  rw [Set.disjoint_left]
  intro μ hsurv hnew
  rcases hsurv with ⟨hμS, hsurv_sc⟩
  rcases hnew with ⟨_, hnew_sc⟩
  have hvalS : μ.scope.ValidInSet S := (mem_localSetMatches_iff.mp hμS).1
  cases hsc : μ.scope with
  | handsOn taken =>
      simp only [survivesSetStep, newlyEnabledSetStep, hsc] at hsurv_sc hnew_sc
      rcases hnew_sc with ⟨a, haEff, haT⟩
      exact (Finset.mem_sdiff.mp haEff).2 (hsurv_sc haT)
  | singleMember m =>
      simp only [survivesSetStep, newlyEnabledSetStep, hsc] at hsurv_sc hnew_sc
      exact (Finset.mem_sdiff.mp hnew_sc).2 hsurv_sc
  | wholeCarrier recorded =>
      simp only [survivesSetStep, newlyEnabledSetStep, hsc] at hsurv_sc hnew_sc
      simp only [MatchScope.ValidInSet, hsc] at hvalS
      exact hnew_sc (Finset.val_injective (hsurv_sc.symm.trans hvalS))

/-- Exact incremental discovery and completeness for canonical sets. -/
theorem set_incremental_matches_eq_full (rules : BagRuleSet H R)
    (S T_eff M_fire : Finset (NormTerm H)) :
    updateSetMatches rules S (localSetMatches rules S) T_eff M_fire =
      localSetMatches rules ((S \ T_eff) ∪ M_fire) := by
  ext μ
  simp only [updateSetMatches, survivingSetMatches, newSetMatchesTouching,
    Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hμS, hsurv⟩ | ⟨hμS', _⟩)
    · rw [mem_localSetMatches_iff] at hμS ⊢
      refine ⟨?_, hμS.2⟩
      cases hsc : μ.scope with
      | handsOn taken =>
          simp only [survivesSetStep, hsc] at hsurv
          exact hsurv.trans Finset.subset_union_left
      | singleMember m =>
          simp only [survivesSetStep, hsc] at hsurv
          exact Finset.mem_union_left M_fire hsurv
      | wholeCarrier recorded =>
          simp only [survivesSetStep, hsc] at hsurv
          exact hsurv
    · exact hμS'
  · intro hμS'
    rcases mem_localSetMatches_iff.mp hμS' with ⟨hval', hfire⟩
    cases hsc : μ.scope with
    | handsOn taken =>
        simp only [MatchScope.ValidInSet, hsc] at hval'
        by_cases hrem : taken.toFinset ⊆ S \ T_eff
        · left
          refine ⟨mem_localSetMatches_iff.mpr ⟨?_, hfire⟩, ?_⟩
          · simp only [MatchScope.ValidInSet, hsc]
            exact hrem.trans Finset.sdiff_subset
          · simp only [survivesSetStep, hsc]
            exact hrem
        · right
          refine ⟨hμS', ?_⟩
          simp only [newlyEnabledSetStep, hsc]
          exact (set_handsOn_newlyEnabled_iff hval').mp hrem
    | singleMember m =>
        simp only [MatchScope.ValidInSet, hsc] at hval'
        by_cases hrem : m ∈ S \ T_eff
        · left
          refine ⟨mem_localSetMatches_iff.mpr ⟨?_, hfire⟩, ?_⟩
          · simp only [MatchScope.ValidInSet, hsc]
            exact Finset.sdiff_subset hrem
          · simp only [survivesSetStep, hsc]
            exact hrem
        · right
          refine ⟨hμS', ?_⟩
          simp only [newlyEnabledSetStep, hsc]
          rcases Finset.mem_union.mp hval' with h | hm
          · exact absurd h hrem
          · exact Finset.mem_sdiff.mpr ⟨hm, hrem⟩
    | wholeCarrier recorded =>
        simp only [MatchScope.ValidInSet, hsc] at hval'
        by_cases heq : (S \ T_eff) ∪ M_fire = S
        · left
          refine ⟨mem_localSetMatches_iff.mpr ⟨?_, hfire⟩, ?_⟩
          · simp only [MatchScope.ValidInSet, hsc]
            exact hval'.trans (congrArg Finset.val heq)
          · simp only [survivesSetStep, hsc]
            exact hval'
        · right
          refine ⟨hμS', ?_⟩
          simp only [newlyEnabledSetStep, hsc]
          exact heq

/-- Exact set-carrier update with member retention via the rest (`T_kept ⊆ T_fire ⊆ S`):
updating with `T_eff = T_fire \ T_kept` matches `((S \ T_fire) ∪ T_kept) ∪ M_fire` identically. -/
theorem set_incremental_matches_with_retained_eq_full (rules : BagRuleSet H R)
    {S T_fire T_kept : Finset (NormTerm H)} (M_fire : Finset (NormTerm H))
    (hT_fire : T_fire ⊆ S) (hT_kept : T_kept ⊆ T_fire) :
    updateSetMatches rules S (localSetMatches rules S) (T_fire \ T_kept) M_fire =
      localSetMatches rules (((S \ T_fire) ∪ T_kept) ∪ M_fire) := by
  rw [set_sdiff_union_retained_eq hT_fire hT_kept]
  exact set_incremental_matches_eq_full rules S (T_fire \ T_kept) M_fire

/-- Idempotent set re-addition triggers zero new probes: when `M_eff = M_fire \ (S \ T_eff) = ∅`
(equivalently `M_fire ⊆ S \ T_eff`) on a local rule set, zero new matches can appear. -/
theorem set_idempotent_add_zero_new {rules : BagRuleSet H R}
    (hloc : IsLocalRuleSet rules) {S T_eff M_fire : Finset (NormTerm H)}
    (heff : M_fire \ (S \ T_eff) = ∅) :
    newSetMatchesTouching rules S T_eff M_fire = ∅ ∧
      survivingSetMatches (localSetMatches rules S) S T_eff M_fire =
        localSetMatches rules ((S \ T_eff) ∪ M_fire) := by
  have hempty : newSetMatchesTouching rules S T_eff M_fire = ∅ := by
    ext μ
    simp only [newSetMatchesTouching, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hμ hnew
    rcases hμ with ⟨r, hr, hmatch⟩
    have hr_loc := hloc r hr
    cases hkind : r.kind with
    | handsOn rel =>
        cases hsc : μ.scope with
        | handsOn taken =>
            simp only [newlyEnabledSetStep, hsc, heff] at hnew
            rcases hnew with ⟨a, ha0, _⟩
            exact Finset.notMem_empty a ha0
        | singleMember _ | wholeCarrier _ =>
            simp [BagRule.MatchesSet, hkind, hsc] at hmatch
    | singleMember rel =>
        cases hsc : μ.scope with
        | singleMember m =>
            simp only [newlyEnabledSetStep, hsc, heff] at hnew
            exact Finset.notMem_empty m hnew
        | handsOn _ | wholeCarrier _ =>
            simp [BagRule.MatchesSet, hkind, hsc] at hmatch
    | wholeCarrier _ =>
        simp [hkind] at hr_loc
  refine ⟨hempty, ?_⟩
  have hfull := set_incremental_matches_eq_full rules S T_eff M_fire
  rw [updateSetMatches, hempty, Set.union_empty] at hfull
  exact hfull

end InBagAndSetUpdates

/-! ## Section 3: Edits in a sub-bag and exact spine invalidation complexity -/

section SubBagAndSpine

variable {H R : Type*} [LinearOrder H]

/-- Sub-bag update reduces to a single-member bag delta: rewriting a member `m ∈ B` to `m'`
inside a canonical bag `B` yields the exact bag delta `T_fire = {m}`, `M_fire = openMembers spec m'`.
When the resulting bag does not collapse, its normalized carrier term is `bagTerm spec B'` and
its local matches equal `updateBagMatches rules B (localMatches rules B) {m} M_fire`. -/
theorem subbag_step_eq_bag_update {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    (rules : BagRuleSet H R) {B : Multiset (NormTerm H)} {m m' : NormTerm H}
    (hcan : IsCanonical laws (bagTerm spec B)) (hm : m ∈ B) :
    let M_fire : Multiset (NormTerm H) := (openMembers spec m' : List (NormTerm H))
    let B' : Multiset (NormTerm H) := B - {m} + M_fire
    rawFrame (.bagF spec (B - {m})) m = bagTerm spec B ∧
      normFrame laws (.bagF spec (B - {m})) m' = wrapCarrier spec (toSortedList B') ∧
      updateBagMatches rules B (localMatches rules B) {m} M_fire = localMatches rules B' ∧
      (collapses spec (toSortedList B') = false →
        normFrame laws (.bagF spec (B - {m})) m' = bagTerm spec B') := by
  dsimp only
  have hraw : rawFrame (.bagF spec (B - {m})) m = bagTerm spec B := by
    simp only [rawFrame, bagTerm]
    congr 2
    have hcons : m ::ₘ (B - {m}) = (B - {m}) + {m} := by
      rw [add_comm]
      rfl
    rw [hcons, Multiset.sub_add_cancel (Multiset.singleton_le.mpr hm)]
  have hopenB : ∀ a ∈ B, openMembers spec a = [a] := by
    intro a ha
    exact canonical_carrier_openMembers hLaws hspec hcan a (mem_toSortedList.mpr ha)
  have hopenRest : ∀ a ∈ B - {m}, openMembers spec a = [a] :=
    fun a ha => hopenB a (Multiset.mem_of_le (Multiset.sub_le_self B {m}) ha)
  have hnorm :
      normFrame laws (.bagF spec (B - {m})) m' =
        wrapCarrier spec (toSortedList (B - {m} + (openMembers spec m' : Multiset (NormTerm H)))) := by
    simp only [normFrame, normApp, findCarrier_of_mem hLaws hspec]
    rw [canonicalizeMembers_bag_cons spec hkind hopenRest m']
  refine ⟨hraw, hnorm, bag_incremental_matches_eq_full rules B {m} _, ?_⟩
  intro hnc
  rw [hnorm, wrapCarrier_of_not_collapses hnc]
  rfl

/-- Sibling preservation under a sub-bag step `m ↦ m'`:
1. Every sibling `m₂ ∈ B - {m}` remains in `B' = B - {m} + openMembers spec m'`.
2. Every `singleMember m₂` match of `B` with `m₂ ∈ B - {m}` survives in `B'`.
3. Every `handsOn T` match of `B` disjoint from `{m}` (i.e., `m ∉ T`) survives in `B'`. -/
theorem subbag_step_preserves_siblings (spec : CarrierSpec H) (rules : BagRuleSet H R)
    {B : Multiset (NormTerm H)} {m m' : NormTerm H} :
    let M_fire : Multiset (NormTerm H) := (openMembers spec m' : List (NormTerm H))
    let B' : Multiset (NormTerm H) := B - {m} + M_fire
    (∀ m₂ ∈ B - {m}, m₂ ∈ B') ∧
      (∀ μ ∈ localMatches rules B, ∀ m₂ ∈ B - {m},
        μ.scope = .singleMember m₂ → μ ∈ localMatches rules B') ∧
      (∀ μ ∈ localMatches rules B, ∀ T,
        μ.scope = .handsOn T → m ∉ T → μ ∈ localMatches rules B') := by
  dsimp only
  refine ⟨fun m₂ hm₂ => Multiset.mem_add.mpr (Or.inl hm₂), ?_, ?_⟩
  · intro μ hμ m₂ hm₂ hsc
    rw [mem_localMatches_iff] at hμ ⊢
    refine ⟨?_, hμ.2⟩
    simp only [MatchScope.ValidInBag, hsc]
    exact Multiset.mem_add.mpr (Or.inl hm₂)
  · intro μ hμ T hsc hmT
    rw [mem_localMatches_iff] at hμ ⊢
    refine ⟨?_, hμ.2⟩
    have hTB : T ≤ B := by
      have hv := hμ.1
      simp only [MatchScope.ValidInBag, hsc] at hv
      exact hv
    have hdisj : Disjoint T ({m} : Multiset (NormTerm H)) := by
      rw [Multiset.disjoint_left]
      intro a haT haM
      rw [Multiset.mem_singleton.mp haM] at haT
      exact hmT haT
    simp only [MatchScope.ValidInBag, hsc]
    exact le_trans (handsOn_survives_of_disjoint hTB hdisj) (Multiset.le_add_right _ _)

/-- Flattening and unit specialization of `openMembers` in a sub-bag step:
1. If `m' = .app spec.head cs` with `spec.flatten = true` and `spec.unit ≠ some m'`, then
   `openMembers spec m' = cs`, so `M_fire` probes the flattened members `cs`.
2. If `spec.unit = some m'`, then `openMembers spec m' = []`, so `M_fire = 0` probes zero new
   matches on any local rule set; moreover, if `B - {m} = 0`, the bag collapses to `m'`, and if
   `B - {m} = {x}` with `spec.flatten = true`, it unwraps to `x`. -/
theorem subbag_step_flattening_and_unit (spec : CarrierSpec H) (rules : BagRuleSet H R)
    (hloc : IsLocalRuleSet rules) (B : Multiset (NormTerm H)) (m : NormTerm H) :
    (∀ cs, spec.flatten = true → spec.unit ≠ some (.app spec.head cs) →
      openMembers spec (.app spec.head cs) = cs) ∧
    (∀ u, spec.unit = some u →
      openMembers spec u = [] ∧
      newBagMatchesTouching rules B {m} (openMembers spec u : List (NormTerm H)) = ∅ ∧
      (B - {m} = 0 → wrapCarrier spec (toSortedList (B - {m} + (openMembers spec u : Multiset (NormTerm H)))) = u) ∧
      (∀ x, B - {m} = {x} → spec.flatten = true →
        wrapCarrier spec (toSortedList (B - {m} + (openMembers spec u : Multiset (NormTerm H)))) = x)) := by
  refine ⟨?_, ?_⟩
  · intro cs hfl hnu
    simp [openMembers, hfl, hnu]
  · intro u hu
    have hopen : openMembers spec u = [] := by simp [openMembers, hu]
    refine ⟨hopen, ?_, ?_, ?_⟩
    · rw [hopen]
      exact (bag_pure_removal_zero_new_probes hloc B {m}).1
    · intro hzero
      rw [hopen, hzero]
      have h0 :
          toSortedList ((0 : Multiset (NormTerm H)) + (([] : List (NormTerm H)) : Multiset (NormTerm H))) =
            [] := by
        simp [toSortedList]
      rw [h0]
      simp [wrapCarrier, hu]
    · intro x hsing hfl
      rw [hopen, hsing]
      have h1 :
          toSortedList (({x} : Multiset (NormTerm H)) + (([] : List (NormTerm H)) : Multiset (NormTerm H))) =
            [x] := by
        simpa using toSortedList_singleton x
      rw [h1]
      simp [wrapCarrier, hfl]

/-! ### Subterm sets and exact ancestor-spine invalidation bound -/

mutual
  /-- Finset of all canonical subterms occurring in `t` (the exact set of hash-consed term keys
  present in `t`). -/
  def subtermSet : NormTerm H → Finset (NormTerm H)
    | t@(.atom _) => {t}
    | t@(.bvar _) => {t}
    | t@(.lam b) => insert t (subtermSet b)
    | t@(.app _ args) => insert t (subtermSetList args)

  /-- Union of `subtermSet` over a list of terms. -/
  def subtermSetList : List (NormTerm H) → Finset (NormTerm H)
    | [] => ∅
    | x :: xs => subtermSet x ∪ subtermSetList xs
end

theorem self_mem_subtermSet (t : NormTerm H) : t ∈ subtermSet t := by
  cases t <;> simp [subtermSet]

theorem subtermSet_subset_subtermSetList {x : NormTerm H} {xs : List (NormTerm H)}
    (hx : x ∈ xs) : subtermSet x ⊆ subtermSetList xs := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
      simp only [subtermSetList]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Finset.subset_union_left
      · exact (ih hmem).trans Finset.subset_union_right

theorem mem_subtermSetList_iff {xs : List (NormTerm H)} {u : NormTerm H} :
    u ∈ subtermSetList xs ↔ ∃ x ∈ xs, u ∈ subtermSet x := by
  induction xs with
  | nil => simp [subtermSetList]
  | cons a xs ih =>
      simp only [subtermSetList, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hu | ⟨x, hx, hu⟩)
        · exact ⟨a, Or.inl rfl, hu⟩
        · exact ⟨x, Or.inr hx, hu⟩
      · rintro ⟨x, rfl | hx, hu⟩
        · exact Or.inl hu
        · exact Or.inr ⟨x, hx, hu⟩

/-- Immediate sibling subterms stored inside a single zipper frame `f`. -/
def frameSiblings : Frame H → Finset (NormTerm H)
  | .lamF => ∅
  | .rigidF _ l r => l.toFinset ∪ r.toFinset
  | .bagF _ rest => rest.toFinset
  | .setF _ rest => rest
  | .vecF _ l r => l.toFinset ∪ r.toFinset

/-- All subterms occurring inside any immediate sibling of frame `f`. -/
def frameSiblingSubterms (f : Frame H) : Finset (NormTerm H) :=
  (frameSiblings f).biUnion subtermSet

theorem subtermSet_subset_rawFrame (f : Frame H) (t : NormTerm H) :
    subtermSet t ⊆ subtermSet (rawFrame f t) := by
  cases f with
  | lamF =>
      simp only [rawFrame, subtermSet]
      exact Finset.subset_insert _ _
  | rigidF h l r =>
      simp only [rawFrame, subtermSet]
      exact (subtermSet_subset_subtermSetList (by simp)).trans (Finset.subset_insert _ _)
  | bagF spec rest =>
      simp only [rawFrame, subtermSet]
      exact (subtermSet_subset_subtermSetList (mem_toSortedList.mpr (Multiset.mem_cons_self t rest))).trans
        (Finset.subset_insert _ _)
  | setF spec rest =>
      simp only [rawFrame, subtermSet]
      exact (subtermSet_subset_subtermSetList (mem_toSortedList.mpr (Finset.mem_insert_self t rest))).trans
        (Finset.subset_insert _ _)
  | vecF spec l r =>
      simp only [rawFrame, subtermSet]
      exact (subtermSet_subset_subtermSetList (by simp)).trans (Finset.subset_insert _ _)

theorem subtermSet_subset_rawPlug (z : Zipper H) (t : NormTerm H) :
    subtermSet t ⊆ subtermSet (rawPlug z t) := by
  induction z generalizing t with
  | nil => exact Finset.Subset.rfl
  | cons f z ih => exact (subtermSet_subset_rawFrame f t).trans (ih (rawFrame f t))

theorem frameSiblingSubterms_subset_rawFrame (f : Frame H) (old : NormTerm H) :
    frameSiblingSubterms f ⊆ subtermSet (rawFrame f old) := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨s, hs, hus⟩
  cases f with
  | lamF => simp [frameSiblings] at hs
  | rigidF h l r =>
      simp only [frameSiblings, Finset.mem_union, List.mem_toFinset] at hs
      have hmem : s ∈ l ++ [old] ++ r := by
        rcases hs with h | h <;> simp [h]
      exact Finset.subset_insert _ _ (subtermSet_subset_subtermSetList hmem hus)
  | bagF spec rest =>
      simp only [frameSiblings, Multiset.mem_toFinset] at hs
      have hmem : s ∈ toSortedList (old ::ₘ rest) :=
        mem_toSortedList.mpr (Multiset.mem_cons_of_mem hs)
      exact Finset.subset_insert _ _ (subtermSet_subset_subtermSetList hmem hus)
  | setF spec rest =>
      simp only [frameSiblings] at hs
      have hmem : s ∈ toSortedList (insert old rest).val :=
        mem_toSortedList.mpr (Finset.mem_insert_of_mem hs)
      exact Finset.subset_insert _ _ (subtermSet_subset_subtermSetList hmem hus)
  | vecF spec l r =>
      simp only [frameSiblings, Finset.mem_union, List.mem_toFinset] at hs
      have hmem : s ∈ l ++ [old] ++ r := by
        rcases hs with h | h <;> simp [h]
      exact Finset.subset_insert _ _ (subtermSet_subset_subtermSetList hmem hus)

theorem subtermSet_openMembers_subset (spec : CarrierSpec H) {t y : NormTerm H}
    (hy : y ∈ openMembers spec t) : subtermSet y ⊆ subtermSet t := by
  unfold openMembers at hy
  split_ifs at hy with hu hfl
  · cases hy
  · cases t with
    | app h' cs =>
        dsimp only at hy
        split_ifs at hy with hh'
        · exact (subtermSet_subset_subtermSetList hy).trans (Finset.subset_insert _ _)
        · simp only [List.mem_singleton] at hy; subst hy; exact Finset.Subset.rfl
    | atom _ | bvar _ | lam _ =>
        simp only [List.mem_singleton] at hy; subst hy; exact Finset.Subset.rfl
  · simp only [List.mem_singleton] at hy; subst hy; exact Finset.Subset.rfl

theorem subtermSet_unit_eq_singleton {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) {u : NormTerm H}
    (hu : spec.unit = some u) : subtermSet u = {u} := by
  cases u with
  | atom _ => rfl
  | bvar _ => rfl
  | lam b => exact absurd rfl ((hLaws.unit_atomic spec hspec (.lam b) hu).1 b)
  | app h args =>
      obtain ⟨rfl, _⟩ := (hLaws.unit_atomic spec hspec (.app h args) hu).2 h args rfl
      simp [subtermSet, subtermSetList]

theorem subtermSet_wrapCarrier_subset {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (items : List (NormTerm H)) :
    subtermSet (wrapCarrier spec items) ⊆
      insert (wrapCarrier spec items) (subtermSetList items) := by
  cases items with
  | nil =>
      simp only [wrapCarrier]
      cases hu : spec.unit with
      | none => simp [subtermSet, subtermSetList]
      | some u =>
          rw [subtermSet_unit_eq_singleton hLaws hspec hu]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u _)
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [wrapCarrier]
          split_ifs
          · intro u hu
            exact Finset.mem_insert_of_mem (subtermSet_subset_subtermSetList List.mem_cons_self hu)
          · simp [subtermSet, subtermSetList]
      | cons y ys =>
          simp [wrapCarrier, subtermSet]

/-- Case analysis for `normApp` on a non-carrier head `h`: either a registered unary
cancellation fires (`args = [.app inner [x]]` and result is `x`), or no cancellation fires and
`normApp laws h args = .app h args`. -/
theorem normApp_nonCarrier_cases {laws : NormLaws H} {h : H}
    (hnone : findCarrier laws h = none) (args : List (NormTerm H)) :
    (∃ inner x, args = [.app inner [x]] ∧ isCancel laws h inner = true ∧
      normApp laws h args = x) ∨
    normApp laws h args = .app h args := by
  unfold normApp
  rw [hnone]
  cases args with
  | nil => exact Or.inr rfl
  | cons a as =>
      cases as with
      | cons _ _ => exact Or.inr (by simp)
      | nil =>
          cases a with
          | atom _ | bvar _ | lam _ => exact Or.inr (by simp)
          | app inner cs =>
              cases cs with
              | nil => exact Or.inr (by simp)
              | cons x xs =>
                  cases xs with
                  | cons _ _ => exact Or.inr (by simp)
                  | nil =>
                      by_cases hc : isCancel laws h inner = true
                      · exact Or.inl ⟨inner, x, rfl, hc, by simp [hc]⟩
                      · exact Or.inr (by simp [hc])

/-- One-frame subterm containment under normalization: every subterm of `normFrame laws f new`
is either `normFrame laws f new` itself, a subterm of `new`, or a subterm of a sibling of `f`. -/
theorem subtermSet_normFrame_subset {laws : NormLaws H} (hLaws : ValidLaws laws)
    {f : Frame H} {old new : NormTerm H} (hf : FrameValid laws f old) :
    subtermSet (normFrame laws f new) ⊆
      insert (normFrame laws f new) (subtermSet new ∪ frameSiblingSubterms f) := by
  cases f with
  | lamF =>
      intro u hu
      simp only [normFrame, subtermSet, Finset.mem_insert] at hu ⊢
      rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_union_left _ hu)
  | rigidF h l r =>
      rcases normApp_nonCarrier_cases hf (l ++ [new] ++ r) with ⟨inner, x, hargs, _, hres⟩ | hres
      · simp only [normFrame, hres]
        have hnew_eq : new = .app inner [x] := by
          have hmem : new ∈ l ++ [new] ++ r := by simp
          rw [hargs, List.mem_singleton] at hmem
          exact hmem
        intro u hu
        refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        rw [hnew_eq]
        exact Finset.subset_insert _ _ (subtermSet_subset_subtermSetList List.mem_cons_self hu)
      · intro u hu
        simp only [normFrame, hres] at hu ⊢
        simp only [subtermSet, Finset.mem_insert] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inl rfl
        · right
          rcases mem_subtermSetList_iff.mp hu with ⟨s, hs, hus⟩
          simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with (hs | rfl) | hs
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨s, Finset.mem_union_left _ (List.mem_toFinset.mpr hs), hus⟩)
          · exact Finset.mem_union_left _ hus
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨s, Finset.mem_union_right _ (List.mem_toFinset.mpr hs), hus⟩)
  | bagF spec rest =>
      have hspec : spec ∈ laws.carriers := hf.1
      simp only [normFrame, normApp, findCarrier_of_mem hLaws hspec]
      refine (subtermSet_wrapCarrier_subset hLaws hspec _).trans ?_
      refine Finset.insert_subset_insert _ ?_
      intro u hu
      rcases mem_subtermSetList_iff.mp hu with ⟨y, hy, huy⟩
      rcases List.mem_flatMap.mp ((mem_canonicalizeMembers_iff spec _ y).mp hy) with ⟨s, hs, hys⟩
      have hus := subtermSet_openMembers_subset spec hys huy
      rcases List.mem_cons.mp hs with rfl | hs_rest
      · exact Finset.mem_union_left _ hus
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, Multiset.mem_toFinset.mpr (mem_toSortedList.mp hs_rest), hus⟩)
  | setF spec rest =>
      have hspec : spec ∈ laws.carriers := hf.1
      simp only [normFrame, normApp, findCarrier_of_mem hLaws hspec]
      refine (subtermSet_wrapCarrier_subset hLaws hspec _).trans ?_
      refine Finset.insert_subset_insert _ ?_
      intro u hu
      rcases mem_subtermSetList_iff.mp hu with ⟨y, hy, huy⟩
      rcases List.mem_flatMap.mp ((mem_canonicalizeMembers_iff spec _ y).mp hy) with ⟨s, hs, hys⟩
      have hus := subtermSet_openMembers_subset spec hys huy
      rcases List.mem_cons.mp hs with rfl | hs_rest
      · exact Finset.mem_union_left _ hus
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, mem_toSortedList.mp hs_rest, hus⟩)
  | vecF spec l r =>
      have hspec : spec ∈ laws.carriers := hf.1
      simp only [normFrame, normApp, findCarrier_of_mem hLaws hspec]
      refine (subtermSet_wrapCarrier_subset hLaws hspec _).trans ?_
      refine Finset.insert_subset_insert _ ?_
      intro u hu
      rcases mem_subtermSetList_iff.mp hu with ⟨y, hy, huy⟩
      rcases List.mem_flatMap.mp ((mem_canonicalizeMembers_iff spec _ y).mp hy) with ⟨s, hs, hys⟩
      have hus := subtermSet_openMembers_subset spec hys huy
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with (hs | rfl) | hs
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, Finset.mem_union_left _ (List.mem_toFinset.mpr hs), hus⟩)
      · exact Finset.mem_union_left _ hus
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, Finset.mem_union_right _ (List.mem_toFinset.mpr hs), hus⟩)

/-- Ancestor terms produced along the zipper spine while normalizing upward from `t`. -/
def normSpineAncestors (laws : NormLaws H) : Zipper H → NormTerm H → Finset (NormTerm H)
  | [], _ => ∅
  | f :: z, t =>
      let parent := normFrame laws f t
      insert parent (normSpineAncestors laws z parent)

theorem card_normSpineAncestors_le (laws : NormLaws H) (z : Zipper H) (t : NormTerm H) :
    (normSpineAncestors laws z t).card ≤ z.length := by
  induction z generalizing t with
  | nil => simp [normSpineAncestors]
  | cons f z ih =>
      simp only [normSpineAncestors, List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih (normFrame laws f t)))

/-- Spine invalidation bound for arbitrary canonical terms: every subterm of
`normPlug laws z new` either already occurred in `rawPlug z old`, occurs inside `new`, or is one
of the `≤ z.length` ancestor terms on `normSpineAncestors laws z new`. -/
theorem subtermSet_normPlug_subset {laws : NormLaws H} (hLaws : ValidLaws laws)
    {z : Zipper H} {old new : NormTerm H} (hz : ZipperValid laws z old) :
    subtermSet (normPlug laws z new) ⊆
      subtermSet (rawPlug z old) ∪ subtermSet new ∪ normSpineAncestors laws z new := by
  induction z generalizing old new with
  | nil =>
      intro u hu
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      have hih := ih (old := rawFrame f old) (new := normFrame laws f new) hz'
      intro u hu
      have hstep := hih hu
      simp only [Finset.mem_union, normSpineAncestors, Finset.mem_insert] at hstep ⊢
      rcases hstep with (hraw | hparent) | hanc
      · exact Or.inl (Or.inl hraw)
      · have hnf := subtermSet_normFrame_subset hLaws hf hparent
        simp only [Finset.mem_insert, Finset.mem_union] at hnf
        rcases hnf with rfl | hnew | hsib
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr hnew)
        · exact Or.inl (Or.inl (subtermSet_subset_rawPlug z (rawFrame f old)
            (frameSiblingSubterms_subset_rawFrame f old hsib)))
      · exact Or.inr (Or.inr hanc)

/-- Predicate recognizing canonical bag terms headed by `spec.head`. -/
def isBagTerm (spec : CarrierSpec H) : NormTerm H → Bool
  | .app h _ => decide (h = spec.head)
  | _ => false

/-- All `spec`-bag subterms occurring in `t`. -/
def bagSubterms (spec : CarrierSpec H) (t : NormTerm H) : Finset (NormTerm H) :=
  (subtermSet t).filter (fun s => isBagTerm spec s = true)

/-- Whether a zipper frame is a `bagF` frame for carrier `spec`. -/
def isBagFrame (spec : CarrierSpec H) : Frame H → Bool
  | .bagF spec' _ => decide (spec' = spec)
  | _ => false

/-- Number of `spec`-bag frames along zipper `z`. -/
def bagFrameDepth (spec : CarrierSpec H) (z : Zipper H) : ℕ :=
  z.countP (isBagFrame spec)

theorem bagFrameDepth_le_length (spec : CarrierSpec H) (z : Zipper H) :
    bagFrameDepth spec z ≤ z.length :=
  List.countP_le_length

/-- Ancestor `spec`-bag terms created along the zipper spine (inserting only at `bagF spec`
frames). -/
def normBagSpineAncestors (laws : NormLaws H) (spec : CarrierSpec H) :
    Zipper H → NormTerm H → Finset (NormTerm H)
  | [], _ => ∅
  | f :: z, t =>
      let parent := normFrame laws f t
      let rest := normBagSpineAncestors laws spec z parent
      if isBagFrame spec f then insert parent rest else rest

theorem card_normBagSpineAncestors_le (laws : NormLaws H) (spec : CarrierSpec H)
    (z : Zipper H) (t : NormTerm H) :
    (normBagSpineAncestors laws spec z t).card ≤ bagFrameDepth spec z := by
  induction z generalizing t with
  | nil => simp [normBagSpineAncestors, bagFrameDepth]
  | cons f z ih =>
      simp only [normBagSpineAncestors, bagFrameDepth, List.countP_cons]
      cases hbf : isBagFrame spec f with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact ih (normFrame laws f t)
      | true =>
          simp only [↓reduceIte]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih (normFrame laws f t)))

/-- Sharp one-frame lemma for `spec`-bag terms: if `f` is NOT a `bagF spec` frame, then
`normFrame laws f new` cannot be a brand-new `spec`-bag term outside `subtermSet new ∪
frameSiblingSubterms f`. -/
theorem normFrame_isBagTerm_mem_of_not_bagFrame {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    {f : Frame H} {old new : NormTerm H} (hf : FrameValid laws f old)
    (hnot : isBagFrame spec f = false)
    (hbag : isBagTerm spec (normFrame laws f new) = true) :
    normFrame laws f new ∈ subtermSet new ∪ frameSiblingSubterms f := by
  have head_ne : ∀ spec' ∈ laws.carriers, spec' ≠ spec → spec'.head ≠ spec.head := by
    intro spec' hmem' hne heq
    have h1 := findCarrier_of_mem hLaws hmem'
    have h2 := findCarrier_of_mem hLaws hspec
    rw [heq, h2] at h1
    exact hne (Option.some.inj h1).symm
  have carrier_case : ∀ (spec' : CarrierSpec H) (hmem' : spec' ∈ laws.carriers)
      (hne : spec' ≠ spec) (raw : List (NormTerm H))
      (hsub : ∀ x ∈ raw, subtermSet x ⊆ subtermSet new ∪ frameSiblingSubterms f),
      isBagTerm spec (wrapCarrier spec' (canonicalizeMembers spec' raw)) = true →
      wrapCarrier spec' (canonicalizeMembers spec' raw) ∈
        subtermSet new ∪ frameSiblingSubterms f := by
    intro spec' hmem' hne raw hsub hbg
    have hhead : spec'.head ≠ spec.head := head_ne spec' hmem' hne
    cases hitems : canonicalizeMembers spec' raw with
    | nil =>
        rw [hitems] at hbg
        simp only [wrapCarrier] at hbg
        cases hu : spec'.unit with
        | none =>
            simp only [hu, isBagTerm, decide_eq_true_eq] at hbg
            exact absurd hbg hhead
        | some u =>
            simp only [hu] at hbg
            cases u with
            | atom _ | bvar _ | lam _ => simp [isBagTerm] at hbg
            | app hu_h hu_args =>
                simp only [isBagTerm, decide_eq_true_eq] at hbg
                have hfc := (hLaws.unit_atomic spec' hmem' _ hu).2 hu_h hu_args rfl
                rw [hbg, findCarrier_of_mem hLaws hspec] at hfc
                cases hfc.2
    | cons y ys =>
        cases ys with
        | nil =>
            rw [hitems] at hbg
            simp only [wrapCarrier] at hbg ⊢
            cases hfl : spec'.flatten with
            | false =>
                simp only [hfl, Bool.false_eq_true, ↓reduceIte, isBagTerm, decide_eq_true_eq] at hbg
                exact absurd hbg hhead
            | true =>
                simp only [↓reduceIte]
                have hy_mem : y ∈ canonicalizeMembers spec' raw := by rw [hitems]; simp
                rcases List.mem_flatMap.mp ((mem_canonicalizeMembers_iff spec' raw y).mp hy_mem) with
                  ⟨x, hx_raw, hy_x⟩
                exact hsub x hx_raw (subtermSet_openMembers_subset spec' hy_x (self_mem_subtermSet y))
        | cons _ _ =>
            rw [hitems] at hbg
            simp only [wrapCarrier, isBagTerm, decide_eq_true_eq] at hbg
            exact absurd hbg hhead
  cases f with
  | lamF => simp [normFrame, isBagTerm] at hbag
  | rigidF h l r =>
      have hnone : findCarrier laws h = none := hf
      have hhne : h ≠ spec.head := by
        intro heq
        rw [heq, findCarrier_of_mem hLaws hspec] at hnone
        cases hnone
      rcases normApp_nonCarrier_cases hnone (l ++ [new] ++ r) with ⟨inner, x, hargs, _, hres⟩ | hres
      · simp only [normFrame, hres]
        have hnew_eq : new = .app inner [x] := by
          have hmem : new ∈ l ++ [new] ++ r := by simp
          rw [hargs, List.mem_singleton] at hmem
          exact hmem
        refine Finset.mem_union_left _ ?_
        rw [hnew_eq]
        exact Finset.subset_insert _ _
          (subtermSet_subset_subtermSetList List.mem_cons_self (self_mem_subtermSet x))
      · simp only [normFrame, hres, isBagTerm, decide_eq_true_eq] at hbag
        exact absurd hbag hhne
  | bagF spec' rest =>
      simp only [isBagFrame, decide_eq_false_iff_not] at hnot
      simp only [normFrame, normApp, findCarrier_of_mem hLaws hf.1] at hbag ⊢
      refine carrier_case spec' hf.1 hnot (new :: toSortedList rest) ?_ hbag
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_rest
      · exact Finset.subset_union_left
      · intro u hu
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, Multiset.mem_toFinset.mpr (mem_toSortedList.mp hx_rest), hu⟩)
  | setF spec' rest =>
      have hne : spec' ≠ spec := fun heq => by
        have := hf.2.1; rw [heq, hkind] at this; cases this
      simp only [normFrame, normApp, findCarrier_of_mem hLaws hf.1] at hbag ⊢
      refine carrier_case spec' hf.1 hne (new :: toSortedList rest.val) ?_ hbag
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_rest
      · exact Finset.subset_union_left
      · intro u hu
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, mem_toSortedList.mp hx_rest, hu⟩)
  | vecF spec' l r =>
      have hne : spec' ≠ spec := fun heq => by
        have := hf.2; rw [heq, hkind] at this; cases this
      simp only [normFrame, normApp, findCarrier_of_mem hLaws hf.1] at hbag ⊢
      refine carrier_case spec' hf.1 hne (l ++ [new] ++ r) ?_ hbag
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · intro u hu
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ (List.mem_toFinset.mpr hx), hu⟩)
      · exact Finset.subset_union_left
      · intro u hu
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ (List.mem_toFinset.mpr hx), hu⟩)

/-- Exact spine invalidation complexity bound for `spec`-bag terms:
every canonical `spec`-bag term present in `normPlug laws z new` that was NOT already present in
`rawPlug z old` lies either inside `new` or in `normBagSpineAncestors laws spec z new`, whose
cardinality is at most `bagFrameDepth spec z ≤ z.length`. -/
theorem bagSubterms_normPlug_diff_subset {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    {z : Zipper H} {old new : NormTerm H} (hz : ZipperValid laws z old) :
    bagSubterms spec (normPlug laws z new) \ bagSubterms spec (rawPlug z old) ⊆
      bagSubterms spec new ∪ normBagSpineAncestors laws spec z new := by
  induction z generalizing old new with
  | nil =>
      intro u hu
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      have hih := ih (old := rawFrame f old) (new := normFrame laws f new) hz'
      intro u hu
      have hstep := hih hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu_in, hu_not_old⟩
      have hu_bag : isBagTerm spec u = true := (Finset.mem_filter.mp hu_in).2
      simp only [Finset.mem_union, normBagSpineAncestors] at hstep ⊢
      rcases hstep with hu_parent | hu_anc
      · have hu_sub : u ∈ subtermSet (normFrame laws f new) := (Finset.mem_filter.mp hu_parent).1
        have hnf := subtermSet_normFrame_subset hLaws hf hu_sub
        simp only [Finset.mem_insert, Finset.mem_union] at hnf
        rcases hnf with rfl | hnew | hsib
        · cases hbf : isBagFrame spec f with
          | true =>
              simp only [↓reduceIte]
              exact Or.inr (Finset.mem_insert_self _ _)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmem := normFrame_isBagTerm_mem_of_not_bagFrame hLaws hspec hkind hf hbf hu_bag
              rcases Finset.mem_union.mp hmem with hnew' | hsib'
              · exact Or.inl (Finset.mem_filter.mpr ⟨hnew', hu_bag⟩)
              · exfalso
                exact hu_not_old (Finset.mem_filter.mpr
                  ⟨subtermSet_subset_rawPlug z (rawFrame f old)
                    (frameSiblingSubterms_subset_rawFrame f old hsib'), hu_bag⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hnew, hu_bag⟩)
        · exfalso
          exact hu_not_old (Finset.mem_filter.mpr
            ⟨subtermSet_subset_rawPlug z (rawFrame f old)
              (frameSiblingSubterms_subset_rawFrame f old hsib), hu_bag⟩)
      · right
        split_ifs
        · exact Finset.mem_insert_of_mem hu_anc
        · exact hu_anc

/-- Combined spine-invalidation summary: the set of newly created `spec`-bag terms outside `new`
is bounded in size by `bagFrameDepth spec z ≤ z.length`. -/
theorem spine_affected_bags_subset_ancestors {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    {z : Zipper H} {old new : NormTerm H} (hz : ZipperValid laws z old) :
    (bagSubterms spec (normPlug laws z new) \ bagSubterms spec (rawPlug z old)) ⊆
      bagSubterms spec new ∪ normBagSpineAncestors laws spec z new ∧
      (normBagSpineAncestors laws spec z new).card ≤ bagFrameDepth spec z ∧
      bagFrameDepth spec z ≤ z.length :=
  ⟨bagSubterms_normPlug_diff_subset hLaws hspec hkind hz,
   card_normBagSpineAncestors_le laws spec z new,
   bagFrameDepth_le_length spec z⟩

end SubBagAndSpine

/-! ## Section 4: Edits above the bag, binder substitution, and collapse/cancellation -/

section AboveBagAndBinders

variable {H R : Type*} [LinearOrder H]

/-- Intact transport / context change above a bag: if a canonical bag `B` is moved intact from any
valid zipper `z₁` to any valid zipper `z₂` (including changes in disjoint branches or sibling
rewrites above `B`), its kept matches at `z₂` equal its kept matches at `z₁` and `localMatches
rules B` with zero recomputation. -/
theorem change_above_preserves_intact_bag {rules : BagRuleSet H R} {laws : NormLaws H}
    {spec : CarrierSpec H} {z₁ z₂ : Zipper H} {B : Multiset (NormTerm H)}
    (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    (hz₁ : ZipperValid laws z₁ (bagTerm spec B))
    (hz₂ : ZipperValid laws z₂ (bagTerm spec B))
    (hcanMade : ∀ μ ∈ localMatches rules B, ∀ x ∈ μ.made, IsCanonical laws x) :
    localMatchesAt rules laws spec z₂ B = localMatchesAt rules laws spec z₁ B ∧
      localMatchesAt rules laws spec z₂ B = localMatches rules B := by
  have h1 := localMatchesAt_eq_localMatches hspec hkind hz₁ hcanMade
  have h2 := localMatchesAt_eq_localMatches hspec hkind hz₂ hcanMade
  exact ⟨h2.trans h1.symm, h2⟩

/-- Ancestor-bag sibling edit preservation: if a sub-bag term `bagTerm spec B` occurs as an
untouched member of an ancestor bag (`bagTerm spec B ∈ B_anc - T_anc`), then it persists intact
after any ancestor step `B_anc ↦ B_anc - T_anc + M_anc`, keeping `localMatches rules B` unchanged. -/
theorem ancestor_bag_sibling_edit_preserves_subbag_matches
    (spec : CarrierSpec H) (rules : BagRuleSet H R)
    {B_anc T_anc M_anc B : Multiset (NormTerm H)}
    (hkeep : bagTerm spec B ∈ B_anc - T_anc) :
    bagTerm spec B ∈ B_anc - T_anc + M_anc ∧
      ∀ B', bagTerm spec B' = bagTerm spec B → localMatches rules B' = localMatches rules B :=
  ⟨Multiset.mem_add.mpr (Or.inl hkeep),
   fun _ heq => localMatches_eq_of_bagTerm_eq rules spec heq⟩

/-- Disjoint sibling branch preservation under a rigid constructor: modifying child `old` to `new`
in `rigidF h l r` (without cancellation) preserves every sibling `s ∈ l ++ r` (and every subterm
`t_B ∈ subtermSet s`) as an exact subterm of the updated parent term. -/
theorem disjoint_rigid_branch_preserves_sibling_subbag {laws : NormLaws H}
    {h : H} {l r : List (NormTerm H)} {old new s : NormTerm H}
    (hnone : findCarrier laws h = none)
    (hs : s ∈ l ∨ s ∈ r) :
    s ∈ l ++ [old] ++ r ∧
      subtermSet s ⊆ subtermSet (normFrame laws (.rigidF h l r) new) := by
  have hmem_old : s ∈ l ++ [old] ++ r := by
    rcases hs with h1 | h2
    · simp [h1]
    · simp [h2]
  have hmem_new : s ∈ l ++ [new] ++ r := by
    rcases hs with h1 | h2
    · simp [h1]
    · simp [h2]
  have hlen : 2 ≤ (l ++ [new] ++ r).length := by
    rcases hs with h1 | h2
    · have : 0 < l.length := List.length_pos_of_mem h1; simp; omega
    · have : 0 < r.length := List.length_pos_of_mem h2; simp; omega
  have hnf : normFrame laws (.rigidF h l r) new = .app h (l ++ [new] ++ r) := by
    rcases normApp_nonCarrier_cases hnone (l ++ [new] ++ r) with ⟨inner, x, hargs, _, _⟩ | hres
    · rw [hargs] at hlen; simp at hlen
    · exact hres
  refine ⟨hmem_old, ?_⟩
  rw [hnf]
  exact (subtermSet_subset_subtermSetList hmem_new).trans (Finset.subset_insert _ _)

/-! ### Capture-avoiding de Bruijn substitution under a binder above `B` -/

mutual
  /-- Whether de Bruijn index `k` occurs free in `t`. -/
  def hasFreeBVar (k : ℕ) : NormTerm H → Bool
    | .atom _ => false
    | .bvar i => decide (i = k)
    | .lam body => hasFreeBVar (k + 1) body
    | .app _ args => hasFreeBVarList k args

  /-- Whether de Bruijn index `k` occurs free in any term of `xs`. -/
  def hasFreeBVarList (k : ℕ) : List (NormTerm H) → Bool
    | [] => false
    | t :: ts => hasFreeBVar k t || hasFreeBVarList k ts
end

omit [LinearOrder H] in
theorem hasFreeBVarList_eq_false_iff (k : ℕ) (xs : List (NormTerm H)) :
    hasFreeBVarList k xs = false ↔ ∀ x ∈ xs, hasFreeBVar k x = false := by
  induction xs with
  | nil => simp [hasFreeBVarList]
  | cons a xs ih =>
      simp only [hasFreeBVarList, Bool.or_eq_false_iff, ih, List.mem_cons, forall_eq_or_imp]

mutual
  /-- Capture-avoiding de Bruijn substitution replacing free index `k` by `arg`, re-normalizing
  every constructor application with `normApp`. -/
  def substBVar (laws : NormLaws H) (k : ℕ) (arg : NormTerm H) : NormTerm H → NormTerm H
    | .atom a => .atom a
    | .bvar i => if i = k then arg else .bvar i
    | .lam body => .lam (substBVar laws (k + 1) (deBruijnShift 0 1 arg) body)
    | .app h args => normApp laws h (substBVarList laws k arg args)

  /-- Mutual substitution over argument lists. -/
  def substBVarList (laws : NormLaws H) (k : ℕ) (arg : NormTerm H) :
      List (NormTerm H) → List (NormTerm H)
    | [] => []
    | t :: ts => substBVar laws k arg t :: substBVarList laws k arg ts
end

theorem substBVarList_eq_map (laws : NormLaws H) (k : ℕ) (arg : NormTerm H)
    (xs : List (NormTerm H)) :
    substBVarList laws k arg xs = xs.map (substBVar laws k arg) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [substBVarList, ih]

mutual
  /-- Substituting for a de Bruijn index `k` that does not occur free in a canonical term `t`
  leaves `t` identically unchanged. -/
  theorem substBVar_eq_self_of_not_hasFreeBVar {laws : NormLaws H} :
      ∀ {k : ℕ} {arg t : NormTerm H},
        IsCanonical laws t → hasFreeBVar k t = false → substBVar laws k arg t = t
    | _, _, .atom _, _, _ => rfl
    | k, arg, .bvar i, _, hf => by
        simp only [hasFreeBVar, decide_eq_false_iff_not] at hf
        simp [substBVar, hf]
    | k, arg, .lam body, hcan, hf => by
        simp only [substBVar]
        exact congrArg NormTerm.lam
          (substBVar_eq_self_of_not_hasFreeBVar hcan hf)
    | k, arg, .app h args, hcan, hf => by
        simp only [substBVar]
        rw [substBVarList_eq_self_of_not_hasFreeBVar hcan.1 hf]
        exact hcan.2

  theorem substBVarList_eq_self_of_not_hasFreeBVar {laws : NormLaws H} :
      ∀ {k : ℕ} {arg : NormTerm H} {xs : List (NormTerm H)},
        IsCanonicalList laws xs → hasFreeBVarList k xs = false →
        substBVarList laws k arg xs = xs
    | _, _, [], _, _ => rfl
    | k, arg, x :: xs, hcan, hf => by
        simp only [hasFreeBVarList, Bool.or_eq_false_iff] at hf
        simp only [substBVarList]
        exact congrArg₂ List.cons
          (substBVar_eq_self_of_not_hasFreeBVar hcan.1 hf.1)
          (substBVarList_eq_self_of_not_hasFreeBVar hcan.2 hf.2)
end

/-- Substitution under a binder above a closed bag `B`: if `bvar k` is not free in `bagTerm spec B`
(equivalently, not free in any member `m ∈ B`), then `substBVar laws k arg (bagTerm spec B) =
bagTerm spec B` and `localMatches rules B` survives untouched. -/
theorem binder_subst_above_preserves_closed_bag {laws : NormLaws H}
    (spec : CarrierSpec H) (rules : BagRuleSet H R) (k : ℕ) (arg : NormTerm H)
    {B : Multiset (NormTerm H)} (hcan : IsCanonical laws (bagTerm spec B))
    (hclosed : hasFreeBVar k (bagTerm spec B) = false) :
    (∀ m ∈ B, hasFreeBVar k m = false) ∧
      substBVar laws k arg (bagTerm spec B) = bagTerm spec B ∧
      ∀ B', bagTerm spec B' = substBVar laws k arg (bagTerm spec B) →
        localMatches rules B' = localMatches rules B := by
  have hmem : ∀ m ∈ B, hasFreeBVar k m = false := by
    intro m hm
    exact (hasFreeBVarList_eq_false_iff k (toSortedList B)).mp hclosed m (mem_toSortedList.mpr hm)
  have hfix : substBVar laws k arg (bagTerm spec B) = bagTerm spec B :=
    substBVar_eq_self_of_not_hasFreeBVar hcan hclosed
  refine ⟨hmem, hfix, fun B' heq => ?_⟩
  rw [hfix] at heq
  exact localMatches_eq_of_bagTerm_eq rules spec heq

/-- Mixed-openness bag delta under substitution above `B`: even when some members of `B` DO
mention `bvar k`, letting `B_open := B.filter (fun m => hasFreeBVar k m = true)`, substitution
leaves all closed members `B - B_open` fixed and reduces to the exact bag delta
`T_fire = B_open`, `M_fire = openMultiset spec (B_open.map (substBVar laws k arg))`. -/
theorem binder_subst_open_bag_delta {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag)
    (rules : BagRuleSet H R) (k : ℕ) (arg : NormTerm H) {B : Multiset (NormTerm H)}
    (hcan : IsCanonical laws (bagTerm spec B)) :
    let B_open := B.filter (fun m => hasFreeBVar k m = true)
    let M_subst := openMultiset spec (B_open.map (substBVar laws k arg))
    B_open ≤ B ∧
      substBVar laws k arg (bagTerm spec B) =
        wrapCarrier spec (toSortedList (B - B_open + M_subst)) ∧
      updateBagMatches rules B (localMatches rules B) B_open M_subst =
        localMatches rules (B - B_open + M_subst) := by
  dsimp only
  set p : NormTerm H → Prop := fun m => hasFreeBVar k m = true
  set B_open := B.filter p
  set B_closed := B.filter (fun m => ¬ p m)
  have hsplit : B_open + B_closed = B := Multiset.filter_add_not p B
  have hle : B_open ≤ B := Multiset.filter_le p B
  have hsub : B - B_open = B_closed := by
    have h1 : B_open + B_closed - B_open = B_closed := multiset_add_sub_cancel_left B_open B_closed
    rwa [hsplit] at h1
  have hopenB : ∀ a ∈ B, openMembers spec a = [a] :=
    fun a ha => canonical_carrier_openMembers hLaws hspec hcan a (mem_toSortedList.mpr ha)
  have hcanB : ∀ a ∈ B, IsCanonical laws a :=
    fun a ha => isCanonicalList_iff.mp hcan.1 a (mem_toSortedList.mpr ha)
  have hclosed_fix : B_closed.map (substBVar laws k arg) = B_closed := by
    have hcongr : B_closed.map (substBVar laws k arg) = B_closed.map id := by
      refine Multiset.map_congr rfl fun m hm => ?_
      have hmB : m ∈ B := (Multiset.mem_filter.mp hm).1
      have hnotp : hasFreeBVar k m ≠ true := (Multiset.mem_filter.mp hm).2
      have hfalse : hasFreeBVar k m = false := Bool.eq_false_iff.mpr hnotp
      exact substBVar_eq_self_of_not_hasFreeBVar (hcanB m hmB) hfalse
    rwa [Multiset.map_id] at hcongr
  have hcm :
      canonicalizeMembers spec (substBVarList laws k arg (toSortedList B)) =
        toSortedList (B - B_open + openMultiset spec (B_open.map (substBVar laws k arg))) := by
    unfold canonicalizeMembers
    rw [hkind]
    dsimp only
    congr 1
    rw [substBVarList_eq_map, flatMap_coe_eq_openMultiset]
    have hmap : (((toSortedList B).map (substBVar laws k arg) : List (NormTerm H)) : Multiset _) =
        B.map (substBVar laws k arg) := by
      rw [← Multiset.map_coe, coe_toSortedList]
    rw [hmap, hsub]
    conv_lhs => rw [← hsplit]
    rw [Multiset.map_add, hclosed_fix, openMultiset_add,
      openMultiset_eq_self spec (fun a ha => hopenB a (Multiset.mem_filter.mp ha).1), add_comm]
  refine ⟨hle, ?_, bag_incremental_matches_eq_full rules B B_open _⟩
  simp only [bagTerm, substBVar, normApp, findCarrier_of_mem hLaws hspec, hcm]

/-! ### Binder-eliminating opening (`openBVar`) for outer-closed bags -/

mutual
  /-- Whether any de Bruijn index `≥ k` occurs free in `t`. -/
  def hasFreeBVarGe (k : ℕ) : NormTerm H → Bool
    | .atom _ => false
    | .bvar i => decide (k ≤ i)
    | .lam body => hasFreeBVarGe (k + 1) body
    | .app _ args => hasFreeBVarGeList k args

  def hasFreeBVarGeList (k : ℕ) : List (NormTerm H) → Bool
    | [] => false
    | t :: ts => hasFreeBVarGe k t || hasFreeBVarGeList k ts
end

mutual
  /-- Binder-eliminating β-opening at level `k`: replaces index `k` by `arg`, shifts indices
  `> k` down by `1`, and re-normalizes every constructor application via `normApp`. -/
  def openBVar (laws : NormLaws H) (k : ℕ) (arg : NormTerm H) : NormTerm H → NormTerm H
    | .atom a => .atom a
    | .bvar i => if i = k then arg else if k < i then .bvar (i - 1) else .bvar i
    | .lam body => .lam (openBVar laws (k + 1) (deBruijnShift 0 1 arg) body)
    | .app h args => normApp laws h (openBVarList laws k arg args)

  def openBVarList (laws : NormLaws H) (k : ℕ) (arg : NormTerm H) :
      List (NormTerm H) → List (NormTerm H)
    | [] => []
    | t :: ts => openBVar laws k arg t :: openBVarList laws k arg ts
end

mutual
  /-- Eliminating an enclosing binder at level `k` leaves any canonical term with no free index
  `≥ k` identically unchanged. -/
  theorem openBVar_eq_self_of_not_hasFreeBVarGe {laws : NormLaws H} :
      ∀ {k : ℕ} {arg t : NormTerm H},
        IsCanonical laws t → hasFreeBVarGe k t = false → openBVar laws k arg t = t
    | _, _, .atom _, _, _ => rfl
    | k, arg, .bvar i, _, hf => by
        simp only [hasFreeBVarGe, decide_eq_false_iff_not] at hf
        have hne : i ≠ k := by omega
        have hnotlt : ¬ (k < i) := by omega
        simp [openBVar, hne, hnotlt]
    | k, arg, .lam body, hcan, hf =>
        congrArg NormTerm.lam (openBVar_eq_self_of_not_hasFreeBVarGe hcan hf)
    | k, arg, .app h args, hcan, hf => by
        simp only [openBVar]
        rw [openBVarList_eq_self_of_not_hasFreeBVarGe hcan.1 hf]
        exact hcan.2

  theorem openBVarList_eq_self_of_not_hasFreeBVarGe {laws : NormLaws H} :
      ∀ {k : ℕ} {arg : NormTerm H} {xs : List (NormTerm H)},
        IsCanonicalList laws xs → hasFreeBVarGeList k xs = false →
        openBVarList laws k arg xs = xs
    | _, _, [], _, _ => rfl
    | k, arg, x :: xs, hcan, hf => by
        simp only [hasFreeBVarGeList, Bool.or_eq_false_iff] at hf
        exact congrArg₂ List.cons
          (openBVar_eq_self_of_not_hasFreeBVarGe hcan.1 hf.1)
          (openBVarList_eq_self_of_not_hasFreeBVarGe hcan.2 hf.2)
end

/-! ### Collapse at `B` and cancellation above `B` -/

/-- Collapse at `B`: when an update leaves `B' = 0` (with unit `u`) or `B' = {x}` (with
`spec.flatten = true` and `openMembers spec x = [x]`), `normApp` collapses the bag to `u` or `x`,
which is no longer a `spec`-bag term. -/
theorem bag_collapse_unwraps_or_unit {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (hkind : spec.kind = .bag) :
    (∀ u, spec.unit = some u →
      normApp laws spec.head (toSortedList (0 : Multiset (NormTerm H))) = u ∧
        isBagTerm spec u = false) ∧
    (∀ x, spec.flatten = true → openMembers spec x = [x] →
      normApp laws spec.head (toSortedList ({x} : Multiset (NormTerm H))) = x ∧
        isBagTerm spec x = false) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have h0 : toSortedList (0 : Multiset (NormTerm H)) = [] := by simp [toSortedList]
    refine ⟨?_, ?_⟩
    · simp [normApp, findCarrier_of_mem hLaws hspec, h0, canonicalizeMembers, hkind, wrapCarrier, hu]
    · cases u with
      | atom _ | bvar _ | lam _ => rfl
      | app h args =>
          have hfc := (hLaws.unit_atomic spec hspec _ hu).2 h args rfl
          have hne : h ≠ spec.head := fun heq => by
            rw [heq, findCarrier_of_mem hLaws hspec] at hfc; cases hfc.2
          simp [isBagTerm, hne]
  · intro x hfl hopen
    have h1 : toSortedList ({x} : Multiset (NormTerm H)) = [x] := toSortedList_singleton x
    have hcm : canonicalizeMembers spec [x] = [x] := by
      simp [canonicalizeMembers, hkind, hopen, toSortedList_singleton]
    refine ⟨?_, ?_⟩
    · simp [normApp, findCarrier_of_mem hLaws hspec, h1, hcm, wrapCarrier, hfl]
    · cases x with
      | atom _ | bvar _ | lam _ => rfl
      | app h cs =>
          have hne : h ≠ spec.head := by
            intro heq
            subst heq
            unfold openMembers at hopen
            by_cases hu : spec.unit = some (.app spec.head cs)
            · simp [hu] at hopen
            · simp only [hu, ↓reduceIte, hfl] at hopen
              exact app_not_eq_singleton_self spec.head cs hopen
          simp [isBagTerm, hne]

/-- Unary cancellation above a bag `B`: if `(outer, inner)` is a registered cancellation pair in
`laws`, then plugging `bagTerm spec B` through `[rigidF inner [] [], rigidF outer [] []]`
eliminates both enclosing containers and yields `bagTerm spec B` intact, preserving
`localMatches rules B`. -/
theorem cancel_above_eliminates_enclosing_container {laws : NormLaws H} (hLaws : ValidLaws laws)
    {spec : CarrierSpec H} (hspec : spec ∈ laws.carriers) (rules : BagRuleSet H R)
    {outer inner : H} (hpair : (outer, inner) ∈ laws.cancels) (B : Multiset (NormTerm H)) :
    normPlug laws [.rigidF inner [] [], .rigidF outer [] []] (bagTerm spec B) = bagTerm spec B ∧
      ∀ B', bagTerm spec B' =
          normPlug laws [.rigidF inner [] [], .rigidF outer [] []] (bagTerm spec B) →
        localMatches rules B' = localMatches rules B := by
  have hfc_out : findCarrier laws outer = none := hLaws.cancel_outer_not_carrier _ hpair
  have hfc_in : findCarrier laws inner = none := hLaws.cancel_inner_not_carrier _ hpair
  have hisc : isCancel laws outer inner = true := by
    unfold isCancel
    exact List.any_eq_true.mpr ⟨(outer, inner), hpair, by simp⟩
  have hnotc : isCancel laws inner spec.head = false :=
    isCancel_false_of_carrier_inner hLaws inner hspec
  have hplug :
      normPlug laws [.rigidF inner [] [], .rigidF outer [] []] (bagTerm spec B) =
        bagTerm spec B := by
    have hinner :
        normFrame laws (.rigidF inner [] []) (bagTerm spec B) = .app inner [bagTerm spec B] := by
      simp only [normFrame, normApp, hfc_in, List.nil_append, List.append_nil, bagTerm]
      cases toSortedList B with
      | nil => rfl
      | cons a as =>
          cases as with
          | nil => simp [hnotc]
          | cons _ _ => rfl
    simp only [normPlug, hinner]
    simp [normFrame, normApp, hfc_out, hisc]
  refine ⟨hplug, fun B' heq => ?_⟩
  rw [hplug] at heq
  exact localMatches_eq_of_bagTerm_eq rules spec heq

end AboveBagAndBinders

/-! ## Section 5: Concrete positive and negative controls -/

section Controls

/-- Concrete head alphabet for bag/set/binder match-maintenance controls. -/
inductive ControlHead where
  | pZero
  | pPar
  | pSet
  | pDrop
  | nQuote
  | amb
  | pIn
  | pOut
  | chA
  | chB
  | tokX
  | tokY
  | tokDone
  deriving DecidableEq, Repr

/-- Rank embedding giving a computable linear order on `ControlHead`. -/
def ControlHead.toNat : ControlHead → ℕ
  | .pZero => 0
  | .pPar => 1
  | .pSet => 2
  | .pDrop => 3
  | .nQuote => 4
  | .amb => 5
  | .pIn => 6
  | .pOut => 7
  | .chA => 8
  | .chB => 9
  | .tokX => 10
  | .tokY => 11
  | .tokDone => 12

theorem ControlHead.toNat_injective : Function.Injective ControlHead.toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [ControlHead.toNat] at h)

instance instLinearOrderControlHead : LinearOrder ControlHead where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := Nat.le_refl a.toNat
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := by omega
  le_antisymm _ _ h1 h2 := ControlHead.toNat_injective (Nat.le_antisymm h1 h2)
  le_total a b := Nat.le_total a.toNat b.toNat
  compare a b := compare a.toNat b.toNat
  compare_eq_compareOfLessAndEq a b := by
    change compare a.toNat b.toNat =
      if a.toNat < b.toNat then .lt else if a = b then .eq else .gt
    cases a <;> cases b <;> decide
  toDecidableLE a b := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toNat < b.toNat))

/-- Flattening parallel bag carrier with unit `atom pZero`. -/
def parSpec : CarrierSpec ControlHead :=
  ⟨.pPar, .bag, true, some (.atom .pZero)⟩

/-- Flattening set carrier with unit `atom pZero`. -/
def setSpec : CarrierSpec ControlHead :=
  ⟨.pSet, .set, true, some (.atom .pZero)⟩

/-- Control normalization laws with `parSpec`, `setSpec`, and `(nQuote, pDrop)` / `(pDrop, nQuote)`. -/
def controlLaws : NormLaws ControlHead :=
  ⟨[parSpec, setSpec], [(.nQuote, .pDrop), (.pDrop, .nQuote)]⟩

theorem controlLaws_valid : ValidLaws controlLaws where
  carriers_nodup := by decide
  cancel_outer_not_carrier := by
    intro p hp
    simp only [controlLaws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  cancel_inner_not_carrier := by
    intro p hp
    simp only [controlLaws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  unit_atomic := by
    intro spec hmem u hu
    simp only [controlLaws, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
    · simp only [parSpec, setSpec, Option.some.injEq] at hu
      subst hu
      exact ⟨(fun b h => nomatch h), (fun h args heq => nomatch heq)⟩

/-- Channel-keyed binary `Comm` rule: `{pIn ch body, pOut ch msg} ~> {tokDone}`. -/
def commRule : BagRule ControlHead ℕ where
  id := 1
  kind := .handsOn fun taken made =>
    ∃ ch body msg,
      taken = ({.app .pIn [ch, body], .app .pOut [ch, msg]} : Multiset (NormTerm ControlHead)) ∧
      made = ({.atom .tokDone} : Multiset (NormTerm ControlHead))

/-- Channel extraction key for `pIn` / `pOut` equi-join bucketing. -/
def chanKey : NormTerm ControlHead → Option (NormTerm ControlHead)
  | .app .pIn [ch, _] => some ch
  | .app .pOut [ch, _] => some ch
  | _ => none

/-- Shared control terms and `findCarrier` reduction lemmas. -/
def cTokX : NormTerm ControlHead := .atom .tokX
def cTokY : NormTerm ControlHead := .atom .tokY
def cTokDone : NormTerm ControlHead := .atom .tokDone
def cChA : NormTerm ControlHead := .atom .chA
def cChB : NormTerm ControlHead := .atom .chB
def cInA : NormTerm ControlHead := .app .pIn [cChA, cTokX]
def cOutA : NormTerm ControlHead := .app .pOut [cChA, cTokY]
def cInB : NormTerm ControlHead := .app .pIn [cChB, cTokX]
def cOutB : NormTerm ControlHead := .app .pOut [cChB, cTokY]
def cInOpen : NormTerm ControlHead := .app .pIn [.bvar 0, cTokX]

theorem findCarrier_controlLaws_pPar : findCarrier controlLaws .pPar = some parSpec := rfl
theorem findCarrier_controlLaws_amb : findCarrier controlLaws .amb = none := rfl
theorem findCarrier_controlLaws_pIn : findCarrier controlLaws .pIn = none := rfl
theorem findCarrier_controlLaws_pOut : findCarrier controlLaws .pOut = none := rfl

theorem normApp_controlLaws_par_pair {u v : NormTerm ControlHead}
    (huv : u ≤ v)
    (hu : openMembers parSpec u = [u]) (hv : openMembers parSpec v = [v]) :
    normApp controlLaws .pPar [u, v] = .app .pPar [u, v] := by
  have hcm : canonicalizeMembers parSpec [u, v] = [u, v] := by
    unfold canonicalizeMembers
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, hu, hv]
    simp only [parSpec, List.singleton_append, List.append_nil]
    exact toSortedList_pair huv
  simp only [normApp, findCarrier_controlLaws_pPar, hcm]
  rfl

/-- Positive control 1: multiplicity-sensitive survival vs invalidation.
In bag `{a, a, b}` with `T_fire = {a}`, a kept `handsOn` match needing `{a}` survives while one
needing `{a, a}` is taken back (witnessed by `a ∈ T_fire` dropping from count `2` to `1`). -/
theorem control_pos_1_multiplicity_survival :
    let B : Multiset (NormTerm ControlHead) := {cTokX, cTokX, cTokY}
    let T_fire : Multiset (NormTerm ControlHead) := {cTokX}
    let r1 : BagRule ControlHead ℕ := ⟨1, .handsOn fun T M => T = {cTokX} ∧ M = {cTokDone}⟩
    let r2 : BagRule ControlHead ℕ := ⟨2, .handsOn fun T M => T = {cTokX, cTokX} ∧ M = {cTokDone}⟩
    let rules : BagRuleSet ControlHead ℕ := [r1, r2]
    let μ1 : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cTokX}, {cTokDone}⟩
    let μ2 : KeptMatch ControlHead ℕ := ⟨2, .handsOn {cTokX, cTokX}, {cTokDone}⟩
    μ1 ∈ localMatches rules B ∧
      μ2 ∈ localMatches rules B ∧
      μ1 ∈ updateBagMatches rules B (localMatches rules B) T_fire 0 ∧
      μ2 ∉ updateBagMatches rules B (localMatches rules B) T_fire 0 ∧
      (∃ x ∈ T_fire,
        (B - T_fire).count x < ({cTokX, cTokX} : Multiset (NormTerm ControlHead)).count x) := by
  intro B T_fire r1 r2 rules μ1 μ2
  have hcnt : B.count cTokX = 2 := by
    have hne : cTokX ≠ cTokY := by decide
    change (cTokX ::ₘ cTokX ::ₘ ({cTokY} : Multiset _)).count cTokX = 2
    simp [hne]
  have ⟨h1surv, h2inv⟩ := multiplicity_two_survival_vs_invalidation hcnt
  have h1B : ({cTokX} : Multiset (NormTerm ControlHead)) ≤ B :=
    le_trans h1surv (Multiset.sub_le_self B {cTokX})
  have h2B : ({cTokX, cTokX} : Multiset (NormTerm ControlHead)) ≤ B := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hxa : x = cTokX
    · subst hxa
      change (cTokX ::ₘ ({cTokX} : Multiset _)).count cTokX ≤ B.count cTokX
      simp [hcnt]
    · change (cTokX ::ₘ ({cTokX} : Multiset _)).count x ≤ B.count x
      simp [hxa]
  have hupd := bag_incremental_matches_eq_full rules B T_fire 0
  rw [add_zero] at hupd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨r1, List.mem_cons_self, rfl, h1B, rfl, rfl⟩
  · exact ⟨r2, List.mem_cons_of_mem r1 List.mem_cons_self, rfl, h2B, rfl, rfl⟩
  · rw [hupd]
    exact ⟨r1, List.mem_cons_self, rfl, h1surv, rfl, rfl⟩
  · rw [hupd]
    rintro ⟨r, hr, hmatch⟩
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact absurd hmatch.1 (by decide)
    · exact h2inv hmatch.2.1
  · exact (handsOn_invalidated_iff h2B).mp h2inv

/-- Positive control 2: incremental equi-join completeness on a channel-keyed `Comm` bag.
Updating `{cInA, cOutA, cInB}` by `T_fire = {cInA, cOutA}`, `M_fire = {cOutB}` matches the full
`localMatches` on `{cInB, cOutB}`, retires `{cInA, cOutA}`, and discovers `{cInB, cOutB}` solely by
probing `cOutB ∈ M_fire` against `bucketOf chanKey (chanKey cOutB) B'`. -/
theorem control_pos_2_incremental_join_completeness :
    let B : Multiset (NormTerm ControlHead) := {cInA, cOutA, cInB}
    let T_fire : Multiset (NormTerm ControlHead) := {cInA, cOutA}
    let M_fire : Multiset (NormTerm ControlHead) := {cOutB}
    let B' : Multiset (NormTerm ControlHead) := B - T_fire + M_fire
    let rules : BagRuleSet ControlHead ℕ := [commRule]
    let μA : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cInA, cOutA}, {cTokDone}⟩
    let μB : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cInB, cOutB}, {cTokDone}⟩
    updateBagMatches rules B (localMatches rules B) T_fire M_fire = localMatches rules {cInB, cOutB} ∧
      μA ∉ localMatches rules B' ∧
      μB ∈ updateBagMatches rules B (localMatches rules B) T_fire M_fire ∧
      cOutB ∈ M_fire ∧
      cInB ∈ bucketOf chanKey (chanKey cOutB) (B' - {cOutB}) := by
  intro B T_fire M_fire B' rules μA μB
  have hBrem : B - T_fire = {cInB} := by
    have h1 : B = T_fire + {cInB} := by
      change cInA ::ₘ cOutA ::ₘ ({cInB} : Multiset _) = (cInA ::ₘ ({cOutA} : Multiset _)) + {cInB}
      simp [Multiset.cons_add]
    rw [h1, multiset_add_sub_cancel_left]
  have hB' : B' = {cInB, cOutB} := by
    change B - T_fire + M_fire = {cInB, cOutB}
    rw [hBrem]
    rfl
  have hfull : updateBagMatches rules B (localMatches rules B) T_fire M_fire =
      localMatches rules {cInB, cOutB} := by
    rw [bag_incremental_matches_eq_full]
    exact congrArg (localMatches rules) hB'
  have hnot_rem : ¬ (({cInB, cOutB} : Multiset (NormTerm ControlHead)) ≤ B - T_fire) := by
    rw [hBrem]
    intro hle
    have hmem : cOutB ∈ ({cInB} : Multiset (NormTerm ControlHead)) :=
      Multiset.mem_of_le hle (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self cOutB))
    exact absurd (Multiset.mem_singleton.mp hmem) (by decide)
  have hnew_valid : ({cInB, cOutB} : Multiset (NormTerm ControlHead)) ≤ B' := by rw [hB']
  have hprobe := binaryJoin_newMatches_probe_partner_bucket chanKey
    (a := cInB) (b := cOutB) rfl hnew_valid hnot_rem
  have hinB_notM : cInB ∉ M_fire := fun hm => absurd (Multiset.mem_singleton.mp hm) (by decide)
  have hpartner : cOutB ∈ M_fire ∧ cInB ∈ bucketOf chanKey (chanKey cOutB) (B' - {cOutB}) :=
    hprobe.2.resolve_left (fun h => hinB_notM h.1)
  refine ⟨hfull, ?_, ?_, hpartner.1, hpartner.2⟩
  · rintro ⟨r, hr, hmatch⟩
    have hr' : r = commRule := List.mem_singleton.mp hr
    subst hr'
    have hle : ({cInA, cOutA} : Multiset (NormTerm ControlHead)) ≤ {cInB, cOutB} := by
      rw [← hB']; exact hmatch.2.1
    have hmem : cInA ∈ ({cInB, cOutB} : Multiset (NormTerm ControlHead)) :=
      Multiset.mem_of_le hle (Multiset.mem_cons_self cInA _)
    change cInA ∈ cInB ::ₘ ({cOutB} : Multiset _) at hmem
    rcases Multiset.mem_cons.mp hmem with h | h
    · exact absurd h (by decide)
    · exact absurd (Multiset.mem_singleton.mp h) (by decide)
  · rw [hfull]
    exact ⟨commRule, List.mem_singleton_self _, rfl, le_rfl, cChB, cTokX, cTokY, rfl, rfl⟩

/-- Positive control 3: sub-bag flattening update with untouched sibling ambient.
Inside root bag `B = {ambSib, cTokDone}`, rewriting `cTokDone` to flattened `m' = pPar [cChA, cChB]`
leaves `ambSib` and its inner bag matches untouched while updating `B` with `T_fire = {cTokDone}`,
`M_fire = {cChA, cChB}` and witnessing the newly created outer match `rPair`. -/
theorem control_pos_3_subbag_flattening_update :
    let ambSib : NormTerm ControlHead := .app .amb [cChA, .app .pPar [cTokX, cTokY]]
    let m' : NormTerm ControlHead := .app .pPar [cChA, cChB]
    let B : Multiset (NormTerm ControlHead) := {ambSib, cTokDone}
    let B_inner : Multiset (NormTerm ControlHead) := {cTokX, cTokY}
    let rPair : BagRule ControlHead ℕ := ⟨1, .handsOn fun T M => T = {cChA, cChB} ∧ M = {cTokDone}⟩
    let rInner : BagRule ControlHead ℕ := ⟨2, .handsOn fun T M => T = {cTokX, cTokY} ∧ M = {cTokDone}⟩
    let rules : BagRuleSet ControlHead ℕ := [rPair, rInner]
    openMembers parSpec m' = [cChA, cChB] ∧
      normFrame controlLaws (.bagF parSpec (B - {cTokDone})) m' = bagTerm parSpec {ambSib, cChA, cChB} ∧
      ambSib ∈ (B - {cTokDone} + (openMembers parSpec m' : Multiset (NormTerm ControlHead))) ∧
      updateBagMatches rules B (localMatches rules B) {cTokDone} (openMembers parSpec m' : List _) =
        localMatches rules {ambSib, cChA, cChB} ∧
      (⟨1, .handsOn {cChA, cChB}, {cTokDone}⟩ : KeptMatch ControlHead ℕ) ∈
        updateBagMatches rules B (localMatches rules B) {cTokDone} (openMembers parSpec m' : List _) ∧
      (⟨2, .handsOn {cTokX, cTokY}, {cTokDone}⟩ : KeptMatch ControlHead ℕ) ∈
        localMatches rules B_inner := by
  intro ambSib m' B B_inner rPair rInner rules
  have hle_m_amb : cTokDone ≤ ambSib := by decide
  have hB_sort : toSortedList B = [cTokDone, ambSib] := by
    have hcomm : B = {cTokDone, ambSib} := by
      change ambSib ::ₘ ({cTokDone} : Multiset _) = cTokDone ::ₘ ({ambSib} : Multiset _)
      exact (Multiset.cons_swap cTokDone ambSib 0).symm
    rw [hcomm]
    exact toSortedList_pair hle_m_amb
  have hxy_le : cTokX ≤ cTokY := by decide
  have hinner_can : IsCanonical controlLaws (.app .pPar [cTokX, cTokY]) :=
    ⟨⟨trivial, trivial, trivial⟩, normApp_controlLaws_par_pair hxy_le rfl rfl⟩
  have hamb_can : IsCanonical controlLaws ambSib := by
    refine ⟨⟨trivial, hinner_can, trivial⟩, ?_⟩
    simp [normApp, findCarrier_controlLaws_amb]
  have hcanB : IsCanonical controlLaws (bagTerm parSpec B) := by
    change IsCanonical controlLaws (.app .pPar (toSortedList B))
    rw [hB_sort]
    exact ⟨⟨trivial, hamb_can, trivial⟩, normApp_controlLaws_par_pair hle_m_amb rfl rfl⟩
  have hmB : cTokDone ∈ B := Multiset.mem_cons_of_mem (Multiset.mem_singleton_self cTokDone)
  have hsub := subbag_step_eq_bag_update controlLaws_valid (spec := parSpec)
    List.mem_cons_self rfl rules hcanB hmB (m' := m')
  have hopen : openMembers parSpec m' = [cChA, cChB] := rfl
  have hBrem : B - {cTokDone} = {ambSib} := by
    have hcomm : B = ({cTokDone} : Multiset _) + {ambSib} := by
      change ambSib ::ₘ ({cTokDone} : Multiset _) = cTokDone ::ₘ ({ambSib} : Multiset _)
      exact (Multiset.cons_swap cTokDone ambSib 0).symm
    rw [hcomm, multiset_add_sub_cancel_left]
  have hB'eq : B - {cTokDone} + (openMembers parSpec m' : Multiset (NormTerm ControlHead)) =
      {ambSib, cChA, cChB} := by
    rw [hBrem, hopen]
    rfl
  have hnc : collapses parSpec
      (toSortedList (B - {cTokDone} + (openMembers parSpec m' : Multiset (NormTerm ControlHead)))) = false := by
    rw [hB'eq]
    have hcd : cChA ≤ cChB := by decide
    have hd_amb : cChB ≤ ambSib := by decide
    have hcomm3 : ({ambSib, cChA, cChB} : Multiset (NormTerm ControlHead)) = {cChA, cChB, ambSib} := by
      change ambSib ::ₘ cChA ::ₘ ({cChB} : Multiset _) = cChA ::ₘ cChB ::ₘ ({ambSib} : Multiset _)
      rw [Multiset.cons_swap ambSib cChA]
      exact congrArg (cChA ::ₘ ·) (Multiset.cons_swap ambSib cChB 0)
    rw [hcomm3, toSortedList_triple hcd hd_amb]
    rfl
  have hupd_eq : updateBagMatches rules B (localMatches rules B) {cTokDone}
      (openMembers parSpec m' : List _) = localMatches rules {ambSib, cChA, cChB} := by
    have h2 := hsub.2.2.1
    rwa [hB'eq] at h2
  refine ⟨hopen, ?_, ?_, hupd_eq, ?_, ?_⟩
  · have h3 := hsub.2.2.2 hnc
    rwa [hB'eq] at h3
  · exact (subbag_step_preserves_siblings parSpec rules (B := B) (m := cTokDone) (m' := m')).1
      ambSib (by rw [hBrem]; exact Multiset.mem_singleton_self ambSib)
  · rw [hupd_eq]
    have hpair_le : ({cChA, cChB} : Multiset (NormTerm ControlHead)) ≤ {ambSib, cChA, cChB} := by
      change cChA ::ₘ ({cChB} : Multiset _) ≤ ambSib ::ₘ cChA ::ₘ ({cChB} : Multiset _)
      exact Multiset.le_cons_self _ ambSib
    exact ⟨rPair, List.mem_cons_self, rfl, hpair_le, rfl, rfl⟩
  · exact ⟨rInner, List.mem_cons_of_mem rPair List.mem_cons_self, rfl, le_rfl, rfl, rfl⟩

/-- Positive control 4: idempotent set re-addition triggers zero new probes on an active set.
Adding `M_fire = {cInA}` to canonical set `S = {cInA, cOutA}` with active `commRule` match `μA`
keeps `μA` in `survivingSetMatches`, yields `M_eff = ∅`, `newSetMatchesTouching = ∅`, and
`updateSetMatches = localSetMatches rules S`. -/
theorem control_pos_4_set_idempotent_add_zero_new :
    let S : Finset (NormTerm ControlHead) := {cInA, cOutA}
    let M_fire : Finset (NormTerm ControlHead) := {cInA}
    let rules : BagRuleSet ControlHead ℕ := [commRule]
    let μA : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cInA, cOutA}, {cTokDone}⟩
    μA ∈ localSetMatches rules S ∧
      μA ∈ survivingSetMatches (localSetMatches rules S) S ∅ M_fire ∧
      M_fire \ (S \ ∅) = ∅ ∧
      newSetMatchesTouching rules S ∅ M_fire = ∅ ∧
      updateSetMatches rules S (localSetMatches rules S) ∅ M_fire = localSetMatches rules S := by
  intro S M_fire rules μA
  have hsubS : ({cInA, cOutA} : Multiset (NormTerm ControlHead)).toFinset ⊆ S := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    change x ∈ cInA ::ₘ ({cOutA} : Multiset _) at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact Finset.mem_insert_self cInA {cOutA}
    · rw [Multiset.mem_singleton.mp hx']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self cOutA)
  have hμA_mem : μA ∈ localSetMatches rules S :=
    ⟨commRule, List.mem_singleton_self _, rfl, hsubS, cChA, cTokX, cTokY, rfl, rfl⟩
  have hμA_surv : μA ∈ survivingSetMatches (localSetMatches rules S) S ∅ M_fire := by
    refine ⟨hμA_mem, ?_⟩
    simpa only [survivesSetStep, Finset.sdiff_empty] using hsubS
  have heff : M_fire \ (S \ ∅) = ∅ := by
    ext x
    simp only [M_fire, S, Finset.sdiff_empty, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, iff_false, not_and, not_not]
    exact Or.inl
  have hloc : IsLocalRuleSet rules := by
    intro r hr
    have hr' : r = commRule := List.mem_singleton.mp hr
    subst hr'
    trivial
  have hzero := set_idempotent_add_zero_new hloc heff
  have hunion : (S \ ∅) ∪ M_fire = S := by
    ext x
    simp [S, M_fire]
  refine ⟨hμA_mem, hμA_surv, heff, hzero.1, ?_⟩
  rw [set_incremental_matches_eq_full, hunion]

/-- Positive control 5: substitution under a binder above a closed bag preserves the bag and its
non-empty match set identically. -/
theorem control_pos_5_binder_above_closed_bag_survives :
    let B : Multiset (NormTerm ControlHead) := {cInA, cOutA}
    let tB : NormTerm ControlHead := bagTerm parSpec B
    let rules : BagRuleSet ControlHead ℕ := [commRule]
    let μA : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cInA, cOutA}, {cTokDone}⟩
    μA ∈ localMatches rules B ∧
      hasFreeBVar 0 tB = false ∧
      substBVar controlLaws 0 cChB tB = tB ∧
      (∀ B', bagTerm parSpec B' = substBVar controlLaws 0 cChB tB →
        localMatches rules B' = localMatches rules B) := by
  intro B tB rules μA
  have hμA : μA ∈ localMatches rules B :=
    ⟨commRule, List.mem_singleton_self _, rfl, le_rfl, cChA, cTokX, cTokY, rfl, rfl⟩
  have hle : cInA ≤ cOutA := by decide
  have hsort : toSortedList B = [cInA, cOutA] := toSortedList_pair hle
  have hinA_can : IsCanonical controlLaws cInA := by
    refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    simp [normApp, findCarrier_controlLaws_pIn]
  have houtA_can : IsCanonical controlLaws cOutA := by
    refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    simp [normApp, findCarrier_controlLaws_pOut]
  have hcanB : IsCanonical controlLaws tB := by
    change IsCanonical controlLaws (.app .pPar (toSortedList B))
    rw [hsort]
    exact ⟨⟨hinA_can, houtA_can, trivial⟩, normApp_controlLaws_par_pair hle rfl rfl⟩
  have hclosed : hasFreeBVar 0 tB = false := by
    simp only [tB, bagTerm, hsort]
    rfl
  have hpres := binder_subst_above_preserves_closed_bag parSpec rules 0 cChB hcanB hclosed
  exact ⟨hμA, hclosed, hpres.2.1, hpres.2.2⟩

/-- Negative control 1: bag multiset subtraction/addition fails on canonical sets.
On set `S = {cTokX, cTokY}`, re-adding `cTokX` under set semantics keeps `{cTokX, cTokY}`
(multiplicity `1`, so `{cTokX, cTokX}` does not fit and removing `cTokX` eliminates `cTokX`),
whereas naive multiset arithmetic produces `{cTokX, cTokX, cTokY}` (spurious multiplicity `2`,
and subtracting `{cTokX}` still leaves `cTokX` present). -/
theorem control_neg_1_bag_multiplicity_subtraction_fails_on_set :
    let S : Finset (NormTerm ControlHead) := {cTokX, cTokY}
    let setAdd : Finset (NormTerm ControlHead) := (S \ ∅) ∪ {cTokX}
    let bagAdd : Multiset (NormTerm ControlHead) := S.val - 0 + {cTokX}
    bagAdd ≠ setAdd.val ∧
      ({cTokX, cTokX} : Multiset (NormTerm ControlHead)) ≤ bagAdd ∧
      ¬ (({cTokX, cTokX} : Multiset (NormTerm ControlHead)) ≤ setAdd.val) ∧
      cTokX ∈ bagAdd - {cTokX} ∧
      cTokX ∉ setAdd \ {cTokX} := by
  intro S setAdd bagAdd
  have hab : cTokX ≠ cTokY := by decide
  have hSval : S.val = {cTokX, cTokY} := by
    change Multiset.ndinsert cTokX ({cTokY} : Multiset _) = cTokX ::ₘ {cTokY}
    exact Multiset.ndinsert_of_notMem (by simp [hab])
  have hsetEq : setAdd = S := by ext x; simp [setAdd, S]
  have hbagEq : bagAdd = {cTokX, cTokX, cTokY} := by
    simp only [bagAdd, tsub_zero, hSval]
    change (cTokX ::ₘ ({cTokY} : Multiset _)) + {cTokX} = cTokX ::ₘ cTokX ::ₘ {cTokY}
    rw [Multiset.cons_add, add_comm ({cTokY} : Multiset _) {cTokX}]
    rfl
  have hcnt_bag : bagAdd.count cTokX = 2 := by
    rw [hbagEq]
    change (cTokX ::ₘ cTokX ::ₘ ({cTokY} : Multiset _)).count cTokX = 2
    simp [hab]
  have hcnt_set : setAdd.val.count cTokX = 1 := by
    rw [hsetEq, hSval]
    change (cTokX ::ₘ ({cTokY} : Multiset _)).count cTokX = 1
    simp [hab]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hc := congrArg (fun m => Multiset.count cTokX m) heq
    omega
  · rw [Multiset.le_iff_count]
    intro x
    by_cases hxa : x = cTokX
    · subst hxa
      change (cTokX ::ₘ ({cTokX} : Multiset _)).count cTokX ≤ bagAdd.count cTokX
      simp [hcnt_bag]
    · change (cTokX ::ₘ ({cTokX} : Multiset _)).count x ≤ bagAdd.count x
      simp [hxa]
  · intro hle
    have hc := Multiset.le_iff_count.mp hle cTokX
    have hp : (({cTokX, cTokX} : Multiset (NormTerm ControlHead)).count cTokX) = 2 := by
      change (cTokX ::ₘ ({cTokX} : Multiset _)).count cTokX = 2; simp
    omega
  · rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_singleton_self, hcnt_bag]
    omega
  · simp [Finset.mem_sdiff]

/-- Negative control 2: substitution under a binder into an open bag invalidates the cache.
Before substitution, `B_before = {cInOpen, cOutA}` has zero `Comm` matches.
After `substBVar controlLaws 0 cChA`, it becomes a distinct canonical bag `B_after = {cInA, cOutA}`
which gains a brand-new `Comm` match. -/
theorem control_neg_2_binder_subst_into_open_bag_invalidates :
    let B_before : Multiset (NormTerm ControlHead) := {cInOpen, cOutA}
    let B_after : Multiset (NormTerm ControlHead) := {cInA, cOutA}
    let t_before : NormTerm ControlHead := bagTerm parSpec B_before
    let t_after : NormTerm ControlHead := bagTerm parSpec B_after
    let rules : BagRuleSet ControlHead ℕ := [commRule]
    let μ_new : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cInA, cOutA}, {cTokDone}⟩
    hasFreeBVar 0 t_before = true ∧
      substBVar controlLaws 0 cChA t_before = t_after ∧
      t_before ≠ t_after ∧
      localMatches rules B_before = ∅ ∧
      μ_new ∈ localMatches rules B_after ∧
      localMatches rules B_before ≠ localMatches rules B_after := by
  intro B_before B_after t_before t_after rules μ_new
  have hle_before : cInOpen ≤ cOutA := by decide
  have hle_after : cInA ≤ cOutA := by decide
  have hsort_before : toSortedList B_before = [cInOpen, cOutA] := toSortedList_pair hle_before
  have hsort_after : toSortedList B_after = [cInA, cOutA] := toSortedList_pair hle_after
  have hfree : hasFreeBVar 0 t_before = true := by
    simp only [t_before, bagTerm, hsort_before]
    rfl
  have hsubst_in : substBVar controlLaws 0 cChA cInOpen = cInA := rfl
  have hsubst_out : substBVar controlLaws 0 cChA cOutA = cOutA := rfl
  have hsubst : substBVar controlLaws 0 cChA t_before = t_after := by
    change substBVar controlLaws 0 cChA (.app .pPar (toSortedList B_before)) =
      .app .pPar (toSortedList B_after)
    rw [hsort_before, hsort_after, substBVar, substBVarList, substBVarList, substBVarList,
      hsubst_in, hsubst_out]
    exact normApp_controlLaws_par_pair hle_after rfl rfl
  have hne_term : t_before ≠ t_after := by
    simp only [t_before, t_after, bagTerm, hsort_before, hsort_after]
    decide
  have hempty_before : localMatches rules B_before = ∅ := by
    ext μ
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨r, hr, hmatch⟩
    have hr' : r = commRule := List.mem_singleton.mp hr
    subst hr'
    cases hsc : μ.scope with
    | singleMember _ | wholeCarrier _ =>
        simp [BagRule.MatchesBag, commRule, hsc] at hmatch
    | handsOn taken =>
        simp only [BagRule.MatchesBag, commRule, hsc] at hmatch
        rcases hmatch.2.2 with ⟨ch, body, msg, htaken, _⟩
        have hle := hmatch.2.1
        rw [htaken] at hle
        have hin_mem : NormTerm.app .pIn [ch, body] ∈ B_before :=
          Multiset.mem_of_le hle (Multiset.mem_cons_self _ _)
        have hout_mem : NormTerm.app .pOut [ch, msg] ∈ B_before :=
          Multiset.mem_of_le hle (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
        change NormTerm.app .pIn [ch, body] ∈ cInOpen ::ₘ ({cOutA} : Multiset _) at hin_mem
        change NormTerm.app .pOut [ch, msg] ∈ cInOpen ::ₘ ({cOutA} : Multiset _) at hout_mem
        rcases Multiset.mem_cons.mp hin_mem with hin_eq | hin_out
        · unfold cInOpen at hin_eq
          have hch1 : ch = .bvar 0 := by
            injection hin_eq with _ hargs
            injection hargs with hch _
          rcases Multiset.mem_cons.mp hout_mem with hout_in | hout_eq
          · unfold cInOpen at hout_in; cases hout_in
          · have hout_eq' := Multiset.mem_singleton.mp hout_eq
            unfold cOutA at hout_eq'
            have hch2 : ch = cChA := by
              injection hout_eq' with _ hargs
              injection hargs with hch _
            rw [hch1] at hch2
            cases hch2
        · have hin_out' := Multiset.mem_singleton.mp hin_out
          unfold cOutA at hin_out'
          cases hin_out'
  have hmem_after : μ_new ∈ localMatches rules B_after :=
    ⟨commRule, List.mem_singleton_self _, rfl, le_rfl, cChA, cTokX, cTokY, rfl, rfl⟩
  have hne_matches : localMatches rules B_before ≠ localMatches rules B_after := by
    intro heq
    rw [hempty_before] at heq
    have : μ_new ∈ (∅ : Set (KeptMatch ControlHead ℕ)) := heq ▸ hmem_after
    exact this
  exact ⟨hfree, hsubst, hne_term, hempty_before, hmem_after, hne_matches⟩

/-- Negative control 3: flattening a sub-bag creates a brand-new cross-match.
Inside `B = {cInA, cTokDone}`, when `cTokDone` rewrites to `m' = pPar [cOutA, cTokY]`, the unopened
update `B - {cTokDone} + {m'}` misses the `Comm` match `{cInA, cOutA}`, whereas the opened update
`B - {cTokDone} + openMembers parSpec m' = {cInA, cOutA, cTokY}` exposes `{cInA, cOutA}`. -/
theorem control_neg_3_flattening_subbag_creates_cross_match :
    let m' : NormTerm ControlHead := .app .pPar [cOutA, cTokY]
    let B : Multiset (NormTerm ControlHead) := {cInA, cTokDone}
    let B_unopened : Multiset (NormTerm ControlHead) := B - {cTokDone} + {m'}
    let B_opened : Multiset (NormTerm ControlHead) :=
      B - {cTokDone} + (openMembers parSpec m' : List (NormTerm ControlHead))
    let rules : BagRuleSet ControlHead ℕ := [commRule]
    let μ_cross : KeptMatch ControlHead ℕ := ⟨1, .handsOn {cInA, cOutA}, {cTokDone}⟩
    localMatches rules B_unopened = ∅ ∧
      μ_cross ∈ localMatches rules B_opened ∧
      B_unopened ≠ B_opened ∧
      localMatches rules B_unopened ≠ localMatches rules B_opened := by
  intro m' B B_unopened B_opened rules μ_cross
  have hBrem : B - {cTokDone} = {cInA} := by
    have hcomm : B = ({cTokDone} : Multiset _) + {cInA} := by
      change cInA ::ₘ ({cTokDone} : Multiset _) = cTokDone ::ₘ ({cInA} : Multiset _)
      exact (Multiset.cons_swap cTokDone cInA 0).symm
    rw [hcomm, multiset_add_sub_cancel_left]
  have hUnop : B_unopened = {cInA, m'} := by
    change B - {cTokDone} + {m'} = {cInA, m'}
    rw [hBrem]
    rfl
  have hOpen : openMembers parSpec m' = [cOutA, cTokY] := rfl
  have hOp : B_opened = {cInA, cOutA, cTokY} := by
    change B - {cTokDone} + (openMembers parSpec m' : Multiset _) = {cInA, cOutA, cTokY}
    rw [hBrem, hOpen]
    rfl
  have hempty : localMatches rules B_unopened = ∅ := by
    ext μ
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨r, hr, hmatch⟩
    have hr' : r = commRule := List.mem_singleton.mp hr
    subst hr'
    cases hsc : μ.scope with
    | singleMember _ | wholeCarrier _ =>
        simp [BagRule.MatchesBag, commRule, hsc] at hmatch
    | handsOn taken =>
        simp only [BagRule.MatchesBag, commRule, hsc] at hmatch
        rcases hmatch.2.2 with ⟨ch, body, msg, htaken, _⟩
        have hle := hmatch.2.1
        rw [htaken, hUnop] at hle
        have hout_mem : NormTerm.app .pOut [ch, msg] ∈ ({cInA, m'} : Multiset _) :=
          Multiset.mem_of_le hle (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
        change NormTerm.app .pOut [ch, msg] ∈ cInA ::ₘ ({m'} : Multiset _) at hout_mem
        rcases Multiset.mem_cons.mp hout_mem with h1 | h2
        · unfold cInA at h1; cases h1
        · have h2' := Multiset.mem_singleton.mp h2
          dsimp only [m'] at h2'
          cases h2'
  have hmem_op : μ_cross ∈ localMatches rules B_opened := by
    refine ⟨commRule, List.mem_singleton_self _, rfl, ?_, cChA, cTokX, cTokY, rfl, rfl⟩
    rw [hOp]
    change cInA ::ₘ cOutA ::ₘ 0 ≤ cInA ::ₘ cOutA ::ₘ ({cTokY} : Multiset _)
    exact Multiset.cons_le_cons cInA (Multiset.cons_le_cons cOutA (Multiset.zero_le _))
  have hne_matches : localMatches rules B_unopened ≠ localMatches rules B_opened := by
    intro heq
    rw [hempty] at heq
    have : μ_cross ∈ (∅ : Set (KeptMatch ControlHead ℕ)) := heq ▸ hmem_op
    exact this
  have hne_bag : B_unopened ≠ B_opened :=
    fun heq => hne_matches (congrArg (localMatches rules) heq)
  exact ⟨hempty, hmem_op, hne_bag, hne_matches⟩

/-- Negative control 4: a non-`HandsOn` (`wholeCarrier`) rule breaks local survival under pure
addition. Matching the exact 2-element bag `{cTokX, cTokY}` with no rest succeeds on
`B = {cTokX, cTokY}` and fails on `B' = {cTokX, cTokY, cChA}` even though `T_fire = 0`. -/
theorem control_neg_4_non_handsOn_wholeBag_breaks_local_survival :
    let B : Multiset (NormTerm ControlHead) := {cTokX, cTokY}
    let B' : Multiset (NormTerm ControlHead) := B - 0 + {cChA}
    let rWhole : BagRule ControlHead ℕ :=
      ⟨1, .wholeCarrier fun whole M => whole = {cTokX, cTokY} ∧ M = {cTokDone}⟩
    let rules : BagRuleSet ControlHead ℕ := [rWhole]
    let μ : KeptMatch ControlHead ℕ := ⟨1, .wholeCarrier {cTokX, cTokY}, {cTokDone}⟩
    μ ∈ localMatches rules B ∧
      B' ≠ B ∧
      μ ∉ localMatches rules B' ∧
      μ ∉ updateBagMatches rules B (localMatches rules B) 0 {cChA} := by
  intro B B' rWhole rules μ
  have hmemB : μ ∈ localMatches rules B :=
    ⟨rWhole, List.mem_singleton_self _, rfl, rfl, rfl, rfl⟩
  have hne : B' ≠ B := by
    intro heq
    have hcard := congrArg Multiset.card heq
    simp [B', B] at hcard
  have hnotB' : μ ∉ localMatches rules B' :=
    wholeCarrier_invalidated_on_change hne ⟨{cTokX, cTokY}, rfl⟩ hmemB
  refine ⟨hmemB, hne, hnotB', ?_⟩
  rw [bag_incremental_matches_eq_full]
  exact hnotB'

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ZipperBagMatches
