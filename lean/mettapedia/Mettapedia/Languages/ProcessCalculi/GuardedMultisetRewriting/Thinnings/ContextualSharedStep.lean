module

public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ReferenceStepChain
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.SharedSteps

/-!
# Contextual reference execution refines the actual guarded rewriting step

Gather recovery may extend the shared store before outputs are built. Existing
bag references retain their meaning across both extensions. Query matching is
complete at its declared input patterns, so absence and exact-count checks
use the same regions as the core calculus. Output templates remain unrestricted
by the inverse-matching profile.

Soundness and completeness (`sharedStep_sound`, `sharedStep_complete`) are
obtained by instantiating `SharedStoreRefinement.RefStoreSpec`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

variable {Head V : Type} [DecidableEq Head] [DecidableEq V]

def RuleInput (rule : Rule V (Term Head) (Pattern Head V)) : Prop :=
  (∀ p ∈ rule.take ++ rule.read, p.Input) ∧ ∀ check ∈ rule.checks, check.pattern.Input

/-- Only gathers and observed regions require inverse-matching completeness. -/
def ruleInputCheck (rule : Rule V (Term Head) (Pattern Head V)) : Bool :=
  (rule.take ++ rule.read).all Pattern.inputCheck &&
    rule.checks.all (fun check => check.pattern.inputCheck)

omit [DecidableEq Head] [DecidableEq V] in
theorem ruleInputCheck_iff (rule : Rule V (Term Head) (Pattern Head V)) :
    ruleInputCheck rule = true ↔ RuleInput rule := by
  simp only [ruleInputCheck, Bool.and_eq_true, List.all_eq_true, Pattern.inputCheck_iff, RuleInput]

/-- The implementation relation uses the common reference matcher, graft and constructor builder. -/
def SharedStep (rule : Rule V (Term Head) (Pattern Head V)) (store : Store Head) (bag : Multiset Ref)
    (finalStore : Store Head) (finalBag : Multiset Ref) : Prop :=
  ∃ (matchStore : Store Head) (assignment : Subst V Ref) (frame kept : Multiset Ref)
      (taken read made : List Ref),
    taken.length = rule.take.length ∧ bag = frame + taken + kept ∧
    kept ≤ (read : Multiset Ref) ∧ (∀ r ∈ read, r ∈ kept) ∧
    matchListContextR (rule.take ++ rule.read) store (fun _ => none) (taken ++ read) =
      (matchStore, some assignment) ∧
    (∀ check ∈ rule.checks, check.holds (unfoldSubst matchStore assignment)
      ((bag.filter fun r => (matchContextR matchStore check.pattern assignment r).2.isSome).map (unfold matchStore))) ∧
    instantiateTemplatesR rule.produce matchStore assignment = (finalStore, some made) ∧
    finalBag = frame + kept + made

private def contextualStoreSpec :
    SharedStoreRefinement.RefStoreSpec (layer (Head := Head) (V := V)) (Store Head) Ref where
  Grow := (· <+: ·)
  grow_trans := List.IsPrefix.trans
  Canon := Canonical
  ValidRef := CanonRef
  ValidSubst := CanonSubst
  unfold := unfold
  defaultRef := ⟨[], 0⟩
  validRef_grow _ g hr := hr.prefix g
  unfold_grow ca g hr := unfold_prefix ca.topo g hr.valid
  matchListR := matchListContextR
  checkMatch q st σ r := (matchContextR st q σ r).2.isSome
  instListR := instantiateTemplatesR
  RuleOK := RuleInput
  matchListR_spec rule input st rs canon hrs := by
    obtain ⟨grows, matchCanon, assigns, matchExact⟩ :=
      matchListContextR_spec (rule.take ++ rule.read) st (fun _ => none) rs canon
        (fun _ _ h => by cases h) hrs
    rw [unfoldSubst_none] at matchExact
    refine ⟨grows, matchCanon, assigns, fun σ hσ => ?_, fun σT hchain => ?_⟩
    · rw [hσ, Option.map_some] at matchExact
      exact (matchList_exact _ _ _ _ input.1).mp matchExact.symm
    · rw [(matchList_exact _ _ _ _ input.1).mpr hchain] at matchExact
      cases h : (matchListContextR (rule.take ++ rule.read) st (fun _ => none) rs).2 with
      | none => rw [h] at matchExact; simp at matchExact
      | some σ =>
          rw [h] at matchExact
          simp only [Option.map_some, Option.some.injEq] at matchExact
          exact ⟨σ, rfl, matchExact⟩
  checkMatch_spec _ input check mem st σ bag canon hσ hbag :=
    matchesIn_contextual_shared canon hσ check.pattern (input.2 check mem) hbag
  instListR_spec ps st σ canon hσ := instantiateTemplatesR_spec ps st canon σ hσ

theorem sharedStep_sound {rule : Rule V (Term Head) (Pattern Head V)} (input : RuleInput rule)
    {store finalStore : Store Head} {bag finalBag : Multiset Ref}
    (canonical : Canonical store) (validBag : ∀ r ∈ bag, CanonRef store r)
    (step : SharedStep rule store bag finalStore finalBag) :
    store <+: finalStore ∧ Canonical finalStore ∧ (∀ r ∈ finalBag, CanonRef finalStore r) ∧
      Step layer rule (trees store bag) (trees finalStore finalBag) :=
  (contextualStoreSpec (Head := Head) (V := V)).sharedStep_sound input canonical validBag step

/-- Every core instance in the declared input profile is realized by the reference implementation. -/
theorem sharedStep_complete {rule : Rule V (Term Head) (Pattern Head V)} (input : RuleInput rule)
    {store : Store Head} {bag : Multiset Ref} (canonical : Canonical store)
    (validBag : ∀ r ∈ bag, CanonRef store r) {after : Multiset (Term Head)}
    (step : Step layer rule (trees store bag) after) :
    ∃ finalStore finalBag, SharedStep rule store bag finalStore finalBag ∧ trees finalStore finalBag = after :=
  (contextualStoreSpec (Head := Head) (V := V)).sharedStep_complete input canonical validBag step

namespace InputControls

theorem compound_output_does_not_restrict_rule_input : ruleInputCheck Controls.specialize = true := by decide

def repeatedInput : Rule Nat (Term Nat) (Pattern Nat Nat) :=
  { take := [], read := [Controls.hole 1 2 [.idx 0, .idx 0]], checks := [], produce := [] }

theorem repeated_input_not_in_unique_fragment : ruleInputCheck repeatedInput = false := by decide

end InputControls

end Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
