module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Finite-pool allocation for the authored restriction rule

The input pool and old world are public. The relation environment lists
each eligible handle once; the sampling law chooses uniformly among
those handles. At exhaustion the allocation relation returns no tuple.
An allocated handle is reserved before the next draw.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation.Pool

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRuleUsing_empty_eq_applyBindings)
open Mettapedia.OSLF.MeTTaIL.Substitution

def available (pool : List String) (reserved : Finset String) : Finset String := pool.toFinset \ reserved

def allocator (pool : List String) : RelationEnv where
  tuples
    | "FreshAtom", [world, _] =>
      match support? world with
      | none => []
      | some reserved =>
        (pool.dedup.filter fun a => a ∉ reserved).map fun a => [world, .fvar a]
    | _, _ => []

theorem tuple_iff (pool : List String) {world : Pattern} {reserved : Finset String}
    (known : support? world = some reserved) (request : Pattern) (a : String) :
    [world, .fvar a] ∈ (allocator pool).tuples "FreshAtom" [world,request] ↔ a ∈ available pool reserved := by
  simp [allocator, known, available]

theorem remaining {world : Pattern} {reserved : Finset String} (snapshot : support? world = some reserved)
    {pool : List String} {a : String} (eligible : a ∈ available pool reserved) :
    support? (reserve world a) = some (insert a reserved) ∧
      available pool (insert a reserved) = (available pool reserved).erase a := by
  refine ⟨by simp [reserve, support?, snapshot, (Finset.mem_sdiff.mp eligible).2], ?_⟩
  ext b
  simp [available]
  tauto

/-- The actual Allocate row, including the premise inferred from the
author's declaration and the substitution that opens the body. -/
private def rule : RewriteRule := language.rewrites[2]'(by decide +kernel)

private def before (world body : Pattern) : Bindings := [("p",body),("w",world)]
private def after (world body : Pattern) (a : String) : Bindings := ("n", .fvar a) :: before world body

private theorem initial_match (world body : Pattern) :
    before world body ∈ matchPatternForRule language rule (config world (restrict body)) := by
  change before world body ∈ matchPattern
    (.apply "Config" [.fvar "w", .apply "PNew" [.lambda none (.fvar "p")]]) (config world (restrict body))
  simp [config, restrict, before, matchPattern, matchArgs, mergeBindings, List.foldlM]

private theorem query_returns {env : RelationEnv} {world body : Pattern} {a : String}
    (answer : [world,.fvar a] ∈ env.tuples "FreshAtom" [world,.fvar "n"]) :
    after world body a ∈ applyPremisesWithEnv env language rule.premises (before world body) := by
  rw [show rule.premises = [.relationQuery "FreshAtom" [.fvar "w", .fvar "n"]] from rfl]
  simp only [applyPremisesWithEnv, List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, premiseStepWithEnv]
  apply List.mem_flatMap.mpr
  refine ⟨[world,.fvar a], List.mem_append_right _ ?_, ?_⟩
  · simpa [before, applyBindings] using answer
  · apply List.mem_filterMap.mpr
    refine ⟨[("n", .fvar a)], ?_, ?_⟩
    · simp [matchRelationArgs, matchRelationArgument, before, Bindings.lookup, mergeBindings, List.foldlM]
    · simp [mergeBindings, before, after, List.foldlM]

private theorem reduct (world body : Pattern) (a : String) :
    applyBindingsForRule language rule (after world body a) =
      config (reserve world a) (instantiateBVar (.fvar a) body) := by
  rw [applyBindingsForRule, applyBindingsForRuleUsing_empty_eq_applyBindings _ _ (by decide_cbv)]
  change applyBindings (after world body a) (.apply "Config" [.apply "WorldExtend" [.fvar "w", .fvar "n"],
    .subst (.fvar "p") (.fvar "n")]) = _
  simp [applyBindings, after, before, reserve, config]

/-- Every possible sample drives the real authored restriction rule,
for arbitrary world and body. -/
theorem authored_allocation {pool : List String} {world : Pattern} {reserved : Finset String}
    (snapshot : support? world = some reserved) (body : Pattern) {a : String} (eligible : a ∈ available pool reserved) :
    config (reserve world a) (instantiateBVar (.fvar a) body) ∈
      rewriteStepWithPremisesUsing (allocator pool) language (config world (restrict body)) := by
  apply List.mem_flatMap.mpr
  refine ⟨rule, List.getElem_mem _, List.mem_flatMap.mpr ⟨before world body, initial_match _ _, ?_⟩⟩
  exact List.mem_map.mpr ⟨after world body a, query_returns ((tuple_iff pool snapshot _ _).mpr eligible),
    reduct _ _ _⟩

noncomputable def law (pool : List String) (reserved : Finset String)
    (existsFresh : (available pool reserved).Nonempty) : PMF String := by
  let choices := available pool reserved
  refine PMF.ofFinset (fun a => if a ∈ choices then (choices.card : ENNReal)⁻¹ else 0)
    choices ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have nonzero : (choices.card : ENNReal) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.mp existsFresh
    exact ENNReal.mul_inv_cancel nonzero (ENNReal.natCast_ne_top choices.card)
  · intro a ineligible
    simp [ineligible]

theorem law_apply {pool : List String} {reserved : Finset String}
    (live : (available pool reserved).Nonempty) (a : String) :
    law pool reserved live a =
      if a ∈ available pool reserved then ((available pool reserved).card : ENNReal)⁻¹ else 0 := rfl

theorem law_apply_of_mem {pool : List String} {reserved : Finset String} {a : String}
    (live : (available pool reserved).Nonempty) (eligible : a ∈ available pool reserved) :
    law pool reserved live a = ((available pool reserved).card : ENNReal)⁻¹ := by
  rw [law_apply, ite_eq_left eligible]

theorem supported_iff {pool : List String} {reserved : Finset String}
    (live : (available pool reserved).Nonempty) (a : String) :
    a ∈ (law pool reserved live).support ↔ a ∈ available pool reserved := by
  rw [PMF.mem_support_iff, law_apply]
  by_cases eligible : a ∈ available pool reserved <;> simp [eligible]

open scoped Classical in
theorem law_event {pool : List String} {reserved : Finset String}
    (live : (available pool reserved).Nonempty) (event : Set String) :
    (law pool reserved live).toOuterMeasure event =
      ((available pool reserved).filter (· ∈ event)).card /
        ((available pool reserved).card : ENNReal) := by
  rw [PMF.toOuterMeasure_apply]
  simp_rw [Set.indicator_apply, law_apply, ← ite_and]
  let eligible := available pool reserved
  let hits := eligible.filter (· ∈ event)
  calc
    _ = ∑ a ∈ hits, if a ∈ event ∧ a ∈ eligible then (eligible.card : ENNReal)⁻¹ else 0 :=
      tsum_eq_sum fun _ absent => ite_eq_right fun h => absent (Finset.mem_filter.mpr h.symm)
    _ = ∑ _ ∈ hits, (eligible.card : ENNReal)⁻¹ :=
      Finset.sum_congr rfl fun _ present => ite_eq_left (Finset.mem_filter.mp present).symm
    _ = _ := by simp only [hits, eligible, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The fresh-world update samples without replacement. Overlapping
public pools in different worlds correspond to different conditionings. -/
theorem second_law {pool : List String} {reserved : Finset String} {a b : String}
    (second : (available pool (insert a reserved)).Nonempty) :
    (b ∈ (law pool (insert a reserved) second).support ↔ b ∈ available pool reserved ∧ b ≠ a) ∧
      (∀ fresh ∈ available pool (insert a reserved),
        law pool (insert a reserved) second fresh = ((available pool (insert a reserved)).card : ENNReal)⁻¹) := by
  refine ⟨?_, fun _ eligible => law_apply_of_mem second eligible⟩
  rw [supported_iff]
  simp [available]
  tauto

/-- A double restriction binds the first atom as the output channel
and the second atom in the transmitted process. Reservations thread
through the actual two authored firings. -/
theorem two_allocations {pool : List String} {world : Pattern} {reserved : Finset String}
    (snapshot : support? world = some reserved) {a b : String}
    (first : a ∈ available pool reserved) (second : b ∈ available pool (insert a reserved)) :
    let payload := fun (channel value : Pattern) => Pattern.apply "POutput" [channel, .apply "PDrop" [value]]
    let step := rewriteStepWithPremisesUsing (allocator pool) language
    let mid := config (reserve world a) (restrict (payload (.fvar a) (.bvar 0)))
    mid ∈ step (config world (restrict (restrict (payload (.bvar 1) (.bvar 0))))) ∧
      config (reserve (reserve world a) b) (payload (.fvar a) (.fvar b)) ∈ step mid ∧ a ≠ b := by
  dsimp only
  obtain ⟨world', space⟩ := remaining snapshot first
  refine ⟨?_, ?_, ?_⟩
  · simpa [restrict, instantiateBVar, instantiateBVarAt, liftBVars] using
      authored_allocation snapshot (restrict (.apply "POutput" [.bvar 1, .apply "PDrop" [.bvar 0]])) first
  · simpa [instantiateBVar, instantiateBVarAt, liftBVars] using
      authored_allocation world' (.apply "POutput" [.fvar a, .apply "PDrop" [.bvar 0]]) second
  · rw [space] at second
    exact (Finset.mem_erase.mp second).1.symm

example (world : Pattern) (reserved : Finset String) (known : support? world = some reserved) :
    (allocator []).tuples "FreshAtom" [world,.fvar "n"] = [] := by simp [allocator, known]

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation.Pool
