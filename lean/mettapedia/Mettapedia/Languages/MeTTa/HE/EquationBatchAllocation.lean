module

public import Mettapedia.Languages.MeTTa.HE.EquationFreshening
public import Mettapedia.Machines.NameSupplies.OrbitRepresentatives

/-!
# One fresh-name allocation for a complete equation lookup

Allocate once for the lookup, keyed by stored variable identity. Distinct identities are
separated, repeated identities reuse their fresh name, and neither captures the caller's
names. This is stronger than independent alpha variants for the separate equations and
different from allocating a disjoint alphabet for every equation. The existing frontier
judgment admits a frontier with this allocation; its other frontiers are not redefined here.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.EquationBatchAllocation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Steps
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_comp renameTypeVars_congr_on_typeVars)
open Spec.Match.Merge (MatchRel equalityGroundedSemantic)
open Spec.Bindings.ScopeObservation (LogicalMergeRel)
open EquationFreshening (rename_alpha row_miss_of_instance)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes pair_disjoint)

/-- Include names retained outside the immediate query, such as the earlier publication history. -/
def protectedNames (retained : List String) (live : List Atom) (query : Atom) (incoming : Bindings) :=
  retained ++ EquationScope.visibleNames live query incoming

def sourceNames (space : Space) : List String := (space.atoms.flatMap TypeSubst.typeVars).dedup

structure Allocation (visibleNames : List String) where
  name : String → String
  injective : Function.Injective name
  avoids : ∀ raw, name raw ∉ visibleNames

/-- The call's stored identities index one executable allocation, not one allocation per row. -/
def allocate (space : Space) (visibleNames : List String) (seed : Nat) : Allocation visibleNames where
  name := instanceName visibleNames (sourceNames space) seed
  injective := instanceName_injective _ _ _
  avoids := instanceName_not_mem _ _ _

def instanceOf {visibleNames : List String} (a : Allocation visibleNames) : Atom → Atom := renameTypeVars a.name

theorem same_identity_iff {visibleNames : List String} (a : Allocation visibleNames) (left right : String) :
    a.name left = a.name right ↔ left = right := a.injective.eq_iff

theorem legal_instance (retained : List String) (live : List Atom) (query : Atom) (incoming : Bindings)
    (a : Allocation (protectedNames retained live query incoming)) (left right : Atom) :
    AlphaVariantRel live query incoming left right (instanceOf a left) (instanceOf a right) := by
  refine ⟨a.name, a.injective, rename_alpha _ _, rename_alpha _ _, ?_⟩
  intro raw _ visible
  exact a.avoids raw (List.mem_append_right retained ((EquationScope.mem_visibleNames_iff ..).mpr visible))

/-- One permutation renames the instances of *all* atoms in a space at once. A later caller may
observe equality across atoms or across alternatives, so separate permutations do not suffice. -/
theorem same_batch {visibleNames : List String} (space : Space) (a b : Allocation visibleNames) :
    ∃ p : Equiv.Perm String, Fixes visibleNames p ∧
      ∀ atom ∈ space.atoms, renameTypeVars p (instanceOf a atom) = instanceOf b atom := by
  let raw := sourceNames space
  have distinct : raw.Nodup := List.nodup_dedup _
  have privateA : ∀ n ∈ raw.map a.name, n ∉ visibleNames := by
    intro n member
    obtain ⟨prior, _, rfl⟩ := List.mem_map.mp member
    exact a.avoids prior
  have privateB : ∀ n ∈ raw.map b.name, n ∉ visibleNames := by
    intro n member
    obtain ⟨prior, _, rfl⟩ := List.mem_map.mp member
    exact b.avoids prior
  obtain ⟨p, fixed, matched⟩ := pair_disjoint visibleNames (raw.map a.name) (raw.map b.name)
    (List.Nodup.map a.injective distinct) (List.Nodup.map b.injective distinct) (by simp) privateA privateB
  refine ⟨p, fixed, ?_⟩
  intro atom stored
  change renameTypeVars p (renameTypeVars a.name atom) = renameTypeVars b.name atom
  rw [renameTypeVars_comp]
  apply renameTypeVars_congr_on_typeVars
  intro name occurs
  have inRaw : name ∈ raw := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨atom, stored, occurs⟩)
  rw [List.map_map, List.map_eq_map_iff] at matched
  exact matched name inRaw

def Uses {visibleNames : List String} (a : Allocation visibleNames) (work : EquationWork) : Prop :=
  work.pattern = instanceOf a work.left ∧ work.body = instanceOf a work.right

/-- A complete source lookup can use the single allocation for every selected equation, with
all misses reflecting the original match/no-match judgment. This fixes no spelling, and does
not assert that every presentation of the principal bindings has already been canonicalized. -/
theorem frontier_exists (space : Space) (retained : List String) (live : List Atom) (query : Atom)
    (incoming : Bindings) (a : Allocation (protectedNames retained live query incoming)) :
    ∃ results, EquationFrontierRel space live query incoming results ∧ ∀ work ∈ results, Uses a work := by
  classical
  have classify (entry : Atom × Nat) (member : entry ∈ space.atoms.zipIdx) :
      ∃ work, EquationRowResultsRel live query incoming entry.2 entry.1 work ∧ ∀ result ∈ work, Uses a result := by
    have stored := List.mem_zipIdx_iff_getElem?.mp member
    by_cases equation : ∃ left right, entry.1 = .expression [.symbol "=", left, right]
    · obtain ⟨left, right, shape⟩ := equation
      rw [shape] at stored ⊢
      have variant := legal_instance retained live query incoming a left right
      by_cases compatible : ∃ matched output,
          MatchRel equalityGroundedSemantic query (instanceOf a left) matched ∧ LogicalMergeRel matched incoming output
      · obtain ⟨matched, output, matchProof, mergeProof⟩ := compatible
        obtain ⟨heOutput, heMerge⟩ :=
          (Spec.Eval.Steps.HEMergeRel.exists_iff_logical matched incoming).mpr ⟨output, mergeProof⟩
        refine ⟨_, .hit entry.2 left right _ _ matched heOutput variant matchProof heMerge, ?_⟩
        intro result found
        obtain rfl := List.mem_singleton.mp found
        exact ⟨rfl, rfl⟩
      · exact ⟨[], row_miss_of_instance stored variant (fun matched output proofs => compatible ⟨matched, output, proofs⟩),
          fun _ h => by cases h⟩
    · exact ⟨[], .irrelevant entry.2 entry.1 (fun left right shape => equation ⟨left, right, shape⟩), fun _ h => by cases h⟩
  have scan : ∀ entries : List (Atom × Nat), (∀ entry ∈ entries, entry ∈ space.atoms.zipIdx) →
      ∃ blocks, List.Forall₂ (fun entry work => EquationRowResultsRel live query incoming entry.2 entry.1 work)
        entries blocks ∧ ∀ item ∈ blocks.flatten, Uses a item := by
    intro entries
    induction entries with
    | nil => exact fun _ => ⟨[], .nil, fun _ impossible => by cases impossible⟩
    | cons entry rest ih =>
      intro stored
      obtain ⟨work, row, rowUses⟩ := classify entry (stored entry (List.mem_cons_self ..))
      obtain ⟨blocks, rows, otherUses⟩ := ih (fun e found => stored e (List.mem_cons_of_mem _ found))
      refine ⟨work :: blocks, .cons row rows, ?_⟩
      intro item inside
      rcases List.mem_append.mp inside with current | later
      · exact rowUses item current
      · exact otherUses item later
  obtain ⟨blocks, rows, uses⟩ := scan space.atoms.zipIdx (fun _ found => found)
  exact ⟨blocks.flatten, .completed rows, uses⟩

namespace Examples

def facts : Space := Space.ofList [
  .expression [.symbol "=", .symbol "first", .var "x"],
  .expression [.symbol "=", .symbol "second", .expression [.symbol "pair", .var "x", .var "y"]]]

def shared : Allocation ["x#0", "still-visible"] := allocate facts ["x#0", "still-visible"] 0

/-- The repeated stored name is retained across two alternatives, but the other name does
not join that equality class. The first candidate spelling captures a retained name. -/
theorem across_equations :
    instanceOf shared (.var "x") = .var (shared.name "x") ∧
    instanceOf shared (.expression [.symbol "pair", .var "x", .var "y"]) =
      .expression [.symbol "pair", .var (shared.name "x"), .var (shared.name "y")] ∧
    shared.name "x" ≠ shared.name "y" ∧ shared.name "x" ≠ "x#0" := by
  refine ⟨by simp [instanceOf, renameTypeVars], by simp [instanceOf, renameTypeVars], ?_, ?_⟩
  · intro same
    exact (by decide : "x" ≠ "y") (shared.injective same)
  · intro caught
    apply shared.avoids "x"
    rw [caught]
    decide

theorem independent_split_is_not_a_batch :
    ¬ ∃ a : Allocation [], a.name "x" = "u" ∧ a.name "x" = "v" := by
  rintro ⟨_, first, second⟩
  exact (by decide : "u" ≠ "v") (first.symm.trans second)

theorem independent_merge_is_not_a_batch :
    ¬ ∃ a : Allocation [], a.name "x" = "u" ∧ a.name "y" = "u" := by
  rintro ⟨a, first, second⟩
  exact (by decide : "x" ≠ "y") (a.injective (first.trans second.symm))

end Examples

end Mettapedia.Languages.MeTTa.HE.EquationBatchAllocation
