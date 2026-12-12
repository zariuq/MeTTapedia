module

public import Mettapedia.GSLT.Control.FilteredEvaluationSearch
public import Mettapedia.GSLT.Core.OperationalPathColimits

/-! # Searching filtered diagrams that carry steps to paths

A common-stage probe can search for entire local paths. Passing each
theory to its path closure allows the same fair search to serve diagrams
whose arrows preserve reachability. Each positive observation has two
explicit routes to the witnessing stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.FilteredPathSearch

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open scoped _root_.CategoryTheory
open FilteredEvaluationSearch (Probe Cofinal probeSearch)

universe u

theorem cofinal_search {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (diagram : J ⥤ PathTheory.{u}) {i j : J}
    (probes : Nat → Option (Probe i j)) (covers : Cofinal probes)
    (test : ∀ k, (diagram.obj k).theory.Term → (diagram.obj k).theory.Term → Nat → Bool)
    (exactAt : ∀ k a b, (diagram.obj k).theory.closure.Step a b ↔ ∃ n, test k a b n = true)
    (x : (diagram.obj i).theory.Term) (y : (diagram.obj j).theory.Term) :
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i x)
        (inject (diagram ⋙ PathTheory.closure) j y) ↔
      ∃ n, ∀ b ≥ n, probeSearch (diagram ⋙ PathTheory.closure) probes test x y b = true :=
  (path_reduction_iff_multiStep diagram).trans
    (FilteredEvaluationSearch.cofinal_search (diagram ⋙ PathTheory.closure) probes covers test
      (fun k a b => (closure_path_iff (diagram.obj k).theory).trans (exactAt k a b)) x y)

/-- A prefix of the diagonal schedule visits each probe and work level whose
sum lies within that prefix. -/
def DiagonalHit {J : Type u} [SmallCategory J] (diagram : J ⥤ PathTheory.{u}) {i j : J}
    (probes : Nat → Option (Probe i j))
    (test : ∀ k, (diagram.obj k).theory.Term → (diagram.obj k).theory.Term → Nat → Bool)
    (x : (diagram.obj i).theory.Term) (y : (diagram.obj j).theory.Term) (through : Nat) : Prop :=
  ∃ index p level, probes index = some p ∧ index + level ≤ through ∧
    test p.stage ((diagram.map p.first).mapTerm x) ((diagram.map p.second).mapTerm y) level = true

/-- Diagonal prefixes and the rectangular probe bound find the same positive paths. -/
theorem cofinal_diagonal_search {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (diagram : J ⥤ PathTheory.{u}) {i j : J}
    (probes : Nat → Option (Probe i j)) (covers : Cofinal probes)
    (test : ∀ k, (diagram.obj k).theory.Term → (diagram.obj k).theory.Term → Nat → Bool)
    (exactAt : ∀ k a b, (diagram.obj k).theory.closure.Step a b ↔ ∃ n, test k a b n = true)
    (x : (diagram.obj i).theory.Term) (y : (diagram.obj j).theory.Term) :
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i x)
        (inject (diagram ⋙ PathTheory.closure) j y) ↔
      ∃ n, ∀ b ≥ n, DiagonalHit diagram probes test x y b := by
  rw [cofinal_search diagram probes covers test exactAt]
  constructor
  · rintro ⟨n, hit⟩
    obtain ⟨index, _, selected⟩ := List.any_eq_true.mp (hit n le_rfl)
    cases chosen : probes index with
    | none => simp [chosen] at selected
    | some p =>
      rw [chosen] at selected
      obtain ⟨level, _, success⟩ := List.any_eq_true.mp selected
      exact ⟨index + level, fun _ within => ⟨index, p, level, chosen, within, success⟩⟩
  · rintro ⟨n, hit⟩
    refine ⟨n, fun b within => ?_⟩
    obtain ⟨index, p, level, chosen, visited, success⟩ := hit b within
    refine List.any_eq_true.mpr ⟨index, List.mem_range.mpr (by omega), ?_⟩
    rw [chosen]
    exact List.any_eq_true.mpr ⟨level, List.mem_range.mpr (by omega), success⟩

#print axioms cofinal_search
#print axioms cofinal_diagonal_search

end Mettapedia.GSLT.Control.FilteredPathSearch
