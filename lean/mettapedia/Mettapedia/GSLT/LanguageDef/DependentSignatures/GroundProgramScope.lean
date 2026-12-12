module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram
public import Mathlib.Data.Set.Finite.Basic

/-! # Scope of a finite ground compilation

A finite pool validates only finitely many distinct source states. This
bounds fixed literal rules independently of path length, the target builtin
environment or the cost of validating the certificates.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram

open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

variable {State Cert : Type} [DecidableEq State]

def sources (check : Cert → Option (State × State)) (pool : List Cert) : Finset State :=
  ((pool.filterMap check).map Prod.fst).toFinset

theorem no_move_outside (E : Encoding State) (check : Cert → Option (State × State)) (pool : List Cert)
    (x : State) (outside : x ∉ sources check pool) (B : Executable.Builtins) :
    Executable.successors B (emit E check pool) (E.store x) = [] := by
  rw [same_successors, List.eq_nil_iff_forall_not_mem]
  rintro out mem
  obtain ⟨y,edge,_⟩ := List.mem_map.mp mem
  obtain ⟨c,listed,validated⟩ := (Hosting.mem_frontier _ _ _ _).mp edge
  apply outside
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨(x,y),List.mem_filterMap.mpr ⟨c,listed,validated⟩,rfl⟩

/-- A fixed finite set of ground rows misses a first move on some input
of every injectively indexed infinite family. -/
theorem misses_input (E : Encoding State) (check : Cert → Option (State × State)) (pool : List Cert)
    (input : Nat → State) (distinct : Function.Injective input) :
    ∃ n, ∀ B : Executable.Builtins, Executable.successors B (emit E check pool) (E.store (input n)) = [] := by
  classical
  have absent : ∃ n, input n ∉ sources check pool := by
    by_contra! all
    apply Set.infinite_range_of_injective distinct
    exact (sources check pool).finite_toSet.subset (Set.range_subset_iff.mpr all)
  obtain ⟨n,miss⟩ := absent
  exact ⟨n,no_move_outside E check pool _ miss⟩

end Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram
