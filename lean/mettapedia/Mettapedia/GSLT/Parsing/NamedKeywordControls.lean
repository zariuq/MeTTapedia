module

public import Mettapedia.GSLT.Parsing.NamedKeywordScope

/-!
# Shared operands and a keyword local to a call

Two paths meet at a terminal with two spellings. One of the paths
also returns to the root. The host already knows the shorter spelling.
A separate terminal is present in the grammar but unreachable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.NamedKeywords.Controls

open Mettapedia.Machines.DependencyWalk
open Mettapedia.Machines.ReadOnlyQuery
open Scope TrieLiteralSelection

def grammar : NamedKeywords.Table Nat (Word Nat)
  | 0 => .follow [1,2,1]
  | 1 => .follow [0,3]
  | 2 => .follow [3]
  | 3 => .reserve [[1],[1,2],[1,2]]
  | _ => .reserve [[9]]

def domain : Finset Nat := {0,1,2,3,4}

def initial : List (Word Nat) := [[1]]
def inner : List (Word Nat) := [[1,2], [1], [1,2]]

theorem diamond :
    (run grammar (collect initial.toFinset domain [0])).answer = some inner.toFinset ∧
    (run grammar (collect initial.toFinset domain [0])).reads.map Prod.fst = [0,1,2,3] := by
  decide +kernel

theorem interrupted :
    (run grammar (Queue.scan children domain #[0] 0 3)).answer = none ∧
    (run grammar (Queue.scan children domain #[0] 0 3)).reads.map Prod.fst = [0,1,2] := by
  decide +kernel

theorem bound {p : Request Nat (Word Nat)} (correct : Exact initial.toFinset domain [0] p) :
    4 ≤ (run grammar p).reads.length := by
  have fresh : ¬ Visible initial.toFinset domain [0] grammar [9] := by
    obtain ⟨_, heard, mem⟩ := collect_exact initial.toFinset domain [0] grammar
    rw [diamond.1] at heard
    cases heard
    exact fun h => (by decide : [9] ∉ inner.toFinset) ((mem _).mpr h)
  have size := minimum correct fresh
  rw [← List.length_map (f := Prod.fst), diamond.2] at size
  exact size

theorem one_insertion : missing initial inner = [[1,2]] := by decide

theorem changed :
    prefixQuery (build (entries (missing initial inner) ++ entries initial)) [1,2,3] ≠
      prefixQuery (build (entries initial)) [1,2,3] := by
  rw [Ne, reuse_iff, one_insertion]
  exact fun h => h [1,2] List.mem_cons_self ⟨[3], rfl⟩

theorem unchanged :
    prefixQuery (build (entries (missing initial inner) ++ entries initial)) [1,3] =
      prefixQuery (build (entries initial)) [1,3] := by
  rw [reuse_iff, one_insertion]
  simp

/-- Removing every locally mentioned word would also remove the caller's keyword. -/
theorem remove_all_loses_parent :
    (initial ++ inner).toFinset \ inner.toFinset ≠ initial.toFinset := by decide

/-- With no fresh keyword the caller can know the entire answer without
reading any grammar row. -/
theorem saturated :
    Exact {(0 : Fin 1)} {0} [(0 : Nat)] (.pure (some {0})) ∧
    (run (fun _ : Nat => Row.reserve ([] : List (Fin 1)))
      (collect {0} {0} [0])).reads.length = 1 := by
  constructor
  · intro g
    refine ⟨{0}, rfl, fun tk => ?_⟩
    have eq : tk = 0 := Subsingleton.elim _ _
    subst tk
    simp [Visible]
  · decide +kernel

end Mettapedia.GSLT.Parsing.NamedKeywords.Controls
