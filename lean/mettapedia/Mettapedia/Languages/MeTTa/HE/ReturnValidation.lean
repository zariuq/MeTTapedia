module

public import Mettapedia.Languages.MeTTa.HE.ReturnTrials
public import Mettapedia.Machines.InspectionBound

/-!
# Reusing a return analysis across trials

The keys consulted by the body can depend on previous answers.
Unconsulted assumptions may change. The earlier conclusion must still
fit the new trial. Both checks are per invocation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns.Layer

open EvaluatedValues (MAtom)
open Mettapedia.Machines.ReadOnlyQuery (Program)
open Mettapedia.Machines.VariableCells (addresses answer_congr)

variable {I : Type} {d : GroundedDispatch}

theorem retry {program : I → Layer I d} {first later : I → Info}
    (query : I → Program I Info Info)
    (reads : ∀ i g, Mettapedia.Machines.VariableCells.answer g (query i) =
      (program i).read g)
    (unchanged : ∀ i, ∀ j ∈ addresses first (query i), first j = later j)
    (passes : ∀ i, subset ((program i).read first) (later i)) :
    Valid program later ∧ ∀ i, (program i).read later = (program i).read first := by
  have same (i : I) := answer_congr (query i) (unchanged i)
  simp only [reads] at same
  refine ⟨fun i => ?_,fun i => (same i).symm⟩
  rw [← same]
  exact subset_safe _ _ (passes i)

theorem retry_result {program : I → Layer I d} {first later : I → Info}
    (query : I → Program I Info Info)
    (reads : ∀ i g, Mettapedia.Machines.VariableCells.answer g (query i) =
      (program i).read g)
    (unchanged : ∀ i, ∀ j ∈ addresses first (query i), first j = later j)
    (passes : ∀ i, subset ((program i).read first) (later i))
    (i : I) (n : ℕ) {compat : Bool} {post : Post}
    (ok : deliver compat ((program i).read first) = some post) :
    (run program produce n i).map (List.map post.apply) = run program reference n i := by
  obtain ⟨good,same⟩ := retry query reads unchanged passes
  apply validated good
  rw [same]; exact ok

namespace Controls

/-- The first answer is already marked. On each recursive return
one more occurrence of the same tuple is produced, this time bare. -/
def first : Layer Nat GroundedDispatch.standard :=
  answer (.exact (LiteralList.standard [.int 7]))

def again : Layer Nat GroundedDispatch.standard :=
  answer (.completed (.fresh (cs := [.grounded (.int 7)]) (by
    simp only [List.mem_singleton]
    rintro x rfl
    exact .grounded _)))

def alternatives : Nat → Layer Nat GroundedDispatch.standard
  | 0 => first
  | n+1 => choice (.ask n) again

theorem trial : Valid alternatives (fun _ => Info.marked .completed) := by
  intro i
  cases i with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ n => exact sup_le le_rfl le_rfl

theorem repeated (n fuel : ℕ) (enough : n < fuel) :
    run alternatives reference fuel n =
      some (List.replicate (n+1) (packet true [.int 7])) := by
  induction n generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      change concatenate (run alternatives reference k n)
        (some [packet true [.int 7]]) = _
      rw [ih k (by omega)]
      simp only [concatenate,Option.bind_some,Option.map_some,Option.some.injEq]
      exact (List.replicate_add _ 1 _).symm

theorem repeated_published (n fuel : ℕ) (enough : n+1 < fuel) :
    (run alternatives produce fuel (n+1)).map (List.map Post.complete.apply) =
      some (List.replicate (n+2) (packet true [.int 7])) := by
  rw [validated trial fuel (n+1) (compat := false) (post := .complete) rfl]
  exact repeated _ _ enough

/-- Erasing a consulted dependency would let the unfinished root
flow through the earlier keep decision. -/
theorem consulted :
    let via := ask (d := GroundedDispatch.standard) (0 : Nat)
    deliver false (via.read fun _ => Info.marked .exact) = some .keep ∧
    deliver false (via.read fun _ => Info.marked .completed) = some .complete ∧
    (again.produce fun _ => none).map (List.map Post.keep.apply) ≠
      again.reference (fun _ => none) := by
  refine ⟨rfl,rfl,?_⟩
  change some [MAtom.expr false [.grounded (.int 7)]] ≠
    some [MAtom.expr true [.grounded (.int 7)]]
  simp

theorem interrupted :
    run alternatives produce 2 2 = none ∧
    run (fun _ : Nat => empty (d := GroundedDispatch.standard)) produce 2 2 = some [] := by
  exact ⟨rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.HE.Returns.Layer
