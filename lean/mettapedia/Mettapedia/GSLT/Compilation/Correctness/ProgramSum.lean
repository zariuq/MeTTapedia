module

public import Mettapedia.GSLT.Compilation.Correctness.RuleSearch

/-!
# Calls belonging to several programs

A single batch can ask a judgment, a path and a proper step. Each
summand has its own program. An entry can call only the summand it
belongs to. In particular opening positions to observe a reduction
does not open them in the premises of a judgment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleSearch

variable {I : Type} {C : I → Type} (P : ∀ i, Program (C i))

namespace Components

def next (q : Σ i, C i) (n : Nat) : Option (List (Σ i, C i)) :=
  ((P q.1).attempt q.2 n).map (List.map (Sigma.mk q.1))

def rule : Rule (Σ i, C i) where
  Vars := Nat
  values := some
  complete n := ⟨n,rfl⟩
  read := next P

def program := Program.ofList [rule P]

instance : Finite (program P).Site := inferInstanceAs (Finite (Program.ofList _).Site)

theorem fires {i : I} (x : C i) (ys : List (Σ j, C j)) :
    (program P).system.rule ⟨i,x⟩ ys ↔
      ∃ ps, (P i).system.rule x ps ∧ ps.map (Sigma.mk i) = ys := by
  rw [program,Program.ofList_rule]
  simp only [List.mem_singleton,exists_eq_left]
  constructor
  · rintro ⟨n,ok⟩
    obtain ⟨ps,attempted,same⟩ := Option.map_eq_some_iff.mp
      (show next P ⟨i,x⟩ n = some ys from ok)
    exact ⟨ps,((P i).attempt_iff ..).mp ⟨n,attempted⟩,same⟩
  · rintro ⟨ps,step,rfl⟩
    obtain ⟨n,attempted⟩ := ((P i).attempt_iff ..).mpr step
    exact ⟨n,Option.map_eq_some_iff.mpr ⟨ps,attempted,rfl⟩⟩

private theorem project {q : Σ i, C i} (seen : (program P).system.Holds q) :
    (P q.1).system.Holds q.2 := by
  change (program P).system.Judgment at q
  induction seen with
  | hyp h => exact h.elim
  | @infer q ps use _ ih =>
    obtain ⟨i,x⟩ := (q : Σ i, C i)
    obtain ⟨qs,enabled,rfl⟩ := (fires P x ps).mp use
    exact .infer enabled fun z hz => ih _ (List.mem_map_of_mem hz)

theorem holds {i : I} (x : C i) :
    (program P).system.Holds ⟨i,x⟩ ↔ (P i).system.Holds x := by
  refine ⟨project P,fun seen => ?_⟩
  change (P i).system.Judgment at x
  induction seen with
  | hyp h => exact h.elim
  | @infer x ps use _ ih =>
    refine .infer ((fires P (i := i) x _).mpr ⟨ps,use,rfl⟩) ?_
    intro z hz
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hz
    exact ih _ mem

theorem search {i : I} (x : C i) :
    (∃ n, (program P).search ⟨i,x⟩ n) ↔ ∃ n, (P i).search x n :=
  ((program P).search_iff _).trans ((holds P x).trans ((P i).search_iff x).symm)

#print axioms search

end Components

end Mettapedia.GSLT.Compilation.Correctness.RuleSearch
