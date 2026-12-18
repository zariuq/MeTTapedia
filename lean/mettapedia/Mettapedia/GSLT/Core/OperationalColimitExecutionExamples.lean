module

public import Mettapedia.GSLT.Core.ModalPredicateLimit

/-!
# Inevitable at every stage, avoidable in the limit

From a positive counter there is always a move to zero. At stage k a
counter up to k may also increment. Any one stage permits finitely many
increments from a fixed input, so every maximal execution there reaches
zero. Across the stages there is an infinite sequence of increments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalColimits.Counter

open _root_.CategoryTheory
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.InevitableObservation

def step (k x y : ℕ) := 0 < x ∧ (y = 0 ∨ (x ≤ k ∧ y = x + 1))

def system : ℕ ⥤ OperationalTheory where
  obj n := ⟨equalityGSLT ℕ (step n)⟩
  map f :=
    { mapTerm := id
      mapEquiv := fun h => h
      mapStep := by
        rintro x y ⟨pos,zero|⟨small,succ⟩⟩
        · exact ⟨pos,.inl zero⟩
        · exact ⟨pos,.inr ⟨small.trans (leOfHom f),succ⟩⟩ }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

def count : Term system → ℕ :=
  Quot.lift (fun t : StageTerm system => t.2) (by rintro _ _ ⟨_,_⟩; rfl)

def zero : EquationPredicate (theory system) where
  val x := count x = 0
  property := by
    intro x y h
    change Equivalent system x y at h
    induction h with
    | rel _ _ p =>
      cases p with
      | stage i eq => exact iff_of_eq (congrArg (fun n : ℕ => n = 0) eq)
    | refl => exact Iff.rfl
    | symm _ _ _ a => exact a.symm
    | trans _ _ _ _ _ a b => exact a.trans b

theorem finite_stage (k x : ℕ) :
    mustReach (restricted system zero k) x := by
  change Inevitable (step k) (fun n => n = 0) x
  suffices ∀ d a, k+1 ≤ a+d → Inevitable (step k) (fun n => n = 0) a by
    exact this (k+1) x (by omega)
  intro d
  induction d with
  | zero =>
    intro a le
    refine .progress ⟨0,by unfold step; omega⟩ ?_
    rintro y ⟨_,eq|⟨bad,_⟩⟩
    · exact .hit eq
    · omega
  | succ d ih =>
    intro a le
    by_cases done : a = 0
    · exact .hit done
    refine .progress ⟨0,by unfold step; omega⟩ ?_
    rintro y ⟨_,eq|⟨_,rfl⟩⟩
    · exact .hit eq
    · exact ih _ (by omega)

def counter (n : ℕ) := inject system n (n + 1)

theorem one_more (n : ℕ) : (theory system).Step (counter n) (counter (n+1)) := by
  have localStep : step (n+1) (n+1) (n+2) := ⟨Nat.succ_pos n,.inr ⟨le_rfl,rfl⟩⟩
  refine advance_step system (x := ⟨n,(n+1 : ℕ)⟩) (y := ⟨n+1,(n+2 : ℕ)⟩)
    ⟨homOfLE (Nat.le_succ n),?_⟩
  exact localStep

theorem always_possible (n : ℕ) : semanticDiamond (theory system) zero (counter n) :=
  (gsltDiamond_spec _ _ _).mpr ⟨inject system n (0 : ℕ),
    (inclusion system n).mapStep ⟨Nat.succ_pos n,.inl rfl⟩,rfl⟩

theorem avoidable : ¬ mustReach zero (counter 0) := by
  intro eventually
  apply (maximal_runs_iff _ |>.mp eventually).1
  exact ⟨counter,rfl,fun n => ⟨Nat.succ_ne_zero n,one_more n⟩⟩

theorem no_stage_decides :
    (∀ k, mustReach (restricted system zero k) (1 : ℕ)) ∧
    (∀ k, inject system k (1 : ℕ) = counter 0) ∧ ¬ mustReach zero (counter 0) :=
  ⟨fun k => finite_stage k 1,fun k =>
    (inject_along system (homOfLE (Nat.zero_le k)) (1 : ℕ)).symm,avoidable⟩

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.OSLF.NativeTypes.Semantics.ModalFormula

/-- The state 1 has a representative at every stage. None of those
systems has an infinite execution from it. In the colimit the counter
can keep incrementing and visit positive states forever. -/
theorem recurrence_only_in_colimit :
    (∀ k, ¬ satisfies (transitionSystem (gsltSpan (system.obj k).theory))
      (fun _ => Set.univ) (Formula.buchi .future) (1 : ℕ)) ∧
    satisfies (transitionSystem (gsltSpan (theory system)))
      (fun _ => {x | 0 < count x}) (Formula.buchi .future) (counter 0) := by
  constructor
  · intro k holds
    obtain ⟨run, start, edges, _⟩ := (satisfies_buchi_iff_path _ _ _ _).mp holds
    have steps (i : ℕ) : step k (run i) (run (i+1)) :=
      (gsltSpan_edge_iff_step (system.obj k).theory _ _).mp (edges i)
    apply ((maximal_runs_iff _).mp (finite_stage k 1)).1
    exact ⟨run, start, fun i => ⟨Nat.ne_of_gt (steps i).1, steps i⟩⟩
  · apply (satisfies_buchi_iff_path _ _ _ _).mpr
    exact ⟨counter, rfl, fun i => (gsltSpan_edge_iff_step _ _ _).mpr (one_more i),
      fun n => ⟨n, le_rfl, Nat.succ_pos n⟩⟩

/-- Allowing empty paths as actions makes even the stopped stage
appear recurrent. A nonempty grouping cannot do that. -/
theorem empty_paths_change_recurrence (k : ℕ) :
    satisfies (transitionSystem (gsltSpan (system.obj k).theory.closure))
        (fun _ => Set.univ) (Formula.buchi .future) (1 : ℕ) ∧
    ¬ satisfies (transitionSystem (gsltSpan (NonemptyPaths.positive (system.obj k).theory)))
        (fun _ => Set.univ) (Formula.buchi .future) (1 : ℕ) := by
  constructor
  · apply (satisfies_buchi_iff_path _ _ _ _).mpr
    exact ⟨fun _ => (1 : ℕ), rfl, fun _ =>
      (gsltSpan_edge_iff_step (system.obj k).theory.closure _ _).mpr
        ((system.obj k).theory.closure_step_refl (1 : ℕ)),
      fun i => ⟨i, le_rfl, Set.mem_univ _⟩⟩
  · intro yes
    exact recurrence_only_in_colimit.1 k
      ((NonemptyPaths.recurrence_iff (system.obj k).theory Set.univ (1 : ℕ)).mp yes)

#print axioms empty_paths_change_recurrence
#print axioms recurrence_only_in_colimit
#print axioms always_possible
#print axioms no_stage_decides

end Mettapedia.GSLT.IndexedOperational.OperationalColimits.Counter
