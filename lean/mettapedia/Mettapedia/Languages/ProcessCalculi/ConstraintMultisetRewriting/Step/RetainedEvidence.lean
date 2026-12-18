module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Interface
public import Mettapedia.GSLT.Dynamics.SupportCounts

/-!
# Continuous availability of occurrence evidence along a Transform run

A retained derivation cites the positive occurrences it needs. Remaining
present at *every* cut is stronger than being present again at the end.
The on-line interpreter drops spent witnesses as each firing commits.
Its observation agrees in both directions with the cut semantics, without
a global prohibition on recycling names.

Continuity discharges only the occurrence component of replay. A value
read through an occurrence can also depend on current substitution,
guards, demand, or authority. Those checks must not be erased here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Step.Run

open Mettapedia.GSLT.Dynamics.SupportProfiles
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (mem_fire)

universe uO uT uH uOcc uS uF

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {State : Type uS}
  {Firing : State → Type uF} {P : Step X O State Firing}

def continuous (need : Finset O) : {s : State} → P.Run s → Prop
  | s, .nil _ => need ⊆ P.present s
  | s, .cons _ _ later => need ⊆ P.present s ∧ continuous need later

def spent : {s : State} → P.Run s → Finset O
  | _, .nil _ => ∅
  | _, .cons f _ later => (P.selection f).taken.toFinset ∪ spent later

theorem survives_step {s : State} {f : Firing s} (ok : P.Admits f)
    {need : Finset O} (start : need ⊆ P.present s) :
    need ⊆ P.present (P.result f ok) ↔ Disjoint need (P.selection f).taken.toFinset := by
  rw [P.present_result, Finset.disjoint_left]
  constructor
  · intro after o h took
    rcases mem_fire.mp (after h) with live | fresh
    · exact live.2 took
    · exact Finset.disjoint_left.mp (P.prepares ok).2.1.fresh fresh (start h)
  · intro free o h
    exact mem_fire.mpr (.inl ⟨start h, free h⟩)

theorem continuous_iff {s : State} (r : P.Run s) (need : Finset O) :
    continuous need r ↔ need ⊆ P.present s ∧ Disjoint need r.spent := by
  induction r with
  | nil => simp [continuous, spent]
  | cons f ok later ih =>
    rw [continuous, ih, spent, Finset.disjoint_union_right]
    exact and_congr_right fun start => and_congr_left' (survives_step ok start)

theorem spent_append {s : State} (r : P.Run s) (t : P.Run r.last) :
    (r.append t).spent = r.spent ∪ t.spent := by
  induction r with
  | nil => exact (Finset.empty_union _).symm
  | cons f ok later ih =>
    exact (congrArg (fun a => (P.selection f).taken.toFinset ∪ a) (ih t)).trans
      (Finset.union_assoc _ _ _).symm

variable {D : Type*} (uses : D → Finset O)

def replay : {s : State} → P.Run s → List D → List D
  | _, .nil _, ds => ds
  | _, .cons f _ later, ds => replay later (retain uses (P.selection f).taken.toFinset ds)

theorem replay_spent {s : State} (r : P.Run s) (ds : List D) :
    replay uses r ds = retain uses r.spent ds := by
  induction r generalizing ds with
  | nil => simp [replay, spent]
  | cons f ok later ih => rw [replay, ih, sequential, spent]

theorem replay_append {s : State} (r : P.Run s) (t : P.Run r.last) (ds : List D) :
    replay uses (r.append t) ds = replay uses t (replay uses r ds) := by
  simp only [replay_spent, sequential, spent_append]

theorem replay_iff {s : State} (r : P.Run s) {ds : List D}
    (initial : ∀ d ∈ ds, uses d ⊆ P.present s) (d : D) :
    d ∈ replay uses r ds ↔ d ∈ ds ∧ continuous (uses d) r := by
  rw [replay_spent, mem_retain, continuous_iff]
  exact and_congr_right fun h => (and_iff_right (initial d h)).symm

theorem replay_basis {s : State} (r : P.Run s) (ds : List D) :
    basis uses (replay uses r ds) = (basis uses ds).filter (Disjoint · r.spent) := by
  rw [replay_spent, basis_update]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Step.Run
