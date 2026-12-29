module

public import Mettapedia.GSLT.Core.InevitableRanks
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Substitution

/-!
# Progress on all maximal paths as a generated native type

The observation may be any formula and may refer to a surrounding
fixed-point environment. Quantification over moves uses the selected
label. A state whose only moves have other labels is a dead end for
this observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.GSLT.InevitableObservation
open _root_.Relation

variable {X Y : Type*} {n : ℕ}

/-- Every maximal path of the selected steps reaches the goal. The
diamond excludes getting stuck outside it. -/
def Formula.inevitable (label : StepLabel) (goal : Formula n) : Formula n :=
  .mu (.or (goal.rename Fin.succ)
    (.and (.possibly label .top) (.necessarily label (.var 0))))

namespace NativeStructure

variable (S : NativeStructure X) (env : Env X n) (label : StepLabel) (goal : Formula n)

theorem sat_inevitable (s : X) :
    S.sat env (.inevitable label goal) s ↔
      Inevitable (fun u v => S.step u label v) (S.sat env goal) s := by
  have weaken (A : Set X) (u : X) :
      S.sat (env.extend A) (goal.rename Fin.succ) u ↔ S.sat env goal u :=
    S.sat_rename Fin.succ goal (env.extend A) u
  constructor
  · intro win
    let W := {u | Inevitable (fun x y => S.step x label y) (S.sat env goal) u}
    refine win W fun u h => ?_
    rcases h with hit | ⟨⟨v,e,_⟩,all⟩
    · exact Inevitable.hit ((weaken W u).mp hit)
    · exact Inevitable.progress ⟨v,e⟩ all
  · intro win A closed
    induction win with
    | @hit u ok => exact closed u (.inl ((weaken A u).mpr ok))
    | @progress u enabled _ ih =>
      obtain ⟨v,e⟩ := enabled
      exact closed u (.inr ⟨⟨v,e,True.intro⟩,ih⟩)

/-- The dual witnesses a finite failed path or an infinite avoiding
stream. This equivalence has no finiteness hypothesis. -/
theorem sat_avoiding (s : X) :
    S.sat env.complement (Formula.inevitable label goal).dual s ↔
      (∃ run : ℕ → X, run 0 = s ∧
        ∀ i, ¬S.sat env goal (run i) ∧ S.step (run i) label (run (i+1))) ∨
      ∃ u, ReflTransGen (before (fun x y => S.step x label y) (S.sat env goal)) s u ∧
        ¬S.sat env goal u ∧ ¬∃ v, S.step u label v := by
  rw [S.sat_dual, S.sat_inevitable, maximal_runs_iff, not_and_or, not_not, not_not]
  rfl

theorem sat_inevitable_of_rank {s : X}
    (r : Ranking (fun u v => S.step u label v) (S.sat env goal)) (inside : s ∈ r.region) :
    S.sat env (.inevitable label goal) s :=
  (S.sat_inevitable env label goal s).mpr (r.within inside le_rfl).inevitable

theorem sat_inevitable_iff_ranked (s : X)
    (finite : ∀ u, ReflTransGen (before (fun x y => S.step x label y) (S.sat env goal)) s u →
      ¬S.sat env goal u → {v | S.step u label v}.Finite) :
    S.sat env (.inevitable label goal) s ↔
      ∃ r : Ranking (fun u v => S.step u label v) (S.sat env goal), s ∈ r.region := by
  rw [S.sat_inevitable]
  exact inevitable_iff_ranked finite

/-- A directed compiler simulation can change the goal formula, its
environment, the label and the state space. Its silent work decreases
in the declared well-founded relation. -/
theorem transfer_inevitable {m : ℕ} (T : NativeStructure Y) (target : Env Y m)
    (observe : StepLabel) (done : Formula m) {rel : X → Y → Prop} {drops : Y → Y → Prop}
    (refines : ProgressRefinement (fun x y => S.step x label y) (S.sat env goal)
      (fun x y => T.step x observe y) (T.sat target done) rel drops)
    {s : X} {u : Y} (rep : rel s u) (win : S.sat env (.inevitable label goal) s) :
    T.sat target (.inevitable observe done) u :=
  (T.sat_inevitable target observe done u).mpr
    (refines.transfer ((S.sat_inevitable env label goal s).mp win) rep)

end NativeStructure
end Mettapedia.OSLF.NativeTypes.GeneratedLogic
