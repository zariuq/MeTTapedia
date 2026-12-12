module

public import Mettapedia.GSLT.Core.StopAtObservation
public import Mathlib.Order.WellFounded

/-! # Inevitable success on every maximal execution

A run that stops before success in a deadlock and an infinite run avoiding
success are the two counterexamples. The branching judgment below quantifies
over all enabled moves. Fairness restrictions would change this quantifier.
-/


@[expose] public section

namespace Mettapedia.GSLT.InevitableObservation

variable {X : Type*} {step : X → X → Prop} {goal : X → Prop}

/-- Unrestricted must-reachability, with success at time zero allowed. -/
inductive Inevitable (step : X → X → Prop) (goal : X → Prop) : X → Prop where
  | hit {x} : goal x → Inevitable step goal x
  | progress {x} : (∃ y, step x y) → (∀ y, step x y → Inevitable step goal y) →
      Inevitable step goal x

def before (step : X → X → Prop) (goal : X → Prop) (x y : X) := ¬goal x ∧ step x y

theorem next {s t : X} (must : Inevitable step goal s) (move : before step goal s t) :
    Inevitable step goal t := by
  cases must with
  | hit satisfied => exact (move.1 satisfied).elim
  | progress _ all => exact all _ move.2

/-- Cut and source satisfy exactly the same must-reach query. -/
theorem cut_iff (s : X) :
    Inevitable (before step goal) goal s ↔ Inevitable step goal s := by
  constructor
  · intro h
    induction h with
    | hit ok => exact .hit ok
    | @progress x enabled _ ih =>
      obtain ⟨y, unseen, stepY⟩ := enabled
      exact .progress ⟨y,stepY⟩ fun z e => ih _ ⟨unseen,e⟩
  · intro h
    induction h with
    | hit ok => exact .hit ok
    | @progress x enabled _ ih =>
      by_cases done : goal x
      · exact .hit done
      · obtain ⟨y,e⟩ := enabled
        exact .progress ⟨y,done,e⟩ fun z move => ih z move.2

theorem characterization (s : X) :
    Inevitable step goal s ↔
      Acc (fun y x => before step goal x y) s ∧
      ∀ z, Relation.ReflTransGen (before step goal) s z → ¬goal z → ∃ t, step z t := by
  constructor
  · intro must
    constructor
    · induction must with
      | hit ok => exact .intro _ fun _ move => (move.1 ok).elim
      | progress _ _ ih => exact .intro _ fun y move => ih y move.2
    · intro z path missing
      have atZ : Inevitable step goal z := by
        clear missing
        induction path with
        | refl => exact must
        | tail _ move ih => exact next ih move
      cases atZ with
      | hit ok => exact (missing ok).elim
      | progress enabled _ => exact enabled
  · rintro ⟨terminates, enabled⟩
    induction terminates with
    | intro x _ ih =>
      by_cases hit : goal x
      · exact .hit hit
      · refine .progress (enabled x .refl hit) fun y move => ih y ⟨hit,move⟩ ?_
        exact fun z suffix => enabled z ((Relation.ReflTransGen.single ⟨hit,move⟩).trans suffix)

/-- Explicit maximal-run reading, including the finite deadlock case. -/
theorem maximal_runs_iff (s : X) :
    Inevitable step goal s ↔
      (¬ ∃ stream : Nat → X, stream 0 = s ∧ ∀ n, before step goal (stream n) (stream (n+1))) ∧
      (¬ ∃ z, Relation.ReflTransGen (before step goal) s z ∧ ¬goal z ∧ ¬∃ t, step z t) := by
  classical
  rw [characterization]
  constructor
  · rintro ⟨accessible, progress⟩
    exact ⟨fun chain => (not_acc_iff_exists_descending_chain.mpr chain) accessible,
      fun ⟨z, path, miss, stuck⟩ => stuck (progress z path miss)⟩
  · rintro ⟨chain, deadlock⟩
    exact ⟨Classical.byContradiction fun inaccessible => chain (not_acc_iff_exists_descending_chain.mp inaccessible),
      fun z path miss => Classical.byContradiction fun stuck => deadlock ⟨z,path,miss,stuck⟩⟩

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis in
theorem stopped_iff {S : GSLT} (g : EquationPredicate S) (s : S.Term) :
    Inevitable (StopAtObservation.stopped g).Step g.val s ↔ Inevitable S.Step g.val s :=
  cut_iff s

/-- One branch succeeds immediately, while taking the self-loop forever
is a possible maximal run. -/
example : let move := fun x _ : Bool => x = false
    Relation.ReflTransGen move false true ∧ ¬Inevitable move (fun x => x = true) false := by
  dsimp only
  refine ⟨Relation.ReflTransGen.single rfl, fun h => ((maximal_runs_iff _).mp h).1 ?_⟩
  exact ⟨fun _ => false, rfl, fun _ => ⟨Bool.false_ne_true,rfl⟩⟩

/-- With no enabled move, the all-successor condition alone is vacuous. -/
example : ¬ Inevitable (fun _ _ : Unit => False) (fun _ => False) () := by
  intro h
  exact ((maximal_runs_iff _).mp h).2 ⟨(), .refl, id, fun ⟨_, impossible⟩ => impossible⟩

end Mettapedia.GSLT.InevitableObservation
