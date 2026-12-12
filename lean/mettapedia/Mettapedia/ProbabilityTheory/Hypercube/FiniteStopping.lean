module

public import Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal

/-! # First passage under finite stochastic kernels and model uncertainty

The schedule fixes the kernel for each successive clock tick. A target is
observed at time zero and after each transition. Monitoring the whole
schedule and returning at the first hit give the same Boolean distribution.
With an unknown fixed kernel, the model index persists across every tick.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.FiniteStopping

open Mettapedia.InformationTheory
open FiniteCredal

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

/-- Stop sampling after the first successful observation. -/
noncomputable def seek (hit : X → Bool) : List (X → Prob X) → X → Prob Bool
  | [], x => Prob.dirac (hit x)
  | k :: ks, x => if hit x then Prob.dirac true else Prob.bind (k x) (seek hit ks)

/-- Execute every remaining transition, retaining a bit for prior success. -/
noncomputable def follow (hit : X → Bool) : List (X → Prob X) → Bool → X → Prob Bool
  | [], seen, x => Prob.dirac (seen || hit x)
  | k :: ks, seen, x => Prob.bind (k x) (follow hit ks (seen || hit x))

theorem follow_after_hit (hit : X → Bool) (ks : List (X → Prob X)) :
    follow hit ks true = fun _ => Prob.dirac true := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    funext x
    simp [follow, ih]

theorem first_passage_law (hit : X → Bool) (ks : List (X → Prob X)) :
    follow hit ks false = seek hit ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    funext x
    cases h : hit x <;> simp [follow, seek, h, ih, follow_after_hit]

/-- A common observation transports the entire first-passage query when
each pair of kernels has the same projected transition law. -/
theorem seek_coarsen [DecidableEq Y] (view : X → Y) (hit : Y → Bool)
    {ks : List (X → Prob X)} {ls : List (Y → Prob Y)}
    (laws : List.Forall₂ (fun k l => ∀ x, Prob.coarsen (k x) view = l (view x)) ks ls) :
    ∀ x, seek (hit ∘ view) ks x = seek hit ls (view x) := by
  induction laws with
  | nil => exact fun _ => rfl
  | @cons k l ks ls law _ ih =>
    intro x
    simp only [seek, Function.comp_apply]
    split
    · rfl
    · calc
        Prob.bind (k x) (seek (hit ∘ view) ks) = Prob.bind (k x) ((seek hit ls) ∘ view) :=
          congrArg (Prob.bind (k x)) (funext ih)
        _ = Prob.bind (Prob.coarsen (k x) view) (seek hit ls) := Prob.bind_of_coarsen _ _ _
        _ = _ := by rw [law]

section Models
variable [DecidableEq I] [DecidableEq X]

/-- Recording the chosen model in the state gives the same hitting law
as running that one model throughout. -/
theorem fixed_model (rows : I → X → Prob X) (hit : X → Bool) (n : Nat) (i : I) (x : X) :
    seek (hit ∘ Prod.snd) (List.replicate n (retainModel rows)) (i,x) =
      seek hit (List.replicate n (rows i)) x := by
  let tag : X → I × X := (i, ·)
  have same : List.Forall₂ (fun k l => ∀ z, Prob.coarsen (k z) tag = l (tag z))
      (List.replicate n (rows i)) (List.replicate n (retainModel rows)) := by
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      exact .cons (fun _ => rfl) ih
  exact (seek_coarsen tag (hit ∘ Prod.snd) same x).symm

/-- Each mixture of fixed models is represented by drawing the index once
and running the ordinary process on the tagged state. -/
theorem fixed_mixture (weights : Prob I) (rows : I → X → Prob X) (hit : X → Bool) (n : Nat) (x : X) :
    Prob.bind (Prob.coarsen weights (fun i => (i,x)))
      (seek (hit ∘ Prod.snd) (List.replicate n (retainModel rows))) =
    Prob.bind weights (fun i => seek hit (List.replicate n (rows i)) x) := by
  rw [← Prob.bind_of_coarsen]
  exact congrArg (Prob.bind weights) (funext fun i => fixed_model rows hit n i x)

end Models

/-- The extreme finite-horizon hit probabilities over all priors on these
fixed models are actually achieved by individual models. -/
theorem fixed_bounds [Nonempty I] (rows : I → X → Prob X) (hit : X → Bool) (n : Nat) (x : X) :
    let law := fun i => seek hit (List.replicate n (rows i)) x
    let probabilities := (fun w : Prob I => eventProbability (Prob.bind w law) {true}) '' Set.univ
    ∃ i j, IsLeast probabilities (eventProbability (law i) {true}) ∧
      IsGreatest probabilities (eventProbability (law j) {true}) := by
  let law := fun i => seek hit (List.replicate n (rows i)) x
  have same : (fun w : Prob I => eventProbability (Prob.bind w law) {true}) '' Set.univ =
      (fun p => eventProbability p {true}) '' generated law := by
    ext v
    constructor
    · rintro ⟨w, _, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, Set.mem_univ _, rfl⟩
  dsimp only
  rw [show (fun w : Prob I => eventProbability (Prob.bind w law) {true}) '' Set.univ = _ from same]
  exact bounds_attained law {true}

namespace Controls

def goal (x : Fin 3) := decide (x = 2)
def route (second : Bool) (x : Fin 3) : Prob (Fin 3) :=
  Prob.dirac (if second then (if x = 1 then 2 else x) else (if x = 0 then 1 else x))

theorem fixed_misses (i : Bool) : seek goal [route i, route i] 0 = Prob.dirac false := by
  cases i <;> simp [seek, goal, route]

theorem switching_hits : seek goal [route false, route true] 0 = Prob.dirac true := by
  simp [seek, goal, route]

/-- Every prior on fixed models gives probability zero; the switched
schedule reaches the goal with probability one. -/
theorem switching_changes_probability (w : Prob Bool) :
    (Prob.bind w (fun i => seek goal [route i, route i] 0)).1 true = 0 ∧
      (seek goal [route false, route true] 0).1 true = 1 := by
  simp [fixed_misses, switching_hits]

/-- At each unsuccessful tick this process has an equal chance to hit
the target or retry. The target itself is absorbing. -/
noncomputable def retry (done : Bool) : Prob Bool :=
  if done then Prob.dirac true else
    ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩

private theorem starts_done (n : Nat) :
    seek id (List.replicate n retry) true = Prob.dirac true := by
  cases n <;> simp [seek,List.replicate_succ]

theorem retry_miss (n : Nat) :
    (seek id (List.replicate n retry) false).1 false = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [seek]
  | succ n ih =>
    rw [List.replicate_succ,seek]
    simp [Prob.bind_apply,retry,starts_done,ih,pow_succ,mul_comm]

/-- The probability of a hit by the finite horizon tends to one, yet
an infinite execution that never hits uses a positive-probability edge
at every single tick. Universal and limiting probability queries differ. -/
theorem retry_modalities :
    Filter.Tendsto (fun n => (seek id (List.replicate n retry) false).1 true)
      Filter.atTop (nhds 1) ∧
    ∃ path : Nat → Bool, path 0 = false ∧ ∀ n, path n = false ∧ 0 < (retry (path n)).1 (path (n+1)) := by
  constructor
  · have mass (n : Nat) := (seek id (List.replicate n retry) false).2.2
    simp only [Fintype.sum_bool,retry_miss] at mass
    have atTime (n : Nat) : (seek id (List.replicate n retry) false).1 true = 1 - (1 / 2 : ℝ)^n := by
      linarith [mass n]
    simp only [atTime]
    have decreases := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub decreases
  · exact ⟨fun _ => false,rfl, fun _ => ⟨rfl,by norm_num [retry]⟩⟩

end Controls
end Mettapedia.ProbabilityTheory.Hypercube.FiniteStopping
