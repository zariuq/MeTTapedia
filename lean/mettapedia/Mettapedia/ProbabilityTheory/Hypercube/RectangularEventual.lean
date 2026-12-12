module

public import Mettapedia.ProbabilityTheory.Hypercube.FirstPassageComparison
public import Mettapedia.ProbabilityTheory.Hypercube.RectangularFirstPassage

/-! # Unbounded reachability under rectangular transition uncertainty

A state and its previous state/action pairs may influence the distribution
over available actions at every tick. Among all such policies the extreme
eventual hit probabilities are attained by deterministic stationary choices.
The maximizing argument uses strict policy improvement to prevent an
arbitrary Bellman tie from selecting a nonterminating loop.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.RectangularEventual

open Mettapedia.InformationTheory Filter
open FiniteCredal (expectation)
open QualitativeFirstPassage (byTime limit limit_range)
open RectangularFirstPassage
variable {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]
variable (rows : X → I → Prob X) (goal : X → Bool)

noncomputable def value (π : Policy X I) (history : List (X × I)) (s : X) : ℝ :=
  ⨆ n, hit rows goal π n history s

omit [Nonempty I] in
private theorem bounded (π : Policy X I) (h : List (X × I)) (s : X) :
    BddAbove (Set.range (fun n => hit rows goal π n h s)) :=
  ⟨1,fun _ ⟨n,eq⟩ => eq ▸ (hit_range rows goal π n h s).2⟩

omit [Nonempty I] in
theorem hit_tends (π : Policy X I) (h : List (X × I)) (s : X) :
    Tendsto (fun n => hit rows goal π n h s) atTop (nhds (value rows goal π h s)) :=
  tendsto_atTop_ciSup (hit_mono rows goal π h s) (bounded rows goal π h s)

omit [Nonempty I] in
theorem value_range (π : Policy X I) (h : List (X × I)) (s : X) :
    0 ≤ value rows goal π h s ∧ value rows goal π h s ≤ 1 :=
  ⟨(hit_range rows goal π 0 h s).1.trans (le_ciSup (bounded rows goal π h s) 0),
    ciSup_le fun n => (hit_range rows goal π n h s).2⟩

omit [Nonempty I] in
theorem value_stationary [DecidableEq I] (select : X → I) (h : List (X × I)) (s : X) :
    value rows goal (stationary select) h s = limit (fun y => rows y (select y)) goal s := by
  unfold value limit
  simp only [hit_stationary]

abbrev selected (σ : X → I) := fun x => rows x (σ x)

/-- A single finite policy maximizes the reach value simultaneously
at all starts. Maximizing the sum makes a strict gain at any one state
incompatible with weak gains everywhere. -/
theorem maximizing_certificate :
    ∃ σ : X → I, ∀ x, goal x = false → ∀ i,
      expectation (rows x i) (limit (selected rows σ) goal) ≤ limit (selected rows σ) goal x := by
  classical
  let total := fun σ : X → I => ∑ x, limit (selected rows σ) goal x
  obtain ⟨σ,_,best⟩ := Finset.exists_max_image Finset.univ total Finset.univ_nonempty
  refine ⟨σ,?_⟩
  intro s miss i
  by_contra! improves
  let τ := Function.update σ s i
  have atS : selected rows τ s = rows s i := by simp [selected,τ]
  have ascent : FirstPassageComparison.Improves (selected rows σ) goal (selected rows τ) := by
    intro x
    by_cases eq : x = s
    · subst x
      exact .inr ⟨miss,atS.symm ▸ improves⟩
    · exact .inl (by simp [selected,τ,Function.update_of_ne eq])
  have monotone := FirstPassageComparison.improved_values _ _ _ ascent
  have strict := FirstPassageComparison.strictly_improved _ _ _ ascent miss (atS.symm ▸ improves)
  have larger : total σ < total τ := Finset.sum_lt_sum (fun x _ => monotone x) ⟨s,Finset.mem_univ _,strict⟩
  exact larger.not_ge (best τ (Finset.mem_univ _))

omit [Nonempty I] in
private theorem finite_below (f : X → ℝ) (nonneg : ∀ x, 0 ≤ f x) (boundary : ∀ x, goal x = true → 1 ≤ f x)
    (certificate : ∀ x, goal x = false → ∀ i, expectation (rows x i) f ≤ f x)
    (π : Policy X I) (n : Nat) (h : List (X × I)) (s : X) : hit rows goal π n h s ≤ f s := by
  induction n generalizing h s with
  | zero => cases g : goal s <;> simp [hit_zero,g,nonneg,boundary]
  | succ n ih =>
    rw [hit_succ]
    cases g : goal s with
    | true => simpa using boundary s g
    | false =>
      apply FirstPassageComparison.mean_le
      intro i _
      exact (expectation_mono (rows s i) (fun y => ih ((s,i)::h) y)).trans (certificate s g i)

theorem maximal [DecidableEq I] :
    ∃ σ : X → I, ∀ (π : Policy X I) h s, value rows goal π h s ≤ value rows goal (stationary σ) h s := by
  obtain ⟨σ,best⟩ := maximizing_certificate rows goal
  refine ⟨σ,fun π h s => ?_⟩
  rw [value_stationary]
  exact ciSup_le fun n => finite_below rows goal _ (fun x => (limit_range _ goal x).1)
    (fun x ok => (QualitativeFirstPassage.at_goal _ goal ok).ge) best π n h s

/-- The finite-horizon lower values are monotone and bounded. Their limit
is the infimum for the unbounded event, even with increasing information
at each action choice. -/
noncomputable def lowerValue (x : X) := ⨆ n, lower rows goal n x

private theorem lower_range (n : Nat) (s : X) : 0 ≤ lower rows goal n s ∧ lower rows goal n s ≤ 1 := by
  classical
  let π : Policy X I := stationary (fun _ => Classical.arbitrary I)
  have lo : 0 ≤ lower rows goal 0 s := by cases g : goal s <;> simp [lower,g]
  exact ⟨lo.trans (lower_mono_time rows goal s (Nat.zero_le n)),
    ((bounds rows goal π n [] s).1).trans (hit_range rows goal π n [] s).2⟩

private theorem lower_bdd (s : X) : BddAbove (Set.range fun n => lower rows goal n s) :=
  ⟨1,fun _ ⟨n,eq⟩ => eq ▸ (lower_range rows goal n s).2⟩

theorem lower_tends (s : X) : Tendsto (fun n => lower rows goal n s) atTop (nhds (lowerValue rows goal s)) := by
  classical
  exact tendsto_atTop_ciSup (lower_mono_time rows goal s) (lower_bdd rows goal s)

private theorem lower_fixed (s : X) : lowerValue rows goal s = lowerStep rows goal (lowerValue rows goal) s := by
  have shifted := (lower_tends rows goal s).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique shifted
  change Tendsto (fun n => lowerStep rows goal (lower rows goal n) s) _ _
  cases g : goal s with
  | true => simp only [lowerStep,g,↓reduceIte]; exact tendsto_const_nhds
  | false =>
    simp only [lowerStep,g,Bool.false_eq_true,↓reduceIte]
    apply Tendsto.finset_inf'_nhds_apply
    intro i _
    exact tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul (lower_tends rows goal y)

theorem lower_below (π : Policy X I) (h : List (X × I)) (s : X) : lowerValue rows goal s ≤ value rows goal π h s :=
  ciSup_le fun n => ((bounds rows goal π n h s).1).trans (le_ciSup (bounded rows goal π h s) n)

theorem minimal [DecidableEq I] :
    ∃ σ : X → I, ∀ (π : Policy X I) h s, value rows goal (stationary σ) h s ≤ value rows goal π h s := by
  classical
  let f := lowerValue rows goal
  choose σ _ best using (fun x : X => Finset.exists_min_image (Finset.univ : Finset I)
    (fun i => expectation (rows x i) f) Finset.univ_nonempty)
  have attains (x : X) (miss : goal x = false) : expectation (rows x (σ x)) f = f x := by
    have fixed := lower_fixed rows goal x
    change f x = lowerStep rows goal f x at fixed
    rw [lowerStep,ite_eq_right (by simp [miss])] at fixed
    rw [fixed]
    apply le_antisymm (Finset.le_inf' _ _ fun i inside => best x i inside)
    exact Finset.inf'_le _ (Finset.mem_univ _)
  have upper (x : X) : limit (selected rows σ) goal x ≤ f x := by
    apply FirstPassageComparison.below_supersolution
    · intro s
      exact (lower_range rows goal 0 s).1.trans (le_ciSup (lower_bdd rows goal s) 0)
    · intro s yes
      have base : lower rows goal 0 s = 1 := by simp [lower,yes]
      exact base ▸ le_ciSup (lower_bdd rows goal s) 0
    · exact fun s miss => (attains s miss).le
  exact ⟨σ, fun π h s => (value_stationary rows goal σ h s).symm ▸ (upper s).trans (lower_below rows goal π h s)⟩

end Mettapedia.ProbabilityTheory.Hypercube.RectangularEventual
