module

public import Mettapedia.ProbabilityTheory.Hypercube.QualitativeFirstPassage
public import Mathlib.Topology.Order.IntermediateValue

/-! # Finite-horizon first passage with rectangular transition uncertainty

At each state the supplied actions generate a finite credal row. A policy
can randomize its next action after seeing the full state/action history.
The selected transition is then sampled from that action's row. The initial
state is observed before any transition.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.Hypercube.RectangularFirstPassage

open Mettapedia.InformationTheory FiniteCredal
open scoped BigOperators
variable {X I : Type*} [Fintype X] [Fintype I]

/-- Previous state/action pairs, newest first, followed by the current state. -/
abbrev Policy (X I : Type*) [Fintype I] := List (X × I) → X → Prob I

variable (rows : X → I → Prob X) (goal : X → Bool)

noncomputable def law (π : Policy X I) : Nat → List (X × I) → X → Prob Bool
  | 0,_,x => Prob.dirac (goal x)
  | n+1,h,x => if goal x then Prob.dirac true else
      Prob.bind (π h x) fun i => Prob.bind (rows x i) fun y => law π n ((x,i)::h) y

noncomputable def hit (π : Policy X I) (n : Nat) (h : List (X × I)) (x : X) :=
  (law rows goal π n h x).1 true

theorem hit_zero (π : Policy X I) (h : List (X × I)) (x : X) :
    hit rows goal π 0 h x = if goal x then 1 else 0 := by
  cases g : goal x <;> simp [hit,law,g]

theorem hit_succ (π : Policy X I) (n : Nat) (h : List (X × I)) (x : X) :
    hit rows goal π (n+1) h x = if goal x then 1 else
      expectation (π h x) (fun i => expectation (rows x i) (fun y => hit rows goal π n ((x,i)::h) y)) := by
  cases g : goal x <;> simp [hit,law,expectation,g]

theorem hit_range (π : Policy X I) (n : Nat) (h : List (X × I)) (x : X) :
    0 ≤ hit rows goal π n h x ∧ hit rows goal π n h x ≤ 1 := by
  let p := law rows goal π n h x
  have total := p.2.2
  rw [Fintype.sum_bool] at total
  exact ⟨p.2.1 true,by change p.1 true ≤ 1; linarith [p.2.1 false]⟩

omit [Fintype X] in
def stationary [DecidableEq I] (choose : X → I) : Policy X I := fun _ x => Prob.dirac (choose x)

theorem hit_stationary [DecidableEq I] (choose : X → I) (n : Nat) (h : List (X × I)) (x : X) :
    hit rows goal (stationary choose) n h x = QualitativeFirstPassage.byTime (fun s => rows s (choose s)) goal n x := by
  induction n generalizing h x with
  | zero => rw [hit_zero,QualitativeFirstPassage.byTime_zero]
  | succ n ih =>
    rw [hit_succ,QualitativeFirstPassage.byTime_successor]
    simp only [stationary,expectation,Prob.expectation_dirac,ih]

theorem selected_row_mem (π : Policy X I) (h : List (X × I)) (x : X) :
    Prob.bind (π h x) (rows x) ∈ generated (rows x) := ⟨π h x,rfl⟩

theorem expectation_mono {Y : Type*} [Fintype Y] (p : Prob Y) {f g : Y → ℝ} (le : f ≤ g) :
    expectation p f ≤ expectation p g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le y) (p.2.1 y)

theorem expectation_const {Y : Type*} [Fintype Y] (p : Prob Y) (c : ℝ) : expectation p (fun _ => c) = c := by
  rw [expectation,← Finset.sum_mul,p.2.2,one_mul]


/-- An environment may directly choose a row in the generated credal set
after seeing the state history, without exposing an action index. -/
noncomputable def rowLaw (kernel : List X → X → Prob X) (target : X → Bool) : Nat → List X → X → Prob Bool
  | 0,_,x => Prob.dirac (target x)
  | n+1,h,x => if target x then Prob.dirac true else Prob.bind (kernel h x) fun y => rowLaw kernel target n (x::h) y

/-- Every independently chosen history-dependent credal row policy is realized
by the action semantics with exactly the same complete Boolean hit law. -/
theorem realize_row_policy (kernel : List X → X → Prob X)
    (allowed : ∀ h x, kernel h x ∈ generated (rows x)) :
    ∃ π : Policy X I, ∀ n h x, law rows goal π n h x = rowLaw kernel goal n (h.map Prod.fst) x := by
  choose weights equation using allowed
  let π : Policy X I := fun h x => weights (h.map Prod.fst) x
  refine ⟨π,?_⟩
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro h x
    cases g : goal x
    · simp only [law,rowLaw,g,Bool.false_eq_true,↓reduceIte,ih,List.map_cons]
      change Prob.bind (weights (h.map Prod.fst) x)
        (fun i => Prob.bind (rows x i) (fun y => rowLaw kernel goal n (x :: h.map Prod.fst) y)) = _
      rw [← Prob.bind_assoc]
      exact congrArg (fun p => Prob.bind p (fun y => rowLaw kernel goal n (x :: h.map Prod.fst) y)) (equation _ _)
    · simp [law,rowLaw,g]

section Bounds
variable [Nonempty I]

noncomputable def lowerStep (v : X → ℝ) (x : X) : ℝ := if goal x then 1 else
  Finset.univ.inf' Finset.univ_nonempty (fun i => expectation (rows x i) v)

noncomputable def upperStep (v : X → ℝ) (x : X) : ℝ := if goal x then 1 else
  Finset.univ.sup' Finset.univ_nonempty (fun i => expectation (rows x i) v)

noncomputable def lower : Nat → X → ℝ
  | 0,x => if goal x then 1 else 0
  | n+1,x => lowerStep rows goal (lower n) x

noncomputable def upper : Nat → X → ℝ
  | 0,x => if goal x then 1 else 0
  | n+1,x => upperStep rows goal (upper n) x

theorem lowerStep_mono : Monotone (lowerStep rows goal) := by
  intro f g le x
  cases hx : goal x <;> simp only [lowerStep,hx,Bool.false_eq_true,↓reduceIte,le_refl]
  exact Finset.inf'_mono_fun (fun i _ => expectation_mono _ le)

theorem upperStep_mono : Monotone (upperStep rows goal) := by
  intro f g le x
  cases hx : goal x <;> simp only [upperStep,hx,Bool.false_eq_true,↓reduceIte,le_refl]
  exact Finset.sup'_mono_fun (fun i _ => expectation_mono _ le)

theorem bounds (π : Policy X I) (n : Nat) (h : List (X × I)) (x : X) :
    lower rows goal n x ≤ hit rows goal π n h x ∧ hit rows goal π n h x ≤ upper rows goal n x := by
  induction n generalizing h x with
  | zero => rw [hit_zero]; exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [hit_succ]
    cases gx : goal x
    · simp only [lower,upper,lowerStep,upperStep,gx,Bool.false_eq_true,↓reduceIte]
      constructor
      · calc
          _ = expectation (π h x) (fun _ => Finset.univ.inf' Finset.univ_nonempty
              (fun i => expectation (rows x i) (lower rows goal n))) := (expectation_const ..).symm
          _ ≤ _ := expectation_mono _ fun i =>
            (Finset.inf'_le _ (Finset.mem_univ i)).trans
              (expectation_mono _ fun y => (ih ((x,i)::h) y).1)
      · calc
          _ ≤ expectation (π h x) (fun _ => Finset.univ.sup' Finset.univ_nonempty
              (fun i => expectation (rows x i) (upper rows goal n))) :=
            expectation_mono _ fun i => (expectation_mono _ (fun y => (ih ((x,i)::h) y).2)).trans
              (Finset.le_sup' (fun a => expectation (rows x a) (upper rows goal n)) (Finset.mem_univ i))
          _ = _ := expectation_const ..
    · simp [lower,upper,lowerStep,upperStep,gx]


/-- Choices use the number of transitions remaining after the current one.
The history is used only to read the elapsed time. -/
def timed [DecidableEq I] (horizon : Nat) (choose : Nat → X → I) : Policy X I :=
  fun h x => Prob.dirac (choose (horizon - (h.length+1)) x)

noncomputable def minAction (n : Nat) (x : X) : I :=
  (Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun i => expectation (rows x i) (lower rows goal n))).choose
noncomputable def maxAction (n : Nat) (x : X) : I :=
  (Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun i => expectation (rows x i) (upper rows goal n))).choose

theorem lower_choice (n : Nat) (x : X) : lower rows goal (n+1) x =
    if goal x then 1 else expectation (rows x (minAction rows goal n x)) (lower rows goal n) := by
  cases hx : goal x
  · exact (by simpa only [lower,lowerStep,hx,Bool.false_eq_true,↓reduceIte,minAction] using
      (Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
        (fun i => expectation (rows x i) (lower rows goal n))).choose_spec.2)
  · simp [lower,lowerStep,hx]

theorem upper_choice (n : Nat) (x : X) : upper rows goal (n+1) x =
    if goal x then 1 else expectation (rows x (maxAction rows goal n x)) (upper rows goal n) := by
  cases hx : goal x
  · exact (by simpa only [upper,upperStep,hx,Bool.false_eq_true,↓reduceIte,maxAction] using
      (Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
        (fun i => expectation (rows x i) (upper rows goal n))).choose_spec.2)
  · simp [upper,upperStep,hx]

omit [Nonempty I] in
private theorem timed_law [DecidableEq I] (v : Nat → X → ℝ) (choose : Nat → X → I)
    (zero : ∀ x, v 0 x = if goal x then 1 else 0)
    (next : ∀ n x, v (n+1) x = if goal x then 1 else expectation (rows x (choose n x)) (v n))
    (horizon n : Nat) (h : List (X × I)) (x : X) (clock : h.length+n = horizon) :
    hit rows goal (timed horizon choose) n h x = v n x := by
  induction n generalizing h x with
  | zero => rw [hit_zero,zero]
  | succ n ih =>
    rw [hit_succ,next]
    have remaining : horizon - (h.length+1) = n := by omega
    have tailHit (a : I) (y : X) : hit rows goal (timed horizon choose) n ((x,a)::h) y = v n y :=
      ih _ y (by simp only [List.length_cons]; omega)
    simp only [timed,remaining,expectation,Prob.expectation_dirac] at tailHit ⊢
    simp only [tailHit]

theorem lower_attained [DecidableEq I] (n : Nat) (x : X) :
    hit rows goal (timed n (minAction rows goal)) n [] x = lower rows goal n x :=
  timed_law rows goal _ _ (fun _ => rfl) (lower_choice rows goal) n n [] x (by simp)

theorem upper_attained [DecidableEq I] (n : Nat) (x : X) :
    hit rows goal (timed n (maxAction rows goal)) n [] x = upper rows goal n x :=
  timed_law rows goal _ _ (fun _ => rfl) (upper_choice rows goal) n n [] x (by simp)

theorem attained_bounds [DecidableEq I] (n : Nat) (x : X) :
    IsLeast (Set.range (fun π : Policy X I => hit rows goal π n [] x)) (lower rows goal n x) ∧
    IsGreatest (Set.range (fun π : Policy X I => hit rows goal π n [] x)) (upper rows goal n x) :=
  ⟨⟨⟨_,lower_attained rows goal n x⟩,fun _ ⟨π,e⟩ => e ▸ (bounds rows goal π n [] x).1⟩,
   ⟨⟨_,upper_attained rows goal n x⟩,fun _ ⟨π,e⟩ => e ▸ (bounds rows goal π n [] x).2⟩⟩

omit [Nonempty I] in
theorem hit_mono (π : Policy X I) (h : List (X × I)) (x : X) : Monotone (fun n => hit rows goal π n h x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing h x with
  | zero =>
    rw [hit_zero]
    cases gx : goal x
    · exact (hit_range rows goal π 1 h x).1
    · rw [hit_succ,gx]; exact le_rfl
  | succ n ih =>
    rw [hit_succ,hit_succ]
    cases goal x <;> simp only [Bool.false_eq_true,↓reduceIte,le_refl]
    exact expectation_mono _ (fun i => expectation_mono _ (fun y => ih ((x,i)::h) y))

theorem lower_mono_time [DecidableEq I] (x : X) : Monotone (fun n => lower rows goal n x) := by
  intro n m h
  let π := timed m (minAction rows goal)
  exact ((bounds rows goal π n [] x).1.trans (hit_mono rows goal π [] x h)).trans_eq (lower_attained rows goal m x)

theorem upper_mono_time [DecidableEq I] (x : X) : Monotone (fun n => upper rows goal n x) := by
  intro n m h
  let π := timed n (maxAction rows goal)
  exact (upper_attained rows goal n x).symm.trans_le ((hit_mono rows goal π [] x h).trans (bounds rows goal π m [] x).2)


/-- Mix two probability rows with an arbitrary real weight in the unit interval. -/
noncomputable def blend (p q : Prob I) (w : Set.Icc (0 : ℝ) 1) : Prob I :=
  ⟨fun i => (1-w.val) * p.1 i + w.val * q.1 i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr w.property.2) (p.2.1 i))
      (mul_nonneg w.property.1 (q.2.1 i)),by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.2.2,q.2.2]
    ring⟩

omit [Nonempty I] in
theorem blend_expectation (p q : Prob I) (w : Set.Icc (0 : ℝ) 1) (f : I → ℝ) :
    expectation (blend p q w) f = (1-w.val)*expectation p f + w.val*expectation q f := by
  simp only [expectation,blend,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- Continuous behavioral interpolation between two policies. The coin for
the next action is sampled afresh at its history. -/
noncomputable def interpolate (π ρ : Policy X I) (w : Set.Icc (0 : ℝ) 1) : Policy X I := fun h x =>
  blend (π h x) (ρ h x) w

omit [Fintype X] [Nonempty I] in
theorem interpolate_zero (π ρ : Policy X I) : interpolate π ρ ⟨0,by norm_num⟩ = π := by
  funext h x; apply Subtype.ext; funext i; simp [interpolate,blend]

omit [Fintype X] [Nonempty I] in
theorem interpolate_one (π ρ : Policy X I) : interpolate π ρ ⟨1,by norm_num⟩ = ρ := by
  funext h x; apply Subtype.ext; funext i; simp [interpolate,blend]

omit [Nonempty I] in
theorem continuous_interpolate (π ρ : Policy X I) (n : Nat) (h : List (X × I)) (x : X) :
    Continuous (fun w : Set.Icc (0 : ℝ) 1 => hit rows goal (interpolate π ρ w) n h x) := by
  induction n generalizing h x with
  | zero => simp_rw [hit_zero]; exact continuous_const
  | succ n ih =>
    simp_rw [hit_succ]
    split
    · exact continuous_const
    · unfold expectation
      apply continuous_finsetSum _ fun i _ => ?_
      apply Continuous.mul
      · change Continuous (fun w : Set.Icc (0 : ℝ) 1 => (1-w.val) * (π h x).1 i + w.val * (ρ h x).1 i)
        fun_prop
      · exact continuous_finsetSum _ fun y _ => continuous_const.mul (ih ((x,i)::h) y)

/-- Arbitrary history-dependent randomization realizes the full interval.
Continuity suffices; no linearity of the multi-step probability in a single
interpolating parameter is assumed. -/
theorem policy_interval [DecidableEq I] (n : Nat) (x : X) :
    Set.range (fun π : Policy X I => hit rows goal π n [] x) = Set.Icc (lower rows goal n x) (upper rows goal n x) := by
  ext value
  constructor
  · rintro ⟨π,rfl⟩; exact bounds rows goal π n [] x
  · intro between
    let π := timed n (minAction rows goal)
    let ρ := timed n (maxAction rows goal)
    let curve := fun w : Set.Icc (0 : ℝ) 1 => hit rows goal (interpolate π ρ w) n [] x
    have connected : IsPreconnected (Set.range curve) := isPreconnected_range (continuous_interpolate rows goal π ρ n [] x)
    have lo : lower rows goal n x ∈ Set.range curve :=
      ⟨⟨0,by norm_num⟩,by change hit rows goal (interpolate π ρ _) n [] x = _; rw [interpolate_zero]; exact lower_attained ..⟩
    have hi : upper rows goal n x ∈ Set.range curve :=
      ⟨⟨1,by norm_num⟩,by change hit rows goal (interpolate π ρ _) n [] x = _; rw [interpolate_one]; exact upper_attained ..⟩
    obtain ⟨w,found⟩ := connected.ordConnected.out lo hi between
    exact ⟨interpolate π ρ w,found⟩

/-- A prior over a single fixed action/model throughout the run is one
restricted prediction. Its hit probability lies inside the rectangular bounds. -/
theorem fixed_prior_bounds [DecidableEq I] (w : Prob I) (n : Nat) (x : X) :
    let p := (Prob.bind w fun i => FiniteStopping.seek goal (List.replicate n (fun y => rows y i)) x).1 true
    lower rows goal n x ≤ p ∧ p ≤ upper rows goal n x := by
  change lower rows goal n x ≤ expectation w (fun i => QualitativeFirstPassage.byTime (fun y => rows y i) goal n x) ∧
    expectation w (fun i => QualitativeFirstPassage.byTime (fun y => rows y i) goal n x) ≤ upper rows goal n x
  have boxed (i : I) := bounds rows goal (stationary (fun _ => i)) n [] x
  simp only [hit_stationary] at boxed
  exact ⟨(expectation_const w _).symm.trans_le (expectation_mono w fun i => (boxed i).1),
    (expectation_mono w (fun i => (boxed i).2)).trans_eq (expectation_const w _)⟩

end Bounds

namespace Controls
/-- After a fair branch at state zero, reaching the target at state three
requires opposite actions on the two equally likely successors. -/
noncomputable def splitRow : Prob (Fin 5) :=
  ⟨![0,1/2,1/2,0,0],fun i => by fin_cases i <;> norm_num [Matrix.cons_val_succ],
    by norm_num [Fin.sum_univ_succ]⟩

noncomputable def branches (x : Fin 5) (action : Bool) : Prob (Fin 5) :=
  if x = 0 then splitRow else if x = 1 then Prob.dirac (if action then 3 else 4)
    else if x = 2 then Prob.dirac (if action then 4 else 3) else Prob.dirac x

def target (x : Fin 5) := decide (x = 3)

private theorem split_mean (f : Fin 5 → ℝ) : expectation splitRow f = (f 1 + f 2)/2 := by
  simp [expectation,splitRow,Fin.sum_univ_succ,Matrix.cons_val_succ]
  ring

private theorem stationary_value (choose : Fin 5 → Bool) :
    hit branches target (stationary choose) 2 [] 0 =
      (if choose 1 then 1/2 else 0) + (if choose 2 then 0 else 1/2) := by
  let K := fun x => branches x (choose x)
  have single (x t : Fin 5) (miss : target x = false) (move : K x = Prob.dirac t) :
      QualitativeFirstPassage.byTime K target 1 x = if target t then 1 else 0 := by
    rw [QualitativeFirstPassage.byTime_successor,miss]
    simp only [Bool.false_eq_true,↓reduceIte,move,Prob.expectation_dirac,QualitativeFirstPassage.byTime_zero]
  have l : K 1 = Prob.dirac (if choose 1 then 3 else 4) := by simp [K,branches]
  have r : K 2 = Prob.dirac (if choose 2 then 4 else 3) := by
    simp [K,branches,show (2 : Fin 5) ≠ 0 by decide,show (2 : Fin 5) ≠ 1 by decide]
  rw [hit_stationary,QualitativeFirstPassage.byTime_successor]
  change (if target 0 then 1 else expectation (K 0) (QualitativeFirstPassage.byTime K target 1)) = _
  rw [ite_eq_right (by decide),show K 0 = splitRow by simp [K,branches],split_mean,single 1 _ (by decide) l,single 2 _ (by decide) r]
  cases choose 1 <;> cases choose 2 <;> norm_num [target,Fin.ext_iff]

theorem fixed_half (w : Prob Bool) :
    (Prob.bind w fun i => FiniteStopping.seek target (List.replicate 2 (fun x => branches x i)) 0).1 true = 1/2 := by
  have each (i : Bool) : QualitativeFirstPassage.byTime (fun x => branches x i) target 2 0 = 1/2 := by
    rw [← hit_stationary branches target (fun _ => i) 2 [] 0,stationary_value]
    cases i <;> norm_num
  change expectation w (fun i => QualitativeFirstPassage.byTime (fun x => branches x i) target 2 0) = _
  simp only [each,expectation_const]

theorem rectangular_zero_one : lower branches target 2 0 = 0 ∧ upper branches target 2 0 = 1 := by
  have good := stationary_value (fun x : Fin 5 => decide (x.val = 1))
  have bad := stationary_value (fun x : Fin 5 => decide (x.val = 2))
  norm_num [Fin.ext_iff] at good bad
  have lowerZero := (bounds branches target (stationary (fun x : Fin 5 => decide (x.val = 2))) 2 [] 0).1
  have upperOne := (bounds branches target (stationary (fun x : Fin 5 => decide (x.val = 1))) 2 [] 0).2
  rw [bad] at lowerZero
  rw [good] at upperOne
  exact ⟨le_antisymm lowerZero ((hit_range branches target _ 2 [] 0).1.trans_eq (lower_attained ..)),
    le_antisymm ((upper_attained branches target 2 0).symm.trans_le (hit_range branches target _ 2 [] 0).2) upperOne⟩

end Controls

end Mettapedia.ProbabilityTheory.Hypercube.RectangularFirstPassage
