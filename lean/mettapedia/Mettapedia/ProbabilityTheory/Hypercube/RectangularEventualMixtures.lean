module

public import Mettapedia.ProbabilityTheory.Hypercube.RectangularEventual

/-! # Realizing mixtures of eventual first-passage probabilities

Two deterministic stationary policies can agree for arbitrarily long histories.
Resolve the policy choice when their actions first disagree. The selected
action is recorded in the observable history and identifies the choice on
all later visits. This produces the same convex combination at every finite
horizon and in the limit.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.Hypercube.RectangularEventualMixtures
open Mettapedia.InformationTheory FiniteCredal RectangularFirstPassage RectangularEventual
open Filter
open scoped Topology

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

def advance (prior : Option Bool) (left right observed : I) : Option Bool :=
  match prior with
  | some side => some side
  | none => if left = right then none else some (decide (observed = right))

/-- The oldest distinguishing action selects the branch permanently. -/
def remembered (left right : X → I) : List (X × I) → Option Bool
  | [] => none
  | (x,i)::h => advance (remembered left right h) (left x) (right x) i

noncomputable def action (w : Set.Icc (0 : ℝ) 1) (prior : Option Bool) (left right : I) : Prob I :=
  match prior with
  | some false => Prob.dirac left
  | some true => Prob.dirac right
  | none => blend (Prob.dirac left) (Prob.dirac right) w

noncomputable def deferred (left right : X → I) (w : Set.Icc (0 : ℝ) 1) : Policy X I :=
  fun h x => action w (remembered left right h) (left x) (right x)

private def resolve (w : Set.Icc (0 : ℝ) 1) (prior : Option Bool) (l r : ℝ) :=
  match prior with
  | some false => l
  | some true => r
  | none => (1-w.val)*l + w.val*r

private theorem identical (w : Set.Icc (0 : ℝ) 1) (m : Option Bool) (c : ℝ) : resolve w m c c = c := by
  rcases m with _ | (_ | _)
  · change (1-w.val)*c + w.val*c = c; ring
  · rfl
  · rfl

private theorem point {Y : Type*} [Fintype Y] [DecidableEq Y] (i : Y) (f : Y → ℝ) :
    expectation (Prob.dirac i) f = f i := Prob.expectation_dirac i f

private theorem mean_resolve (p : Prob X) (w : Set.Icc (0 : ℝ) 1) (l r : X → ℝ) :
    expectation p (fun y => resolve w none (l y) (r y)) = resolve w none (expectation p l) (expectation p r) := by
  simp only [expectation,resolve,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem averaging (w : Set.Icc (0 : ℝ) 1) (m : Option Bool) (l r : I)
    (rows : I → Prob X) (v u : X → ℝ) :
    expectation (action w m l r) (fun i => expectation (rows i) (fun y => resolve w (advance m l r i) (v y) (u y))) =
      resolve w m (expectation (rows l) v) (expectation (rows r) u) := by
  rcases m with _ | (_ | _)
  · by_cases same : l = r
    · subst r
      have agree : advance none l l l = none := by simp [advance]
      simp only [action,blend_expectation,point,agree,mean_resolve]
      simp only [resolve]
      ring
    · simp [action,blend_expectation,point,advance,same,resolve]
  · simp [action,point,advance,resolve]
  · simp [action,point,advance,resolve]

variable (rows : X → I → Prob X) (goal : X → Bool)

private theorem finite_from_history (left right : X → I) (w : Set.Icc (0 : ℝ) 1)
    (n : Nat) (h : List (X × I)) (x : X) :
    hit rows goal (deferred left right w) n h x =
      resolve w (remembered left right h)
        (QualitativeFirstPassage.byTime (fun s => rows s (left s)) goal n x)
        (QualitativeFirstPassage.byTime (fun s => rows s (right s)) goal n x) := by
  induction n generalizing h x with
  | zero => rw [hit_zero,QualitativeFirstPassage.byTime_zero,QualitativeFirstPassage.byTime_zero,identical]
  | succ n ih =>
    rw [hit_succ,QualitativeFirstPassage.byTime_successor,QualitativeFirstPassage.byTime_successor]
    cases gx : goal x
    · simp only [Bool.false_eq_true,↓reduceIte]
      simp_rw [ih]
      exact averaging w (remembered left right h) (left x) (right x) (rows x) _ _
    · simp only [↓reduceIte,identical]

theorem finite_mix (left right : X → I) (w : Set.Icc (0 : ℝ) 1) (n : Nat) (x : X) :
    hit rows goal (deferred left right w) n [] x =
      (1-w.val)*hit rows goal (stationary left) n [] x + w.val*hit rows goal (stationary right) n [] x := by
  rw [finite_from_history,hit_stationary,hit_stationary]
  rfl

theorem eventual_mix (left right : X → I) (w : Set.Icc (0 : ℝ) 1) (x : X) :
    value rows goal (deferred left right w) [] x =
      (1-w.val)*value rows goal (stationary left) [] x + w.val*value rows goal (stationary right) [] x := by
  apply tendsto_nhds_unique (hit_tends rows goal (deferred left right w) [] x)
  simp_rw [finite_mix]
  exact ((tendsto_const_nhds (x := 1-w.val)).mul (hit_tends rows goal (stationary left) [] x)).add
    ((tendsto_const_nhds (x := w.val)).mul (hit_tends rows goal (stationary right) [] x))


/-- A common lower and upper stationary strategy work for all states. At each
initial state the attainable eventual probabilities form the whole closed
interval between their values. -/
theorem range_interval [Nonempty I] [DecidableEq X] :
    ∃ left right : X → I, ∀ x, Set.range (fun π : Policy X I => value rows goal π [] x) =
      Set.Icc (value rows goal (stationary left) [] x) (value rows goal (stationary right) [] x) := by
  obtain ⟨left,minimal⟩ := RectangularEventual.minimal rows goal
  obtain ⟨right,maximal⟩ := RectangularEventual.maximal rows goal
  refine ⟨left,right,fun x => ?_⟩
  ext v
  constructor
  · rintro ⟨π,rfl⟩; exact ⟨minimal π [] x,maximal π [] x⟩
  · rintro ⟨lo,hi⟩
    let a := value rows goal (stationary left) [] x
    let b := value rows goal (stationary right) [] x
    change a ≤ v at lo
    change v ≤ b at hi
    by_cases same : a = b
    · exact ⟨stationary left,le_antisymm lo (hi.trans_eq same.symm)⟩
    · have positive : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) same)
      let w : Set.Icc (0 : ℝ) 1 := ⟨(v-a)/(b-a),div_nonneg (sub_nonneg.mpr lo) positive.le,
        (div_le_one₀ positive).mpr (sub_le_sub_right hi a)⟩
      refine ⟨deferred left right w,?_⟩
      change value rows goal (deferred left right w) [] x = v
      rw [eventual_mix]
      change (1 - (v-a)/(b-a))*a + (v-a)/(b-a)*b = v
      field_simp [positive.ne']
      ring

namespace Controls

/-- The false action loops and the true action exits. -/
def loopOrExit (_ : Bool) (action : Bool) : Prob Bool := Prob.dirac action

noncomputable def fresh (w : Set.Icc (0 : ℝ) 1) : Policy Bool Bool :=
  fun _ _ => blend (Prob.dirac false) (Prob.dirac true) w

private theorem starts_hit (π : Policy Bool Bool) (n : Nat) (h : List (Bool × Bool)) :
    hit loopOrExit id π n h true = 1 := by
  cases n with
  | zero => rw [hit_zero]; rfl
  | succ => rw [hit_succ]; rfl

theorem fresh_by_time (w : Set.Icc (0 : ℝ) 1) (n : Nat) (h : List (Bool × Bool)) :
    hit loopOrExit id (fresh w) n h false = 1-(1-w.val)^n := by
  induction n generalizing h with
  | zero => rw [hit_zero]; simp
  | succ n ih =>
    rw [hit_succ]
    simp only [id_eq,Bool.false_eq_true,↓reduceIte,fresh,blend_expectation,point,loopOrExit] at ih ⊢
    rw [ih,starts_hit]
    ring

/-- Any positive fixed chance of independently exiting at each visit gives
eventual hit probability one, however small that chance is. -/
theorem fresh_eventually_one (w : Set.Icc (0 : ℝ) 1) (pos : 0 < w.val) :
    value loopOrExit id (fresh w) [] false = 1 := by
  apply tendsto_nhds_unique (hit_tends loopOrExit id (fresh w) [] false)
  simp_rw [fresh_by_time]
  have tends := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr w.property.2) (show 1-w.val < 1 by linarith)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tends

private theorem fresh_zero : fresh ⟨0,by norm_num⟩ = stationary (fun _ => false) := by
  funext h x; apply Subtype.ext; funext i; simp [fresh,stationary,blend]

private theorem fresh_one : fresh ⟨1,by norm_num⟩ = stationary (fun _ => true) := by
  funext h x; apply Subtype.ext; funext i; simp [fresh,stationary,blend]

theorem deferred_half :
    value loopOrExit id (deferred (fun _ => false) (fun _ => true) ⟨1/2, by norm_num⟩) [] false = 1/2 ∧
    value loopOrExit id (fresh ⟨1/2, by norm_num⟩) [] false = 1 := by
  have loop : value loopOrExit id (stationary (fun _ => false)) [] false = 0 := by
    rw [← fresh_zero,value]
    simp only [fresh_by_time,sub_zero,one_pow,sub_self,ciSup_const]
  have exit : value loopOrExit id (stationary (fun _ => true)) [] false = 1 := by
    rw [← fresh_one]
    exact fresh_eventually_one _ (by norm_num)
  refine ⟨?_,fresh_eventually_one _ (by norm_num)⟩
  rw [eventual_mix,loop,exit]
  norm_num

end Controls

end Mettapedia.ProbabilityTheory.Hypercube.RectangularEventualMixtures
