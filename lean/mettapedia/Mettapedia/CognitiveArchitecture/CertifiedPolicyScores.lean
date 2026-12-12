module

public import Mettapedia.CognitiveArchitecture.ActiveInferenceProbe

/-! # Certain and possible optimal actions from rational score intervals

The two finite filters are executable. Their bounds are sharp when each
score may be completed independently in its interval. Correlated scores
still satisfy the sound direction for every joint completion in that box.
The sensing example supplies proved enclosures for its actual EFE scores.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.CertifiedPolicyScores
variable {A : Type*} [DecidableEq A]

structure Interval where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper

def Fits (box : A → Interval) (menu : List A) (score : A → ℝ) : Prop :=
  ∀ a ∈ menu, (box a).lower ≤ score a ∧ score a ≤ (box a).upper

def Least (menu : List A) (score : A → ℝ) (a : A) : Prop := ∀ b ∈ menu, score a ≤ score b

def certain (menu : List A) (box : A → Interval) : List A :=
  menu.filter fun a => menu.all fun b => decide (a = b ∨ (box a).upper ≤ (box b).lower)

def possible (menu : List A) (box : A → Interval) : List A :=
  menu.filter fun a => menu.all fun b => decide ((box a).lower ≤ (box b).upper)

theorem certain_iff (menu : List A) (box : A → Interval) (a : A) :
    a ∈ certain menu box ↔ a ∈ menu ∧ ∀ score, Fits box menu score → Least menu score a := by
  simp only [certain,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro ha
  constructor
  · intro test score fits b hb
    rcases test b hb with rfl | separated
    · exact le_rfl
    · exact (fits a ha).2.trans ((by exact_mod_cast separated : ((box a).upper : ℝ) ≤ (box b).lower).trans (fits b hb).1)
  · intro all b hb
    by_cases same : a = b
    · exact Or.inl same
    · let worst : A → ℝ := fun x => if x = a then (box x).upper else (box x).lower
      have fits : Fits box menu worst := by
        intro x _
        have h : ((box x).lower : ℝ) ≤ (box x).upper := by exact_mod_cast (box x).ordered
        by_cases hx : x = a <;> simp [worst,hx] <;> exact_mod_cast (box _).ordered
      have cmp := all worst fits b hb
      simp only [worst,ite_eq_left rfl,ite_eq_right (Ne.symm same)] at cmp
      exact Or.inr (by exact_mod_cast cmp)

theorem possible_iff (menu : List A) (box : A → Interval) (a : A) :
    a ∈ possible menu box ↔ a ∈ menu ∧ ∃ score, Fits box menu score ∧ Least menu score a := by
  simp only [possible,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro ha
  constructor
  · intro test
    let best : A → ℝ := fun x => if x = a then (box x).lower else (box x).upper
    refine ⟨best,?_,?_⟩
    · intro x _
      by_cases hx : x = a <;> simp [best,hx] <;> exact_mod_cast (box _).ordered
    · intro b hb
      by_cases same : a = b
      · subst b; exact le_rfl
      · simp only [best,ite_eq_left rfl,ite_eq_right (Ne.symm same)]
        exact_mod_cast test b hb
  · rintro ⟨score,fits,least⟩ b hb
    exact_mod_cast ((fits a ha).1.trans ((least b hb).trans (fits b hb).2))

namespace Controls
/-- True selects the revealing sensor, false the independent coin. -/
def sensorBox : Bool → Interval
  | true => ⟨0,0,by decide⟩
  | false => ⟨1/2,1,by norm_num⟩

noncomputable def sensorScore (a : Bool) : ℝ :=
  if a then ActiveInferenceProbe.revealing.score else ActiveInferenceProbe.blind.score

theorem sensor_enclosed : Fits sensorBox [false,true] sensorScore := by
  intro a _
  cases a with
  | true => simp [sensorBox,sensorScore,ActiveInferenceProbe.scores.1]
  | false =>
    have lo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hi := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    simp [sensorScore,sensorBox,ActiveInferenceProbe.scores.2]
    constructor <;> linarith

theorem exact_probe_menu : certain [false,true] sensorBox = [true] ∧ possible [false,true] sensorBox = [true] := by
  norm_num [certain,possible,sensorBox,List.filter,List.all]

theorem overlapping_intervals_leave_choice_open :
    let box := fun _ : Bool => (⟨0,1,by decide⟩ : Interval)
    certain [false,true] box = [] ∧ possible [false,true] box = [false,true] := by decide
end Controls
end Mettapedia.CognitiveArchitecture.CertifiedPolicyScores
