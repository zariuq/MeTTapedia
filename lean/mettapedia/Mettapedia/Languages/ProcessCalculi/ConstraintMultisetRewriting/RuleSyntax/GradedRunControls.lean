module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmissionControls

/-! # Controls for live scores, mandatory checks and near-match runs -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRunControls

open GradedAdmission GradedAdmissionControls
open Examples (X E demo guardFiring boundRequest tokenState consumeFiring)
open Mettapedia.CategoryTheory.FuzzyFrame
open scoped ENNReal

def five := guardFiring 5 ⟨some (some none), rfl⟩
def six := guardFiring 6 ⟨some (some (some none)), rfl⟩

open Classical in
noncomputable def bid (_ : State Examples.Tm ℕ) (f : Firing ℕ E demo PUnit.unit) : ℝ≥0∞ :=
  if f = six then 9 else 2

theorem six_ready : (step X ℕ E demo).Prepares (s := boundRequest) six := by
  refine ⟨⟨Examples.guard_fresh 6 _, List.nodup_nil, List.nodup_nil, rfl, rfl, rfl, rfl⟩,
    ?_, Examples.guard_solvable 6 _⟩
  exact (step X ℕ E demo).prepares Examples.guardFive_admitted |>.2.1

/-- Replacing the guard by a scalar can admit the rule whose written
guard fails. Adding a threshold to it cannot. -/
theorem replacing_changes_admission :
    (weighted X bid 1).Admits X boundRequest six ∧
    ¬ (addThreshold X (fun s f _ _ => bid s f) 1).Admits X boundRequest six := by
  constructor
  · refine ⟨six_ready.1, six_ready.2.1, ?_⟩
    change (1 : ℝ≥0∞) ≤ degree X (crisp X) boundRequest six (fun _ _ => bid boundRequest six)
    rw [degree_weight X boundRequest six six_ready]
    norm_num [bid]
  · rw [addThreshold_iff X (by simp) _ (by simp)]
    exact fun h => Examples.guardSix_refused h.1

theorem valid_wins :
    (priority X bid).Admits X boundRequest five ∧
    ¬ (priority X bid).Admits X boundRequest six := by
  have allowed : five.Admits X boundRequest := Examples.guardFive_admitted
  have excluded : ¬ six.Admits X boundRequest := Examples.guardSix_refused
  have cheap (g : Firing ℕ E demo PUnit.unit) (ok : g.Admits X boundRequest) :
      bid boundRequest g = 2 := by
    have diff : g ≠ six := fun eq => excluded (eq ▸ ok)
    simp [bid, diff]
  rw [priority_iff X (by simp), priority_iff X (by simp)]
  refine ⟨⟨allowed, by rw [cheap _ allowed]; simp, ?_⟩, fun h => excluded h.1⟩
  intro g adm
  rw [cheap _ allowed, cheap _ adm]
  exact lt_irrefl _

def wages : Vocabulary Examples.Tm Unit Unit ℕ where
  test _ _ _ _ := true
  measure _ _ _ _ := 3

def total : Aggregate Unit Unit ℕ := .sum () ()
def maximum : Aggregate Unit Unit ℕ := .best () ()

def duplicate : State Examples.Tm ℕ := { tokenState with present := {0, 1} }

theorem two_equal_labels :
    let obs := wages.atSolution X duplicate consumeFiring (b := PUnit.unit) (X.id PUnit.unit)
    obs.eval duplicate.present total = 6 ∧ obs.eval duplicate.present maximum = 3 := by
  decide +kernel

noncomputable def pay :=
  aggregateGuard (O := ℕ) (P := demo) (E := E) X wages (fun _ => total) (fun _ n => (n : ℝ≥0∞))

theorem total_at_cut :
    (addThreshold X pay 3).Admits X tokenState consumeFiring ∧
    ¬ (addThreshold X pay 4).Admits X tokenState consumeFiring := by
  rw [addThreshold_iff X (by simp) _ (by simp), addThreshold_iff X (by simp) _ (by simp)]
  have score : ∀ b σ, pay tokenState consumeFiring b σ = 3 := fun _ _ => by
    norm_num [pay, aggregateGuard, Reading.eval, Reading.rows, Vocabulary.atSolution,
      total, wages, tokenState]
  refine ⟨⟨Examples.consume_admitted, fun b σ _ => (score b σ).ge⟩, ?_⟩
  rintro ⟨adm, high⟩
  obtain ⟨b,σ,sol⟩ := adm.2.2.1
  have h := high b σ sol
  rw [score] at h
  norm_num at h

theorem near_path :
    ∃ r : (execution X (fun _ => nearAt half)).Path otherToken (consumeFiring.result X otherToken),
      r.word.length = 1 ∧ ¬ X.Solvable (a := PUnit.unit) (consumeFiring.result X otherToken).knowledge := by
  refine ⟨.cons consumeFiring near_match_fires.2.1 (.nil _), rfl, ?_⟩
  intro solvable
  obtain ⟨b,σ,sol⟩ := solvable
  have h := sol (Examples.c 1, Examples.c 3) List.mem_cons_self
  exact apart h

/-- A stored, graded equation persists even when this particular
firing matches its token exactly. -/
def uncertain : State Examples.Tm ℕ :=
  { tokenState with knowledge := [(Examples.c 1,Examples.c 3)] }

/-- The removal of the token changes the observer. The exact data of the
equation are unchanged. Only its later reading is more permissive. -/
noncomputable def revising (s : State Examples.Tm ℕ) : Grading ℕ E demo 𝕀 :=
  if 0 ∈ s.present then nearAt half else {nearAt half with same := fun _ _ _ => 1}

theorem can_revise : (revising uncertain).Admits X uncertain consumeFiring := by
  have shape : consumeFiring.Shapes X uncertain := by
    refine ⟨?_,List.nodup_singleton 0,List.nodup_singleton 1,rfl,rfl,rfl,rfl⟩
    apply Examples.fresh_of_ground Controls.action uncertain consumeFiring
    intro t h σ
    simp only [consumeFiring, Examples.consume, Rule.terms, List.map_nil, List.flatMap_nil,
      List.nil_append, List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl <;> rfl
  have old : revising uncertain = nearAt half := ite_eq_left (by decide)
  rw [old]
  refine ⟨shape,other_enabled,?_⟩
  change half ≤ degree X blurred uncertain consumeFiring (fun _ _ => 1)
  rw [degree_of_open_guard X blurred uncertain consumeFiring rfl shape other_enabled]
  apply le_iSup_of_le (⟨PUnit.unit, X.id PUnit.unit⟩ :
    Interface.Frames.Solution (fun _ _ : PUnit => Mettapedia.Logic.LP.Subst Controls.atoms) PUnit.unit)
  change half ≤ storeDegree X blurred (a := PUnit.unit) (b := PUnit.unit) (X.id PUnit.unit)
    [(Examples.c 1,Examples.c 3),(Examples.c 1,Examples.c 1)]
  simp [storeDegree, blurred, X.act_id, apart]

theorem feedback_can_raise :
    ¬ (execution X revising).Refines (assessment X revising) := by
  intro stable
  have le := stable (s := uncertain) consumeFiring can_revise (b := PUnit.unit) (X.id PUnit.unit)
  let after := consumeFiring.result X uncertain
  have fresh : 0 ∉ after.present := by decide +kernel
  have eq : revising after = {nearAt half with same := fun _ _ _ => 1} := ite_eq_right fresh
  have old : revising uncertain = nearAt half := ite_eq_left (by decide)
  change storeDegree X (revising after).same (a := PUnit.unit) (b := PUnit.unit)
    (X.id PUnit.unit) after.knowledge ≤
    storeDegree X (revising uncertain).same (a := PUnit.unit) (b := PUnit.unit)
      (X.id PUnit.unit) uncertain.knowledge at le
  have now : after.knowledge = [(Examples.c 1, Examples.c 3),(Examples.c 1, Examples.c 1)] := rfl
  rw [eq,old,now] at le
  have oldValue : storeDegree X blurred (a := PUnit.unit) (b := PUnit.unit) (X.id PUnit.unit)
      uncertain.knowledge = half := other_storeDegree _
  change storeDegree X (fun _ _ _ => (1 : 𝕀)) _ _ ≤ storeDegree X blurred _ _ at le
  rw [oldValue,storeDegree_cons,storeDegree_cons,storeDegree_nil,one_mul,one_mul] at le
  change (1 : ℝ) ≤ 1 / 2 at le
  norm_num at le

#print axioms feedback_can_raise

#print axioms valid_wins
#print axioms total_at_cut
#print axioms near_path

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRunControls
