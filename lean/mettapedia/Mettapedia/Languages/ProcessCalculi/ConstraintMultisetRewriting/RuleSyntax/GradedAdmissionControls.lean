module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Examples
public import Mettapedia.Algebra.QuantaleWeakness
public import Mettapedia.CategoryTheory.FuzzyFrame

/-!
# Controls for the graded step

At the one-frame action over first-order atoms, with the token and the rule of `Examples`:

* `token_weight_decides`: at the threshold two, the rule that takes the token is refused with weight one
  and fires with weight three.
* `near_match_fires`: a row labelled `3` where the rule takes a `1`. The step of the program refuses the
  firing. Over the unit interval, with unequal terms the same to degree one half, the same firing is
  admitted at the threshold one half and refused at the threshold one.
* `near_not_frames`: a sameness cut at a threshold is not the equality of any frames, because it is not
  transitive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmissionControls

open Interface (Frames)
open Interface.Frames (Solution)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Mettapedia.Logic.LP
open GradedAdmission
open Examples (X E demo consume consumeFiring consume_admitted tokenState)
open Mettapedia.CategoryTheory.FuzzyFrame
open _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Controls
  (atoms action)
open scoped ENNReal

universe uH

/-- **One token, one rule, two weights.** -/
theorem token_weight_decides :
    ¬ (weighted (Q := ℝ≥0∞) X (fun _ _ => 1) 2).Admits X tokenState consumeFiring ∧
      (weighted (Q := ℝ≥0∞) X (fun _ _ => 3) 2).Admits X tokenState consumeFiring :=
  weight_decides X ((step X ℕ E demo).prepares consume_admitted) (by norm_num) (by norm_num)

/-! ## A near match -/

/-- A row labelled `3`, where the rule takes a `1`. -/
def otherToken : State Examples.Tm ℕ := ⟨PUnit.unit, [], {0}, fun _ => Examples.c 3⟩

/-- One half. -/
noncomputable def half : 𝕀 := ⟨1 / 2, by norm_num, by norm_num⟩

open Classical in
/-- Equal terms are the same to degree one, any others to degree one half. -/
noncomputable def blurred : Sameness Examples.Tm 𝕀 := fun _ s t => if s = t then 1 else half

/-- Equations read by `blurred`, an open guard, and a threshold. -/
noncomputable def nearAt (θ : 𝕀) : Grading ℕ E demo 𝕀 := ⟨blurred, fun _ _ _ _ => 1, fun _ => threshold θ⟩

theorem other_information :
    consumeFiring.information X otherToken = [(Examples.c 1, Examples.c 3)] := rfl

theorem other_shapes : consumeFiring.Shapes X otherToken := by
  refine ⟨?_, List.nodup_singleton 0, List.nodup_singleton 1, rfl, rfl, rfl, rfl⟩
  apply Examples.fresh_of_ground action otherToken consumeFiring
  intro t member σ
  simp only [consumeFiring, consume, Rule.terms, List.map_nil, List.flatMap_nil, List.nil_append,
    List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

theorem other_enabled : Enabled (fun _ : ℕ => ()) otherToken.present
    (consumeFiring.selection.commit (T := Unit)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [consumeFiring, otherToken, Selection.commit]

theorem apart : (Examples.c 1 : Term atoms) ≠ Examples.c 3 := fun same =>
  absurd (Term.const.inj same) (by decide)

open Classical in
/-- Every solution reads the one equation of the near match to degree one half. -/
theorem other_storeDegree (σ : Subst atoms) :
    storeDegree X blurred (a := PUnit.unit) (b := PUnit.unit) σ
      (consumeFiring.information X otherToken) = half := by
  rw [other_information, storeDegree_cons, storeDegree_nil, mul_one]
  exact ite_eq_right apart

theorem other_degree (θ : 𝕀) : (nearAt θ).degreeAt X otherToken consumeFiring = half := by
  refine (degree_of_open_guard X blurred otherToken consumeFiring rfl other_shapes other_enabled).trans ?_
  exact le_antisymm (iSup_le fun σ => (other_storeDegree σ.2).le)
    (le_iSup_of_le (⟨PUnit.unit, Subst.id atoms⟩ : Solution (fun _ _ : PUnit => Subst atoms) PUnit.unit)
      (other_storeDegree _).ge)

/-- **A near match fires**: refused by the step of the program, admitted over the unit interval at the
threshold one half, refused there at the threshold one. -/
theorem near_match_fires :
    ¬ (step X ℕ E demo).Admits (s := otherToken) consumeFiring ∧
      (nearAt half).Admits X otherToken consumeFiring ∧
      ¬ (nearAt 1).Admits X otherToken consumeFiring := by
  refine ⟨fun admitted => ?_, ⟨other_shapes, other_enabled, ?_⟩, fun ⟨_, _, decided⟩ => ?_⟩
  · obtain ⟨b, σ, solved⟩ := (step X ℕ E demo).solvable_information admitted
    exact apart (solved (Examples.c 1, Examples.c 3) (List.mem_singleton_self _))
  · exact (other_degree half).ge
  · have high : (1 : 𝕀) ≤ half := (other_degree 1) ▸ decided
    have value : (1 : ℝ) ≤ 1 / 2 := high
    norm_num at value

/-! ## A threshold of a sameness is not an equality -/

/-- Three terms in a row: each is the same as itself to degree two and as its neighbour to degree one. -/
def near : Sameness (fun _ : Unit => Fin 3) ℝ≥0∞ := fun _ i j =>
  if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- **A sameness cut at a threshold need not be the equality of any frames**: the first term is near the
second and the second near the third, and the first is not near the third. -/
theorem near_not_frames {Hom : Unit → Unit → Type uH} :
    ¬ ∃ X : Frames (fun _ : Unit => Fin 3) Hom, ∀ i j : Fin 3, X.E (a := ()) i j ↔ 1 ≤ near () i j := by
  rintro ⟨X, same⟩
  have joined := (X.equivalence ()).trans ((same 0 1).mpr (by simp [near])) ((same 1 2).mpr (by simp [near]))
  have apart := (same 0 2).mp joined
  simp [near] at apart

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmissionControls
