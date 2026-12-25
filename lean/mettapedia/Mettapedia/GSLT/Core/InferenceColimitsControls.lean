module

public import Mettapedia.GSLT.Core.InferenceColimits
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Preserving closed theorems is not enough for a colimit of calculi

Two theories have the same two judgments. The first one has the rule "`true`
from `false`" and no axiom, so it proves nothing. The second one has the axiom
`false` and no other rule. The identity preserves every closed theorem of the
first one, but it is no translation, because the second theory does not realize
the rule.

The rules of both theories together prove `true`. The colimit of the two lists
of closed theorems does not (`colimit_misses`). A rule that no closed theorem
of its own stage uses is lost when only the theorems are carried on.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory.Controls

open _root_.CategoryTheory

def early : InferenceTheory.{0} where
  Judgment := Bool
  rule x ps := x = true ∧ ps = [false]

def late : InferenceTheory.{0} where
  Judgment := Bool
  rule x ps := x = false ∧ ps = []

/-- Both sets of rules on the same judgments. -/
def together : InferenceTheory.{0} where
  Judgment := Bool
  rule x ps := early.rule x ps ∨ late.rule x ps

theorem together_proves : together.Holds true := by
  refine .infer (S := together) (ps := [false]) (.inl ⟨rfl,rfl⟩) ?_
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact .infer (S := together) (ps := []) (.inr ⟨rfl,rfl⟩) (by simp)

theorem early_empty {x : early.Judgment} (h : early.Derives (fun _ => False) x) : False := by
  induction h with
  | hyp h => exact h
  | infer r _ ih =>
    obtain ⟨_,rfl⟩ := r
    exact ih false (List.mem_singleton.mpr rfl)

theorem late_only {x : late.Judgment} (h : late.Derives (fun _ => False) x) :
    x = (false : Bool) := by
  cases h with
  | hyp h => exact h.elim
  | infer r _ => exact r.1

/-- The identity preserves all closed theorems of the first stage. -/
def step : early.facts ⟶ late.facts :=
  ofFacts (S := early) (T := late) (fun x => x) (fun _ h => (early_empty h).elim)

abbrev lists : ComposableArrows InferenceTheory.{0} 1 := .mk₁ step

/-- The colimit of the lists of closed theorems does not prove `true`. -/
theorem colimit_misses :
    ¬ (ambient lists).Holds (inject lists (0 : Fin 2) (show (lists.obj 0).Judgment from (true : Bool))) := by
  intro h
  obtain ⟨j,f,h⟩ := (holds_iff lists _).mp h
  fin_cases j
  · have eq : f = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
    subst eq
    rw [show lists.map (𝟙 (0 : Fin 2)) = 𝟙 _ from lists.map_id _] at h
    exact early_empty ((facts_iff early true).mp h)
  · have : (true : Bool) = false := late_only ((facts_iff late true).mp h)
    contradiction

/-- The identity is no translation of the rules, so there is no colimit of the
two calculi along it. -/
theorem no_translation : ¬ ∃ f : Translation early late, f.map = fun x => x := by
  rintro ⟨f,same⟩
  have h := f.realize (x := true) (ps := [false]) ⟨rfl,rfl⟩ (Γ := fun _ => False) (by
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    rw [same]
    exact .infer (S := late) (ps := []) ⟨rfl,rfl⟩ (by simp))
  rw [same] at h
  exact absurd (late_only h) (by simp)

end Mettapedia.GSLT.InferenceTheory.Controls
