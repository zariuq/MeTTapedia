module

public import Mathlib.MeasureTheory.Measure.Map

/-!
# Belief bounds from finitely many measurable choices

The latent experiment may have an arbitrary probability measure. A list of
measurable choices, with a distinguished first choice, gives a nonempty random
finite set of outcomes. For each measurable event there are measurable
selectors attaining the lower and upper probabilities.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.BeliefFunctions

open MeasureTheory

variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

structure MeasurableFocalSet (Z X : Type*) [MeasurableSpace Z] [MeasurableSpace X] where
  first : Z → X
  alternatives : List (Z → X)
  measurable_first : Measurable first
  measurable_alternative : ∀ f ∈ alternatives, Measurable f

namespace MeasurableFocalSet

def hits (focal : MeasurableFocalSet Z X) (event : Set X) : Set Z :=
  {z | focal.first z ∈ event ∨ ∃ f ∈ focal.alternatives, f z ∈ event}

def contained (focal : MeasurableFocalSet Z X) (event : Set X) : Set Z :=
  (focal.hits eventᶜ)ᶜ

def IsSelection (focal : MeasurableFocalSet Z X) (choice : Z → X) : Prop :=
  Measurable choice ∧
    ∀ z, choice z = focal.first z ∨ ∃ f ∈ focal.alternatives, choice z = f z

open scoped Classical in
noncomputable def selectFrom (first : Z → X) (event : Set X) (choices : List (Z → X)) : Z → X :=
  choices.foldr (fun f next z => if f z ∈ event then f z else next z) first

omit [MeasurableSpace Z] [MeasurableSpace X] in
private theorem selectFrom_mem (first : Z → X) (event : Set X) (choices : List (Z → X)) (z : Z) :
    selectFrom first event choices z = first z ∨
      ∃ f ∈ choices, selectFrom first event choices z = f z := by
  classical
  induction choices with
  | nil => exact Or.inl rfl
  | cons f rest ih =>
    by_cases hit : f z ∈ event
    · exact Or.inr ⟨f, by simp, by simp [selectFrom, hit]⟩
    · simpa only [selectFrom, List.foldr_cons, ite_eq_right hit] using
        ih.imp_right (fun ⟨g, mem, eq⟩ => ⟨g, List.mem_cons_of_mem _ mem, eq⟩)

omit [MeasurableSpace Z] [MeasurableSpace X] in
private theorem selectFrom_hit (first : Z → X) (event : Set X) (choices : List (Z → X)) (z : Z) :
    selectFrom first event choices z ∈ event ↔
      first z ∈ event ∨ ∃ f ∈ choices, f z ∈ event := by
  classical
  induction choices with
  | nil => simp [selectFrom]
  | cons f rest ih =>
    by_cases hit : f z ∈ event
    · simp [selectFrom, hit]
    · simpa [selectFrom, hit, List.mem_cons, or_and_right, exists_or] using ih

private theorem measurable_selectFrom (first : Z → X) (event : Set X) (choices : List (Z → X))
    (first_measurable : Measurable first) (event_measurable : MeasurableSet event)
    (choices_measurable : ∀ f ∈ choices, Measurable f) :
    Measurable (selectFrom first event choices) := by
  classical
  induction choices with
  | nil => exact first_measurable
  | cons f rest ih =>
    have hf := choices_measurable f (by simp)
    exact hf.ite (event_measurable.preimage hf)
      (ih fun g mem => choices_measurable g (List.mem_cons_of_mem _ mem))

noncomputable def prefer (focal : MeasurableFocalSet Z X) (event : Set X) : Z → X :=
  selectFrom focal.first event focal.alternatives

theorem prefer_isSelection (focal : MeasurableFocalSet Z X) (event : Set X)
    (measurable : MeasurableSet event) : focal.IsSelection (focal.prefer event) :=
  ⟨measurable_selectFrom _ _ _ focal.measurable_first measurable focal.measurable_alternative,
    selectFrom_mem _ _ _⟩

theorem preimage_prefer (focal : MeasurableFocalSet Z X) (event : Set X) :
    focal.prefer event ⁻¹' event = focal.hits event := by
  ext z
  exact selectFrom_hit _ _ _ z

theorem preimage_prefer_compl (focal : MeasurableFocalSet Z X) (event : Set X) :
    focal.prefer eventᶜ ⁻¹' event = focal.contained event := by
  rw [contained, ← preimage_prefer]
  simp

theorem measure_bounds (focal : MeasurableFocalSet Z X) (source : Measure Z)
    (event : Set X) (measurable : MeasurableSet event) :
    IsLeast {val | ∃ sel, focal.IsSelection sel ∧ (source.map sel) event = val}
        (source (focal.contained event)) ∧
      IsGreatest {val | ∃ sel, focal.IsSelection sel ∧ (source.map sel) event = val}
        (source (focal.hits event)) := by
  have below := focal.prefer_isSelection eventᶜ measurable.compl
  have above := focal.prefer_isSelection event measurable
  constructor
  · refine ⟨⟨_, below, by rw [Measure.map_apply below.1 measurable, preimage_prefer_compl]⟩, ?_⟩
    rintro _ ⟨sel, hsel, rfl⟩
    rw [Measure.map_apply hsel.1 measurable]
    apply measure_mono
    intro z inside
    by_contra outside
    apply inside
    rcases hsel.2 z with same | ⟨f, mem, same⟩
    · exact Or.inl (by simpa [← same] using outside)
    · exact Or.inr ⟨f, mem, by simpa [← same] using outside⟩
  · refine ⟨⟨_, above, by rw [Measure.map_apply above.1 measurable, preimage_prefer]⟩, ?_⟩
    rintro _ ⟨sel, hsel, rfl⟩
    rw [Measure.map_apply hsel.1 measurable]
    apply measure_mono
    intro z inside
    rcases hsel.2 z with same | ⟨f, mem, same⟩
    · exact Or.inl (by simpa [← same] using inside)
    · exact Or.inr ⟨f, mem, by simpa [← same] using inside⟩

def map (focal : MeasurableFocalSet Z X) {f : X → Y} (measurable : Measurable f) :
    MeasurableFocalSet Z Y where
  first := f ∘ focal.first
  alternatives := focal.alternatives.map (f ∘ ·)
  measurable_first := measurable.comp focal.measurable_first
  measurable_alternative _ member := by
    obtain ⟨g, mem, rfl⟩ := List.mem_map.mp member
    exact measurable.comp (focal.measurable_alternative g mem)

theorem hits_map (focal : MeasurableFocalSet Z X) {f : X → Y} (measurable : Measurable f)
    (event : Set Y) : (focal.map measurable).hits event = focal.hits (f ⁻¹' event) := by
  ext z
  simp [map, hits, List.mem_map, Set.mem_preimage]

theorem contained_map (focal : MeasurableFocalSet Z X) {f : X → Y} (measurable : Measurable f)
    (event : Set Y) : (focal.map measurable).contained event = focal.contained (f ⁻¹' event) := by
  rw [contained, contained, hits_map]
  rfl

end MeasurableFocalSet

end Mettapedia.ProbabilityTheory.BeliefFunctions
