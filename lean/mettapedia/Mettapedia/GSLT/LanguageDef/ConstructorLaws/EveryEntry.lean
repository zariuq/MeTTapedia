module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.EveryStep

/-!
# Every entry of the list is a step

Each entry of `Laws.nexts` is made by a step of the definition up to the laws, at its ends and in its conditions
(`step_of_nexts`). A rewrite of a part of a collection is a step of the whole by the congruence of the collection
(`frame_fires`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open LayeredDefinition (asked)
open RestMatching (restSplice_top)

section Complete

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

/-! ## Nothing is wrong -/

theorem StepUpTo.succ : ∀ {fuel : ℕ} {first second : Pattern}, StepUpTo base language laws fuel first second →
    StepUpTo base language laws (fuel + 1) first second
  | 0, _, _, step => step.elim
  | _ + 1, _, _, step => by
      obtain ⟨rewrite, listed, source, found, values, start, matched, holds, done⟩ := step
      exact ⟨rewrite, listed, source, found, values, start, matched, holds.mono fun _ _ => StepUpTo.succ, done⟩

theorem StepUpTo.more {fuel more : ℕ} (less : fuel ≤ more) {first second : Pattern}
    (step : StepUpTo base language laws fuel first second) : StepUpTo base language laws more first second := by
  induction less with
  | refl => exact step
  | step _ earlier => exact earlier.succ

/-- A step up to the laws depends only on the canonical forms of its ends. -/
theorem StepUpTo.congr {fuel : ℕ} {first second other last : Pattern}
    (one : laws.canonical first = laws.canonical other) (two : laws.canonical second = laws.canonical last)
    (step : StepUpTo base language laws fuel first second) :
    StepUpTo base language laws fuel other last := by
  cases fuel with
  | zero => exact step
  | succ fuel =>
    obtain ⟨rewrite, listed, source, found, values, start, matched, holds, done⟩ := step
    exact ⟨rewrite, listed, source, found, values, start.trans one, matched, holds, done.trans two⟩

/-- What a rewrite makes of a term by the list is made by a step up to the laws. -/
theorem step_of_results (readable : Readable base language laws) {rewrite : RewriteRule}
    (listed : rewrite ∈ language.rewrites) {next : Pattern → List Pattern}
    (sound : ∀ {term made : Pattern}, Settled laws term → made ∈ next term →
      laws.canonical made = made ∧ ∃ fuel, StepUpTo base language laws fuel term made)
    {term made : Pattern} (settled : Settled laws term)
    (found : made ∈ laws.results base language next rewrite term) :
    ∃ fuel, StepUpTo base language laws fuel term made := by
  obtain ⟨_, plain, _, facts⟩ := reads_facts (readable.reads rewrite listed)
  obtain ⟨bindings, matched, values, holds, rfl⟩ := mem_results.mp found
  obtain ⟨origin, matched, same⟩ := match_of_matchModulo readable.unordered settled plain matched
  have all : ∀ {conditions : List Premise} {first last : Bindings}, (∀ condition ∈ conditions,
      condition ∈ rewrite.premises) → last ∈ laws.holding base language next conditions first →
        ∃ fuel, Holds base language (StepUpTo base language laws fuel) first conditions last := by
    intro conditions
    induction conditions with
    | nil =>
      intro first last _ holds
      simp only [Laws.holding, List.mem_singleton] at holds
      subst holds
      exact ⟨0, .nil _⟩
    | cons condition conditions later =>
      intro first last inside holds
      obtain ⟨middle, how, rest⟩ := mem_holding.mp holds
      obtain ⟨fuel, rest⟩ := later (fun other known => inside other (List.mem_cons_of_mem _ known)) rest
      rcases how with ⟨source, target, shape, term, there, more, matched, merged⟩ | ⟨outside, answer⟩
      · obtain ⟨own, depth, step⟩ := sound (settled_canonical _) there
        obtain ⟨_, _, plain⟩ := (facts condition (inside condition List.mem_cons_self)).1 _ _ shape
        obtain ⟨end', fits, same⟩ :=
          match_of_matchModulo readable.unordered (own ▸ settled_canonical term) plain matched
        have step : StepUpTo base language laws depth (applyBindings first source) end' :=
          step.congr (canonical_canonical _) (own.trans same.symm)
        exact ⟨max depth fuel, .go shape (step.more (le_max_left _ _)) fits merged
          (rest.mono fun _ _ step => step.more (le_max_right _ _))⟩
      · exact ⟨fuel, .ask outside answer rest⟩
  obtain ⟨fuel, holds⟩ := all (fun _ inside => inside) holds
  exact ⟨fuel + 1, rewrite, listed, origin, bindings, values, by rw [same, settled.canonical_eq], matched, holds,
    (canonical_canonical _).symm⟩

/-- **A step of one member is a step of the collection**, by its congruence. -/
theorem frame_fires (unordered : laws.kind ≠ .vec) {rewrite : RewriteRule} (frame : laws.frame rewrite = true)
    {step : Pattern → Pattern → Prop} {term next : Pattern} (go : step term next) (others : List Pattern) :
    ∃ found values, MatchRel rewrite.left (laws.whole (term :: others)) found ∧
      Holds base language step found rewrite.premises values ∧
        applyRuleBindings rewrite values = laws.whole (next :: others) := by
  obtain ⟨from', to', rest, premises, left, right, one, two, three⟩ := frame_facts frame
  have apart : (from' == rest) = false := by simpa using two
  have apart' : (to' == rest) = false := by simpa using three
  have apart'' : (from' == to') = false := by simpa using one
  have elsewhere : (rest == from') = false := by simpa using two.symm
  have elsewhere' : (rest == to') = false := by simpa using three.symm
  refine ⟨[(rest, laws.whole others), (from', term)], [(to', next), (rest, laws.whole others), (from', term)],
    ?_, ?_, ?_⟩
  · rw [left]
    exact .collection unordered (.cons 0 (by simp) .fvar .nilRest (by simp [mergeBindings, apart]))
  · rw [premises]
    refine .go (next := next) (more := [(to', next)]) rfl ?_ .fvar (by simp [mergeBindings, elsewhere', apart''])
      (.nil _)
    simpa [applyBindings, elsewhere] using go
  · rw [applyRuleBindings, right]
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, List.map_cons, List.map_nil]
    have value : applyBindingsScoped rewrite.left [(to', next), (rest, laws.whole others), (from', term)] 0
        (.fvar to') = next := by
      rw [applyBindingsScoped_fvar_zero]; simp [applyBindings]
    simp only [applyBindingsScoped] at value
    rw [value, restSplice_top (others := others) (by simp [apart'])]
    rfl

/-- **Every entry of the list is made by a step up to the laws.** -/
theorem step_of_nexts (readable : Readable base language laws) : ∀ (fuel : ℕ) {term made : Pattern},
    Settled laws term → made ∈ laws.nexts base language fuel term →
      laws.canonical made = made ∧ ∃ depth, StepUpTo base language laws depth term made
  | 0, _, _, _, found => absurd found List.not_mem_nil
  | fuel + 1, term, made, settled, found => by
      refine ⟨nexts_canonical found, ?_⟩
      have sound : ∀ {term made : Pattern}, Settled laws term → made ∈ laws.nexts base language fuel term →
          laws.canonical made = made ∧ ∃ depth, StepUpTo base language laws depth term made :=
        fun settled found => step_of_nexts readable fuel settled found
      obtain ⟨rewrite, listed, _, here | ⟨⟨framed, known, frame⟩, part, others, division, _, result, there, rfl⟩⟩ :=
        mem_nexts.mp found
      · exact step_of_results readable listed sound settled here
      · obtain ⟨inside, inside', sorted, _, whole⟩ := mem_divisions.mp division
        have alone : ∀ member ∈ laws.members term, laws.members member = [member] := members_alone _ _ term
        have partAlone : ∀ member ∈ part, laws.members member = [member] := fun member found =>
          alone member (inside.subset found)
        have partSettled := settled_compose (fun member found => settled.members member (inside.subset found)) partAlone
          sorted
        obtain ⟨depth, step⟩ := step_of_results readable listed sound partSettled there
        obtain ⟨bindings, values, matched, holds, made⟩ := frame_fires (base := base) (language := language)
          readable.unordered frame step others
        refine ⟨depth + 1, framed, known, _, bindings, values, ?_, matched, holds, by
          rw [made, canonical_canonical]⟩
        rw [canonical_beside, partSettled.canonical_eq, members_compose partAlone,
          members_settled (fun member found => settled.members member (inside'.subset found))
            fun member found => alone member (inside'.subset found), whole, settled.canonical_eq]
        conv_rhs => rw [← settled.sorted, settled.arrange_members]

end Complete

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
