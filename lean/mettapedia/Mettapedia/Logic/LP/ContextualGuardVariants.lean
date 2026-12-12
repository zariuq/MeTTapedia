module

public import Mettapedia.Logic.LP.VariantMatchingEquivalence

/-! A focused guard may refine a term whose variables also occur in a wider
caller context. Grouping on the focused term is exact for that context when
the guard leaves unrelated variables fixed and does not capture their names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ContextualGuardVariants

open UnificationRenaming VariantMatching

variable {σ : LPSignature} [DecidableEq σ.vars]

theorem bindings_agree_of_term_agreement {term : Term σ} {first second : Subst σ}
    (same : first.applyTerm term = second.applyTerm term) : ∀ name ∈ term.freeVars, first name = second name := by
  induction term with
  | var name =>
    intro item atItem
    obtain rfl := Term.mem_freeVars_var.mp atItem
    exact same
  | const constant => exact fun _ member => (Term.not_mem_freeVars_const member).elim
  | app function children ih =>
    intro name member
    obtain ⟨index, atIndex⟩ := Term.mem_freeVars_app.mp member
    simp only [Subst.applyTerm_app, Term.app.injEq, heq_eq_eq, true_and] at same
    exact ih index (congrFun same index) name atIndex

structure Local (focus : Term σ) (context : List (Term σ)) (first second : Subst σ) : Prop where
  firstFixed : ∀ name, Occurs context name → name ∉ focus.freeVars → first name = .var name
  secondFixed : ∀ name, Occurs context name → name ∉ focus.freeVars → second name = .var name
  apart : ∀ name, Occurs context name → name ∉ focus.freeVars →
    name ∉ (first.applyTerm focus).freeVars ∧ name ∉ (second.applyTerm focus).freeVars

private theorem elsewhere {focus : Term σ} {context : List (Term σ)} {first second : Subst σ}
    (locality : Local focus context first second) (name : σ.vars)
    (contextual : Occurs ((focus :: context).map first.applyTerm) name)
    (notFocused : name ∉ (first.applyTerm focus).freeVars) : Occurs context name ∧ name ∉ focus.freeVars := by
  obtain ⟨image, listed, inside⟩ := contextual
  obtain ⟨before, known, rfl⟩ := List.mem_map.mp listed
  obtain ⟨old, inBefore, inImage⟩ := Subst.mem_freeVars_applyTerm.mp inside
  have notInFocus : old ∉ focus.freeVars := by
    intro reached
    exact notFocused (Subst.mem_freeVars_applyTerm.mpr ⟨old, reached, inImage⟩)
  have oldInContext : Occurs context old := by
    rcases List.mem_cons.mp known with rfl | inContext
    · exact (notInFocus inBefore).elim
    · exact ⟨before, inContext, inBefore⟩
  rw [locality.firstFixed old oldInContext notInFocus, Term.mem_freeVars_var] at inImage
  subst name
  exact ⟨oldInContext, notInFocus⟩

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Correlations with already-seen arguments do not require comparing the
whole context when only the current value's support can be refined. This is
the scoped comparison between a direct singleton guard and a grouped guard. -/
theorem focus_iff_context {focus : Term σ} {context : List (Term σ)} {first second : Subst σ}
    (locality : Local focus context first second) :
    VariantBatch [first.applyTerm focus] [second.applyTerm focus] ↔
      VariantBatch ((focus :: context).map first.applyTerm) ((focus :: context).map second.applyTerm) := by
  constructor
  · intro same
    obtain ⟨pairs, paired⟩ := solve_complete _ _ same
    let names := lookup pairs
    have solved := solve_sound _ _ pairs paired
    have focusEq : rename names (first.applyTerm focus) = second.applyTerm focus := by
      simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using solved.2.2
    let renamed : Subst σ := fun item => .var (names item)
    have focusBindings : (Subst.comp renamed first).applyTerm focus = second.applyTerm focus :=
      (Subst.applyTerm_comp renamed first focus).trans focusEq
    refine ⟨names, ?_, ?_⟩
    · apply solve_injective_with_private paired
      intro name inFull outside insideSecond
      simp only [Occurs, List.mem_singleton, exists_eq_left] at outside insideSecond
      obtain ⟨inContext, wasOutside⟩ := elsewhere locality name inFull outside
      exact (locality.apart name inContext wasOutside).2 insideSecond
    · simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro term seen
      change renamed.applyTerm (first.applyTerm term) = second.applyTerm term
      rw [← Subst.applyTerm_comp renamed first]
      apply Subst.applyTerm_congr
      intro name appears
      by_cases inFocus : name ∈ focus.freeVars
      · exact bindings_agree_of_term_agreement focusBindings name inFocus
      · have inContext : Occurs context name := by
          rcases List.mem_cons.mp seen with rfl | later
          · exact (inFocus appears).elim
          · exact ⟨term, later, appears⟩
        have privateName : ¬ Occurs [first.applyTerm focus] name := by
          simpa only [Occurs, List.mem_singleton, exists_eq_left] using (locality.apart name inContext inFocus).1
        rw [show (Subst.comp renamed first) name =
          rename names (first name) from rfl,
          locality.firstFixed name inContext inFocus, locality.secondFixed name inContext inFocus,
          rename_var]
        exact congrArg Term.var (solve_keeps_private paired name privateName)
  · rintro ⟨names, injective, matched⟩
    have visible (name : σ.vars) (present : Occurs [first.applyTerm focus] name) :
        Occurs ((focus :: context).map first.applyTerm) name := by
      obtain ⟨term, atTerm, used⟩ := present
      rw [List.mem_singleton] at atTerm
      subst term
      exact ⟨_, List.mem_cons_self, used⟩
    refine ⟨names, ?_, ?_⟩
    · intro left hl right hr equal
      exact injective (visible left hl) (visible right hr) equal
    · simp only [List.map_cons, List.cons.injEq] at matched
      simp only [List.map_cons, List.map_nil, matched.1]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem reverse_preserves {left right : List (Term σ)} (variant : VariantBatch left right) :
    VariantBatch left.reverse right.reverse := by
  obtain ⟨names, injective, word⟩ := variant
  refine ⟨names, ?_, by simpa only [List.map_reverse] using congrArg List.reverse word⟩
  intro a seenA b seenB equal
  exact injective (by simpa only [Occurs, List.mem_reverse] using seenA)
    (by simpa only [Occurs, List.mem_reverse] using seenB) equal

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem reverse_iff (left right : List (Term σ)) :
    VariantBatch left.reverse right.reverse ↔ VariantBatch left right := by
  exact ⟨fun variant => by simpa only [List.reverse_reverse] using reverse_preserves variant, reverse_preserves⟩

theorem focus_iff_appended_context {focus : Term σ} {context : List (Term σ)} {first second : Subst σ}
    (locality : Local focus context first second) :
    VariantBatch [first.applyTerm focus] [second.applyTerm focus] ↔
      VariantBatch ((context ++ [focus]).map first.applyTerm) ((context ++ [focus]).map second.applyTerm) := by
  have earlier : Local focus context.reverse first second := by
    constructor
    · simpa only [Occurs, List.mem_reverse] using locality.firstFixed
    · simpa only [Occurs, List.mem_reverse] using locality.secondFixed
    · simpa only [Occurs, List.mem_reverse] using locality.apart
  have reverseMap (delta : Subst σ) : ((context ++ [focus]).map delta.applyTerm).reverse =
      ((focus :: context.reverse).map delta.applyTerm) := by
    rw [← List.map_reverse]
    simp
  rw [← reverse_iff ((context ++ [focus]).map first.applyTerm) ((context ++ [focus]).map second.applyTerm),
    reverseMap, reverseMap]
  exact focus_iff_context earlier

end Mettapedia.Logic.LP.ContextualGuardVariants
