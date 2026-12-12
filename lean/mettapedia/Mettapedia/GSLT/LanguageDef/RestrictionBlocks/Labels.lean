module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Completeness

/-!
# The constructors a pattern applies

`labels P` lists every constructor applied anywhere in `P`. Renaming bound variables, lifting and closing a free
name keep the labels; instantiating adds at most the labels of what is put in; the components of a pattern's block
apply only labels of the pattern.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars closeFVar instantiateBVarAt instantiateBVar)

mutual
  /-- **The labels of a pattern**: every constructor it applies, anywhere in it. -/
  def labels : Pattern → List String
    | .bvar _ => []
    | .fvar _ => []
    | .apply label arguments => label :: labelsList arguments
    | .lambda _ body => labels body
    | .multiLambda _ _ body => labels body
    | .subst body replacement => labels body ++ labels replacement
    | .collection _ elements _ => labelsList elements

  /-- The labels of a list of patterns. -/
  def labelsList : List Pattern → List String
    | [] => []
    | pattern :: patterns => labels pattern ++ labelsList patterns
end

theorem labelsList_eq_flatMap : ∀ patterns : List Pattern, labelsList patterns = patterns.flatMap labels
  | [] => rfl
  | pattern :: patterns => by
      rw [labelsList, labelsList_eq_flatMap patterns, List.flatMap_cons]

theorem mem_labelsList {label : String} {patterns : List Pattern} :
    label ∈ labelsList patterns ↔ ∃ pattern ∈ patterns, label ∈ labels pattern := by
  rw [labelsList_eq_flatMap, List.mem_flatMap]

/-- A map keeping each member's labels keeps the list's labels. -/
theorem labelsList_map {f : Pattern → Pattern} : ∀ {patterns : List Pattern},
    (∀ pattern ∈ patterns, labels (f pattern) = labels pattern) → labelsList (patterns.map f) = labelsList patterns
  | [], _ => rfl
  | pattern :: patterns, keeps => by
      rw [List.map_cons, labelsList, labelsList, keeps pattern List.mem_cons_self,
        labelsList_map fun other member => keeps other (List.mem_cons_of_mem _ member)]

/-- **Renaming bound variables keeps the labels.** -/
theorem labels_rename (pattern : Pattern) : ∀ relabel : Nat → Nat, labels (rename relabel pattern) = labels pattern := by
  induction pattern using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar _ => intro _; rfl
  | hfvar _ => intro _; rfl
  | happly label arguments ih =>
      intro relabel
      rw [rename_apply, labels, labels, labelsList_map fun argument member => ih argument member relabel]
  | hlambda _ body ih =>
      intro relabel
      rw [rename_lambda, labels, labels, ih]
  | hmultiLambda _ _ body ih =>
      intro relabel
      rw [rename_multiLambda, labels, labels, ih]
  | hsubst body replacement ihBody ihReplacement =>
      intro relabel
      rw [rename_subst, labels, labels, ihBody, ihReplacement]
  | hcollection _ elements _ ih =>
      intro relabel
      rw [rename_collection, labels, labels, labelsList_map fun element member => ih element member relabel]

/-- **Lifting keeps the labels.** -/
theorem labels_liftBVars (cutoff shift : Nat) (pattern : Pattern) :
    labels (liftBVars cutoff shift pattern) = labels pattern := by
  rw [liftBVars_eq_rename, labels_rename]

/-- **Closing a free name keeps the labels.** -/
theorem labels_closeFVar (name : String) (pattern : Pattern) :
    ∀ level, labels (closeFVar level name pattern) = labels pattern := by
  induction pattern using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar _ => intro _; simp [closeFVar, labels]
  | hfvar other =>
      intro level
      by_cases same : other = name <;> simp [closeFVar, labels, same]
  | happly label arguments ih =>
      intro level
      simp only [closeFVar]
      rw [labels, labels, labelsList_map fun argument member => ih argument member level]
  | hlambda _ body ih =>
      intro level
      simp only [closeFVar]
      rw [labels, labels, ih]
  | hmultiLambda _ _ body ih =>
      intro level
      simp only [closeFVar]
      rw [labels, labels, ih]
  | hsubst body replacement ihBody ihReplacement =>
      intro level
      simp only [closeFVar]
      rw [labels, labels, ihBody, ihReplacement]
  | hcollection _ elements _ ih =>
      intro level
      simp only [closeFVar]
      rw [labels, labels, labelsList_map fun element member => ih element member level]

/-- **Instantiating adds at most the labels of what is put in.** -/
theorem mem_labels_instantiateBVarAt {label : String} (replacement pattern : Pattern) :
    ∀ depth, label ∈ labels (instantiateBVarAt depth replacement pattern) →
      label ∈ labels pattern ∨ label ∈ labels replacement := by
  induction pattern using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar index =>
      intro depth inside
      simp only [instantiateBVarAt] at inside
      split_ifs at inside
      · simp [labels] at inside
      · rw [labels_liftBVars] at inside
        exact .inr inside
      · simp [labels] at inside
  | hfvar _ => intro _ inside; simp [instantiateBVarAt, labels] at inside
  | happly constructor arguments ih =>
      intro depth inside
      simp only [instantiateBVarAt, labels, List.mem_cons, mem_labelsList, List.mem_map] at inside
      rcases inside with rfl | ⟨_, ⟨argument, member, rfl⟩, inArgument⟩
      · exact .inl (by simp [labels])
      · rcases ih argument member depth inArgument with inside | inside
        · exact .inl (by
            rw [labels, List.mem_cons, mem_labelsList]
            exact .inr ⟨argument, member, inside⟩)
        · exact .inr inside
  | hlambda _ body ih =>
      intro depth inside
      simp only [instantiateBVarAt, labels] at inside
      simpa [labels] using ih (depth + 1) inside
  | hmultiLambda arity _ body ih =>
      intro depth inside
      simp only [instantiateBVarAt, labels] at inside
      simpa [labels] using ih (depth + arity) inside
  | hsubst body replacement' ihBody ihReplacement =>
      intro depth inside
      simp only [instantiateBVarAt, labels, List.mem_append] at inside
      rcases inside with inside | inside
      · rcases ihBody (depth + 1) inside with inside | inside
        · exact .inl (by simp [labels, inside])
        · exact .inr inside
      · rcases ihReplacement depth inside with inside | inside
        · exact .inl (by simp [labels, inside])
        · exact .inr inside
  | hcollection _ elements _ ih =>
      intro depth inside
      simp only [instantiateBVarAt, labels, mem_labelsList, List.mem_map] at inside
      obtain ⟨_, ⟨element, member, rfl⟩, inElement⟩ := inside
      rcases ih element member depth inElement with inside | inside
      · exact .inl (by
          rw [labels, mem_labelsList]
          exact ⟨element, member, inside⟩)
      · exact .inr inside

/-! ## The labels of a block's components -/

/-- The components of two blocks side by side apply the labels of the blocks' components. -/
theorem labels_par {first second : Prenex} {component : Pattern} (member : component ∈ (first.par second).components) :
    ∃ original ∈ first.components ++ second.components, labels component = labels original := by
  simp only [Prenex.par, List.mem_append, List.mem_map] at member
  rcases member with ⟨original, inFirst, rfl⟩ | ⟨original, inSecond, rfl⟩
  · exact ⟨original, List.mem_append_left _ inFirst, labels_liftBVars _ _ _⟩
  · exact ⟨original, List.mem_append_right _ inSecond, labels_liftBVars _ _ _⟩

theorem labels_close {form : Prenex} {component : Pattern} (member : component ∈ form.close.components) :
    ∃ original ∈ form.components, labels component = labels original := by
  obtain ⟨count, components⟩ := form
  simp only [Prenex.close] at member
  split_ifs at member
  · exact ⟨component, member, rfl⟩
  · obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
    exact ⟨original, inComponents, labels_rename _ _⟩

mutual
  /-- **The components of a pattern's block apply only labels of the pattern.** -/
  theorem labels_decompose (block : Block) (pattern : Pattern) :
      ∀ component ∈ (decompose block pattern).components, ∀ label ∈ labels component, label ∈ labels pattern := by
    by_cases isNil : pattern = .apply block.unit []
    · subst isNil
      rw [decompose_unit]
      intro _ member
      simp [Prenex.nil] at member
    by_cases isRestriction : ∃ binder body, pattern = .apply block.restrict [.lambda binder body]
    · obtain ⟨binder, body, rfl⟩ := isRestriction
      rw [decompose_restrict]
      intro component member label inside
      obtain ⟨original, inOriginal, same⟩ := labels_close member
      rw [same] at inside
      have inBody := labels_decompose block body original inOriginal label inside
      simp [labels, labelsList, inBody]
    by_cases isBag : ∃ elements, pattern = .collection .hashBag elements none
    · obtain ⟨elements, rfl⟩ := isBag
      rw [decompose_bag]
      intro component member label inside
      have inElements := labels_decomposeList block elements component member label inside
      rw [labels]
      exact inElements
    by_cases isEmptyCandidate : ∃ label argument, pattern = .apply label [argument] ∧ label ∈ block.emptyUnits
    · obtain ⟨label, argument, rfl, -⟩ := isEmptyCandidate
      rw [decompose_multiset (fun binder body equal => isRestriction ⟨binder, body, equal⟩)]
      split_ifs
      · intro _ member
        simp [Prenex.nil] at member
      · intro component member
        simp only [Prenex.atom, List.mem_singleton] at member
        subst member
        exact fun _ inside => inside
    rw [decompose_atom isNil (fun binder body equal => isRestriction ⟨binder, body, equal⟩)
      (fun elements equal => isBag ⟨elements, equal⟩)
      (fun label argument equal listed => isEmptyCandidate ⟨label, argument, equal, listed⟩)]
    intro component member
    simp only [Prenex.atom, List.mem_singleton] at member
    subst member
    exact fun _ inside => inside
  termination_by sizeOf pattern
  decreasing_by all_goals sizeOf_pattern_dec

  /-- The components of the blocks of a list apply only labels of its members. -/
  theorem labels_decomposeList (block : Block) (elements : List Pattern) :
      ∀ component ∈ (decomposeList block elements).components, ∀ label ∈ labels component,
        label ∈ labelsList elements := by
    match elements with
    | [] =>
        intro _ member
        simp [decomposeList, Prenex.nil] at member
    | element :: elements =>
        intro component member label inside
        rw [decomposeList] at member
        obtain ⟨original, inOriginal, same⟩ := labels_par member
        rw [same] at inside
        rw [labelsList, List.mem_append]
        rcases List.mem_append.mp inOriginal with inFirst | inSecond
        · exact .inl (labels_decompose block element original inFirst label inside)
        · exact .inr (labels_decomposeList block elements original inSecond label inside)
  termination_by sizeOf elements
  decreasing_by all_goals sizeOf_pattern_dec
end

#print axioms labels_rename
#print axioms labels_closeFVar
#print axioms mem_labels_instantiateBVarAt
#print axioms labels_decompose

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks
