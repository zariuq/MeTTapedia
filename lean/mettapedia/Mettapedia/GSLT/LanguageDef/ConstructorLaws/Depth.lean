module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.EveryStep
public import Mettapedia.OSLF.MeTTaIL.PatternTreeSize

/-!
# How deep the list has to go

If each condition of a rewrite asks for a step of what an unknown inside the left side stands for, as in
`if P ~> Q then n[P] ~> n[Q]`, conditions are nested less deeply than the term is large. Then the list is complete at a
depth that is computed from the term (`nexts_bound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.PatternTreeSize (nodes listNodes nodes_positive member_nodes_le)
open LayeredDefinition (Local asked)

section Complete

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

/-! ## It ends -/

theorem listNodes_sublist {part terms : List Pattern} (inside : part.Sublist terms) :
    listNodes part ≤ listNodes terms := by
  induction inside with
  | slnil => exact le_rfl
  | cons _ _ earlier => simp only [listNodes]; omega
  | cons_cons _ _ earlier => simp only [listNodes]; omega

/-- A part of a collection is not larger than the whole. -/
theorem nodes_compose_le {part terms : List Pattern} (inside : part.Sublist terms) :
    nodes (laws.compose part) ≤ nodes (laws.compose terms) := by
  match part with
  | [] =>
    have one : nodes (laws.compose []) = 1 := by
      unfold Laws.compose
      cases laws.unit <;> simp [nodes, listNodes]
    rw [one]
    exact nodes_positive _
  | [term] =>
    match terms with
    | [] => exact absurd (inside.subset List.mem_cons_self) List.not_mem_nil
    | [other] => rw [List.mem_singleton.mp (inside.subset List.mem_cons_self)]
    | first :: second :: rest =>
      have small := member_nodes_le (inside.subset (List.mem_cons_self (a := term) (l := [])))
      simp only [Laws.compose, nodes]
      omega
  | first :: second :: rest =>
    have length := inside.length_le
    match terms with
    | [] | [_] => simp at length
    | _ :: _ :: _ =>
      have small := listNodes_sublist inside
      simp only [Laws.compose, nodes]
      omega

namespace Laws

variable (laws : Laws)

mutual
  /-- **The unknown stands in the form**, below no constructor that a law takes away. -/
  def holdsName (name : String) : Pattern → Bool
    | .fvar other => other = name
    | .apply label arguments => laws.cancels.all (fun pair => pair.1 ≠ label) && holdsNameList name arguments
    | .lambda _ body | .multiLambda _ _ body => holdsName name body
    | .collection _ forms _ => holdsNameList name forms
    | _ => false

  def holdsNameList (name : String) : List Pattern → Bool
    | [] => false
    | form :: forms => holdsName name form || holdsNameList name forms
end

mutual
  /-- **The unknown stands inside the form**: below a constructor or a binder. -/
  def within (name : String) : Pattern → Bool
    | .apply label arguments => laws.cancels.all (fun pair => pair.1 ≠ label) && laws.holdsNameList name arguments
    | .lambda _ body | .multiLambda _ _ body => laws.holdsName name body
    | .collection _ forms _ => withinList name forms
    | _ => false

  def withinList (name : String) : List Pattern → Bool
    | [] => false
    | form :: forms => within name form || withinList name forms
end

/-- **Each condition asks for a step of what an unknown inside the left side stands for**, as in
`if P ~> Q then n[P] ~> n[Q]`. -/
def descends (rewrite : RewriteRule) : Bool :=
  rewrite.premises.all fun condition => match stepOf? condition with
    | some (.fvar name, _) => laws.within name rewrite.left
    | some _ => false
    | none => true

end Laws

/-- **The value of an unknown is not larger than the term**, and smaller if the unknown stands inside the form. -/
theorem small_of_matchModulo {name : String} {form : Pattern} : ∀ {term : Pattern} {found : Bindings},
    Settled laws term → found ∈ laws.matchModulo form term →
      (laws.holdsName name form = true → ∃ value, found.find? (·.1 == name) = some (name, value) ∧
        Settled laws value ∧ nodes value ≤ nodes term) ∧
      (laws.within name form = true → ∃ value, found.find? (·.1 == name) = some (name, value) ∧
        Settled laws value ∧ nodes value < nodes term) := by
  induction form using Pattern.inductionOn with
  | hbvar _ => exact fun _ _ => ⟨fun known => by simp [Laws.holdsName] at known, fun known => by
      simp [Laws.within] at known⟩
  | hfvar other =>
    intro term found settled matched
    refine ⟨fun known => ?_, fun known => by simp [Laws.within] at known⟩
    simp only [Laws.holdsName, decide_eq_true_eq] at known
    subst known
    simp only [Laws.matchModulo, List.mem_singleton] at matched
    subst matched
    exact ⟨term, by simp, settled, le_rfl⟩
  | happly label arguments each =>
    intro term found settled matched
    have strict : (laws.cancels.all (fun pair => pair.1 ≠ label) && laws.holdsNameList name arguments) = true →
        ∃ value, found.find? (·.1 == name) = some (name, value) ∧ Settled laws value ∧ nodes value < nodes term := by
      intro known
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at known
      obtain ⟨free, known⟩ := known
      have all : ∀ {parts : List Pattern} {found : Bindings}, (∀ part ∈ parts, Settled laws part) →
          found ∈ laws.matchAll arguments parts → ∃ value, found.find? (·.1 == name) = some (name, value) ∧
            Settled laws value ∧ nodes value ≤ listNodes parts := by
        clear matched found settled term
        induction arguments with
        | nil => cases known
        | cons argument arguments later =>
          intro parts found settled matched
          cases parts with
          | nil => simp [Laws.matchAll] at matched
          | cons part parts =>
            obtain ⟨one, here, two, rest, merged⟩ := mem_matchAll.mp matched
            simp only [Laws.holdsNameList, Bool.or_eq_true] at known
            simp only [listNodes]
            rcases known with known | known
            · obtain ⟨value, there, own, small⟩ :=
                (each argument List.mem_cons_self (settled _ List.mem_cons_self) here).1 known
              exact ⟨value, mergeBindings_subsumed_left merged there, own, by omega⟩
            · obtain ⟨value, there, own, small⟩ :=
                later (fun other inside {_ _} => each other (List.mem_cons_of_mem _ inside)) known
                  (fun other inside => settled other (List.mem_cons_of_mem _ inside)) rest
              exact ⟨value, mergeBindings_subsumed_right merged there, own, by omega⟩
      simp only [Laws.matchModulo, List.mem_append, List.mem_flatMap] at matched
      rcases matched with matched | ⟨pair, inside, matched⟩
      · split at matched
        · split at matched
          · cases settled with
            | apply _ settled _ =>
              obtain ⟨value, there, own, small⟩ := all settled matched
              exact ⟨value, there, own, by simp only [nodes]; omega⟩
          · cases matched
        · cases matched
      · split at matched
        · rename_i both; exact absurd both.1 (free pair inside)
        · cases matched
    refine ⟨fun known => ?_, fun known => strict (by simpa only [Laws.within] using known)⟩
    obtain ⟨value, there, own, small⟩ := strict (by simpa only [Laws.holdsName] using known)
    exact ⟨value, there, own, small.le⟩
  | hlambda _ body inner =>
    intro term found settled matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · cases settled with
      | lambda _ settled =>
        have strict := (inner settled matched).1
        simp only [Laws.holdsName, Laws.within, nodes]
        exact ⟨fun known => (strict known).imp fun _ all => ⟨all.1, all.2.1, by omega⟩,
          fun known => (strict known).imp fun _ all => ⟨all.1, all.2.1, by omega⟩⟩
    · cases matched
  | hmultiLambda _ _ body inner =>
    intro term found settled matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · split at matched
      · cases settled with
        | multiLambda _ _ settled =>
          have strict := (inner settled matched).1
          simp only [Laws.holdsName, Laws.within, nodes]
          exact ⟨fun known => (strict known).imp fun _ all => ⟨all.1, all.2.1, by omega⟩,
            fun known => (strict known).imp fun _ all => ⟨all.1, all.2.1, by omega⟩⟩
      · cases matched
    · cases matched
  | hsubst _ _ _ _ => intro _ _ _ matched; simp [Laws.matchModulo] at matched
  | hcollection kind forms rest each =>
    intro term found settled matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · have members : ∀ {terms : List Pattern} {found : Bindings}, (∀ term ∈ terms, Settled laws term) →
          (∀ term ∈ terms, laws.members term = [term]) → found ∈ laws.matchMembers forms rest terms →
            (laws.holdsNameList name forms = true → ∃ value, found.find? (·.1 == name) = some (name, value) ∧
              Settled laws value ∧ nodes value ≤ nodes (laws.compose terms)) ∧
            (laws.withinList name forms = true → ∃ value, found.find? (·.1 == name) = some (name, value) ∧
              Settled laws value ∧ nodes value < nodes (laws.compose terms)) := by
        clear matched found settled term
        induction forms with
        | nil => exact fun _ _ _ => ⟨fun known => (by cases known), fun known => (by cases known)⟩
        | cons form forms later =>
          intro terms found settled alone matched
          obtain ⟨part, others, division, one, here, two, rest, merged⟩ := mem_matchMembers.mp matched
          obtain ⟨inside, inside', sorted, _, _⟩ := mem_divisions.mp division
          have first := nodes_compose_le (laws := laws) inside
          have second := nodes_compose_le (laws := laws) inside'
          have partSettled := settled_compose (fun term known => settled term (inside.subset known))
            (fun term known => alone term (inside.subset known)) sorted
          have here := each form List.mem_cons_self partSettled here
          have rest := later (fun other inside {_ _} => each other (List.mem_cons_of_mem _ inside))
            (fun term known => settled term (inside'.subset known))
            (fun term known => alone term (inside'.subset known)) rest
          simp only [Laws.holdsNameList, Laws.withinList, Bool.or_eq_true]
          constructor
          · rintro (known | known)
            · obtain ⟨value, there, own, small⟩ := here.1 known
              exact ⟨value, mergeBindings_subsumed_left merged there, own, by omega⟩
            · obtain ⟨value, there, own, small⟩ := rest.1 known
              exact ⟨value, mergeBindings_subsumed_right merged there, own, by omega⟩
          · rintro (known | known)
            · obtain ⟨value, there, own, small⟩ := here.2 known
              exact ⟨value, mergeBindings_subsumed_left merged there, own, by omega⟩
            · obtain ⟨value, there, own, small⟩ := rest.2 known
              exact ⟨value, mergeBindings_subsumed_right merged there, own, by omega⟩
      have all := members settled.members (members_alone _ _ term) matched
      have whole := settled.sorted
      rw [settled.arrange_members] at whole
      rw [whole] at all
      simpa only [Laws.holdsName, Laws.within] using all
    · cases matched

/-- **Conditions that ask for steps of smaller terms** need no more depth than these terms are large. -/
theorem holding_bound (answers : Local base) {next other : Pattern → List Pattern} {size : ℕ}
    (enough : ∀ {term : Pattern}, Settled laws term → nodes term ≤ size → next term ⊆ other term) :
    ∀ {conditions : List Premise} {found values : Bindings}, (∀ condition ∈ conditions, ∀ source target,
        stepOf? condition = some (source, target) → ∃ name value, source = .fvar name ∧
          found.find? (·.1 == name) = some (name, value) ∧ Settled laws value ∧ nodes value ≤ size) →
      values ∈ laws.holding base language next conditions found →
        values ∈ laws.holding base language other conditions found
  | [], _, _, _, holds => holds
  | condition :: conditions, found, values, small, holds => by
      obtain ⟨middle, how, later⟩ := mem_holding.mp holds
      have extends' : BindingsExtends found middle := by
        rcases how with ⟨_, _, _, _, _, _, _, merged⟩ | ⟨outside, answer⟩
        · exact fun _ _ known => mergeBindings_subsumed_left merged known
        · exact answers.keeps outside answer
      refine mem_holding.mpr ⟨middle, how.imp ?_ id, holding_bound answers enough
        (fun other known source target shape => ?_) later⟩
      · rintro ⟨source, target, shape, term, there, rest⟩
        obtain ⟨name, value, rfl, known, own, light⟩ := small condition List.mem_cons_self source target shape
        have same : laws.canonical (applyBindings found (.fvar name)) = value := by
          simp [applyBindings, known, own.canonical_eq]
        rw [same] at there
        exact ⟨_, target, shape, term, by rw [same]; exact enough own light there, rest⟩
      · obtain ⟨name, value, same, known, own, light⟩ :=
          small other (List.mem_cons_of_mem _ known) source target shape
        exact ⟨name, value, same, extends' _ _ known, own, light⟩

/-- **The list is complete at the depth of the size of the term**, if the conditions of its rewrites ask only for steps
of what stands inside their left sides. -/
theorem nexts_bound (readable : Readable base language laws)
    (descends : ∀ rewrite ∈ language.rewrites, laws.frame rewrite = false → laws.descends rewrite = true) :
    ∀ (fuel : ℕ) {size : ℕ} {term : Pattern}, Settled laws term → nodes term ≤ size →
      laws.nexts base language fuel term ⊆ laws.nexts base language size term
  | 0, _, _, _, _ => fun _ found => absurd found List.not_mem_nil
  | fuel + 1, 0, term, _, light => absurd (nodes_positive term) (by omega)
  | fuel + 1, size + 1, term, settled, light => by
      -- What a rewrite makes of a term that is not larger needs less depth in its conditions.
      have results : ∀ {rewrite : RewriteRule} {part : Pattern}, rewrite ∈ language.rewrites →
          laws.frame rewrite = false → Settled laws part → nodes part ≤ size + 1 →
            laws.results base language (laws.nexts base language fuel) rewrite part ⊆
              laws.results base language (laws.nexts base language size) rewrite part := by
        intro rewrite part listed plain settled light made found
        obtain ⟨bindings, matched, values, holds, same⟩ := mem_results.mp found
        refine mem_results.mpr ⟨bindings, matched, values, holding_bound readable.answers
          (nexts_bound readable descends fuel) (fun condition inside source target shape => ?_) holds, same⟩
        have here := List.all_eq_true.mp (descends rewrite listed plain) condition inside
        rw [shape] at here
        cases source with
        | fvar name =>
          obtain ⟨value, known, own, small⟩ := (small_of_matchModulo settled matched).2 here
          exact ⟨name, value, rfl, known, own, by omega⟩
        | _ => cases here
      intro made found
      obtain ⟨rewrite, listed, plain, how⟩ := mem_nexts.mp found
      refine mem_nexts.mpr ⟨rewrite, listed, plain, how.imp (results listed plain settled light ·) ?_⟩
      rintro ⟨context, part, others, division, asked, result, there, same⟩
      obtain ⟨inside, _, sorted, _, _⟩ := mem_divisions.mp division
      have small := nodes_compose_le (laws := laws) inside
      have whole := settled.sorted
      rw [settled.arrange_members] at whole
      rw [whole] at small
      have partSettled := settled_compose (fun member known => settled.members member (inside.subset known))
        (fun member known => members_alone _ _ term member (inside.subset known)) sorted
      exact ⟨context, part, others, division, asked, result, results listed plain partSettled (small.trans light) there,
        same⟩

end Complete

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
