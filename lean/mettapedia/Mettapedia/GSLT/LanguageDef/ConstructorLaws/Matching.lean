module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Instances

/-!
# Matching up to the laws

A form matches a term up to the laws if it matches some term with the same canonical form. There can be infinitely many
such terms: `@0` is also `@(*(@0))` and `@({0 | 0})`. But the canonical forms of the values are finitely many, and
`Laws.matchModulo` computes them from the canonical form of the term:

* A collection `{l₁ | … | lₙ | ...rest}` is tried with every way to divide the members among its forms and the rest
  (`Laws.divisions`). An unknown can take any number of members, a form that begins with another constructor takes one.
* A form `q(p)`, where `q` cancels `d`, matches the term `x` if `p` matches `d(x)`, because `x` is also `q(d(x))`.
* Everything else is matched as it is written.

Nothing is missed (`matchModulo_of_match`), and each answer is a match of a term with this canonical form
(`match_of_matchModulo`). It is stated for bags and sets, and for forms without collections of another kind.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (arrange arrange_eq_of_presents arrange_mem presents_of_perm Presents)
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (sortLex_perm sortLex_pairwise PatternLe)
open CollectionParts (membersOf_collection)

/-! ## Dividing the members of a collection -/

/-- A part of a collection, in its order, is a sublist of the whole in its order. -/
theorem arrange_sublist {kind : CollType} (first second : List Pattern) :
    (arrange kind first).Sublist (arrange kind (first ++ second)) := by
  cases kind with
  | vec => exact List.sublist_append_left _ _
  | hashBag =>
    refine List.sublist_of_subperm_of_pairwise ?_ (sortLex_pairwise first) (sortLex_pairwise _)
    exact ((sortLex_perm first).subperm.trans (List.sublist_append_left _ _).subperm).trans
      (sortLex_perm _).symm.subperm
  | hashSet =>
    refine List.sublist_of_subperm_of_pairwise ?_ ((sortLex_pairwise first).sublist (List.dedup_sublist _))
      ((sortLex_pairwise _).sublist (List.dedup_sublist _))
    exact List.subperm_of_subset (List.nodup_dedup _) fun term inside => (arrange_mem (kind := .hashSet) term).mpr
      (List.mem_append_left _ ((arrange_mem (kind := .hashSet) term).mp inside))

namespace Laws

variable (laws : Laws)

/-- **The ways to divide the members of a collection in two**, each part in its order. In a set a member can be
in both parts. -/
def divisions (terms : List Pattern) : List (List Pattern × List Pattern) :=
  terms.sublists.flatMap fun part => (terms.sublists.filter fun others =>
    decide (arrange laws.kind part = part ∧ arrange laws.kind others = others ∧
      arrange laws.kind (part ++ others) = terms)).map fun others => (part, others)

mutual
  /-- **The matches of a form up to the laws**, with a term in its canonical form: the canonical values of the
  unknowns. -/
  def matchModulo : Pattern → Pattern → List Bindings
    | .bvar index, term => if term = .bvar index then [[]] else []
    | .fvar name, term => [[(name, term)]]
    | .apply label arguments, term =>
        (match term with
          | .apply other parts => if other = label then matchAll arguments parts else []
          | _ => []) ++
        laws.cancels.flatMap fun pair =>
          if pair.1 = label ∧ laws.cancel pair.2 [term] = .apply pair.2 [term] then
            matchAll arguments [.apply pair.2 [term]]
          else []
    | .lambda _ body, term => match term with
        | .lambda _ inner => matchModulo body inner
        | _ => []
    | .multiLambda arity _ body, term => match term with
        | .multiLambda other _ inner => if other = arity then matchModulo body inner else []
        | _ => []
    | .subst _ _, _ => []
    | .collection kind forms rest, term =>
        if kind = laws.kind then matchMembers forms rest (laws.members term) else []

  /-- The arguments one after the other. -/
  def matchAll : List Pattern → List Pattern → List Bindings
    | [], [] => [[]]
    | form :: forms, term :: terms => (matchModulo form term).flatMap fun one =>
        (matchAll forms terms).filterMap fun two => mergeBindings one two
    | _, _ => []

  /-- Each form of a collection takes some of the members, and the rest takes the others. -/
  def matchMembers : List Pattern → Option String → List Pattern → List Bindings
    | [], none, terms => if terms = [] then [[]] else []
    | [], some rest, terms => [[(rest, laws.whole terms)]]
    | form :: forms, rest, terms => (laws.divisions terms).flatMap fun division =>
        (matchModulo form (laws.compose division.1)).flatMap fun one =>
          (matchMembers forms rest division.2).filterMap fun two => mergeBindings one two
end

mutual
  /-- Each collection in the form is of this kind, and nothing is substituted in it. -/
  def plain : Pattern → Bool
    | .bvar _ | .fvar _ => true
    | .apply _ arguments => plainList arguments
    | .lambda _ body | .multiLambda _ _ body => plain body
    | .subst _ _ => false
    | .collection kind forms _ => kind = laws.kind && plainList forms

  def plainList : List Pattern → Bool
    | [] => true
    | form :: forms => plain form && plainList forms
end

end Laws

section Matching

variable {laws : Laws}

theorem plainList_iff : ∀ {forms : List Pattern}, laws.plainList forms = true ↔ ∀ form ∈ forms, laws.plain form = true
  | [] => by simp [Laws.plainList]
  | form :: forms => by simp [Laws.plainList, plainList_iff]

theorem mem_divisions {terms part others : List Pattern} : (part, others) ∈ laws.divisions terms ↔
    part.Sublist terms ∧ others.Sublist terms ∧ arrange laws.kind part = part ∧ arrange laws.kind others = others ∧
      arrange laws.kind (part ++ others) = terms := by
  simp only [Laws.divisions, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_sublists, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, one, _, ⟨two, rest⟩, rfl, rfl⟩
    exact ⟨one, two, rest⟩
  · rintro ⟨one, two, rest⟩
    exact ⟨_, one, _, ⟨two, rest⟩, rfl, rfl⟩

/-- **Two parts of a collection are one of its divisions.** -/
theorem divides (first second : List Pattern) :
    (arrange laws.kind first, arrange laws.kind second) ∈ laws.divisions (arrange laws.kind (first ++ second)) := by
  refine mem_divisions.mpr ⟨arrange_sublist first second, ?_, arrange_arrange _, arrange_arrange _, arrange_append _ _⟩
  cases kind : laws.kind with
  | vec => exact List.sublist_append_right _ _
  | hashBag | hashSet =>
    rw [arrange_eq_of_presents (presents_of_perm (left := first ++ second) rfl List.perm_append_comm)]
    exact arrange_sublist second first

theorem mem_matchAll {form term : Pattern} {forms terms : List Pattern} {found : Bindings} :
    found ∈ laws.matchAll (form :: forms) (term :: terms) ↔ ∃ one ∈ laws.matchModulo form term,
      ∃ two ∈ laws.matchAll forms terms, mergeBindings one two = some found := by
  simp only [Laws.matchAll, List.mem_flatMap, List.mem_filterMap]

theorem mem_matchMembers {form : Pattern} {forms terms : List Pattern} {rest : Option String} {found : Bindings} :
    found ∈ laws.matchMembers (form :: forms) rest terms ↔ ∃ part others, (part, others) ∈ laws.divisions terms ∧
      ∃ one ∈ laws.matchModulo form (laws.compose part), ∃ two ∈ laws.matchMembers forms rest others,
        mergeBindings one two = some found := by
  simp only [Laws.matchMembers, List.mem_flatMap, List.mem_filterMap, Prod.exists]

/-! ## Nothing is missed -/

/-- **Every match of a term is found at its canonical form**, with the canonical values of the unknowns. -/
theorem matchModulo_of_match (unordered : laws.kind ≠ .vec) {rests : List String} {form : Pattern} :
    ∀ {term : Pattern} {found : Bindings}, roles rests form = true → laws.plain form = true → MatchRel form term found →
      laws.shown rests found ∈ laws.matchModulo form (laws.canonical term) := by
  induction form using Pattern.inductionOn with
  | hbvar _ => intro _ _ _ _ matched; cases matched; simp [Laws.matchModulo, Laws.canonical, Laws.shown, mapped]
  | hfvar name =>
    intro _ _ role _ matched
    have role : name ∉ rests := by simpa [roles] using role
    cases matched
    simp [Laws.matchModulo, Laws.shown, mapped, role]
  | happly label arguments each =>
    intro term found role plain matched
    simp only [roles, rolesList_iff] at role
    simp only [Laws.plain, plainList_iff] at plain
    have all : ∀ {parts : List Pattern} {found : Bindings}, MatchArgsRel arguments parts found →
        laws.shown rests found ∈ laws.matchAll arguments (parts.map laws.canonical) := by
      clear matched found term
      induction arguments with
      | nil => intro _ _ matched; cases matched; simp [Laws.matchAll, Laws.shown, mapped]
      | cons argument arguments later =>
        intro _ _ matched
        cases matched with
        | cons here rest merged =>
          rw [List.map_cons, mem_matchAll]
          exact ⟨_, each argument List.mem_cons_self (role _ List.mem_cons_self) (plain _ List.mem_cons_self) here, _,
            later (fun other inside => each other (List.mem_cons_of_mem _ inside))
              (fun other inside => role other (List.mem_cons_of_mem _ inside))
              (fun other inside => plain other (List.mem_cons_of_mem _ inside)) rest, merge_mapped merged⟩
    cases matched with
    | @apply _ parts _ _ matched _ =>
      have all := all matched
      rw [canonical_apply]
      simp only [Laws.matchModulo, List.mem_append, List.mem_flatMap]
      rcases cancel_cases (laws := laws) label (parts.map laws.canonical) with ⟨inner, value, shape, known, made⟩ | made
      · right
        refine ⟨(label, inner), known, ?_⟩
        have settled : Settled laws (.apply inner [value]) := by
          obtain ⟨part, _, same⟩ := List.mem_map.mp (show Pattern.apply inner [value] ∈ parts.map laws.canonical by
            rw [shape]; exact List.mem_singleton_self _)
          exact same ▸ settled_canonical part
        rw [made]
        cases settled with
        | apply _ _ free =>
          simp only [free, and_self, ite_true]
          rwa [shape] at all
      · left
        rw [made]
        simpa using all
  | hlambda _ body inner =>
    intro _ _ role plain matched
    cases matched with
    | lambda matched => simp only [Laws.canonical, Laws.matchModulo]; exact inner role plain matched
  | hmultiLambda _ _ body inner =>
    intro _ _ role plain matched
    cases matched with
    | multiLambda matched =>
      simp only [Laws.canonical, Laws.matchModulo, ite_true]; exact inner role plain matched
  | hsubst _ _ _ _ => intro _ _ _ plain; cases plain
  | hcollection kind forms rest each =>
    intro term found role plain matched
    simp only [roles, Bool.and_eq_true, rolesList_iff] at role
    simp only [Laws.plain, Bool.and_eq_true, decide_eq_true_eq, plainList_iff] at plain
    obtain ⟨rfl, plain⟩ := plain
    obtain ⟨role, last⟩ := role
    have members : ∀ {terms : List Pattern} {found : Bindings}, MatchBagRel forms rest laws.kind terms found →
        laws.shown rests found ∈ laws.matchMembers forms rest
          (arrange laws.kind ((terms.map laws.canonical).flatMap laws.members)) := by
      clear matched term found
      induction forms with
      | nil =>
        intro terms found matched
        cases matched with
        | nilNoRest => simp [Laws.matchMembers, Laws.shown, mapped]
        | @nilRest name =>
          have last : name ∈ rests := by simpa using last
          simp [Laws.matchMembers, Laws.shown, mapped, last, Laws.inside]
      | cons form forms later =>
        intro terms found matched
        cases matched with
        | cons index bound here rest merged =>
          have whole : arrange laws.kind ((terms.map laws.canonical).flatMap laws.members) =
              arrange laws.kind (laws.members (laws.canonical terms[index]) ++
                ((terms.eraseIdx index).map laws.canonical).flatMap laws.members) := by
            refine arrange_eq_of_presents (presents_of_perm (unordered_of_ne unordered) ?_)
            have parts := ((List.getElem_cons_eraseIdx_perm bound).symm.map laws.canonical).flatMap_right laws.members
            simpa only [List.map_cons, List.flatMap_cons] using parts
          rw [whole, mem_matchMembers]
          refine ⟨_, _, divides _ _, _, ?_, _, later (fun other inside => each other (List.mem_cons_of_mem _ inside))
            (fun other inside => plain other (List.mem_cons_of_mem _ inside))
            (fun other inside => role other (List.mem_cons_of_mem _ inside)) rest, merge_mapped merged⟩
          rw [(settled_canonical _).sorted]
          exact each form List.mem_cons_self (role _ List.mem_cons_self) (plain _ List.mem_cons_self) here
    simp only [Laws.matchModulo, ite_true]
    generalize own : laws.kind = kind at matched
    cases matched with
    | collection _ matched =>
      subst own
      rw [members_canonical]
      exact members matched
    | vector _ | vectorRest _ _ => exact absurd own unordered

/-! ## Nothing is wrong -/

/-- The members of a canonical term are in their order. -/
theorem Settled.arrange_members {term : Pattern} (settled : Settled laws term) :
    arrange laws.kind (laws.members term) = laws.members term := by
  conv_rhs => rw [← settled.sorted]
  exact (members_compose fun member inside => members_alone _ _ term member ((arrange_mem _).mp inside)).symm

/-- **Every answer is a match of a term with this canonical form.** -/
theorem match_of_matchModulo (unordered : laws.kind ≠ .vec) {form : Pattern} : ∀ {term : Pattern} {found : Bindings},
    Settled laws term → laws.plain form = true → found ∈ laws.matchModulo form term →
      ∃ origin, MatchRel form origin found ∧ laws.canonical origin = term := by
  induction form using Pattern.inductionOn with
  | hbvar index =>
    intro term found _ _ matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · rename_i same
      obtain rfl := List.mem_singleton.mp matched
      exact ⟨_, .bvar, by rw [same]; rfl⟩
    · cases matched
  | hfvar name =>
    intro term found settled _ matched
    simp only [Laws.matchModulo, List.mem_singleton] at matched
    subst matched
    exact ⟨term, .fvar, settled.canonical_eq⟩
  | happly label arguments each =>
    intro term found settled plain matched
    simp only [Laws.plain, plainList_iff] at plain
    have all : ∀ {parts : List Pattern} {found : Bindings}, (∀ part ∈ parts, Settled laws part) →
        found ∈ laws.matchAll arguments parts →
          ∃ origins, MatchArgsRel arguments origins found ∧ origins.map laws.canonical = parts := by
      clear matched found
      induction arguments with
      | nil =>
        intro parts found _ matched
        cases parts with
        | nil =>
          simp only [Laws.matchAll, List.mem_singleton] at matched
          subst matched
          exact ⟨[], .nil, rfl⟩
        | cons _ _ => simp [Laws.matchAll] at matched
      | cons argument arguments later =>
        intro parts found settled matched
        cases parts with
        | nil => simp [Laws.matchAll] at matched
        | cons part parts =>
          obtain ⟨one, here, two, rest, merged⟩ := mem_matchAll.mp matched
          obtain ⟨origin, first, same⟩ := each argument List.mem_cons_self (settled _ List.mem_cons_self)
            (plain _ List.mem_cons_self) here
          obtain ⟨origins, last, others⟩ := later (fun other inside => each other (List.mem_cons_of_mem _ inside))
            (fun other inside => plain other (List.mem_cons_of_mem _ inside))
            (fun other inside => settled other (List.mem_cons_of_mem _ inside)) rest
          exact ⟨origin :: origins, .cons first last merged, by rw [List.map_cons, same, others]⟩
    simp only [Laws.matchModulo, List.mem_append, List.mem_flatMap] at matched
    rcases matched with matched | ⟨⟨outer, inner⟩, known, matched⟩
    · split at matched
      · rename_i other parts
        split at matched
        · rename_i same
          subst same
          cases settled with
          | apply _ settled free =>
            obtain ⟨origins, matched, same⟩ := all settled matched
            exact ⟨.apply _ origins, .apply matched matched.length_eq, by rw [canonical_apply, same, free]⟩
        · cases matched
      · cases matched
    · split at matched
      · rename_i both
        obtain ⟨rfl, free⟩ := both
        obtain ⟨origins, matched, same⟩ := all (parts := [.apply inner [term]]) (fun part inside => by
          rw [List.mem_singleton.mp inside]
          exact .apply inner (fun part inside => by rw [List.mem_singleton.mp inside]; exact settled) free) matched
        exact ⟨.apply _ origins, .apply matched matched.length_eq, by
          rw [canonical_apply, same]; simp [Laws.cancel, known]⟩
      · cases matched
  | hlambda binder body inner =>
    intro term found settled plain matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · rename_i name _
      cases settled with
      | lambda _ settled =>
        obtain ⟨origin, matched, same⟩ := inner settled plain matched
        exact ⟨.lambda name origin, .lambda matched, by simp only [Laws.canonical, same]⟩
    · cases matched
  | hmultiLambda arity binders body inner =>
    intro term found settled plain matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · rename_i names _
      split at matched
      · rename_i same
        subst same
        cases settled with
        | multiLambda _ _ settled =>
          obtain ⟨origin, matched, same⟩ := inner settled plain matched
          exact ⟨.multiLambda _ names origin, .multiLambda matched, by simp only [Laws.canonical, same]⟩
      · cases matched
    · cases matched
  | hsubst _ _ _ _ => intro _ _ _ plain; cases plain
  | hcollection kind forms rest each =>
    intro term found settled plain matched
    simp only [Laws.plain, Bool.and_eq_true, decide_eq_true_eq, plainList_iff] at plain
    obtain ⟨rfl, plain⟩ := plain
    have members : ∀ {terms : List Pattern} {found : Bindings}, (∀ term ∈ terms, Settled laws term) →
        (∀ term ∈ terms, laws.members term = [term]) → arrange laws.kind terms = terms →
          found ∈ laws.matchMembers forms rest terms → ∃ origins, MatchBagRel forms rest laws.kind origins found ∧
            arrange laws.kind ((origins.map laws.canonical).flatMap laws.members) = terms := by
      clear matched found settled term
      induction forms with
      | nil =>
        intro terms found settled alone sorted matched
        cases rest with
        | none =>
          simp only [Laws.matchMembers] at matched
          split at matched
          · rename_i none
            obtain rfl := List.mem_singleton.mp matched
            exact ⟨[], .nilNoRest, by simp [none]⟩
          · cases matched
        | some rest =>
          simp only [Laws.matchMembers, List.mem_singleton] at matched
          subst matched
          refine ⟨terms, .nilRest, ?_⟩
          rw [(List.map_congr_left fun term inside => (settled term inside).canonical_eq).trans (List.map_id _),
            flatMap_alone alone, sorted]
      | cons form forms later =>
        intro terms found settled alone sorted matched
        obtain ⟨part, others, division, one, here, two, rest, merged⟩ := mem_matchMembers.mp matched
        obtain ⟨inside, inside', sortedPart, sortedOthers, whole⟩ := mem_divisions.mp division
        have partAlone : ∀ term ∈ part, laws.members term = [term] := fun term found => alone term (inside.subset found)
        obtain ⟨origin, first, same⟩ := each form List.mem_cons_self (settled_compose
          (fun term found => settled term (inside.subset found)) partAlone sortedPart) (plain _ List.mem_cons_self) here
        obtain ⟨origins, last, rest⟩ := later (fun other inside => each other (List.mem_cons_of_mem _ inside))
          (fun other inside => plain other (List.mem_cons_of_mem _ inside))
          (fun term found => settled term (inside'.subset found)) (fun term found => alone term (inside'.subset found))
          sortedOthers rest
        refine ⟨origin :: origins, .cons 0 (by simp) first last merged, ?_⟩
        rw [List.map_cons, List.flatMap_cons, same, members_compose partAlone, ← whole, ← rest]
        exact arrange_eq_of_presents (presents_append (Presents.refl _ _) (presents_symm (presents_arrange _)))
    simp only [Laws.matchModulo, ite_true] at matched
    obtain ⟨origins, matched, same⟩ := members settled.members (members_alone _ _ term) settled.arrange_members matched
    refine ⟨.collection laws.kind origins none, .collection unordered matched, ?_⟩
    rw [canonical_own, same, ← settled.arrange_members, settled.sorted]

end Matching

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
