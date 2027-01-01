module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Steps

/-!
# Which parts of a collection a rewrite needs

* A rewrite that takes the members of a term together asks for them as a part (`Laws.asks`), or it hands on the rest of
  the collection (`asks_or_passes`): a form that begins with a constructor takes one member, and `n` such forms without
  a rest take `n` members, in a set at most `n`.
* A rewrite that hands on the rest, and names it nowhere else, needs no part: what it makes of some members it also
  makes of more members, and the others stand beside it (`results_beside`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (arrange arrange_eq_of_presents arrange_mem Presents)
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (sortLex_perm)
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (mergeBindings_name_union)
open LayeredDefinition (Local asked conditionNames Alike merge_alike merge_elsewhere)
open CollectionParts (membersOf_unit membersOf_apply)
open RestMatching (without Only merge_with merge_without without_of_absent find_without restSplice_top instance_same)

section Complete

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

/-! ## Which parts are needed -/

/-- What a form with a firm constructor matches is one member. -/
theorem members_of_firm {form term : Pattern} {found : Bindings} (firm : laws.firm form = true)
    (plain : laws.plain form = true) (matched : found ∈ laws.matchModulo form term) : laws.members term = [term] := by
  cases form with
  | bvar index =>
    simp only [Laws.matchModulo] at matched
    split at matched
    · rename_i same; subst same; simp [Laws.members, CollectionParts.membersOf]
    · cases matched
  | fvar _ | subst _ _ => cases firm
  | apply label arguments =>
    simp only [Laws.firm, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at firm
    simp only [Laws.matchModulo, List.mem_append, List.mem_flatMap] at matched
    rcases matched with matched | ⟨pair, known, matched⟩
    · split at matched
      · rename_i other parts
        split at matched
        · rename_i same
          subst same
          refine membersOf_apply ?_
          by_cases none : parts = []
          · subst none
            left
            intro named
            cases arguments with
            | nil => simp [named] at firm
            | cons _ _ => simp [Laws.matchAll] at matched
          · exact .inr none
        · cases matched
      · cases matched
    · split at matched
      · rename_i both; exact absurd both.1 (firm.2 pair known)
      · cases matched
  | lambda _ _ =>
    simp only [Laws.matchModulo] at matched
    split at matched
    · simp [Laws.members, CollectionParts.membersOf]
    · cases matched
  | multiLambda _ _ _ =>
    simp only [Laws.matchModulo] at matched
    split at matched
    · simp [Laws.members, CollectionParts.membersOf]
    · cases matched
  | collection kind _ _ =>
    simp only [Laws.firm, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at firm
    simp only [Laws.plain, Bool.and_eq_true, decide_eq_true_eq] at plain
    exact absurd plain.1 firm

theorem length_arrange (kind : CollType) (terms : List Pattern) : (arrange kind terms).length ≤ terms.length ∧
    (kind ≠ .hashSet → (arrange kind terms).length = terms.length) := by
  cases kind with
  | vec => exact ⟨le_rfl, fun _ => rfl⟩
  | hashBag =>
    have same := (sortLex_perm terms).length_eq
    exact ⟨same.le, fun _ => same⟩
  | hashSet =>
    refine ⟨?_, fun other => absurd rfl other⟩
    exact (List.dedup_sublist _).length_le.trans (sortLex_perm terms).length_eq.le

/-- **Forms with firm constructors take one member each**, and in a set they can take the same one. -/
theorem length_of_firm {forms : List Pattern} : ∀ {terms : List Pattern} {found : Bindings},
    (∀ form ∈ forms, laws.firm form = true) → (∀ form ∈ forms, laws.plain form = true) →
      (∀ term ∈ terms, laws.members term = [term]) → found ∈ laws.matchMembers forms none terms →
        terms.length ≤ forms.length ∧ (laws.kind ≠ .hashSet → terms.length = forms.length) := by
  induction forms with
  | nil =>
    intro terms found _ _ _ matched
    simp only [Laws.matchMembers] at matched
    split at matched
    · rename_i none; subst none; exact ⟨le_rfl, fun _ => rfl⟩
    · cases matched
  | cons form forms later =>
    intro terms found firm plain alone matched
    obtain ⟨part, others, division, one, here, two, rest, _⟩ := mem_matchMembers.mp matched
    obtain ⟨inside, inside', _, _, whole⟩ := mem_divisions.mp division
    have single := members_of_firm (firm _ List.mem_cons_self) (plain _ List.mem_cons_self) here
    rw [members_compose fun term found => alone term (inside.subset found)] at single
    have one : part.length = 1 := by rw [single]; rfl
    have more := later (fun other known => firm other (List.mem_cons_of_mem _ known))
      (fun other known => plain other (List.mem_cons_of_mem _ known))
      (fun term found => alone term (inside'.subset found)) rest
    have length := length_arrange laws.kind (part ++ others)
    rw [whole, List.length_append, one] at length
    simp only [List.length_cons]
    exact ⟨by omega, fun bag => by have := length.2 bag; have := more.2 bag; omega⟩

/-- **A rewrite that takes the members of a term together asks for them as a part, or hands on the rest.** -/
theorem asks_or_passes {rewrite : RewriteRule} {term : Pattern} {found : Bindings}
    (plain : laws.plain rewrite.left = true) (matched : found ∈ laws.matchModulo rewrite.left term) :
    laws.asks rewrite (laws.members term) = true ∨ ∃ takes rest,
      rewrite.left = .collection laws.kind takes (some rest) ∧ laws.passes rewrite takes rest = true := by
  by_cases firm : laws.firm rewrite.left = true
  · left
    rw [Laws.asks, ite_eq_left firm, members_of_firm firm plain matched]
    rfl
  · unfold Laws.asks
    rw [ite_eq_right (fun known => firm known)]
    cases left : rewrite.left with
    | collection kind takes rest =>
      rw [left] at plain matched
      simp only [Laws.plain, Bool.and_eq_true, decide_eq_true_eq, plainList_iff] at plain
      obtain ⟨rfl, plain⟩ := plain
      cases rest with
      | some rest =>
        by_cases passes : laws.passes rewrite takes rest = true
        · exact .inr ⟨takes, rest, rfl, passes⟩
        · left; simpa using passes
      | none =>
        left
        by_cases all : takes.all laws.firm = true
        · simp only [Laws.matchModulo, ite_true] at matched
          have length := length_of_firm (List.all_eq_true.mp all) plain (members_alone _ _ term) matched
          simp only [all, ite_true]
          by_cases set : laws.kind = .hashSet
          · simp [set, length.1]
          · simp [set, length.2 set]
        · simp [all]
    | apply label arguments =>
      left
      cases arguments with
      | nil =>
        by_cases named : laws.unit = some label
        · rw [left] at matched
          simp only [Laws.matchModulo, List.mem_append, List.mem_flatMap] at matched
          have none : laws.members term = [] := by
            rcases matched with matched | ⟨_, _, matched⟩
            · split at matched
              · rename_i other parts
                split at matched
                · rename_i same
                  subst same
                  cases parts with
                  | nil => exact membersOf_unit named
                  | cons _ _ => simp [Laws.matchAll] at matched
                · cases matched
              · cases matched
            · split at matched <;> simp [Laws.matchAll] at matched
          simp [named, none]
        · simp [named]
      | cons _ _ => rfl
    | _ => exact .inl rfl

/-! ## A rest that is handed on -/

/-- The names of an answer occur in the form. -/
theorem names_of_matchModulo {form : Pattern} : ∀ {term : Pattern} {found : Bindings},
    found ∈ laws.matchModulo form term → ∀ entry ∈ found, entry.1 ∈ form.freeFvarNames := by
  have merged : ∀ {one two found : Bindings} {names more : List String}, mergeBindings one two = some found →
      (∀ entry ∈ one, entry.1 ∈ names) → (∀ entry ∈ two, entry.1 ∈ more) →
        ∀ entry ∈ found, entry.1 ∈ names ++ more := by
    intro one two found names more merged first second entry inside
    rcases (mergeBindings_name_union merged entry.1).mp (List.mem_map_of_mem inside) with known | known
    · obtain ⟨other, there, same⟩ := List.mem_map.mp known
      exact List.mem_append_left _ (same ▸ first other there)
    · obtain ⟨other, there, same⟩ := List.mem_map.mp known
      exact List.mem_append_right _ (same ▸ second other there)
  induction form using Pattern.inductionOn with
  | hbvar _ =>
    intro term found matched
    simp only [Laws.matchModulo] at matched
    split at matched
    · rw [List.mem_singleton.mp matched]; exact fun _ inside => absurd inside List.not_mem_nil
    · cases matched
  | hfvar name =>
    intro term found matched
    simp only [Laws.matchModulo, List.mem_singleton] at matched
    subst matched
    intro entry inside
    rw [List.mem_singleton.mp inside]
    simp [Pattern.freeFvarNames]
  | happly label arguments each =>
    intro term found matched
    have all : ∀ {parts : List Pattern} {found : Bindings}, found ∈ laws.matchAll arguments parts →
        ∀ entry ∈ found, entry.1 ∈ arguments.flatMap Pattern.freeFvarNames := by
      clear matched found term
      induction arguments with
      | nil =>
        intro parts found matched
        cases parts with
        | nil =>
          simp only [Laws.matchAll, List.mem_singleton] at matched
          subst matched
          exact fun _ inside => absurd inside List.not_mem_nil
        | cons _ _ => simp [Laws.matchAll] at matched
      | cons argument arguments later =>
        intro parts found matched
        cases parts with
        | nil => simp [Laws.matchAll] at matched
        | cons part parts =>
          obtain ⟨one, here, two, rest, both⟩ := mem_matchAll.mp matched
          rw [List.flatMap_cons]
          exact merged both (each argument List.mem_cons_self here)
            (later (fun other inside {_ _} => each other (List.mem_cons_of_mem _ inside)) rest)
    simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
    simp only [Laws.matchModulo, List.mem_append, List.mem_flatMap] at matched
    rcases matched with matched | ⟨_, _, matched⟩
    · split at matched
      · split at matched
        · exact all matched
        · cases matched
      · cases matched
    · split at matched
      · exact all matched
      · cases matched
  | hlambda _ body inner =>
    intro term found matched
    simp only [Laws.matchModulo] at matched
    simp only [Pattern.freeFvarNames]
    split at matched
    · exact inner matched
    · cases matched
  | hmultiLambda _ _ body inner =>
    intro term found matched
    simp only [Laws.matchModulo] at matched
    simp only [Pattern.freeFvarNames]
    split at matched
    · split at matched
      · exact inner matched
      · cases matched
    · cases matched
  | hsubst _ _ _ _ => intro _ _ matched; simp [Laws.matchModulo] at matched
  | hcollection kind forms rest each =>
    intro term found matched
    have members : ∀ {terms : List Pattern} {found : Bindings}, found ∈ laws.matchMembers forms rest terms →
        ∀ entry ∈ found, entry.1 ∈ forms.flatMap Pattern.freeFvarNames ++ rest.toList := by
      clear matched found term
      induction forms with
      | nil =>
        intro terms found matched
        cases rest with
        | none =>
          simp only [Laws.matchMembers] at matched
          split at matched
          · rw [List.mem_singleton.mp matched]; exact fun _ inside => absurd inside List.not_mem_nil
          · cases matched
        | some rest =>
          simp only [Laws.matchMembers, List.mem_singleton] at matched
          subst matched
          intro entry inside
          rw [List.mem_singleton.mp inside]
          simp
      | cons form forms later =>
        intro terms found matched
        obtain ⟨part, others, _, one, here, two, rest, both⟩ := mem_matchMembers.mp matched
        rw [List.flatMap_cons, List.append_assoc]
        exact merged both (each form List.mem_cons_self here)
          (later (fun other inside {_ _} => each other (List.mem_cons_of_mem _ inside)) rest)
    simp only [Laws.matchModulo] at matched
    split at matched
    · have found := members matched
      intro entry inside
      have here := found entry inside
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
      cases rest <;> simpa using here
    · cases matched

/-- **If the rest is only handed on, more members change nothing but the rest.** -/
theorem matchMembers_beside {rest : String} {takes : List Pattern} : ∀ {terms : List Pattern} {found : Bindings},
    (∀ form ∈ takes, rest ∉ form.freeFvarNames) → found ∈ laws.matchMembers takes (some rest) terms →
      ∃ left : List Pattern, (∀ term ∈ left, term ∈ terms) ∧ found.find? (·.1 == rest) = some (rest, laws.whole left) ∧
        ∀ more : List Pattern, ∃ other ∈ laws.matchMembers takes (some rest) (arrange laws.kind (terms ++ more)),
          without rest other = without rest found ∧
            Only rest (laws.whole (arrange laws.kind (left ++ more))) other ∧
              other.find? (·.1 == rest) = some (rest, laws.whole (arrange laws.kind (left ++ more))) := by
  induction takes with
  | nil =>
    intro terms found _ matched
    simp only [Laws.matchMembers, List.mem_singleton] at matched
    subst matched
    refine ⟨terms, fun _ inside => inside, by simp, fun more => ⟨_, List.mem_singleton_self _, ?_, ?_, by simp⟩⟩
    · simp [without]
    · intro entry inside _
      rw [List.mem_singleton.mp inside]
  | cons form takes later =>
    intro terms found fresh matched
    obtain ⟨part, others, division, one, here, two, last, merged⟩ := mem_matchMembers.mp matched
    obtain ⟨_, inside, sorted, _, whole⟩ := mem_divisions.mp division
    obtain ⟨left, among, value, wider⟩ :=
      later (fun other known => fresh other (List.mem_cons_of_mem _ known)) last
    have absent : ∀ entry ∈ one, entry.1 ≠ rest := fun entry known same =>
      fresh form List.mem_cons_self (same ▸ names_of_matchModulo here entry known)
    refine ⟨left, fun term known => inside.subset (among term known), mergeBindings_subsumed_right merged value,
      fun more => ?_⟩
    obtain ⟨two', last', plain, only, value'⟩ := wider more
    have both := merge_without rest merged
    rw [without_of_absent absent, ← plain, ← without_of_absent absent] at both
    obtain ⟨other, done, same, only'⟩ :=
      merge_with (fun entry known named => absurd named (absent entry known)) only both
    refine ⟨other, mem_matchMembers.mpr ⟨part, _, ?_, one, here, two', last', done⟩, same, only',
      mergeBindings_subsumed_right done value'⟩
    have divided := divides (laws := laws) part (others ++ more)
    rw [sorted] at divided
    have order : arrange laws.kind (part ++ (others ++ more)) = arrange laws.kind (terms ++ more) := by
      refine arrange_eq_of_presents ?_
      rw [← List.append_assoc, ← whole]
      exact presents_append (presents_symm (presents_arrange _)) (Presents.refl _ _)
    rwa [order] at divided

theorem stepOf_names {condition : Premise} {source target : Pattern}
    (shape : stepOf? condition = some (source, target)) :
    conditionNames condition = source.freeFvarNames ++ target.freeFvarNames := by
  cases condition with
  | congruence _ _ =>
    simp only [stepOf?, Option.some.injEq, Prod.mk.injEq] at shape
    obtain ⟨rfl, rfl⟩ := shape
    rfl
  | scopedStep step =>
    simp only [stepOf?] at shape
    split at shape
    · simp only [Option.some.injEq, Prod.mk.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      rfl
    · cases shape
  | _ => cases shape

/-- Conditions are answered alike for values that differ only in names that they do not mention. -/
theorem holding_alike (answers : Local base) {next : Pattern → List Pattern} {away : String → Prop} :
    ∀ {conditions : List Premise} {found others values : Bindings},
      (∀ condition ∈ conditions, ∀ name ∈ conditionNames condition, ¬ away name) → Alike away found others →
        values ∈ laws.holding base language next conditions found →
          ∃ result ∈ laws.holding base language next conditions others, Alike away values result
  | [], _, others, _, _, alike, holds => by
      simp only [Laws.holding, List.mem_singleton] at holds
      subst holds
      exact ⟨others, by simp [Laws.holding], alike⟩
  | condition :: conditions, found, others, values, names, alike, holds => by
      obtain ⟨middle, how, later⟩ := mem_holding.mp holds
      have here := names condition List.mem_cons_self
      have step : ∃ other, ((∃ source target, stepOf? condition = some (source, target) ∧
          ∃ term ∈ next (laws.canonical (applyBindings others source)), ∃ more ∈ laws.matchModulo target term,
            mergeBindings others more = some other) ∨
          asked condition = true ∧ other ∈ base language others condition) ∧ Alike away middle other := by
        rcases how with ⟨source, target, shape, term, there, more, matched, merged⟩ | ⟨outside, answer⟩
        · rw [stepOf_names shape] at here
          have same := alike.apply fun name inside => here name (List.mem_append_left _ inside)
          obtain ⟨other, done, alike⟩ := merge_alike more alike (fun entry inside =>
            here _ (List.mem_append_right _ (names_of_matchModulo matched entry inside))) merged
          exact ⟨other, .inl ⟨source, target, shape, term, by rw [← same]; exact there, more, matched, done⟩, alike⟩
        · obtain ⟨other, answer, alike⟩ := answers.alike (there := language) outside here alike answer
          exact ⟨other, .inr ⟨outside, answer⟩, alike⟩
      obtain ⟨other, how, alike⟩ := step
      obtain ⟨result, holds, alike⟩ := holding_alike answers
        (fun other inside => names other (List.mem_cons_of_mem _ inside)) alike later
      exact ⟨result, mem_holding.mpr ⟨other, how, holds⟩, alike⟩

/-- Conditions do not change the value of a name that they do not mention. -/
theorem holding_elsewhere (answers : Local base) {next : Pattern → List Pattern} {name : String} :
    ∀ {conditions : List Premise} {found values : Bindings},
      (∀ condition ∈ conditions, name ∉ conditionNames condition) →
        values ∈ laws.holding base language next conditions found →
          values.find? (·.1 == name) = found.find? (·.1 == name)
  | [], _, _, _, holds => by
      simp only [Laws.holding, List.mem_singleton] at holds
      rw [holds]
  | condition :: conditions, found, values, absent, holds => by
      obtain ⟨middle, how, later⟩ := mem_holding.mp holds
      have last := holding_elsewhere answers (fun other inside => absent other (List.mem_cons_of_mem _ inside)) later
      refine last.trans ?_
      have here := absent condition List.mem_cons_self
      rcases how with ⟨source, target, shape, _, _, more, matched, merged⟩ | ⟨outside, answer⟩
      · rw [stepOf_names shape] at here
        exact merge_elsewhere more (fun entry inside same => here (List.mem_append_right _
          (same ▸ names_of_matchModulo matched entry inside))) merged
      · exact answers.elsewhere outside here answer

/-- The members of canonical single members are these members. -/
theorem members_settled {terms : List Pattern} (settled : ∀ term ∈ terms, Settled laws term)
    (alone : ∀ term ∈ terms, laws.members term = [term]) :
    (terms.map laws.canonical).flatMap laws.members = terms := by
  rw [(List.map_congr_left fun term inside => (settled term inside).canonical_eq).trans (List.map_id _),
    flatMap_alone alone]

/-- **What a rewrite that hands on the rest makes of some members it also makes of more members**, and the others stand
beside it. -/
theorem results_beside (answers : Local base) {next : Pattern → List Pattern} {rewrite : RewriteRule}
    {takes : List Pattern} {rest : String} (left : rewrite.left = .collection laws.kind takes (some rest))
    (passes : laws.passes rewrite takes rest = true) {term made : Pattern} (settled : Settled laws term)
    (found : made ∈ laws.results base language next rewrite term) {others : List Pattern}
    (each : ∀ term ∈ others, Settled laws term) (alone : ∀ term ∈ others, laws.members term = [term])
    {wider : Pattern} (whole : laws.members wider = arrange laws.kind (laws.members term ++ others)) :
    laws.canonical (laws.whole (made :: others)) ∈ laws.results base language next rewrite wider := by
  unfold Laws.passes at passes
  split at passes
  · rename_i kind makes other right
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at passes
    obtain ⟨⟨⟨rfl, rfl⟩, fresh⟩, apart⟩ := passes
    obtain ⟨bindings, matched, values, holds, rfl⟩ := mem_results.mp found
    rw [left] at matched
    simp only [Laws.matchModulo, ite_true] at matched
    obtain ⟨remain, among, value, more⟩ :=
      matchMembers_beside (fun form inside => fresh form (List.mem_append_left _ inside)) matched
    obtain ⟨bindings', matched', plain, _, value'⟩ := more others
    have alike : Alike (fun name => name = other) bindings bindings' := fun name here => by
      rw [← find_without here bindings, ← plain, find_without here]
    obtain ⟨values', holds', alike'⟩ := holding_alike answers (by
      rintro condition inside _ known rfl; exact apart condition inside known) alike holds
    refine mem_results.mpr ⟨bindings', by rw [left]; simpa only [Laws.matchModulo, ite_true, whole] using matched',
      values', holds', ?_⟩
    have stays := (holding_elsewhere answers apart holds).trans value
    have stays' := (holding_elsewhere answers apart holds').trans value'
    have parts : makes.map (applyBindingsScoped rewrite.left values' 0) =
        makes.map (applyBindingsScoped rewrite.left values 0) :=
      List.map_congr_left fun form inside => instance_same form 0 fun name known =>
        ⟨(alike' name fun same => fresh form (List.mem_append_right _ inside) (same ▸ known)).symm, rfl⟩
    simp only [applyRuleBindings, right, applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice_top stays,
      restSplice_top stays', parts]
    generalize makes.map (applyBindingsScoped rewrite.left values 0) = done
    -- The rest and the others are members in their canonical form.
    have remained : (remain.map laws.canonical).flatMap laws.members = remain :=
      members_settled (fun term inside => settled.members term (among term inside))
        fun term inside => members_alone _ _ _ term (among term inside)
    have beside : (others.map laws.canonical).flatMap laws.members = others := members_settled each alone
    have both : ((arrange laws.kind (remain ++ others)).map laws.canonical).flatMap laws.members =
        arrange laws.kind (remain ++ others) := by
      refine members_settled (fun term inside => ?_) fun term inside => ?_
      · rcases List.mem_append.mp ((arrange_mem term).mp inside) with inside | inside
        · exact settled.members term (among term inside)
        · exact each term inside
      · rcases List.mem_append.mp ((arrange_mem term).mp inside) with inside | inside
        · exact members_alone _ _ _ term (among term inside)
        · exact alone term inside
    rw [canonical_own, canonical_own, List.map_append, List.flatMap_append, both, List.map_cons, List.flatMap_cons,
      beside, canonical_canonical, members_canonical, List.map_append, List.flatMap_append, remained]
    congr 1
    refine arrange_eq_of_presents ?_
    refine presents_trans (presents_append (Presents.refl _ _) (presents_arrange _)) ?_
    rw [← List.append_assoc]
    exact presents_append (presents_symm (presents_arrange _)) (Presents.refl _ _)
  · cases passes

end Complete

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
