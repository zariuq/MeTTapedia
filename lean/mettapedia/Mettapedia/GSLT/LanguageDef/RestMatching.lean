module

public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
public import Mettapedia.OSLF.MeTTaIL.BindingAgreement

/-!
# A match with a rest is a match without it, beside what is left

A form `{A₁ | ... | Aₖ | ...rest}` matches a collection exactly when `{A₁ | ... | Aₖ}` matches some of its members, and
the rest is bound to the others (`bag_split`, `bag_join`), if the name of the rest occurs in no `Aᵢ`. Nothing is asked
of the `Aᵢ`: they may hold binders, collections and repeated unknowns.

What is built from the bindings does not change if the rest is not used in it (`instance_same`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestMatching

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement (matchRel_names)

/-! ## Bindings without one name -/

/-- The bindings of all other names. -/
def without (name : String) (bindings : Bindings) : Bindings := bindings.filter fun entry => entry.1 != name

theorem find_without {name other : String} (different : other ≠ name) (bindings : Bindings) :
    (without name bindings).find? (·.1 == other) = bindings.find? (·.1 == other) := by
  induction bindings with
  | nil => rfl
  | cons entry bindings earlier =>
    unfold without at earlier ⊢
    by_cases here : entry.1 = name
    · have apart : (entry.1 == other) = false := by simpa [here] using different.symm
      simp only [List.filter_cons, here, bne_self_eq_false, Bool.false_eq_true, ite_false, earlier]
      rw [List.find?_cons, apart]
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, here, not_false_eq_true, ite_true, List.find?_cons, earlier]

theorem without_of_absent {name : String} {bindings : Bindings} (absent : ∀ entry ∈ bindings, entry.1 ≠ name) :
    without name bindings = bindings :=
  List.filter_eq_self.mpr fun entry inside => by simpa using absent entry inside

theorem merge_nil (first : Bindings) : mergeBindings first [] = some first := rfl

theorem merge_cons (first : Bindings) (entry : String × Pattern) (second : Bindings) :
    mergeBindings first (entry :: second) =
      (match first.find? (fun item : String × Pattern => item.1 == entry.1) with
        | none => some (entry :: first)
        | some found => if found.2 == entry.2 then some first else none).bind
          fun next => mergeBindings next second := by
  simp only [mergeBindings, List.foldlM_cons, Option.bind_eq_bind]
  cases first.find? (fun item : String × Pattern => item.1 == entry.1) <;> rfl

/-- Merged bindings stay merged without a name. -/
theorem merge_without (name : String) : ∀ {second first result : Bindings}, mergeBindings first second = some result →
    mergeBindings (without name first) (without name second) = some (without name result)
  | [], first, result, merged => by
      rw [merge_nil, Option.some.injEq] at merged
      subst merged
      rfl
  | entry :: second, first, result, merged => by
      rw [merge_cons] at merged
      by_cases here : entry.1 = name
      · have gone : without name (entry :: second) = without name second := by simp [without, here]
        rw [gone]
        cases found : first.find? (·.1 == entry.1) with
        | none =>
          rw [found] at merged
          have rest := merge_without name (first := entry :: first) merged
          rwa [show without name (entry :: first) = without name first by simp [without, here]] at rest
        | some hit =>
          rw [found] at merged
          simp only at merged
          split at merged
          · exact merge_without name merged
          · cases merged
      · have kept : without name (entry :: second) = entry :: without name second := by simp [without, here]
        rw [kept, merge_cons, find_without here]
        cases found : first.find? (·.1 == entry.1) with
        | none =>
          rw [found] at merged
          have rest := merge_without name (first := entry :: first) merged
          rwa [show without name (entry :: first) = entry :: without name first by simp [without, here]] at rest
        | some hit =>
          rw [found] at merged
          simp only at merged ⊢
          split at merged
          · rename_i same
            simp only [same, ite_true]
            exact merge_without name merged
          · cases merged

/-- Each binding of the name has this value. -/
def Only (name : String) (value : Pattern) (bindings : Bindings) : Prop :=
  ∀ entry ∈ bindings, entry.1 = name → entry.2 = value

/-- Bindings that merge without a name merge with it, if they give it one value. -/
theorem merge_with {name : String} {value : Pattern} : ∀ {second first result : Bindings},
    Only name value first → Only name value second →
      mergeBindings (without name first) (without name second) = some result →
        ∃ whole, mergeBindings first second = some whole ∧ without name whole = result ∧ Only name value whole
  | [], first, result, one, _, merged => ⟨first, merge_nil first, by
      simpa [without, merge_nil] using merged, one⟩
  | entry :: second, first, result, one, two, merged => by
      have later : Only name value second := fun other inside => two other (List.mem_cons_of_mem _ inside)
      have longer : Only name value (entry :: first) := fun other inside => by
        rcases List.mem_cons.mp inside with rfl | inside
        · exact two _ List.mem_cons_self
        · exact one other inside
      by_cases here : entry.1 = name
      · have gone : without name (entry :: second) = without name second := by simp [without, here]
        rw [gone] at merged
        cases found : first.find? (·.1 == entry.1) with
        | none =>
          have same : without name (entry :: first) = without name first := by simp [without, here]
          obtain ⟨whole, done, rest, only⟩ := merge_with longer later (by rw [same]; exact merged)
          exact ⟨whole, by rw [merge_cons, found]; exact done, rest, only⟩
        | some hit =>
          have equal : hit.2 = entry.2 := by
            have named : hit.1 = entry.1 := by simpa using List.find?_some found
            rw [one hit (List.mem_of_find?_eq_some found) (named.trans here), two entry List.mem_cons_self here]
          obtain ⟨whole, done, rest, only⟩ := merge_with one later merged
          exact ⟨whole, by rw [merge_cons, found]; simpa [equal] using done, rest, only⟩
      · have kept : without name (entry :: second) = entry :: without name second := by simp [without, here]
        rw [kept, merge_cons, find_without here] at merged
        cases found : first.find? (·.1 == entry.1) with
        | none =>
          rw [found] at merged
          have same : without name (entry :: first) = entry :: without name first := by simp [without, here]
          obtain ⟨whole, done, rest, only⟩ := merge_with longer later (by rw [same]; exact merged)
          exact ⟨whole, by rw [merge_cons, found]; exact done, rest, only⟩
        | some hit =>
          rw [found] at merged
          simp only at merged
          split at merged
          · rename_i same
            obtain ⟨whole, done, rest, only⟩ := merge_with one later merged
            exact ⟨whole, by rw [merge_cons, found]; simpa [same] using done, rest, only⟩
          · cases merged

/-! ## Matching some members, and leaving the others -/

/-- What a form of the collection matches is a member. -/
theorem matched_by {takes : List Pattern} {kind : CollType} : ∀ {members : List Pattern} {bindings : Bindings},
    MatchBagRel takes none kind members bindings →
      ∀ member ∈ members, ∃ form ∈ takes, ∃ found, MatchRel form member found := by
  induction takes with
  | nil => intro _ _ matched member inside; cases matched; cases inside
  | cons form takes earlier =>
    intro members _ matched member inside
    cases matched with
    | cons index bound here later _ =>
      by_cases same : member = members[index]
      · exact ⟨form, List.mem_cons_self, _, same ▸ here⟩
      · have rest : member ∈ members.eraseIdx index := by
          have both := (List.getElem_cons_eraseIdx_perm bound).mem_iff.mpr inside
          exact (List.mem_cons.mp both).resolve_left same
        obtain ⟨other, listed, found⟩ := earlier later member rest
        exact ⟨other, List.mem_cons_of_mem _ listed, found⟩

/-- Each form of the collection matches a member. -/
theorem matches_some {takes : List Pattern} {kind : CollType} : ∀ {members : List Pattern} {bindings : Bindings},
    MatchBagRel takes none kind members bindings →
      ∀ form ∈ takes, ∃ member ∈ members, ∃ found, MatchRel form member found := by
  induction takes with
  | nil => exact fun _ _ inside => absurd inside List.not_mem_nil
  | cons form takes earlier =>
    intro members _ matched other inside
    cases matched with
    | cons index bound here later _ =>
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨_, List.getElem_mem bound, _, here⟩
      · obtain ⟨member, listed, found⟩ := earlier later other inside
        exact ⟨member, List.mem_of_mem_eraseIdx listed, found⟩

/-- What a form matches binds no name that is not in it. -/
theorem absent_of_match {rest : String} {form member : Pattern} {found : Bindings} (fresh : rest ∉ form.freeFvarNames)
    (matched : MatchRel form member found) : ∀ entry ∈ found, entry.1 ≠ rest :=
  fun entry inside same => fresh (same ▸ matchRel_names matched entry inside)

/-- **A match with a rest, taken apart**: the forms match some members, and the rest is what is left. -/
theorem bag_split {rest : String} {kind : CollType} : ∀ {takes members : List Pattern} {bindings : Bindings},
    (∀ form ∈ takes, rest ∉ form.freeFvarNames) → MatchBagRel takes (some rest) kind members bindings →
      ∃ taken others, (taken ++ others).Perm members ∧
        MatchBagRel takes none kind taken (without rest bindings) ∧
        bindings.find? (·.1 == rest) = some (rest, .collection kind others none)
  | [], members, _, _, .nilRest => ⟨[], members, .refl _, by simpa [without] using MatchBagRel.nilNoRest, by simp⟩
  | form :: takes, members, bindings, fresh, .cons index bound here later merged => by
      obtain ⟨taken, others, parts, matched, found⟩ :=
        bag_split (fun other inside => fresh other (List.mem_cons_of_mem _ inside)) later
      have absent := absent_of_match (fresh form List.mem_cons_self) here
      refine ⟨members[index] :: taken, others, ?_, ?_, mergeBindings_subsumed_right merged found⟩
      · exact (parts.cons members[index]).trans (List.getElem_cons_eraseIdx_perm bound)
      · have whole := merge_without rest merged
        rw [without_of_absent absent] at whole
        exact .cons 0 (by simp) here matched whole

/-- **The members that are left can be added to a match**: then the rest is bound to them, in some order. -/
theorem bag_join {rest : String} {kind : CollType} : ∀ {takes taken others members : List Pattern}
    {bindings : Bindings}, (∀ form ∈ takes, rest ∉ form.freeFvarNames) → MatchBagRel takes none kind taken bindings →
      (taken ++ others).Perm members → ∃ (left : List Pattern) (whole : Bindings), left.Perm others ∧
        MatchBagRel takes (some rest) kind members whole ∧ without rest whole = bindings ∧
        Only rest (.collection kind left none) whole ∧
        whole.find? (·.1 == rest) = some (rest, .collection kind left none)
  | [], _, others, members, _, _, .nilNoRest, parts => by
      refine ⟨members, [(rest, .collection kind members none)], parts.symm, .nilRest, by simp [without], ?_, by simp⟩
      intro entry inside _
      rw [List.mem_singleton.mp inside]
  | form :: takes, taken, others, members, bindings, fresh, .cons index bound here later merged, parts => by
      have inside : taken[index] ∈ members := parts.mem_iff.mp (List.mem_append_left _ (List.getElem_mem bound))
      obtain ⟨place, placed, same⟩ := List.getElem_of_mem inside
      have remain : (taken.eraseIdx index ++ others).Perm (members.eraseIdx place) := by
        have one := ((List.getElem_cons_eraseIdx_perm bound).append_right others).trans parts
        have two := List.getElem_cons_eraseIdx_perm placed
        rw [same] at two
        exact List.Perm.cons_inv (one.trans two.symm)
      obtain ⟨left, tail, order, matched, plain, only, found⟩ :=
        bag_join (fun other inside => fresh other (List.mem_cons_of_mem _ inside)) later remain
      have absent := absent_of_match (fresh form List.mem_cons_self) here
      obtain ⟨whole, done, without_, all⟩ := merge_with (value := .collection kind left none)
        (fun entry inside named => absurd named (absent entry inside)) only
        (by rw [without_of_absent absent, plain]; exact merged)
      exact ⟨left, whole, order, .cons place placed (same.symm ▸ here) matched done, without_, all,
        mergeBindings_subsumed_right done found⟩

/-! ## What is built from the bindings -/

/-- **An instance depends only on the values of the names in it**, and on how deep these are bound. -/
theorem instance_same {here there : Pattern} {first second : Bindings} (pattern : Pattern) :
    ∀ (depth : ℕ), (∀ name ∈ pattern.freeFvarNames, first.find? (·.1 == name) = second.find? (·.1 == name) ∧
      captureDepth name 0 here = captureDepth name 0 there) →
        applyBindingsScoped here first depth pattern = applyBindingsScoped there second depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro _ _; simp [applyBindingsScoped]
  | hfvar name =>
    intro depth agree
    obtain ⟨value, deep⟩ := agree name (by simp [Pattern.freeFvarNames])
    simp only [applyBindingsScoped, value, deep]
  | happly label arguments each =>
    intro depth agree
    simp only [applyBindingsScoped_apply]
    congr 1
    refine List.map_congr_left fun argument inside => each argument inside depth fun name found => agree name ?_
    simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_flatMap]
    exact ⟨argument, inside, found⟩
  | hlambda _ body inner =>
    intro depth agree
    simp only [applyBindingsScoped]
    rw [inner (depth + 1) (by simpa only [Pattern.freeFvarNames] using agree)]
  | hmultiLambda arity _ body inner =>
    intro depth agree
    simp only [applyBindingsScoped]
    rw [inner (depth + arity) (by simpa only [Pattern.freeFvarNames] using agree)]
  | hsubst body replacement one two =>
    intro depth agree
    simp only [Pattern.freeFvarNames, List.mem_append] at agree
    simp only [applyBindingsScoped]
    rw [one (depth + 1) fun name found => agree name (.inl found), two depth fun name found => agree name (.inr found)]
  | hcollection kind elements rest each =>
    intro depth agree
    simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append, List.mem_flatMap] at agree
    have parts : elements.map (applyBindingsScoped here first depth) =
        elements.map (applyBindingsScoped there second depth) :=
      List.map_congr_left fun element inside => each element inside depth fun name found =>
        agree name (.inl ⟨element, inside, found⟩)
    have remainder : restSplice here first depth kind rest = restSplice there second depth kind rest := by
      cases rest with
      | none => rfl
      | some name =>
        obtain ⟨value, deep⟩ := agree name (.inr (by simp))
        simp only [restSplice, value, deep]
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, parts, remainder]

/-- At the top of a term a rest is put back as it is. -/
theorem restSplice_top {sites : Pattern} {bindings : Bindings} {rest : String} {kind : CollType} {others : List Pattern}
    (found : bindings.find? (·.1 == rest) = some (rest, .collection kind others none)) :
    restSplice sites bindings 0 kind (some rest) = (others, none) := by
  simp only [restSplice, found, beq_self_eq_true, ite_true]
  cases captureDepth rest 0 sites with
  | none => rfl
  | some deep => simp [map_liftBVars_zero]

/-- How deep a name is bound does not depend on another rest. -/
theorem captureDepth_rest {name rest : String} (different : name ≠ rest) (kind : CollType) (takes : List Pattern) :
    captureDepth name 0 (.collection kind takes (some rest)) = captureDepth name 0 (.collection kind takes none) := by
  have apart : (rest == name) = false := by simpa using different.symm
  simp only [captureDepth, apart, Bool.false_eq_true, ite_false]

theorem captureDepth_one (name : String) (kind : CollType) (form : Pattern) :
    captureDepth name 0 (.collection kind [form] none) = captureDepth name 0 form := by
  simp only [captureDepth, captureDepthList]
  cases captureDepth name 0 form <;> rfl

end Mettapedia.GSLT.LanguageDef.RestMatching
