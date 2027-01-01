module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Parts

/-!
# Every step is in the list

A step of the definition, up to the laws at its ends and in its conditions, is found at the canonical form of the term
(`nexts_of_step`). If the step goes through the congruence of the collection, `if S ~> T then {S | ...rest} ~>
{T | ...rest}`, it is a step of one member. What is tried at a member, or at a part of its members, is also tried at the
whole collection (`nexts_beside`), so the congruence itself is not tried.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (arrange arrange_eq_of_presents arrange_mem presents_of_perm Presents)
open LayeredDefinition (asked)
open RestMatching (restSplice_top)

section Complete

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

/-! ## The members are a context -/

/-- A collection with a first term, by the members of its parts. -/
theorem canonical_beside (term : Pattern) (terms : List Pattern) : laws.canonical (laws.whole (term :: terms)) =
    laws.compose (arrange laws.kind (laws.members (laws.canonical term) ++
      (terms.map laws.canonical).flatMap laws.members)) := by
  rw [canonical_own, List.map_cons, List.flatMap_cons]

/-- **A step of a term is a step of the collection in which it stands**, if the members are a context. -/
theorem nexts_beside (readable : Readable base language laws)
    (context : ∃ rewrite ∈ language.rewrites, laws.frame rewrite = true) {fuel : ℕ}
    {term made : Pattern} (found : made ∈ laws.nexts base language fuel (laws.canonical term))
    (others : List Pattern) : laws.canonical (laws.whole (made :: others)) ∈
      laws.nexts base language fuel (laws.canonical (laws.whole (term :: others))) := by
  cases fuel with
  | zero => exact absurd found List.not_mem_nil
  | succ fuel =>
    obtain ⟨rewrite, listed, plain, how⟩ := mem_nexts.mp found
    -- The members of the term, and those of the others in their order.
    have settled := settled_canonical (laws := laws) term
    have sorted := settled.arrange_members
    let beside := (others.map laws.canonical).flatMap laws.members
    have each : ∀ member ∈ arrange laws.kind beside, Settled laws member := fun member inside => by
      obtain ⟨other, there, inner⟩ := List.mem_flatMap.mp ((arrange_mem member).mp inside)
      obtain ⟨origin, _, rfl⟩ := List.mem_map.mp there
      exact (settled_canonical origin).members member inner
    have alone : ∀ member ∈ arrange laws.kind beside, laws.members member = [member] := arrange_alone _
    have whole : laws.members (laws.canonical (laws.whole (term :: others))) =
        arrange laws.kind (laws.members (laws.canonical term) ++ beside) := by
      rw [members_canonical, List.map_cons, List.flatMap_cons]
    have wider : laws.members (laws.canonical (laws.whole (term :: others))) =
        arrange laws.kind (laws.members (laws.canonical term) ++ arrange laws.kind beside) := by
      rw [whole]
      exact arrange_eq_of_presents (presents_append (Presents.refl _ _) (presents_symm (presents_arrange _)))
    -- What is made stands beside the others, in whatever way these are written.
    have same : ∀ result : Pattern, laws.canonical (laws.whole (result :: arrange laws.kind beside)) =
        laws.canonical (laws.whole (result :: others)) := fun result => by
      rw [canonical_beside, canonical_beside, members_settled each alone]
      congr 1
      exact arrange_eq_of_presents (presents_append (Presents.refl _ _) (presents_arrange _))
    -- If nothing stands beside the term, the collection is the term.
    by_cases none : arrange laws.kind beside = []
    · have alone' : laws.canonical (laws.whole (made :: others)) = made := by
        rw [← same made, none, canonical_own]
        simpa [nexts_canonical found] using (nexts_canonical found ▸ settled_canonical (laws := laws) made).sorted
      have start : laws.canonical (laws.whole (term :: others)) = laws.canonical term := by
        rw [← same term, none, canonical_own]
        simpa using settled.sorted
      rw [alone', start]
      exact found
    rcases how with here | ⟨_, part, rest, division, ⟨asked, _⟩, result, there, rfl⟩
    · obtain ⟨bindings, matched, _⟩ := mem_results.mp here
      by_cases read : laws.asks rewrite (laws.members (laws.canonical term)) = true
      · refine mem_nexts.mpr ⟨rewrite, listed, plain, .inr ⟨context, _, arrange laws.kind beside, ?_, ⟨read, none⟩,
          made, ?_, same made⟩⟩
        · have divided := divides (laws := laws) (laws.members (laws.canonical term)) beside
          rwa [sorted, ← whole] at divided
        · have shape := settled.sorted
          rw [sorted] at shape
          rwa [shape]
      · -- The rewrite hands on the rest, so it meets the whole collection.
        obtain ⟨takes, rest, left, passes⟩ :=
          (asks_or_passes (reads_facts (readable.reads rewrite listed)).2.1 matched).resolve_left read
        refine mem_nexts.mpr ⟨rewrite, listed, plain, .inl ?_⟩
        rw [← same made]
        exact results_beside readable.answers left passes settled here each alone wider
    · -- A part of the members of the term is a part of all members.
      obtain ⟨_, inside, sortedPart, sortedRest, parts⟩ := mem_divisions.mp division
      have order : arrange laws.kind (part ++ (rest ++ beside)) =
          arrange laws.kind (laws.members (laws.canonical term) ++ beside) := by
        refine arrange_eq_of_presents ?_
        rw [← List.append_assoc, ← parts]
        exact presents_append (presents_symm (presents_arrange _)) (Presents.refl _ _)
      have more : arrange laws.kind (rest ++ beside) ≠ [] := fun empty => none (List.eq_nil_iff_forall_not_mem.mpr
        fun member known => List.not_mem_nil (empty ▸ (arrange_mem member).mpr
          (List.mem_append_right _ ((arrange_mem member).mp known))))
      refine mem_nexts.mpr ⟨rewrite, listed, plain, .inr ⟨context, part, arrange laws.kind (rest ++ beside), ?_,
        ⟨asked, more⟩, result, there, ?_⟩⟩
      · have divided := divides (laws := laws) part (rest ++ beside)
        rwa [sortedPart, order, ← whole] at divided
      · have restSettled : (rest.map laws.canonical).flatMap laws.members = rest :=
          members_settled (fun member known => settled.members member (inside.subset known))
            fun member known => members_alone _ _ _ member (inside.subset known)
        have both : ((arrange laws.kind (rest ++ beside)).map laws.canonical).flatMap laws.members =
            arrange laws.kind (rest ++ beside) := by
          refine members_settled (fun member known => ?_) fun member known => ?_
          · rcases List.mem_append.mp ((arrange_mem member).mp known) with known | known
            · exact settled.members member (inside.subset known)
            · exact each member ((arrange_mem member).mpr known)
          · rcases List.mem_append.mp ((arrange_mem member).mp known) with known | known
            · exact members_alone _ _ _ member (inside.subset known)
            · exact alone member ((arrange_mem member).mpr known)
        rw [canonical_beside, both, canonical_beside, canonical_canonical, members_canonical, List.map_cons,
          List.flatMap_cons, restSettled]
        congr 1
        refine arrange_eq_of_presents ?_
        refine presents_trans (presents_append (Presents.refl _ _) (presents_arrange _)) ?_
        rw [← List.append_assoc]
        exact presents_append (presents_symm (presents_arrange _)) (Presents.refl _ _)

theorem frame_facts {rewrite : RewriteRule} (frame : laws.frame rewrite = true) : ∃ source target rest,
    rewrite.premises = [.congruence (.fvar source) (.fvar target)] ∧
      rewrite.left = .collection laws.kind [.fvar source] (some rest) ∧
        rewrite.right = .collection laws.kind [.fvar target] (some rest) ∧ source ≠ target ∧ source ≠ rest ∧
          target ≠ rest := by
  unfold Laws.frame at frame
  split at frame
  · rename_i source target kind from' rest kind' to' rest' premises left right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at frame
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, one⟩, two⟩, three⟩ := frame
    exact ⟨_, _, _, premises, left, right, one, two, three⟩
  · cases frame

/-- **What the congruence of the collection takes and makes**: one member, and what a step makes of it. -/
theorem frame_inverts (unordered : laws.kind ≠ .vec) {rewrite : RewriteRule} (frame : laws.frame rewrite = true)
    {step : Pattern → Pattern → Prop} {source : Pattern} {found values : Bindings}
    (matched : MatchRel rewrite.left source found) (holds : Holds base language step found rewrite.premises values) :
    ∃ (terms : List Pattern) (tail : Option String) (index : ℕ) (bound : index < terms.length) (next : Pattern),
      source = .collection laws.kind terms tail ∧ step terms[index] next ∧
        applyRuleBindings rewrite values = laws.whole (next :: terms.eraseIdx index) := by
  obtain ⟨from', to', rest, premises, left, right, one, two, three⟩ := frame_facts frame
  rw [left] at matched
  generalize own : laws.kind = kind at matched
  have apart : (from' == rest) = false := by simpa using two
  have apart' : (to' == rest) = false := by simpa using three
  have apart'' : (from' == to') = false := by simpa using one
  cases matched with
  | vectorRest _ _ => exact absurd own unordered
  | @collection _ _ _ terms _ tail _ matched =>
    subst own
    cases matched with
    | cons index bound here later merged =>
      cases here
      cases later
      refine ⟨terms, tail, index, bound, ?_⟩
      simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil, List.find?_cons, apart, List.find?_nil,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at merged
      subst merged
      rw [premises] at holds
      cases holds with
      | ask outside _ _ => cases outside
      | go asks step fits merged later =>
        cases later
        simp only [stepOf?, Option.some.injEq, Prod.mk.injEq] at asks
        obtain ⟨rfl, rfl⟩ := asks
        cases fits
        rename_i next
        have elsewhere : (rest == from') = false := by simpa using two.symm
        have elsewhere' : (rest == to') = false := by simpa using three.symm
        simp only [applyBindings, List.find?_cons, elsewhere, beq_self_eq_true] at step
        refine ⟨next, rfl, step, ?_⟩
        simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil, List.find?_cons, elsewhere', apart'',
          List.find?_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at merged
        subst merged
        rw [applyRuleBindings, right]
        simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, List.map_cons, List.map_nil]
        have value : applyBindingsScoped rewrite.left [(to', next), (rest, .collection laws.kind (terms.eraseIdx index)
            none), (from', terms[index])] 0 (.fvar to') = next := by
          rw [applyBindingsScoped_fvar_zero]; simp [applyBindings]
        simp only [applyBindingsScoped] at value
        rw [value, restSplice_top (others := terms.eraseIdx index) (by simp [apart'])]
        rfl

/-- **Every step up to the laws is in the list**: the canonical form of what it makes. -/
theorem nexts_of_step (readable : Readable base language laws) : ∀ {fuel : ℕ} {first second : Pattern},
    StepUpTo base language laws fuel first second →
      laws.canonical second ∈ laws.nexts base language fuel (laws.canonical first)
  | 0, _, _, step => step.elim
  | fuel + 1, first, second, step => by
      obtain ⟨rewrite, listed, source, found, values, start, matched, holds, done⟩ := step
      rw [← start, ← done]
      by_cases frame : laws.frame rewrite = true
      · obtain ⟨terms, tail, index, bound, next, rfl, inner, made⟩ :=
          frame_inverts readable.unordered frame matched holds
        have beside := nexts_beside readable ⟨rewrite, listed, frame⟩ (nexts_of_step readable inner)
          (terms.eraseIdx index)
        have whole : laws.canonical (.collection laws.kind terms tail) =
            laws.canonical (laws.whole (terms[index] :: terms.eraseIdx index)) := by
          rw [canonical_own, canonical_own]
          congr 1
          exact arrange_eq_of_presents (presents_of_perm (unordered_of_ne readable.unordered)
            (((List.getElem_cons_eraseIdx_perm bound).symm.map _).flatMap_right _))
        have again : laws.canonical (laws.whole (laws.canonical next :: terms.eraseIdx index)) =
            laws.canonical (laws.whole (next :: terms.eraseIdx index)) := by
          rw [canonical_beside, canonical_canonical, ← canonical_beside]
        rw [made, whole, ← again]
        exact nexts_succ _ _ beside
      · exact mem_nexts.mpr ⟨rewrite, listed, by simpa using frame,
          .inl (results_of_contract readable listed (fun _ _ => nexts_of_step readable) matched holds)⟩

/-! ## The steps of the definition -/

/-- **A step of the definition is one up to the laws**, with conditions nested equally deep. -/
theorem stepUpTo_of_stepAt (readable : Readable base language laws) : ∀ {fuel : ℕ} {source target : Pattern},
    StepAt base language fuel source target → StepUpTo base language laws fuel source target
  | 0, _, _, step => by cases step
  | fuel + 1, source, target, step => by
      obtain ⟨rewrite, listed, initial, final, matched, premises, result⟩ := CollectionParts.stepAt_iff.mp step
      have facts := (reads_facts (readable.reads rewrite listed)).2.2.2
      refine ⟨rewrite, listed, source, initial, final, rfl, matched, ?_, by rw [result]⟩
      have all : ∀ {conditions : List Premise} {first last : Bindings}, (∀ condition ∈ conditions,
          condition ∈ rewrite.premises) → PremisesAt base language fuel first conditions last →
            Holds base language (StepUpTo base language laws fuel) first conditions last := by
        intro conditions
        induction conditions with
        | nil => intro _ _ _ holds; cases holds; exact .nil _
        | cons condition conditions later =>
          intro _ _ inside holds
          cases holds with
          | cons one rest =>
            have later := later (fun other known => inside other (List.mem_cons_of_mem _ known)) rest
            cases one with
            | freshness answer => exact .ask rfl answer later
            | relationQuery answer => exact .ask rfl answer later
            | forAll _ _ => exact absurd ((facts _ (inside _ List.mem_cons_self)).2 rfl) (by simp [asked])
            | congruence step matched merged =>
              exact .go rfl (stepUpTo_of_stepAt readable step) (matchPattern_sound matched) merged later
            | scopedRoot closed step matched merged =>
              exact .go (by simp [stepOf?, closed]) (stepUpTo_of_stepAt readable step) (matchPattern_sound matched)
                merged later
      exact all (fun _ inside => inside) premises

end Complete

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
