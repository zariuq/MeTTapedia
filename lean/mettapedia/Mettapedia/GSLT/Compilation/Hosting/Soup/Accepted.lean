module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnRuns

/-!
# An accepted definition is a space

What the verdict of the recognizer says (`recognize_spec`), and what follows from it: **the parallel composition of
every accepted definition is a space** (`own_of_accepted`). So its terms and its spaces of atoms are the same theory,
with the same steps and the same runs (`OwnSteps.classes`, `OwnSteps.runs_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule)
open OwnSteps

/-! ## Lists that are computed with a possible refusal -/

/-- What a list computed in `Except` holds. -/
theorem except_mapM_ok {ε α β : Type} (f : α → Except ε β) : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
    (∀ b ∈ l', ∃ a ∈ l, f a = .ok b) ∧ ∀ a ∈ l, ∃ b ∈ l', f a = .ok b
  | [], l', h => by
      simp only [List.mapM_nil] at h
      cases h
      exact ⟨fun _ inside => absurd inside List.not_mem_nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | a :: l, l', h => by
      rw [List.mapM_cons] at h
      cases hf : f a with
      | error _ => rw [hf] at h; cases h
      | ok b =>
          cases hl : l.mapM f with
          | error _ => rw [hf, hl] at h; cases h
          | ok bs =>
              rw [hf, hl] at h
              cases h
              obtain ⟨one, two⟩ := except_mapM_ok f hl
              constructor
              · intro c inside
                rcases List.mem_cons.mp inside with rfl | inside
                · exact ⟨a, List.mem_cons_self, hf⟩
                · obtain ⟨a', there, same⟩ := one c inside
                  exact ⟨a', List.mem_cons_of_mem _ there, same⟩
              · intro c inside
                rcases List.mem_cons.mp inside with rfl | inside
                · exact ⟨b, List.mem_cons_self, hf⟩
                · obtain ⟨b', there, same⟩ := two c inside
                  exact ⟨b', List.mem_cons_of_mem _ there, same⟩

/-- Every check of a list that passes passes. -/
theorem firstError_ok : ∀ {l : List (Except Refusal Unit)}, firstError l = .ok () → ∀ e ∈ l, e = .ok ()
  | [], _, _, inside => absurd inside List.not_mem_nil
  | .error _ :: _, h, _, _ => by simp [firstError] at h
  | .ok () :: rest, h, e, inside => by
      rcases List.mem_cons.mp inside with rfl | inside
      · rfl
      · exact firstError_ok (l := rest) h e inside

/-! ## The composition -/

section Composition

variable {L : LanguageDef.Source} {soupSort bag unit : String}

/-- What the constructor of the composition is. -/
theorem bagOf?_spec {g : GrammarRule} (found : bagOf? L g = some (soupSort, bag, unit)) :
    (∃ name, g.params = [.simple name (.collection .hashBag (.base soupSort))]) ∧ g.algebra? = some ⟨true, some unit⟩ ∧
      g.collectionRepresentation = .bare ∧ g.category = soupSort ∧ g.label = bag ∧
        ∃ h ∈ L.terms, h.label = unit ∧ h.category = soupSort ∧ h.params = [] := by
  unfold bagOf? at found
  split at found
  · rename_i name s u params algebra bare
    split at found
    · rename_i good
      cases found
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.isEmpty_iff] at good
      obtain ⟨same, h, listed, ⟨label, category⟩, none⟩ := good
      exact ⟨⟨name, params⟩, algebra, bare, same.symm, rfl, h, listed, label, category, none⟩
    · cases found
  · cases found

/-- **The one bag of an accepted definition is its parallel composition.** -/
theorem parallel_of_bag (found : L.terms.filterMap (bagOf? L) = [(soupSort, bag, unit)])
    (alone : otherCollection? L soupSort bag unit = none) : Parallel L soupSort unit := by
  have others : ∀ g ∈ L.terms, g.category = soupSort → (g.algebra?.isSome = true ∨ ∃ name elementType,
      g.bareParams = [.simple name (.collection .hashBag elementType)]) → bagOf? L g = some (soupSort, bag, unit) := by
    intro g listed category collection
    simp only [otherCollection?, Option.map_eq_none_iff, List.find?_eq_none] at alone
    by_contra different
    refine alone g listed ?_
    simp only [category, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, different,
      not_false_eq_true, true_and, Bool.or_eq_true]
    exact collection.imp id fun ⟨name, elementType, shape⟩ => by rw [shape]
  obtain ⟨g, listed, isBag⟩ : ∃ g ∈ L.terms, bagOf? L g = some (soupSort, bag, unit) := by
    have inside : (soupSort, bag, unit) ∈ L.terms.filterMap (bagOf? L) := by rw [found]; exact List.mem_singleton_self _
    exact List.mem_filterMap.mp inside
  obtain ⟨⟨name, params⟩, algebra, bare, rfl, _, h, known, label, category, none⟩ := bagOf?_spec isBag
  refine ⟨⟨⟨g, ⟨listed, algebra, ⟨name, params⟩, fun other same => ?_⟩, rfl, bare⟩, ?_⟩, ?_⟩
  · cases same
    exact ⟨h, known, label, category, none⟩
  · intro rule there category name' elementType shape
    obtain ⟨⟨_, params'⟩, _, bare', _⟩ := bagOf?_spec (others rule there category (.inr ⟨_, _, shape⟩))
    rw [GrammarRule.bareParams_of_bare _ bare', params'] at shape
    simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, true_and, and_true] at shape
    exact shape.2.symm
  · intro rule kind algebra' declared category
    obtain ⟨⟨_, params'⟩, laws, bare', _⟩ :=
      bagOf?_spec (others rule declared.authored category (.inl (by rw [declared.declared]; rfl)))
    obtain ⟨_, shape⟩ := declared.selfSorted
    rw [params'] at shape
    simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, and_true] at shape
    have same : algebra' = ⟨true, some unit⟩ := Option.some.inj (declared.declared.symm.trans laws)
    refine ⟨shape.2.1.symm, bare', fun other named => ?_⟩
    rw [same] at named
    exact (Option.some.inj named).symm

end Composition

/-! ## The rewrites -/

section Rewrites

variable {L : LanguageDef.Source} {soupSort bag unit : String} {congruent : Bool} {r : RewriteRule}

theorem congruence_of_classify (read : classify L soupSort r = .congruence) : LanguageSteps.Congruence r := by
  unfold classify at read
  split at read
  · rename_i a b a' x b' y premises left right
    split at read
    · rename_i good
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at good
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, one⟩, two⟩, three⟩ := good
      exact ⟨⟨a, b, x, one, two, three, premises, left, right⟩⟩
    · cases read
  · split at read <;> cases read
  · split at read <;> cases read
  · cases read

/-- What a member that the recognizer reads begins with. -/
theorem headed_of_checked {rule : String} {form : Pattern} (head : takenHead bag unit rule form = .ok ())
    {occurrences : List Occurrence} (walked : walkMember L bag rule bag false (.sort soupSort) form = .ok occurrences) :
    ∃ label arguments, form = .apply label arguments ∧ label ≠ bag ∧ label ≠ unit := by
  cases form with
  | apply label arguments =>
    simp only [takenHead] at head
    split at head
    · cases head
    · rename_i other
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at other
      exact ⟨label, arguments, rfl, other⟩
  | fvar _ => simp [takenHead] at head
  | bvar _ | lambda _ _ | multiLambda _ _ _ | subst _ _ | collection _ _ _ => simp [walkMember] at walked

/-- **What the recognizer reads as a reaction is a transform of the space.** -/
theorem reads_of_reactionOf {reaction : ReactionShape} {occurrences : List Occurrence}
    (read : reactionOf L soupSort bag unit congruent r = .ok (some (reaction, occurrences))) :
    Reads unit r reaction ∧ (reaction.rest = none → congruent = true) ∧
      ∀ form ∈ reaction.take, ∃ label arguments, form = .apply label arguments ∧ label ≠ bag ∧ label ≠ unit := by
  unfold reactionOf at read
  split at read
  · cases read
  · cases read
  · rename_i take make rest kind
    split at read
    · cases read
    · rename_i framed
      split at read
      · cases read
      · rename_i unread
        split at read
        · cases read
        · rename_i found members
          split at read
          · cases read
          · cases read
            have heads : ∀ form ∈ take, ∃ label arguments,
                form = .apply label arguments ∧ label ≠ bag ∧ label ≠ unit := by
              unfold memberOccurrences at members
              split at members
              · cases members
              · rename_i checked
                split at members
                · rename_i walked all
                  intro form inside
                  obtain ⟨_, _, one⟩ := (except_mapM_ok _ all).2 form inside
                  exact headed_of_checked (firstError_ok checked _ (List.mem_map_of_mem inside)) one
                · cases members
            have headed : ∀ form ∈ take, Headed unit form := by
              intro form inside
              obtain ⟨label, arguments, shape, _, other⟩ := heads form inside
              exact ⟨label, arguments, shape, other⟩
            refine ⟨?_, fun absent => ?_, heads⟩
            · unfold classify at kind
              split at kind
              · split at kind <;> cases kind
              · rename_i x makes y premises left right
                split at kind
                · rename_i good
                  simp only [Bool.and_eq_true, beq_iff_eq] at good
                  obtain ⟨rfl, _⟩ := good
                  cases kind
                  refine ⟨premises, .beside x rfl left right fun form inside => ?_, headed⟩
                  simp only [restRead?, Option.filter_eq_none_iff, Option.some.injEq, forall_eq', Bool.not_eq_true,
                    List.any_eq_false, List.contains_iff_mem] at unread
                  exact unread form inside
                · cases kind
              · rename_i label arguments premises left
                split at kind
                · cases kind
                  exact ⟨premises, .one rfl (by rw [left]) rfl, headed⟩
                · cases kind
              · cases kind
            · have absent : rest = none := absent
              simpa [absent] using framed

end Rewrites

/-! ## The verdict -/

section Verdict

variable {L : LanguageDef.Source} {shape : Shape}

/-- **What an accepted definition is.** -/
theorem recognize_spec (accepted : recognize L = .ok shape) :
    L.terms.filterMap (bagOf? L) = [(shape.soupSort, shape.bag, shape.unit)] ∧
      otherCollection? L shape.soupSort shape.bag shape.unit = none ∧
      (∀ e ∈ L.equations, betweenAtoms L shape.soupSort shape.unit e = true) ∧
      ∃ read : List (Option (ReactionShape × List Occurrence)),
        L.rewrites.mapM (reactionOf L shape.soupSort shape.bag shape.unit
          (L.rewrites.any fun r => classify L shape.soupSort r == .congruence)) = .ok read ∧
        shape.reactions = (read.filterMap id).map (·.1) := by
  unfold recognize at accepted
  split at accepted
  · cases accepted
  · rename_i soupSort bag unit found
    split at accepted
    · cases accepted
    · rename_i alone
      dsimp only at accepted
      split at accepted
      · cases accepted
      · rename_i read all
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · rename_i between
            split at accepted
            · cases accepted
            · cases accepted
              refine ⟨found, alone, fun e listed => ?_, read, all, rfl⟩
              simpa using List.find?_eq_none.mp between e listed
  · cases accepted

/-- **Every member that a reaction of an accepted definition takes begins with a constructor** other than the bag and
the unit. -/
theorem recognize_takes (accepted : recognize L = .ok shape) : ∀ reaction ∈ shape.reactions, ∀ form ∈ reaction.take,
    ∃ label arguments, form = .apply label arguments ∧ label ≠ shape.bag ∧ label ≠ shape.unit := by
  obtain ⟨_, _, _, read, all, reactions⟩ := recognize_spec accepted
  intro reaction inside
  rw [reactions] at inside
  simp only [List.mem_map, List.mem_filterMap, id] at inside
  obtain ⟨⟨x, occurrences⟩, ⟨_, member, rfl⟩, rfl⟩ := inside
  obtain ⟨_, _, same⟩ := (except_mapM_ok _ all).1 _ member
  exact (reads_of_reactionOf same).2.2

/-- **The parallel composition of an accepted definition is a space.** -/
theorem own_of_recognized (accepted : recognize L = .ok shape) :
    OwnSpace L shape.soupSort shape.unit shape.reactions := by
  obtain ⟨found, alone, between, read, all, reactions⟩ := recognize_spec accepted
  obtain ⟨origin, result⟩ := except_mapM_ok _ all
  have reaction_of : ∀ reaction ∈ shape.reactions, ∃ rewrite ∈ L.rewrites, ∃ occurrences,
      reactionOf L shape.soupSort shape.bag shape.unit
        (L.rewrites.any fun r => classify L shape.soupSort r == .congruence) rewrite =
          .ok (some (reaction, occurrences)) := by
    intro reaction inside
    rw [reactions] at inside
    simp only [List.mem_map, List.mem_filterMap, id] at inside
    obtain ⟨⟨x, occurrences⟩, ⟨_, member, rfl⟩, rfl⟩ := inside
    obtain ⟨rewrite, listed, same⟩ := origin _ member
    exact ⟨rewrite, listed, occurrences, same⟩
  refine ⟨parallel_of_bag found alone, between, fun rewrite listed => ?_, fun reaction inside => ?_,
    fun reaction inside absent => ?_⟩
  · obtain ⟨kind, member, same⟩ := result rewrite listed
    cases kind with
    | none =>
      left
      unfold reactionOf at same
      split at same
      · exact congruence_of_classify ‹_›
      · cases same
      · repeat' split at same
        all_goals cases same
    | some pair =>
      right
      obtain ⟨reaction, occurrences⟩ := pair
      refine ⟨reaction, ?_, (reads_of_reactionOf same).1⟩
      rw [reactions]
      exact List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, member, rfl⟩, rfl⟩
  · obtain ⟨rewrite, listed, _, same⟩ := reaction_of reaction inside
    exact ⟨rewrite, listed, (reads_of_reactionOf same).1⟩
  · obtain ⟨_, _, _, same⟩ := reaction_of reaction inside
    obtain ⟨rewrite, listed, kind⟩ := List.any_eq_true.mp ((reads_of_reactionOf same).2.1 absent)
    exact ⟨rewrite, listed, congruence_of_classify (by simpa using kind)⟩

/-- The same for the verdict. -/
theorem own_of_accepted (accepted : verdict L = .accepted shape) :
    OwnSpace L shape.soupSort shape.unit shape.reactions :=
  own_of_recognized (recognize_of_accepted accepted)

end Verdict

end Mettapedia.GSLT.Compilation.Hosting.Soup
