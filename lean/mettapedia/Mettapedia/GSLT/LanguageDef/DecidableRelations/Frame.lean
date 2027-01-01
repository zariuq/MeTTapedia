module

public import Mettapedia.GSLT.LanguageDef.DecidableRelations.Membership
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching

/-!
# Frame monotonicity: non-membership needs a premise over the rest

A **local rule** rewrites a top-level bag with no premises, `{l₁, …, lₙ, ...rest} ~> {r₁, …, rₘ, ...rest}`, with
first-order patterns that do not mention `rest` (`LocalRule`). It reads and writes only what it matches, as the local
actions of separation logic do. From the bag with extra elements it steps to its result with the same extra elements
(`frame_step`), so a language of local rules is frame monotone (`frame_monotone`).

A rule guarded by non-membership is not. `{p, ...rest} ~> {p, p, ...rest}` if `p` is not a member of `rest` copies an
element that occurs once (`Copying.copyRule`):
- it steps from `{a}` to `{a, a}` (`Copying.copy_step`);
- nothing steps from `{a, a}`, so the frame `{a}` loses the step (`Copying.not_frame_monotone`).

So no language of local rules has its steps (`Copying.nonMembership_needs_premise`). Non-membership is not definable by
rules that leave the rest of the bag alone: it needs a premise over the rest, such as `forAll` with a complemented
disequality.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DecidableRelations

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.MatchSpec

/-! ## Bindings with an extended rest -/

/-- A collection value with extra elements appended. -/
def appendFrame (frame : List Pattern) : Pattern → Pattern
  | .collection kind elements none => .collection kind (elements ++ frame) none
  | value => value

/-- The bindings with the rest variable's collection extended by the frame. -/
def extendRest (rest : String) (frame : List Pattern) (bindings : Bindings) : Bindings :=
  bindings.map fun entry => if entry.1 = rest then (entry.1, appendFrame frame entry.2) else entry

/-- Extending the rest entry by entry. -/
theorem extendRest_cons (rest : String) (frame : List Pattern) (entry : String × Pattern) (bindings : Bindings) :
    extendRest rest frame (entry :: bindings) =
      (if entry.1 = rest then (entry.1, appendFrame frame entry.2) else entry) :: extendRest rest frame bindings :=
  rfl

/-- Bindings that do not name the rest are unchanged. -/
theorem extendRest_of_avoids {rest : String} {frame : List Pattern} :
    ∀ {bindings : Bindings}, (∀ entry ∈ bindings, entry.1 ≠ rest) → extendRest rest frame bindings = bindings
  | [], _ => rfl
  | entry :: bindings, avoids => by
      simp only [extendRest, List.map_cons, avoids entry (List.mem_cons_self ..), ite_false, List.cons.injEq, true_and]
      exact extendRest_of_avoids fun other member => avoids other (List.mem_cons_of_mem _ member)

/-- Extending the rest does not change what other names find. -/
theorem find?_extendRest_of_ne {rest name : String} {frame : List Pattern} (different : name ≠ rest)
    (bindings : Bindings) :
    (extendRest rest frame bindings).find? (·.1 == name) = bindings.find? (·.1 == name) := by
  unfold extendRest
  rw [List.find?_map]
  have sameTest : ((fun entry : String × Pattern => entry.1 == name) ∘
      fun entry => if entry.1 = rest then (entry.1, appendFrame frame entry.2) else entry) =
      fun entry => entry.1 == name := by
    funext entry
    by_cases isRest : entry.1 = rest <;> simp [isRest]
  rw [sameTest]
  cases found : bindings.find? (·.1 == name) with
  | none => rfl
  | some entry =>
      have named : entry.1 = name := by simpa using List.find?_some found
      have notRest : ¬ entry.1 = rest := fun isRest => different (named.symm.trans isRest)
      simp [notRest]

/-- **One step of a merge**: a new name is added in front, a known name must agree. -/
theorem mergeBindings_cons (accumulated : Bindings) (next : String × Pattern) (added : Bindings) :
    mergeBindings accumulated (next :: added) =
      match accumulated.find? (·.1 == next.1) with
      | none => mergeBindings (next :: accumulated) added
      | some (_, existing) => if existing == next.2 then mergeBindings accumulated added else none := by
  unfold mergeBindings
  rw [List.foldlM_cons]
  cases found : accumulated.find? (·.1 == next.1) with
  | none => simp only [found]; rfl
  | some entry =>
      obtain ⟨name, existing⟩ := entry
      simp only [found]
      by_cases agrees : existing == next.2
      · simp only [agrees, ite_true]; rfl
      · simp only [agrees, Bool.false_eq_true, ite_false]; rfl

/-- Merging a name the accumulated bindings lack adds it in front. -/
theorem mergeBindings_cons_of_missing {accumulated : Bindings} {next : String × Pattern} (added : Bindings)
    (missing : accumulated.find? (·.1 == next.1) = none) :
    mergeBindings accumulated (next :: added) = mergeBindings (next :: accumulated) added := by
  rw [mergeBindings_cons, missing]

/-- Merging a name the accumulated bindings have checks that the two values agree. -/
theorem mergeBindings_cons_of_found {accumulated : Bindings} {next : String × Pattern} (added : Bindings)
    {name : String} {existing : Pattern} (found : accumulated.find? (·.1 == next.1) = some (name, existing)) :
    mergeBindings accumulated (next :: added) = if existing == next.2 then mergeBindings accumulated added else none := by
  rw [mergeBindings_cons, found]

/-- A name absent from a list is not found in it. -/
theorem find?_eq_none_of_not_mem {name : String} {bindings : Bindings} (absent : name ∉ bindings.map Prod.fst) :
    bindings.find? (·.1 == name) = none := by
  rw [List.find?_eq_none]
  intro entry member same
  simp only [beq_iff_eq] at same
  exact absent (same ▸ List.mem_map_of_mem member)

/-- The names of merged bindings come from the two merged lists. -/
theorem mergeBindings_names : ∀ {accumulated added result : Bindings},
    mergeBindings accumulated added = some result →
      ∀ entry ∈ result, entry.1 ∈ accumulated.map Prod.fst ∨ entry.1 ∈ added.map Prod.fst
  | accumulated, [], result, merged => by
      simp only [mergeBindings_nil_right, Option.some.injEq] at merged
      intro entry member
      exact .inl (List.mem_map_of_mem (merged ▸ member))
  | accumulated, next :: added, result, merged => by
      intro entry member
      cases found : accumulated.find? (·.1 == next.1) with
      | none =>
          rw [mergeBindings_cons_of_missing added found] at merged
          rcases mergeBindings_names merged entry member with inFront | inAdded
          · rw [List.map_cons, List.mem_cons] at inFront
            rcases inFront with isNext | earlier
            · exact .inr (by rw [List.map_cons, isNext]; exact List.mem_cons_self ..)
            · exact .inl earlier
          · exact .inr (List.mem_cons_of_mem _ inAdded)
      | some known =>
          obtain ⟨name, existing⟩ := known
          rw [mergeBindings_cons_of_found added found] at merged
          split at merged
          · rcases mergeBindings_names merged entry member with early | inAdded
            · exact .inl early
            · exact .inr (List.mem_cons_of_mem _ inAdded)
          · cases merged

/-- **Merging keeps names distinct.** -/
theorem mergeBindings_nodup : ∀ {accumulated added result : Bindings}, (accumulated.map Prod.fst).Nodup →
    mergeBindings accumulated added = some result → (result.map Prod.fst).Nodup
  | accumulated, [], result, distinct, merged => by
      simp only [mergeBindings_nil_right, Option.some.injEq] at merged
      exact merged ▸ distinct
  | accumulated, next :: added, result, distinct, merged => by
      rw [mergeBindings_cons] at merged
      split at merged
      · rename_i missing
        refine mergeBindings_nodup ?_ merged
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun present => ?_, distinct⟩
        obtain ⟨entry, member, same⟩ := List.mem_map.mp present
        have := List.find?_eq_none.mp missing entry member
        simp [same] at this
      · split at merged
        · exact mergeBindings_nodup distinct merged
        · cases merged

/-- Merging extends the found entry of a name the accumulated bindings already have. -/
theorem find?_mergeBindings_of_found {name : String} : ∀ {accumulated added result : Bindings} {entry : String × Pattern},
    accumulated.find? (·.1 == name) = some entry → mergeBindings accumulated added = some result →
      result.find? (·.1 == name) = some entry
  | accumulated, [], result, entry, found, merged => by
      simp only [mergeBindings_nil_right, Option.some.injEq] at merged
      exact merged ▸ found
  | accumulated, next :: added, result, entry, found, merged => by
      rw [mergeBindings_cons] at merged
      split at merged
      · rename_i missing
        have different : ¬ (next.1 == name) = true := by
          intro same
          simp only [beq_iff_eq] at same
          rw [same] at missing
          rw [missing] at found
          cases found
        exact find?_mergeBindings_of_found (by simp [List.find?, different, found]) merged
      · split at merged
        · exact find?_mergeBindings_of_found found merged
        · cases merged

/-- Merging into bindings without a name gives the added list's entry of that name. -/
theorem find?_mergeBindings_of_missing {name : String} : ∀ {accumulated added result : Bindings},
    accumulated.find? (·.1 == name) = none → mergeBindings accumulated added = some result →
      result.find? (·.1 == name) = added.find? (·.1 == name)
  | accumulated, [], result, missing, merged => by
      simp only [mergeBindings_nil_right, Option.some.injEq] at merged
      rw [← merged, missing]
      rfl
  | accumulated, next :: added, result, missing, merged => by
      by_cases named : next.1 = name
      · subst named
        rw [mergeBindings_cons_of_missing added missing] at merged
        rw [find?_mergeBindings_of_found (entry := next) (by simp [List.find?]) merged]
        simp [List.find?]
      · have otherwise : (next.1 == name) = false := by simpa using named
        cases found : accumulated.find? (·.1 == next.1) with
        | none =>
            rw [mergeBindings_cons_of_missing added found] at merged
            rw [find?_mergeBindings_of_missing (by simp [List.find?, otherwise, missing]) merged]
            simp [List.find?, otherwise]
        | some entry =>
            obtain ⟨other, existing⟩ := entry
            rw [mergeBindings_cons_of_found added found] at merged
            split at merged
            · rw [find?_mergeBindings_of_missing missing merged]
              simp [List.find?, otherwise]
            · cases merged

/-- Extending the rest in bindings that merge only other names. -/
theorem mergeBindings_extendRest_of_avoids {rest : String} {frame : List Pattern} :
    ∀ {accumulated added result : Bindings}, (∀ entry ∈ added, entry.1 ≠ rest) →
      mergeBindings accumulated added = some result →
        mergeBindings (extendRest rest frame accumulated) added = some (extendRest rest frame result)
  | accumulated, [], result, _, merged => by
      simp only [mergeBindings_nil_right, Option.some.injEq] at merged ⊢
      exact congrArg _ merged
  | accumulated, next :: added, result, avoids, merged => by
      have notRest := avoids next (List.mem_cons_self ..)
      have tail := fun entry member => avoids entry (List.mem_cons_of_mem _ member)
      rw [mergeBindings_cons] at merged ⊢
      rw [find?_extendRest_of_ne notRest]
      split at merged
      · have extended : extendRest rest frame (next :: accumulated) = next :: extendRest rest frame accumulated := by
          simp [extendRest, notRest]
        rw [← extended]
        exact mergeBindings_extendRest_of_avoids tail merged
      · split at merged
        · rename_i agrees
          simp only [agrees, ite_true]
          exact mergeBindings_extendRest_of_avoids tail merged
        · cases merged

/-- **Extending the rest commutes with a merge**: into bindings that do not name the rest, of bindings that name it
at most once. -/
theorem mergeBindings_extendRest {rest : String} {frame : List Pattern} :
    ∀ {accumulated added result : Bindings}, (∀ entry ∈ accumulated, entry.1 ≠ rest) →
      (added.map Prod.fst).Nodup → mergeBindings accumulated added = some result →
        mergeBindings accumulated (extendRest rest frame added) = some (extendRest rest frame result)
  | accumulated, [], result, avoids, _, merged => by
      simp only [mergeBindings_nil_right, Option.some.injEq] at merged
      subst merged
      simp only [extendRest, List.map_nil, mergeBindings_nil_right]
      exact congrArg some (extendRest_of_avoids avoids).symm
  | accumulated, next :: added, result, avoids, distinct, merged => by
      rw [List.map_cons, List.nodup_cons] at distinct
      by_cases isRest : next.1 = rest
      · have laterAvoid : ∀ entry ∈ added, entry.1 ≠ rest := by
          intro entry member same
          exact distinct.1 (isRest ▸ same ▸ List.mem_map_of_mem member)
        have missing : accumulated.find? (·.1 == next.1) = none :=
          find?_eq_none_of_not_mem fun present => by
            obtain ⟨entry, member, same⟩ := List.mem_map.mp present
            exact avoids entry member (same.trans isRest)
        rw [mergeBindings_cons_of_missing added missing] at merged
        rw [extendRest_cons, ite_eq_left isRest, extendRest_of_avoids laterAvoid,
          mergeBindings_cons_of_missing (next := (next.1, appendFrame frame next.2)) added missing]
        have extendedAccumulated : extendRest rest frame (next :: accumulated) =
            (next.1, appendFrame frame next.2) :: accumulated := by
          rw [extendRest_cons, ite_eq_left isRest, extendRest_of_avoids avoids]
        rw [← extendedAccumulated]
        exact mergeBindings_extendRest_of_avoids laterAvoid merged
      · rw [extendRest_cons, ite_eq_right isRest]
        have nextAvoids : ∀ entry ∈ next :: accumulated, entry.1 ≠ rest := by
          intro entry member
          rcases List.mem_cons.mp member with same | earlier
          · exact same ▸ isRest
          · exact avoids entry earlier
        cases found : accumulated.find? (·.1 == next.1) with
        | none =>
            rw [mergeBindings_cons_of_missing added found] at merged
            rw [mergeBindings_cons_of_missing _ found]
            exact mergeBindings_extendRest nextAvoids distinct.2 merged
        | some entry =>
            obtain ⟨name, existing⟩ := entry
            rw [mergeBindings_cons_of_found added found] at merged
            rw [mergeBindings_cons_of_found _ found]
            split at merged
            · rename_i agrees
              rw [ite_eq_left agrees]
              exact mergeBindings_extendRest avoids distinct.2 merged
            · cases merged

/-! ## First-order patterns that avoid the rest -/

/-- **A first-order pattern that does not mention `name`**: applications of such patterns, and metavariables other
than `name`. -/
inductive Avoids (name : String) : Pattern → Prop
  | fvar {other : String} : other ≠ name → Avoids name (.fvar other)
  | apply {constructor : String} {arguments : List Pattern} :
      (∀ argument ∈ arguments, Avoids name argument) → Avoids name (.apply constructor arguments)

/-- What a match binds: distinct names, none of them the rest. -/
def BindsAvoiding (rest : String) (bindings : Bindings) : Prop :=
  (∀ entry ∈ bindings, entry.1 ≠ rest) ∧ (bindings.map Prod.fst).Nodup

/-- Merging two such matches gives one. -/
theorem BindsAvoiding.merge {rest : String} {first second merged : Bindings} (firstAvoids : BindsAvoiding rest first)
    (secondAvoids : BindsAvoiding rest second) (merging : mergeBindings first second = some merged) :
    BindsAvoiding rest merged := by
  refine ⟨fun entry member isRest => ?_, mergeBindings_nodup firstAvoids.2 merging⟩
  rcases mergeBindings_names merging entry member with inFirst | inSecond
  · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inFirst
    exact firstAvoids.1 other otherMember (same.trans isRest)
  · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inSecond
    exact secondAvoids.1 other otherMember (same.trans isRest)

/-- Matching argument lists whose arguments bind avoiding names binds avoiding names. -/
theorem bindsAvoiding_of_matchArgsRel {rest : String} :
    ∀ {patterns terms : List Pattern} {bindings : Bindings},
      (∀ pattern ∈ patterns, ∀ {term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
        BindsAvoiding rest bindings) →
      MatchArgsRel patterns terms bindings → BindsAvoiding rest bindings
  | [], _, _, _, related => by
      cases related
      exact ⟨by simp, by simp⟩
  | pattern :: patterns, _, _, inner, related => by
      cases related with
      | cons headRelated tailRelated merged =>
          exact (inner pattern (List.mem_cons_self ..) headRelated).merge
            (bindsAvoiding_of_matchArgsRel (fun other member => inner other (List.mem_cons_of_mem _ member))
              tailRelated) merged

/-- Matching a pattern that avoids the rest binds distinct names, none of them the rest. -/
theorem bindsAvoiding_of_matchRel {rest : String} {pattern : Pattern} (avoids : Avoids rest pattern) :
    ∀ {term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings → BindsAvoiding rest bindings := by
  induction avoids with
  | fvar different =>
      intro term bindings related
      cases related
      exact ⟨by simpa using different, by simp⟩
  | apply _ inner =>
      intro term bindings related
      cases related with
      | apply argumentsRelated _ => exact bindsAvoiding_of_matchArgsRel inner argumentsRelated

/-- A bag match of a leading pattern at a position of the stored elements, with a frame after them. -/
theorem matchBagRel_cons_append {pattern : Pattern} {taken stored frame : List Pattern} {rest : Option String}
    {kind : CollType} {head tail bindings : Bindings} (index : Nat) (inside : index < stored.length)
    (headRelated : MatchRel pattern stored[index] head)
    (tailRelated : MatchBagRel taken rest kind (stored.eraseIdx index ++ frame) tail)
    (merged : mergeBindings head tail = some bindings) :
    MatchBagRel (pattern :: taken) rest kind (stored ++ frame) bindings := by
  have position : index < (stored ++ frame).length := by
    rw [List.length_append]
    omega
  refine .cons index position ?_ ?_ merged
  · rw [List.getElem_append_left inside]
    exact headRelated
  · rw [List.eraseIdx_append_of_lt_length inside]
    exact tailRelated

/-- **Bag matching survives a frame**: matching avoiding patterns with a rest against a bag with extra elements binds
the rest to its former value with the extra elements. The bindings name each variable once, and the rest is bound to
a collection of the bag's elements. -/
theorem matchBagRel_frame {rest : String} {kind : CollType} {frame : List Pattern} :
    ∀ {taken stored : List Pattern} {bindings : Bindings}, MatchBagRel taken (some rest) kind stored bindings →
      (∀ pattern ∈ taken, Avoids rest pattern) →
      MatchBagRel taken (some rest) kind (stored ++ frame) (extendRest rest frame bindings) ∧
        (bindings.map Prod.fst).Nodup ∧
        ∃ remaining, (∀ x ∈ remaining, x ∈ stored) ∧
          bindings.find? (·.1 == rest) = some (rest, .collection kind remaining none)
  | [], stored, _, related, _ => by
      cases related
      refine ⟨?_, by simp, stored, fun _ member => member, by simp [List.find?]⟩
      have extended : extendRest rest frame [(rest, .collection kind stored none)] =
          [(rest, .collection kind (stored ++ frame) none)] := by
        simp [extendRest, appendFrame]
      rw [extended]
      exact .nilRest
  | pattern :: taken, stored, _, related, avoids => by
      cases related with
      | cons index inside headRelated restRelated merged =>
          have headAvoids := bindsAvoiding_of_matchRel (avoids _ (List.mem_cons_self ..)) headRelated
          obtain ⟨restFrame, restDistinct, remaining, remainingIn, restFound⟩ :=
            matchBagRel_frame restRelated (fun other member => avoids other (List.mem_cons_of_mem _ member))
          refine ⟨matchBagRel_cons_append index inside headRelated restFrame
              (mergeBindings_extendRest headAvoids.1 restDistinct merged),
            mergeBindings_nodup headAvoids.2 merged, remaining,
            fun x member => List.mem_of_mem_eraseIdx (remainingIn x member), ?_⟩
          rw [find?_mergeBindings_of_missing (find?_eq_none_of_not_mem fun present => by
            obtain ⟨entry, member, same⟩ := List.mem_map.mp present
            exact headAvoids.1 entry member same) merged]
          exact restFound

/-- Scoped application of a pattern avoiding the rest ignores the rest's value. -/
theorem applyBindingsScoped_extendRest {rest : String} {frame : List Pattern} {lhs : Pattern} {bindings : Bindings}
    {depth : Nat} {pattern : Pattern} (avoids : Avoids rest pattern) :
    applyBindingsScoped lhs (extendRest rest frame bindings) depth pattern =
      applyBindingsScoped lhs bindings depth pattern := by
  induction avoids with
  | fvar different =>
      simp only [applyBindingsScoped, find?_extendRest_of_ne different]
  | apply _ inner =>
      rw [applyBindingsScoped_apply, applyBindingsScoped_apply]
      congr 1
      exact List.map_congr_left inner

/-- Finding the rest in bindings with the rest extended. -/
theorem find?_extendRest_rest {rest : String} {frame : List Pattern} {bindings : Bindings} {kind : CollType}
    {remaining : List Pattern}
    (found : bindings.find? (·.1 == rest) = some (rest, .collection kind remaining none)) :
    (extendRest rest frame bindings).find? (·.1 == rest) =
      some (rest, .collection kind (remaining ++ frame) none) := by
  unfold extendRest
  rw [List.find?_map]
  have sameTest : ((fun entry : String × Pattern => entry.1 == rest) ∘
      fun entry => if entry.1 = rest then (entry.1, appendFrame frame entry.2) else entry) =
      fun entry => entry.1 == rest := by
    funext entry
    by_cases isRest : entry.1 = rest <;> simp [isRest]
  rw [sameTest, found]
  simp [appendFrame]

/-- The scoped applier on a collection: its elements, then the spliced rest. -/
theorem applyBindingsScoped_collection (lhs : Pattern) (bindings : Bindings) (depth : Nat) (kind : CollType)
    (elements : List Pattern) (rest : Option String) :
    applyBindingsScoped lhs bindings depth (.collection kind elements rest) =
      .collection kind (elements.map (applyBindingsScoped lhs bindings depth) ++
        (restSplice lhs bindings depth kind rest).1) (restSplice lhs bindings depth kind rest).2 := by
  simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]

/-- **A rest bound to first-order elements is spliced as they are.** -/
theorem restSplice_of_found {rest : String} {lhs : Pattern} {bindings : Bindings} {depth : Nat} {kind : CollType}
    {remaining : List Pattern}
    (found : bindings.find? (·.1 == rest) = some (rest, .collection kind remaining none))
    (remainingFirst : ∀ x ∈ remaining, FirstOrder x) :
    restSplice lhs bindings depth kind (some rest) = (remaining, none) := by
  have lifted : ∀ shift : Nat, remaining.map (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 shift) = remaining := by
    intro shift
    conv => rhs; rw [← List.map_id remaining]
    exact List.map_congr_left fun x member => liftBVars_firstOrder 0 shift (remainingFirst x member)
  simp only [restSplice, found, beq_self_eq_true, ↓reduceIte]
  split
  · rw [lifted]
  · rfl

/-! ## Local rules keep their steps under a frame -/

/-- **A local rule**: no premises, a top-level bag of first-order patterns with a rest on the left, and the same rest
after first-order patterns on the right, none of them mentioning the rest. It reads and writes only what it matches. -/
structure LocalRule (rule : RewriteRule) (kind : CollType) (rest : String) : Prop where
  notVector : kind ≠ .vec
  noPremises : rule.premises = []
  left : ∃ taken, rule.left = .collection kind taken (some rest) ∧ ∀ pattern ∈ taken, Avoids rest pattern
  right : ∃ made, rule.right = .collection kind made (some rest) ∧ ∀ pattern ∈ made, Avoids rest pattern

/-- A collection's elements with extra elements appended, as a term. -/
theorem appendFrame_collection (kind : CollType) (elements frame : List Pattern) :
    appendFrame frame (.collection kind elements none) = .collection kind (elements ++ frame) none := rfl

open Mettapedia.OSLF.MeTTaIL

/-- Patterns without binders form a list without binders. -/
theorem binderFreeList_of_forall : ∀ {patterns : List Pattern},
    (∀ pattern ∈ patterns, binderFree pattern = true) → binderFreeList patterns = true
  | [], _ => rfl
  | pattern :: patterns, free => by
      simp only [binderFreeList, Bool.and_eq_true]
      exact ⟨free pattern (List.mem_cons_self ..),
        binderFreeList_of_forall fun other member => free other (List.mem_cons_of_mem _ member)⟩

/-- A pattern avoiding a name has no binders. -/
theorem binderFree_of_avoids {rest : String} {pattern : Pattern} (avoids : Avoids rest pattern) :
    binderFree pattern = true := by
  induction avoids with
  | fvar _ => rfl
  | apply _ inner =>
      simp only [binderFree]
      exact binderFreeList_of_forall inner

/-- A local rule's left side has no binders. -/
theorem LocalRule.left_binderFree {rule : RewriteRule} {kind : CollType} {rest : String}
    (local_ : LocalRule rule kind rest) : binderFree rule.left = true := by
  obtain ⟨taken, leftShape, takenAvoid⟩ := local_.left
  rw [leftShape]
  simp only [binderFree]
  exact binderFreeList_of_forall fun pattern member => binderFree_of_avoids (takenAvoid pattern member)

/-- Recovery under no binders takes no arguments. -/
private theorem arguments_nil_of_recoverValue? {dependencies : List TypeExpr} {ambient : Nat}
    {arguments : List Pattern} {target : Pattern} {value : RuleBinding.ContextualValue}
    (recovered : RuleBinding.recoverValue? dependencies ambient 0 arguments target = some value) : arguments = [] := by
  unfold RuleBinding.recoverValue? at recovered
  split at recovered <;> try cases recovered
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at recovered
  obtain ⟨indices, spine, -⟩ := recovered
  obtain ⟨shape, local_, -⟩ := RuleBinding.variableSpine?_arguments spine
  cases indices with
  | nil => exact shape
  | cons index _ => exact absurd (local_ index (List.mem_cons_self ..)) (Nat.not_lt_zero _)

/-- **A local rule that matches some term reads its left side by capture**: under no binders, an occurrence reads only
when its declaration gives it no arguments, as its binding occurrence, and a match reads every occurrence. -/
theorem LocalRule.leftByCapture_of_matched {rule : RewriteRule} {kind : CollType} {rest : String}
    (local_ : LocalRule rule kind rest) {source : Pattern} {initial : Bindings}
    (matched : initial ∈ matchRule rule source) : leftByCapture rule = true := by
  have free := local_.left_binderFree
  cases declared : rule.bindings with
  | none => exact leftByCapture_of_binderFree declared free
  | some spec =>
      simp only [leftByCapture, declared, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
      intro entry inside
      have atDepth := depth_of_mem_spineOccurrences_of_binderFree _ .left [] 0 rule.left free entry inside
      obtain ⟨depth, captured⟩ := Option.isSome_iff_exists.mp
        (captureDepth_isSome_of_mem_spineOccurrences _ .left [] 0 rule.left entry inside)
      have zero := captureDepth_of_binderFree _ 0 _ free depth captured
      subst zero
      refine ⟨by rw [captured, atDepth], ?_⟩
      obtain ⟨met, reads⟩ := DeclaredInstantiation.exists_read_of_mem_matchPatternReading
        (· == ·) (ruleReading rule) (leftCapture rule) .left rule.left source [] 0 initial matched entry inside
      rw [ruleReading_of_declared declared, atDepth] at reads
      obtain ⟨read, readsSome⟩ := Option.isSome_iff_exists.mp reads
      simp only [declaredReading, captured, Option.getD_some, Option.bind_eq_bind, Option.bind_eq_some_iff]
        at readsSome
      obtain ⟨dependencies, declaredDependencies, arguments, supplied, contextual, recovered, binding, bound,
        instantiated⟩ := readsSome
      have noArguments := arguments_nil_of_recoverValue? recovered
      subst noArguments
      obtain ⟨dependencies', declaredDependencies', lengths⟩ := RuleBinding.arguments?_length supplied
      rw [declaredDependencies] at declaredDependencies'
      cases declaredDependencies'
      have bindingLength := (DeclaredInstantiation.instantiateValue?_eq_some instantiated).1
      rw [(RuleBinding.recoverValue?_context _ _ _ _ _ _ recovered).1, ← lengths, List.length_nil,
        List.length_eq_zero_iff] at bindingLength
      subst bindingLength
      unfold receivesCaptureBinders
      rw [supplied, atDepth, bound]
      decide

/-- **A local rule that matches some term is matched plainly** on every term. -/
theorem LocalRule.matchRule_eq {rule : RewriteRule} {kind : CollType} {rest : String}
    (local_ : LocalRule rule kind rest) {source : Pattern} {initial : Bindings}
    (matched : initial ∈ matchRule rule source) (term : Pattern) :
    matchRule rule term = matchPattern rule.left term :=
  matchRule_eq_matchPattern (local_.leftByCapture_of_matched matched) term

private theorem substitute_firstOrder (assignment : ContextSubstitution.Assignment)
    {term : Pattern} (ground : FirstOrder term) :
    ContextSubstitution.substitute assignment term = term := by
  induction ground with
  | @apply constructor arguments _ inner =>
      simp only [ContextSubstitution.substitute, ContextSubstitution.substituteList_eq_map]
      congr 1
      conv => rhs; rw [← List.map_id arguments]
      exact List.map_congr_left inner

private theorem substitute_ground_collection (assignment : ContextSubstitution.Assignment)
    (kind : CollType) {elements : List Pattern} (ground : ∀ x ∈ elements, FirstOrder x) :
    ContextSubstitution.substitute assignment (.collection kind elements none) =
      .collection kind elements none := by
  simp only [ContextSubstitution.substitute, ContextSubstitution.substituteList_eq_map]
  congr 1
  conv => rhs; rw [← List.map_id elements]
  exact List.map_congr_left fun x member => substitute_firstOrder assignment (ground x member)

/-- A first-order term reaches no bound variable. -/
private theorem looseBVarRange_firstOrder {term : Pattern} (first : FirstOrder term) : term.looseBVarRange = 0 := by
  induction first with
  | @apply constructor arguments _ inner =>
      show Pattern.looseBVarRangeList arguments = 0
      have zero : ∀ patterns : List Pattern, (∀ x ∈ patterns, x.looseBVarRange = 0) →
          Pattern.looseBVarRangeList patterns = 0 := by
        intro patterns
        induction patterns with
        | nil => intro _; rfl
        | cons x more recurse =>
            intro each
            simp only [Pattern.looseBVarRangeList, each x List.mem_cons_self,
              recurse fun y member => each y (List.mem_cons_of_mem x member), Nat.max_self]
      exact zero arguments inner

/-- A closed collection of first-order terms reaches no bound variable. -/
private theorem looseBVarRange_ground_collection (kind : CollType) {elements : List Pattern}
    (ground : ∀ x ∈ elements, FirstOrder x) : (Pattern.collection kind elements none).looseBVarRange = 0 := by
  show Pattern.looseBVarRangeList elements = 0
  induction elements with
  | nil => rfl
  | cons x more recurse =>
      simp only [Pattern.looseBVarRangeList, looseBVarRange_firstOrder (ground x List.mem_cons_self),
        recurse fun y member => ground y (List.mem_cons_of_mem x member), Nat.max_self]

/-- Appending first-order elements to a collection does not change the binders it reaches. -/
private theorem looseBVarRangeList_append_ground {frame : List Pattern} (frameGround : ∀ x ∈ frame, FirstOrder x) :
    ∀ elements : List Pattern, Pattern.looseBVarRangeList (elements ++ frame) = Pattern.looseBVarRangeList elements
  | [] => by
      simp only [List.nil_append]
      exact looseBVarRange_ground_collection .vec frameGround
  | x :: more => by
      simp only [List.cons_append, Pattern.looseBVarRangeList, looseBVarRangeList_append_ground frameGround more]

/-- A value with first-order elements appended reaches the binders it reaches. -/
private theorem appendFrame_looseBVarRange {frame : List Pattern} (frameGround : ∀ x ∈ frame, FirstOrder x)
    (value : Pattern) : (appendFrame frame value).looseBVarRange = value.looseBVarRange := by
  cases value with
  | collection kind elements tail =>
      cases tail with
      | none => exact looseBVarRangeList_append_ground frameGround elements
      | some _ => rfl
  | _ => rfl

/-- **Extending the rest by first-order elements keeps the support of the bindings.** -/
private theorem support_extendRest (sites : Pattern) {rest : String} {frame : List Pattern}
    (frameGround : ∀ x ∈ frame, FirstOrder x) : ∀ bindings : Bindings,
      DeclaredInstantiation.support sites (extendRest rest frame bindings) =
        DeclaredInstantiation.support sites bindings
  | [] => rfl
  | entry :: more => by
      have later := support_extendRest (rest := rest) sites frameGround more
      unfold DeclaredInstantiation.support at later ⊢
      rw [extendRest_cons, List.foldr_cons, List.foldr_cons, later]
      split <;> simp [appendFrame_looseBVarRange frameGround]

/-- **The contextual values of closed values every substitution fixes differ only in their bodies.** -/
private theorem contextualValue?_closed (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (ambient : Nat) (name : String) {value other : Pattern} (closed : value.looseBVarRange = 0)
    (fixed : ∀ assignment, ContextSubstitution.substitute assignment value = value)
    (otherClosed : other.looseBVarRange = 0)
    (otherFixed : ∀ assignment, ContextSubstitution.substitute assignment other = other) :
    DeclaredInstantiation.contextualValue? rule spec sites ambient name other =
      (DeclaredInstantiation.contextualValue? rule spec sites ambient name value).map
        fun contextual => { contextual with body := other } := by
  have inScope : ∀ depth, value.isWellScopedAt depth = true := fun depth =>
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have otherScoped : ∀ depth, other.isWellScopedAt depth = true := fun depth =>
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  unfold DeclaredInstantiation.contextualValue? RuleBinding.recoverValue? RuleBinding.instantiateValue?
  simp only [closed, otherClosed, Nat.zero_sub, Nat.zero_le, ↓reduceIte, inScope, otherScoped, fixed, otherFixed,
    Bool.not_true, Bool.false_eq_true, bne_self_eq_false, Option.bind_eq_bind]
  cases RuleBinding.dependencies? spec name with
  | none => rfl
  | some dependencies =>
      simp only [Option.bind_some]
      cases DeclaredInstantiation.bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name with
      | none => rfl
      | some binding =>
          simp only [Option.bind_some]
          cases RuleBinding.variableSpine? ((captureDepth name 0 sites).getD 0) binding with
          | none => rfl
          | some indices =>
              simp only [Option.bind_some]
              split_ifs <;> simp_all

/-- The instances of closed values every substitution fixes are the values. -/
private theorem instantiateValue?_closed {dependencies : List TypeExpr} {valueAmbient ambient depth : Nat}
    {arguments : List Pattern} {value other : Pattern} (closed : value.looseBVarRange = 0)
    (fixed : ∀ assignment, ContextSubstitution.substitute assignment value = value)
    (otherClosed : other.looseBVarRange = 0)
    (otherFixed : ∀ assignment, ContextSubstitution.substitute assignment other = other) :
    RuleBinding.instantiateValue? ⟨dependencies, valueAmbient, other⟩ ambient depth arguments =
      (RuleBinding.instantiateValue? ⟨dependencies, valueAmbient, value⟩ ambient depth arguments).map
        fun _ => other := by
  have inScope : ∀ depth, value.isWellScopedAt depth = true := fun depth =>
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have otherScoped : ∀ depth, other.isWellScopedAt depth = true := fun depth =>
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  unfold RuleBinding.instantiateValue?
  simp only [inScope, otherScoped, fixed, otherFixed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- A pattern avoiding the rest holds no occurrence of it. -/
private theorem not_rest_of_avoids {rest : String} {pattern : Pattern} (avoids : Avoids rest pattern) :
    ∀ name ∈ pattern.freeFvarNames, name ≠ rest := by
  induction avoids with
  | fvar different =>
      intro name inside
      simp only [Pattern.freeFvarNames, List.mem_singleton] at inside
      exact inside ▸ different
  | @apply constructor arguments _ inner =>
      intro name inside
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_flatMap] at inside
      obtain ⟨argument, member, named⟩ := inside
      exact inner argument member name named

/-- A local rule's binding sites have no binder, so it uses every value where it is captured or deeper. -/
theorem LocalRule.keepsCaptures {rule : RewriteRule} {kind : CollType} {rest : String}
    (local_ : LocalRule rule kind rest) : ReferenceStep.keepsCaptures (captureSites rule) rule.right = true :=
  keepsCaptures_of_binderFree (by
    simp [captureSites, captureSitesOf, local_.noPremises, binderFree, binderFreeList, local_.left_binderFree]) _

/-- The frame action commutes with the actual reduct, including refusal by a declaration. -/
theorem ruleReduct?_local_frame {rule : RewriteRule} {kind : CollType} {rest : String}
    (local_ : LocalRule rule kind rest) {bindings : Bindings} {remaining frame : List Pattern}
    (found : bindings.find? (·.1 == rest) = some (rest, .collection kind remaining none))
    (ground : ∀ x ∈ remaining, FirstOrder x) (frameGround : ∀ x ∈ frame, FirstOrder x) :
    ruleReduct? rule (extendRest rest frame bindings) =
      (ruleReduct? rule bindings).map (appendFrame frame) := by
  obtain ⟨made, rightShape, madeAvoid⟩ := local_.right
  have extended : ∀ x ∈ remaining ++ frame, FirstOrder x := by
    intro x inside
    rcases List.mem_append.mp inside with earlier | framed
    · exact ground x earlier
    · exact frameGround x framed
  have applied : applyBindingsScoped (captureSites rule) (extendRest rest frame bindings) 0 rule.right =
      appendFrame frame (applyBindingsScoped (captureSites rule) bindings 0 rule.right) := by
    simp only [rightShape, applyBindingsScoped_collection, restSplice_of_found found ground,
      restSplice_of_found (find?_extendRest_rest found) extended, appendFrame_collection, List.append_assoc]
    have equal : made.map (applyBindingsScoped (captureSites rule) (extendRest rest frame bindings) 0) =
        made.map (applyBindingsScoped (captureSites rule) bindings 0) :=
      List.map_congr_left fun pattern member => applyBindingsScoped_extendRest (madeAvoid pattern member)
    rw [equal]
  cases declared : rule.bindings with
  | none =>
      rw [ruleReduct?_of_undeclared declared local_.keepsCaptures,
        ruleReduct?_of_undeclared declared local_.keepsCaptures, Option.map_some, applied]
  | some spec =>
      cases reads : readsByCapture rule with
      | true =>
          rw [ruleReduct?_of_readsByCapture reads, ruleReduct?_of_readsByCapture reads, Option.map_some, applied]
      | false =>
          rw [ruleReduct?_of_declared declared reads, ruleReduct?_of_declared declared reads]
          rw [support_extendRest (captureSites rule) frameGround bindings]
          set ambient := DeclaredInstantiation.support (captureSites rule) bindings
          have remainingClosed := looseBVarRange_ground_collection kind ground
          have extendedClosed := looseBVarRange_ground_collection kind extended
          have others : ∀ name, name ≠ rest →
              ScopedRuleMatching.lookup (DeclaredInstantiation.assignment rule spec (captureSites rule) ambient
                (extendRest rest frame bindings)) name =
                ScopedRuleMatching.lookup (DeclaredInstantiation.assignment rule spec (captureSites rule) ambient
                  bindings) name := fun name different => by
            rw [DeclaredInstantiation.lookup_assignment, DeclaredInstantiation.lookup_assignment,
              find?_extendRest_of_ne different]
          have restValue : ScopedRuleMatching.lookup (DeclaredInstantiation.assignment rule spec (captureSites rule)
              ambient (extendRest rest frame bindings)) rest =
              (ScopedRuleMatching.lookup (DeclaredInstantiation.assignment rule spec (captureSites rule) ambient
                bindings) rest).map fun contextual =>
                  { contextual with body := .collection kind (remaining ++ frame) none } := by
            rw [DeclaredInstantiation.lookup_assignment, DeclaredInstantiation.lookup_assignment,
              find?_extendRest_rest found, found]
            exact contextualValue?_closed rule spec (captureSites rule) ambient rest remainingClosed
              (fun _ => substitute_ground_collection _ kind ground) extendedClosed
              (fun _ => substitute_ground_collection _ kind extended)
          have restBody : ∀ contextual, ScopedRuleMatching.lookup (DeclaredInstantiation.assignment rule spec
              (captureSites rule) ambient bindings) rest = some contextual →
                contextual = { contextual with body := .collection kind remaining none } := by
            intro contextual assigned
            rw [DeclaredInstantiation.lookup_assignment, found] at assigned
            have again := contextualValue?_closed rule spec (captureSites rule) ambient rest remainingClosed
              (fun _ => substitute_ground_collection _ kind ground) remainingClosed
              (fun _ => substitute_ground_collection _ kind ground)
            simp only [Option.bind_some] at assigned
            rw [assigned, Option.map_some, Option.some.injEq] at again
            exact again
          have explicitSame := ScopedRuleMatching.instantiateArgsWith?_congr Substitution.instantiateBVar rule rule
            spec ambient .right (fun _ _ => rfl)
            (DeclaredInstantiation.assignment rule spec (captureSites rule) ambient (extendRest rest frame bindings))
            (DeclaredInstantiation.assignment rule spec (captureSites rule) ambient bindings) made [] 0 0
            fun name inside => by
              simp only [List.mem_flatMap] at inside
              obtain ⟨pattern, member, named⟩ := inside
              exact others name (not_rest_of_avoids (madeAvoid pattern member) name named)
          unfold DeclaredInstantiation.declaredReduct? ScopedRuleMatching.reduct? ScopedRuleMatching.instantiateAt?
          rw [rightShape]
          simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, explicitSame, restValue]
          cases ScopedRuleMatching.instantiateArgsWith? Substitution.instantiateBVar rule spec ambient .right [] 0
              (DeclaredInstantiation.assignment rule spec (captureSites rule) ambient bindings) 0 made with
          | none => rfl
          | some explicit =>
              simp only [Option.bind_some]
              cases assigned : ScopedRuleMatching.lookup (DeclaredInstantiation.assignment rule spec
                  (captureSites rule) ambient bindings) rest with
              | none => rfl
              | some contextual =>
                  have bodyIs := restBody contextual assigned
                  obtain ⟨dependencies, contextAmbient, body⟩ := contextual
                  simp only [RuleBinding.ContextualValue.mk.injEq, true_and] at bodyIs
                  subst bodyIs
                  simp only [Option.map_some, Option.bind_some]
                  cases RuleBinding.arguments? rule spec rest .right ([] ++ [made.length]) with
                  | none => rfl
                  | some arguments =>
                      simp only [Option.bind_some]
                      rw [instantiateValue?_closed (value := .collection kind remaining none) remainingClosed
                        (fun _ => substitute_ground_collection _ kind ground) extendedClosed
                        (fun _ => substitute_ground_collection _ kind extended)]
                      cases instance' : RuleBinding.instantiateValue? ⟨dependencies, contextAmbient,
                          .collection kind remaining none⟩ ambient 0 arguments with
                      | none => rfl
                      | some result =>
                          have again := instantiateValue?_closed (dependencies := dependencies)
                            (valueAmbient := contextAmbient) (ambient := ambient) (depth := 0) (arguments := arguments)
                            remainingClosed (fun _ => substitute_ground_collection _ kind ground) remainingClosed
                            (fun _ => substitute_ground_collection _ kind ground)
                          rw [instance', Option.map_some, Option.some.injEq] at again
                          subst again
                          simp [appendFrame, List.append_assoc]

private def frameControl (declaration : RuleBindingSpec) : RewriteRule :=
  ⟨"WriteAndRetain", [("tail", .base "Store")], [],
    .collection .hashBag [] (some "tail"),
    .collection .hashBag [.apply "Written" []] (some "tail"), some declaration⟩

private def frameControlBindings : Bindings :=
  [("tail", .collection .hashBag [.apply "Original" []] none)]

example :
    let rule := frameControl ⟨[("tail", [])], []⟩
    ruleReduct? rule (extendRest "tail" [.apply "Added" []] frameControlBindings) =
      some (.collection .hashBag [.apply "Written" [], .apply "Original" [], .apply "Added" []] none) := by
  decide +kernel

example :
    let rule := frameControl ⟨[], []⟩
    ruleReduct? rule frameControlBindings = none ∧
    ruleReduct? rule (extendRest "tail" [.apply "Added" []] frameControlBindings) = none := by
  decide +kernel


/-- **A local rule's step carries a frame along**: from the bag with extra first-order elements it steps to its result
with the same extra elements. -/
theorem frame_step {relEnv : RelationEnv} {language : LanguageDef.Source} {rule : RewriteRule} {kind : CollType}
    {rest : String} (local_ : LocalRule rule kind rest) (member : rule ∈ language.rewrites)
    {stored frame : List Pattern} (storedFirst : ∀ x ∈ stored, FirstOrder x) (frameFirst : ∀ x ∈ frame, FirstOrder x)
    {initial : Bindings} (matched : initial ∈ matchRule rule (.collection kind stored none))
    {target : Pattern} (reduced : ruleReduct? rule initial = some target) :
    ∃ witness, Fixed.StepValid relEnv language (.collection kind (stored ++ frame) none) witness
      (appendFrame frame target) := by
  have plain := local_.matchRule_eq matched
  rw [plain] at matched
  obtain ⟨taken, leftShape, takenAvoid⟩ := local_.left
  rw [leftShape] at matched
  have related := matchPattern_sound matched
  cases related with
  | collection _ bagRelated =>
    obtain ⟨frameRelated, _, remaining, remainingIn, found⟩ := matchBagRel_frame (frame := frame) bagRelated takenAvoid
    have frameMatched : extendRest rest frame initial ∈
        matchPattern rule.left (.collection kind (stored ++ frame) none) := by
      rw [leftShape]
      exact matchRel_complete (.collection local_.notVector frameRelated)
    have premises : Fixed.PremisesValid relEnv language (captureSites rule) (extendRest rest frame initial) rule.premises []
        (extendRest rest frame initial) := by
      rw [local_.noPremises]
      exact .nil _
    obtain ⟨index, rulePosition⟩ := List.mem_iff_getElem?.mp member
    have remainingFirst : ∀ x ∈ remaining, FirstOrder x := fun x inRemaining => storedFirst x (remainingIn x inRemaining)
    have framed := ruleReduct?_local_frame local_ (frame := frame) found remainingFirst frameFirst
    rw [reduced] at framed
    exact ⟨_, .rule rulePosition (by rw [Inputs.left_literal,plain]; exact frameMatched) premises framed⟩
  | vectorRest _ _ => exact absurd rfl local_.notVector

/-- The data of a step: a rule of the language matched the term, its premises held, and the target is its right side. -/
theorem stepValid_rule_cases {relEnv : RelationEnv} {language : LanguageDef.Source} {term target : Pattern}
    {witness : Witness} (step : Fixed.StepValid relEnv language term witness target) :
    ∃ rule ∈ language.rewrites, ∃ initial final witnesses, initial ∈ matchRule rule term ∧
      Fixed.PremisesValid relEnv language (captureSites rule) initial rule.premises witnesses final ∧
      ruleReduct? rule final = some target := by
  cases step with
  | rule found matched premises reduced =>
      exact ⟨_, List.mem_of_getElem? found, _, _, _, matched, premises, reduced⟩

/-- **A language whose rules are local is frame monotone**: each step from a bag of first-order elements is matched by a
step from the bag with extra first-order elements to the result with them. -/
theorem frame_monotone {relEnv : RelationEnv} {language : LanguageDef.Source} {kind : CollType}
    (locals : ∀ rule ∈ language.rewrites, ∃ rest, LocalRule rule kind rest) {stored frame : List Pattern}
    (storedFirst : ∀ x ∈ stored, FirstOrder x) (frameFirst : ∀ x ∈ frame, FirstOrder x) {witness : Witness}
    {target : Pattern} (step : Fixed.StepValid relEnv language (.collection kind stored none) witness target) :
    ∃ witness', Fixed.StepValid relEnv language (.collection kind (stored ++ frame) none) witness'
      (appendFrame frame target) := by
  obtain ⟨rule, member, initial, final, witnesses, matched, premises, reduced⟩ := stepValid_rule_cases step
  obtain ⟨rest, local_⟩ := locals rule member
  rw [local_.noPremises] at premises
  cases premises
  exact frame_step local_ member storedFirst frameFirst matched reduced


/-! ## A rule guarded by non-membership is not frame monotone -/

namespace Copying

/-- One constant. -/
def signature : List (String × Nat) := [("A", 0)]

/-- The constant. -/
def a : Pattern := .apply "A" []

theorem a_over : TermOf signature a := .apply (by simp [signature]) (by simp)

theorem a_firstOrder : FirstOrder a := a_over.firstOrder

/-- `{p, ...rest} ~> {p, p, ...rest}` if `p` is not a member of `rest`: copy an element that occurs once. -/
def copyRule : RewriteRule :=
  ⟨"CopyOnce", [], [nonMemberPremise], .collection .hashBag [.fvar "p"] (some "rest"),
    .collection .hashBag [.fvar "p", .fvar "p"] (some "rest"), none⟩

theorem copyRule_leftByCapture : leftByCapture copyRule = true := leftByCapture_of_binderFree rfl rfl

/-- The copying rule, with the equality and disequality of its signature. -/
def language : LanguageDef.Source := ⟨"CopyOnce", [], [], [], disequalityRules signature ++ [copyRule]⟩

theorem private_ : Private language signature := by
  intro rule member notGenerated arguments
  simp only [language, List.mem_append, List.mem_singleton] at member
  rcases member with generated | rfl
  · exact absurd generated notGenerated
  · simp only [matchRule_eq_matchPattern copyRule_leftByCapture]
    constructor <;> simp [copyRule, matchPattern]

/-- The copying rule applied to an element and the rest of a bag of first-order elements. -/
theorem copy_result {lhs element : Pattern} {elements : List Pattern} (elementFirst : FirstOrder element)
    (elementsFirst : ∀ x ∈ elements, FirstOrder x) :
    applyBindingsScoped lhs (nonMemberBindings element (.collection .hashBag elements none)) 0 copyRule.right =
      .collection .hashBag (element :: element :: elements) none := by
  have copied : applyBindingsScoped lhs (nonMemberBindings element (.collection .hashBag elements none)) 0
      (.fvar "p") = element :=
    applyBindingsScoped_fvar elementFirst (by simp [applyBindings, List.find?])
  have spliced : restSplice lhs (nonMemberBindings element (.collection .hashBag elements none)) 0 .hashBag
      (some "rest") = (elements, none) :=
    restSplice_of_found (by simp [List.find?]) elementsFirst
  show applyBindingsScoped lhs _ 0 (.collection .hashBag [.fvar "p", .fvar "p"] (some "rest")) = _
  rw [applyBindingsScoped_collection, spliced, List.map_cons, List.map_cons, List.map_nil, copied]
  rfl

/-- **The copying rule steps from `{a}` to `{a, a}`**: the rest is empty, so `a` occurs once. -/
theorem copy_step (relEnv : RelationEnv) :
    ∃ witness, Fixed.StepValid relEnv language (.collection .hashBag [a] none) witness (.collection .hashBag [a, a] none) := by
  have matched : nonMemberBindings a (.collection .hashBag [] none) ∈
      matchPattern copyRule.left (.collection .hashBag [a] none) := by
    simp [copyRule, matchPattern, matchBag, mergeBindings]
  have premises : Fixed.PremisesValid relEnv language (captureSites copyRule)
      (nonMemberBindings a (.collection .hashBag [] none)) copyRule.premises [.forAll []]
      (nonMemberBindings a (.collection .hashBag [] none)) :=
    .cons (.forAll (kind := .hashBag) (elements := []) (by simp [Bindings.lookup, List.find?]) .nil) (.nil _)
  obtain ⟨index, position⟩ := List.mem_iff_getElem?.mp (show copyRule ∈ language.rewrites by simp [language])
  have reduced : ruleReduct? copyRule (nonMemberBindings a (.collection .hashBag [] none)) =
      some (.collection .hashBag [a, a] none) := by
    rw [ruleReduct?_of_undeclared (rfl : copyRule.bindings = none) (keepsCaptures_of_binderFree rfl _),
      copy_result a_firstOrder (by simp)]
  exact ⟨_, .rule position (by rw [Inputs.left_literal,matchRule_eq_matchPattern copyRule_leftByCapture]; exact matched) premises
    reduced⟩

/-- **Nothing steps from `{a, a}`**: the copying rule binds the rest to `{a}`, where `a` is a member, and the
disequality rules do not match a bag. -/
theorem no_step_from_pair (relEnv : RelationEnv) {witness : Witness} {target : Pattern} :
    ¬ Fixed.StepValid relEnv language (.collection .hashBag [a, a] none) witness target := by
  intro step
  obtain ⟨rule, member, initial, final, witnesses, matched, premises, -⟩ := stepValid_rule_cases step
  simp only [language, List.mem_append, List.mem_singleton] at member
  rcases member with generated | rfl
  · rw [matchRule_of_mem_disequalityRules generated] at matched
    rcases mem_disequalityRules generated with rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    all_goals simp [equalRule, clashRule, argumentRule, constructorPattern, matchPattern] at matched
  · rw [matchRule_eq_matchPattern copyRule_leftByCapture] at matched
    have bound : initial = nonMemberBindings a (.collection .hashBag [a] none) := by
      simp [copyRule, matchPattern, matchBag, mergeBindings, a] at matched
      exact matched
    subst bound
    cases premises with
    | cons premise rest =>
        cases premise with
        | base isBaseTrue _ => simp [nonMemberPremise, isBase] at isBaseTrue
        | step endpoints _ _ _ => simp [nonMemberPremise, stepEndpoints] at endpoints
        | forAll found valid =>
            simp only [Bindings.lookup, List.find?, beq_self_eq_true, Option.map_some,
              Option.some.injEq, Pattern.collection.injEq] at found
            obtain ⟨rfl, rfl, -⟩ := found
            have unequal := unequal_of_forAllValid a_firstOrder valid (by simp [a_firstOrder]) a (by simp)
            exact ne_of_derives_unequal private_ a_firstOrder a_firstOrder unequal rfl

/-- **The copying rule is not frame monotone**: it steps from `{a}` to `{a, a}`, but with a frame `{a}` there is no
step to `{a, a, a}`. -/
theorem not_frame_monotone (relEnv : RelationEnv) :
    (∃ witness, Fixed.StepValid relEnv language (.collection .hashBag [a] none) witness (.collection .hashBag [a, a] none)) ∧
      ¬ ∃ witness, Fixed.StepValid relEnv language (.collection .hashBag ([a] ++ [a]) none) witness
        (appendFrame [a] (.collection .hashBag [a, a] none)) :=
  ⟨copy_step relEnv, fun ⟨_, step⟩ => no_step_from_pair relEnv step⟩

/-- **Non-membership needs a premise over the rest**: no language of local rules has the steps of the copying rule on
bags of first-order terms. -/
theorem nonMembership_needs_premise (relEnv : RelationEnv) :
    ¬ ∃ other : LanguageDef.Source, (∀ rule ∈ other.rewrites, ∃ rest, LocalRule rule .hashBag rest) ∧
      ∀ stored : List Pattern, (∀ x ∈ stored, FirstOrder x) → ∀ target : Pattern,
        ((∃ witness, Fixed.StepValid relEnv other (.collection .hashBag stored none) witness target) ↔
          (∃ witness, Fixed.StepValid relEnv language (.collection .hashBag stored none) witness target)) := by
  rintro ⟨other, locals, same⟩
  have single : ∀ x ∈ [a], FirstOrder x := by simp [a_firstOrder]
  obtain ⟨_, step⟩ := (same [a] single _).mpr (copy_step relEnv)
  obtain ⟨_, framed⟩ := frame_monotone locals single single step
  obtain ⟨_, copied⟩ := (same ([a] ++ [a]) (by simp [a_firstOrder]) _).mp ⟨_, framed⟩
  exact no_step_from_pair relEnv copied

end Copying

end Mettapedia.GSLT.LanguageDef.DecidableRelations
