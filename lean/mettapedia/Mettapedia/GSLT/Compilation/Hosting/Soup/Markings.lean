module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnRuns

/-!
# A bag is a space: Petri nets

The simplest space. In a Petri net a marking `{A, A, B}` is a bag of places, and a transition
`{A, B, ...rest} ~> {C, D, ...rest}` takes a token from `A` and one from `B` and puts one in `C` and one in `D`. The
marking is a term of one sort and its tokens are terms of another, so bags are never nested: there is nothing to open
and no unit to drop.

If the transitions of a definition have this form (`OwnMarkings`), then the marking is a space whose atoms are the
tokens, and each transition is a transform that takes some atoms and puts in others:

* two markings are equal exactly when their tokens are, one to one (`marking_equal_iff`);
* a marking goes to another in one step exactly when one transform takes the tokens of the first to those of the second
  (`marking_step_iff`);
* so markings and spaces are one theory, with the same runs (`markings`).

Tokens may be any terms: they may have parts, binders and equations of their own, up to which they are compared. If no
equation is about their sorts, as in a Petri net, then they are compared as they are written (`same_iff_eq`). A
transition may even take a token whatever it is, `{x, ...rest} ~> {f(x), ...rest}`.

`markingShape?` reads the transforms from the definition or refuses it (`own_of_markingShape`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.GSLT
open Mettapedia.GSLT.GSLT (StructuralIsomorphism)
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt theoryAt closed outside)

/-! ## The form of the definition -/

/-- The rewrite takes some members of a bag and puts in others; the rest is only handed on. -/
def Beside (rewrite : RewriteRule) (reaction : ReactionShape) : Prop :=
  rewrite.premises = [] ∧ ∃ rest, reaction.rest = some rest ∧
    rewrite.left = .collection .hashBag reaction.take (some rest) ∧
    rewrite.right = .collection .hashBag reaction.make (some rest) ∧
    ∀ form ∈ reaction.take ++ reaction.make, rest ∉ form.freeFvarNames

/-- **The terms of the sort `sort` are bags of terms of another sort**, written as plain collections, and no equation is
about the bags. -/
structure Bags (language : LanguageDef.Source) (sort member : String) : Prop where
  own : ∃ rule ∈ language.terms, rule.category = sort
  only : ∀ rule ∈ language.terms, rule.category = sort →
    ∃ name, rule.bareParams = [.simple name (.collection .hashBag (.base member))]
  other : member ≠ sort
  between : ∀ equation ∈ language.equations, betweenAtoms language sort "" equation = true

/-- **A definition whose markings are spaces**: the terms of the sort `sort` are bags of terms of another sort, and
every rewrite that can match a bag takes some members and puts in others. -/
structure OwnMarkings (language : LanguageDef.Source) (sort member : String) (reactions : List ReactionShape) : Prop
    extends Bags language sort member where
  read : ∀ rewrite ∈ language.rewrites, (∃ reaction ∈ reactions, Beside rewrite reaction) ∨
    ∃ label arguments, rewrite.left = .apply label arguments
  listed : ∀ reaction ∈ reactions, ∃ rewrite ∈ language.rewrites, Beside rewrite reaction

/-- The tokens of a marking. -/
def tokens : Pattern → List Pattern
  | .collection .hashBag members none => members
  | _ => []

section Markings

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort member : String}
  {reactions : List ReactionShape}

theorem Bags.bagged (own : Bags language sort member) : Bagged language sort member := by
  obtain ⟨rule, listed, category⟩ := own.own
  obtain ⟨name, shape⟩ := own.only rule listed category
  refine ⟨⟨rule, listed, category, name, shape⟩, fun other there same _ _ found => ?_⟩
  obtain ⟨_, shape⟩ := own.only other there same
  rw [shape] at found
  simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, true_and, and_true] at found
  exact found.2.symm

/-- **A closed term of the sort is the bag of its tokens.** -/
theorem bag_of_tokens (own : Bags language sort member) {marking : Pattern}
    (typed : HasType language FreeTypeContext.empty [] marking (.base sort)) (object : isObjectPattern marking = true) :
    marking = bag (tokens marking) := by
  generalize whole : TypeExpr.base sort = type at typed
  generalize none : ([] : List TypeExpr) = bound at typed
  cases typed with
  | bvar looked => subst none; simp at looked
  | fvar looked => simp [FreeTypeContext.empty] at looked
  | constructor listed ordinary _ =>
    injection whole with whole
    obtain ⟨name, shape⟩ := own.only _ listed whole.symm
    exact absurd ⟨_, _, _, shape⟩ ordinary
  | lambda _ | multiLambda _ | collection _ => cases whole
  | subst _ _ => simp [isObjectPattern] at object
  | collectionConstructor listed shape _ =>
    injection whole with whole
    obtain ⟨name, same⟩ := own.only _ listed whole.symm
    rw [same] at shape
    simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, and_true] at shape
    obtain ⟨_, rfl, _⟩ := shape
    simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
    obtain ⟨rfl, _⟩ := object
    rfl

/-! ## Equal markings -/

/-- An equation changes one token, or nothing. -/
theorem tokens_of_step (own : Bags language sort member) {first second : Pattern}
    (step : SortedEquationContextStep base language [] (.base sort) first second)
    (object : isObjectPattern first = true) :
    Same base language member ↑(tokens first) ↑(tokens second) := by
  have shape := bag_of_tokens own step.source_typed object
  have no_law : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
      AlgebraRule language rule kind algebra → rule.category ≠ sort := by
    intro rule kind algebra declared category
    obtain ⟨_, params⟩ := declared.selfSorted
    obtain ⟨_, bare⟩ := own.only rule declared.authored category
    unfold GrammarRule.bareParams at bare
    split at bare
    · rw [params, category] at bare
      simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, TypeExpr.base.injEq,
        and_true] at bare
      exact own.other bare.2.2.symm
    · cases bare
  cases step with
  | @inContext context redex contractum _ _ selected compatible law =>
    generalize whole : TypeExpr.base sort = type at selected
    cases selected with
    | here typed =>
      subst whole
      simp only [OneHoleContext.fill] at shape object ⊢
      rcases law with authored | derived
      · obtain ⟨⟨_, _, rfl, _⟩, _⟩ := instance_headed own.between authored
        cases shape
      · generalize whole : TypeExpr.base sort = type at derived
        cases derived with
        | bagPerm _ _ same => exact Multiset.coe_eq_coe.mpr same ▸ .refl _
        | setPerm _ _ _ | setDedup _ _ => cases shape
        | flatten declared _ _ | singleton declared _ _ | unitElim declared _ _ | emptyUnit declared _ =>
          injection whole with whole
          exact absurd whole.symm (no_law declared)
    | application _ _ _ _ _ _ _ => simp only [OneHoleContext.fill] at shape; cases shape
    | lambda _ | multiLambda _ | collection _ _ => cases whole
    | substBody _ _ | substReplacement _ _ => simp [OneHoleContext.fill, isObjectPattern] at object
    | @collectionConstructor _ _ _ before after inner _ _ _ _ _ listed form typed inside =>
      injection whole with whole
      obtain ⟨name, same⟩ := own.only _ listed whole.symm
      rw [same] at form
      simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, and_true] at form
      obtain ⟨_, rfl, rfl⟩ := form
      simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
      obtain ⟨rfl, _⟩ := object
      simp only [OneHoleContext.fill, tokens]
      have changed : Same base language member ↑(inner.fill redex :: after) ↑(inner.fill contractum :: after) :=
        Multiset.Rel.cons (Relation.EqvGen.rel _ _ (.inContext _ inside compatible law)) (Same.refl ↑after)
      exact same_append (.refl _) changed

/-- **Equal markings have equal tokens**, one to one. -/
theorem tokens_of_equal (own : Bags language sort member) {first second : Pattern}
    (equal : EqualAt base language (.base sort) first second) : isObjectPattern first = true →
      Same base language member ↑(tokens first) ↑(tokens second) := by
  induction equal with
  | rel _ _ step => exact tokens_of_step own step
  | refl _ => exact fun _ => .refl _
  | symm _ _ equal earlier => exact fun object => (earlier ((object_iff equal).mpr object)).symm
  | trans _ _ _ one _ earlier later =>
    exact fun object => (earlier object).trans (later ((object_iff one).mp object))

/-- **Two markings are equal exactly when their tokens are**, one to one. -/
theorem marking_equal_iff (own : Bags language sort member) {first second : Pattern}
    (one : Closed language sort first) (two : Closed language sort second) :
    EqualAt base language (.base sort) first second ↔ Same base language member ↑(tokens first) ↑(tokens second) := by
  refine ⟨fun equal => tokens_of_equal own equal one.object, fun same => ?_⟩
  have typed := one.typed
  rw [bag_of_tokens own one.typed one.object] at typed
  rw [bag_of_tokens own one.typed one.object, bag_of_tokens own two.typed two.object]
  exact own.bagged.equal_bags (before := []) typed_nil (own.bagged.bag_typed.mp typed) same

/-! ## The steps -/

/-- **A marking goes to another in one step of the definition exactly when one transform takes the tokens of the first
to those of the second**, up to the equations of the tokens. -/
theorem marking_step_iff (own : OwnMarkings language sort member reactions) {first second : Pattern}
    (one : Closed language sort first) (two : Closed language sort second) :
    (theoryAt base language (.base sort)).Step first second ↔
      ∃ before after, Same base language member ↑(tokens first) before ∧ Reacts reactions before after ∧
        Same base language member after ↑(tokens second) := by
  have bagged := own.bagged
  constructor
  · rintro ⟨source, target, starts, ⟨fuel, step⟩, ends⟩
    have shape := bag_of_tokens own.toBags (starts.typed_iff.mp one.typed) ((object_iff starts).mp one.object)
    have first_ := tokens_of_equal own.toBags starts one.object
    generalize tokens source = members at shape first_
    subst shape
    cases step with
    | rule known matched premises result =>
      rcases own.read _ known with ⟨reaction, inside, free, rest, _, left, right, fresh⟩ | ⟨label, arguments, left⟩
      · obtain ⟨members', tail, taken, made, others, same, parts, fits, rfl⟩ :=
          LanguageSteps.bag_inverts free left right fresh matched premises result
        injection same with _ same _
        subst same
        refine ⟨_, _, first_, ⟨reaction, inside, taken, made, ↑others, fits, ?_, rfl⟩, ?_⟩
        · rw [Multiset.coe_add]
          exact Multiset.coe_eq_coe.mpr parts.symm
        · rw [Multiset.coe_add]
          exact tokens_of_equal own.toBags ends ((object_iff ends).mpr two.object)
      · rw [matchPatternForRule_eq_syntactic, left] at matched
        cases matchPattern_sound matched
  · rintro ⟨before, after, starts, ⟨reaction, inside, taken, made, others, fits, rfl, rfl⟩, ends⟩
    obtain ⟨others, rfl⟩ := Quot.exists_rep others
    obtain ⟨rewrite, known, free, rest, _, left, right, fresh⟩ := own.listed reaction inside
    obtain ⟨still, order, step⟩ :=
      LanguageSteps.bag_fires (base := base) known free left right fresh fits (.refl (taken ++ others))
    have typed : ∀ {marking : Pattern}, Closed language sort marking → Typed language member (tokens marking) := by
      intro marking closed
      have typed := closed.typed
      rw [bag_of_tokens own.toBags closed.typed closed.object] at typed
      exact bagged.bag_typed.mp typed
    have starts : Same base language member ↑(tokens first) ↑(taken ++ others) := by
      rw [← Multiset.coe_add]; exact starts
    have ends : Same base language member ↑(tokens second) ↑(made ++ still) := by
      rw [← Multiset.coe_add, Multiset.coe_eq_coe.mpr order]; exact ends.symm
    refine ⟨_, _, ?_, step, .symm _ _ ?_⟩
    · rw [bag_of_tokens own.toBags one.typed one.object]
      exact bagged.equal_bags (before := []) typed_nil (typed one) starts
    · rw [bag_of_tokens own.toBags two.typed two.object]
      exact bagged.equal_bags (before := []) typed_nil (typed two) ends

end Markings

/-! ## Tokens that are equal only to themselves -/

/-- **If no equation is about the sorts of what is in a space, it is compared as written**: equal spaces are the same.
`closed` and `outside` compute this from the definition. -/
theorem same_iff_eq {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sorts : List String} {member : String}
    (shut : closed sorts language = true)
    (apart : ∀ equation ∈ language.equations, outside sorts language equation = true)
    (inside : member ∈ sorts) {first second : Multiset Pattern}
    (objects : ∀ atom ∈ first, isObjectPattern atom = true) :
    Same base language member first second ↔ first = second := by
  refine ⟨fun same => ?_, fun same => same ▸ .refl _⟩
  induction same with
  | zero => rfl
  | cons equal _ earlier =>
    rw [EqualAt.same shut apart inside equal (.inl (objects _ (Multiset.mem_cons_self _ _))),
      earlier fun atom there => objects atom (Multiset.mem_cons_of_mem there)]

/-- **Then a marking goes to another in one step exactly when one transform takes its tokens, as they are written, to
those of the other.** -/
theorem marking_step_plain {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort member : String}
    {reactions : List ReactionShape} (own : OwnMarkings language sort member reactions) {sorts : List String}
    (shut : closed sorts language = true)
    (apart : ∀ equation ∈ language.equations, outside sorts language equation = true) (inside : member ∈ sorts)
    {first second : Pattern} (one : Closed language sort first) (two : Closed language sort second) :
    (theoryAt base language (.base sort)).Step first second ↔ Reacts reactions ↑(tokens first) ↑(tokens second) := by
  have objects : ∀ {marking : Pattern}, Closed language sort marking →
      ∀ atom ∈ (↑(tokens marking) : Multiset Pattern), isObjectPattern atom = true := by
    intro marking closed
    rw [bag_of_tokens own.toBags closed.typed closed.object] at closed
    exact fun atom known => ((bag_closed own.bagged).mp closed atom known).object
  refine (marking_step_iff own one two).trans ⟨?_, fun reacts => ⟨_, _, .refl _, reacts, .refl _⟩⟩
  rintro ⟨before, after, starts, reacts, ends⟩
  rwa [(same_iff_eq shut apart inside (objects one)).mp starts,
    (same_iff_eq shut apart inside (objects two)).mp ends.symm]

/-! ## One theory -/

/-- **The spaces of closed atoms of one sort**, with the firings of the transforms; atoms are compared up to the
equations. -/
def tokenTheory (base : BasePremiseEvaluator) (language : LanguageDef.Source) (member : String)
    (reactions : List ReactionShape) : GSLT where
  Term := {space : Multiset Pattern // ∀ atom ∈ space, Closed language member atom}
  equations := ⟨fun first second => Same base language member first.1 second.1, ⟨fun _ => .refl _, .symm, .trans⟩⟩
  rewrites first second := ∃ before after, Same base language member first.1 before ∧ Reacts reactions before after ∧
    Same base language member after second.1
  rewrites_resp_left := by
    rintro first other second same ⟨before, after, starts, fires, ends⟩
    exact ⟨second, ⟨before, after, .trans (.symm same) starts, fires, ends⟩, .refl _⟩
  rewrites_resp_right := by
    rintro first second other ⟨before, after, starts, fires, ends⟩ same
    exact ⟨before, after, starts, fires, .trans ends same⟩

section Theory

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort member : String} {reactions : List ReactionShape}

/-- The space of a marking. -/
def tokensOf (own : OwnMarkings language sort member reactions) (marking : (ownTheory base language sort).Term) :
    (tokenTheory base language member reactions).Term :=
  ⟨↑(tokens marking.1), by
    have closed := marking.2
    rw [bag_of_tokens own.toBags marking.2.typed marking.2.object] at closed
    exact (bag_closed own.bagged).mp closed⟩

/-- **The markings of the definition and the spaces of their tokens are one theory**, up to the equations of the
tokens. -/
noncomputable def markings (own : OwnMarkings language sort member reactions) :
    StructuralIsomorphism (quotientTheory (ownTheory base language sort))
      (quotientTheory (tokenTheory base language member reactions)) :=
  .classIsomorphism (tokensOf own) (fun first second => marking_equal_iff own.toBags first.2 second.2)
    (fun first second => marking_step_iff own first.2 second.2) fun space => by
      obtain ⟨members, same⟩ := Quot.exists_rep space.1
      have closed : ∀ atom ∈ members, Closed language member atom := fun atom inside =>
        space.2 atom (by rw [← same]; exact inside)
      refine ⟨⟨bag members, (bag_closed own.bagged).mpr closed⟩, ?_⟩
      show Same base language member ↑members space.1
      rw [← same]
      exact .refl _

end Theory

/-! ## Reading the form from the definition -/

/-- What `markingShape?` reads: the sort of the bags, the sort of their members, and the transforms. -/
structure MarkingShape where
  sort : String
  member : String
  reactions : List ReactionShape
deriving DecidableEq, Repr

/-- The sort of a constructor for plain bags, and the sort of its members. -/
def plainBag? (g : GrammarRule) : Option (String × String) :=
  match g.bareParams with
  | [.simple _ (.collection .hashBag (.base member))] => some (g.category, member)
  | _ => none

/-- **A rewrite read as a transform of the tokens.** One that begins with a constructor matches no bag, so it is no
transform. -/
def tokenReaction? (r : RewriteRule) : Option (Option ReactionShape) :=
  match r.premises, r.left, r.right with
  | [], .collection .hashBag take (some x), .collection .hashBag make (some y) =>
      if x == y && (take ++ make).all fun form => !form.freeFvarNames.contains x then
        some (some ⟨r.name, take, make, some x⟩)
      else none
  | _, .apply _ _, _ => some none
  | _, _, _ => none

/-- **The transforms of a definition whose terms of one sort are bags of another**, or nothing if it has not this
form. -/
def markingShape? (L : LanguageDef.Source) : Option MarkingShape :=
  match L.terms.filterMap plainBag? with
  | [(sort, member)] =>
      if member != sort && (L.terms.all fun g => g.category != sort || plainBag? g == some (sort, member)) &&
          L.equations.all (betweenAtoms L sort "") then
        (L.rewrites.mapM tokenReaction?).map fun read => ⟨sort, member, read.filterMap id⟩
      else none
  | _ => none

theorem plainBag?_spec {g : GrammarRule} {sort member : String} (found : plainBag? g = some (sort, member)) :
    g.category = sort ∧ ∃ name, g.bareParams = [.simple name (.collection .hashBag (.base member))] := by
  unfold plainBag? at found
  split at found
  · rename_i name _ shape
    cases found
    exact ⟨rfl, name, shape⟩
  · cases found

theorem beside_of_tokenReaction {r : RewriteRule} {reaction : ReactionShape}
    (read : tokenReaction? r = some (some reaction)) : Beside r reaction := by
  unfold tokenReaction? at read
  split at read
  · rename_i take x make y premises left right
    split at read
    · rename_i good
      cases read
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at good
      obtain ⟨rfl, fresh⟩ := good
      exact ⟨premises, x, rfl, left, right, fresh⟩
    · cases read
  · cases read
  · cases read

/-- **What `markingShape?` reads from a definition are the transforms of its markings.** -/
theorem own_of_markingShape {L : LanguageDef.Source} {shape : MarkingShape} (read : markingShape? L = some shape) :
    OwnMarkings L shape.sort shape.member shape.reactions := by
  unfold markingShape? at read
  split at read
  · rename_i sort member found
    split at read
    · rename_i good
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at good
      obtain ⟨⟨other, only⟩, between⟩ := good
      obtain ⟨list, all, rfl⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨lengths, each⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp all)
      simp only [List.get_eq_getElem] at each
      obtain ⟨g, listed, isBag⟩ : ∃ g ∈ L.terms, plainBag? g = some (sort, member) := by
        have inside : (sort, member) ∈ L.terms.filterMap plainBag? := by rw [found]; exact List.mem_singleton_self _
        exact List.mem_filterMap.mp inside
      refine ⟨⟨⟨g, listed, (plainBag?_spec isBag).1⟩, fun rule there category => ?_, other, between⟩,
        fun rewrite there => ?_, fun reaction inside => ?_⟩
      · exact (plainBag?_spec ((only rule there).resolve_left (not_not.mpr category))).2
      · obtain ⟨place, bound, rfl⟩ := List.getElem_of_mem there
        have here := each place bound (lengths ▸ bound)
        generalize known : list[place] = kind at here
        cases kind with
        | some reaction =>
          exact .inl ⟨reaction, List.mem_filterMap.mpr ⟨_, List.getElem_mem _, known⟩, beside_of_tokenReaction here⟩
        | none =>
          right
          unfold tokenReaction? at here
          split at here
          · split at here <;> cases here
          · exact ⟨_, _, ‹_›⟩
          · cases here
      · obtain ⟨_, present, rfl⟩ := List.mem_filterMap.mp inside
        obtain ⟨place, bound, same⟩ := List.getElem_of_mem present
        have here := each place (lengths ▸ bound) bound
        rw [same] at here
        exact ⟨_, List.getElem_mem _, beside_of_tokenReaction here⟩
    · cases read
  · cases read

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
