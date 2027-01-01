module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnInstances

/-!
# Each condition of a space is needed

For each condition a small definition that lacks only this one, and two terms between which the definition and the
transforms on the atoms differ. The recognizer refuses each of them, with the reason.

*The definition does more:*

* a second context, `if S ~> T then f(S) ~> f(T)`: `f({a|b})` goes to `f({c})`, but the space of `f({a|b})` holds
  neither `a` nor `b` (`under_f`);
* an equation that makes a composition, `f(P) = {P | f(P)}`: `f(a)` goes to `{b | f(a)}` (`composing_equation`);
* a form that is a bare unknown, `{x | ...rest} ~> {f(x) | ...rest}`: `{a|b}` goes to `f({a|b})`, because `x` also
  stands for a whole composition (`bare_unknown`);
* a rewrite that reads its rest, `{a | ...rest} ~> {f({...rest}) | ...rest}`: a transform does not see the others
  (`reads_rest`);
* a rewrite that takes the unit, `{0 | ...rest} ~> {a | ...rest}`: in the definition there is a `0` beside every term,
  in a space there is none (`takes_unit`);
* another collection of the same sort with laws of its own, whose empty collection is `0` too: equal terms have
  different atoms (`other_laws`);
* a second plain bag of the same sort with members of another: its members are no terms of the sort (`other_members`).

*The transforms do more:*

* a rewrite with a condition, if the condition is left out (`left_out_condition`);
* a rewrite `a ~> b` of a whole term without the congruence: `{a|c}` has no step (`no_congruence`).

For markings, where the bag is of another sort (`Markings`):

* a transition without a rest, `{A} ~> {B}`, is one of the marking `{A}` alone (`whole_marking`);
* an equation between markings, `{A, A} = {B}`, changes the tokens (`equation_of_markings`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt theoryAt)

/-- **What the transforms say**: one firing takes the atoms of the first term to those of the second. -/
def InSpace (base : BasePremiseEvaluator) (language : LanguageDef.Source) (reactions : List ReactionShape)
    (first second : Pattern) : Prop :=
  ∃ before after, Same base language "P" ↑(atoms "0" first) before ∧ Fires "0" reactions before after ∧
    Same base language "P" after ↑(atoms "0" second)

variable {base : BasePremiseEvaluator}

/-- What one firing does to the number of atoms. -/
theorem count {language : LanguageDef.Source} {reaction : ReactionShape} {first second : Pattern}
    (fires : InSpace base language [reaction] first second) : ∃ taken made others,
      LanguageSteps.Takes reaction.take reaction.make taken made ∧
        (atoms "0" first).length = reaction.take.length + others ∧
        (made.flatMap (atoms "0")).length + others = (atoms "0" second).length := by
  obtain ⟨_, _, starts, ⟨other, known, taken, made, others, fits, rfl, rfl⟩, ends⟩ := fires
  obtain rfl := List.mem_singleton.mp known
  have one := Multiset.card_eq_card_of_rel starts
  have two := Multiset.card_eq_card_of_rel ends
  simp only [Multiset.coe_card, Multiset.card_add, takes_length fits] at one two
  exact ⟨taken, made, others.card, fits, one, two⟩

/-! ## The definitions -/

/-- `{ps}` with the unit `0`. -/
def composition : GrammarRule where
  label := "Par"
  category := "P"
  params := [.simple "ps" (.collection .hashBag (.base "P"))]
  syntaxPattern := []
  algebra? := some ⟨true, some "0"⟩

/-- A constant of the sort `P`. -/
def constant (name : String) : GrammarRule where
  label := name
  category := "P"
  params := []
  syntaxPattern := []

/-- `f(p)`. -/
def unary : GrammarRule where
  label := "f"
  category := "P"
  params := [.simple "p" (.base "P")]
  syntaxPattern := []

/-- Terms side by side, `0`, `a`, `b`, `c` and `f(p)`, with these equations and rewrites. -/
def toy (equations : List Equation) (rewrites : List RewriteRule) : LanguageDef.Source where
  name := "Toy"
  types := ["P"]
  terms := [composition, constant "0", constant "a", constant "b", constant "c", unary]
  equations := equations
  rewrites := rewrites

/-- `{take | ...rest} ~> {make | ...rest}`. -/
def rewrite (take make : List Pattern) : RewriteRule where
  name := "R"
  typeContext := [("x", .base "P"), ("rest", .collection .hashBag (.base "P"))]
  premises := []
  left := .collection .hashBag take (some "rest")
  right := .collection .hashBag make (some "rest")

/-- The same as a transform. -/
def transform (take make : List Pattern) : ReactionShape := ⟨"R", take, make, some "rest"⟩

abbrev a : Pattern := .apply "a" []
abbrev b : Pattern := .apply "b" []
abbrev c : Pattern := .apply "c" []
abbrev f (term : Pattern) : Pattern := .apply "f" [term]

/-- Its composition is a composition, whatever its equations and rewrites are. -/
theorem composes (equations : List Equation) (rewrites : List RewriteRule) :
    Parallel (toy equations rewrites) "P" "0" := by
  have found : (toy [] []).terms.filterMap (bagOf? (toy [] [])) = [("P", "Par", "0")] := by decide +kernel
  have alone : otherCollection? (toy [] []) "P" "Par" "0" = none := by decide +kernel
  exact parallel_of_bag (L := toy equations rewrites) found alone

theorem typed {equations : List Equation} {rewrites : List RewriteRule} {term : Pattern}
    (checked : checkHasType (toy [] []) FreeTypeContext.empty [] term (.base "P") = true) :
    HasType (toy equations rewrites) FreeTypeContext.empty [] term (.base "P") :=
  HasType.of_terms_subset (source := toy [] []) (target := toy equations rewrites) (fun _ listed => listed)
    (checkHasType_sound checked)

/-! ## A second context -/

/-- `if S ~> T then f(S) ~> f(T)`. -/
def under : RewriteRule where
  name := "Under"
  typeContext := [("S", .base "P"), ("T", .base "P")]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := f (.fvar "S")
  right := f (.fvar "T")

/-- **Below `f` the definition goes on, and the space does not.** -/
theorem under_f : (theoryAt base (toy [] [rewrite [a, b] [c], under]) (.base "P")).Step (f (bag [a, b])) (f (bag [c])) ∧
    ¬ InSpace base (toy [] [rewrite [a, b] [c], under]) [transform [a, b] [c]] (f (bag [a, b])) (f (bag [c])) ∧
    verdict (toy [] [rewrite [a, b] [c], under]) = .refused (.notReaction "Under") := by
  refine ⟨?_, fun fires => ?_, by decide +kernel⟩
  · obtain ⟨still, order, fuel, inner⟩ := LanguageSteps.bag_fires (base := base)
      (language := toy [] [rewrite [a, b] [c], under]) (rule := rewrite [a, b] [c]) List.mem_cons_self rfl rfl rfl
      (by decide +kernel) (taken := [a, b]) (made := [c]) (others := []) ⟨[], .cons 0 (by simp) (.apply .nil rfl)
        (.cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl) rfl, rfl⟩ (.refl _)
    obtain rfl := order.eq_nil
    refine ⟨_, _, .refl _, ⟨fuel + 1, .rule (rule := under) (initialBindings := [("S", bag [a, b])])
      (finalBindings := [("T", bag [c]), ("S", bag [a, b])]) (List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_ ?_⟩,
      .refl _⟩
    · rw [matchPatternForRule_eq_syntactic]
      exact matchPattern_iff_matchRel.mpr (.apply (.cons .fvar .nil rfl) rfl)
    · refine .cons (.congruence (candidate := bag [c]) (premiseBindings := [("T", bag [c])]) ?_ ?_ rfl) (.nil _)
      · simpa [applyBindings] using inner
      · exact matchPattern_iff_matchRel.mpr .fvar
    · rw [applyBindingsForRule_eq_syntactic]
      simp [applyRuleBindings, under, applyBindings]
  · obtain ⟨_, _, _, _, one, _⟩ := count fires
    simp [atoms, transform] at one
    omega

/-! ## An equation that makes a composition -/

/-- `f(P) = {P | f(P)}`. -/
def copies : Equation where
  name := "Copies"
  typeContext := [("P", .base "P")]
  premises := []
  left := f (.fvar "P")
  right := .collection .hashBag [.fvar "P", f (.fvar "P")] none

/-- An instance of an equation of the definition, at the top of a term. -/
theorem equal_of_instance {language : LanguageDef.Source} {sort : String} {equation : Equation} {bindings : Bindings}
    {first second : Pattern} (listed : equation ∈ language.equations) (raw : readsRaw equation = true)
    (free : equation.premises = [])
    (source : checkOpenPatternWellSorted language FreeTypeContext.empty [] (.base sort) first = true)
    (matched : MatchRel equation.left first bindings)
    (rule : checkRuleTyping language (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation .forward)
      (fun _ => []) (.base sort) = true)
    (sorted : checkSortedBindings language FreeTypeContext.empty [] (fun _ => []) (instanceContext
      (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation .forward)) bindings = true)
    (rests : checkRestsSpliced equation.right bindings = true)
    (made : applyBindingsScoped equation.left bindings 0 equation.right = second)
    (compatible : RepresentationCompatible first second) : EqualAt base language (.base sort) first second := by
  have there := (checkOpenPatternWellSorted_sound source)
  refine .rel _ _ (.inContext .hole (.here there.1) compatible (.inl ⟨0, ?_⟩))
  refine .oriented (orientation := .forward) (scope := fun _ => []) (initialBindings := bindings)
    (finalBindings := bindings) listed raw there (matchPattern_iff_matchRel.mpr matched) (by rw [free]; exact .nil _)
    (ruleTyping_of_check rule) (sortedBindings_of_check sorted) (restsSpliced_of_check rests) ?_
  rw [applyBindingsForRule_eq_syntactic]
  exact made

/-- **`f(a)` holds an `a` in the definition, and none in the space.** -/
theorem composing_equation : (theoryAt base (toy [copies] [rewrite [a] [b]]) (.base "P")).Step (f a) (bag [b, f a]) ∧
    ¬ InSpace base (toy [copies] [rewrite [a] [b]]) [transform [a] [b]] (f a) (bag [b, f a]) ∧
    verdict (toy [copies] [rewrite [a] [b]]) = .refused (.composes "Copies") := by
  refine ⟨?_, fun fires => ?_, by decide +kernel⟩
  · obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base) (language := toy [copies] [rewrite [a] [b]])
      (rule := rewrite [a] [b]) List.mem_cons_self rfl rfl rfl (by decide +kernel) (taken := [a]) (made := [b])
      (others := [f a]) ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩ (.refl _)
    obtain rfl := List.perm_singleton.mp order
    refine ⟨_, _, ?_, step, .refl _⟩
    refine equal_of_instance (equation := copies) (bindings := [("P", a)]) (by simp [toy]) rfl rfl (by decide +kernel)
      (.apply (.cons .fvar .nil rfl) rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (representationCompatible_of_not_binder _ (by simp) (by simp))
  · obtain ⟨_, _, _, ⟨_, _, rfl⟩, one, two⟩ := count fires
    simp [atoms, transform] at one two
    omega

/-! ## A bare unknown -/

/-- **A bare unknown stands for a whole composition too.** -/
theorem bare_unknown :
    (theoryAt base (toy [] [rewrite [.fvar "x"] [f (.fvar "x")]]) (.base "P")).Step (bag [a, b]) (f (bag [a, b])) ∧
    ¬ InSpace base (toy [] [rewrite [.fvar "x"] [f (.fvar "x")]]) [transform [.fvar "x"] [f (.fvar "x")]] (bag [a, b])
      (f (bag [a, b])) ∧
    verdict (toy [] [rewrite [.fvar "x"] [f (.fvar "x")]]) = .refused (.takesUnknown "R" "x") := by
  have parallel := composes [] [rewrite [.fvar "x"] [f (.fvar "x")]]
  refine ⟨?_, fun fires => ?_, by decide +kernel⟩
  · obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base)
      (language := toy [] [rewrite [.fvar "x"] [f (.fvar "x")]]) (rule := rewrite [.fvar "x"] [f (.fvar "x")])
      List.mem_cons_self rfl rfl rfl (by decide +kernel) (taken := [bag [a, b]]) (made := [f (bag [a, b])])
      (others := [])
      ⟨[("x", bag [a, b])], .cons 0 (by simp) .fvar .nilNoRest rfl, by simp [applyBindings]⟩ (.refl _)
    obtain rfl := order.eq_nil
    exact ⟨_, _, parallel.alone (typed (by decide +kernel)), step,
      .symm _ _ (parallel.alone (typed (by decide +kernel)))⟩
  · obtain ⟨_, _, _, ⟨_, _, rfl⟩, one, two⟩ := count fires
    simp [atoms, transform] at one two
    omega

/-! ## A rewrite that reads its rest -/

/-- `f({...rest})`. -/
abbrev whole : Pattern := f (.collection .hashBag [] (some "rest"))

/-- **A transform does not see the others**: it makes a term in which the rest is still open. -/
theorem reads_rest :
    (theoryAt base (toy [] [rewrite [a] [whole]]) (.base "P")).Step (bag [a, b]) (bag [f (bag [b]), b]) ∧
    ¬ InSpace base (toy [] [rewrite [a] [whole]]) [transform [a] [whole]] (bag [a, b]) (bag [f (bag [b]), b]) ∧
    verdict (toy [] [rewrite [a] [whole]]) = .refused (.readsRest "R" "rest") := by
  refine ⟨⟨_, _, .refl _, ⟨1, .rule (rule := rewrite [a] [whole]) (initialBindings := [("rest", bag [b])])
    (finalBindings := [("rest", bag [b])]) List.mem_cons_self ?_ (.nil _) ?_⟩, .refl _⟩, fun fires => ?_,
    by decide +kernel⟩
  · rw [matchPatternForRule_eq_syntactic]
    exact matchPattern_iff_matchRel.mpr (.collection (by decide) (.cons 0 (by simp) (.apply .nil rfl) .nilRest rfl))
  · rw [applyBindingsForRule_eq_syntactic]
    decide +kernel
  · obtain ⟨_, _, _, ⟨reaction, known, taken, made, others, ⟨bindings, matched, rfl⟩, _, rfl⟩, ends⟩ := fires
    obtain rfl := List.mem_singleton.mp known
    have none : bindings = [] := by
      cases matched with
      | cons index bound here later merged =>
        generalize taken[index] = first at here
        cases here with
        | apply arguments _ =>
          cases arguments
          generalize taken.eraseIdx index = left at later
          cases later
          simpa [mergeBindings] using merged.symm
    subst none
    have present : whole ∈ (↑((transform [a] [whole]).make.map (applyBindingsScoped (.collection .hashBag
        (transform [a] [whole]).take none) [] 0) |>.flatMap (atoms "0")) + others : Multiset Pattern) :=
      Multiset.mem_add.mpr (.inl (by decide +kernel))
    obtain ⟨atom, inside, equal⟩ := Multiset.exists_mem_of_rel_of_mem ends present
    have closed : isObjectPattern atom = true := by
      have all : ∀ atom ∈ atoms "0" (bag [f (bag [b]), b]), isObjectPattern atom = true := by decide +kernel
      exact all atom inside
    exact absurd ((object_iff equal).mpr closed) (by decide +kernel)

/-! ## A rewrite that takes the unit -/

/-- **There is a `0` beside every term, and none in a space.** -/
theorem takes_unit : (theoryAt base (toy [] [rewrite [.apply "0" []] [a]]) (.base "P")).Step b (bag [a, b]) ∧
    ¬ InSpace base (toy [] [rewrite [.apply "0" []] [a]]) [transform [.apply "0" []] [a]] b (bag [a, b]) ∧
    verdict (toy [] [rewrite [.apply "0" []] [a]]) = .refused (.takesNonMember "R" "0") := by
  have parallel := composes [] [rewrite [.apply "0" []] [a]]
  refine ⟨?_, fun fires => ?_, by decide +kernel⟩
  · obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base)
      (language := toy [] [rewrite [.apply "0" []] [a]]) (rule := rewrite [.apply "0" []] [a]) List.mem_cons_self
      rfl rfl rfl (by decide +kernel) (taken := [.apply "0" []]) (made := [a]) (others := [b])
      ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩ (.refl _)
    obtain rfl := List.perm_singleton.mp order
    have here : Typed (toy [] [rewrite [.apply "0" []] [a]]) "P" [b] := fun term inside => by
      rw [List.mem_singleton.mp inside]; exact typed (by decide +kernel)
    refine ⟨_, _, .trans _ _ _ (parallel.alone (typed (by decide +kernel))) (.trans _ _ _ (.symm _ _ ?_) (.symm _ _
      (parallel.in_bag (before := []) (after := [b]) typed_nil here parallel.empty))), step, .refl _⟩
    exact parallel.flatten (before := []) (inner := []) (after := [b]) here
  · obtain ⟨_, _, _, ⟨_, _, rfl⟩, one, two⟩ := count fires
    simp [atoms, transform] at one two
    omega

/-! ## Another collection with laws of its own -/

/-- `⟨ps⟩`, a set whose empty collection is `0`. -/
def set : GrammarRule where
  label := "Set"
  category := "P"
  params := [.simple "ps" (.collection .hashSet (.base "P"))]
  syntaxPattern := []
  algebra? := some ⟨true, some "0"⟩

/-- The composition beside this set, with `{a | ...rest} ~> {b | ...rest}`. -/
def twoCollections : LanguageDef.Source := { toy [] [rewrite [a] [b]] with terms := (toy [] []).terms ++ [set] }

/-- The empty set `⟨⟩`. -/
abbrev emptySet : Pattern := .collection .hashSet [] none

/-- **Equal terms have different atoms**: `⟨⟩` is `0`, but it is an atom. So `a` goes to `{b | ⟨⟩}` in the definition
and not in the space. -/
theorem other_laws : (theoryAt base twoCollections (.base "P")).Step a (bag [b, emptySet]) ∧
    ¬ InSpace base twoCollections [transform [a] [b]] a (bag [b, emptySet]) ∧
    verdict twoCollections = .refused (.otherCollection "Set") := by
  have composition : Composition twoCollections "P" "0" := by
    obtain ⟨⟨rule, algebra, category, bare⟩, only⟩ := (composes [] [rewrite [a] [b]]).toComposition
    refine ⟨⟨rule, ⟨List.mem_append_left _ algebra.authored, algebra.declared, algebra.selfSorted, fun unit same => ?_⟩,
      category, bare⟩, fun other listed same name elementType shape => ?_⟩
    · obtain ⟨found, listed, rest⟩ := algebra.unitAuthored unit same
      exact ⟨found, List.mem_append_left _ listed, rest⟩
    · rcases List.mem_append.mp listed with listed | listed
      · exact only other listed same name elementType shape
      · rw [List.mem_singleton.mp listed] at shape
        cases shape
  have typed : ∀ term, checkHasType twoCollections FreeTypeContext.empty [] term (.base "P") = true →
      HasType twoCollections FreeTypeContext.empty [] term (.base "P") := fun _ checked => checkHasType_sound checked
  refine ⟨?_, fun fires => ?_, by decide +kernel⟩
  · obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base) (language := twoCollections)
      (rule := rewrite [a] [b]) List.mem_cons_self rfl rfl rfl (by decide +kernel) (taken := [a]) (made := [b])
      (others := [emptySet]) ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩ (.refl _)
    obtain rfl := List.perm_singleton.mp order
    have here : Typed twoCollections "P" [a] := fun term inside => by
      rw [List.mem_singleton.mp inside]; exact typed _ (by decide +kernel)
    have none : EqualAt base twoCollections (.base "P") emptySet (.apply "0" []) := by
      have declared : AlgebraRule twoCollections set .hashSet ⟨true, some "0"⟩ :=
        ⟨by simp [twoCollections], rfl, ⟨_, rfl⟩, fun unit same => by
          cases same
          exact ⟨constant "0", by simp [twoCollections, toy], rfl, rfl, rfl⟩⟩
      exact .rel _ _ (law (typed _ (by decide +kernel)) (.emptyUnit declared rfl))
    refine ⟨_, _, .trans _ _ _ (composition.alone (typed _ (by decide +kernel))) (.trans _ _ _ (.symm _ _
      (composition.flatten (before := [a]) (inner := []) (after := []) (by simpa using here)))
      (composition.in_bag (before := [a]) (after := []) here typed_nil (.trans _ _ _ (.symm _ _ composition.empty)
        (.symm _ _ none)))), step, .refl _⟩
  · obtain ⟨_, _, _, ⟨_, _, rfl⟩, one, two⟩ := count fires
    simp [atoms, transform] at one two
    omega

/-! ## Another plain bag -/

/-- `n`, a name. -/
def nameRule : GrammarRule where
  label := "n"
  category := "N"
  params := []
  syntaxPattern := []

/-- `{ns}`, a bag of names that is a term of the sort `P`. -/
def names : GrammarRule where
  label := "Names"
  category := "P"
  params := [.simple "ns" (.collection .hashBag (.base "N"))]
  syntaxPattern := []

/-- The composition beside a bag of names. -/
def twoBags : LanguageDef.Source :=
  { toy [] [rewrite [a] [b]] with types := ["P", "N"], terms := (toy [] []).terms ++ [nameRule, names] }

/-- **The members of the other bag are no terms of the sort**, so they are no atoms of a space. -/
theorem other_members : HasType twoBags FreeTypeContext.empty [] (bag [.apply "n" []]) (.base "P") ∧
    ¬ Typed twoBags "P" (atoms "0" (bag [.apply "n" []])) ∧ verdict twoBags = .refused (.otherCollection "Names") := by
  refine ⟨checkHasType_sound (by decide +kernel), fun each => ?_, by decide +kernel⟩
  have checked := checkHasType_complete_of_object (each (.apply "n" []) (by decide +kernel)) (by decide +kernel)
  exact absurd checked (by decide +kernel)

/-! ## A condition that is left out -/

/-- `if q() then {a | ...rest} ~> {b | ...rest}`. -/
def conditional : RewriteRule := { rewrite [a] [b] with premises := [.relationQuery "q" []] }

/-- **Where the condition has no answer the definition waits, and the bare transform fires.** -/
theorem left_out_condition :
    (∀ next, ¬ (theoryAt (fun _ _ _ => []) (toy [] [conditional]) (.base "P")).Step a next) ∧
    InSpace (fun _ _ _ => []) (toy [] [conditional]) [transform [a] [b]] a b ∧
    verdict (toy [] [conditional]) = .refused (.notReaction "R") := by
  refine ⟨?_, ⟨_, _, .refl _, ⟨transform [a] [b], List.mem_singleton_self _, [a], [b], 0,
    ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩, rfl, rfl⟩, .refl _⟩, by decide +kernel⟩
  rintro next ⟨_, _, _, ⟨_, step⟩, _⟩
  cases step with
  | rule listed _ premises _ =>
    obtain rfl := List.mem_singleton.mp listed
    cases premises with
    | cons one _ =>
      cases one with
      | relationQuery found => exact absurd found List.not_mem_nil

/-! ## No congruence -/

/-- `a ~> b`, for a whole term. -/
def alone : RewriteRule where
  name := "Alone"
  typeContext := []
  premises := []
  left := a
  right := b

/-- **Beside `c` the definition waits**, because its rewrite is one of whole terms, and the transform fires. -/
theorem no_congruence :
    (∀ next, ¬ (theoryAt base (toy [] [alone]) (.base "P")).Step (bag [a, c]) next) ∧
    InSpace base (toy [] [alone]) [⟨"Alone", [a], [b], none⟩] (bag [a, c]) (bag [b, c]) ∧
    verdict (toy [] [alone]) = .refused (.rootWithoutCongruence "Alone") := by
  refine ⟨?_, ⟨_, _, .refl _, ⟨⟨"Alone", [a], [b], none⟩, List.mem_singleton_self _, [a], [b], {c},
    ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩, rfl, rfl⟩, .refl _⟩, by decide +kernel⟩
  rintro next ⟨source, _, starts, ⟨_, step⟩, _⟩
  have same := Multiset.card_eq_card_of_rel
    (atoms_of_equal (composes [] [alone]) (fun _ listed => absurd listed List.not_mem_nil) starts (by decide +kernel))
  cases step with
  | rule listed matched _ _ =>
    obtain rfl := List.mem_singleton.mp listed
    rw [matchPatternForRule_eq_syntactic] at matched
    cases matchPattern_sound matched with
    | apply arguments _ =>
      cases arguments
      simp [atoms] at same

/-! ## Markings -/

section Nets

open Petri (token)

/-- The places `A`, `B`, `C`, `D` and markings of them, with these equations and transitions. -/
def net (equations : List Equation) (rewrites : List RewriteRule) : LanguageDef.Source :=
  { Mettapedia.GSLT.Corpus.petri with equations := equations, rewrites := rewrites }

/-- `{A} ~> {B}`, without a rest. -/
def wholeMarking : RewriteRule where
  name := "Whole"
  typeContext := []
  premises := []
  left := bag [token "A"]
  right := bag [token "B"]

/-- **A transition without a rest is one of the marking `{A}` alone**, and a transform takes the token out of any. -/
theorem whole_marking :
    (∀ next, ¬ (theoryAt base (net [] [wholeMarking]) (.base "Marking")).Step (bag [token "A", token "C"]) next) ∧
    Reacts [⟨"Whole", [token "A"], [token "B"], none⟩] ↑[token "A", token "C"] ↑[token "B", token "C"] ∧
    markingShape? (net [] [wholeMarking]) = none := by
  have bags : Bags (net [] [wholeMarking]) "Marking" "Place" :=
    ⟨Petri.is_space.own, Petri.is_space.only, by decide, fun _ listed => absurd listed List.not_mem_nil⟩
  refine ⟨?_, ⟨_, List.mem_singleton_self _, [token "A"], [token "B"], {token "C"},
    ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩, rfl, rfl⟩, by decide +kernel⟩
  rintro next ⟨source, _, starts, ⟨_, step⟩, _⟩
  have same := Multiset.card_eq_card_of_rel (tokens_of_equal bags starts (by decide +kernel))
  cases step with
  | rule listed matched premises result =>
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨members, tail, rfl, fits⟩ := LanguageSteps.closed_inverts rfl rfl matched premises result
    have one : members.length = 1 := takes_length fits
    have same : 2 = (tokens (.collection .hashBag members tail)).length := same
    cases tail with
    | none => change 2 = members.length at same; omega
    | some _ => cases same

/-- `{A, A} = {B}`. -/
def doubles : Equation where
  name := "Doubles"
  typeContext := []
  premises := []
  left := bag [token "A", token "A"]
  right := bag [token "B"]

/-- `{B, ...rest} ~> {C, ...rest}`. -/
def spend : RewriteRule where
  name := "Spend"
  typeContext := [("rest", .collection .hashBag (.base "Place"))]
  premises := []
  left := .collection .hashBag [token "B"] (some "rest")
  right := .collection .hashBag [token "C"] (some "rest")

/-- **An equation between markings changes the tokens**: `{A, A}` goes to `{C}` in the definition, and in the space
there is no `B`. -/
theorem equation_of_markings :
    (theoryAt base (net [doubles] [spend]) (.base "Marking")).Step (bag [token "A", token "A"]) (bag [token "C"]) ∧
    (¬ ∃ before after, Same base (net [doubles] [spend]) "Place" ↑[token "A", token "A"] before ∧
      Reacts [⟨"Spend", [token "B"], [token "C"], some "rest"⟩] before after ∧
        Same base (net [doubles] [spend]) "Place" after ↑[token "C"]) ∧
    markingShape? (net [doubles] [spend]) = none := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := base) (language := net [doubles] [spend])
      (rule := spend) List.mem_cons_self rfl rfl rfl (by decide +kernel) (taken := [token "B"]) (made := [token "C"])
      (others := []) ⟨[], .cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl, rfl⟩ (.refl _)
    obtain rfl := order.eq_nil
    refine ⟨_, _, ?_, step, .refl _⟩
    exact equal_of_instance (equation := doubles) (bindings := []) (by simp [net]) rfl rfl (by decide +kernel)
      (.collection (by decide) (.cons 0 (by simp) (.apply .nil rfl) (.cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl)
        rfl)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (representationCompatible_of_not_binder _ (by simp) (by simp))
  · rintro ⟨_, _, starts, ⟨reaction, known, taken, made, others, fits, rfl, rfl⟩, ends⟩
    obtain rfl := List.mem_singleton.mp known
    have one := Multiset.card_eq_card_of_rel starts
    have two := Multiset.card_eq_card_of_rel ends
    obtain ⟨_, matched, rfl⟩ := id fits
    simp only [Multiset.coe_card, Multiset.card_add, takes_length fits, List.length_map, List.length_cons,
      List.length_nil] at one two
    omega

end Nets

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps.Controls
