module

public import Mettapedia.GSLT.LanguageDef.CollectionParts

/-!
# The members of a collection, up to the equations

What stands side by side in a term are its members (`membersOf`): nested collections of the same constructor are opened,
and its unit is left out. If the laws of this constructor are the only ones at its sort, and the equations of the
definition are between members or at other sorts (`OnlyLaws`), then

* equal terms have the same members, up to the equations (`members_of_equal`): in a vector in their order, in a bag one
  to one, in a set each has a partner;
* a term is equal to the collection of its members (`equal_members`), and collections with the same members are equal
  (`equal_of_same`).

So the parts of `CollectionParts` can be counted in the members of a given term: `step_iff_members` says where the steps
of the definition happen, and `part_met` how many members a rewrite can meet. An equation such as `f(P) = {P | f(P)}` or
`q(e(P)) = P` is not between members: a term that begins with `f` or `q` can be equal to one with several members. For a
definition with such equations these theorems speak of the definition with its other equations
(`stepIn_iff_withEquations`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionParts

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule orientedRule_typeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredHasType)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.BagNormalForm (isObjectPatternList_iff isObjectPattern_fill_replace
  elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (Local)

/-! ## The members of a term -/

mutual
  /-- **The members of a term**: what stands side by side in it. Nested collections of this kind are opened, and the
  unit is left out. -/
  def membersOf (kind : CollType) (unit : Option String) : Pattern → List Pattern
    | .collection other terms none =>
        if other = kind then membersOfList kind unit terms else [.collection other terms none]
    | .apply label [] => if unit = some label then [] else [.apply label []]
    | term => [term]

  def membersOfList (kind : CollType) (unit : Option String) : List Pattern → List Pattern
    | [] => []
    | term :: terms => membersOf kind unit term ++ membersOfList kind unit terms
end

section Members

variable {kind : CollType} {unit : Option String}

@[simp] theorem membersOfList_eq_flatMap : ∀ terms, membersOfList kind unit terms = terms.flatMap (membersOf kind unit)
  | [] => rfl
  | term :: terms => by simp only [membersOfList, List.flatMap_cons, membersOfList_eq_flatMap terms]

@[simp] theorem membersOf_collection (terms : List Pattern) :
    membersOf kind unit (.collection kind terms none) = terms.flatMap (membersOf kind unit) := by
  simp [membersOf]

theorem membersOf_unit {name : String} (named : unit = some name) : membersOf kind unit (.apply name []) = [] := by
  simp [membersOf, named]

theorem membersOf_apply {label : String} {arguments : List Pattern} (other : unit ≠ some label ∨ arguments ≠ []) :
    membersOf kind unit (.apply label arguments) = [.apply label arguments] := by
  cases arguments with
  | nil => simp [membersOf, other.resolve_right (by simp)]
  | cons _ _ => simp [membersOf]

/-- What a term is, with regard to its members: a collection of this kind, the unit, or one member. -/
theorem members_cases (kind : CollType) (unit : Option String) (term : Pattern) :
    (∃ terms, term = .collection kind terms none) ∨ (∃ name, unit = some name ∧ term = .apply name []) ∨
      membersOf kind unit term = [term] := by
  cases term with
  | collection other terms rest =>
    cases rest with
    | some _ => simp [membersOf]
    | none => by_cases same : other = kind <;> simp [membersOf, same]
  | apply label arguments =>
    cases arguments with
    | nil => by_cases same : unit = some label <;> simp [membersOf, same]
    | cons _ _ => simp [membersOf]
  | _ => simp [membersOf]

/-- One member, for a constructor that writes its collections bare. -/
theorem members_single {rule : GrammarRule} (bare : rule.collectionRepresentation = .bare) {term : Pattern}
    (single : Single rule kind unit term) : membersOf kind unit term = [term] := by
  rcases members_cases kind unit term with ⟨terms, rfl⟩ | ⟨name, named, rfl⟩ | alone
  · exact absurd (by simp [written, bare]) (single.1 terms none)
  · exact absurd rfl (single.2 name named)
  · exact alone

end Members

/-! ## The same members -/

/-- **The same members, up to this equality**: of a vector in their order, of a bag one to one, of a set each has a
partner among the others. -/
def SameMembers (equal : Pattern → Pattern → Prop) : CollType → List Pattern → List Pattern → Prop
  | .vec, first, second => List.Forall₂ equal first second
  | .hashBag, first, second => Multiset.Rel equal ↑first ↑second
  | .hashSet, first, second =>
      (∀ one ∈ first, ∃ two ∈ second, equal one two) ∧ ∀ two ∈ second, ∃ one ∈ first, equal one two

section Same

variable {equal : Pattern → Pattern → Prop} {kind : CollType}

theorem SameMembers.refl (reflexive : ∀ term, equal term term) (terms : List Pattern) :
    SameMembers equal kind terms terms := by
  cases kind with
  | vec => exact List.forall₂_same.mpr fun term _ => reflexive term
  | hashBag => exact Multiset.rel_refl_of_refl_on fun term _ => reflexive term
  | hashSet => exact ⟨fun one inside => ⟨one, inside, reflexive one⟩, fun two inside => ⟨two, inside, reflexive two⟩⟩

theorem SameMembers.symm (symmetric : ∀ {one two}, equal one two → equal two one) {first second : List Pattern}
    (same : SameMembers equal kind first second) : SameMembers equal kind second first := by
  cases kind with
  | vec => exact (List.Forall₂.flip same).imp fun _ _ => symmetric
  | hashBag => exact Multiset.rel_flip.mp (Multiset.Rel.mono same fun _ _ _ _ => symmetric)
  | hashSet =>
    exact ⟨fun one inside => (same.2 one inside).imp fun _ both => ⟨both.1, symmetric both.2⟩,
      fun two inside => (same.1 two inside).imp fun _ both => ⟨both.1, symmetric both.2⟩⟩

theorem SameMembers.trans (transitive : ∀ {one two three}, equal one two → equal two three → equal one three)
    {first second third : List Pattern} (one : SameMembers equal kind first second)
    (two : SameMembers equal kind second third) : SameMembers equal kind first third := by
  cases kind with
  | vec =>
    have go : ∀ {one two three : List Pattern}, List.Forall₂ equal one two → List.Forall₂ equal two three →
        List.Forall₂ equal one three := by
      intro one two three first
      induction first generalizing three with
      | nil => intro second; cases second; exact .nil
      | cons head _ earlier =>
        intro second
        cases second with
        | cons head' tail' => exact .cons (transitive head head') (earlier tail')
    exact go one two
  | hashBag =>
    have : IsTrans Pattern equal := ⟨fun _ _ _ => transitive⟩
    exact Multiset.Rel.trans _ one two
  | hashSet =>
    constructor
    · intro term inside
      obtain ⟨middle, there, equal⟩ := one.1 term inside
      obtain ⟨last, here, equal'⟩ := two.1 middle there
      exact ⟨last, here, transitive equal equal'⟩
    · intro term inside
      obtain ⟨middle, there, equal⟩ := two.2 term inside
      obtain ⟨last, here, equal'⟩ := one.2 middle there
      exact ⟨last, here, transitive equal' equal⟩

theorem SameMembers.append {first second third fourth : List Pattern} (one : SameMembers equal kind first second)
    (two : SameMembers equal kind third fourth) : SameMembers equal kind (first ++ third) (second ++ fourth) := by
  cases kind with
  | vec => exact List.rel_append one two
  | hashBag =>
    show Multiset.Rel equal ↑(first ++ third) ↑(second ++ fourth)
    rw [← Multiset.coe_add, ← Multiset.coe_add]
    exact Multiset.Rel.add one two
  | hashSet =>
    constructor
    · intro term inside
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨other, there, equal⟩ := one.1 term inside
        exact ⟨other, List.mem_append_left _ there, equal⟩
      · obtain ⟨other, there, equal⟩ := two.1 term inside
        exact ⟨other, List.mem_append_right _ there, equal⟩
    · intro term inside
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨other, there, equal⟩ := one.2 term inside
        exact ⟨other, List.mem_append_left _ there, equal⟩
      · obtain ⟨other, there, equal⟩ := two.2 term inside
        exact ⟨other, List.mem_append_right _ there, equal⟩

theorem SameMembers.single {one two : Pattern} (same : equal one two) : SameMembers equal kind [one] [two] := by
  cases kind with
  | vec => exact .cons same .nil
  | hashBag => exact .cons same .zero
  | hashSet =>
    exact ⟨fun _ inside => ⟨two, List.mem_singleton_self _, by rw [List.mem_singleton.mp inside]; exact same⟩,
      fun _ inside => ⟨one, List.mem_singleton_self _, by rw [List.mem_singleton.mp inside]; exact same⟩⟩

theorem SameMembers.mono {other : Pattern → Pattern → Prop} (weaker : ∀ {one two}, equal one two → other one two)
    {first second : List Pattern} (same : SameMembers equal kind first second) :
    SameMembers other kind first second := by
  cases kind with
  | vec => exact List.Forall₂.imp (fun _ _ => weaker) same
  | hashBag => exact Multiset.Rel.mono same fun _ _ _ _ => weaker
  | hashSet =>
    exact ⟨fun one inside => (same.1 one inside).imp fun _ both => ⟨both.1, weaker both.2⟩,
      fun two inside => (same.2 two inside).imp fun _ both => ⟨both.1, weaker both.2⟩⟩

/-- The order does not matter in a bag and in a set. -/
theorem SameMembers.perm (unordered : kind ≠ .vec) (reflexive : ∀ term, equal term term) {first second : List Pattern}
    (same : first.Perm second) : SameMembers equal kind first second := by
  cases kind with
  | vec => exact absurd rfl unordered
  | hashBag =>
    show Multiset.Rel equal ↑first ↑second
    rw [Multiset.coe_eq_coe.mpr same]
    exact Multiset.rel_refl_of_refl_on fun term _ => reflexive term
  | hashSet =>
    exact ⟨fun one inside => ⟨one, same.mem_iff.mp inside, reflexive one⟩,
      fun two inside => ⟨two, same.mem_iff.mpr inside, reflexive two⟩⟩

/-- In a vector and in a bag there are as many members. -/
theorem SameMembers.length_eq (counted : kind ≠ .hashSet) {first second : List Pattern}
    (same : SameMembers equal kind first second) : first.length = second.length := by
  cases kind with
  | vec => exact List.Forall₂.length_eq same
  | hashBag => simpa using Multiset.card_eq_card_of_rel same
  | hashSet => exact absurd rfl counted

end Same

/-! ## Equations between members -/

/-- **A side of an equation is one member, or it stands at another sort**: it begins with a constructor other than the
unit, or it is a variable of another sort, or a collection that no constructor of the sort takes as it is. -/
def oneMember (language : LanguageDef.Source) (sort : String) (unit : Option String) (equation : Equation) : Pattern → Bool
  | .apply label _ => unit != some label
  | .fvar name => equation.typeContext.all fun entry => entry.1 != name || entry.2 != .base sort
  | .collection kind _ _ => language.terms.all fun rule => rule.category != sort || match rule.bareParams with
      | [.simple _ (.collection other _)] => other != kind
      | _ => true
  | .subst _ _ => false
  | _ => true

/-- **An equation between members, or at another sort.** It may have conditions, rests of collections, variables that
move across binders, and variables on one side only. -/
def betweenMembers (language : LanguageDef.Source) (sort : String) (unit : Option String) (equation : Equation) : Bool :=
  oneMember language sort unit equation equation.left && oneMember language sort unit equation equation.right

section Equations

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort : String} {unit : Option String}

/-- No constructor of the sort takes such a collection. -/
theorem no_collection {equation : Equation} {kind : CollType} {elements : List Pattern} {rest : Option String}
    (good : oneMember language sort unit equation (.collection kind elements rest) = true) {rule : GrammarRule}
    (listed : rule ∈ language.terms) {name : String} {elementType : TypeExpr}
    (shape : rule.bareParams = [.simple name (.collection kind elementType)]) : rule.category ≠ sort := by
  intro same
  have found := List.all_eq_true.mp good rule listed
  simp [same, shape] at found

/-- A declared variable of an equation has another sort. -/
theorem no_variable {equation : Equation} {name : String}
    (good : oneMember language sort unit equation (.fvar name) = true) :
    FreeTypeContext.ofList equation.typeContext name ≠ some (.base sort) := by
  intro declared
  have found := List.all_eq_true.mp good _ (mem_of_ofList_eq_some declared)
  simp at found

/-- A side that stands at the sort begins with a constructor other than the unit. -/
theorem side_headed {equation : Equation} {side : Pattern} (good : oneMember language sort unit equation side = true)
    {context : MetaContext}
    (known : ∀ name type, context [] name = some type → FreeTypeContext.ofList equation.typeContext name = some type)
    (typed : ScopedHasType language context [] side (.base sort)) :
    ∃ label arguments, side = .apply label arguments ∧ unit ≠ some label := by
  generalize whole : TypeExpr.base sort = type at typed
  generalize none : ([] : List TypeExpr) = bound at typed
  cases typed with
  | bvar looked => subst none; simp at looked
  | fvar looked => subst none whole; exact absurd (known _ _ looked) (no_variable good)
  | constructor _ _ _ => exact ⟨_, _, rfl, by simpa [oneMember] using good⟩
  | lambda _ | multiLambda _ | collection _ _ => cases whole
  | subst _ _ => simp [oneMember] at good
  | collectionConstructor listed shape _ _ =>
    injection whole with whole
    exact absurd whole.symm (no_collection good listed shape)

/-- The same for the side that an equation with declared bindings makes. -/
theorem declared_headed {equation : Equation} {rule : RewriteRule} (own : rule.typeContext = equation.typeContext)
    {spec : RuleBindingSpec} {side : Pattern} (good : oneMember language sort unit equation side = true)
    (typed : DeclaredHasType language rule spec [] [] side (.base sort)) :
    ∃ label arguments, side = .apply label arguments ∧ unit ≠ some label := by
  generalize whole : TypeExpr.base sort = type at typed
  generalize none : ([] : List TypeExpr) = bound at typed
  cases typed with
  | bvar looked => subst none; simp at looked
  | fvar looked _ _ _ =>
    subst whole
    have declared := instanceContext_sound looked
    rw [own] at declared
    exact absurd declared (no_variable good)
  | constructor _ _ _ => exact ⟨_, _, rfl, by simpa [oneMember] using good⟩
  | lambda _ | multiLambda _ | collection _ _ => cases whole
  | collectionConstructor listed shape _ _ =>
    injection whole with whole
    exact absurd whole.symm (no_collection good listed shape)

/-- **Both sides of an instance of an equation at the sort begin with a constructor** other than the unit. -/
theorem instance_headed (between : ∀ equation ∈ language.equations, betweenMembers language sort unit equation = true)
    {bound : List TypeExpr} {first second : Pattern}
    (law : SortedEquationInstance base language bound (.base sort) first second) :
    (∃ label arguments, first = .apply label arguments ∧ unit ≠ some label) ∧
      ∃ label arguments, second = .apply label arguments ∧ unit ≠ some label := by
  have sides : ∀ {equation : Equation} (orientation : Orientation), equation ∈ language.equations →
      oneMember language sort unit equation (orientedRule equation orientation).left = true ∧
        oneMember language sort unit equation (orientedRule equation orientation).right = true := by
    intro equation orientation listed
    have good := between equation listed
    simp only [betweenMembers, Bool.and_eq_true] at good
    cases orientation
    · exact good
    · exact good.symm
  have declared : ∀ {equation : Equation} {orientation : Orientation} {name : String} {type : TypeExpr},
      FreeTypeContext.ofList (instanceContext (orientedRule equation orientation)) name = some type →
        FreeTypeContext.ofList equation.typeContext name = some type := by
    intro equation orientation name type looked
    simpa only [orientedRule_typeContext] using instanceContext_sound looked
  obtain ⟨_, law⟩ := law
  cases law with
  | @oriented equation orientation _ _ _ _ _ listed _ _ matched _ typed _ _ made =>
    obtain ⟨one, two⟩ := sides orientation listed
    obtain ⟨label, arguments, left, other⟩ := side_headed one
      (fun name type looked => declared (captureContext_eq_some looked).2) typed.left
    obtain ⟨label', arguments', right, other'⟩ := side_headed two
      (fun name type looked => declared (ruleUseContext_sound _ name type looked)) typed.right
    constructor
    · rw [left] at matched
      cases matchPattern_sound matched with
      | apply _ _ => exact ⟨_, _, rfl, other⟩
    · rw [← made, Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic, applyRuleBindings,
        right, applyBindingsScoped_apply]
      exact ⟨_, _, rfl, other'⟩
  | @declared equation orientation _ spec _ _ _ listed _ _ named _ matched typed _ _ made =>
    obtain ⟨one, two⟩ := sides orientation listed
    obtain ⟨label, arguments, left, other⟩ := side_headed one
      (fun name type looked => declared (captureContext_eq_some looked).2) typed.left
    obtain ⟨label', arguments', right, other'⟩ := declared_headed (orientedRule_typeContext equation orientation) two
      typed.right
    constructor
    · unfold Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule at matched
      rw [left] at matched
      cases first with
      | apply actual _ =>
        by_cases same : label = actual
        · exact ⟨_, _, rfl, same ▸ other⟩
        · simp [matchPatternReading, same] at matched
      | _ => simp [matchPatternReading] at matched
    · simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleReduct?, named] at made
      split at made
      · rw [right, applyBindingsScoped_apply, Option.some.injEq] at made
        rw [← made]
        exact ⟨_, _, rfl, other'⟩
      · obtain ⟨_, rfl⟩ := Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.reduct?_headed made right
        exact ⟨_, _, rfl, other'⟩

end Equations

/-! ## Equal terms have the same members -/

/-- **The laws of a collection are the only ones at its sort**: it is written bare, no other constructor of the sort has
laws or writes such collections, and each equation of the definition is between members or at another sort. -/
structure OnlyLaws (language : LanguageDef.Source) (rule : GrammarRule) (kind : CollType) (unit : Option String) : Prop where
  bare : rule.collectionRepresentation = .bare
  only : ∀ other ∈ language.terms, other.category = rule.category → ∀ name elementType,
    other.bareParams = [.simple name (.collection kind elementType)] → elementType = .base rule.category
  laws : ∀ other kind' algebra, AlgebraRule language other kind' algebra → other.category = rule.category →
    kind' = kind ∧ other.collectionRepresentation = .bare ∧ ∀ name, algebra.unit = some name → unit = some name
  between : ∀ equation ∈ language.equations, betweenMembers language rule.category unit equation = true

section Equal

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {rule : GrammarRule} {kind : CollType}
  {unit : Option String} {bound : List TypeExpr}

/-- The constructor with which a term begins. -/
def head? : Pattern → Option String
  | .apply label _ => some label
  | _ => none

/-- Equal members. If the definition has no equations of its own, they begin with the same constructor. -/
def Partners (base : BasePremiseEvaluator) (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr)
    (first second : Pattern) : Prop :=
  EqualIn base language bound type first second ∧ (language.equations = [] → head? first = head? second)

theorem partners_refl {type : TypeExpr} (terms : List Pattern) :
    SameMembers (Partners base language bound type) kind terms terms := .refl (fun _ => ⟨.refl _, fun _ => rfl⟩) terms

/-- **An equation keeps the members of a term**, each up to the equations. -/
theorem members_of_step (only : OnlyLaws language rule kind unit) {redex contractum : Pattern}
    {context : OneHoleContext} {bound found : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language FreeTypeContext.empty redex context bound type found result)
    (compatible : RepresentationCompatible redex contractum)
    (law : SortedEquationGenerator base language found result redex contractum) : type = .base rule.category →
      isObjectPattern (context.fill redex) = true →
        SameMembers (Partners base language bound (.base rule.category)) kind
          (membersOf kind unit (context.fill redex)) (membersOf kind unit (context.fill contractum)) := by
  induction selected with
  | @here bound type typed =>
    intro sort _
    simp only [OneHoleContext.fill]
    -- Another collection of this sort is one member, and stays one.
    have other : ∀ {kind' : CollType} {first second : List Pattern}, redex = .collection kind' first none →
        contractum = .collection kind' second none → kind' ≠ kind →
          SameMembers (Partners base language bound (.base rule.category)) kind (membersOf kind unit redex)
            (membersOf kind unit contractum) := by
      intro kind' first second one two different
      have equal : EqualIn base language bound type redex contractum :=
        .rel _ _ (.inContext .hole (.here typed) compatible law)
      rw [sort] at equal
      rw [one, two] at equal ⊢
      simp only [membersOf, different, ite_false]
      exact .single ⟨equal, fun _ => rfl⟩
    rcases law with authored | derived
    · subst sort
      obtain ⟨⟨_, _, rfl, one⟩, _, _, rfl, two⟩ := instance_headed only.between authored
      rw [membersOf_apply (.inl one), membersOf_apply (.inl two)]
      refine .single ⟨.rel _ _ (.inContext .hole (.here typed) compatible (.inl authored)), fun none => ?_⟩
      obtain ⟨_, authored⟩ := authored
      cases authored with
      | oriented listed _ _ _ _ _ _ _ _ | declared listed _ _ _ _ _ _ _ _ _ => rw [none] at listed; cases listed
    · cases derived with
      | bagPerm _ _ same =>
        by_cases here : .hashBag = kind
        · subst here
          rw [membersOf_collection, membersOf_collection]
          exact .perm (by decide) (fun _ => ⟨.refl _, fun _ => rfl⟩) (same.flatMap_right _)
        · exact other rfl rfl here
      | setPerm _ _ same =>
        by_cases here : .hashSet = kind
        · subst here
          rw [membersOf_collection, membersOf_collection]
          exact .perm (by decide) (fun _ => ⟨.refl _, fun _ => rfl⟩) (same.flatMap_right _)
        · exact other rfl rfl here
      | setDedup _ _ =>
        by_cases here : .hashSet = kind
        · subst here
          rw [membersOf_collection, membersOf_collection]
          simp only [List.flatMap_cons]
          exact ⟨fun term inside => ⟨term, by simpa using inside, .refl _, fun _ => rfl⟩,
            fun term inside => ⟨term, by simpa using inside, .refl _, fun _ => rfl⟩⟩
        · exact other rfl rfl here
      | flatten declared _ _ =>
        obtain ⟨rfl, bare, _⟩ := only.laws _ _ _ declared (TypeExpr.base.inj sort)
        simp only [collectionValue_bare bare, membersOf_collection, List.flatMap_append, List.flatMap_cons,
          List.append_assoc]
        exact partners_refl _
      | singleton declared _ _ =>
        obtain ⟨rfl, bare, _⟩ := only.laws _ _ _ declared (TypeExpr.base.inj sort)
        simp only [collectionValue_bare bare, membersOf_collection, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact partners_refl _
      | unitElim declared named _ =>
        obtain ⟨rfl, bare, same⟩ := only.laws _ _ _ declared (TypeExpr.base.inj sort)
        simp only [collectionValue_bare bare, membersOf_collection, List.flatMap_append, List.flatMap_cons,
          membersOf_unit (same _ named), List.nil_append]
        exact partners_refl _
      | emptyUnit declared named =>
        obtain ⟨rfl, bare, same⟩ := only.laws _ _ _ declared (TypeExpr.base.inj sort)
        simp only [collectionValue_bare bare, membersOf_collection, List.flatMap_nil, membersOf_unit (same _ named)]
        exact partners_refl _
  | @application rule' before after inner _ _ _ _ _ _ _ listed ordinary typed split lengths expected inside _ =>
    intro same _
    simp only [OneHoleContext.fill]
    rw [membersOf_apply (.inr (by simp)), membersOf_apply (.inr (by simp))]
    refine .single ⟨.rel _ _ ?_, fun _ => rfl⟩
    have step := SortedEquationContextStep.inContext (.apply rule'.label before inner after)
      (.application listed ordinary typed split lengths expected inside) compatible law
    rw [same] at step
    exact step
  | lambda _ _ | multiLambda _ _ | collection _ _ _ => exact fun same => by cases same
  | substBody _ _ _ | substReplacement _ _ _ =>
    exact fun _ object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | @collectionConstructor rule' _ kind' before after inner rest _ _ _ _ listed shape typed inside more =>
    intro same object
    simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
    obtain ⟨rfl, object⟩ := object
    have changed := SortedEquationContextStep.inContext (.collection kind' before inner after none)
      (.collectionConstructor listed shape typed inside) compatible law
    rw [same] at changed
    simp only [OneHoleContext.fill] at changed ⊢
    by_cases here : kind' = kind
    · subst here
      injection same with same
      obtain rfl := only.only _ listed same _ _ shape
      have part := more law rfl (isObjectPatternList_iff.mp object _ (List.mem_append_right _ List.mem_cons_self))
      simp only [membersOf_collection, List.flatMap_append, List.flatMap_cons]
      exact .append (partners_refl _) (.append part (partners_refl _))
    · simp only [membersOf, here, ite_false]
      exact .single ⟨.rel _ _ changed, fun _ => rfl⟩

/-- Equal terms are both object terms, or neither is. -/
theorem object_iff {type : TypeExpr} {first second : Pattern} (equal : EqualIn base language bound type first second) :
    isObjectPattern first = true ↔ isObjectPattern second = true := by
  induction equal with
  | rel _ _ step =>
    cases step with
    | inContext context _ _ law =>
      have hole := (sortedEquationGenerator_profile law).1
      exact ⟨fun object => isObjectPattern_fill_replace context object hole.mp,
        fun object => isObjectPattern_fill_replace context object hole.mpr⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ earlier => exact earlier.symm
  | trans _ _ _ _ _ one two => exact one.trans two

/-- **Equal terms have the same members**, up to the equations: in their order, one to one, or as a set. If the
definition has no equations of its own, equal members begin with the same constructor. -/
theorem partners_of_equal (only : OnlyLaws language rule kind unit) {first second : Pattern}
    (equal : EqualIn base language bound (.base rule.category) first second) : isObjectPattern first = true →
      SameMembers (Partners base language bound (.base rule.category)) kind (membersOf kind unit first)
        (membersOf kind unit second) := by
  induction equal with
  | rel _ _ step =>
    cases step with
    | inContext context selected compatible law => exact members_of_step only selected compatible law rfl
  | refl _ => exact fun _ => partners_refl _
  | symm _ _ equal earlier =>
    exact fun object => (earlier ((object_iff equal).mpr object)).symm fun same =>
      ⟨.symm _ _ same.1, fun none => (same.2 none).symm⟩
  | trans _ _ _ one _ earlier later =>
    exact fun object => (earlier object).trans (fun one two =>
      ⟨.trans _ _ _ one.1 two.1, fun none => (one.2 none).trans (two.2 none)⟩) (later ((object_iff one).mp object))

theorem members_of_equal (only : OnlyLaws language rule kind unit) {first second : Pattern}
    (equal : EqualIn base language bound (.base rule.category) first second) (object : isObjectPattern first = true) :
    SameMembers (EqualIn base language bound (.base rule.category)) kind (membersOf kind unit first)
      (membersOf kind unit second) := (partners_of_equal only equal object).mono And.left

/-! ## A term is the collection of its members -/

/-- Members are opened one after the other. -/
theorem open_members (carrier : Carrier language rule kind unit) (bare : rule.collectionRepresentation = .bare) :
    ∀ {terms before : List Pattern}, (∀ term ∈ before ++ terms, Formed language bound (.base rule.category) term) →
      (∀ term ∈ terms, EqualIn base language bound (.base rule.category) term
        (.collection kind (membersOf kind unit term) none)) →
        EqualIn base language bound (.base rule.category) (.collection kind (before ++ terms) none)
          (.collection kind (before ++ terms.flatMap (membersOf kind unit)) none)
  | [], _, _, _ => .refl _
  | term :: terms, before, formed, each => by
      have written_bare : ∀ members, written rule kind members none = .collection kind members none := fun members => by
        simp [written, bare]
      have one : ∀ other ∈ before, Formed language bound (.base rule.category) other :=
        fun other inside => formed other (List.mem_append_left _ inside)
      have two : ∀ other ∈ terms, Formed language bound (.base rule.category) other :=
        fun other inside => formed other (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
      have here := each term List.mem_cons_self
      have opened : ∀ other ∈ membersOf kind unit term, Formed language bound (.base rule.category) other := by
        have known := here.formed.mp (formed term (List.mem_append_right _ List.mem_cons_self))
        rw [← written_bare] at known
        exact (formed_list carrier).mp known
      have first := equal_member (base := base) carrier one two here
      have second := equal_flat (base := base) carrier (before := before) (inner := membersOf kind unit term)
        (after := terms) (by
          intro other inside
          rcases List.mem_append.mp inside with inside | inside
          · rcases List.mem_append.mp inside with inside | inside
            · exact one other inside
            · exact opened other inside
          · exact two other inside)
      simp only [written_bare] at first second
      have rest := open_members carrier bare (before := before ++ membersOf kind unit term) (terms := terms) (by
        intro other inside
        rcases List.mem_append.mp inside with inside | inside
        · rcases List.mem_append.mp inside with inside | inside
          · exact one other inside
          · exact opened other inside
        · exact two other inside) fun other inside => each other (List.mem_cons_of_mem _ inside)
      rw [List.flatMap_cons, ← List.append_assoc]
      exact .trans _ _ _ first (.trans _ _ _ second rest)

/-- **A term is equal to the collection of its members.** -/
theorem equal_members (carrier : Carrier language rule kind unit) (bare : rule.collectionRepresentation = .bare)
    (term : Pattern) : Formed language bound (.base rule.category) term →
      EqualIn base language bound (.base rule.category) term (written rule kind (membersOf kind unit term) none) := by
  have written_bare : ∀ members, written rule kind members none = .collection kind members none := fun members => by
    simp [written, bare]
  induction term using Pattern.inductionOn with
  | hcollection other terms rest each =>
    intro formed
    rcases members_cases kind unit (.collection other terms rest) with ⟨_, same⟩ | ⟨_, _, same⟩ | alone
    · injection same with one two three
      subst one two three
      rw [← written_bare] at formed
      have inside := (formed_list carrier).mp formed
      have opened := open_members (base := base) (unit := unit) carrier bare (before := []) (terms := terms)
        (by simpa using inside) (fun term found => by
          have := each term found (inside term found)
          rwa [written_bare] at this)
      rw [membersOf_collection, written_bare]
      simpa using opened
    · cases same
    · rw [alone]; exact .symm _ _ (equal_alone carrier formed)
  | happly label arguments _ =>
    intro formed
    rcases members_cases kind unit (.apply label arguments) with ⟨_, same⟩ | ⟨name, named, same⟩ | alone
    · cases same
    · rw [same, membersOf_unit named]; exact .symm _ _ (equal_empty carrier named)
    · rw [alone]; exact .symm _ _ (equal_alone carrier formed)
  | _ =>
    intro formed
    simp only [membersOf]
    exact .symm _ _ (equal_alone carrier formed)

/-- **The members of a term are terms of the sort.** -/
theorem members_formed (carrier : Carrier language rule kind unit) (bare : rule.collectionRepresentation = .bare)
    (base : BasePremiseEvaluator) {term : Pattern} (formed : Formed language bound (.base rule.category) term) :
    ∀ member ∈ membersOf kind unit term, Formed language bound (.base rule.category) member :=
  (formed_list carrier).mp ((equal_members (base := base) carrier bare term formed).formed.mp formed)

/-- A member of a set that is equal to one that is listed already can be left out. -/
theorem equal_absorb (carrier : Carrier language rule .hashSet unit) {terms : List Pattern}
    (one : ∀ term ∈ terms, Formed language bound (.base rule.category) term) : ∀ {more : List Pattern},
      (∀ term ∈ more, ∃ other ∈ terms, EqualIn base language bound (.base rule.category) other term) →
        EqualIn base language bound (.base rule.category) (written rule .hashSet (terms ++ more) none)
          (written rule .hashSet terms none)
  | [], _ => by rw [List.append_nil]; exact .refl _
  | term :: more, known => by
      obtain ⟨other, inside, equal⟩ := known term List.mem_cons_self
      have later := equal_absorb carrier one (more := more) fun term inside =>
        known term (List.mem_cons_of_mem _ inside)
      obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
      have two : ∀ term ∈ more, Formed language bound (.base rule.category) term := by
        intro term inside
        obtain ⟨other, there, equal⟩ := known term (List.mem_cons_of_mem _ inside)
        exact equal.formed.mp (one other there)
      have all : ∀ term ∈ (before ++ other :: after) ++ more, Formed language bound (.base rule.category) term := by
        intro term inside
        rcases List.mem_append.mp inside with inside | inside
        · exact one term inside
        · exact two term inside
      have rest : ∀ term ∈ (before ++ after) ++ more, Formed language bound (.base rule.category) term :=
        fun term inside => all term (by
          simp only [List.mem_append, List.mem_cons] at inside ⊢
          tauto)
      have single := equal.formed.mp (one other inside)
      refine .trans _ _ _ (equal_perm carrier (by decide) (second := term :: ((before ++ other :: after) ++ more)) ?_
        List.perm_middle) (.trans _ _ _ (equal_first carrier all (.symm _ _ equal)) (.trans _ _ _ ?_ later))
      · intro item inside
        rcases List.mem_append.mp inside with inside | inside
        · exact one item inside
        · rcases List.mem_cons.mp inside with rfl | inside
          · exact single
          · exact two item inside
      · -- The other term is listed twice now.
        have order : ((before ++ other :: after) ++ more).Perm (other :: ((before ++ after) ++ more)) := by
          rw [List.append_assoc, List.append_assoc, List.cons_append]
          exact List.perm_middle
        have listed : ∀ term ∈ other :: ((before ++ after) ++ more), Formed language bound (.base rule.category) term :=
          fun term inside => all term (order.mem_iff.mpr inside)
        refine .trans _ _ _ (equal_perm carrier (by decide) ?_ (order.cons other)) (.trans _ _ _
          (equal_twice carrier listed) (.symm _ _ (equal_perm carrier (by decide) all order)))
        intro item inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact one _ (by simp)
        · exact all item inside

/-- The members of two bags that correspond one to one, in an order in which partners stand at the same place. -/
theorem partners_of_rel {equal : Pattern → Pattern → Prop} : ∀ {first second : List Pattern},
    Multiset.Rel equal ↑first ↑second → ∃ middle, List.Forall₂ equal first middle ∧ middle.Perm second
  | [], second, same => by
      have none : second = [] := by simpa using same
      exact ⟨[], .nil, by rw [none]⟩
  | term :: first, second, same => by
      have same : Multiset.Rel equal (term ::ₘ ↑first) ↑second := same
      obtain ⟨partner, others, here, rest, parts⟩ := Multiset.rel_cons_left.mp same
      obtain ⟨others, rfl⟩ := Quot.exists_rep others
      obtain ⟨middle, partners, order⟩ := partners_of_rel rest
      exact ⟨partner :: middle, .cons here partners, (order.cons partner).trans (Multiset.coe_eq_coe.mp parts).symm⟩

/-- **Collections with the same members are equal.** -/
theorem equal_of_same (carrier : Carrier language rule kind unit) {first second : List Pattern}
    (formed : ∀ term ∈ first, Formed language bound (.base rule.category) term)
    (same : SameMembers (EqualIn base language bound (.base rule.category)) kind first second) :
    EqualIn base language bound (.base rule.category) (written rule kind first none)
      (written rule kind second none) := by
  -- One member after the other is replaced by its partner.
  have along : ∀ {first second before : List Pattern}, (∀ term ∈ before ++ first,
      Formed language bound (.base rule.category) term) →
        List.Forall₂ (EqualIn base language bound (.base rule.category)) first second →
          EqualIn base language bound (.base rule.category) (written rule kind (before ++ first) none)
            (written rule kind (before ++ second) none) := by
    intro first second before formed partners
    induction partners generalizing before with
    | nil => exact .refl _
    | @cons one two first second equal _ earlier =>
      have here := equal_member (base := base) carrier (before := before) (after := first)
        (fun term inside => formed term (List.mem_append_left _ inside))
        (fun term inside => formed term (List.mem_append_right _ (List.mem_cons_of_mem _ inside))) equal
      have later := earlier (before := before ++ [two]) (by
        intro term inside
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at inside
        rcases inside with inside | rfl | inside
        · exact formed term (List.mem_append_left _ inside)
        · exact equal.formed.mp (formed one (List.mem_append_right _ List.mem_cons_self))
        · exact formed term (List.mem_append_right _ (List.mem_cons_of_mem _ inside)))
      simp only [List.append_assoc, List.singleton_append] at later
      exact .trans _ _ _ here later
  cases kind with
  | vec => exact along (before := []) (by simpa using formed) same
  | hashBag =>
    obtain ⟨middle, partners, order⟩ := partners_of_rel same
    have known := along (before := []) (by simpa using formed) partners
    refine .trans _ _ _ known (equal_perm carrier (by decide) ?_ order)
    exact (formed_list carrier).mp (known.formed.mp ((formed_list carrier).mpr (by simpa using formed)))
  | hashSet =>
    have back : ∀ term ∈ second, Formed language bound (.base rule.category) term := by
      intro term inside
      obtain ⟨other, there, equal⟩ := same.2 term inside
      exact equal.formed.mp (formed other there)
    have all : ∀ term ∈ first ++ second, Formed language bound (.base rule.category) term := by
      intro term inside
      rcases List.mem_append.mp inside with inside | inside
      · exact formed term inside
      · exact back term inside
    refine .trans _ _ _ (.symm _ _ (equal_absorb carrier formed same.2)) (.trans _ _ _
      (equal_perm carrier (by decide) all List.perm_append_comm) (equal_absorb carrier back fun term inside => ?_))
    obtain ⟨other, there, equal⟩ := same.1 term inside
    exact ⟨other, there, .symm _ _ equal⟩

end Equal

/-! ## Where a step happens, counted in members -/

/-- A part with so many members has to be asked for. -/
def Reach.allows : Reach → ℕ → Prop
  | .none, _ => False
  | .exactly count, length => length = count
  | .every, _ => True

section Counted

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {rule : GrammarRule} {kind : CollType}
  {unit : Option String} {bound : List TypeExpr} {rewrite : RewriteRule}

/-- **What a rewrite can meet, counted in members.** If its left side begins with a constructor, it meets no part with
several members: the members of the part are those of one term that begins with this constructor. If it lists its
members, each with a constructor of its own and without a rest, it meets the parts with as many members, for a set those
whose members are among so many. -/
theorem part_met (carrier : Carrier language rule kind unit) (only : OnlyLaws language rule kind unit)
    (unordered : kind ≠ .vec) {part : List Pattern} {next : Pattern}
    (formed : ∀ term ∈ part, Formed language bound (.base rule.category) term)
    (members : ∀ member ∈ part, membersOf kind unit member = [member])
    (contracts : ContractsIn base language bound (.base rule.category) rewrite (written rule kind part none) next) :
    (fixed rule kind unit rewrite.left = true → ∃ member, Single rule kind unit member ∧
      SameMembers (EqualIn base language bound (.base rule.category)) kind part [member]) ∧
    ∀ count, reach rule kind unit rewrite = .exactly count → ∃ listed, listed.length = count ∧
      SameMembers (EqualIn base language bound (.base rule.category)) kind part listed := by
  obtain ⟨_, source, _, here, ⟨initial, _, matched, _, _⟩, _⟩ := contracts
  have whole := (formed_list carrier).mpr formed
  have alone : ∀ {terms : List Pattern}, (∀ member ∈ terms, membersOf kind unit member = [member]) →
      membersOf kind unit (written rule kind terms none) = terms := by
    intro terms each
    simp only [written, only.bare, membersOf_collection]
    clear whole
    induction terms with
    | nil => rfl
    | cons term terms earlier =>
      rw [List.flatMap_cons, each term List.mem_cons_self, earlier fun other inside =>
        each other (List.mem_cons_of_mem _ inside)]
      rfl
  have same := members_of_equal only here whole.2.2.1
  rw [alone members] at same
  refine ⟨fun good => ?_, fun count counted => ?_⟩
  · have single := single_of_match good matched
    rw [members_single only.bare single] at same
    exact ⟨source, single, same⟩
  · obtain ⟨listed, length, each, _, equal⟩ :=
      exactly_of_match (base := base) carrier unordered counted matched (here.formed.mp whole)
    refine ⟨listed, length, same.trans (fun one two => .trans _ _ _ one two) ?_⟩
    have back := members_of_equal only (.symm _ _ equal) (here.formed.mp whole).2.2.1
    rwa [alone fun member inside => members_single only.bare (each member inside)] at back

/-- **Where the steps of a definition happen, counted in the members of the collection.** The members of the first are
divided into a part and the others: in a bag each belongs to one of them, in a set to one or to both. Then

* the part is one member, and this takes any step of the definition,
* or a rewrite takes the part as a whole, and the part is everything, or it has a number of members that `reach` asks
  for.

What is made stands beside the others. -/
theorem step_iff_members (carrier : Carrier language rule kind unit) (only : OnlyLaws language rule kind unit)
    (unordered : kind ≠ .vec) (answers : Local base)
    (context : ∃ rewrite ∈ language.rewrites, Congruence rule kind rewrite) {first second : Pattern}
    (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second) :
    StepIn base language bound (.base rule.category) first second ↔ ∃ part others next,
      SameMembers (EqualIn base language bound (.base rule.category)) kind (membersOf kind unit first)
          (part ++ others) ∧
        ((∃ member, part = [member] ∧ StepIn base language bound (.base rule.category) member next) ∨
          ∃ rewrite ∈ language.rewrites, ¬ Congruence rule kind rewrite ∧
            (others = [] ∨ (reach rule kind unit rewrite).allows part.length) ∧
              ContractsIn base language bound (.base rule.category) rewrite (written rule kind part none) next) ∧
          EqualIn base language bound (.base rule.category) (written rule kind (next :: others) none) second := by
  have written_bare : ∀ members, written rule kind members none = .collection kind members none := fun members => by
    simp [written, only.bare]
  constructor
  · intro step
    -- The members of what stands in a collection, instead of what stands there.
    have opened : ∀ {before terms : List Pattern}, (∀ term ∈ before ++ terms,
        Formed language bound (.base rule.category) term) →
          EqualIn base language bound (.base rule.category) (written rule kind (before ++ terms) none)
            (written rule kind (before ++ terms.flatMap (membersOf kind unit)) none) := by
      intro before terms formed
      rw [written_bare, written_bare]
      refine open_members carrier only.bare formed fun term inside => ?_
      have := equal_members (base := base) carrier only.bare term (formed term (List.mem_append_right _ inside))
      rwa [written_bare] at this
    rcases (step_iff carrier unordered answers context one two).mp step with
      ⟨member, next, others, single, start, step, done⟩ |
      ⟨rewrite, listed, apart, part, others, next, which, start, contracts, done⟩
    · have same := members_of_equal only start one.2.2.1
      rw [written_bare, membersOf_collection, List.flatMap_cons, members_single only.bare single] at same
      refine ⟨[member], others.flatMap (membersOf kind unit), next, same, .inl ⟨member, rfl, step⟩, ?_⟩
      exact .trans _ _ _ (.symm _ _ (opened (before := [next]) ((formed_list carrier).mp (done.formed.mpr two)))) done
    · have same := members_of_equal only start one.2.2.1
      rw [written_bare, membersOf_collection, List.flatMap_append] at same
      have formed := (formed_list carrier).mp (start.formed.mp one)
      have inner := opened (before := []) (terms := part) fun term inside => formed term (List.mem_append_left _ inside)
      refine ⟨part.flatMap (membersOf kind unit), others.flatMap (membersOf kind unit), next, same,
        .inr ⟨rewrite, listed, apart, ?_, ?_⟩, ?_⟩
      · rcases which with rfl | which
        · exact .inl rfl
        · refine .inr ?_
          cases reached : reach rule kind unit rewrite with
          | none => rw [reached] at which; exact which
          | every => trivial
          | exactly count =>
            rw [reached] at which
            obtain ⟨length, each⟩ := which
            have alone : part.flatMap (membersOf kind unit) = part := by
              clear same formed inner contracts start length
              induction part with
              | nil => rfl
              | cons term part earlier =>
                rw [List.flatMap_cons, members_single only.bare (each term List.mem_cons_self),
                  earlier fun other inside => each other (List.mem_cons_of_mem _ inside)]
                rfl
            rw [alone]
            exact length
      · obtain ⟨fuel, source, target, here, contracts, there⟩ := contracts
        exact ⟨fuel, source, target, .trans _ _ _ (.symm _ _ inner) here, contracts, there⟩
      · exact .trans _ _ _ (.symm _ _ (opened (before := [next]) ((formed_list carrier).mp (done.formed.mpr two)))) done
  · rintro ⟨part, others, next, same, how, done⟩
    have start : EqualIn base language bound (.base rule.category) first (written rule kind (part ++ others) none) :=
      .trans _ _ _ (equal_members carrier only.bare first one)
        (equal_of_same carrier (members_formed carrier only.bare base one) same)
    rcases how with ⟨member, rfl, step⟩ | ⟨rewrite, listed, _, _, contracts⟩
    · exact step_beside carrier unordered answers context one two start step done
    · exact contracts_beside carrier unordered answers context listed one two start contracts done

end Counted

end Mettapedia.GSLT.LanguageDef.CollectionParts
