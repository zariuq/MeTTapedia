module

public import Mettapedia.GSLT.LanguageDef.LayeredAtSorts
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagRuleSteps

/-!
# The steps of a definition are transforms on the atoms of its terms

What stands side by side in a parallel composition are the atoms of a space (`atoms`): nested compositions are opened,
the unit is left out, and the order does not matter. A rewrite `{l₁ | … | lₙ | ...rest} ~> {r₁ | … | rₘ | ...rest}` is
then a transform that takes atoms of the forms `l₁, …, lₙ` and puts in the atoms of `r₁, …, rₘ`; what stands beside them
stays as it is (`Fires`).

For a definition of the form `OwnSpace` a term goes to another in one step exactly when one transform leads from the
atoms of the first to the atoms of the second, up to the equations of the definition (`step_iff_fires`). Opening a
composition, dropping a unit and choosing an order are no steps of their own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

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
open Mettapedia.GSLT.LanguageDef.BagNormalForm
  (isObjectPatternList_iff isObjectPattern_fill_replace elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt theoryAt)

/-! ## The atoms of a term -/

mutual
  /-- **The atoms of a term**: what stands side by side in it. Nested parallel compositions are opened, and the unit is
  left out. -/
  def atoms (unit : String) : Pattern → List Pattern
    | .collection .hashBag members none => atomsList unit members
    | .apply label [] => if label = unit then [] else [.apply label []]
    | term => [term]

  def atomsList (unit : String) : List Pattern → List Pattern
    | [] => []
    | term :: terms => atoms unit term ++ atomsList unit terms
end

section Atoms

variable {unit : String}

@[simp] theorem atomsList_eq_flatMap : ∀ terms, atomsList unit terms = terms.flatMap (atoms unit)
  | [] => rfl
  | term :: terms => by simp only [atomsList, List.flatMap_cons, atomsList_eq_flatMap terms]

@[simp] theorem atoms_bag (members : List Pattern) :
    atoms unit (.collection .hashBag members none) = members.flatMap (atoms unit) := by
  simp [atoms]

@[simp] theorem atoms_unit : atoms unit (.apply unit []) = [] := by simp [atoms]

theorem atoms_apply {label : String} {arguments : List Pattern} (other : label ≠ unit ∨ arguments ≠ []) :
    atoms unit (.apply label arguments) = [.apply label arguments] := by
  cases arguments with
  | nil => simp [atoms, other.resolve_right (by simp)]
  | cons _ _ => simp [atoms]

end Atoms

/-! ## The parallel composition of a definition -/

/-- **A constructor for bags**: `{...}` of the sort `sort` takes terms of the sort `member`, written as a plain
collection, and no constructor of `sort` takes a plain bag of another type. -/
structure Bagged (language : LanguageDef.Source) (sort member : String) : Prop where
  own : ∃ rule ∈ language.terms, rule.category = sort ∧
    ∃ name, rule.bareParams = [.simple name (.collection .hashBag (.base member))]
  only : ∀ rule ∈ language.terms, rule.category = sort → ∀ name elementType,
    rule.bareParams = [.simple name (.collection .hashBag elementType)] → elementType = .base member

/-- **A constructor that composes terms of its own sort**: `{...}` takes terms of the sort `sort`, written as a plain
collection, opens nested compositions, and has the unit `unit`. No constructor of the sort takes a plain bag of another
type. -/
structure Composition (language : LanguageDef.Source) (sort unit : String) : Prop where
  own : ∃ rule, AlgebraRule language rule .hashBag ⟨true, some unit⟩ ∧ rule.category = sort ∧
    rule.collectionRepresentation = .bare
  only : ∀ rule ∈ language.terms, rule.category = sort → ∀ name elementType,
    rule.bareParams = [.simple name (.collection .hashBag elementType)] → elementType = .base sort

/-- **The parallel composition of a definition**: a constructor that composes terms of its own sort, and the only one of
this sort whose collections have laws. -/
structure Parallel (language : LanguageDef.Source) (sort unit : String) : Prop extends Composition language sort unit where
  laws : ∀ rule kind algebra, AlgebraRule language rule kind algebra → rule.category = sort →
    kind = .hashBag ∧ rule.collectionRepresentation = .bare ∧ ∀ other, algebra.unit = some other → other = unit

section Equal

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort unit : String}

/-- No constructor of the sort takes such a collection. -/
theorem no_collection {equation : Equation} {kind : CollType} {elements : List Pattern} {rest : Option String}
    (good : atomic language sort unit equation (.collection kind elements rest) = true) {rule : GrammarRule}
    (listed : rule ∈ language.terms) {name : String} {elementType : TypeExpr}
    (shape : rule.bareParams = [.simple name (.collection kind elementType)]) : rule.category ≠ sort := by
  intro same
  have found := List.all_eq_true.mp good rule listed
  simp [same, shape] at found

/-- A declared variable of an equation has another sort. -/
theorem no_variable {equation : Equation} {name : String}
    (good : atomic language sort unit equation (.fvar name) = true) :
    FreeTypeContext.ofList equation.typeContext name ≠ some (.base sort) := by
  intro declared
  have found := List.all_eq_true.mp good _ (mem_of_ofList_eq_some declared)
  simp at found

/-- A side that stands at the sort begins with a constructor other than the unit. -/
theorem side_headed {equation : Equation} {side : Pattern} (good : atomic language sort unit equation side = true)
    {context : MetaContext}
    (known : ∀ name type, context [] name = some type → FreeTypeContext.ofList equation.typeContext name = some type)
    (typed : ScopedHasType language context [] side (.base sort)) :
    ∃ label arguments, side = .apply label arguments ∧ label ≠ unit := by
  generalize whole : TypeExpr.base sort = type at typed
  generalize none : ([] : List TypeExpr) = bound at typed
  cases typed with
  | bvar looked => subst none; simp at looked
  | fvar looked => subst none whole; exact absurd (known _ _ looked) (no_variable good)
  | constructor _ _ _ => exact ⟨_, _, rfl, by simpa [atomic] using good⟩
  | lambda _ | multiLambda _ | collection _ _ => cases whole
  | subst _ _ => simp [atomic] at good
  | collectionConstructor listed shape _ _ =>
    injection whole with whole
    exact absurd whole.symm (no_collection good listed shape)

/-- The same for the side that an equation with declared bindings makes. -/
theorem declared_headed {equation : Equation} {rule : RewriteRule} (own : rule.typeContext = equation.typeContext)
    {spec : RuleBindingSpec} {side : Pattern} (good : atomic language sort unit equation side = true)
    (typed : DeclaredHasType language rule spec [] [] side (.base sort)) :
    ∃ label arguments, side = .apply label arguments ∧ label ≠ unit := by
  generalize whole : TypeExpr.base sort = type at typed
  generalize none : ([] : List TypeExpr) = bound at typed
  cases typed with
  | bvar looked => subst none; simp at looked
  | fvar looked _ _ _ =>
    subst whole
    have declared := instanceContext_sound looked
    rw [own] at declared
    exact absurd declared (no_variable good)
  | constructor _ _ _ => exact ⟨_, _, rfl, by simpa [atomic] using good⟩
  | lambda _ | multiLambda _ | collection _ _ => cases whole
  | collectionConstructor listed shape _ _ =>
    injection whole with whole
    exact absurd whole.symm (no_collection good listed shape)

/-- **Both sides of an instance of an equation at the sort begin with a constructor** other than the unit. -/
theorem instance_headed (between : ∀ equation ∈ language.equations, betweenAtoms language sort unit equation = true)
    {bound : List TypeExpr} {first second : Pattern}
    (law : SortedEquationInstance base language bound (.base sort) first second) :
    (∃ label arguments, first = .apply label arguments ∧ label ≠ unit) ∧
      ∃ label arguments, second = .apply label arguments ∧ label ≠ unit := by
  have sides : ∀ {equation : Equation} (orientation : Orientation), equation ∈ language.equations →
      atomic language sort unit equation (orientedRule equation orientation).left = true ∧
        atomic language sort unit equation (orientedRule equation orientation).right = true := by
    intro equation orientation listed
    have good := between equation listed
    simp only [betweenAtoms, Bool.and_eq_true] at good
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

/-- **An instance of an equation at the sort is between atoms.** -/
theorem instance_atoms (between : ∀ equation ∈ language.equations, betweenAtoms language sort unit equation = true)
    {bound : List TypeExpr} {first second : Pattern}
    (law : SortedEquationInstance base language bound (.base sort) first second) :
    atoms unit first = [first] ∧ atoms unit second = [second] := by
  obtain ⟨⟨_, _, rfl, one⟩, _, _, rfl, two⟩ := instance_headed between law
  exact ⟨atoms_apply (.inl one), atoms_apply (.inl two)⟩

/-- Atoms one to one, each equal to its partner. -/
abbrev Same (base : BasePremiseEvaluator) (language : LanguageDef.Source) (sort : String) : Multiset Pattern →
    Multiset Pattern → Prop := Multiset.Rel (EqualAt base language (.base sort))

theorem Same.refl (atoms : Multiset Pattern) : Same base language sort atoms atoms :=
  Multiset.rel_refl_of_refl_on fun _ _ => .refl _

theorem Same.symm {first second : Multiset Pattern} (same : Same base language sort first second) :
    Same base language sort second first :=
  Multiset.rel_flip.mp (same.mono fun _ _ _ _ equal => Relation.EqvGen.symm _ _ equal)

theorem Same.trans {first second third : Multiset Pattern} (one : Same base language sort first second)
    (two : Same base language sort second third) : Same base language sort first third :=
  haveI : IsTrans Pattern (EqualAt base language (.base sort)) := ⟨fun _ _ _ => Relation.EqvGen.trans _ _ _⟩
  Multiset.Rel.trans _ one two

theorem same_append {first second third fourth : List Pattern} (one : Same base language sort ↑first ↑second)
    (two : Same base language sort ↑third ↑fourth) : Same base language sort ↑(first ++ third) ↑(second ++ fourth) := by
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  exact one.add two

/-- **An equation keeps the atoms of a term**, each up to the equations. -/
theorem atoms_of_step (parallel : Parallel language sort unit)
    (between : ∀ equation ∈ language.equations, betweenAtoms language sort unit equation = true)
    {redex contractum : Pattern}
    {context : OneHoleContext} {bound found : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language FreeTypeContext.empty redex context bound type found result)
    (compatible : RepresentationCompatible redex contractum)
    (law : SortedEquationGenerator base language found result redex contractum) : bound = [] → type = .base sort →
      isObjectPattern (context.fill redex) = true →
        Same base language sort ↑(atoms unit (context.fill redex)) ↑(atoms unit (context.fill contractum)) := by
  induction selected with
  | here typed =>
    rintro rfl rfl _
    simp only [OneHoleContext.fill]
    rcases law with authored | derived
    · obtain ⟨one, two⟩ := instance_atoms between authored
      rw [one, two]
      exact .cons (.rel _ _ (.inContext .hole (.here typed) compatible (.inl authored))) .zero
    · cases derived with
      | bagPerm _ _ same =>
        rw [atoms_bag, atoms_bag, Multiset.coe_eq_coe.mpr (same.flatMap_right (atoms unit))]
        exact .refl _
      | setPerm listed elements same =>
        exact .cons (.rel _ _ (.inContext .hole (.here typed) compatible (.inr (.setPerm listed elements same)))) .zero
      | setDedup listed elements =>
        exact .cons (.rel _ _ (.inContext .hole (.here typed) compatible (.inr (.setDedup listed elements)))) .zero
      | flatten declared _ _ =>
        obtain ⟨rfl, bare, _⟩ := parallel.laws _ _ _ declared rfl
        simp only [collectionValue_bare bare, atoms_bag, List.flatMap_append, List.flatMap_cons, List.append_assoc]
        exact .refl _
      | singleton declared _ _ =>
        obtain ⟨rfl, bare, _⟩ := parallel.laws _ _ _ declared rfl
        simp only [collectionValue_bare bare, atoms_bag, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact .refl _
      | unitElim declared named _ =>
        obtain ⟨rfl, bare, same⟩ := parallel.laws _ _ _ declared rfl
        obtain rfl := same _ named
        simp only [collectionValue_bare bare, atoms_bag, List.flatMap_append, List.flatMap_cons, atoms_unit,
          List.nil_append]
        exact .refl _
      | emptyUnit declared named =>
        obtain ⟨rfl, bare, same⟩ := parallel.laws _ _ _ declared rfl
        obtain rfl := same _ named
        simp only [collectionValue_bare bare, atoms_bag, List.flatMap_nil, atoms_unit]
        exact .refl _
  | @application rule before after inner _ _ _ _ _ _ _ listed ordinary typed split lengths expected inside _ =>
    rintro rfl same _
    injection same with same
    subst same
    simp only [OneHoleContext.fill]
    rw [atoms_apply (.inr (by simp)), atoms_apply (.inr (by simp))]
    exact .cons (.rel _ _ (.inContext (.apply rule.label before inner after)
      (.application listed ordinary typed split lengths expected inside) compatible law)) .zero
  | lambda _ _ | multiLambda _ _ | collection _ _ _ => exact fun _ same => by cases same
  | substBody _ _ _ | substReplacement _ _ _ =>
    exact fun _ _ object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | @collectionConstructor rule _ kind before after inner rest _ _ _ _ listed shape typed inside more =>
    rintro rfl same object
    injection same with same
    subst same
    simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
    obtain ⟨rfl, object⟩ := object
    have changed := SortedEquationContextStep.inContext (.collection kind before inner after none)
      (.collectionConstructor listed shape typed inside) compatible law
    simp only [OneHoleContext.fill] at changed ⊢
    cases kind with
    | vec | hashSet =>
      simp only [atoms]
      exact .cons (.rel _ _ changed) .zero
    | hashBag =>
      obtain rfl := parallel.only _ listed rfl _ _ shape
      have part := more law rfl rfl
        (isObjectPatternList_iff.mp object _ (List.mem_append_right _ List.mem_cons_self))
      simp only [atoms_bag, List.flatMap_append, List.flatMap_cons]
      exact same_append (.refl _) (same_append part (.refl _))

/-- Equal terms are both object terms, or neither is. -/
theorem object_iff {type : TypeExpr} {first second : Pattern} (equal : EqualAt base language type first second) :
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

/-- **Equal terms have the same atoms**, one to one, each up to the equations. -/
theorem atoms_of_equal (parallel : Parallel language sort unit)
    (between : ∀ equation ∈ language.equations, betweenAtoms language sort unit equation = true)
    {first second : Pattern}
    (equal : EqualAt base language (.base sort) first second) : isObjectPattern first = true →
      Same base language sort ↑(atoms unit first) ↑(atoms unit second) := by
  induction equal with
  | rel _ _ step =>
    cases step with
    | inContext context selected compatible law =>
      exact atoms_of_step parallel between selected compatible law rfl rfl
  | refl _ => exact fun _ => .refl _
  | symm _ _ equal earlier => exact fun object => (earlier ((object_iff equal).mpr object)).symm
  | trans _ _ _ one _ earlier later =>
    exact fun object => (earlier object).trans (later ((object_iff one).mp object))

end Equal

/-! ## A term is the composition of its atoms -/

/-- The parallel composition of these terms. -/
abbrev bag (terms : List Pattern) : Pattern := .collection .hashBag terms none

section Compose

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort unit : String}

/-- The terms are closed terms of the sort. -/
def Typed (language : LanguageDef.Source) (sort : String) (terms : List Pattern) : Prop :=
  ∀ term ∈ terms, HasType language FreeTypeContext.empty [] term (.base sort)

theorem typed_append {first second : List Pattern} :
    Typed language sort (first ++ second) ↔ Typed language sort first ∧ Typed language sort second := by
  simp only [Typed, List.mem_append, or_imp, forall_and]

theorem typed_cons {term : Pattern} {terms : List Pattern} : Typed language sort (term :: terms) ↔
    HasType language FreeTypeContext.empty [] term (.base sort) ∧ Typed language sort terms := by
  simp only [Typed, List.forall_mem_cons]

theorem typed_nil : Typed language sort [] := fun _ inside => absurd inside List.not_mem_nil

/-- A law of a collection, used at the top of a term. -/
theorem law {bound : List TypeExpr} {type : TypeExpr} {first second : Pattern}
    (typed : HasType language FreeTypeContext.empty bound first type)
    (derived : SortedDerivedInstance language bound type first second) :
    SortedEquationContextStep base language bound type first second :=
  .inContext .hole (.here typed) derived.representationCompatible (.inr derived)

namespace Bagged

variable {member : String}

/-- **A bag is a term of its sort exactly when its members are terms of theirs.** -/
theorem bag_typed (bagged : Bagged language sort member) {members : List Pattern} :
    HasType language FreeTypeContext.empty [] (bag members) (.base sort) ↔ Typed language member members := by
  constructor
  · intro typed
    rcases hasType_collection_inversion typed with ⟨_, same, _⟩ | ⟨rule, _, _, listed, shape, same, elements⟩
    · cases same
    · injection same with same
      subst same
      obtain rfl := bagged.only _ listed rfl _ _ shape
      exact elementsHaveType_iff.mp elements
  · intro typed
    obtain ⟨rule, listed, rfl, name, shape⟩ := bagged.own
    exact .collectionConstructor listed shape (elementsHaveType_iff.mpr typed)

/-- An equal member makes an equal bag. -/
theorem in_bag (bagged : Bagged language sort member) {before after : List Pattern} (one : Typed language member before)
    (two : Typed language member after) {first second : Pattern}
    (equal : EqualAt base language (.base member) first second) :
    EqualAt base language (.base sort) (bag (before ++ first :: after)) (bag (before ++ second :: after)) := by
  obtain ⟨rule, listed, rfl, name, shape⟩ := bagged.own
  induction equal with
  | rel _ _ step =>
    have typed := typed_append.mpr ⟨one, typed_cons.mpr ⟨step.source_typed, two⟩⟩
    exact .rel _ _ (SortedEquationContextStep.fill (.collectionConstructor (inner := .hole) listed shape
      (elementsHaveType_iff.mpr typed) (.here step.source_typed)) step)
  | refl _ => exact .refl _
  | symm _ _ _ earlier => exact .symm _ _ earlier
  | trans _ _ _ _ _ earlier later => exact .trans _ _ _ earlier later

/-- The order of the members does not matter. -/
theorem reorder (bagged : Bagged language sort member) {first second : List Pattern}
    (typed : Typed language member first) (same : first.Perm second) :
    EqualAt base language (.base sort) (bag first) (bag second) := by
  obtain ⟨rule, listed, rfl, name, shape⟩ := bagged.own
  have present : TermParam.simple name (.collection .hashBag (.base member)) ∈ rule.params := by
    unfold GrammarRule.bareParams at shape
    split at shape
    · rw [shape]; exact List.mem_singleton_self _
    · cases shape
  exact .rel _ _ (law (bagged.bag_typed.mpr typed) (.bagPerm listed ⟨_, present, _, .here, _, _,
    .collection (elementsHaveType_iff.mpr typed)⟩ same))

/-- **Bags of equal members are equal.** -/
theorem equal_bags (bagged : Bagged language sort member) : ∀ {first second before : List Pattern},
    Typed language member before → Typed language member first → Same base language member ↑first ↑second →
      EqualAt base language (.base sort) (bag (before ++ first)) (bag (before ++ second))
  | [], second, before, _, _, same => by
      have none : second = [] := by simpa using same
      subst none
      exact .refl _
  | atom :: first, second, before, one, two, same => by
      have same : Multiset.Rel (EqualAt base language (.base member)) (atom ::ₘ ↑first) ↑second := same
      obtain ⟨partner, others, equal, rest, parts⟩ := Multiset.rel_cons_left.mp same
      obtain ⟨others, rfl⟩ := Quot.exists_rep others
      have order : second.Perm (partner :: others) := Multiset.coe_eq_coe.mp parts
      have here := typed_cons.mp two
      have there := equal.typed_iff.mp here.1
      have later := equal_bags bagged (before := before ++ [partner])
        (typed_append.mpr ⟨one, typed_cons.mpr ⟨there, typed_nil⟩⟩) here.2 rest
      simp only [List.append_assoc, List.singleton_append] at later
      have typed : Typed language member others := by
        have whole := later.typed_iff.mp (bagged.bag_typed.mpr (typed_append.mpr ⟨one, typed_cons.mpr ⟨there, here.2⟩⟩))
        exact (typed_cons.mp (typed_append.mp (bagged.bag_typed.mp whole)).2).2
      exact .trans _ _ _ (bagged.in_bag one here.2 equal) (.trans _ _ _ later
        (bagged.reorder (typed_append.mpr ⟨one, typed_cons.mpr ⟨there, typed⟩⟩) (order.symm.append_left before)))

end Bagged

namespace Composition

/-- The parallel composition is a bag of terms of its own sort. -/
theorem bagged (composition : Composition language sort unit) : Bagged language sort sort := by
  refine ⟨?_, composition.only⟩
  obtain ⟨rule, algebra, rfl, bare⟩ := composition.own
  obtain ⟨name, shape⟩ := algebra.selfSorted
  exact ⟨rule, algebra.authored, rfl, name, by rw [GrammarRule.bareParams_of_bare _ bare, shape]⟩

/-- **A composition is a term of the sort exactly when its members are.** -/
theorem bag_typed (composition : Composition language sort unit) {members : List Pattern} :
    HasType language FreeTypeContext.empty [] (bag members) (.base sort) ↔ Typed language sort members :=
  composition.bagged.bag_typed

/-- An equal member makes an equal composition. -/
theorem in_bag (composition : Composition language sort unit) {before after : List Pattern}
    (one : Typed language sort before) (two : Typed language sort after) {first second : Pattern}
    (equal : EqualAt base language (.base sort) first second) :
    EqualAt base language (.base sort) (bag (before ++ first :: after)) (bag (before ++ second :: after)) :=
  composition.bagged.in_bag one two equal

/-- The order of the members does not matter. -/
theorem reorder (composition : Composition language sort unit) {first second : List Pattern}
    (typed : Typed language sort first) (same : first.Perm second) :
    EqualAt base language (.base sort) (bag first) (bag second) := composition.bagged.reorder typed same

/-- A member that is a composition is opened. -/
theorem flatten (composition : Composition language sort unit) {before inner after : List Pattern}
    (typed : Typed language sort (before ++ inner ++ after)) :
    EqualAt base language (.base sort) (bag (before ++ bag inner :: after)) (bag (before ++ inner ++ after)) := by
  obtain ⟨rule, algebra, rfl, bare⟩ := composition.own
  have parts := typed_append.mp typed
  have source := composition.bag_typed.mpr (typed_append.mpr ⟨(typed_append.mp parts.1).1, typed_cons.mpr
    ⟨composition.bag_typed.mpr (typed_append.mp parts.1).2, parts.2⟩⟩)
  have derived := SortedDerivedInstance.flatten algebra rfl (elementsHaveType_iff.mpr typed)
  rw [collectionValue_bare bare, collectionValue_bare bare, collectionValue_bare bare] at derived
  exact .rel _ _ (law source derived)

/-- A term is the composition of itself alone. -/
theorem alone (composition : Composition language sort unit) {term : Pattern}
    (typed : HasType language FreeTypeContext.empty [] term (.base sort)) :
    EqualAt base language (.base sort) term (bag [term]) := by
  obtain ⟨rule, algebra, rfl, bare⟩ := composition.own
  have derived := SortedDerivedInstance.singleton algebra rfl typed
  rw [collectionValue_bare bare] at derived
  exact .symm _ _ (.rel _ _ (law (composition.bag_typed.mpr (typed_cons.mpr ⟨typed, typed_nil⟩)) derived))

/-- The unit is a term of the sort. -/
theorem unit_typed (composition : Composition language sort unit) :
    HasType language FreeTypeContext.empty [] (.apply unit []) (.base sort) := by
  obtain ⟨rule, algebra, rfl, _⟩ := composition.own
  exact algebra.unit_hasType rfl []

/-- The unit is the empty composition. -/
theorem empty (composition : Composition language sort unit) :
    EqualAt base language (.base sort) (.apply unit []) (bag []) := by
  obtain ⟨rule, algebra, rfl, bare⟩ := composition.own
  have derived := SortedDerivedInstance.emptyUnit (bound := []) algebra rfl
  rw [collectionValue_bare bare] at derived
  exact .symm _ _ (.rel _ _ (law (composition.bag_typed.mpr typed_nil) derived))

end Composition

/-- What a term is, with regard to its atoms: a composition, the unit, or an atom. -/
theorem atoms_cases (unit : String) (term : Pattern) :
    (∃ members, term = bag members) ∨ term = .apply unit [] ∨ atoms unit term = [term] := by
  cases term with
  | collection kind members rest =>
    cases kind <;> cases rest <;> simp [atoms]
  | apply label arguments =>
    cases arguments with
    | nil => by_cases same : label = unit <;> simp [atoms, same]
    | cons _ _ => simp [atoms]
  | _ => simp [atoms]

/-- **The atoms of a term of the sort are terms of the sort.** -/
theorem atoms_typed (composition : Composition language sort unit) (term : Pattern) :
    HasType language FreeTypeContext.empty [] term (.base sort) ↔ Typed language sort (atoms unit term) := by
  induction term using Pattern.inductionOn with
  | hcollection kind members rest each =>
    rcases atoms_cases unit (.collection kind members rest) with ⟨_, same⟩ | same | alone
    · injection same with one two three
      subst one two three
      rw [atoms_bag, composition.bag_typed]
      simp only [Typed, List.mem_flatMap, forall_exists_index, and_imp]
      exact ⟨fun typed atom member inside found => (each member inside).mp (typed member inside) atom found,
        fun typed member inside => (each member inside).mpr fun atom found => typed atom member inside found⟩
    · cases same
    · rw [alone]; exact ⟨fun typed => typed_cons.mpr ⟨typed, typed_nil⟩, fun typed => (typed_cons.mp typed).1⟩
  | happly label arguments _ =>
    rcases atoms_cases unit (.apply label arguments) with ⟨_, same⟩ | same | alone
    · cases same
    · rw [same, atoms_unit]
      exact iff_of_true composition.unit_typed typed_nil
    · rw [alone]; exact ⟨fun typed => typed_cons.mpr ⟨typed, typed_nil⟩, fun typed => (typed_cons.mp typed).1⟩
  | _ =>
    simp only [atoms]
    exact ⟨fun typed => typed_cons.mpr ⟨typed, typed_nil⟩, fun typed => (typed_cons.mp typed).1⟩

/-- Members are opened one after the other. -/
theorem open_members (composition : Composition language sort unit) : ∀ {members before : List Pattern},
    Typed language sort before → Typed language sort members →
      (∀ member ∈ members, EqualAt base language (.base sort) member (bag (atoms unit member))) →
        EqualAt base language (.base sort) (bag (before ++ members)) (bag (before ++ members.flatMap (atoms unit)))
  | [], _, _, _, _ => .refl _
  | member :: members, before, one, two, each => by
      have parts := typed_cons.mp two
      have here := (atoms_typed composition member).mp parts.1
      have opened := open_members composition (before := before ++ atoms unit member) (typed_append.mpr ⟨one, here⟩)
        parts.2 fun other inside => each other (List.mem_cons_of_mem _ inside)
      rw [List.flatMap_cons, ← List.append_assoc]
      exact .trans _ _ _ (composition.in_bag one parts.2 (each member List.mem_cons_self)) (.trans _ _ _
        (composition.flatten (typed_append.mpr ⟨typed_append.mpr ⟨one, here⟩, parts.2⟩)) opened)

/-- **A term is equal to the composition of its atoms.** -/
theorem equal_atoms (composition : Composition language sort unit) (term : Pattern) :
    HasType language FreeTypeContext.empty [] term (.base sort) →
      EqualAt base language (.base sort) term (bag (atoms unit term)) := by
  induction term using Pattern.inductionOn with
  | hcollection kind members rest each =>
    intro typed
    rcases atoms_cases unit (.collection kind members rest) with ⟨_, same⟩ | same | alone
    · injection same with one two three
      subst one two three
      have inside := composition.bag_typed.mp typed
      rw [atoms_bag]
      exact open_members composition (before := []) typed_nil inside fun member found =>
        each member found (inside member found)
    · cases same
    · rw [alone]; exact composition.alone typed
  | happly label arguments _ =>
    intro typed
    rcases atoms_cases unit (.apply label arguments) with ⟨_, same⟩ | same | alone
    · cases same
    · rw [same, atoms_unit]; exact composition.empty
    · rw [alone]; exact composition.alone typed
  | _ =>
    intro typed
    simp only [atoms]
    exact composition.alone typed

/-- **Compositions of equal atoms are equal.** -/
theorem equal_bags (composition : Composition language sort unit) {first second before : List Pattern}
    (one : Typed language sort before) (two : Typed language sort first)
    (same : Same base language sort ↑first ↑second) :
    EqualAt base language (.base sort) (bag (before ++ first)) (bag (before ++ second)) :=
  composition.bagged.equal_bags one two same

/-- **Two terms of the sort are equal exactly when their atoms are**, one to one. -/
theorem equal_iff (parallel : Parallel language sort unit)
    (between : ∀ equation ∈ language.equations, betweenAtoms language sort unit equation = true)
    {first second : Pattern}
    (one : HasType language FreeTypeContext.empty [] first (.base sort))
    (two : HasType language FreeTypeContext.empty [] second (.base sort)) (object : isObjectPattern first = true) :
    EqualAt base language (.base sort) first second ↔
      Same base language sort ↑(atoms unit first) ↑(atoms unit second) := by
  refine ⟨fun equal => atoms_of_equal parallel between equal object, fun same => ?_⟩
  exact .trans _ _ _ (equal_atoms parallel.toComposition first one) (.trans _ _ _
    (equal_bags parallel.toComposition (before := []) typed_nil
      ((atoms_typed parallel.toComposition first).mp one) same)
    (.symm _ _ (equal_atoms parallel.toComposition second two)))

end Compose

/-! ## The transforms of a definition -/

/-- **A rewrite as a transform of the space**: `{A₁ | ... | Aₖ | ...rest} ~> {C₁ | ... | Cₘ | ...rest}` takes the `Aᵢ`
and makes the `Cⱼ`. The rest is only handed on: its name occurs nowhere else. A rewrite `A ~> C` of one term and a
rewrite `{A₁ | ... | Aₖ} ~> C` of a whole composition make one term. -/
inductive Form (rewrite : RewriteRule) (reaction : ReactionShape) : Prop where
  | beside (rest : String) (kept : reaction.rest = some rest)
      (left : rewrite.left = .collection .hashBag reaction.take (some rest))
      (right : rewrite.right = .collection .hashBag reaction.make (some rest))
      (fresh : ∀ form ∈ reaction.take ++ reaction.make, rest ∉ form.freeFvarNames)
  | one (alone : reaction.rest = none) (left : reaction.take = [rewrite.left]) (right : reaction.make = [rewrite.right])
  | whole (alone : reaction.rest = none) (left : rewrite.left = .collection .hashBag reaction.take none)
      (right : reaction.make = [rewrite.right])

/-- The form begins with a constructor, and this is not the unit. -/
def Headed (unit : String) (form : Pattern) : Prop := ∃ label arguments, form = .apply label arguments ∧ label ≠ unit

/-- **A rewrite reads as this transform**: it has no conditions, and what it takes are atoms. -/
structure Reads (unit : String) (rewrite : RewriteRule) (reaction : ReactionShape) : Prop where
  free : rewrite.premises = []
  form : Form rewrite reaction
  headed : ∀ form ∈ reaction.take, Headed unit form

/-- **The parallel composition of a definition is a space**: every rewrite is the congruence of the composition or one
of the transforms, a transform without a rest comes with the congruence, and the equations are between atoms or at other
sorts. -/
structure OwnSpace (language : LanguageDef.Source) (sort unit : String) (reactions : List ReactionShape) : Prop where
  parallel : Parallel language sort unit
  between : ∀ equation ∈ language.equations, betweenAtoms language sort unit equation = true
  read : ∀ rewrite ∈ language.rewrites, LanguageSteps.Congruence rewrite ∨
    ∃ reaction ∈ reactions, Reads unit rewrite reaction
  listed : ∀ reaction ∈ reactions, ∃ rewrite ∈ language.rewrites, Reads unit rewrite reaction
  framed : ∀ reaction ∈ reactions, reaction.rest = none →
    ∃ rewrite ∈ language.rewrites, LanguageSteps.Congruence rewrite

/-- **A transform fires in a space**: it takes atoms that match its forms and puts in the atoms of what it makes. The
others stay. -/
def Fires (unit : String) (reactions : List ReactionShape) (before after : Multiset Pattern) : Prop :=
  ∃ reaction ∈ reactions, ∃ (taken made : List Pattern) (others : Multiset Pattern),
    LanguageSteps.Takes reaction.take reaction.make taken made ∧ before = ↑taken + others ∧
      after = ↑(made.flatMap (atoms unit)) + others

section Steps

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort unit : String} {reactions : List ReactionShape}

/-- What a transform takes are atoms. -/
theorem taken_atoms {takes makes taken made : List Pattern} (headed : ∀ form ∈ takes, Headed unit form)
    (fits : LanguageSteps.Takes takes makes taken made) : taken.flatMap (atoms unit) = taken := by
  obtain ⟨_, matched, _⟩ := fits
  have each : ∀ term ∈ taken, atoms unit term = [term] := by
    intro term inside
    obtain ⟨form, known, _, here⟩ := LanguageDef.RestMatching.matched_by matched term inside
    obtain ⟨label, arguments, rfl, other⟩ := headed form known
    cases here with
    | apply _ _ => exact atoms_apply (.inl other)
  clear matched
  induction taken with
  | nil => rfl
  | cons term taken earlier =>
    rw [List.flatMap_cons, each term List.mem_cons_self, earlier fun other inside =>
      each other (List.mem_cons_of_mem _ inside)]
    rfl

/-- **Every step of the definition is a firing of a transform on the atoms**, however deep it stands in nested
compositions. -/
theorem fires_of_step (own : OwnSpace language sort unit reactions) : ∀ (fuel : ℕ) {source target : Pattern},
    StepAt base language fuel source target → isObjectPattern source = true →
      Fires unit reactions ↑(atoms unit source) ↑(atoms unit target)
  | 0, _, _, step, _ => by cases step
  | fuel + 1, source, target, step, object => by
      cases step with
      | rule known matched premises result =>
        rcases own.read _ known with congruence | ⟨reaction, inside, reads⟩
        · obtain ⟨members, tail, remainder, element, candidate, rfl, parts, stepped, rfl⟩ :=
            LanguageSteps.congruence_inverts congruence matched premises result
          simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
          obtain ⟨rfl, object⟩ := object
          obtain ⟨reaction, inside, taken, made, others, fits, before, after⟩ := fires_of_step own fuel stepped
            (isObjectPatternList_iff.mp object element (parts.mem_iff.mp List.mem_cons_self))
          refine ⟨reaction, inside, taken, made, others + ↑(remainder.flatMap (atoms unit)), fits, ?_, ?_⟩
          · rw [atoms_bag, ← add_assoc, ← before, Multiset.coe_add, ← List.flatMap_cons]
            exact Multiset.coe_eq_coe.mpr (parts.symm.flatMap_right _)
          · rw [atoms_bag, ← add_assoc, ← after, Multiset.coe_add, ← List.flatMap_cons]
        · cases reads.form with
          | beside rest _ left right fresh =>
            obtain ⟨members, tail, taken, made, others, rfl, parts, fits, rfl⟩ :=
              LanguageSteps.bag_inverts reads.free left right fresh matched premises result
            simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
            obtain ⟨rfl, _⟩ := object
            refine ⟨reaction, inside, taken, made, ↑(others.flatMap (atoms unit)), fits, ?_, ?_⟩
            · rw [atoms_bag, Multiset.coe_add]
              refine Multiset.coe_eq_coe.mpr ((parts.symm.flatMap_right _).trans ?_)
              rw [List.flatMap_append, taken_atoms reads.headed fits]
            · rw [atoms_bag, List.flatMap_append, Multiset.coe_add]
          | one _ left right =>
            have fits := LanguageSteps.one_inverts reads.free matched premises result
            rw [← left, ← right] at fits
            have same := taken_atoms reads.headed fits
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at same
            exact ⟨reaction, inside, [source], [target], 0, fits, by rw [same, add_zero], by simp⟩
          | whole _ left right =>
            obtain ⟨members, tail, rfl, fits⟩ := LanguageSteps.closed_inverts reads.free left matched premises result
            rw [← right] at fits
            simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
            obtain ⟨rfl, _⟩ := object
            exact ⟨reaction, inside, members, [target], 0, fits, by
              rw [atoms_bag, taken_atoms reads.headed fits, add_zero], by simp⟩

/-- **Every firing of a transform is a step of the definition**, up to the laws of the composition. -/
theorem step_of_fires (own : OwnSpace language sort unit reactions) {before after : List Pattern}
    (fires : Fires unit reactions ↑before ↑after) (one : Typed language sort before)
    (two : Typed language sort after) : ∃ source target, EqualAt base language (.base sort) (bag before) source ∧
      Step base language source target ∧ EqualAt base language (.base sort) target (bag after) := by
  obtain ⟨reaction, inside, taken, made, others, fits, first, second⟩ := fires
  obtain ⟨others, rfl⟩ := Quot.exists_rep others
  have first : before.Perm (taken ++ others) := Multiset.coe_eq_coe.mp first
  have second : after.Perm (made.flatMap (atoms unit) ++ others) := Multiset.coe_eq_coe.mp second
  have parallel := own.parallel
  have oneTyped : Typed language sort (taken ++ others) := fun term found => one term (first.mem_iff.mpr found)
  have twoTyped : Typed language sort (made.flatMap (atoms unit) ++ others) := fun term found =>
    two term (second.mem_iff.mpr found)
  have parts := typed_append.mp twoTyped
  have madeTyped : Typed language sort made := fun term found =>
    (atoms_typed parallel.toComposition term).mpr fun atom held =>
      parts.1 atom (List.mem_flatMap.mpr ⟨term, found, held⟩)
  -- What is made can be opened beside the others.
  have ends : ∀ still : List Pattern, still.Perm others →
      EqualAt base language (.base sort) (bag (made ++ still)) (bag after) := by
    intro still order
    have stay : Typed language sort still := fun term found => parts.2 term (order.mem_iff.mp found)
    have turned : (made ++ still).Perm (still ++ made) := List.perm_append_comm
    refine .trans _ _ _ (parallel.reorder (typed_append.mpr ⟨madeTyped, stay⟩) turned) (.trans _ _ _
      (open_members parallel.toComposition stay madeTyped fun term found =>
        equal_atoms parallel.toComposition term (madeTyped term found)) ?_)
    exact parallel.reorder (typed_append.mpr ⟨stay, parts.1⟩)
      ((List.perm_append_comm.trans (order.append_left _)).trans second.symm)
  obtain ⟨rewrite, known, reads⟩ := own.listed reaction inside
  -- A rewrite of one term fires beside the others by the congruence.
  have framed : ∀ whole result : Pattern, reaction.rest = none → made = [result] →
      Step base language whole result →
        EqualAt base language (.base sort) (bag (taken ++ others)) (bag (whole :: others)) →
        ∃ source target, EqualAt base language (.base sort) (bag before) source ∧
          Step base language source target ∧ EqualAt base language (.base sort) target (bag after) := by
    intro whole result alone shape step same
    obtain ⟨congruent, present, congruence⟩ := own.framed reaction inside alone
    refine ⟨_, _, .trans _ _ _ (parallel.reorder one first) same,
      LanguageSteps.congruence_fires present congruence step others, ?_⟩
    have done := ends others (.refl _)
    rwa [shape] at done
  cases reads.form with
  | beside rest _ left right fresh =>
    obtain ⟨still, order, step⟩ :=
      LanguageSteps.bag_fires (base := base) known reads.free left right fresh fits (.refl (taken ++ others))
    exact ⟨_, _, parallel.reorder one first, step, ends still order⟩
  | one alone left right =>
    rw [left, right] at fits
    obtain ⟨source, target, rfl, shape, step⟩ := LanguageSteps.one_fires (base := base) known reads.free fits
    exact framed source target alone shape step (.refl _)
  | whole alone left right =>
    rw [right] at fits
    obtain ⟨target, shape, step⟩ := LanguageSteps.closed_fires (base := base) known reads.free left fits
    exact framed (bag taken) target alone shape step
      (.symm _ _ (parallel.flatten (before := []) (inner := taken) (after := others) oneTyped))

/-- **The parallel composition is the space**: up to the equations, a term of the sort goes to another in one step of
the definition exactly when one firing of a transform takes the atoms of the first to those of the second. Opening a
nested composition and dropping the unit are no steps. -/
theorem step_iff_fires (own : OwnSpace language sort unit reactions) {first second : Pattern}
    (one : HasType language FreeTypeContext.empty [] first (.base sort)) (oneObject : isObjectPattern first = true)
    (two : HasType language FreeTypeContext.empty [] second (.base sort)) (twoObject : isObjectPattern second = true) :
    (theoryAt base language (.base sort)).Step first second ↔
      ∃ before after, Same base language sort ↑(atoms unit first) before ∧ Fires unit reactions before after ∧
        Same base language sort after ↑(atoms unit second) := by
  have parallel := own.parallel
  constructor
  · rintro ⟨source, target, starts, ⟨fuel, step⟩, ends⟩
    exact ⟨_, _, atoms_of_equal parallel own.between starts oneObject,
      fires_of_step own fuel step ((object_iff starts).mp oneObject),
      atoms_of_equal parallel own.between ends ((object_iff ends).mpr twoObject)⟩
  · rintro ⟨before, after, starts, fires, ends⟩
    obtain ⟨before, rfl⟩ := Quot.exists_rep before
    obtain ⟨after, rfl⟩ := Quot.exists_rep after
    have open_ := (atoms_typed parallel.toComposition first).mp one
    have begins := equal_bags parallel.toComposition (before := []) typed_nil open_ starts
    have finish := equal_bags parallel.toComposition (before := []) typed_nil
      ((atoms_typed parallel.toComposition second).mp two) ends.symm
    obtain ⟨source, target, here, step, there⟩ := step_of_fires (base := base) own fires
      (parallel.bag_typed.mp (begins.typed_iff.mp (parallel.bag_typed.mpr open_)))
      (parallel.bag_typed.mp (finish.typed_iff.mp
        (parallel.bag_typed.mpr ((atoms_typed parallel.toComposition second).mp two))))
    exact ⟨source, target, .trans _ _ _ (equal_atoms parallel.toComposition first one) (.trans _ _ _ begins here), step,
      .trans _ _ _ there (.trans _ _ _ (.symm _ _ finish) (.symm _ _ (equal_atoms parallel.toComposition second two)))⟩

end Steps

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
