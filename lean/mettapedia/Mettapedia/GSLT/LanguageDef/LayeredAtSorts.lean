module

public import Mettapedia.GSLT.LanguageDef.LayerCheck
public import Mettapedia.GSLT.LanguageDef.SortedStepInclusion

/-!
# A purse in a language whose equations have sorts

In a module the variables of an equation have sorts, and an equation is used only at its own sort
(`SortedEquationInstance`). So an equation of the language below says nothing of purses, whatever its form is. Here this
is made precise.

* **Pairs are equal only part by part** (`PairNew.equal_parts`, `equal_pairs`), if no equation is about the sort of
  pairs (`outside`). Nothing is asked of the form of the equations: they may have conditions, rests of collections,
  variables that move across binders, and variables that occur on one side only.
* **The definition with a purse is the language with a layer** (`modulo_iff_at_sorts`, `modulo_fires`), if besides no
  equation asks for a step: a term beside a purse has the steps of the layer, neither more nor fewer. The purses may
  have equations of their own, as numbers do; then what is taken off is taken up to these.
* **If no equation is about the sorts of purses, equal purses are the same** (`EqualAt.same`), and what is taken off is
  exactly what is due (`modulo_iff_exact`).

`acceptsAtSorts` computes the first of these conditions, `keepsPurses` the second. A language in which each term equals
`a` is accepted, and its purses stay what they are (`Controls.empty_purse_waits`); read without sorts the same equation
makes all purses equal (`Controls.equal_purses`).

The steps are the plain ones of the definition; only its equations are read at their sorts. An equation that asks for a
step is left out, because in the definition with a purse only terms beside purses have steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.LayeredDefinition

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule orientedRule_typeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.RewriteFirings

/-! ## Terms that are equal at a sort -/

section Equal

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {type : TypeExpr} {first second : Pattern}

/-- **Equal as terms of one type**, by equations each of which is used at its own sort. -/
def EqualAt (base : BasePremiseEvaluator) (language : LanguageDef.Source) (type : TypeExpr) : Pattern → Pattern → Prop :=
  Relation.EqvGen (SortedEquationContextStep base language [] type)

theorem target_typed {bound : List TypeExpr} (step : SortedEquationContextStep base language bound type first second) :
    HasType language FreeTypeContext.empty bound second type := by
  cases step with
  | inContext _ selected compatible generator =>
    exact selected.replace compatible (sortedEquationGenerator_target_typed generator selected.focus_typed)

/-- Equal terms have the type or neither has it. -/
theorem EqualAt.typed_iff (equal : EqualAt base language type first second) :
    HasType language FreeTypeContext.empty [] first type ↔ HasType language FreeTypeContext.empty [] second type := by
  induction equal with
  | rel _ _ step => exact iff_of_true step.source_typed (target_typed step)
  | refl _ => exact Iff.rfl
  | symm _ _ _ earlier => exact earlier.symm
  | trans _ _ _ _ _ one two => exact one.trans two

end Equal

/-! ## Sorts that no equation is about -/

/-- The pattern begins with a word of another sort than these, or with no word; it is no substitution. -/
def beginsOutside (sorts : List String) (language : LanguageDef.Source) : Pattern → Bool
  | .apply label _ => language.terms.all fun rule => rule.label != label || !sorts.contains rule.category
  | .subst _ _ => false
  | _ => true

/-- **The equation is not about these sorts**: none of its variables has one of them, and neither side begins with a
word of one of them. Nothing is asked of its form: it may have conditions, rests of collections, and variables that move
across binders. -/
def outside (sorts : List String) (language : LanguageDef.Source) (equation : Equation) : Bool :=
  equation.typeContext.all (fun entry => sorts.all fun sort => entry.2 != .base sort) &&
    beginsOutside sorts language equation.left && beginsOutside sorts language equation.right

/-- No constructor of one of these sorts is written as a bare collection. -/
def constructed (sorts : List String) (language : LanguageDef.Source) : Bool :=
  language.terms.all fun rule => !sorts.contains rule.category || match rule.bareParams with
    | [.simple _ (.collection _ _)] => false
    | _ => true

section Outside

variable {sorts : List String} {language : LanguageDef.Source} {type : TypeExpr} {bound : List TypeExpr} {sort : String}

/-- An equation that is not about a sort has no instance at it. -/
theorem side_outside (plain : constructed sorts language = true) {equation : Equation}
    (apart : outside sorts language equation = true) (inside : sort ∈ sorts) {orientation : Orientation}
    {scope : BinderScope}
    (typed : ScopedHasType language (captureContext scope (instanceContext (orientedRule equation orientation))) []
      (orientedRule equation orientation).left type) : type ≠ .base sort := by
  simp only [outside, Bool.and_eq_true] at apart
  have free : beginsOutside sorts language (orientedRule equation orientation).left = true := by
    cases orientation
    · exact apart.1.2
    · exact apart.2
  generalize (orientedRule equation orientation).left = side at typed free
  cases typed with
  | bvar looked => simp at looked
  | fvar looked =>
    have declared := instanceContext_sound (captureContext_eq_some looked).2
    rw [orientedRule_typeContext] at declared
    have entry := List.all_eq_true.mp apart.1.1 _ (mem_of_ofList_eq_some declared)
    simpa using List.all_eq_true.mp entry sort inside
  | constructor member _ _ =>
    rintro ⟨⟩
    have found := List.all_eq_true.mp free _ member
    simp [inside] at found
  | lambda _ | multiLambda _ | collection _ _ => simp
  | subst _ _ => simp [beginsOutside] at free
  | collectionConstructor member shape _ _ =>
    rintro ⟨⟩
    have found := List.all_eq_true.mp plain _ member
    rw [shape] at found
    simp [inside] at found

theorem no_instance (plain : constructed sorts language = true) {base : BasePremiseEvaluator}
    (apart : ∀ equation ∈ language.equations, outside sorts language equation = true) (inside : sort ∈ sorts)
    {first second : Pattern} (law : SortedEquationInstance base language bound type first second) :
    type ≠ .base sort := by
  obtain ⟨_, law⟩ := law
  cases law with
  | oriented listed _ _ _ _ typed _ _ _ => exact side_outside plain (apart _ listed) inside typed.left
  | declared listed _ _ _ _ _ typed _ _ _ => exact side_outside plain (apart _ listed) inside typed.left

end Outside

/-! ## Pairs are new -/

/-- **Terms beside purses are new**: the word for pairs takes a term of the sort `sort` and a purse, no other word makes
something of the sort of pairs, and no equation is about this sort. -/
structure PairNew (w : Purse) (sort : String) (language : LanguageDef.Source) : Prop where
  pair : ∀ rule ∈ language.terms, rule.label = w.pair → TypeExpr.base rule.category = w.pairSort ∧
    ∃ first second, rule.params = [.simple first (.base sort), .simple second w.purseSort]
  only : ∀ rule ∈ language.terms, TypeExpr.base rule.category = w.pairSort → rule.label = w.pair
  equations : ∃ name, w.pairSort = .base name ∧ ∀ equation ∈ language.equations, outside [name] language equation = true

/-- The same as a computation. -/
def pairNew (w : Purse) (sort : String) (language : LanguageDef.Source) : Bool :=
  (language.terms.all fun rule => if rule.label = w.pair then TypeExpr.base rule.category == w.pairSort &&
      match rule.params with
      | [.simple _ first, .simple _ second] => first == .base sort && second == w.purseSort
      | _ => false
    else TypeExpr.base rule.category != w.pairSort) &&
  match w.pairSort with
  | .base name => language.equations.all (outside [name] language)
  | _ => false

theorem pairNew_sound {w : Purse} {sort : String} {language : LanguageDef.Source} (checked : pairNew w sort language = true) :
    PairNew w sort language := by
  simp only [pairNew, Bool.and_eq_true] at checked
  obtain ⟨words, equations⟩ := checked
  refine ⟨fun rule listed label => ?_, fun rule listed category => ?_, ?_⟩
  · have found := List.all_eq_true.mp words rule listed
    simp only [label, ite_true, Bool.and_eq_true, beq_iff_eq] at found
    refine ⟨found.1, ?_⟩
    have fields := found.2
    split at fields
    · rename_i first firstSort second secondSort shape
      simp only [Bool.and_eq_true, beq_iff_eq] at fields
      exact ⟨first, second, by rw [shape, fields.1, fields.2]⟩
    · cases fields
  · have found := List.all_eq_true.mp words rule listed
    by_contra other
    simp [other, category] at found
  · split at equations
    · exact ⟨_, ‹_›, fun equation listed => List.all_eq_true.mp equations equation listed⟩
    · cases equations

section Pairs

variable {base : BasePremiseEvaluator} {w : Purse} {sort : String} {language : LanguageDef.Source} {type : TypeExpr}
  {bound : List TypeExpr}

theorem PairNew.type_of_pair (new : PairNew w sort language) {free : FreeTypeContext} {term purse : Pattern}
    (typed : HasType language free bound (w.beside term purse) type) : type = w.pairSort := by
  generalize shape : w.beside term purse = whole at typed
  cases typed <;> simp only [Purse.beside, Pattern.apply.injEq, reduceCtorEq] at shape
  exact (new.pair _ ‹_› shape.1.symm).1

/-- An operation with a collection for its only part does not make pairs. -/
theorem PairNew.category_ne (new : PairNew w sort language) {rule : GrammarRule} (listed : rule ∈ language.terms)
    {parameter : TermParam} (one : rule.params = [parameter]) : TypeExpr.base rule.category ≠ w.pairSort := by
  intro same
  obtain ⟨_, _, _, two⟩ := new.pair rule listed (new.only rule listed same)
  rw [one] at two
  simp at two

theorem PairNew.constructed (new : PairNew w sort language) {name : String} (named : w.pairSort = .base name) :
    constructed [name] language = true := by
  refine List.all_eq_true.mpr fun rule listed => ?_
  by_cases category : rule.category = name
  · obtain ⟨_, first, second, params⟩ := new.pair rule listed (new.only rule listed (by rw [category, named]))
    cases representation : rule.collectionRepresentation <;>
      simp [GrammarRule.bareParams, params, representation, category]
  · simp [category]

/-- **No equation and no law of a collection is about pairs**: neither what it is used on nor what it makes is one. -/
theorem PairNew.no_generator (new : PairNew w sort language) {first second term purse : Pattern}
    (law : SortedEquationGenerator base language bound type first second) :
    first ≠ w.beside term purse ∧ second ≠ w.beside term purse := by
  rcases law with authored | derived
  · have apart : type ≠ w.pairSort := by
      obtain ⟨name, named, outside⟩ := new.equations
      rw [named]
      exact no_instance (new.constructed named) outside (List.mem_singleton_self _) authored
    constructor
    · rintro rfl
      exact apart (new.type_of_pair authored.source_object.1)
    · rintro rfl
      exact apart (new.type_of_pair (sortedEquationInstance_produces authored).1)
  · have value : ∀ {rule : GrammarRule} {kind : CollType} {elements : List Pattern},
        collectionValue rule kind elements ≠ w.beside term purse := by
      intro rule kind elements
      unfold collectionValue
      split <;> simp [Purse.beside]
    cases derived with
    | bagPerm _ _ _ | setPerm _ _ _ | setDedup _ _ => simp [Purse.beside]
    | flatten _ _ _ | unitElim _ _ _ => exact ⟨value, value⟩
    | singleton declared _ typed =>
      refine ⟨value, ?_⟩
      rintro rfl
      obtain ⟨_, shape⟩ := declared.selfSorted
      exact new.category_ne declared.authored shape (new.type_of_pair typed)
    | emptyUnit _ _ => exact ⟨value, by simp [Purse.beside]⟩

/-- A step in one part of a pair. -/
def PartStep (base : BasePremiseEvaluator) (w : Purse) (sort : String) (language : LanguageDef.Source)
    (term purse next rest : Pattern) : Prop :=
  (SortedEquationContextStep base language [] (.base sort) term next ∧ purse = rest) ∨
    (term = next ∧ SortedEquationContextStep base language [] w.purseSort purse rest)

/-- **An equation is used on a pair in one of its two parts.** -/
theorem PairNew.step_of_pair (new : PairNew w sort language) {first second : Pattern}
    (step : SortedEquationContextStep base language [] type first second) {term purse : Pattern} :
    (first = w.beside term purse → ∃ next rest, second = w.beside next rest ∧
      PartStep base w sort language term purse next rest) ∧
    (second = w.beside term purse → ∃ next rest, first = w.beside next rest ∧
      PartStep base w sort language next rest term purse) := by
  cases step with
  | @inContext context redex contractum holeBound holeType selected compatible law =>
    have parts : ∀ {before after : List Pattern} {inner : OneHoleContext} {label : String} {found : Pattern},
        TypedAt language FreeTypeContext.empty redex (.apply label before inner after) [] type holeBound holeType →
          Pattern.apply label (before ++ found :: after) = w.beside term purse → label = w.pair ∧
            ((before = [] ∧ after = [purse] ∧ found = term ∧
              TypedAt language FreeTypeContext.empty redex inner [] (.base sort) holeBound holeType) ∨
              (before = [term] ∧ after = [] ∧ found = purse ∧
                TypedAt language FreeTypeContext.empty redex inner [] w.purseSort holeBound holeType)) := by
      intro before after inner label found selected same
      simp only [Purse.beside, Pattern.apply.injEq] at same
      obtain ⟨name, row⟩ := same
      refine ⟨name, ?_⟩
      cases selected with
      | application listed _ _ split lengths expected inside =>
        obtain ⟨_, one, two, params⟩ := new.pair _ listed name
        rw [params] at split
        match before, row with
        | [], row =>
          simp only [List.nil_append, List.cons.injEq] at row
          obtain rfl := List.length_eq_zero_iff.mp lengths
          simp only [List.nil_append, List.cons.injEq] at split
          obtain ⟨rfl, _⟩ := split
          simp only [parameterType?, Option.some.injEq] at expected
          subst expected
          exact .inl ⟨rfl, row.2, row.1, inside⟩
        | [other], row =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at row
          obtain ⟨rfl, rfl, rfl⟩ := row
          obtain ⟨parameter, rfl⟩ := List.length_eq_one_iff.mp lengths
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at split
          obtain ⟨_, rfl, _⟩ := split
          simp only [parameterType?, Option.some.injEq] at expected
          subst expected
          exact .inr ⟨rfl, rfl, rfl, inside⟩
        | _ :: _ :: _, row => simp at row
    constructor
    · intro same
      cases context with
      | hole => exact absurd same (new.no_generator law).1
      | apply label before inner after =>
        obtain ⟨rfl, ⟨rfl, rfl, rfl, inside⟩ | ⟨rfl, rfl, rfl, inside⟩⟩ := parts selected same
        · exact ⟨inner.fill contractum, purse, rfl, .inl ⟨.inContext inner inside compatible law, rfl⟩⟩
        · exact ⟨term, inner.fill contractum, rfl, .inr ⟨rfl, .inContext inner inside compatible law⟩⟩
      | _ => simp [OneHoleContext.fill, Purse.beside] at same
    · intro same
      cases context with
      | hole => exact absurd same (new.no_generator law).2
      | apply label before inner after =>
        obtain ⟨rfl, ⟨rfl, rfl, rfl, inside⟩ | ⟨rfl, rfl, rfl, inside⟩⟩ := parts selected same
        · exact ⟨inner.fill redex, purse, rfl, .inl ⟨.inContext inner inside compatible law, rfl⟩⟩
        · exact ⟨term, inner.fill redex, rfl, .inr ⟨rfl, .inContext inner inside compatible law⟩⟩
      | _ => simp [OneHoleContext.fill, Purse.beside] at same

/-- **Pairs are equal only part by part**, whatever the equations are. -/
theorem PairNew.equal_parts (new : PairNew w sort language) {first second : Pattern}
    (equal : SortedEquationEquiv base language first second) {term purse : Pattern} :
    (first = w.beside term purse → ∃ next rest, second = w.beside next rest ∧
      EqualAt base language (.base sort) term next ∧ EqualAt base language w.purseSort purse rest) ∧
    (second = w.beside term purse → ∃ next rest, first = w.beside next rest ∧
      EqualAt base language (.base sort) next term ∧ EqualAt base language w.purseSort rest purse) := by
  have both : ∀ {term purse next rest : Pattern}, PartStep base w sort language term purse next rest →
      EqualAt base language (.base sort) term next ∧ EqualAt base language w.purseSort purse rest := by
    rintro term purse next rest (⟨step, rfl⟩ | ⟨rfl, step⟩)
    · exact ⟨.rel _ _ step, .refl _⟩
    · exact ⟨.refl _, .rel _ _ step⟩
  induction equal generalizing term purse with
  | rel _ _ step =>
    obtain ⟨_, step⟩ := step
    constructor
    · intro same
      obtain ⟨next, rest, shape, part⟩ := (new.step_of_pair step).1 same
      exact ⟨next, rest, shape, both part⟩
    · intro same
      obtain ⟨next, rest, shape, part⟩ := (new.step_of_pair step).2 same
      exact ⟨next, rest, shape, both part⟩
  | refl _ =>
    exact ⟨fun same => ⟨term, purse, same, .refl _, .refl _⟩, fun same => ⟨term, purse, same, .refl _, .refl _⟩⟩
  | symm _ _ _ earlier =>
    constructor
    · intro same
      obtain ⟨next, rest, shape, one, two⟩ := earlier.2 same
      exact ⟨next, rest, shape, .symm _ _ one, .symm _ _ two⟩
    · intro same
      obtain ⟨next, rest, shape, one, two⟩ := earlier.1 same
      exact ⟨next, rest, shape, .symm _ _ one, .symm _ _ two⟩
  | trans _ _ _ _ _ earlier later =>
    constructor
    · intro same
      obtain ⟨_, _, shape, one, two⟩ := earlier.1 same
      obtain ⟨next, rest, shape, three, four⟩ := later.1 shape
      exact ⟨next, rest, shape, .trans _ _ _ one three, .trans _ _ _ two four⟩
    · intro same
      obtain ⟨_, _, shape, one, two⟩ := later.2 same
      obtain ⟨next, rest, shape, three, four⟩ := earlier.2 shape
      exact ⟨next, rest, shape, .trans _ _ _ three one, .trans _ _ _ four two⟩

/-- The declaration of the pair. -/
theorem pairs_rule (paired : pairs w sort = true) : ∃ rule ∈ w.terms, rule.label = w.pair ∧
    TypeExpr.base rule.category = w.pairSort ∧
      ∃ first second, rule.params = [.simple first (.base sort), .simple second w.purseSort] := by
  obtain ⟨rule, listed, found⟩ := List.any_eq_true.mp paired
  simp only [Bool.and_eq_true, beq_iff_eq] at found
  obtain ⟨⟨label, category⟩, fields⟩ := found
  refine ⟨rule, listed, label, category, ?_⟩
  split at fields
  · rename_i first firstSort second secondSort shape
    simp only [Bool.and_eq_true, beq_iff_eq] at fields
    exact ⟨first, second, by rw [shape, fields.1, fields.2]⟩
  · cases fields

/-- Pairs of equal parts are equal. -/
theorem equal_pairs (paired : pairs w sort = true) (words : ∀ rule ∈ w.terms, rule ∈ language.terms)
    {term next purse rest : Pattern} (one : HasType language FreeTypeContext.empty [] term (.base sort))
    (other : HasType language FreeTypeContext.empty [] purse w.purseSort)
    (terms : EqualAt base language (.base sort) term next) (purses : EqualAt base language w.purseSort purse rest) :
    EqualAt base language w.pairSort (w.beside term purse) (w.beside next rest) := by
  obtain ⟨rule, listed, label, category, first, second, params⟩ := pairs_rule paired
  have ordinary : ¬ UsesBareCollection rule := by
    rintro ⟨_, _, _, bare⟩
    simp only [GrammarRule.bareParams, params] at bare
    split at bare <;> cases bare
  have both : ∀ {found held : Pattern}, HasType language FreeTypeContext.empty [] found (.base sort) →
      HasType language FreeTypeContext.empty [] held w.purseSort →
        ArgumentsHaveTypes language FreeTypeContext.empty [] [found, held] rule.params := fun found held => by
    rw [params]
    exact .cons trivial rfl found (.cons trivial rfl held .nil)
  have left : ∀ {found here held : Pattern}, HasType language FreeTypeContext.empty [] held w.purseSort →
      EqualAt base language (.base sort) found here →
        EqualAt base language w.pairSort (w.beside found held) (w.beside here held) := by
    intro found here held typed equal
    induction equal with
    | rel _ _ step =>
      have selected : TypedAt language FreeTypeContext.empty _ (.apply rule.label [] .hole [held]) []
          (.base rule.category) [] (.base sort) :=
        .application (words rule listed) ordinary (both step.source_typed typed) (beforeParams := [])
          (parameter := .simple first (.base sort)) params rfl rfl (.here step.source_typed)
      have moved := SortedEquationContextStep.fill selected step
      rw [label, category] at moved
      exact .rel _ _ moved
    | refl _ => exact .refl _
    | symm _ _ _ earlier => exact .symm _ _ earlier
    | trans _ _ _ _ _ one two => exact .trans _ _ _ one two
  have right : ∀ {found held here : Pattern}, HasType language FreeTypeContext.empty [] found (.base sort) →
      EqualAt base language w.purseSort held here →
        EqualAt base language w.pairSort (w.beside found held) (w.beside found here) := by
    intro found held here typed equal
    induction equal with
    | rel _ _ step =>
      have selected : TypedAt language FreeTypeContext.empty _ (.apply rule.label [found] .hole []) []
          (.base rule.category) [] w.purseSort :=
        .application (words rule listed) ordinary (both typed step.source_typed)
          (beforeParams := [.simple first (.base sort)]) (parameter := .simple second w.purseSort) params rfl rfl
          (.here step.source_typed)
      have moved := SortedEquationContextStep.fill selected step
      rw [label, category] at moved
      exact .rel _ _ moved
    | refl _ => exact .refl _
    | symm _ _ _ earlier => exact .symm _ _ earlier
    | trans _ _ _ _ _ one two => exact .trans _ _ _ one two
  exact .trans _ _ _ (left other terms) (right (terms.typed_iff.mp one) purses)

end Pairs

/-! ## Purses that are equal only to themselves -/

/-- What stands at one of these sorts is built from their words, and these are applied to terms of these sorts only. -/
def closed (sorts : List String) (language : LanguageDef.Source) : Bool :=
  language.terms.all fun rule => !sorts.contains rule.category || rule.params.all fun
    | .simple _ (.base sort) => sorts.contains sort
    | _ => false

section Closed

variable {base : BasePremiseEvaluator} {sorts : List String} {language : LanguageDef.Source} {sort : String}

theorem closed_parameter (shut : closed sorts language = true) {rule : GrammarRule} (listed : rule ∈ language.terms)
    (inside : rule.category ∈ sorts) {parameter : TermParam} (present : parameter ∈ rule.params) :
    ∃ name inner, parameter = .simple name (.base inner) ∧ inner ∈ sorts := by
  have found := List.all_eq_true.mp shut rule listed
  simp only [List.contains_iff_mem.mpr inside, Bool.not_true, Bool.false_or] at found
  have good := List.all_eq_true.mp found parameter present
  split at good
  · exact ⟨_, _, rfl, by simpa using good⟩
  · cases good

theorem closed_not_bare (shut : closed sorts language = true) {rule : GrammarRule} (listed : rule ∈ language.terms)
    (inside : rule.category ∈ sorts) {name : String} {kind : CollType} {elementType : TypeExpr} :
    rule.params ≠ [.simple name (.collection kind elementType)] := by
  intro shape
  obtain ⟨_, _, same, _⟩ := closed_parameter shut listed inside
    (parameter := .simple name (.collection kind elementType)) (by rw [shape]; exact List.mem_singleton_self _)
  cases same

theorem constructed_of_closed (shut : closed sorts language = true) : constructed sorts language = true := by
  refine List.all_eq_true.mpr fun rule listed => ?_
  by_cases inside : rule.category ∈ sorts
  · simp only [List.contains_iff_mem.mpr inside, Bool.not_true, Bool.false_or]
    split
    · rename_i shape
      unfold GrammarRule.bareParams at shape
      split at shape
      · exact absurd shape (closed_not_bare shut listed inside)
      · cases shape
    · rfl
  · simp [inside]

/-- The parts of a term of such a sort have such a sort. -/
theorem part_closed (shut : closed sorts language = true) {free : FreeTypeContext} {focus : Pattern}
    {context : OneHoleContext} {bound found : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language free focus context bound type found result) :
    ∀ sort ∈ sorts, type = .base sort → isObjectPattern (context.fill focus) = true →
      ∃ inner ∈ sorts, result = .base inner := by
  induction selected with
  | here _ => exact fun sort inside same _ => ⟨sort, inside, same⟩
  | @application rule before after inner _ _ _ _ _ _ parameter listed _ _ split _ expected _ more =>
    rintro sort inside ⟨⟩ object
    obtain ⟨_, other, rfl, there⟩ := closed_parameter shut listed inside
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    simp only [parameterType?, Option.some.injEq] at expected
    refine more other there expected.symm ?_
    simp only [OneHoleContext.fill, isObjectPattern, BagNormalForm.isObjectPatternList_iff] at object
    exact object _ (List.mem_append_right _ List.mem_cons_self)
  | lambda _ _ | multiLambda _ _ | collection _ _ _ => exact fun _ _ same => by cases same
  | substBody _ _ _ | substReplacement _ _ _ =>
    exact fun _ _ _ object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | collectionConstructor listed shape _ _ _ =>
    rintro sort inside ⟨⟩ _
    unfold GrammarRule.bareParams at shape
    split at shape
    · exact absurd shape (closed_not_bare shut listed inside)
    · cases shape

/-- No equation and no law of a collection is used on a term of such a sort. -/
theorem no_step_closed (shut : closed sorts language = true)
    (apart : ∀ equation ∈ language.equations, outside sorts language equation = true) (inside : sort ∈ sorts)
    {first second : Pattern} (object : isObjectPattern first = true) :
    ¬ SortedEquationContextStep base language [] (.base sort) first second := by
  intro step
  cases step with
  | inContext context selected _ law =>
    obtain ⟨inner, there, rfl⟩ := part_closed shut selected sort inside rfl object
    rcases law with authored | derived
    · exact no_instance (constructed_of_closed shut) apart there authored rfl
    · have bare : ∀ {bound : List TypeExpr} {kind : CollType} {elements : List Pattern} {rest : Option String},
          ¬ HasType language FreeTypeContext.empty bound (.collection kind elements rest) (.base inner) := by
        intro bound kind elements rest typed
        cases typed with
        | collectionConstructor listed shape _ =>
          unfold GrammarRule.bareParams at shape
          split at shape
          · exact closed_not_bare shut listed there shape
          · cases shape
      have own : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
          AlgebraRule language rule kind algebra → rule.category ∈ sorts → False := fun declared inside => by
        obtain ⟨_, shape⟩ := declared.selfSorted
        exact closed_not_bare shut declared.authored inside shape
      have typed := selected.focus_typed
      cases derived with
      | bagPerm _ _ _ | setPerm _ _ _ | setDedup _ _ => exact bare typed
      | flatten declared _ _ | singleton declared _ _ | unitElim declared _ _ | emptyUnit declared _ =>
        exact own declared there

/-- **A purse is equal only to itself**, when no equation is about its sorts. -/
theorem EqualAt.same (shut : closed sorts language = true)
    (apart : ∀ equation ∈ language.equations, outside sorts language equation = true) (inside : sort ∈ sorts)
    {first second : Pattern} (equal : EqualAt base language (.base sort) first second) :
    (isObjectPattern first = true ∨ isObjectPattern second = true) → first = second := by
  induction equal with
  | rel first second step =>
    have profile : isObjectPattern first = true ↔ isObjectPattern second = true := by
      cases step with
      | inContext context _ _ law =>
        have hole := (sortedEquationGenerator_profile law).1
        exact ⟨fun object => BagNormalForm.isObjectPattern_fill_replace context object hole.mp,
          fun object => BagNormalForm.isObjectPattern_fill_replace context object hole.mpr⟩
    exact fun object => absurd step (no_step_closed shut apart inside (object.elim id profile.mpr))
  | refl _ => exact fun _ => rfl
  | symm _ _ _ earlier => exact fun object => (earlier object.symm).symm
  | trans _ _ _ _ _ one two =>
    rintro (object | object)
    · obtain rfl := one (.inl object)
      exact two (.inl object)
    · obtain rfl := two (.inr object)
      exact one (.inr object)

end Closed

/-! ## The equations do not depend on the rewrites -/

/-- No equation asks for a step. -/
def Resting (language : LanguageDef.Source) : Prop :=
  ∀ equation ∈ language.equations, ∀ condition ∈ equation.premises, still condition = true

section Mono

variable {relations : RelationEnv} {small large : LanguageDef.Source}

theorem premise_same {condition : Premise} : ∀ {fuel : ℕ} {bindings result : Bindings}, still condition = true →
    PremiseAt (engineBasePremises relations) small fuel bindings condition result →
      PremiseAt (engineBasePremises relations) large fuel bindings condition result := by
  induction condition with
  | freshness _ => intro _ _ _ _ holds; cases holds with | freshness found => exact .freshness found
  | relationQuery _ _ => intro _ _ _ _ holds; cases holds with | relationQuery found => exact .relationQuery found
  | congruence _ _ | scopedStep _ => intro _ _ _ quiet; cases quiet
  | forAll _ parameter body inner =>
    intro fuel bindings result quiet holds
    cases holds with
    | forAll found each =>
      refine .forAll found ?_
      rename_i elements
      clear found
      induction elements with
      | nil => exact .nil
      | cons _ _ more => cases each with | cons one later => exact .cons (inner quiet one) (more later)

theorem premises_same : ∀ {conditions : List Premise} {fuel : ℕ} {bindings result : Bindings},
    (∀ condition ∈ conditions, still condition = true) →
      PremisesAt (engineBasePremises relations) small fuel bindings conditions result →
        PremisesAt (engineBasePremises relations) large fuel bindings conditions result
  | [], _, _, _, _, holds => by cases holds; exact .nil _
  | _ :: _, _, _, _, quiet, holds => by
      cases holds with
      | cons one later =>
        exact .cons (premise_same (quiet _ List.mem_cons_self) one)
          (premises_same (fun condition inside => quiet condition (List.mem_cons_of_mem _ inside)) later)

theorem declared_of_terms_subset (terms : small.terms ⊆ large.terms) {rule : RewriteRule} {spec : RuleBindingSpec}
    {path : List ℕ} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : DeclaredSchemaTyping.DeclaredHasType small rule spec path bound pattern type) :
    DeclaredSchemaTyping.DeclaredHasType large rule spec path bound pattern type := by
  apply DeclaredSchemaTyping.DeclaredHasType.rec
    (motive_1 := fun path bound pattern type _ =>
      DeclaredSchemaTyping.DeclaredHasType large rule spec path bound pattern type)
    (motive_2 := fun path bound index patterns parameters _ =>
      DeclaredSchemaTyping.DeclaredArgumentsHaveTypes large rule spec path bound index patterns parameters)
    (motive_3 := fun path bound index patterns type _ =>
      DeclaredSchemaTyping.DeclaredElementsHaveType large rule spec path bound index patterns type)
    (t := typed)
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.bvar; assumption
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.fvar <;> assumption
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.constructor (terms ‹_›) <;> assumption
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.lambda; assumption
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.multiLambda; assumption
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.collection <;> assumption
  · intros; apply DeclaredSchemaTyping.DeclaredHasType.collectionConstructor (terms ‹_›) <;> assumption
  · intros; exact .nil
  · intros; apply DeclaredSchemaTyping.DeclaredArgumentsHaveTypes.cons <;> assumption
  · intros; exact .nil
  · intros; apply DeclaredSchemaTyping.DeclaredElementsHaveType.cons <;> assumption

theorem instance_mono (terms : small.terms ⊆ large.terms) (equations : small.equations ⊆ large.equations)
    (resting : Resting small) {bound : List TypeExpr} {type : TypeExpr} {first second : Pattern}
    (law : SortedEquationInstance (engineBasePremises relations) small bound type first second) :
    SortedEquationInstance (engineBasePremises relations) large bound type first second := by
  obtain ⟨fuel, law⟩ := law
  refine ⟨fuel, ?_⟩
  cases law with
  | oriented listed raw source matched premises typed sorted spliced applied =>
    refine .oriented (equations listed) raw (openSorted_of_terms_subset terms source) matched
      (premises_same (resting _ listed) premises) (ruleTyping_of_terms_subset terms typed)
      (fun name type inside => openSorted_of_terms_subset terms (sorted name type inside)) spliced ?_
    rw [← applied, Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic,
      Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic]
  | declared listed raw premises declared source matched typed sorted spliced reduct =>
    exact .declared (equations listed) raw premises declared (openSorted_of_terms_subset terms source) matched
      ⟨scoped_of_terms_subset terms typed.left, declared_of_terms_subset terms typed.right, typed.canonical,
        typed.bound, typed.binding, typed.occurrences⟩
      (fun name type inside => openSorted_of_terms_subset terms (sorted name type inside)) spliced reduct

theorem law_mono (terms : small.terms ⊆ large.terms) {bound : List TypeExpr} {type : TypeExpr} {first second : Pattern}
    (law : SortedDerivedInstance small bound type first second) :
    SortedDerivedInstance large bound type first second := by
  cases law with
  | bagPerm listed typed same => exact .bagPerm (terms listed) (typed.of_terms_subset terms) same
  | setPerm listed typed same => exact .setPerm (terms listed) (typed.of_terms_subset terms) same
  | setDedup listed typed => exact .setDedup (terms listed) (typed.of_terms_subset terms)
  | flatten declared on typed =>
    exact .flatten (RestrictionBlocks.algebraRule_mono terms declared) on (typed.of_terms_subset terms)
  | singleton declared on typed =>
    exact .singleton (RestrictionBlocks.algebraRule_mono terms declared) on (typed.of_terms_subset terms)
  | unitElim declared named typed =>
    exact .unitElim (RestrictionBlocks.algebraRule_mono terms declared) named (typed.of_terms_subset terms)
  | emptyUnit declared named => exact .emptyUnit (RestrictionBlocks.algebraRule_mono terms declared) named

theorem typedAt_mono (terms : small.terms ⊆ large.terms) {free : FreeTypeContext} {focus : Pattern}
    {context : OneHoleContext} {bound found : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt small free focus context bound type found result) :
    TypedAt large free focus context bound type found result := by
  induction selected with
  | here typed => exact .here (typed.of_terms_subset terms)
  | application listed ordinary typed split lengths expected _ inner =>
    exact .application (terms listed) ordinary (typed.of_terms_subset terms) split lengths expected inner
  | lambda _ inner => exact .lambda inner
  | multiLambda _ inner => exact .multiLambda inner
  | substBody typed _ inner => exact .substBody (typed.of_terms_subset terms) inner
  | substReplacement typed _ inner => exact .substReplacement (typed.of_terms_subset terms) inner
  | collection typed _ inner => exact .collection (typed.of_terms_subset terms) inner
  | collectionConstructor listed shape typed _ inner =>
    exact .collectionConstructor (terms listed) shape (typed.of_terms_subset terms) inner

/-- **What is equal at a sort stays equal in a larger language**, when no equation asks for a step. -/
theorem EqualAt.mono (terms : small.terms ⊆ large.terms) (equations : small.equations ⊆ large.equations)
    (resting : Resting small) {type : TypeExpr} {first second : Pattern}
    (equal : EqualAt (engineBasePremises relations) small type first second) :
    EqualAt (engineBasePremises relations) large type first second :=
  Relation.EqvGen.mono (fun _ _ step => by
    cases step with
    | inContext context selected compatible law =>
      exact .inContext context (typedAt_mono terms selected) compatible
        (law.imp (instance_mono terms equations resting) (law_mono terms))) _ _ equal

end Mono

/-! ## The layer -/

section Layer

variable (base : BasePremiseEvaluator) (language : LanguageDef.Source) (type : TypeExpr)

/-- **A language at one of its types**: its steps, up to equations each of which is used at its own sort. -/
def theoryAt : GSLT where
  Term := Pattern
  equations := ⟨EqualAt base language type, ⟨.refl, .symm _ _, .trans _ _ _⟩⟩
  rewrites := fun first second => ∃ source target, EqualAt base language type first source ∧
    Step base language source target ∧ EqualAt base language type target second
  rewrites_resp_left := by
    rintro first other second same ⟨source, target, starts, step, ends⟩
    exact ⟨second, ⟨source, target, .trans _ _ _ (.symm _ _ same) starts, step, ends⟩, .refl _⟩
  rewrites_resp_right := by
    rintro first second other ⟨source, target, starts, step, ends⟩ same
    exact ⟨source, target, starts, step, .trans _ _ _ ends same⟩

/-- The occurrences of its steps: the rewrite that fires, and all that has fired with it. -/
def firingsAt : Core.InteractionEvent.InteractionPresentation (theoryAt base language type) where
  Site := {rewrite : RewriteRule // rewrite ∈ language.rewrites}
  Event site first second := {firing : Firing // firing.rewrite = site.1 ∧
    ∃ (depth : ℕ) (source target : Pattern), EqualAt base language type first source ∧
      StepFires base language depth source target firing ∧ EqualAt base language type target second}
  sound := by
    rintro site first second ⟨firing, _, depth, source, target, starts, fires, ends⟩
    exact ⟨source, target, starts, ⟨depth, fires.holds⟩, ends⟩

variable {type} (w : Purse) (toll : RewriteRule → Toll) (sort : String)

/-- What has fired takes from what is at hand and puts back, where purses that are equal at their sort are the same. -/
def SpendsAt (firing : Firing) (before after : Pattern) : Prop :=
  ∃ first last, EqualAt base (withWords w language) w.purseSort before first ∧ Pays base w toll firing first last ∧
    EqualAt base (withWords w language) w.purseSort last after

/-- **The purse as a layer** over the terms of one sort. -/
def purseLayerAt : Causality.ResourceLayers.Layer (firingsAt base (withWords w language) (.base sort)) Pattern where
  uses := fun e before after => SpendsAt base language w toll e.1 before after

end Layer

section Theorem

variable {relations : RelationEnv} {w : Purse} {toll : RewriteRule → Toll} {language : LanguageDef.Source} {sort : String}

/-- **A step of the definition with a purse, up to the equations, is one between pairs of equal parts.** -/
theorem modulo_parts (fit : FitsAll w toll language) (new : PairNew w sort (withWords w language))
    (paired : pairs w sort = true) (resting : Resting language) {term next before after : Pattern}
    (typed : HasType (withWords w language) FreeTypeContext.empty [] term (.base sort))
    (typed' : HasType (withWords w language) FreeTypeContext.empty [] next (.base sort))
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target first last : Pattern) (depth : ℕ),
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) term source ∧
        EqualAt (engineBasePremises relations) (withWords w language) w.purseSort before first ∧
        StepAt (engineBasePremises relations) (layered w toll language) depth (w.beside source first)
          (w.beside target last) ∧
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) target next ∧
        EqualAt (engineBasePremises relations) (withWords w language) w.purseSort last after := by
  have new' : PairNew w sort (layered w toll language) := ⟨new.pair, new.only, new.equations⟩
  have down : ∀ {type : TypeExpr} {first second : Pattern},
      EqualAt (engineBasePremises relations) (layered w toll language) type first second →
        EqualAt (engineBasePremises relations) (withWords w language) type first second :=
    EqualAt.mono (small := layered w toll language) (large := withWords w language) (fun _ listed => listed)
      (fun _ listed => listed) resting
  have up : ∀ {first second : Pattern},
      EqualAt (engineBasePremises relations) (withWords w language) w.pairSort first second →
        SortedEquationEquiv (engineBasePremises relations) (layered w toll language) first second := fun equal =>
    Relation.EqvGen.mono (fun _ _ step => ⟨_, step⟩) _ _
      (EqualAt.mono (small := withWords w language) (large := layered w toll language) (fun _ listed => listed)
        (fun _ listed => listed) resting equal)
  have words : ∀ rule ∈ w.terms, rule ∈ (withWords w language).terms := fun _ listed =>
    List.mem_append_right _ listed
  constructor
  · rintro ⟨redex, contractum, starts, ⟨depth, step⟩, ends⟩
    obtain ⟨found, purse, rfl, one, two⟩ := (new'.equal_parts starts).1 rfl
    obtain ⟨result, rest, _, rfl, _, _⟩ := (step_layered_iff (local_engine relations) fit).mp step
    obtain ⟨_, _, same, three, four⟩ := (new'.equal_parts ends).1 rfl
    obtain ⟨rfl, rfl⟩ := beside_injective same
    exact ⟨found, result, purse, rest, depth, down one, down two, step, down three, down four⟩
  · rintro ⟨source, target, first, last, depth, starts, one, step, ends, two⟩
    exact ⟨_, _, up (equal_pairs paired words typed held starts one), ⟨depth, step⟩,
      up (equal_pairs paired words (ends.typed_iff.mpr typed') (two.typed_iff.mpr held') ends two)⟩

/-- **The definition with a purse is the language with a layer, whatever the equations are**, when each is used at its
own sort: a term beside a purse has the steps of the layer, neither more nor fewer. The equations may have conditions
that are no steps, rests of collections, and variables that move across binders. -/
theorem modulo_iff_at_sorts (fit : FitsAll w toll language) (new : PairNew w sort (withWords w language))
    (paired : pairs w sort = true) (resting : Resting language) {term next before after : Pattern}
    (typed : HasType (withWords w language) FreeTypeContext.empty [] term (.base sort))
    (typed' : HasType (withWords w language) FreeTypeContext.empty [] next (.base sort))
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      (purseLayerAt (engineBasePremises relations) language w toll sort).language.Step
        (term, before) (next, after) := by
  rw [modulo_parts fit new paired resting typed typed' held held']
  constructor
  · rintro ⟨source, target, first, last, depth, starts, one, step, ends, two⟩
    obtain ⟨_, _, firing, same, fires, pays⟩ :=
      (step_iff (local_engine relations) (language := withWords w language) fit rfl).mp step
    obtain ⟨rfl, rfl⟩ := beside_injective same
    cases fires with
    | rewrite listed matched conditions built =>
      exact ⟨term, next, ⟨_, listed⟩, ⟨_, rfl, _, source, target, starts, .rewrite listed matched conditions built,
        ends⟩, .refl _, .refl _, first, last, one, pays, two⟩
  · rintro ⟨_, _, _, ⟨firing, _, depth, source, target, starts, fires, ends⟩, one, other, first, last, two, pays, three⟩
    exact ⟨source, target, first, last, depth, .trans _ _ _ one starts, two,
      (step_iff (local_engine relations) (language := withWords w language) fit rfl).mpr
        ⟨_, _, firing, rfl, fires, pays⟩, .trans _ _ _ ends other, three⟩

/-- The same with what fires in the language itself. -/
theorem modulo_fires (fit : FitsAll w toll language) (new : PairNew w sort (withWords w language))
    (paired : pairs w sort = true) (resting : Resting language) {term next before after : Pattern}
    (typed : HasType (withWords w language) FreeTypeContext.empty [] term (.base sort))
    (typed' : HasType (withWords w language) FreeTypeContext.empty [] next (.base sort))
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing),
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) term source ∧
        StepFires (engineBasePremises relations) language depth source target firing ∧
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) target next ∧
        SpendsAt (engineBasePremises relations) language w toll firing before after := by
  rw [modulo_parts fit new paired resting typed typed' held held']
  constructor
  · rintro ⟨source, target, first, last, depth, starts, one, step, ends, two⟩
    obtain ⟨_, _, firing, same, fires, pays⟩ := (step_layered_iff (local_engine relations) fit).mp step
    obtain ⟨rfl, rfl⟩ := beside_injective same
    exact ⟨source, target, depth, firing, starts, fires, ends, first, last, one, pays, two⟩
  · rintro ⟨source, target, depth, firing, starts, fires, ends, first, last, one, pays, two⟩
    exact ⟨source, target, first, last, depth, starts, one,
      (step_layered_iff (local_engine relations) fit).mpr ⟨_, _, firing, rfl, fires, pays⟩, ends, two⟩

/-- **What is spent, if no equation is about the sorts of a purse**: equal purses are the same, and this very purse
pays. -/
theorem spends_iff_pays {sorts : List String} {own : String} (shut : closed sorts (withWords w language) = true)
    (apart : ∀ equation ∈ language.equations, outside sorts (withWords w language) equation = true)
    (named : w.purseSort = .base own) (inside : own ∈ sorts) {before after : Pattern}
    (object : isObjectPattern before = true) (object' : isObjectPattern after = true) {firing : Firing} :
    SpendsAt (engineBasePremises relations) language w toll firing before after ↔
      Pays (engineBasePremises relations) w toll firing before after := by
  constructor
  · rintro ⟨first, last, one, pays, two⟩
    rw [named] at one two
    obtain rfl := EqualAt.same shut apart inside one (.inl object)
    obtain rfl := EqualAt.same shut apart inside two (.inr object')
    exact pays
  · exact fun pays => ⟨before, after, .refl _, pays, .refl _⟩

/-- **If besides no equation is about the sorts of a purse, what is taken off is exactly what is due.** A term beside a
purse goes on exactly when the term does so, up to the equations at their sorts, and what has fired takes from this
purse and puts back. -/
theorem modulo_iff_exact (fit : FitsAll w toll language) (new : PairNew w sort (withWords w language))
    (paired : pairs w sort = true) (resting : Resting language) {sorts : List String} {own : String}
    (shut : closed sorts (withWords w language) = true)
    (apart : ∀ equation ∈ language.equations, outside sorts (withWords w language) equation = true)
    (named : w.purseSort = .base own) (inside : own ∈ sorts) {term next before after : Pattern}
    (typed : HasType (withWords w language) FreeTypeContext.empty [] term (.base sort))
    (typed' : HasType (withWords w language) FreeTypeContext.empty [] next (.base sort))
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort)
    (object : isObjectPattern before = true) (object' : isObjectPattern after = true) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing),
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) term source ∧
        StepFires (engineBasePremises relations) language depth source target firing ∧
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) target next ∧
        Pays (engineBasePremises relations) w toll firing before after := by
  rw [modulo_fires fit new paired resting typed typed' held held']
  simp only [spends_iff_pays shut apart named inside object object']

end Theorem

/-! ## The check -/

/-- **May a purse be laid over a language whose equations have sorts?** The language steps at one sort, this sort stands
beside a purse in the declaration of the pair, the purse can be written into each rewrite, the pair is new, and no
equation asks for a step. -/
def acceptsAtSorts (w : Purse) (toll : RewriteRule → Toll) (sort : String) (language : LanguageDef.Source) : Bool :=
  stepsAt sort language && pairs w sort && language.rewrites.all (fun rewrite => fits w (toll rewrite) rewrite) &&
    pairNew w sort (withWords w language) &&
    language.equations.all fun equation => equation.premises.all still

/-- **Does each purse stay what it is?** The purse stands at one of these sorts, what stands at them is built from their
words only, and no equation is about them. -/
def keepsPurses (sorts : List String) (w : Purse) (language : LanguageDef.Source) : Bool :=
  (match w.purseSort with
    | .base own => sorts.contains own
    | _ => false) &&
  closed sorts (withWords w language) && language.equations.all (outside sorts (withWords w language))

section Check

variable {relations : RelationEnv} {w : Purse} {toll : RewriteRule → Toll} {language : LanguageDef.Source} {sort : String}
  {term next before after : Pattern}

theorem acceptsAtSorts_parts (checked : acceptsAtSorts w toll sort language = true) :
    pairs w sort = true ∧ FitsAll w toll language ∧ PairNew w sort (withWords w language) ∧ Resting language := by
  simp only [acceptsAtSorts, Bool.and_eq_true] at checked
  exact ⟨checked.1.1.1.2, fitsAll_of_check checked.1.1.2, pairNew_sound checked.1.2,
    fun equation listed condition here =>
      List.all_eq_true.mp (List.all_eq_true.mp checked.2 equation listed) condition here⟩

/-- **Whenever the check says yes, the definition with a purse is the language with a layer**, with each equation used
at its own sort, whatever the relations answer. -/
theorem modulo_iff_of_acceptsAtSorts (checked : acceptsAtSorts w toll sort language = true)
    (typed : HasType (withWords w language) FreeTypeContext.empty [] term (.base sort))
    (typed' : HasType (withWords w language) FreeTypeContext.empty [] next (.base sort))
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      (purseLayerAt (engineBasePremises relations) language w toll sort).language.Step (term, before) (next, after) :=
  have ⟨paired, fit, new, resting⟩ := acceptsAtSorts_parts checked
  modulo_iff_at_sorts fit new paired resting typed typed' held held'

/-- If each purse stays what it is, what has fired takes from this very purse and puts back. -/
theorem pays_iff_of_acceptsAtSorts (checked : acceptsAtSorts w toll sort language = true) {sorts : List String}
    (kept : keepsPurses sorts w language = true)
    (typed : HasType (withWords w language) FreeTypeContext.empty [] term (.base sort))
    (typed' : HasType (withWords w language) FreeTypeContext.empty [] next (.base sort))
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort)
    (object : isObjectPattern before = true) (object' : isObjectPattern after = true) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing),
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) term source ∧
        StepFires (engineBasePremises relations) language depth source target firing ∧
        EqualAt (engineBasePremises relations) (withWords w language) (.base sort) target next ∧
        Pays (engineBasePremises relations) w toll firing before after := by
  obtain ⟨paired, fit, new, resting⟩ := acceptsAtSorts_parts checked
  simp only [keepsPurses, Bool.and_eq_true] at kept
  obtain ⟨⟨here, shut⟩, apart⟩ := kept
  split at here
  · exact modulo_iff_exact fit new paired resting shut (List.all_eq_true.mp apart) ‹_› (by simpa using here)
      typed typed' held held' object object'
  · cases here

end Check

/-! ## Examples -/

namespace Controls

theorem typed_of_check {language : LanguageDef.Source} {pattern : Pattern} {type : TypeExpr}
    (checked : checkHasType language FreeTypeContext.empty [] pattern type = true) :
    HasType language FreeTypeContext.empty [] pattern type := checkHasType_sound checked

/-- **Each term equals `a`, and the purses stay what they are**: at its sort the equation says nothing of them. The
check that reads equations without sorts refuses this language, and rightly (`equal_purses`). -/
theorem allEqual_accepted : acceptsAtSorts gas costs "T" allEqual = true ∧
    keepsPurses ["Gas", "Token"] gas allEqual = true ∧ accepts gas costs "T" allEqual = false := by decide +kernel

/-- Terms side by side, and a name that is bound, as in process calculi. -/
def binding : LanguageDef.Source := { wrapping with
  types := ["T", "Name"]
  terms := wrapping.terms ++ [
    { label := "par", category := "T", params := [.simple "ps" (.collection .hashBag (.base "T"))],
      syntaxPattern := [.terminal "{", .nonTerminal "ps", .terminal "}"] },
    { label := "new", category := "T", params := [.abstractionNamed (some "x") "p" (.arrow (.base "Name") (.base "T"))],
      syntaxPattern := [.terminal "new", .nonTerminal "p"] },
    { label := "send", category := "T", params := [.simple "x" (.base "Name")],
      syntaxPattern := [.terminal "send", .nonTerminal "x"] }]
  equations := [
    { name := "extrusion", typeContext := [("p", .base "T"), ("rest", .collection .hashBag (.base "T"))],
      premises := [],
      left := .collection .hashBag [.apply "new" [.lambda none (.fvar "p")]] (some "rest"),
      right := .apply "new" [.lambda none (.collection .hashBag [.fvar "p"] (some "rest"))] },
    { name := "alias", typeContext := [("x", .base "Name"), ("y", .base "Name")],
      premises := [.relationQuery "same" [.fvar "x", .fvar "y"]], left := .apply "send" [.fvar "x"],
      right := .apply "send" [.fvar "y"] }] }

/-- **An equation may move a rest across a binder, and it may have a condition**; the check that reads equations without
sorts refuses the condition. -/
theorem binding_accepted : acceptsAtSorts gas costs "T" binding = true ∧
    keepsPurses ["Gas", "Token"] gas binding = true ∧ accepts gas costs "T" binding = false := by decide +kernel

/-- `one.r = r` for each purse `r`. -/
def free : Equation where
  name := "free"
  typeContext := [("r", .base "Gas")]
  premises := []
  left := .apply "coin" [.apply "one" [], .fvar "r"]
  right := .fvar "r"

/-- `x = <a | none>` for each term `x` beside a purse. -/
def onePair : Equation where
  name := "one-pair"
  typeContext := [("x", .base "Paid")]
  premises := []
  left := .fvar "x"
  right := paid a (coins 0)

/-- **Equations about purses and pairs are seen**: with `free` each purse is as good as an empty one, so purses do not
stay what they are; an equation about pairs is refused. -/
theorem about_purses_seen : keepsPurses ["Gas", "Token"] gas { binding with equations := [free] } = false ∧
    acceptsAtSorts gas costs "T" { binding with equations := [onePair] } = false := by decide +kernel

/-- Each firing of this language costs a coin. -/
theorem costs_something {language : LanguageDef.Source} (rewrites : language.rewrites = wrapping.rewrites) : ∀ {depth : ℕ}
    {source target : Pattern} {firing : Firing}, StepFires base language depth source target firing →
      bill price firing ≠ []
  | _, _, _, _, .rewrite listed _ conditions _ => by
      rw [rewrites] at listed
      simp only [wrapping, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · simp [bill, price, RewriteFirings.Controls.go]
      · cases conditions with
        | cons first later =>
          cases first with
          | congruence step _ _ =>
            simp only [bill, bills, List.cons_append, ne_eq, List.append_eq_nil_iff, not_and]
            intro _ none
            exact absurd none (costs_something rewrites step)

/-- **With an empty purse nothing goes on**, although each term equals `a`. -/
theorem empty_purse_waits {next after : Pattern}
    (typed : HasType (withWords gas allEqual) FreeTypeContext.empty [] next (.base "T"))
    (held : HasType (withWords gas allEqual) FreeTypeContext.empty [] after gas.purseSort)
    (object : isObjectPattern after = true) :
    ¬ (gsltModuloSortedEquations base (priced allEqual)).Step (paid a (coins 0)) (paid next after) := by
  intro step
  obtain ⟨_, _, _, firing, _, fires, _, pays⟩ :=
    (pays_iff_of_acceptsAtSorts allEqual_accepted.1 allEqual_accepted.2.1 (typed_of_check (by decide +kernel)) typed
      (typed_of_check (by decide +kernel)) held (by decide +kernel) object).mp step
  have due := pays_price_iff.mp pays
  cases bought : bill price firing with
  | nil => exact costs_something (language := allEqual) rfl fires bought
  | cons _ _ =>
    rw [bought] at due
    simp [coins, fuel, stack] at due

end Controls

end Mettapedia.GSLT.LanguageDef.LayeredDefinition
