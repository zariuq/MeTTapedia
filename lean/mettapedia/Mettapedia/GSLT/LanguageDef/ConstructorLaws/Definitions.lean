module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.EveryEntry
public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Depth

/-!
# When a finished search has shown that there is no step

A definition has the laws `laws` if each of its equations says that one constructor cancels another, and if its
collections are of one kind, with the declared laws (`HasLaws`). Then equal terms have one canonical form
(`canonical_of_equal`), although a term can be equal to infinitely many others: `N = @(*N) = @(*(@(*N))) = …`.

So a question is answered by first using the laws, always in the direction that makes the term smaller, and then trying
the rewrites. `Laws.steps` is the finite list of what they make.

* **All steps of a term** are in the list (`step_listed`). If it is empty, the term has no step (`no_step`), and a step
  between two terms is refused if the canonical form of its end is not in the list.
* **All paths** go along these lists from canonical form to canonical form (`path_listed`).

`Laws.check` decides whether a definition is of this form. If it has other equations, the terms that are equal to a
given one can be finitely many, up to the laws. Then the same holds for the lists of all of them (`class_listed`). They
can also be infinitely many. Then a search that has tried finitely many has shown nothing, see `Controls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.PatternTreeSize (nodes)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open EquationSemantics
open WellSorted
open SortedRewriting
open LayeredDefinition (Local asked)
open CollectionParts (EqualIn StepIn)

/-! ## The laws of a definition -/

/-- The two sides are `outer(inner(X))` and `X`. -/
def cancelledSides : Pattern → Pattern → String × String → Bool
  | .apply outer [.apply inner [.fvar name]], .fvar other, pair => outer = pair.1 && inner = pair.2 && other = name
  | _, _, _ => false

/-- **The equation says that one constructor cancels another**, `outer(inner(X)) = X`, written in this or in the other
order, and without conditions. -/
def cancelled (equation : Equation) (pair : String × String) : Bool :=
  equation.premises.isEmpty && readsRaw equation &&
    (cancelledSides equation.left equation.right pair || cancelledSides equation.right equation.left pair)

/-- **The definition has these laws**: each of its equations says that one constructor cancels another, and its
collections are of this kind, with the declared laws. -/
structure HasLaws (language : LanguageDef.Source) (laws : Laws) : Prop where
  equations : ∀ equation ∈ language.equations, ∃ pair ∈ laws.cancels, cancelled equation pair = true
  collections : ∀ rule ∈ language.terms, ∀ parameter ∈ rule.params, ∀ kind,
    parameter.typeExpr.mentionsCollection kind = true → kind = laws.kind ∨ kind = .vec
  algebra : ∀ rule ∈ language.terms, ∀ algebra, rule.algebra? = some algebra →
    rule.collectionRepresentation = .bare ∧ (∀ unit, algebra.unit = some unit → laws.unit = some unit) ∧
      ∀ name kind type, rule.params = [.simple name (.collection kind type)] → kind = laws.kind

section Equal

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

theorem Use.fill {first second : Pattern} (use : Use laws first second) : ∀ context : OneHoleContext,
    Use laws (context.fill first) (context.fill second)
  | .hole => use
  | .apply label before inner after => .argument label before after (use.fill inner)
  | .lambda binder inner => .lambda binder (use.fill inner)
  | .multiLambda arity binders inner => .multiLambda arity binders (use.fill inner)
  | .substBody inner other => .body other (use.fill inner)
  | .substReplacement other inner => .replacement other (use.fill inner)
  | .collection kind before inner after rest => .member kind rest before after (use.fill inner)

/-- An instance of an equation that cancels is a use of the law, in one direction or the other. -/
theorem law_of_instance (has : HasLaws language laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (law : SortedEquationInstance base language bound type first second) :
    Law laws first second ∨ Law laws second first := by
  -- The two directions, for a match of either side.
  have down : ∀ {outer inner name : String} {found : Bindings} {source target : Pattern},
      (outer, inner) ∈ laws.cancels → found ∈ matchPattern (.apply outer [.apply inner [.fvar name]]) source →
        applyBindingsScoped (.apply outer [.apply inner [.fvar name]]) found 0 (.fvar name) = target →
          Law laws source target := by
    intro outer inner name found source target known matched made
    cases matchPattern_sound matched with
    | apply one _ =>
      cases one with
      | cons here rest merged =>
        cases rest
        cases here with
        | apply two _ =>
          cases two with
          | cons here rest merged' =>
            cases rest
            cases here
            obtain rfl := Option.some.inj ((RestMatching.merge_nil _).symm.trans merged')
            obtain rfl := Option.some.inj ((RestMatching.merge_nil _).symm.trans merged)
            rw [← made, applyBindingsScoped_fvar_zero]
            simp only [applyBindings, List.find?_cons, beq_self_eq_true]
            exact .cancel known
  have up : ∀ {outer inner name : String} {found : Bindings} {source target : Pattern},
      (outer, inner) ∈ laws.cancels → found ∈ matchPattern (.fvar name) source →
        applyBindingsScoped (.fvar name) found 0 (.apply outer [.apply inner [.fvar name]]) = target →
          Law laws target source := by
    intro outer inner name found source target known matched made
    cases matchPattern_sound matched
    rw [← made]
    simp only [applyBindingsScoped_apply, List.map_cons, List.map_nil, applyBindingsScoped_fvar_zero, applyBindings,
      List.find?_cons, beq_self_eq_true]
    exact .cancel known
  have sides : ∀ {one two : Pattern} {pair : String × String}, cancelledSides one two pair = true →
      ∃ name, one = .apply pair.1 [.apply pair.2 [.fvar name]] ∧ two = .fvar name := by
    intro one two pair read
    unfold cancelledSides at read
    split at read
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at read
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := read
      exact ⟨_, rfl, rfl⟩
    · cases read
  obtain ⟨_, law⟩ := law
  cases law with
  | @oriented equation orientation _ initial final _ _ listed _ _ matched premises _ _ _ made =>
    obtain ⟨pair, known, read⟩ := has.equations equation listed
    simp only [cancelled, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at read
    obtain ⟨⟨free, _⟩, read⟩ := read
    rw [free] at premises
    cases premises
    rw [applyBindingsForRule_eq_syntactic, applyRuleBindings] at made
    rcases read with read | read
    · obtain ⟨name, left, right⟩ := sides read
      cases orientation with
      | forward => simp only [orientedRule, left, right] at matched made; exact .inl (down known matched made)
      | reverse => simp only [orientedRule, left, right] at matched made; exact .inr (up known matched made)
    · obtain ⟨name, right, left⟩ := sides read
      cases orientation with
      | forward => simp only [orientedRule, left, right] at matched made; exact .inr (up known matched made)
      | reverse => simp only [orientedRule, left, right] at matched made; exact .inl (down known matched made)
  | declared listed raw _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, read⟩ := has.equations _ listed
    simp only [cancelled, Bool.and_eq_true] at read
    rw [read.1.2] at raw
    cases raw

/-- A declared law of a collection is a use of a law. -/
theorem law_of_derived (has : HasLaws language laws) {bound : List TypeExpr} {type : TypeExpr} {first second : Pattern}
    (derived : SortedDerivedInstance language bound type first second) : Law laws first second := by
  have own : ∀ {rule : GrammarRule} {kind : CollType} {elements : List Pattern}, kind ≠ .vec →
      rule ∈ language.terms → CollectionTypedAt language rule kind elements → kind = laws.kind := by
    intro rule kind elements unordered listed typed
    obtain ⟨parameter, member, mentions⟩ := typed.mentions
    exact (has.collections rule listed parameter member kind mentions).resolve_right unordered
  have declared : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
      AlgebraRule language rule kind algebra → kind = laws.kind ∧ rule.collectionRepresentation = .bare ∧
        ∀ unit, algebra.unit = some unit → laws.unit = some unit := by
    intro rule kind algebra declared
    obtain ⟨bare, unit, kinds⟩ := has.algebra rule declared.authored algebra declared.declared
    obtain ⟨name, shape⟩ := declared.selfSorted
    exact ⟨kinds _ _ _ shape, bare, unit⟩
  cases derived with
  | bagPerm listed typed same =>
    have kind := own (by decide) listed typed
    rw [kind]
    exact .order (by rw [← kind]; decide) same
  | setPerm listed typed same =>
    have kind := own (by decide) listed typed
    rw [kind]
    exact .order (by rw [← kind]; decide) same
  | setDedup listed typed =>
    have kind := own (by decide) listed typed
    rw [kind]
    exact .twice kind.symm _ _
  | flatten rule _ _ =>
    obtain ⟨rfl, bare, _⟩ := declared rule
    rw [collectionValue_bare bare, collectionValue_bare bare, collectionValue_bare bare]
    exact .opens _ _ _
  | singleton rule _ _ =>
    obtain ⟨rfl, bare, _⟩ := declared rule
    rw [collectionValue_bare bare]
    exact .single _
  | unitElim rule named _ =>
    obtain ⟨rfl, bare, unit⟩ := declared rule
    rw [collectionValue_bare bare, collectionValue_bare bare]
    exact .unit (unit _ named) _ _
  | emptyUnit rule named =>
    obtain ⟨rfl, bare, unit⟩ := declared rule
    rw [collectionValue_bare bare]
    exact .empty (unit _ named)

/-- **Equal terms have one canonical form**, below binders and at every sort. -/
theorem canonical_of_equal (has : HasLaws language laws) (apart : laws.Apart) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (equal : EqualIn base language bound type first second) :
    laws.canonical first = laws.canonical second := by
  induction equal with
  | rel _ _ step =>
    cases step with
    | inContext context _ _ law =>
      rcases law with authored | derived
      · rcases law_of_instance has authored with law | law
        · exact ((Use.here law).fill context).canonical_eq apart
        · exact (((Use.here law).fill context).canonical_eq apart).symm
      · exact ((Use.here (law_of_derived has derived)).fill context).canonical_eq apart
  | refl _ => rfl
  | symm _ _ _ earlier => exact earlier.symm
  | trans _ _ _ _ _ one two => exact one.trans two

end Equal

/-! ## The steps of a term -/

/-- **The steps of a term, as a finite list**: it is put in its canonical form, and then the rewrites are tried. The
list has the canonical forms of what they make. -/
def Laws.steps (laws : Laws) (base : BasePremiseEvaluator) (language : LanguageDef.Source) (term : Pattern) : List Pattern :=
  laws.nexts base language (nodes (laws.canonical term)) (laws.canonical term)

/-- **A definition whose steps can be listed.** Its equations are the laws of its constructors, and the conditions of
its rewrites ask for steps of what stands inside their left sides. -/
structure Searchable (base : BasePremiseEvaluator) (language : LanguageDef.Source) (laws : Laws) : Prop
    extends Readable base language laws where
  has : HasLaws language laws
  descends : ∀ rewrite ∈ language.rewrites, laws.frame rewrite = false → laws.descends rewrite = true

section Listed

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

/-- **The list has exactly the steps up to the laws.** -/
theorem listed_iff (search : Searchable base language laws) {first second : Pattern} :
    laws.canonical second ∈ laws.steps base language first ↔
      ∃ depth, StepUpTo base language laws depth first second := by
  constructor
  · intro found
    obtain ⟨_, depth, step⟩ := step_of_nexts search.toReadable _ (settled_canonical first) found
    exact ⟨depth, step.congr (canonical_canonical _) (canonical_canonical _)⟩
  · rintro ⟨depth, step⟩
    exact nexts_bound search.toReadable search.descends depth (settled_canonical _) le_rfl
      (nexts_of_step search.toReadable step)

/-- **Every step of the definition is in the list**, up to its equations and below any binders. -/
theorem step_listed (search : Searchable base language laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (step : StepIn base language bound type first second) :
    laws.canonical second ∈ laws.steps base language first := by
  obtain ⟨source, target, start, ⟨depth, step⟩, done⟩ := step
  exact (listed_iff search).mpr ⟨depth, (stepUpTo_of_stepAt search.toReadable step).congr
    (canonical_of_equal search.has search.apart start).symm (canonical_of_equal search.has search.apart done)⟩

/-- **If the list is empty, the term has no step.** -/
theorem no_step (search : Searchable base language laws) {term : Pattern}
    (none : laws.steps base language term = []) {bound : List TypeExpr} {type : TypeExpr} (next : Pattern) :
    ¬ StepIn base language bound type term next := fun step =>
  List.not_mem_nil (none ▸ step_listed search step)

/-- **A path of the definition is a path along the lists**, from canonical form to canonical form. -/
theorem path_listed (search : Searchable base language laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (path : Relation.ReflTransGen (fun one two =>
      StepIn base language bound type one two ∨ EqualIn base language bound type one two) first second) :
    Relation.ReflTransGen (fun one two => two ∈ laws.steps base language one) (laws.canonical first)
      (laws.canonical second) := by
  induction path with
  | refl => exact .refl
  | tail _ last earlier =>
    rcases last with step | equal
    · refine earlier.tail ?_
      have found := step_listed search step
      unfold Laws.steps at found ⊢
      rwa [canonical_canonical]
    · rwa [canonical_of_equal search.has search.apart equal] at earlier

end Listed

/-! ## Other equations -/

/-- **Finitely many equal terms.** Let the terms of a list contain the given term up to the laws, and let each use of an
equation or a law on such a term lead to such a term again. Then every step of the term is in the list of one of them.
The definition can have any equations. -/
theorem class_listed {relations : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv} {language : LanguageDef.Source} {laws : Laws}
    (readable : Readable (engineBasePremises relations) language laws)
    (descends : ∀ rewrite ∈ language.rewrites, laws.frame rewrite = false → laws.descends rewrite = true)
    {bound : List TypeExpr} {type : TypeExpr} {terms : List Pattern}
    (closed : ∀ term ∈ terms, ∀ {one two : Pattern}, laws.canonical one = laws.canonical term →
      (SortedEquationContextStep (engineBasePremises relations) language bound type one two ∨
        SortedEquationContextStep (engineBasePremises relations) language bound type two one) →
          ∃ other ∈ terms, laws.canonical two = laws.canonical other)
    {first second : Pattern} (start : ∃ term ∈ terms, laws.canonical first = laws.canonical term)
    (step : StepIn (engineBasePremises relations) language bound type first second) :
    ∃ term ∈ terms, ∃ target, laws.canonical target ∈ laws.steps (engineBasePremises relations) language term ∧
      EqualIn (engineBasePremises relations) language bound type target second := by
  have along : ∀ {one two : Pattern}, EqualIn (engineBasePremises relations) language bound type one two →
      ((∃ term ∈ terms, laws.canonical one = laws.canonical term) ↔
        ∃ term ∈ terms, laws.canonical two = laws.canonical term) := by
    intro one two equal
    induction equal with
    | rel _ _ step =>
      exact ⟨fun ⟨term, inside, same⟩ => closed term inside same (.inl step),
        fun ⟨term, inside, same⟩ => closed term inside same (.inr step)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ earlier => exact earlier.symm
    | trans _ _ _ _ _ one two => exact one.trans two
  obtain ⟨source, target, begins, ⟨depth, step⟩, done⟩ := step
  obtain ⟨term, inside, same⟩ := (along begins).mp start
  refine ⟨term, inside, target, ?_, done⟩
  exact nexts_bound readable descends depth (settled_canonical _) le_rfl
    (nexts_of_step readable ((stepUpTo_of_stepAt readable step).congr same rfl))

/-! ## The check -/

/-- The laws that a definition declares: those of its collection, and the constructors that cancel others. -/
def Laws.declared (language : LanguageDef.Source) : Laws where
  toLaws := (Mettapedia.OSLF.MeTTaIL.CollectionLaws.declared language).headD ⟨.hashBag, none⟩
  cancels := language.equations.filterMap fun equation => match equation.left, equation.right with
    | .apply outer [.apply inner _], .fvar _ => some (outer, inner)
    | .fvar _, .apply outer [.apply inner _] => some (outer, inner)
    | _, _ => none

/-- Whether the definition has these laws. -/
def Laws.fits (laws : Laws) (language : LanguageDef.Source) : Bool :=
  (language.equations.all fun equation => laws.cancels.any (cancelled equation)) &&
    language.terms.all fun rule =>
      (rule.params.all fun parameter => [CollType.hashBag, .hashSet].all fun kind =>
        !parameter.typeExpr.mentionsCollection kind || kind = laws.kind) &&
      match rule.algebra? with
      | none => true
      | some algebra => rule.collectionRepresentation = .bare && algebra.unit.all (laws.unit = some ·) &&
          match rule.params with
          | [.simple _ (.collection kind _)] => kind = laws.kind
          | _ => true

/-- **Whether the steps of a definition can be listed with these laws**, for rewrites whose conditions are steps. -/
def Laws.check (laws : Laws) (language : LanguageDef.Source) : Bool :=
  laws.kind ≠ .vec && decide laws.Apart && laws.fits language &&
    language.rewrites.all fun rewrite => laws.reads rewrite && (laws.frame rewrite || laws.descends rewrite) &&
      rewrite.premises.all fun condition => !asked condition

theorem hasLaws_of_fits {language : LanguageDef.Source} {laws : Laws} (fits : laws.fits language = true) :
    HasLaws language laws := by
  simp only [Laws.fits, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at fits
  obtain ⟨equations, terms⟩ := fits
  refine ⟨equations, fun rule listed parameter inside kind mentions => ?_, fun rule listed algebra declared => ?_⟩
  · have here := (terms rule listed).1 parameter inside
    cases kind with
    | vec => exact .inr rfl
    | hashBag => have := here .hashBag (by simp); simpa [mentions] using this
    | hashSet => have := here .hashSet (by simp); simpa [mentions] using this
  · have here := (terms rule listed).2
    simp only [declared, Bool.and_eq_true, decide_eq_true_eq] at here
    refine ⟨here.1.1, fun unit named => by simpa [named] using here.1.2, fun name kind type shape => ?_⟩
    simpa [shape] using here.2

/-- **What the check accepts is searchable**, whatever answers from outside the definition asks for elsewhere. -/
theorem searchable_of_check {base : BasePremiseEvaluator} (answers : Local base) {language : LanguageDef.Source} {laws : Laws}
    (checked : laws.check language = true) : Searchable base language laws := by
  simp only [Laws.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨unordered, apart⟩, fits⟩, rewrites⟩ := checked
  refine ⟨⟨unordered, apart, fun rewrite listed => (rewrites rewrite listed).1.1, answers,
    fun rewrite listed condition inside outside => ?_⟩, hasLaws_of_fits fits, fun rewrite listed plain => ?_⟩
  · have here := (rewrites rewrite listed).2 condition inside
    rw [outside] at here
    cases here
  · simpa [plain] using (rewrites rewrite listed).1.2

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
