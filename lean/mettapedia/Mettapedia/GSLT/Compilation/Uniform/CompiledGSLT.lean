module

public import Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck

/-!
# The compiled run is the sorted GSLT, for every presentation that passes the checks

`EquationRules.compile` reads the canonical presentation of a language, whose binders carry no display names
(`LanguageDef.Source.eraseBinderMetadata`), computes its clauses (`EquationRules.clausesOf`) and outputs their run. The
theorems of `TypedEquations` read that run on the object terms of one sort, under hypotheses on the presentation the
compiler reads. Each hypothesis is decided here, and `checks signatures language type supply` is their conjunction,
those that read no sort (`presentationChecks`) and those at the sort (`sortChecks`):

* **the source conditions** `Totality.WellFormed`, decided by `WellFormedCheck.checkWellFormed`;
* **the compiler's fragment** `Totality.Compilable`, decided exactly by `WellFormedCheck.checkCompilable`;
* **one element sort per collection kind and category** `CollectionChoiceDeterministic`, by `collectionChoiceCheck`;
* **rules both relations read alike** `ReferenceProfile`, each rule `ruleAligned`;
* **no signature for the built-in `eq`**, whose rows are the terms a query asks with;
* **typed redexes at the sorts the run reads** `TypesRedexesOn` at `TypesRedexesCheck.stepSorts language type`, by
  `TypesRedexesCheck.checkTypesRedexesOn`;
* **equations read on object terms** `TypedEquations.EquationsOnObjects` at those sorts: read by the ordinary matcher,
  both orientations aligned; the premises of the orientations stepping at those sorts; sides free of explicit
  substitutions (`checkEquationOnObjects`). That the orientations match sorted and that a declared equation declares
  distinct names is part of well-formedness;
* **a supply for the names the converses choose** `TypedEquations.SuppliesChoices` (`checkSuppliesChoices`);
* **contexts closed under the binders of the places of the sort** `TypedEquations.BindersClosed`, over the contexts
  with no variable of a collection type: no binder the sort or the grammar declares is of a collection type
  (`checkBindersClosed`).

**The theorem** (`compile_correct`). For a language whose canonical presentation passes the checks at a sort and a
supply, and a relation environment whose rows are object terms of the declared argument types and which answers queries
asked with data with data, the compiler's output runs as the sorted GSLT of the canonical presentation at the sort
(`RunsAsSortedGSLT`): it is the run of a program, and in every context with no variable of a collection type, a move of
the run from the row of an object term of the sort is exactly a move of the sorted GSLT, a sorted step or a sorted
equation step either way, to the row of an object term; the run reaches the row of `t` from the row of `s` exactly when
the rewrites of the sorted GSLT reach from `s` a term equivalent to `t` modulo the equations; and on the transform step,
the run of the compiler's output corresponds to the sorted GSLT. Every row the run reaches from the row of an object
term is the row of an object term (`RunsAsSortedGSLT.reached_rows`). The canonical presentation is a parameter equal to
the erasure of the language's binder names, so that a quoted presentation, decided by evaluation, can stand for it. Over
a list of sorts the checks that read no sort are decided once (`compile_correct_at`).

**The sorted GSLT is the authored module's.** Binder display names are metadata: the sorted GSLT read is the one of the
canonical presentation. Its object terms are exactly the authored module's
(`openPatternWellSorted_eraseBinderMetadata`), since typing reads only the grammar, which erasure keeps, and the row
hypotheses are stated on the authored module.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv builtinRelationTuples)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile ruleAligned)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext HasType OpenPatternWellSorted
  CollectionChoiceDeterministic collectionChoiceCheck collectionChoiceDeterministic_of_check)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (TypesRedexesOn RowSorted ObjectTerm objectGSLT objectEquations
  relationArgTypes? collectionFreeContexts isCollectionType premiseContext builtinRows_sorted_of_eq_undeclared)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw)
open Mettapedia.GSLT.IndexedOperational (OperationalCorrespondence)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (relationGraph
  programSystem specialized rows)
open DemandTransformation (Moves runRules)
open DemandRules (premiseRelations freeNames)
open QueryPremises (DataRows)
open TypedEquations (EquationsOnObjects SuppliesChoices BindersClosed binderTypes grammarBinderTypes ObjectMove
  bindersClosed_collectionFree compiledMove_iff compiledReach_iff objectMoveCorrespondence)
open Totality (WellFormed)
open WellFormedCheck (checkWellFormed checkCompilable wellFormed_of_check compilable_iff_check orientations
  mem_orientations)
open TypesRedexesCheck (checkStepSortsIn stepSortsIn_of_check checkTypesRedexesOn typesRedexesOn_of_check stepSorts
  mem_stepSorts)

/-! ## Equations on object terms -/

/-- **A check that the clauses read an equation on object terms** at the sorts `sorts`: read by the ordinary matcher,
each orientation that has clauses (`EquationRules.orientationEmitted`) is an aligned rule; the premises of each
orientation that binds its variables and is typed at some sort step at sorts of `sorts`; and its sides carry no explicit
substitution. An orientation without clauses is typed nowhere, as one that moves a value out from under a binder is,
and the other orientation's converse reads it, so its alignment is not asked. -/
def checkEquationOnObjects (language : LanguageDef.Source) (sorts : List TypeExpr) (equation : Equation) : Bool :=
  (!readsRaw equation || orientations.all fun orientation =>
      !EquationRules.orientationEmitted language equation orientation ||
        ruleAligned (orientedRule equation orientation)) &&
    (orientations.all fun orientation =>
      !EquationSorts.bindsDeclared (orientedRule equation orientation) ||
        (EquationSorts.orientationSorts language equation orientation).isEmpty ||
        (orientedRule equation orientation).premises.all
          (checkStepSortsIn language sorts (premiseContext (orientedRule equation orientation)))) &&
    noExplicitSubst equation.left && noExplicitSubst equation.right

/-- **The check is sound** on a well-formed presentation: its equations are read on object terms at the sorts
`sorts`, over the contexts with no variable of a collection type. -/
theorem onObjects_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source} {sorts : List TypeExpr}
    (wellFormed : WellFormed signatures language)
    (checked : language.equations.all (checkEquationOnObjects language sorts) = true) :
    EquationsOnObjects signatures language (collectionFreeContexts FreeTypeContext.empty) {type | type ∈ sorts} := by
  have each : ∀ equation ∈ language.equations, checkEquationOnObjects language sorts equation = true :=
    List.all_eq_true.mp checked
  refine ⟨fun equation member raw orientation emitted => ?_, fun equation member raw =>
      (wellFormed.equations equation member).sorted raw,
    fun equation member notRaw => (wellFormed.equations equation member).distinct notRaw,
    fun equation member orientation binds type typed premise inside => ?_, fun equation member => ?_⟩
  · have parts := each equation member
    simp only [checkEquationOnObjects, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
      at parts
    rcases parts.1.1.1 with notRaw | aligned
    · rw [raw] at notRaw
      cases notRaw
    · rcases aligned orientation (mem_orientations orientation) with silent | aligned
      · rw [emitted] at silent
        cases silent
      · exact aligned
  · have parts := each equation member
    simp only [checkEquationOnObjects, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.isEmpty_iff] at parts
    rcases parts.1.1.2 orientation (mem_orientations orientation) with (unbound | untyped) | steps
    · rw [binds] at unbound
      cases unbound
    · rw [untyped] at typed
      cases typed
    · exact stepSortsIn_of_check (steps premise inside)
  · have parts := each equation member
    simp only [checkEquationOnObjects, Bool.and_eq_true] at parts
    exact ⟨parts.1.2, parts.2⟩

/-! ## The supply, the binders and the rules -/

/-- **A check that a supply serves the names the converses choose**: where an orientation of an equation has a name
its other side lacks, the supply holds the labels of the grammar's constructors. -/
def checkSuppliesChoices (language : LanguageDef.Source) (supply : List String) : Bool :=
  language.equations.all fun equation => orientations.all fun orientation =>
    (freeNames (orientedRule equation orientation).left (orientedRule equation orientation).right).isEmpty ||
      language.terms.all fun rule => decide (rule.label ∈ supply)

/-- **The check is exact.** -/
theorem suppliesChoices_iff_check {language : LanguageDef.Source} {supply : List String} :
    SuppliesChoices language supply ↔ checkSuppliesChoices language supply = true := by
  simp only [SuppliesChoices, checkSuppliesChoices, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff,
    decide_eq_true_eq]
  constructor
  · intro supplied equation member orientation _
    by_cases chooses : freeNames (orientedRule equation orientation).left (orientedRule equation orientation).right = []
    · exact .inl chooses
    · exact .inr (supplied equation member orientation chooses)
  · intro checked equation member orientation chooses
    rcases checked equation member orientation (mem_orientations orientation) with none | labels
    · exact absurd none chooses
    · exact labels

/-- **A check that the contexts with no variable of a collection type hold every place of a sort**: no binder the
sort or the grammar declares is of a collection type. -/
def checkBindersClosed (language : LanguageDef.Source) (type : TypeExpr) : Bool :=
  (binderTypes type ++ grammarBinderTypes language).all fun binder => !isCollectionType binder

/-- **The check is sound.** -/
theorem bindersClosed_of_check {language : LanguageDef.Source} {type : TypeExpr} {free : FreeTypeContext}
    (checked : checkBindersClosed language type = true) :
    BindersClosed language type (collectionFreeContexts free) :=
  bindersClosed_collectionFree fun binder member => by
    simpa using List.all_eq_true.mp checked binder member

/-- **A presentation whose rules are all aligned reads them alike in both relations.** -/
theorem referenceProfile_iff_check {language : LanguageDef.Source} :
    ReferenceProfile language ↔ language.rewrites.all ruleAligned = true :=
  List.all_eq_true.symm

/-! ## The checks -/

/-- **The checks of a presentation over a supply that read no sort**: well-formed, compilable, one element sort per
collection kind and category, rules aligned, no signature for `eq`, and a supply for the converses' choices. -/
def presentationChecks (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (supply : List String) : Bool :=
  checkWellFormed signatures language && checkCompilable language && collectionChoiceCheck language.terms &&
    language.rewrites.all ruleAligned && (relationArgTypes? signatures "eq" 2).isNone &&
    checkSuppliesChoices language supply

/-- **The checks of a presentation at a sort**: redexes typed at the sorts the run from the sort reads, equations read
on object terms there, and binders of no collection type. -/
def sortChecks (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (type : TypeExpr) : Bool :=
  checkTypesRedexesOn signatures language (stepSorts language type) &&
    language.equations.all (checkEquationOnObjects language (stepSorts language type)) &&
    checkBindersClosed language type

/-- **The checks of a presentation at a sort over a supply**: those that read no sort, and those at the sort. -/
def checks (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (type : TypeExpr) (supply : List String) :
    Bool :=
  presentationChecks signatures language supply && sortChecks signatures language type

/-! ## The authored module's object terms -/

/-- **Typing reads only the grammar**: two presentations with one grammar type the same patterns. -/
theorem hasType_of_terms {source target : LanguageDef.Source} (terms : source.terms = target.terms)
    {free : FreeTypeContext} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr} :
    HasType source free bound pattern type ↔ HasType target free bound pattern type :=
  ⟨Mettapedia.GSLT.LanguageDef.WellSorted.HasType.of_terms_subset fun _ member => terms ▸ member,
    Mettapedia.GSLT.LanguageDef.WellSorted.HasType.of_terms_subset fun _ member => terms ▸ member⟩

/-- Two presentations with one grammar have the same object terms. -/
theorem openPatternWellSorted_of_terms {source target : LanguageDef.Source} (terms : source.terms = target.terms)
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {pattern : Pattern} :
    OpenPatternWellSorted source free bound type pattern ↔ OpenPatternWellSorted target free bound type pattern :=
  ⟨fun typed => ⟨(hasType_of_terms terms).mp typed.1, typed.2⟩,
    fun typed => ⟨(hasType_of_terms terms).mpr typed.1, typed.2⟩⟩

/-- **The object terms of the canonical presentation are the authored module's**: erasing the binder display names
keeps the grammar. -/
theorem openPatternWellSorted_eraseBinderMetadata {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {type : TypeExpr} {pattern : Pattern} :
    OpenPatternWellSorted language.eraseBinderMetadata free bound type pattern ↔
      OpenPatternWellSorted language free bound type pattern :=
  openPatternWellSorted_of_terms (source := language.eraseBinderMetadata) (target := language) rfl

/-- Two presentations with one grammar sort the same rows. -/
theorem rowSorted_of_terms {source target : LanguageDef.Source} (terms : source.terms = target.terms)
    {free : FreeTypeContext} {argTypes : List TypeExpr} {row : List Pattern}
    (sorted : RowSorted source free argTypes row) : RowSorted target free argTypes row :=
  sorted.imp fun _ _ typed => (openPatternWellSorted_of_terms terms).mp typed

/-! ## The theorem -/

/-- **The compiler's output for a language runs as the sorted GSLT of the presentation it reads**, at a sort, over a
supply and a relation environment. The compiler computes the clauses of `canonical` and outputs their run, and in every
context with no variable of a collection type:
* a move of the run from the row of an object term of the sort is exactly a move of the sorted GSLT (a sorted step, or a
  sorted equation step either way) to the row of an object term of the sort;
* the run reaches the row of `t` from the row of `s` exactly when the rewrites of the sorted GSLT reach from `s` a term
  equivalent to `t` modulo its equations;
* on the transform step, the run of the compiler's output corresponds to the sorted GSLT, an object term related to
  the states of the run at its row. -/
def RunsAsSortedGSLT (relEnv : RelationEnv) (language canonical : LanguageDef.Source) (type : TypeExpr)
    (supply : List String) : Prop :=
  ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
    EquationRules.compile language supply = .ok (runRules program EquationRules.moves) ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm canonical bound type) (w : Expr),
        Moves (premiseRelations relEnv canonical) program EquationRules.moves
            (EquationRules.placeRow bound type s.1) w ↔
          ∃ t : ObjectTerm canonical bound type, w = EquationRules.placeRow bound type t.1 ∧
            ObjectMove relEnv canonical bound type s t) ∧
      (∀ s t : ObjectTerm canonical bound type,
        Relation.ReflTransGen (Moves (premiseRelations relEnv canonical) program EquationRules.moves)
            (EquationRules.placeRow bound type s.1) (EquationRules.placeRow bound type t.1) ↔
          ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises relEnv) canonical bound type).Step s u ∧
            (objectEquations (engineBasePremises relEnv) canonical bound type).r u t) ∧
      ∀ (O : Type) [DecidableEq O] [Infinite O],
        Nonempty (OperationalCorrespondence
          (equalityGSLT (ObjectTerm canonical bound type) (ObjectMove relEnv canonical bound type))
          (programSystem O (specialized rows (relationGraph (premiseRelations relEnv canonical))
            {ρ | ρ ∈ runRules program EquationRules.moves})))

/-- **The run passes only through rows of object terms**: every row the run reaches from the row of an object term is
the row of an object term that a path of moves of the sorted GSLT reaches. -/
theorem RunsAsSortedGSLT.reached_rows {relEnv : RelationEnv} {canonical : LanguageDef.Source} {type : TypeExpr}
    {program : List DemandTransformation.Clause} {bound : List TypeExpr}
    (moves : ∀ (s : ObjectTerm canonical bound type) (w : Expr),
      Moves (premiseRelations relEnv canonical) program EquationRules.moves
          (EquationRules.placeRow bound type s.1) w ↔
        ∃ t : ObjectTerm canonical bound type, w = EquationRules.placeRow bound type t.1 ∧
          ObjectMove relEnv canonical bound type s t)
    {s : ObjectTerm canonical bound type} {w : Expr}
    (reached : Relation.ReflTransGen (Moves (premiseRelations relEnv canonical) program EquationRules.moves)
      (EquationRules.placeRow bound type s.1) w) :
    ∃ u : ObjectTerm canonical bound type, w = EquationRules.placeRow bound type u.1 ∧
      Relation.ReflTransGen (ObjectMove relEnv canonical bound type) s u := by
  induction reached with
  | refl => exact ⟨s, rfl, .refl⟩
  | tail _ moved inductionHypothesis =>
      obtain ⟨u, rfl, path⟩ := inductionHypothesis
      obtain ⟨v, rfl, step⟩ := (moves u _).mp moved
      exact ⟨v, rfl, path.tail step⟩

/-- **The compiled run of a presentation that passes the checks is its sorted GSLT.** For a language whose canonical
presentation `canonical` passes the checks at the sort `type` and the supply `supply`, and a relation environment
whose rows are object terms of the declared argument types and which answers queries asked with data with data, the
compiler's output for the language runs as the sorted GSLT of `canonical` at `type`. -/
theorem compile_correct {signatures : List LogicRelationDecl} {relEnv : RelationEnv}
    {language canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (canonicalIs : language.eraseBinderMetadata = canonical)
    (checked : checks signatures canonical type supply = true)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language) :
    RunsAsSortedGSLT relEnv language canonical type supply := by
  subst canonicalIs
  simp only [checks, presentationChecks, sortChecks, Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨⟨wellFormedChecked, compilableChecked⟩, choiceChecked⟩, alignedChecked⟩, undeclared⟩,
    suppliedChecked⟩, ⟨redexesChecked, equationsChecked⟩, closedChecked⟩ := checked
  have wellFormed := wellFormed_of_check wellFormedChecked
  have valid := wellFormed.valid
  have choice : CollectionChoiceDeterministic language.eraseBinderMetadata :=
    collectionChoiceDeterministic_of_check choiceChecked
  have profile : ReferenceProfile language.eraseBinderMetadata := referenceProfile_iff_check.mpr alignedChecked
  have presentation := typesRedexesOn_of_check redexesChecked
  have onObjects := onObjects_of_check wellFormed equationsChecked
  have supplied := suppliesChoices_iff_check.mpr suppliedChecked
  have closed := bindersClosed_of_check (free := FreeTypeContext.empty) closedChecked
  have sort := mem_stepSorts language.eraseBinderMetadata type
  have canonicalRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked →
        RowSorted language.eraseBinderMetadata FreeTypeContext.empty argTypes row :=
    fun declared member => rowSorted_of_terms (source := language) (target := language.eraseBinderMetadata) rfl
      (envRows declared member)
  have builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language.eraseBinderMetadata relation asked →
        RowSorted language.eraseBinderMetadata FreeTypeContext.empty argTypes row :=
    builtinRows_sorted_of_eq_undeclared undeclared
  have canonicalData : DataRows relEnv language.eraseBinderMetadata := dataRows
  obtain ⟨program, computed⟩ :=
    Totality.clausesOf_total wellFormed (compilable_iff_check.mpr compilableChecked) supply
  refine ⟨program, computed, by rw [EquationRules.compile_eq, computed]; rfl, fun inContext =>
    ⟨fun _ _ => compiledMove_iff valid choice profile canonicalRows builtinRows canonicalData presentation
        onObjects supplied computed inContext sort closed,
      fun _ _ => compiledReach_iff valid choice profile canonicalRows builtinRows canonicalData presentation
        onObjects supplied computed inContext sort closed,
      fun _ _ _ => ⟨objectMoveCorrespondence valid choice profile canonicalRows builtinRows canonicalData
        presentation onObjects supplied computed inContext sort closed⟩⟩⟩

/-- **The compiled run is the sorted GSLT at each sort of a list** at which the presentation passes the checks of a
sort, when it passes those that read no sort. -/
theorem compile_correct_at {signatures : List LogicRelationDecl} {relEnv : RelationEnv}
    {language canonical : LanguageDef.Source} {supply : List String}
    (canonicalIs : language.eraseBinderMetadata = canonical)
    (presentation : presentationChecks signatures canonical supply = true) {sorts : List TypeExpr}
    (atSorts : ∀ type ∈ sorts, sortChecks signatures canonical type = true)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language) :
    ∀ type ∈ sorts, RunsAsSortedGSLT relEnv language canonical type supply :=
  fun type member => compile_correct canonicalIs (by rw [checks, presentation, atSorts type member]; rfl) envRows
    dataRows

end Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT
