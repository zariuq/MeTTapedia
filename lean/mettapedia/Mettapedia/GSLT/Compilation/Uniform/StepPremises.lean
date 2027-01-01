module

public import Mettapedia.GSLT.Compilation.Uniform.QueryPremises
public import Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
public import Mettapedia.GSLT.Compilation.Uniform.ReferenceRestMatching
public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.Uniform.Instantiation
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderTyping
import all Mettapedia.OSLF.MeTTaIL.Engine

/-!
# Rules whose premises ask the step, at the reference meaning

A premise may ask the step itself (`ReferenceStep.PremiseValid.step`): its source, instantiated scope-correctly at the
premise's depth, steps to a term that its target matches. A quantified premise (`PremiseValid.forAll`) holds its body
for each element of a bound collection, with its parameter bound to the element; what the body binds stays inside.
A reference step is an instance of one rule's triple: the left side matches, the premises have witnesses, and the
right side is instantiated scope-correctly at depth zero (`step_iff`). Steps of data are data (`step_data`).

What premises state is read along them (`Hold`): each premise reads its inputs at the names bound before it
(`restrict`), as the source evaluates it, so a name nothing has bound yet stands for itself, and a bag or set rest
nothing has bound yet stays an open tail. A query asks its relation for the rows of its arguments read that way, and
its arguments match a row it gets, the match reading every name as the bindings do; a step premise's source, a
freshness condition and a quantified premise's collection are read that way too, and its target matches what the
source steps to, the match reading every name as the bindings do; a quantified premise's body sees only the names
bound before it and its parameter (`PremiseHolds`). No mode law on the relations is needed. A request of
data gets rows of data (`DataRows`); a request with an open tail is no datum, so the rows its arguments match, reading
the names bound before as the bindings do, are data (`OpenRows`); the built-in equality with a bound left side
satisfies that in every environment (`openRows_eq`).

The conditions on premises concern shapes only (`Flows`): a query's arguments carry no binder names; a rest of a query bound before it is spliced into the request, and matched again against the row the
query gets, so it is a closed collection of its kind wherever the query holds, while one bound by nothing yet reaches
the request as an open tail; a rest of a step premise's source is a vector rest of the left side or a rest an earlier
premise or the left side bound to a closed collection of its kind, and so is a rest of a freshness term that is bound
before it; a quantified premise's parameter shadows a rest of the same name in its body. The right side and every step
premise's source carry no binder names (`TripleShape`).

A rest of the right side is spliced in: a vector rest of the left side by its list, and every other rest, of a vector,
a bag or a set, by the value of its name. When that value is a closed collection of the rest's kind, its elements
follow the collection's own; otherwise the instance keeps an open tail, which is no datum. An instance closes its
splices when it binds every rest of the right side to a closed collection of its kind (`kindedRests`, `TripleCloses`),
and
a step witness closes them when its instance does and so does every step its premises take (`closes`, computed from
the witness). Every step from a source closes them (`SplicesClose`) at every source of a language whose right rests
are rests of its left sides of the same kind (`splicesClose_of_within`), and on the terms of typed presentations,
where the sorted step gives each name a value of its declared type. Steps of data that close their splices are data
(`step_data`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.StepPremises

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.OSLF.MeTTaIL.Substitution (checkFreshness)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (StepValid PremiseValid PremisesValid ForAllValid Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness stepDepth
  ruleReduct?_of_readsByCapture readsByCapture ruleReduct?_of_undeclared_moved keepsCaptures_of_readsByCapture
  applyBindingsMoved? applyBindingsMoved?_of_keepsCaptures captureSites ruleReduct?
  stepEndpoints captureSitesOf isBase bindParameter bodySites)
open OrderedMatching
open QueryPremises (DataRows queryRows mem_query)
open MatchesAndInstances (vectorRests bagRests vectorRestsList bagRestsList BagSettled)

/-- The names a quantified premise's body sees: its parameter, and the names bound before it, which the parameter
shadows. -/
def scopeOf (bound : List String) (parameter : String) : List String := parameter :: bound.filter (· ≠ parameter)

theorem mem_scopeOf {bound : List String} {parameter name : String} :
    name ∈ scopeOf bound parameter ↔ name = parameter ∨ name ∈ bound := by
  simp only [scopeOf, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (same | ⟨inside, -⟩)
    · exact .inl same
    · exact .inr inside
  · rintro (same | inside)
    · exact .inl same
    · by_cases same : name = parameter
      · exact .inl same
      · exact .inr ⟨inside, same⟩

/-- **Bindings restricted to some names**: what is bound when only those names have been bound. -/
def restrict (bindings : Bindings) (visible : List String) : Bindings :=
  bindings.filter fun entry => entry.1 ∈ visible

theorem find?_restrict (bindings : Bindings) (visible : List String) (name : String) :
    (restrict bindings visible).find? (·.1 == name) =
      if name ∈ visible then bindings.find? (·.1 == name) else none := by
  induction bindings with
  | nil => simp [restrict]
  | cons entry rest ih =>
      obtain ⟨key, value⟩ := entry
      simp only [restrict] at ih ⊢
      by_cases keyVisible : key ∈ visible
      · by_cases same : key = name
        · subst same
          simp [keyVisible]
        · have differ : (key == name) = false := by simpa using same
          simp only [List.filter_cons, keyVisible, decide_true, ↓reduceIte, List.find?_cons, differ, ih]
      · by_cases same : key = name
        · subst same
          simp [keyVisible, ih]
        · have differ : (key == name) = false := by simpa using same
          simp only [List.filter_cons, keyVisible, decide_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
            differ, ih]

theorem lookupOrFvar_restrict (bindings : Bindings) (visible : List String) (name : String) :
    lookupOrFvar (restrict bindings visible) name =
      if name ∈ visible then lookupOrFvar bindings name else .fvar name := by
  by_cases inside : name ∈ visible
  · simp only [lookupOrFvar, applyBindings, find?_restrict, ite_eq_left inside]
  · simp only [lookupOrFvar, applyBindings, find?_restrict, ite_eq_right inside]

theorem dataOn_restrict {bindings : Bindings} (values : DataOn bindings) (visible : List String) :
    DataOn (restrict bindings visible) := by
  intro name value found
  rw [find?_restrict] at found
  split at found
  · exact values name value found
  · cases found

theorem settled_restrict {bindings : Bindings} {rests : List String} (settled : Settled bindings rests)
    {visible : List String} (within : ∀ rest ∈ rests, rest ∈ visible) : Settled (restrict bindings visible) rests := by
  intro rest inside
  rw [find?_restrict, ite_eq_left (within rest inside)]
  exact settled rest inside

theorem bagSettled_restrict {bindings : Bindings} {pairs : List (String × CollType)} (settled : BagSettled bindings pairs)
    {visible : List String} (within : ∀ pair ∈ pairs, pair.1 ∈ visible) :
    BagSettled (restrict bindings visible) pairs := by
  intro pair inside
  rw [find?_restrict, ite_eq_left (within pair inside)]
  exact settled pair inside

/-- A name bindings do not bind reads as itself. -/
theorem lookupOrFvar_absent {bindings : Bindings} {name : String} (absent : ∀ v, (name, v) ∉ bindings) :
    lookupOrFvar bindings name = .fvar name := by
  have none : bindings.find? (·.1 == name) = none := by
    rw [List.find?_eq_none]
    intro entry inside same
    have named : entry.1 = name := by simpa using same
    exact absent entry.2 (named ▸ inside)
  simp [lookupOrFvar, applyBindings, none]

/-- **Bindings of exactly the names bound so far** read, at every name, as any bindings that agree with them there,
restricted to those names: a name not bound yet stands for itself. -/
theorem lookupOrFvar_point {seed later : Bindings} {bound : List String}
    (keys : ∀ x v, (x, v) ∈ seed → x ∈ bound)
    (agree : ∀ name ∈ bound, lookupOrFvar seed name = lookupOrFvar later name) (name : String) :
    lookupOrFvar seed name = lookupOrFvar (restrict later bound) name := by
  rw [lookupOrFvar_restrict]
  split
  · exact agree name ‹_›
  · rename_i outside
    have absent : seed.find? (·.1 == name) = none := by
      rw [List.find?_eq_none]
      intro entry inside same
      have named : entry.1 = name := by simpa using same
      exact outside (named ▸ keys entry.1 entry.2 inside)
    simp [lookupOrFvar, applyBindings, absent]

/-- **The rests of a pattern, each with its kind**: the rests of its vectors, then those of its bags and sets. -/
def kindedRests (p : Pattern) : List (String × CollType) := (vectorRests p).map (·, .vec) ++ bagRests p

/-- The rests of some patterns, each with its kind. -/
def kindedRestsList (ps : List Pattern) : List (String × CollType) :=
  (vectorRestsList ps).map (·, .vec) ++ bagRestsList ps

theorem bagSettled_kindedRests {bindings : Bindings} {p : Pattern} :
    BagSettled bindings (kindedRests p) ↔ Settled bindings (vectorRests p) ∧ BagSettled bindings (bagRests p) := by
  simp only [BagSettled, Settled, kindedRests, List.mem_append, List.mem_map]
  constructor
  · intro settled
    exact ⟨fun rest inside => settled (rest, .vec) (.inl ⟨rest, inside, rfl⟩),
      fun pair inside => settled pair (.inr inside)⟩
  · rintro ⟨vectors, bags⟩ pair (⟨rest, inside, rfl⟩ | inside)
    · exact vectors rest inside
    · exact bags pair inside

theorem bagSettled_kindedRestsList {bindings : Bindings} {ps : List Pattern} :
    BagSettled bindings (kindedRestsList ps) ↔
      Settled bindings (vectorRestsList ps) ∧ BagSettled bindings (bagRestsList ps) := by
  simp only [BagSettled, Settled, kindedRestsList, List.mem_append, List.mem_map]
  constructor
  · intro settled
    exact ⟨fun rest inside => settled (rest, .vec) (.inl ⟨rest, inside, rfl⟩),
      fun pair inside => settled pair (.inr inside)⟩
  · rintro ⟨vectors, bags⟩ pair (⟨rest, inside, rfl⟩ | inside)
    · exact vectors rest inside
    · exact bags pair inside

theorem kindedRests_names {p : Pattern} {pair : String × CollType} (inside : pair ∈ kindedRests p) :
    pair.1 ∈ names p := by
  rcases List.mem_append.mp inside with inVectors | inBags
  · obtain ⟨rest, member, rfl⟩ := List.mem_map.mp inVectors
    exact MatchesAndInstances.vectorRests_names p member
  · exact MatchesAndInstances.bagRests_names p inBags

theorem kindedRestsList_names {ps : List Pattern} {pair : String × CollType} (inside : pair ∈ kindedRestsList ps) :
    pair.1 ∈ namesList ps := by
  rcases List.mem_append.mp inside with inVectors | inBags
  · obtain ⟨rest, member, rfl⟩ := List.mem_map.mp inVectors
    exact MatchesAndInstances.vectorRestsList_names ps member
  · exact MatchesAndInstances.bagRestsList_names ps inBags

/-- **Rests a match settles, bound before by a seed, are settled in the seed**: both bindings agree inside bindings
that extend them, so the seed's value is the closed collection the match bound. -/
theorem bagSettled_of_match {seed found next : Bindings} {bound : List String} {pairs : List (String × CollType)}
    (covered : Covers seed bound) (seedNext : BindingsExtends seed next) (foundNext : BindingsExtends found next)
    (matched : BagSettled found pairs) (inBound : ∀ pair ∈ pairs, pair.1 ∈ bound) : BagSettled seed pairs := by
  intro pair inside
  obtain ⟨tail, foundAt⟩ := matched pair inside
  obtain ⟨value, seedAt⟩ := covered pair.1 (inBound pair inside)
  have atNext := foundNext _ _ foundAt
  rw [seedNext _ _ seedAt] at atNext
  obtain rfl : value = .collection pair.2 tail none := by simpa using atNext
  exact ⟨tail, seedAt⟩

/-- **The shapes premises are read in**, from the names bound before the first: a query's arguments carry no
binder names; every vector rest of a step premise's source is a vector rest of the left
side, in `settled`, or among `bags`, the rests bound so far to closed collections of their kinds, and so is every bag
or set rest of a source; every rest of a freshness term that is bound before it is among `bags`, or a vector rest of
the left side; a step premise's target, only matched, may be any pattern. The rests a query's arguments or a step
premise's target bind join `bags`, with their kinds. A query needs no condition on its rests: what it asks of a rest bound before is
matched again against the row it gets, so the rest is a closed collection of its kind wherever the query holds. A
quantified premise's body is read from the names bound before it and its parameter, which shadows a rest of the same
name there, as the source's `bindParameter` does; the last index holds what is bound at the end. A name an input
mentions need not be bound: it is read as itself. -/
inductive Flows : List String → List (String × CollType) → List String → List Premise → List String → Prop
  | nil {settled : List String} {bags : List (String × CollType)} {bound : List String} :
      Flows settled bags bound [] bound
  | query {settled : List String} {bags : List (String × CollType)} {bound last : List String} {relation : String}
      {arguments : List Pattern} {premises : List Premise} :
      Pattern.hasCanonicalBinderMetadataList arguments = true →
      Flows settled (bags ++ kindedRestsList arguments) (bound ++ namesList arguments) premises last →
      Flows settled bags bound (.relationQuery relation arguments :: premises) last
  | step {settled : List String} {bags : List (String × CollType)} {bound last : List String} {premise : Premise}
      {source target : Pattern} {premises : List Premise} :
      stepEndpoints premise = some (source, target) →
      source.hasCanonicalBinderMetadata = true →
      (∀ rest ∈ vectorRests source, rest ∈ settled ∨ (rest, .vec) ∈ bags) →
      (∀ pair ∈ bagRests source, pair ∈ bags) →
      Flows settled (bags ++ kindedRests target) (bound ++ names target) premises last →
      Flows settled bags bound (premise :: premises) last
  | fresh {settled : List String} {bags : List (String × CollType)} {bound last : List String}
      {condition : FreshnessCondition} {premises : List Premise} :
      condition.term.hasCanonicalBinderMetadata = true →
      (∀ pair ∈ kindedRests condition.term, pair.1 ∈ bound → pair ∈ bags ∨ pair.2 = .vec ∧ pair.1 ∈ settled) →
      Flows settled bags bound premises last →
      Flows settled bags bound (.freshness condition :: premises) last
  | forAll {settled : List String} {bags : List (String × CollType)} {bound last inner : List String}
      {collection parameter : String} {body : Premise} {premises : List Premise} :
      Flows (settled.filter (· ≠ parameter)) (bags.filter (·.1 ≠ parameter)) (scopeOf bound parameter) [body] inner →
      Flows settled bags bound premises last →
      Flows settled bags bound (.forAll collection parameter body :: premises) last

/-- **A freshness condition holds under bindings**: its name is a name, and it does not occur free in the
instantiated term. -/
def FreshHolds (bindings : Bindings) (condition : FreshnessCondition) : Prop :=
  ∃ name, lookupOrFvar bindings condition.varName = .fvar name ∧
    checkFreshness { varName := name, term := applyBindings bindings condition.term } = true

/-- The names bound after a premise, given those bound before it: a query binds its arguments' names, a step premise
its target's; the others bind nothing outside. -/
def nextBound (bound : List String) : Premise → List String
  | .relationQuery _ arguments => bound ++ namesList arguments
  | .congruence _ target => bound ++ names target
  | .scopedStep step => bound ++ names step.target
  | .freshness _ => bound
  | .forAll _ _ _ => bound

/-- The names bound after some premises, given those bound before the first. -/
def boundAfter : List String → List Premise → List String
  | bound, [] => bound
  | bound, premise :: premises => boundAfter (nextBound bound premise) premises

variable (relEnv : RelationEnv) (language : LanguageDef.Source) in
/-- **What a premise states**, for a relation `S` of steps and binding sites `sites`, under the bindings of an
instance, with the names `visible` bound before it. Its inputs are read at the visible names, a name not bound yet
standing for itself: a query's arguments match a row its relation offers for the arguments read so, every name
the match binds read as the bindings read it; its step source,
instantiated by the capture convention at its depth, is related by `S` to a term its target matches, reading every
name as the bindings do; its freshness condition holds; and for each
element of its collection the body holds, at the body's binding sites (`bodySites`), under bindings of the kind `good`
that agree, on the parameter and the visible names, with the bindings and the parameter bound to the element. -/
def PremiseHolds (S : Pattern → Pattern → Prop) (sites : Pattern) (good : Bindings → Prop) :
    List String → Bindings → Premise → Prop
  | visible, bindings, .relationQuery relation arguments =>
      ∃ row ∈ queryRows relEnv language relation (arguments.map (applyBindings (restrict bindings visible))),
        ∃ found, MatchArgsRel arguments row found ∧ BindingsValued found (lookupOrFvar bindings)
  | visible, bindings, .freshness condition => FreshHolds (restrict bindings visible) condition
  | visible, bindings, .congruence source target =>
      ∃ instantiated, applyBindingsMoved? sites (restrict bindings visible)
          (stepDepth sites (.congruence source target)) source = some instantiated ∧
        ∃ candidate, S instantiated candidate ∧
          ∃ found, MatchRel target candidate found ∧ BindingsValued found (lookupOrFvar bindings)
  | visible, bindings, .scopedStep step =>
      ∃ instantiated, applyBindingsMoved? sites (restrict bindings visible) (stepDepth sites (.scopedStep step))
          step.source = some instantiated ∧
        ∃ candidate, S instantiated candidate ∧ ∃ found, MatchRel step.target candidate found ∧
          BindingsValued found (lookupOrFvar bindings)
  | visible, bindings, .forAll collection parameter body =>
      ∃ kind elements, lookupOrFvar (restrict bindings visible) collection = .collection kind elements none ∧
        ∀ element ∈ elements, ∃ result : Bindings, good result ∧
          (∀ name ∈ parameter :: visible,
            lookupOrFvar result name = lookupOrFvar (bindParameter bindings parameter element) name) ∧
          PremiseHolds S (bodySites sites collection parameter) good (scopeOf visible parameter) result body

variable (relEnv : RelationEnv) (language : LanguageDef.Source) in
/-- **What premises state** under the bindings of an instance, read along them from the names bound before the first. -/
def Hold (S : Pattern → Pattern → Prop) (sites : Pattern) (good : Bindings → Prop) (bindings : Bindings) :
    List String → List Premise → Prop
  | _, [] => True
  | bound, premise :: premises => PremiseHolds relEnv language S sites good bound bindings premise ∧
      Hold S sites good bindings (nextBound bound premise) premises

/-- **A query that leaves a collection open**, with the names bound before it. -/
structure OpenQuery where
  relation : String
  arguments : List Pattern
  bound : List String
deriving DecidableEq

/-- The queries a premise asks with a collection rest nothing has bound yet, at the names bound before it, also
inside a quantified premise's body. -/
def premiseOpenQueries (bound : List String) : Premise → List OpenQuery
  | .relationQuery relation arguments =>
      if (kindedRestsList arguments).all (fun pair => bound.contains pair.1) then [] else
        [⟨relation, arguments, bound⟩]
  | .congruence _ _ => []
  | .scopedStep _ => []
  | .freshness _ => []
  | .forAll _ parameter body => premiseOpenQueries (scopeOf bound parameter) body

/-- **The queries some premises ask with a bag or a set left open**, read along them from the names bound before the
first. -/
def openQueries : List String → List Premise → List OpenQuery
  | _, [] => []
  | bound, premise :: premises => premiseOpenQueries bound premise ++ openQueries (nextBound bound premise) premises

variable (relEnv : RelationEnv) (language : LanguageDef.Source) in
/-- **The rows a query that leaves a bag or a set open can match are data.** Such a request carries an open tail
and is no datum, so rows of data for requests of data (`DataRows`) say nothing of what it gets. The law asks only of
the rows its arguments match, at data bindings of the names bound before it, the match reading those names as the
bindings do: a row that echoes the open request back is harmless when a name bound before rejects it (`openRows_eq`).
Premises that ask nothing so need nothing (`openRows_of_closed`). -/
def OpenRows (bound : List String) (premises : List Premise) : Prop :=
  ∀ query ∈ openQueries bound premises, ∀ bindings : Bindings, DataOn bindings →
    (∀ x v, (x, v) ∈ bindings → x ∈ query.bound) →
    ∀ row ∈ queryRows relEnv language query.relation (query.arguments.map (applyBindings bindings)),
    ∀ found, MatchArgsRel query.arguments row found →
      (∀ name ∈ query.bound, ∀ value, (name, value) ∈ found → value = lookupOrFvar bindings name) →
      isDataList row = true

theorem openRows_of_closed {relEnv : RelationEnv} {language : LanguageDef.Source} {bound : List String}
    {premises : List Premise} (closed : openQueries bound premises = []) : OpenRows relEnv language bound premises := by
  intro query inside
  rw [closed] at inside
  exact absurd inside List.not_mem_nil

theorem OpenRows.tail {relEnv : RelationEnv} {language : LanguageDef.Source} {bound : List String} {premise : Premise}
    {premises : List Premise} (rows : OpenRows relEnv language bound (premise :: premises)) :
    OpenRows relEnv language (nextBound bound premise) premises :=
  fun query inside => rows query (List.mem_append_right _ inside)

theorem OpenRows.body {relEnv : RelationEnv} {language : LanguageDef.Source} {bound : List String}
    {collection parameter : String} {body : Premise} {premises : List Premise}
    (rows : OpenRows relEnv language bound (.forAll collection parameter body :: premises)) :
    OpenRows relEnv language (scopeOf bound parameter) [body] :=
  fun query inside => rows query (List.mem_append_left _ (by simpa [openQueries, premiseOpenQueries] using inside))

theorem OpenRows.here {relEnv : RelationEnv} {language : LanguageDef.Source} {bound : List String} {relation : String}
    {arguments : List Pattern} {premises : List Premise}
    (rows : OpenRows relEnv language bound (.relationQuery relation arguments :: premises))
    (opened : ¬ (kindedRestsList arguments).all (fun pair => bound.contains pair.1) = true) :
    ∀ bindings : Bindings, DataOn bindings → (∀ x v, (x, v) ∈ bindings → x ∈ bound) →
      ∀ row ∈ queryRows relEnv language relation (arguments.map (applyBindings bindings)),
      ∀ found, MatchArgsRel arguments row found →
        (∀ name ∈ bound, ∀ value, (name, value) ∈ found → value = lookupOrFvar bindings name) →
        isDataList row = true :=
  rows ⟨relation, arguments, bound⟩
    (List.mem_append_left _ (by rw [premiseOpenQueries, ite_eq_right opened]; exact List.mem_singleton_self _))

/-- **The built-in equality, its left side a name bound before it, answers data wherever its arguments match**, in
every relation environment whose own rows for it are data: the echo of the right side matches only when it is the
left side's value, a datum. -/
theorem openRows_eq {relEnv : RelationEnv} {language : LanguageDef.Source}
    (own : ∀ asked row, row ∈ relEnv.tuples "eq" asked → isDataList row = true) {bound : List String}
    {name : String} (named : name ∈ bound) (other : Pattern) :
    OpenRows relEnv language bound [.relationQuery "eq" [.fvar name, other]] := by
  intro query inside bindings data _ row offered found matched agree
  simp only [openQueries, premiseOpenQueries, List.append_nil] at inside
  split at inside
  · exact absurd inside List.not_mem_nil
  · rw [List.mem_singleton] at inside
    subst inside
    simp only [queryRows, builtinRelationTuples, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at offered
    rcases offered with (rfl | rfl) | answered
    · have left := Instantiation.lookupOrFvar_data data name
      simp only [lookupOrFvar] at left
      simp [isDataList, left]
    · cases matched with
      | cons first _ merged =>
        cases first
        have inFound : (name, applyBindings bindings other) ∈ found :=
          List.mem_of_find?_eq_some (mergeBindings_subsumed_left merged (by simp))
        have same := agree name named _ inFound
        have right := Instantiation.lookupOrFvar_data data name
        rw [← same] at right
        simp [isDataList, right]
    · exact own _ row answered

open Mettapedia.OSLF.MeTTaIL.Engine (resolveFreshVarName) in
theorem resolve_iff (bindings : Bindings) (varName name : String) :
    resolveFreshVarName bindings varName = some name ↔ lookupOrFvar bindings varName = .fvar name := by
  simp only [resolveFreshVarName, Bindings.lookup, lookupOrFvar, applyBindings]
  cases bindings.find? (·.1 == varName) with
  | none => simp
  | some entry =>
      obtain ⟨key, value⟩ := entry
      cases value <;> simp

open Mettapedia.OSLF.MeTTaIL.Engine (premiseStepWithEnv_freshness_mem
  premiseStepWithEnv_freshness_check runCall_input) in
/-- **The evaluator passes a freshness condition** exactly when it holds, and keeps the bindings. -/
theorem fresh_mem {relEnv : RelationEnv} {language : LanguageDef.Source} {bindings result : Bindings}
    {condition : FreshnessCondition} :
    result ∈ premiseStepWithEnv relEnv language bindings (.freshness condition) ↔
      result = bindings ∧ FreshHolds bindings condition := by
  constructor
  · intro inside
    obtain ⟨name,resolved,checked⟩ := premiseStepWithEnv_freshness_check inside
    exact ⟨premiseStepWithEnv_freshness_mem inside, name,
      (resolve_iff bindings condition.varName name).mp resolved, checked⟩
  · rintro ⟨rfl, name, looked, checked⟩
    simp only [premiseStepWithEnv, runCall_input]
    rw [(resolve_iff result condition.varName name).mpr looked]
    simp only
    rw [ite_eq_left checked]
    exact List.mem_singleton_self _

/-- **The shape of a triple** (left side, right side, premises) whose instances are read off its bindings: the right
side carries no binder names, and the premises are read in their shapes from the left side's names. A name of the right
side that nothing binds stands for itself; a rest of the right side that is a vector rest of the left side is spliced
in by its list, and every other rest by the value of its name. Every rule the compiler accepts is one, and so is each
orientation of an equation it accepts. -/
structure TripleShape (left right : Pattern) (premises : List Premise) : Prop where
  rightCanonical : right.hasCanonicalBinderMetadata = true
  flows : ∃ last, Flows (vectorRests left) (bagRests left) (names left) premises last

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

/-! ## What premises state -/

theorem nextBound_step {bound : List String} {premise : Premise} {source target : Pattern}
    (endpoints : stepEndpoints premise = some (source, target)) : nextBound bound premise = bound ++ names target := by
  cases premise <;> simp_all [stepEndpoints, nextBound]

/-- What is bound at the end of premises read in their shapes is what they bind. -/
theorem Flows.last_eq :
    ∀ {settled : List String} {bags : List (String × CollType)} {bound : List String} {premises : List Premise}
      {last : List String}, Flows settled bags bound premises last → last = boundAfter bound premises
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .query _ flows => by
      simp only [boundAfter, nextBound]
      exact Flows.last_eq flows
  | _, _, _, _, _, .step endpoints _ _ _ flows => by
      rw [boundAfter, nextBound_step endpoints]
      exact Flows.last_eq flows
  | _, _, _, _, _, .fresh _ _ flows => by
      simp only [boundAfter, nextBound]
      exact Flows.last_eq flows
  | _, _, _, _, _, .forAll _ flows => by
      simp only [boundAfter, nextBound]
      exact Flows.last_eq flows

theorem premiseHolds_step {S : Pattern → Pattern → Prop} {sites : Pattern} {good : Bindings → Prop}
    {visible : List String} {bindings : Bindings} {premise : Premise} {source target : Pattern}
    (endpoints : stepEndpoints premise = some (source, target)) :
    PremiseHolds relEnv language S sites good visible bindings premise ↔
      ∃ instantiated, applyBindingsMoved? sites (restrict bindings visible) (stepDepth sites premise) source =
          some instantiated ∧ ∃ candidate, S instantiated candidate ∧
            ∃ found, MatchRel target candidate found ∧ BindingsValued found (lookupOrFvar bindings) := by
  cases premise <;> simp_all [stepEndpoints, PremiseHolds]

theorem PremiseHolds.mono {S S' : Pattern → Pattern → Prop} (wider : ∀ u v, S u v → S' u v) {sites : Pattern}
    {good good' : Bindings → Prop} (better : ∀ bindings, good bindings → good' bindings) :
    ∀ {visible : List String} {bindings : Bindings} (premise : Premise),
      PremiseHolds relEnv language S sites good visible bindings premise →
      PremiseHolds relEnv language S' sites good' visible bindings premise
  | _, _, .relationQuery _ _, holds => holds
  | _, _, .freshness _, holds => holds
  | _, _, .congruence _ _, holds => holds.imp fun _ found =>
      ⟨found.1, found.2.imp fun _ step => ⟨wider _ _ step.1, step.2⟩⟩
  | _, _, .scopedStep _, holds => holds.imp fun _ found =>
      ⟨found.1, found.2.imp fun _ step => ⟨wider _ _ step.1, step.2⟩⟩
  | _, _, .forAll _ _ body, ⟨kind, elements, looked, each⟩ => ⟨kind, elements, looked, fun element inside =>
      (each element inside).imp fun result found =>
        ⟨better result found.1, found.2.1, PremiseHolds.mono wider better body found.2.2⟩⟩

theorem Hold.mono {S S' : Pattern → Pattern → Prop} (wider : ∀ u v, S u v → S' u v) {sites : Pattern}
    {good good' : Bindings → Prop} (better : ∀ bindings, good bindings → good' bindings) {bindings : Bindings} :
    ∀ {bound : List String} (premises : List Premise),
      Hold relEnv language S sites good bindings bound premises →
        Hold relEnv language S' sites good' bindings bound premises
  | _, [], _ => trivial
  | _, premise :: premises, ⟨here, later⟩ =>
      ⟨PremiseHolds.mono wider better premise here, Hold.mono wider better premises later⟩

/-- A freshness condition depends only on the values of its name and of its term's names. -/
theorem freshHolds_agree {first second : Bindings} {condition : FreshnessCondition}
    (agree : ∀ name ∈ condition.varName :: names condition.term, lookupOrFvar first name = lookupOrFvar second name)
    (holds : FreshHolds first condition) : FreshHolds second condition := by
  obtain ⟨name, looked, checked⟩ := holds
  refine ⟨name, (agree _ List.mem_cons_self).symm.trans looked, ?_⟩
  rw [← MatchesAndInstances.instance_agree condition.term fun other inside =>
    agree other (List.mem_cons_of_mem _ inside)]
  exact checked

/-! ## A parameter bound to an element -/

theorem find?_filter_ne (bindings : Bindings) {parameter name : String} (differ : name ≠ parameter) :
    (bindings.filter (·.1 != parameter)).find? (·.1 == name) = bindings.find? (·.1 == name) := by
  induction bindings with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨key, value⟩ := entry
      by_cases keyIs : key = parameter
      · subst keyIs
        have notName : (key == name) = false := by simpa [beq_iff_eq] using fun same => differ same.symm
        simp [notName, ih]
      · have kept : (key != parameter) = true := by simpa using keyIs
        simp only [List.filter_cons, kept, ↓reduceIte, List.find?_cons, ih]

theorem find_bindParameter (bindings : Bindings) (parameter : String) (element : Pattern) (name : String) :
    (bindParameter bindings parameter element).find? (·.1 == name) =
      if name = parameter then some (parameter, element) else bindings.find? (·.1 == name) := by
  by_cases same : name = parameter
  · subst same
    simp [bindParameter]
  · have notHere : (parameter == name) = false := by simpa [beq_iff_eq] using fun h => same h.symm
    simp only [bindParameter, List.find?_cons, notHere, ite_eq_right same, find?_filter_ne bindings same]

theorem lookupOrFvar_bindParameter (bindings : Bindings) (parameter : String) (element : Pattern) (name : String) :
    lookupOrFvar (bindParameter bindings parameter element) name =
      if name = parameter then element else lookupOrFvar bindings name := by
  by_cases same : name = parameter
  · subst same
    simp [lookupOrFvar, applyBindings, find_bindParameter]
  · simp only [lookupOrFvar, applyBindings, find_bindParameter, ite_eq_right same]

theorem lookupOrFvar_of_lookup {bindings : Bindings} {name : String} {value : Pattern}
    (looked : bindings.lookup name = some value) : lookupOrFvar bindings name = value := by
  simp only [Bindings.lookup, Option.map_eq_some_iff] at looked
  obtain ⟨⟨key, value'⟩, found, rfl⟩ := looked
  simp [lookupOrFvar, applyBindings, found]

theorem lookup_of_lookupOrFvar {bindings : Bindings} {name : String} {kind : CollType} {elements : List Pattern}
    (looked : lookupOrFvar bindings name = .collection kind elements none) :
    bindings.lookup name = some (.collection kind elements none) := by
  simp [Bindings.lookup, CollectionMatching.find_of_lookup_collection looked]

theorem bindParameter_covers {bindings : Bindings} {bound : List String} (covered : Covers bindings bound)
    (parameter : String) (element : Pattern) :
    Covers (bindParameter bindings parameter element) (scopeOf bound parameter) := by
  intro name inside
  rw [find_bindParameter]
  split
  · exact ⟨element, by simp_all⟩
  · rename_i differ
    exact covered name ((mem_scopeOf.mp inside).resolve_left differ)

theorem bindParameter_data {bindings : Bindings} (values : DataOn bindings) (parameter : String) {element : Pattern}
    (data : isData element = true) : DataOn (bindParameter bindings parameter element) := by
  intro name value found
  rw [find_bindParameter] at found
  split at found
  · simp only [Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨-, rfl⟩ := found
    exact data
  · exact values name value found

/-- Binding a parameter keeps every rest settled but one of its name, which it shadows. -/
theorem bindParameter_settled {bindings : Bindings} {rests : List String} (settled : Settled bindings rests)
    (parameter : String) (element : Pattern) :
    Settled (bindParameter bindings parameter element) (rests.filter (· ≠ parameter)) := by
  intro rest inside
  obtain ⟨inRests, differ⟩ := List.mem_filter.mp inside
  rw [find_bindParameter, ite_eq_right (by simpa using differ)]
  exact settled rest inRests

theorem bindParameter_bags {bindings : Bindings} {bags : List (String × CollType)} (settled : BagSettled bindings bags)
    (parameter : String) (element : Pattern) :
    BagSettled (bindParameter bindings parameter element) (bags.filter (·.1 ≠ parameter)) := by
  intro pair inside
  obtain ⟨inBags, differ⟩ := List.mem_filter.mp inside
  rw [find_bindParameter, ite_eq_right (by simpa using differ)]
  exact settled pair inBags

theorem bindParameter_keys {bindings : Bindings} {bound : List String}
    (keys : ∀ x v, (x, v) ∈ bindings → x ∈ bound) (parameter : String) (element : Pattern) :
    ∀ x v, (x, v) ∈ bindParameter bindings parameter element → x ∈ scopeOf bound parameter := by
  intro x v inside
  simp only [bindParameter, List.mem_cons, Prod.mk.injEq, List.mem_filter] at inside
  rcases inside with ⟨rfl, -⟩ | ⟨inside, -⟩
  · exact mem_scopeOf.mpr (.inl rfl)
  · exact mem_scopeOf.mpr (.inr (keys x v inside))

/-! ## Premise witnesses -/

/-- **A step witness inside a premise witness**, at any depth of quantified premises. -/
inductive StepWithin : Witness → Witness → Prop
  | here {step : Witness} {candidate : Pattern} {matched result : Bindings} :
      StepWithin step (.premiseStep step candidate matched result)
  | forAll {step body : Witness} {bodies : List Witness} : body ∈ bodies → StepWithin step body →
      StepWithin step (.forAll bodies)

theorem StepWithin.lt : ∀ {step witness : Witness}, StepWithin step witness → sizeOf step < sizeOf witness
  | _, _, .here => by simp only [Witness.premiseStep.sizeOf_spec]; omega
  | _, _, .forAll inside within => by
      have inner := within.lt
      have member := List.sizeOf_lt_of_mem inside
      simp only [Witness.forAll.sizeOf_spec]
      omega

/-- A step a premise witnesses is smaller than the rule's witness around it. -/
theorem nested_lt {index : ℕ} {initial : Bindings} {witnesses : List Witness} {step : Witness}
    (inside : ∃ witness ∈ witnesses, StepWithin step witness) :
    sizeOf step < sizeOf (Witness.rule index initial witnesses) := by
  obtain ⟨witness, member, within⟩ := inside
  have inner := within.lt
  have below := List.sizeOf_lt_of_mem member
  simp only [Witness.rule.sizeOf_spec]
  omega

/-- **A witness of a premise the evaluator decides** is its result, which the evaluator offers. -/
theorem premiseValid_base {sites : Pattern} {bindings result : Bindings} {premise : Premise} {witness : Witness}
    (base : isBase premise = true) (valid : PremiseValid relEnv language sites bindings premise witness result) :
    witness = .base result ∧ result ∈ premiseStepWithEnv relEnv language bindings premise := by
  cases valid with
  | base _ found => exact ⟨rfl, found⟩
  | step endpoints _ _ _ _ => cases premise <;> simp_all [isBase, stepEndpoints]
  | forAll _ _ => simp [isBase] at base

/-- **A witness of a step premise** steps the source, instantiated by the capture convention at the premise's depth,
to a candidate that the target matches. -/
theorem premiseValid_step {sites : Pattern} {bindings result : Bindings} {premise : Premise} {source target : Pattern}
    {witness : Witness} (endpoints : stepEndpoints premise = some (source, target))
    (valid : PremiseValid relEnv language sites bindings premise witness result) :
    ∃ step candidate matched instantiated, witness = .premiseStep step candidate matched result ∧
      applyBindingsMoved? sites bindings (stepDepth sites premise) source = some instantiated ∧
      StepValid relEnv language instantiated step candidate ∧
      matched ∈ matchPattern target candidate ∧ mergeBindings bindings matched = some result := by
  cases valid with
  | base base _ => cases premise <;> simp_all [isBase, stepEndpoints]
  | step endpoints' moved stepped matched merged =>
      rw [endpoints] at endpoints'
      simp only [Option.some.injEq, Prod.mk.injEq] at endpoints'
      obtain ⟨rfl, rfl⟩ := endpoints'
      exact ⟨_, _, _, _, rfl, moved, stepped, matched, merged⟩
  | forAll _ _ => simp [stepEndpoints] at endpoints

/-- **A witness of a quantified premise** keeps the bindings and holds the body at each element. -/
theorem premiseValid_forAll {sites : Pattern} {bindings result : Bindings} {collection parameter : String}
    {body : Premise} {witness : Witness}
    (valid : PremiseValid relEnv language sites bindings (.forAll collection parameter body) witness result) :
    result = bindings ∧ ∃ bodies kind elements, witness = .forAll bodies ∧
      bindings.lookup collection = some (.collection kind elements none) ∧
      ForAllValid relEnv language (bodySites sites collection parameter) bindings parameter body elements bodies := by
  cases valid with
  | base base _ => simp [isBase] at base
  | step endpoints _ _ _ _ => simp [stepEndpoints] at endpoints
  | forAll looked each => exact ⟨rfl, _, _, _, rfl, looked, each⟩

theorem forAllValid_mem {sites : Pattern} {bindings : Bindings} {parameter : String} {body : Premise} :
    ∀ {elements : List Pattern} {bodies : List Witness},
      ForAllValid relEnv language sites bindings parameter body elements bodies → ∀ element ∈ elements,
        ∃ witness ∈ bodies, ∃ result,
          PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
  | _, _, .nil, _, inside => absurd inside List.not_mem_nil
  | _, _, .cons here later, element, inside => by
      rcases List.mem_cons.mp inside with rfl | inLater
      · exact ⟨_, List.mem_cons_self, _, here⟩
      · obtain ⟨witness, member, result, valid⟩ := forAllValid_mem later element inLater
        exact ⟨witness, List.mem_cons_of_mem _ member, result, valid⟩

theorem forAllValid_of {sites : Pattern} {bindings : Bindings} {parameter : String} {body : Premise} :
    ∀ {elements : List Pattern}, (∀ element ∈ elements, ∃ witness result,
      PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result) →
      ∃ bodies, ForAllValid relEnv language sites bindings parameter body elements bodies
  | [], _ => ⟨[], .nil⟩
  | element :: elements, each => by
      obtain ⟨witness, result, here⟩ := each element List.mem_cons_self
      obtain ⟨bodies, later⟩ := forAllValid_of fun other inside => each other (List.mem_cons_of_mem _ inside)
      exact ⟨witness :: bodies, .cons here later⟩

theorem forAllValid_bodies {sites : Pattern} {bindings : Bindings} {parameter : String} {body : Premise} :
    ∀ {elements : List Pattern} {bodies : List Witness},
      ForAllValid relEnv language sites bindings parameter body elements bodies → ∀ witness ∈ bodies,
        ∃ element result,
          PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
  | _, _, .nil, _, inside => absurd inside List.not_mem_nil
  | _, _, .cons here later, witness, inside => by
      rcases List.mem_cons.mp inside with rfl | inLater
      · exact ⟨_, _, here⟩
      · exact forAllValid_bodies later witness inLater

theorem premisesValid_mem {sites : Pattern} :
    ∀ {initial : Bindings} {premises : List Premise} {witnesses : List Witness} {final : Bindings},
      PremisesValid relEnv language sites initial premises witnesses final → ∀ witness ∈ witnesses,
        ∃ bindings premise result, PremiseValid relEnv language sites bindings premise witness result
  | _, [], _, _, valid, _, inside => by
      cases valid
      exact absurd inside List.not_mem_nil
  | _, _ :: _, _, _, valid, witness, inside => by
      cases valid with
      | cons first rest =>
          rcases List.mem_cons.mp inside with rfl | inRest
          · exact ⟨_, _, _, first⟩
          · exact premisesValid_mem rest witness inRest

/-- **A step within a valid premise witness is a valid step witness.** -/
theorem premiseValid_within {step : Witness} :
    ∀ {witness : Witness}, StepWithin step witness → ∀ {sites : Pattern} {bindings result : Bindings}
      {premise : Premise}, PremiseValid relEnv language sites bindings premise witness result →
      ∃ u v, StepValid relEnv language u step v
  | _, .here, _, _, _, _, valid => by
      cases valid with
      | step _ _ stepped _ _ => exact ⟨_, _, stepped⟩
  | _, .forAll inside within, _, _, _, _, valid => by
      cases valid with
      | forAll _ each =>
          obtain ⟨_, _, bodyValid⟩ := forAllValid_bodies each _ inside
          exact premiseValid_within within bodyValid

theorem stepWithin_valid {sites : Pattern} {initial final : Bindings} {premises : List Premise}
    {witnesses : List Witness} (passed : PremisesValid relEnv language sites initial premises witnesses final)
    {step : Witness} (inside : ∃ witness ∈ witnesses, StepWithin step witness) :
    ∃ u v, StepValid relEnv language u step v := by
  obtain ⟨witness, member, within⟩ := inside
  obtain ⟨_, _, _, valid⟩ := premisesValid_mem passed witness member
  exact premiseValid_within within valid

/-! ## Splices that close -/

/-- **A premise only adds bindings.** -/
theorem premiseValid_extends {sites : Pattern} {bindings result : Bindings} {premise : Premise} {witness : Witness}
    (valid : PremiseValid relEnv language sites bindings premise witness result) : BindingsExtends bindings result := by
  cases valid with
  | base base member =>
      cases premise with
      | freshness condition =>
          obtain ⟨rfl, -⟩ := (fresh_mem (relEnv := relEnv) (language := language)).mp member
          exact extends_refl _
      | relationQuery relation arguments =>
          obtain ⟨_, _, _, _, merged⟩ := mem_query.mp member
          exact fun _ _ held => mergeBindings_subsumed_left merged held
      | congruence _ _ => simp [isBase] at base
      | scopedStep _ => simp [isBase] at base
      | forAll _ _ _ => simp [isBase] at base
  | step _ _ _ _ merged => exact fun _ _ held => mergeBindings_subsumed_left merged held
  | forAll _ _ => exact extends_refl _

/-- **Premises only add bindings.** -/
theorem premisesValid_extends {sites : Pattern} :
    ∀ {initial : Bindings} {premises : List Premise} {witnesses : List Witness} {final : Bindings},
      PremisesValid relEnv language sites initial premises witnesses final → BindingsExtends initial final
  | _, [], _, _, valid => by
      cases valid
      exact extends_refl _
  | _, _ :: _, _, _, valid => by
      cases valid with
      | cons first rest => exact extends_trans (premiseValid_extends first) (premisesValid_extends rest)

/-- **The bindings premise witnesses end with**, from the bindings before the first: the witness of a base or a step
premise records its result, and a quantified premise keeps the bindings. -/
def finalOf : Bindings → List Witness → Bindings
  | bindings, [] => bindings
  | _, .base result :: witnesses => finalOf result witnesses
  | _, .premiseStep _ _ _ result :: witnesses => finalOf result witnesses
  | bindings, .forAll _ :: witnesses => finalOf bindings witnesses
  | bindings, .rule _ _ _ :: witnesses => finalOf bindings witnesses

theorem premisesValid_finalOf {sites : Pattern} :
    ∀ {initial : Bindings} {premises : List Premise} {witnesses : List Witness} {final : Bindings},
      PremisesValid relEnv language sites initial premises witnesses final → finalOf initial witnesses = final
  | _, [], _, _, valid => by
      cases valid
      rfl
  | _, _ :: _, _, _, valid => by
      cases valid with
      | cons first rest =>
          rw [← premisesValid_finalOf rest]
          cases first <;> rfl

/-- **Whether bindings bind each name of a list to a closed collection of the kind paired with it.** -/
def bagsSettled (bindings : Bindings) (pairs : List (String × CollType)) : Bool :=
  pairs.all fun pair => match bindings.find? (·.1 == pair.1) with
    | some (_, .collection kind _ none) => decide (kind = pair.2)
    | _ => false

theorem bagsSettled_iff {bindings : Bindings} {pairs : List (String × CollType)} :
    bagsSettled bindings pairs = true ↔ BagSettled bindings pairs := by
  simp only [bagsSettled, List.all_eq_true, BagSettled]
  refine forall_congr' fun pair => imp_congr_right fun _ => ?_
  cases found : bindings.find? (·.1 == pair.1) with
  | none => simp
  | some entry =>
      obtain ⟨key, value⟩ := entry
      have same : key = pair.1 := by simpa using List.find?_some found
      subst same
      rcases value with _ | _ | _ | _ | _ | _ | ⟨kind, tail, _ | rest⟩ <;> simp

instance (bindings : Bindings) (pairs : List (String × CollType)) : Decidable (BagSettled bindings pairs) :=
  decidable_of_iff _ bagsSettled_iff

mutual
  /-- **Whether a step witness closes its splices**: its rule's instance binds every rest of the rule's right side to a
  closed collection of the rest's kind, at the bindings its premise witnesses end with, and every step its premises take
  closes its own. -/
  def closes (language : LanguageDef.Source) : Witness → Bool
    | .rule index initial witnesses =>
        (match language.rewrites[index]? with
          | some rule => bagsSettled (finalOf initial witnesses) (kindedRests rule.right)
          | none => false) && premisesClose language witnesses
    | _ => false

  /-- Whether every step some premise witnesses take closes its splices. -/
  def premisesClose (language : LanguageDef.Source) : List Witness → Bool
    | [] => true
    | witness :: witnesses => premiseCloses language witness && premisesClose language witnesses

  /-- Whether every step a premise witness takes closes its splices. -/
  def premiseCloses (language : LanguageDef.Source) : Witness → Bool
    | .base _ => true
    | .premiseStep step _ _ _ => closes language step
    | .forAll bodies => premisesClose language bodies
    | .rule _ _ _ => false
end

theorem premisesClose_iff : ∀ {witnesses : List Witness},
    premisesClose language witnesses = true ↔ ∀ witness ∈ witnesses, premiseCloses language witness = true
  | [] => by simp [premisesClose]
  | witness :: witnesses => by simp [premisesClose, premisesClose_iff (witnesses := witnesses)]

/-- A step within a premise witness whose steps close their splices closes its own. -/
theorem closes_within {step : Witness} :
    ∀ {witness : Witness}, StepWithin step witness → premiseCloses language witness = true →
      closes language step = true
  | _, .here, closed => by simpa [premiseCloses] using closed
  | _, .forAll inside within, closed => by
      simp only [premiseCloses] at closed
      exact closes_within within (premisesClose_iff.mp closed _ inside)

/-- A valid premise witness whose steps close their splices closes them. -/
theorem premiseCloses_of_valid (witness : Witness) {sites : Pattern} {bindings result : Bindings}
    {premise : Premise} (valid : PremiseValid relEnv language sites bindings premise witness result)
    (each : ∀ step, StepWithin step witness → closes language step = true) : premiseCloses language witness = true := by
  suffices every : ∀ (n : ℕ) (witness : Witness) {sites : Pattern} {bindings result : Bindings} {premise : Premise},
      sizeOf witness < n → PremiseValid relEnv language sites bindings premise witness result →
      (∀ step, StepWithin step witness → closes language step = true) → premiseCloses language witness = true from
    every _ witness (Nat.lt_succ_self _) valid each
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ small => absurd small (Nat.not_lt_zero _)
  | succ n ih =>
      intro witness sites bindings result premise small valid each
      cases witness with
      | base _ => simp [premiseCloses]
      | premiseStep step _ _ _ => simpa [premiseCloses] using each step .here
      | forAll bodies =>
          cases valid with
          | forAll _ forAllValid =>
              simp only [premiseCloses]
              refine premisesClose_iff.mpr fun body inside => ?_
              obtain ⟨_, _, bodyValid⟩ := forAllValid_bodies forAllValid body inside
              have below := List.sizeOf_lt_of_mem inside
              simp only [Witness.forAll.sizeOf_spec] at small
              exact ih body (by omega) bodyValid fun step within => each step (.forAll inside within)
      | rule _ _ _ => cases valid

/-- **A rule's witness closes its splices** exactly when its instance binds every rest of the rule's right side to a
closed collection of the rest's kind, and every step its premises take closes its own. -/
theorem closes_rule_iff {index : ℕ} {rule : RewriteRule} {initial final : Bindings} {witnesses : List Witness}
    (found : language.rewrites[index]? = some rule)
    (passed : PremisesValid relEnv language (captureSitesOf rule.left rule.premises) initial rule.premises witnesses
      final) :
    closes language (.rule index initial witnesses) = true ↔
      BagSettled final (kindedRests rule.right) ∧
        ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) → closes language step = true := by
  simp only [closes, found, premisesValid_finalOf passed, Bool.and_eq_true, bagsSettled_iff, premisesClose_iff]
  constructor
  · rintro ⟨top, each⟩
    exact ⟨top, fun step ⟨witness, member, within⟩ => closes_within within (each witness member)⟩
  · rintro ⟨top, each⟩
    refine ⟨top, fun witness member => ?_⟩
    obtain ⟨_, _, _, valid⟩ := premisesValid_mem passed witness member
    exact premiseCloses_of_valid witness valid fun step within => each step ⟨witness, member, within⟩

variable (relEnv language) in
/-- **The splices of the steps from a source close**: every reference step from it closes them, its rule's instance
binding every rest of the rule's right side to a closed collection of the rest's kind, and so does every step its
premises take. -/
def SplicesClose (s : Pattern) : Prop :=
  ∀ witness t, StepValid relEnv language s witness t → closes language witness = true

variable (relEnv language) in
/-- **The instances of a triple at a source close their splices**: each binds every rest of the right side to a closed
collection of the rest's kind. -/
def TripleCloses (left right : Pattern) (premises : List Premise) (s : Pattern) : Prop :=
  ∀ initial final witnesses, MatchRel left s initial →
    PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final →
    BagSettled final (kindedRests right)

/-- **A triple whose right rests are rests of its left side of the same kind closes its splices**, at every source:
matching binds the left side's rests to closed collections of their kinds, and premises only add bindings. -/
theorem tripleCloses_of_within {left right : Pattern} {premises : List Premise}
    (within : ∀ pair ∈ kindedRests right, pair ∈ kindedRests left) (s : Pattern) :
    TripleCloses relEnv language left right premises s := by
  intro _ _ _ matched passed pair inside
  obtain ⟨-, settled, bags⟩ := MatchesAndInstances.match_binds left matched
  exact ((bagSettled_kindedRests.mpr ⟨settled, bags⟩).extends_ (premisesValid_extends passed)) pair
    (within pair inside)

/-- **A language whose right rests are rests of its left sides of the same kind closes its splices at every
source.** -/
theorem splicesClose_of_within
    (within : ∀ rule ∈ language.rewrites, ∀ pair ∈ kindedRests rule.right, pair ∈ kindedRests rule.left)
    (s : Pattern) :
    SplicesClose relEnv language s := by
  suffices every : ∀ (n : ℕ) {witness : Witness} {s t : Pattern}, sizeOf witness < n →
      StepValid relEnv language s witness t → closes language witness = true by
    intro witness t valid
    exact every _ (Nat.lt_succ_self _) valid
  intro n
  induction n with
  | zero => exact fun small => absurd small (Nat.not_lt_zero _)
  | succ n ih =>
      intro witness s t small valid
      cases valid with
      | rule found matched passed _reduced =>
          rename_i index rule initial final witnesses
          obtain ⟨_, vectors, bags⟩ := ReferenceRestMatching.matchRule_binds matched
          have leftSettled := bagSettled_kindedRests.mpr ⟨vectors, bags⟩
          have finalSettled := leftSettled.extends_ (premisesValid_extends passed)
          refine (closes_rule_iff found passed).mpr ⟨fun pair inside =>
            finalSettled pair (within rule (List.mem_iff_getElem?.mpr ⟨index, found⟩) pair inside),
            fun step inside => ?_⟩
          obtain ⟨u, v, stepped⟩ := stepWithin_valid passed inside
          exact ih (by have := nested_lt (index := index) (initial := initial) inside; omega) stepped

/-! ## What the witnesses establish -/

/-- The names a query binds are the names of its arguments. -/
theorem arguments_keys : ∀ {arguments values : List Pattern} {seed extension : Bindings},
    extension ∈ matchRelationArgs seed arguments values → ∀ x v, (x, v) ∈ extension → x ∈ namesList arguments
  | [], [], _, _, matched, x, v, inside => by
      simp only [matchRelationArgs, List.mem_singleton] at matched
      subst matched
      exact absurd inside List.not_mem_nil
  | [], _ :: _, _, _, matched, _, _, _ => by simp [matchRelationArgs] at matched
  | _ :: _, [], _, _, matched, _, _, _ => by simp [matchRelationArgs] at matched
  | argument :: rest, value :: values, seed, extension, matched, x, v, inside => by
      simp only [matchRelationArgs, List.mem_flatMap] at matched
      obtain ⟨head, headMatched, remaining⟩ := matched
      split at remaining
      · simp at remaining
      · rename_i extended merged
        obtain ⟨tail, tailMatched, combined⟩ := List.mem_filterMap.mp remaining
        rcases List.mem_append.mp
            (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members combined inside) with inHead | inTail
        · simp only [namesList, List.mem_append]
          refine .inl ?_
          cases argument with
          | fvar name =>
              simp only [matchRelationArgument] at headMatched
              split at headMatched
              · split at headMatched
                · simp only [List.mem_singleton] at headMatched
                  subst headMatched
                  exact absurd inHead List.not_mem_nil
                · exact absurd headMatched List.not_mem_nil
              · simp only [List.mem_singleton] at headMatched
                subst headMatched
                simp only [List.mem_singleton, Prod.mk.injEq] at inHead
                simp [names, inHead.1]
          | _ =>
              simp only [matchRelationArgument] at headMatched
              exact (MatchesAndInstances.match_functional _ (matchPattern_sound headMatched)).2 x v inHead
        · simp only [namesList, List.mem_append]
          exact .inr (arguments_keys tailMatched x v inTail)

theorem extends_single {name : String} {value : Pattern} {upper : Bindings}
    (found : upper.find? (·.1 == name) = some (name, value)) : BindingsExtends [(name, value)] upper := by
  intro x v inside
  have same : name = x ∧ value = v := by
    by_cases named : name = x
    · subst named
      simpa using inside
    · have differ : (name == x) = false := by simpa using named
      simp [differ] at inside
  obtain ⟨rfl, rfl⟩ := same
  exact found

/-- Bindings that find each of their entries, below other bindings, take their values there. -/
theorem valued_of_extends {found upper : Bindings} (functional : MatchesAndInstances.Functional found)
    (below : BindingsExtends found upper) : BindingsValued found (lookupOrFvar upper) := by
  intro x v inside
  simp [lookupOrFvar, applyBindings, below x v (functional x v inside)]

/-- **What the engine finds for a query is a match of its arguments** against the row, below any bindings above the
seed and what was found. A name bound before the query is compared by the engine and matched here. -/
theorem relationArgs_match : ∀ {arguments values : List Pattern} {seed extension upper : Bindings},
    extension ∈ matchRelationArgs seed arguments values → BindingsExtends seed upper →
    BindingsExtends extension upper → ∃ found, MatchArgsRel arguments values found ∧ BindingsExtends found upper
  | [], [], _, _, _, _, _, _ => ⟨[], .nil, fun _ _ found => by simp at found⟩
  | [], _ :: _, _, _, _, matched, _, _ => by simp [matchRelationArgs] at matched
  | _ :: _, [], _, _, _, matched, _, _ => by simp [matchRelationArgs] at matched
  | argument :: rest, value :: values, seed, extension, upper, matched, seedBelow, below => by
      simp only [matchRelationArgs, List.mem_flatMap] at matched
      obtain ⟨head, headMatched, remaining⟩ := matched
      split at remaining
      · simp at remaining
      · rename_i extended merged
        obtain ⟨tail, tailMatched, combined⟩ := List.mem_filterMap.mp remaining
        have headBelow : BindingsExtends head upper :=
          fun name held found => below name held (mergeBindings_subsumed_left combined found)
        have tailBelow : BindingsExtends tail upper :=
          fun name held found => below name held (mergeBindings_subsumed_right combined found)
        obtain ⟨others, othersMatched, othersBelow⟩ :=
          relationArgs_match tailMatched (extends_merge merged seedBelow headBelow) tailBelow
        obtain ⟨first, firstMatched, firstBelow⟩ :
            ∃ first, MatchRel argument value first ∧ BindingsExtends first upper := by
          cases argument with
          | fvar name =>
            refine ⟨[(name, value)], .fvar, extends_single ?_⟩
            simp only [matchRelationArgument, Bindings.lookup] at headMatched
            cases held : seed.find? (·.1 == name) with
            | none =>
              simp only [held, Option.map_none, List.mem_singleton] at headMatched
              subst headMatched
              exact headBelow name value (by simp)
            | some entry =>
              simp only [held, Option.map_some] at headMatched
              split at headMatched
              · rename_i same
                rw [find_named held] at held
                rw [← same]
                exact seedBelow name _ held
              · simp at headMatched
          | _ =>
            simp only [matchRelationArgument] at headMatched
            exact ⟨head, matchPattern_sound headMatched, headBelow⟩
        have firstFunctional := (MatchesAndInstances.match_functional argument firstMatched).1
        have othersFunctional := (MatchesAndInstances.matchList_functional rest othersMatched).1
        obtain ⟨found, ok, -⟩ := mergeBindings_some_of_valued first others (lookupOrFvar upper)
          (valued_of_extends firstFunctional firstBelow) (valued_of_extends othersFunctional othersBelow)
        refine ⟨found, .cons firstMatched othersMatched ok, fun x v inside => ?_⟩
        rcases MatchesAndInstances.mem_of_mergeBindings ok (List.mem_of_find?_eq_some inside) with inFirst | inOthers
        · exact firstBelow x v (firstFunctional x v inFirst)
        · exact othersBelow x v (othersFunctional x v inOthers)

/-- What the engine finds for a query against a row of data is data. -/
theorem relationArgs_data : ∀ {arguments values : List Pattern} {seed extension : Bindings},
    isDataList values = true → extension ∈ matchRelationArgs seed arguments values → DataOn extension
  | [], [], _, _, _, matched => by
      simp only [matchRelationArgs, List.mem_singleton] at matched
      subst matched
      intro _ _ found
      simp at found
  | [], _ :: _, _, _, _, matched => by simp [matchRelationArgs] at matched
  | _ :: _, [], _, _, _, matched => by simp [matchRelationArgs] at matched
  | argument :: rest, value :: values, seed, extension, data, matched => by
      simp only [isDataList, Bool.and_eq_true] at data
      simp only [matchRelationArgs, List.mem_flatMap] at matched
      obtain ⟨head, headMatched, remaining⟩ := matched
      split at remaining
      · simp at remaining
      · obtain ⟨tail, tailMatched, combined⟩ := List.mem_filterMap.mp remaining
        refine DataOn.merge combined ?_ (relationArgs_data data.2 tailMatched)
        cases argument with
        | fvar name =>
          simp only [matchRelationArgument, Bindings.lookup] at headMatched
          cases held : seed.find? (·.1 == name) with
          | none =>
            simp only [held, Option.map_none, List.mem_singleton] at headMatched
            subst headMatched
            exact dataOn_single data.1
          | some entry =>
            simp only [held, Option.map_some] at headMatched
            split at headMatched
            · simp only [List.mem_singleton] at headMatched
              subst headMatched
              intro _ _ found
              simp at found
            · simp at headMatched
        | _ =>
          simp only [matchRelationArgument] at headMatched
          exact MatchesAndInstances.match_data _ data.1 (matchPattern_sound headMatched)

/-- **A match of a query's arguments against a row is found by the engine**, at a seed that agrees with the match's
values. -/
theorem relationArgs_complete (witness : Bindings) : ∀ {arguments values : List Pattern} {found seed : Bindings},
    MatchArgsRel arguments values found → BindingsValued found (lookupOrFvar witness) →
    BindingsValued seed (lookupOrFvar witness) →
    ∃ extension ∈ matchRelationArgs seed arguments values, BindingsValued extension (lookupOrFvar witness)
  | [], _, _, _, matched, _, _ => by
      cases matched
      exact ⟨[], by simp [matchRelationArgs], fun _ _ member => nomatch member⟩
  | argument :: rest, _, _, seed, matched, foundValued, valued => by
      cases matched with
      | @cons _ value firstFound _ _ othersFound _ firstMatched othersMatched merged =>
        have firstValued : BindingsValued firstFound (lookupOrFvar witness) := fun x v inside =>
          foundValued x v (List.mem_of_find?_eq_some (mergeBindings_subsumed_left merged
            ((MatchesAndInstances.match_functional argument firstMatched).1 x v inside)))
        have othersValued : BindingsValued othersFound (lookupOrFvar witness) := fun x v inside =>
          foundValued x v (List.mem_of_find?_eq_some (mergeBindings_subsumed_right merged
            ((MatchesAndInstances.matchList_functional rest othersMatched).1 x v inside)))
        obtain ⟨head, headIn, headValued⟩ : ∃ head ∈ matchRelationArgument seed argument value,
            BindingsValued head (lookupOrFvar witness) := by
          cases argument with
          | fvar name =>
            cases firstMatched
            have same : value = lookupOrFvar witness name := firstValued name value List.mem_cons_self
            cases held : seed.find? (·.1 == name) with
            | none => exact ⟨[(name, value)], by simp [matchRelationArgument, Bindings.lookup, held], firstValued⟩
            | some entry =>
              have entryValued : entry.2 = lookupOrFvar witness name :=
                valued name entry.2 (List.mem_of_find?_eq_some (held.trans (congrArg some (find_named held))))
              exact ⟨[], by simp [matchRelationArgument, Bindings.lookup, held, entryValued.trans same.symm],
                fun _ _ member => nomatch member⟩
          | _ =>
            exact ⟨firstFound, by simpa only [matchRelationArgument] using matchPattern_iff_matchRel.mpr firstMatched,
              firstValued⟩
        obtain ⟨extended, extendedOk, extendedValued⟩ := mergeBindings_some_of_valued seed head _ valued headValued
        obtain ⟨tail, tailIn, tailValued⟩ := relationArgs_complete witness othersMatched othersValued extendedValued
        obtain ⟨combined, joined, combinedValued⟩ := mergeBindings_some_of_valued head tail _ headValued tailValued
        refine ⟨combined, ?_, combinedValued⟩
        simp only [matchRelationArgs, List.mem_flatMap]
        refine ⟨head, headIn, ?_⟩
        simp only [extendedOk, List.mem_filterMap]
        exact ⟨tail, tailIn, joined⟩

/-- **What a match settles, bindings that read its names as it found them settle too.** -/
theorem bagSettled_of_valued {found witness : Bindings} {pairs : List (String × CollType)}
    (settled : BagSettled found pairs) (valued : BindingsValued found (lookupOrFvar witness)) :
    BagSettled witness pairs := by
  intro pair inside
  obtain ⟨tail, foundAt⟩ := settled pair inside
  exact ⟨tail, CollectionMatching.find_of_lookup_collection (valued _ _ (List.mem_of_find?_eq_some foundAt)).symm⟩

/-- **What the premises' witnesses establish holds**, for any relation `S` holding of the steps they witness. -/
theorem premises_sound (dataRows : DataRows relEnv language)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    {rests : List String} {bags : List (String × CollType)} {bound last : List String} {premises : List Premise}
    (flows : Flows rests bags bound premises last) {sites : Pattern} : OpenRows relEnv language bound premises →
    ∀ {seed final : Bindings} {witnesses : List Witness},
      (∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
        ∀ u v, StepValid relEnv language u step v → S u v) →
      Covers seed bound → (∀ x v, (x, v) ∈ seed → x ∈ bound) → DataOn seed → Settled seed rests →
      BagSettled seed bags →
      PremisesValid relEnv language sites seed premises witnesses final →
      BindingsExtends seed final ∧ Covers final last ∧ (∀ x v, (x, v) ∈ final → x ∈ last) ∧ DataOn final ∧
        Hold relEnv language S sites DataOn final bound premises := by
  induction flows generalizing sites with
  | nil =>
    intro _ seed final witnesses _ covered keys values _ _ found
    cases found
    exact ⟨extends_refl _, covered, keys, values, trivial⟩
  | @query _ _ bound last relation arguments premises canonical _ ih =>
    intro rows seed final witnesses nested covered keys values settled bagsSettled found
    cases found with
    | @cons _ _ next _ _ _ witness rest head tail =>
      obtain ⟨rfl, asked⟩ := premiseValid_base rfl head
      obtain ⟨row, offered, extension, matched, merged⟩ := mem_query.mp asked
      have seedNext : BindingsExtends seed next := fun _ _ held => mergeBindings_subsumed_left merged held
      have extensionNext : BindingsExtends extension next := fun _ _ held => mergeBindings_subsumed_right merged held
      obtain ⟨found, foundMatched, foundNext⟩ := relationArgs_match matched seedNext extensionNext
      have rowData : isDataList row = true := by
        by_cases closed : (kindedRestsList arguments).all (fun pair => bound.contains pair.1) = true
        · have restsSeed := bagSettled_kindedRestsList.mp (bagSettled_of_match covered seedNext foundNext
            (bagSettled_kindedRestsList.mpr ⟨(MatchesAndInstances.matchList_binds arguments foundMatched).2.1,
              (MatchesAndInstances.matchList_binds arguments foundMatched).2.2⟩)
            fun pair inside => by simpa using List.all_eq_true.mp closed pair inside)
          exact dataRows relation _ row offered (MatchesAndInstances.instanceList_data values arguments canonical
            restsSeed.1 restsSeed.2)
        · refine rows.here closed seed values keys row offered found foundMatched fun name named value inside => ?_
          obtain ⟨other, seedFound⟩ := covered name named
          have atNext := foundNext name value
            ((MatchesAndInstances.matchList_functional arguments foundMatched).1 name value inside)
          rw [seedNext name other seedFound] at atNext
          obtain rfl : other = value := by simpa using atNext
          simp [lookupOrFvar, applyBindings, seedFound]
      have nextCovered : Covers next (bound ++ namesList arguments) := by
        intro name member
        rcases List.mem_append.mp member with before | here
        · exact covers_extends covered seedNext name before
        · exact covers_extends (MatchesAndInstances.matchList_binds arguments foundMatched).1 foundNext name here
      have nextKeys : ∀ x v, (x, v) ∈ next → x ∈ bound ++ namesList arguments := by
        intro x v inside
        rcases List.mem_append.mp
            (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged inside) with inSeed | inExtension
        · exact List.mem_append_left _ (keys x v inSeed)
        · exact List.mem_append_right _ (arguments_keys matched x v inExtension)
      obtain ⟨nextFinal, finalCovered, finalKeys, finalData, hold⟩ := ih rows.tail
        (fun step ⟨w, inside, within⟩ => nested step ⟨w, List.mem_cons_of_mem _ inside, within⟩) nextCovered
        nextKeys (DataOn.merge merged values (relationArgs_data rowData matched)) (settled.extends_ seedNext)
        (fun pair inside => (List.mem_append.mp inside).elim (bagsSettled.extends_ seedNext pair)
          ((bagSettled_kindedRestsList.mpr ⟨(MatchesAndInstances.matchList_binds arguments foundMatched).2.1,
            (MatchesAndInstances.matchList_binds arguments foundMatched).2.2⟩).extends_ foundNext pair)) tail
      have seedFinal := extends_trans seedNext nextFinal
      refine ⟨seedFinal, finalCovered, finalKeys, finalData, ⟨row, ?_, found, foundMatched, ?_⟩, hold⟩
      · rw [MatchesAndInstances.instanceList_agree arguments
          fun name _ =>
            (lookupOrFvar_point keys (fun _ member => lookup_of_extends covered seedFinal member) name).symm]
        exact offered
      · exact valued_of_extends (MatchesAndInstances.matchList_functional arguments foundMatched).1
          (extends_trans foundNext nextFinal)
  | @step _ _ bound last premise source target premises endpoints sourceCanonical restsSettled bagsWithin _ ih =>
    intro rows seed final witnesses nested covered keys values settled bagsSettled found
    cases found with
    | @cons _ _ next _ _ _ witness rest head tail =>
      obtain ⟨step, candidate, matched, instantiated, rfl, moved, stepped, matchedIn, merged⟩ :=
        premiseValid_step endpoints head
      have seedNext := fun name value held => mergeBindings_subsumed_left merged (x := name) (v := value) held
      have matchedNext : BindingsExtends matched next := fun _ _ held => mergeBindings_subsumed_right merged held
      have sourceData : isData instantiated = true :=
        Instantiation.moved_instance_data values sites _ source sourceCanonical
          (fun rest inside => (restsSettled rest inside).elim (settled rest) (bagsSettled (rest, .vec)))
          (fun pair inside => bagsSettled pair (bagsWithin pair inside)) moved
      have related' := nested step ⟨_, List.mem_cons_self, .here⟩ _ _ stepped
      have candidateData := keeps _ _ sourceData related'
      have related := matchPattern_sound matchedIn
      obtain ⟨targetCovered, -, -⟩ := MatchesAndInstances.match_binds target related
      have nextCovered : Covers next (bound ++ names target) := by
        intro name member
        rcases List.mem_append.mp member with before | here
        · exact covers_extends covered seedNext name before
        · exact covers_extends targetCovered matchedNext name here
      have nextKeys : ∀ x v, (x, v) ∈ next → x ∈ bound ++ names target := by
        intro x v inside
        rcases List.mem_append.mp
            (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged inside) with inSeed | inFound
        · exact List.mem_append_left _ (keys x v inSeed)
        · exact List.mem_append_right _ ((MatchesAndInstances.match_functional target related).2 x v inFound)
      obtain ⟨nextFinal, finalCovered, finalKeys, finalData, hold⟩ :=
        ih (by rw [← nextBound_step endpoints]; exact rows.tail)
        (fun step' ⟨w, inside, within⟩ => nested step' ⟨w, List.mem_cons_of_mem _ inside, within⟩) nextCovered
        nextKeys (DataOn.merge merged values (MatchesAndInstances.match_data target candidateData related))
        (settled.extends_ seedNext) (fun pair inside => (List.mem_append.mp inside).elim
          (bagsSettled.extends_ seedNext pair) ((bagSettled_kindedRests.mpr
            ⟨(MatchesAndInstances.match_binds target related).2.1,
              (MatchesAndInstances.match_binds target related).2.2⟩).extends_ matchedNext pair)) tail
      have seedFinal := extends_trans seedNext nextFinal
      have sourceIs : applyBindingsMoved? sites (restrict final bound) (stepDepth sites premise) source =
          applyBindingsMoved? sites seed (stepDepth sites premise) source :=
        Instantiation.applyBindingsMoved?_agree sites _ source fun name _ =>
          (lookupOrFvar_point keys (fun _ member => lookup_of_extends covered seedFinal member) name).symm
      refine ⟨seedFinal, finalCovered, finalKeys, finalData, (premiseHolds_step endpoints).mpr
        ⟨instantiated, sourceIs.trans moved, candidate, related', matched, related,
          valued_of_extends (MatchesAndInstances.match_functional target related).1
            (extends_trans matchedNext nextFinal)⟩, ?_⟩
      rw [nextBound_step endpoints]
      exact hold
  | @fresh _ _ bound last condition premises _ _ _ ih =>
    intro rows seed final witnesses nested covered keys values settled bagsSettled found
    cases found with
    | @cons _ _ next _ _ _ witness rest head tail =>
      obtain ⟨rfl, offered⟩ := premiseValid_base rfl head
      obtain ⟨rfl, holds⟩ := fresh_mem.mp offered
      obtain ⟨seedFinal, finalCovered, finalKeys, finalData, hold⟩ := ih rows.tail
        (fun step ⟨w, inside, within⟩ => nested step ⟨w, List.mem_cons_of_mem _ inside, within⟩) covered keys
        values settled bagsSettled tail
      refine ⟨seedFinal, finalCovered, finalKeys, finalData, ?_, hold⟩
      exact freshHolds_agree (fun name _ => lookupOrFvar_point keys
        (fun _ member => lookup_of_extends covered seedFinal member) name) holds
  | @forAll _ _ bound last inner collection parameter body premises _ _ ihBody ih =>
    intro rows seed final witnesses nested covered keys values settled bagsSettled found
    cases found with
    | @cons _ _ next _ _ _ witness rest head tail =>
      obtain ⟨nextIs, bodies, kind, elements, rfl, looked, each⟩ := premiseValid_forAll head
      subst next
      obtain ⟨seedFinal, finalCovered, finalKeys, finalData, hold⟩ := ih rows.tail
        (fun step ⟨w, inside, within⟩ => nested step ⟨w, List.mem_cons_of_mem _ inside, within⟩) covered keys
        values settled bagsSettled tail
      have seedLooked := lookupOrFvar_of_lookup looked
      have collectionData : isData (.collection kind elements none) = true := by
        rw [← seedLooked]
        exact Instantiation.lookupOrFvar_data values collection
      refine ⟨seedFinal, finalCovered, finalKeys, finalData, ⟨kind, elements, ?_, fun element inside => ?_⟩, hold⟩
      · rw [← lookupOrFvar_point keys (fun _ member => lookup_of_extends covered seedFinal member)]
        exact seedLooked
      · obtain ⟨bodyWitness, member, result, valid⟩ := forAllValid_mem each element inside
        have elementData : isData element = true := by
          simp only [isData, Option.isNone_none, Bool.true_and] at collectionData
          exact isDataList_iff.mp collectionData element inside
        obtain ⟨above, -, -, resultData, bodyHold⟩ := ihBody rows.body
          (seed := bindParameter seed parameter element) (witnesses := [bodyWitness])
          (fun step ⟨w, inW, within⟩ => nested step ⟨.forAll bodies, List.mem_cons_self,
            .forAll (by rw [List.mem_singleton.mp inW]; exact member) within⟩)
          (bindParameter_covers covered parameter element) (bindParameter_keys keys parameter element)
          (bindParameter_data values parameter elementData)
          (bindParameter_settled settled parameter element) (bindParameter_bags bagsSettled parameter element)
          (.cons valid (.nil result))
        refine ⟨result, resultData, fun name nameInside => ?_, bodyHold.1⟩
        rw [← lookup_of_extends (bindParameter_covers covered parameter element) above
          (mem_scopeOf.mpr ((List.mem_cons.mp nameInside).imp id id)),
          lookupOrFvar_bindParameter, lookupOrFvar_bindParameter]
        split
        · rfl
        · rename_i differ
          exact lookup_of_extends covered seedFinal ((List.mem_cons.mp nameInside).resolve_left differ)

/-- **What holds has witnesses**, when the steps it states are reference steps. -/
theorem premises_complete {good : Bindings → Prop} (witness : Bindings)
    {rests : List String} {bags : List (String × CollType)} {bound last : List String} (settled : Settled witness rests)
    (restsBound : ∀ rest ∈ rests, rest ∈ bound)
    {premises : List Premise} (flows : Flows rests bags bound premises last) {sites : Pattern} :
    ∀ {seed : Bindings}, Covers seed bound → (∀ x v, (x, v) ∈ seed → x ∈ bound) →
      BindingsValued seed (lookupOrFvar witness) →
      Hold relEnv language (Step relEnv language) sites good witness bound premises →
      ∃ final witnesses, PremisesValid relEnv language sites seed premises witnesses final ∧
        Covers final last ∧ (∀ x v, (x, v) ∈ final → x ∈ last) ∧ BindingsValued final (lookupOrFvar witness) := by
  induction flows generalizing witness sites with
  | nil =>
    intro seed covered keys valued _
    exact ⟨seed, [], .nil seed, covered, keys, valued⟩
  | @query _ _ bound last relation arguments premises _ _ ih =>
    intro seed covered keys valued hold
    obtain ⟨row, offeredAt, found, foundMatched, foundValued⟩ := hold.1
    have offered : row ∈ queryRows relEnv language relation (arguments.map (applyBindings seed)) := by
      rw [MatchesAndInstances.instanceList_agree arguments fun name _ =>
        lookupOrFvar_point keys (fun _ member => lookup_of_valued valued covered member) name]
      exact offeredAt
    obtain ⟨extension, matched, extensionValued⟩ := relationArgs_complete witness foundMatched foundValued valued
    obtain ⟨next, merged, nextValued⟩ := mergeBindings_some_of_valued seed extension _ valued extensionValued
    have seedNext : BindingsExtends seed next := fun _ _ held => mergeBindings_subsumed_left merged held
    obtain ⟨matchedFound, matchedFoundIs, matchedNext⟩ := relationArgs_match matched seedNext
      fun _ _ held => mergeBindings_subsumed_right merged held
    have nextCovered : Covers next (bound ++ namesList arguments) := by
      intro name member
      rcases List.mem_append.mp member with before | here
      · exact covers_extends covered seedNext name before
      · exact covers_extends (MatchesAndInstances.matchList_binds arguments matchedFoundIs).1 matchedNext name here
    have nextKeys : ∀ x v, (x, v) ∈ next → x ∈ bound ++ namesList arguments := by
      intro x v inside
      rcases List.mem_append.mp
          (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged inside) with inSeed | inExtension
      · exact List.mem_append_left _ (keys x v inSeed)
      · exact List.mem_append_right _ (arguments_keys matched x v inExtension)
    obtain ⟨final, witnesses, passed, finalCovered, finalKeys, finalValued⟩ := ih witness settled
      (fun rest inside => List.mem_append_left _ (restsBound rest inside)) nextCovered nextKeys nextValued hold.2
    exact ⟨final, .base next :: witnesses, .cons (.base rfl (mem_query.mpr ⟨_, offered, extension, matched, merged⟩))
      passed, finalCovered, finalKeys, finalValued⟩
  | @step _ _ bound last premise source target premises endpoints _ _ _ _ ih =>
    intro seed covered keys valued hold
    have sourceIs : applyBindingsMoved? sites seed (stepDepth sites premise) source =
        applyBindingsMoved? sites (restrict witness bound) (stepDepth sites premise) source :=
      Instantiation.applyBindingsMoved?_agree sites _ source fun name _ =>
        lookupOrFvar_point keys (fun _ member => lookup_of_valued valued covered member) name
    obtain ⟨instantiated, moved, candidate, ⟨step, stepped⟩, found, related, foundValued⟩ :=
      (premiseHolds_step endpoints).mp hold.1
    obtain ⟨next, merged, nextValued⟩ := mergeBindings_some_of_valued seed found _ valued foundValued
    have seedNext : BindingsExtends seed next := fun _ _ held => mergeBindings_subsumed_left merged held
    have nextCovered : Covers next (bound ++ names target) := by
      intro name member
      rcases List.mem_append.mp member with before | here
      · exact covers_extends covered seedNext name before
      · exact covers_extends (MatchesAndInstances.match_binds target related).1
          (fun _ _ held => mergeBindings_subsumed_right merged held) name here
    have nextKeys : ∀ x v, (x, v) ∈ next → x ∈ bound ++ names target := by
      intro x v inside
      rcases List.mem_append.mp
          (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged inside) with inSeed | inFound
      · exact List.mem_append_left _ (keys x v inSeed)
      · exact List.mem_append_right _ ((MatchesAndInstances.match_functional target related).2 x v inFound)
    obtain ⟨final, witnesses, rest, finalCovered, finalKeys, finalValued⟩ := ih witness settled
      (fun rest inside => List.mem_append_left _ (restsBound rest inside)) nextCovered nextKeys nextValued
      (by rw [← nextBound_step endpoints]; exact hold.2)
    refine ⟨final, .premiseStep step candidate found next :: witnesses,
      .cons (.step endpoints (sourceIs.trans moved) stepped (matchPattern_iff_matchRel.mpr related) merged) rest,
      finalCovered, finalKeys, finalValued⟩
  | @fresh _ _ bound last condition premises _ _ _ ih =>
    intro seed covered keys valued hold
    obtain ⟨final, witnesses, found, finalCovered, finalKeys, finalValued⟩ :=
      ih witness settled restsBound covered keys valued hold.2
    refine ⟨final, .base seed :: witnesses,
      .cons (.base rfl ((fresh_mem (relEnv := relEnv) (language := language)).mpr ⟨rfl, ?_⟩)) found, finalCovered,
      finalKeys, finalValued⟩
    exact freshHolds_agree (fun name _ => (lookupOrFvar_point keys
      (fun _ member => lookup_of_valued valued covered member) name).symm) hold.1
  | @forAll rests' _ bound last inner collection parameter body premises _ _ ihBody ih =>
    intro seed covered keys valued hold
    obtain ⟨kind, elements, looked, each⟩ := hold.1
    have seedLooked : lookupOrFvar seed collection = .collection kind elements none :=
      (lookupOrFvar_point keys (fun _ member => lookup_of_valued valued covered member) collection).trans looked
    obtain ⟨bodies, forAllValid⟩ := forAllValid_of (relEnv := relEnv) (language := language)
      (sites := bodySites sites collection parameter)
      (bindings := seed) (parameter := parameter) (body := body) (elements := elements) fun element inside => by
        obtain ⟨result, -, agree, bodyHolds⟩ := each element inside
        have resultSettled : Settled result (rests'.filter (· ≠ parameter)) := fun rest restInside => by
          obtain ⟨inRests, differ⟩ := List.mem_filter.mp restInside
          have differ : rest ≠ parameter := by simpa using differ
          obtain ⟨tail, found⟩ := settled rest inRests
          have value : lookupOrFvar witness rest = .collection .vec tail none := by
            simp [lookupOrFvar, applyBindings, found]
          have atResult := agree rest (List.mem_cons_of_mem _ (restsBound rest inRests))
          rw [lookupOrFvar_bindParameter, ite_eq_right differ, value] at atResult
          exact ⟨tail, CollectionMatching.find_of_lookup_collection atResult⟩
        have bodyValued : BindingsValued (bindParameter seed parameter element) (lookupOrFvar result) := by
          intro x v inside
          simp only [bindParameter, List.mem_cons, Prod.mk.injEq, List.mem_filter] at inside
          rcases inside with ⟨rfl, rfl⟩ | ⟨inSeed, notParameter⟩
          · rw [agree x List.mem_cons_self, lookupOrFvar_bindParameter, ite_eq_left rfl]
          · have differ : x ≠ parameter := by simpa using notParameter
            rw [agree x (List.mem_cons_of_mem _ (keys x v inSeed)), lookupOrFvar_bindParameter, ite_eq_right differ]
            exact valued x v inSeed
        obtain ⟨final, witnesses, found, -, -, -⟩ := ihBody result resultSettled
          (fun rest inside => mem_scopeOf.mpr (.inr (restsBound rest (List.mem_filter.mp inside).1)))
          (bindParameter_covers covered parameter element) (bindParameter_keys keys parameter element) bodyValued
          ⟨bodyHolds, trivial⟩
        cases found with
        | cons here rest =>
            cases rest
            exact ⟨_, _, here⟩
    obtain ⟨final, witnesses, found, finalCovered, finalKeys, finalValued⟩ :=
      ih witness settled restsBound covered keys valued hold.2
    exact ⟨final, .forAll bodies :: witnesses, .cons (.forAll (lookup_of_lookupOrFvar seedLooked) forAllValid) found,
      finalCovered, finalKeys, finalValued⟩

/-! ## Instances of a triple -/

variable (relEnv language) in
/-- **An instance of a triple**: the left side matches the source, the premises have witnesses at the triple's
binding sites, and the right side instantiated by the capture convention at what they bound is the target. -/
def TripleAt (left right : Pattern) (premises : List Premise) (s t : Pattern) : Prop :=
  ∃ initial final witnesses, MatchRel left s initial ∧
    PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
      applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t

/-- The plain triple compiler reads equal subterms for a repeated metavariable
on the left, and constructs the right side at its capture sites by the capture convention, moving each value from
its capture to its use. A rule with a declaration must also read by that convention (`readsByCapture`); a rule
without one does, whatever the depths of its uses. These are independent conditions on a binding declaration. -/
def captureCompatible (rule : RewriteRule) : Bool :=
  DirectLeftMatching.admits rule && (rule.bindings.isNone || readsByCapture rule)

theorem captureCompatible_match {rule : RewriteRule} (ok : captureCompatible rule = true)
    (source : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule rule source = matchPattern rule.left source :=
  DirectLeftMatching.matchRule_eq_matchPattern (Bool.and_eq_true_iff.mp ok).1 source

/-- **A rule the plain triple compiler reads has the capture convention's reduct.** -/
theorem ruleReduct?_of_captureCompatible {rule : RewriteRule} (ok : captureCompatible rule = true)
    (bindings : Bindings) :
    ruleReduct? rule bindings = applyBindingsMoved? (captureSites rule) bindings 0 rule.right := by
  cases declared : rule.bindings with
  | none => exact ruleReduct?_of_undeclared_moved declared bindings
  | some spec =>
      have reads : readsByCapture rule = true :=
        (by simpa [captureCompatible, declared] using ok : DirectLeftMatching.admits rule = true ∧ _).2
      rw [ruleReduct?_of_readsByCapture reads bindings,
        applyBindingsMoved?_of_keepsCaptures (keepsCaptures_of_readsByCapture reads) bindings]

/-- **A reference step of a language whose rules are read by the capture convention is an instance of one rule's
triple.** -/
theorem step_iff (byCapture : ∀ rule ∈ language.rewrites, captureCompatible rule = true) {s t : Pattern} :
    Step relEnv language s t ↔
      ∃ rule ∈ language.rewrites, TripleAt relEnv language rule.left rule.right rule.premises s t := by
  constructor
  · rintro ⟨witness, valid⟩
    cases valid with
    | rule found matched passed reduced =>
      rename_i index rule initial final witnesses
      have member := List.mem_iff_getElem?.mpr ⟨index, found⟩
      rw [ruleReduct?_of_captureCompatible (byCapture rule member)] at reduced
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, captureCompatible_match (byCapture rule member)] at matched
      exact ⟨rule, member, initial, final, witnesses, matchPattern_sound matched, passed, reduced⟩
  · rintro ⟨rule, member, initial, final, witnesses, matched, passed, instance_⟩
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    exact ⟨_, .rule found (by rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, captureCompatible_match (byCapture rule member)]; exact matchPattern_iff_matchRel.mpr matched)
      passed ((ruleReduct?_of_captureCompatible (byCapture rule member) final).trans instance_)⟩

/-- **A triple instance from data passes its premises at data bindings, and its target is data when it closes its
splices**, when the steps its witnesses take keep data. -/
theorem triple_data (dataRows : DataRows relEnv language)
    {left right : Pattern} {premises : List Premise} (shape : TripleShape left right premises)
    (rows : OpenRows relEnv language (names left) premises)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : MatchRel left s initial)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closes : BagSettled final (kindedRests right)) :
    BindingsExtends initial final ∧ DataOn final ∧
      Hold relEnv language S (captureSitesOf left premises) DataOn final (names left) premises ∧
      ∀ {t : Pattern}, applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t → isData t = true := by
  obtain ⟨last, flows⟩ := shape.flows
  obtain ⟨covered, settled, bags⟩ := MatchesAndInstances.match_binds left matched
  obtain ⟨above, -, -, finalData, hold⟩ := premises_sound dataRows keeps flows rows nested covered
    (MatchesAndInstances.match_functional left matched).2 (MatchesAndInstances.match_data left data matched) settled
    bags passed
  exact ⟨above, finalData, hold, fun instance_ => Instantiation.moved_instance_data finalData _ 0 right
    shape.rightCanonical (bagSettled_kindedRests.mp closes).1 (bagSettled_kindedRests.mp closes).2 instance_⟩

/-- **What a triple instance binds is what its left side and premises bind.** -/
theorem triple_keys (dataRows : DataRows relEnv language)
    {left right : Pattern} {premises : List Premise} (shape : TripleShape left right premises)
    (rows : OpenRows relEnv language (names left) premises)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : MatchRel left s initial)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final) :
    ∀ x v, (x, v) ∈ final → x ∈ boundAfter (names left) premises := by
  obtain ⟨last, flows⟩ := shape.flows
  obtain ⟨covered, settled, bags⟩ := MatchesAndInstances.match_binds left matched
  obtain ⟨-, -, finalKeys, -, -⟩ := premises_sound dataRows keeps flows rows nested covered
    (MatchesAndInstances.match_functional left matched).2 (MatchesAndInstances.match_data left data matched) settled
    bags passed
  rw [← Flows.last_eq flows]
  exact finalKeys

/-! ## Left occurrences off their capture depth

A metavariable's binding occurrence is its first left occurrence (`Match.captureDepth`). Under the capture convention
(`ReferenceStep.captureReading`) an occurrence under more binders than its binding occurrence reads the value whose
lift across the extra binders it meets, and an occurrence under fewer reads nothing; the plain matcher compares the
subterms raw. A left side whose free-variable occurrences off their capture depth carry fresh names, one per
metavariable and depth (`readLeft`), is read by the plain matcher, and each fresh name lowers to its metavariable's
value (`offPairs`, `offValues`): the plain matches of the read left side whose fresh names lower so are the reference
matches (`read_sound`, `read_complete`). Both directions are one transfer between readings of a pattern whose
occurrences are renamed by their depth (`transfer_pattern`). A rule without a declaration whose rests sit at their
capture depths is read so (`captureReadable`), and so is every rule the plain triple compiler reads
(`captureReadable_of_captureCompatible`); their reference steps are instances of their left sides read by the capture
convention (`step_iff_read`). -/

section OffCapture

open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureReading captureReading_eq_some_iff captureReading_above
  captureReading_at_capture captureDepth_isSome_of_mem_spineOccurrences matchPatternReading_congr matchRule
  ruleReading_of_undeclared)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList captureSpine)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars lowerBVars?_eq_some_iff)

/-- **The capture depth of a metavariable of a left side**: the depth of its first occurrence, its binding
occurrence. -/
def captureAt (left : Pattern) (name : String) : ℕ := (captureDepth name 0 left).getD 0

/-- **The fresh name of a metavariable at a depth off its capture**: longer than every avoided name, and marked apart
from the names of fresh lists, which are runs of one mark. -/
def readName (avoid : List String) (name : String) (depth : ℕ) : String :=
  String.ofList (List.replicate (CollectionMatching.widest avoid + 1 + depth) '#' ++ '@' :: name.toList)

private theorem replicate_append_cons_inj {α : Type} {a b : α} (differ : a ≠ b) :
    ∀ {m n : ℕ} {xs ys : List α}, List.replicate m a ++ b :: xs = List.replicate n a ++ b :: ys → m = n ∧ xs = ys
  | 0, 0, _, _, same => ⟨rfl, by simpa using same⟩
  | 0, _ + 1, _, _, same => by
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at same
      exact absurd same.1.symm differ
  | _ + 1, 0, _, _, same => by
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at same
      exact absurd same.1 differ
  | _ + 1, _ + 1, _, _, same => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at same
      obtain ⟨equal, rest⟩ := replicate_append_cons_inj differ same
      exact ⟨by rw [equal], rest⟩

theorem readName_inj {avoid : List String} {first second : String} {firstDepth secondDepth : ℕ}
    (same : readName avoid first firstDepth = readName avoid second secondDepth) :
    first = second ∧ firstDepth = secondDepth := by
  obtain ⟨lengths, listed⟩ := replicate_append_cons_inj (by decide) (String.ofList_injective same)
  exact ⟨String.toList_injective listed, by omega⟩

theorem readName_not_mem (avoid : List String) (name : String) (depth : ℕ) : readName avoid name depth ∉ avoid := by
  intro inside
  have bound := CollectionMatching.length_le_widest inside
  simp only [readName, String.length_ofList, List.length_append, List.length_replicate, List.length_cons] at bound
  omega

mutual
  /-- **A pattern with each free-variable occurrence renamed by its binder depth**; rests keep their names. -/
  def relabel (rename : String → ℕ → String) : ℕ → Pattern → Pattern
    | _, .bvar index => .bvar index
    | depth, .fvar name => .fvar (rename name depth)
    | depth, .apply label arguments => .apply label (relabelList rename depth arguments)
    | depth, .lambda binder body => .lambda binder (relabel rename (depth + 1) body)
    | depth, .multiLambda arity binders body => .multiLambda arity binders (relabel rename (depth + arity) body)
    | depth, .subst body value => .subst (relabel rename (depth + 1) body) (relabel rename depth value)
    | depth, .collection kind elements rest => .collection kind (relabelList rename depth elements) rest

  def relabelList (rename : String → ℕ → String) : ℕ → List Pattern → List Pattern
    | _, [] => []
    | depth, pattern :: patterns => relabel rename depth pattern :: relabelList rename depth patterns
end

theorem relabelList_length (rename : String → ℕ → String) (depth : ℕ) :
    ∀ patterns : List Pattern, (relabelList rename depth patterns).length = patterns.length
  | [] => rfl
  | _ :: patterns => by simp only [relabelList, List.length_cons, relabelList_length rename depth patterns]

mutual
  theorem relabel_self : ∀ (depth : ℕ) (pattern : Pattern), relabel (fun name _ => name) depth pattern = pattern
    | _, .bvar _ => rfl
    | _, .fvar _ => rfl
    | depth, .apply _ arguments => by simp only [relabel, relabelList_self depth arguments]
    | depth, .lambda _ body => by simp only [relabel, relabel_self (depth + 1) body]
    | depth, .multiLambda arity _ body => by simp only [relabel, relabel_self (depth + arity) body]
    | depth, .subst body value => by simp only [relabel, relabel_self (depth + 1) body, relabel_self depth value]
    | depth, .collection _ elements _ => by simp only [relabel, relabelList_self depth elements]

  theorem relabelList_self : ∀ (depth : ℕ) (patterns : List Pattern),
      relabelList (fun name _ => name) depth patterns = patterns
    | _, [] => rfl
    | depth, pattern :: patterns => by
        simp only [relabelList, relabel_self depth pattern, relabelList_self depth patterns]
end

/-- The name an occurrence of a left side is read at: its metavariable's at the capture depth, a fresh name off it. -/
def readRename (left : Pattern) (avoid : List String) (name : String) (depth : ℕ) : String :=
  if captureAt left name = depth then name else readName avoid name depth

/-- **A left side read at its capture depths**: each free-variable occurrence off its metavariable's capture depth
carries the fresh name of the metavariable at its depth. -/
def readLeft (left : Pattern) (avoid : List String) : Pattern := relabel (readRename left avoid) 0 left

/-- The name an occurrence carries in a renamed pattern: a free variable's renamed by its depth, a rest's kept. -/
def entryName (rename : String → ℕ → String) (entry : SpineOccurrence) : String :=
  match entry.restKind with
  | none => rename entry.occurrence.name entry.depth
  | some _ => entry.occurrence.name

theorem entryName_self (entry : SpineOccurrence) : entryName (fun name _ => name) entry = entry.occurrence.name := by
  unfold entryName
  split <;> rfl

/-- **The free-variable occurrences of a left side off their capture depth**: each metavariable with a depth. -/
def offPairs (left : Pattern) : List (String × ℕ) :=
  ((spineOccurrences (captureAt left) .left [] 0 left).filterMap fun entry =>
    match entry.restKind with
    | none =>
        if captureAt left entry.occurrence.name = entry.depth then none
        else some (entry.occurrence.name, entry.depth)
    | some _ => none).eraseDups

theorem mem_offPairs {left : Pattern} {pair : String × ℕ} :
    pair ∈ offPairs left ↔ ∃ entry ∈ spineOccurrences (captureAt left) .left [] 0 left, entry.restKind = none ∧
      captureAt left entry.occurrence.name ≠ entry.depth ∧ pair = (entry.occurrence.name, entry.depth) := by
  simp only [offPairs, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨entry, inside, picked⟩
    cases kind : entry.restKind with
    | none =>
        simp only [kind] at picked
        split at picked
        · cases picked
        · rename_i off
          cases picked
          exact ⟨entry, inside, kind, off, rfl⟩
    | some _ => simp [kind] at picked
  · rintro ⟨entry, inside, kind, off, rfl⟩
    exact ⟨entry, inside, by simp [kind, off]⟩

/-- **The rests of a left side sit at their capture depths.** -/
def restsAtCapture (left : Pattern) : Bool :=
  (spineOccurrences (captureAt left) .left [] 0 left).all fun entry =>
    entry.restKind.isNone || decide (captureAt left entry.occurrence.name = entry.depth)

/-- **A rule the demand route reads**: one the plain triple compiler reads, or one without a declaration whose rests
sit at their capture depths, its free-variable occurrences off theirs read through fresh names. -/
def captureReadable (rule : RewriteRule) : Bool :=
  captureCompatible rule || (rule.bindings.isNone && restsAtCapture rule.left)

theorem captureReadable_of_captureCompatible {rule : RewriteRule} (ok : captureCompatible rule = true) :
    captureReadable rule = true := by
  simp [captureReadable, ok]

theorem captureReadable_split {rule : RewriteRule} (readable : captureReadable rule = true) :
    captureCompatible rule = true ∨ (rule.bindings = none ∧ restsAtCapture rule.left = true) := by
  simpa [captureReadable, Option.isNone_iff_eq_none] using readable

/-- An occurrence of a left side is captured at its metavariable's capture depth. -/
theorem captureDepth_eq_captureAt {left : Pattern} {entry : SpineOccurrence}
    (inside : entry ∈ spineOccurrences (captureAt left) .left [] 0 left) :
    captureDepth entry.occurrence.name 0 left = some (captureAt left entry.occurrence.name) := by
  obtain ⟨depth, found⟩ := Option.isSome_iff_exists.mp
    (captureDepth_isSome_of_mem_spineOccurrences (captureAt left) .left [] 0 left entry inside)
  simp [captureAt, found]

/-- **Under a direct left matching every left occurrence sits at its capture depth.** -/
theorem captureDepth_of_admits {rule : RewriteRule} (admitted : DirectLeftMatching.admits rule = true) :
    ∀ entry ∈ spineOccurrences (captureAt rule.left) .left [] 0 rule.left,
      captureDepth entry.occurrence.name 0 rule.left = some entry.depth := by
  intro entry inside
  unfold DirectLeftMatching.admits at admitted
  cases declared : rule.bindings with
  | none =>
      simp only [declared] at admitted
      have here := List.all_eq_true.mp admitted entry inside
      simp only [Bool.and_eq_true, beq_iff_eq] at here
      exact here.1
  | some spec =>
      simp only [declared] at admitted
      have here := List.all_eq_true.mp admitted entry inside
      cases supplied : Mettapedia.OSLF.MeTTaIL.RuleBinding.arguments? rule spec entry.occurrence.name .left
          entry.occurrence.path with
      | none => simp [DirectLeftMatching.directAt, supplied] at here
      | some args =>
          cases spine : Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck.boundSpine? args with
          | none => simp [DirectLeftMatching.directAt, supplied, spine] at here
          | some indices =>
              simp only [DirectLeftMatching.directAt, supplied, spine] at here
              exact (of_decide_eq_true here).1

/-- A left side whose occurrences sit at their capture depths has no occurrence off them. -/
theorem offPairs_eq_nil {left : Pattern}
    (atCapture : ∀ entry ∈ spineOccurrences (captureAt left) .left [] 0 left,
      captureDepth entry.occurrence.name 0 left = some entry.depth) : offPairs left = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun pair inside => ?_
  obtain ⟨entry, member, -, off, -⟩ := mem_offPairs.mp inside
  exact off (by simp [captureAt, atCapture entry member])

theorem offPairs_eq_nil_of_captureCompatible {rule : RewriteRule} (ok : captureCompatible rule = true) :
    offPairs rule.left = [] :=
  offPairs_eq_nil (captureDepth_of_admits (Bool.and_eq_true_iff.mp ok).1)

/-- A binder-free left side has no occurrence off its capture depth. -/
theorem offPairs_eq_nil_of_binderFree {left : Pattern} (free : binderFree left = true) : offPairs left = [] :=
  offPairs_eq_nil fun entry inside => by
    obtain ⟨depth, found⟩ := Option.isSome_iff_exists.mp
      (captureDepth_isSome_of_mem_spineOccurrences (captureAt left) .left [] 0 left entry inside)
    rw [found, captureDepth_of_binderFree _ _ _ free depth found,
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.depth_of_mem_spineOccurrences_of_binderFree _ _ [] 0 left free entry
        inside]

/-- A left side with no free-variable occurrence off its capture depth, whose rests sit at theirs, has every
occurrence at its capture depth. -/
theorem atCapture_of_offPairs {left : Pattern} (rests : restsAtCapture left = true) (off : offPairs left = []) :
    ∀ entry ∈ spineOccurrences (captureAt left) .left [] 0 left,
      captureDepth entry.occurrence.name 0 left = some entry.depth := by
  intro entry inside
  rw [captureDepth_eq_captureAt inside]
  congr 1
  cases kind : entry.restKind with
  | none =>
      by_contra differ
      have member : (entry.occurrence.name, entry.depth) ∈ offPairs left :=
        mem_offPairs.mpr ⟨entry, inside, kind, differ, rfl⟩
      rw [off] at member
      exact List.not_mem_nil member
  | some _ =>
      have here := List.all_eq_true.mp rests entry inside
      simpa [kind] using here

/-- **At its capture depths a left side is read by the plain matcher.** -/
theorem captureReading_match_of_atCapture {left : Pattern}
    (atCapture : ∀ entry ∈ spineOccurrences (captureAt left) .left [] 0 left,
      captureDepth entry.occurrence.name 0 left = some entry.depth) (s : Pattern) :
    matchPatternReading (· == ·) (captureReading left) [] 0 left s = matchPattern left s := by
  rw [← matchPatternReading_identity [] 0]
  exact matchPatternReading_congr _ (captureAt left) .left [] 0 left s fun entry inside value =>
    captureReading_at_capture (atCapture entry inside) value

/-- **The reference match of a rule the demand route reads is its left side read by the capture convention.** -/
theorem matchRule_of_captureReadable {rule : RewriteRule} (readable : captureReadable rule = true) (s : Pattern) :
    matchRule rule s = matchPatternReading (· == ·) (captureReading rule.left) [] 0 rule.left s := by
  rcases captureReadable_split readable with compatible | ⟨undeclared, -⟩
  · rw [captureCompatible_match compatible, captureReading_match_of_atCapture
      (captureDepth_of_admits (Bool.and_eq_true_iff.mp compatible).1)]
  · simp only [matchRule, ruleReading_of_undeclared undeclared]

theorem restsAtCapture_of_captureReadable {rule : RewriteRule} (readable : captureReadable rule = true) :
    restsAtCapture rule.left = true := by
  rcases captureReadable_split readable with compatible | ⟨-, rests⟩
  · refine List.all_eq_true.mpr fun entry inside => ?_
    have atCapture := captureDepth_of_admits (Bool.and_eq_true_iff.mp compatible).1 entry inside
    simp [captureAt, atCapture]
  · exact rests

/-- **A rule the demand route reads has the capture convention's reduct.** -/
theorem ruleReduct?_of_captureReadable {rule : RewriteRule} (readable : captureReadable rule = true)
    (bindings : Bindings) :
    ruleReduct? rule bindings = applyBindingsMoved? (captureSites rule) bindings 0 rule.right := by
  rcases captureReadable_split readable with compatible | ⟨undeclared, -⟩
  · exact ruleReduct?_of_captureCompatible compatible bindings
  · exact ruleReduct?_of_undeclared_moved undeclared bindings

/-- **A reference step of a language whose rules the demand route reads is an instance of one rule's left side read
by the capture convention, its premises and its right side.** -/
theorem step_iff_read (readable : ∀ rule ∈ language.rewrites, captureReadable rule = true) {s t : Pattern} :
    Step relEnv language s t ↔ ∃ rule ∈ language.rewrites, ∃ initial final witnesses,
      initial ∈ matchPatternReading (· == ·) (captureReading rule.left) [] 0 rule.left s ∧
      PremisesValid relEnv language (captureSitesOf rule.left rule.premises) initial rule.premises witnesses final ∧
      applyBindingsMoved? (captureSitesOf rule.left rule.premises) final 0 rule.right = some t := by
  constructor
  · rintro ⟨witness, valid⟩
    cases valid with
    | rule found matched passed reduced =>
      rename_i index rule initial final witnesses
      have member := List.mem_iff_getElem?.mpr ⟨index, found⟩
      rw [ruleReduct?_of_captureReadable (readable rule member)] at reduced
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, matchRule_of_captureReadable (readable rule member)] at matched
      exact ⟨rule, member, initial, final, witnesses, matched, passed, reduced⟩
  · rintro ⟨rule, member, initial, final, witnesses, matched, passed, instance_⟩
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    exact ⟨_, .rule found (by rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, matchRule_of_captureReadable (readable rule member)]; exact matched)
      passed ((ruleReduct?_of_captureReadable (readable rule member) final).trans instance_)⟩

/-! ### Transferring a match between readings -/

theorem foldlM_merge_keeps (b2 : Bindings) : ∀ (acc bs : Bindings),
    List.foldlM (fun acc' pair =>
      match acc'.find? (·.1 == pair.1) with
      | none => some (pair :: acc')
      | some (_, existing) => if existing == pair.2 then some acc' else none) acc b2 = some bs →
    (∀ entry ∈ acc, entry ∈ bs) ∧ ∀ entry ∈ b2, entry ∈ bs := by
  induction b2 with
  | nil =>
    intro acc bs hfold
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfold
    subst hfold
    exact ⟨fun _ inside => inside, fun _ inside => absurd inside List.not_mem_nil⟩
  | cons pair tl ih =>
    intro acc bs hfold
    obtain ⟨name, val⟩ := pair
    simp only [List.foldlM_cons] at hfold
    dsimp only [Bind.bind, Option.bind] at hfold
    cases hn : acc.find? (fun p => p.1 == (name, val).1) with
    | none =>
      simp only [hn] at hfold
      obtain ⟨accKept, tlKept⟩ := ih _ _ hfold
      refine ⟨fun entry inside => accKept entry (List.mem_cons_of_mem _ inside), fun entry inside => ?_⟩
      rcases List.mem_cons.mp inside with same | inTail
      · rw [same]
        exact accKept _ List.mem_cons_self
      · exact tlKept entry inTail
    | some p =>
      obtain ⟨s, e⟩ := p
      simp only [hn] at hfold
      cases heq : (e == (name, val).2)
      · simp only [heq] at hfold
        simp at hfold
      · simp only [heq] at hfold
        obtain ⟨accKept, tlKept⟩ := ih _ _ hfold
        refine ⟨accKept, fun entry inside => ?_⟩
        rcases List.mem_cons.mp inside with same | inTail
        · have named : s = name := by simpa using List.find?_some hn
          have valued : e = val := of_decide_eq_true heq
          rw [same, ← named, ← valued]
          exact accKept _ (List.mem_of_find?_eq_some hn)
        · exact tlKept entry inTail

/-- **A merge keeps the entries of its two sides.** -/
theorem mergeBindings_keeps {left right merged : Bindings} (ok : mergeBindings left right = some merged) :
    (∀ entry ∈ left, entry ∈ merged) ∧ ∀ entry ∈ right, entry ∈ merged :=
  foldlM_merge_keeps right left merged ok

theorem valued_of_mergeBindings {left right merged : Bindings} {valuation : String → Pattern}
    (ok : mergeBindings left right = some merged) (valued : BindingsValued merged valuation) :
    BindingsValued left valuation ∧ BindingsValued right valuation :=
  ⟨fun x v inside => valued x v ((mergeBindings_keeps ok).1 _ inside),
    fun x v inside => valued x v ((mergeBindings_keeps ok).2 _ inside)⟩

/-- An occurrence of a renamed pattern reads a subterm as a valuation's value of the name it carries. -/
def ReadsAs (reading : OccurrenceReading) (rename : String → ℕ → String) (valuation : String → Pattern)
    (entry : SpineOccurrence) (met : Pattern) : Prop :=
  reading (entryName rename entry) entry.occurrence.path entry.depth met = some (valuation (entryName rename entry))

theorem matchPatternReading_vector (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List ℕ) (depth : ℕ) (elements targets : List Pattern) (actualRest : Option String) :
    matchPatternReading equivalent reading path depth (.collection .vec elements none)
        (.collection .vec targets actualRest) =
      matchArgsReading equivalent reading path depth 0 elements targets := by
  simp [matchPatternReading]

theorem matchPatternReading_vectorRest (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List ℕ) (depth : ℕ) (elements targets : List Pattern) (name : String) (actualRest : Option String) :
    matchPatternReading equivalent reading path depth (.collection .vec elements (some name))
        (.collection .vec targets actualRest) =
      (matchArgsReading equivalent reading path depth 0 elements (targets.take elements.length)).filterMap
        fun bindings => (reading name (path ++ [elements.length]) depth
          (.collection .vec (targets.drop elements.length) none)).bind fun read =>
            mergeBindingsWith equivalent bindings [(name, read)] := by
  simp [matchPatternReading]

theorem matchPatternReading_bag (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List ℕ) (depth : ℕ) {kind : CollType} (notVector : kind ≠ .vec) (elements targets : List Pattern)
    (rest actualRest : Option String) :
    matchPatternReading equivalent reading path depth (.collection kind elements rest)
        (.collection kind targets actualRest) =
      matchBagReading equivalent reading path depth 0 elements rest kind targets := by
  cases rest <;> simp [matchPatternReading, notVector]

theorem matchPatternReading_kinds (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List ℕ) (depth : ℕ) {kind actualKind : CollType} (differ : kind ≠ actualKind)
    (elements targets : List Pattern) (rest actualRest : Option String) :
    matchPatternReading equivalent reading path depth (.collection kind elements rest)
        (.collection actualKind targets actualRest) = [] := by
  simp [matchPatternReading, differ]

mutual
/-- **A match of a renamed pattern transfers to another reading and renaming**, when each occurrence reading a subterm
as the first valuation does reads it, in the second, as the second valuation does; every occurrence of the first
match reads. -/
theorem transfer_pattern {first second : OccurrenceReading} {firstRename secondRename : String → ℕ → String}
    {firstValues secondValues : String → Pattern} (capture : String → ℕ) :
    ∀ (pattern term : Pattern) (path : List ℕ) (depth : ℕ) (found : Bindings),
      found ∈ matchPatternReading (· == ·) first path depth (relabel firstRename depth pattern) term →
      BindingsValued found firstValues →
      (∀ entry ∈ spineOccurrences capture .left path depth pattern, ∀ met,
        ReadsAs first firstRename firstValues entry met → ReadsAs second secondRename secondValues entry met) →
      (∃ found' ∈ matchPatternReading (· == ·) second path depth (relabel secondRename depth pattern) term,
        BindingsValued found' secondValues) ∧
      ∀ entry ∈ spineOccurrences capture .left path depth pattern, ∃ met,
        ReadsAs first firstRename firstValues entry met
  | .fvar name, term, path, depth, found, matched, valued, reads => by
      simp only [relabel, matchPatternReading, readBinding] at matched ⊢
      cases firstReads : first (firstRename name depth) path depth term with
      | none => simp [firstReads] at matched
      | some read =>
          simp only [firstReads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          have value : read = firstValues (firstRename name depth) := valued _ _ List.mem_cons_self
          subst value
          have here : second (secondRename name depth) path depth term =
              some (secondValues (secondRename name depth)) := reads _ List.mem_cons_self term firstReads
          refine ⟨⟨[(secondRename name depth, secondValues (secondRename name depth))], by simp [here], ?_⟩, ?_⟩
          · intro x v inside
            simp only [List.mem_singleton, Prod.mk.injEq] at inside
            obtain ⟨rfl, rfl⟩ := inside
            rfl
          · intro entry inside
            simp only [spineOccurrences, List.mem_singleton] at inside
            subst inside
            exact ⟨term, firstReads⟩
  | .bvar index, term, path, depth, found, matched, valued, reads => by
      cases term
      case bvar other =>
        simp only [relabel, matchPatternReading] at matched ⊢
        refine ⟨⟨found, matched, ?_⟩, fun entry inside => by simp [spineOccurrences] at inside⟩
        split at matched
        · simp only [List.mem_singleton] at matched
          subst matched
          exact fun _ _ inside => absurd inside List.not_mem_nil
        · cases matched
      all_goals simp [relabel, matchPatternReading] at matched
  | .apply label arguments, term, path, depth, found, matched, valued, reads => by
      cases term
      case apply actualLabel targets =>
        simp only [relabel, matchPatternReading, relabelList_length] at matched ⊢
        split at matched
        · rename_i fits
          obtain ⟨transferred, readAll⟩ := transfer_args capture arguments targets path depth 0 found matched valued
            (fun entry inside => reads entry (by simpa only [spineOccurrences] using inside))
          refine ⟨?_, fun entry inside => readAll entry (by simpa only [spineOccurrences] using inside)⟩
          rw [ite_eq_left fits]
          exact transferred
        · cases matched
      all_goals simp [relabel, matchPatternReading] at matched
  | .lambda binder body, term, path, depth, found, matched, valued, reads => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [relabel, matchPatternReading] at matched ⊢
        obtain ⟨transferred, readAll⟩ := transfer_pattern capture body targetBody (path ++ [0]) (depth + 1) found
          matched valued (fun entry inside => reads entry (by simpa only [spineOccurrences] using inside))
        exact ⟨transferred, fun entry inside => readAll entry (by simpa only [spineOccurrences] using inside)⟩
      all_goals simp [relabel, matchPatternReading] at matched
  | .multiLambda arity binders body, term, path, depth, found, matched, valued, reads => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        simp only [relabel, matchPatternReading] at matched ⊢
        split at matched
        · rename_i same
          obtain ⟨transferred, readAll⟩ := transfer_pattern capture body targetBody (path ++ [0]) (depth + arity)
            found matched valued (fun entry inside => reads entry (by simpa only [spineOccurrences] using inside))
          refine ⟨?_, fun entry inside => readAll entry (by simpa only [spineOccurrences] using inside)⟩
          rw [ite_eq_left same]
          exact transferred
        · cases matched
      all_goals simp [relabel, matchPatternReading] at matched
  | .subst body value, term, path, depth, found, matched, valued, reads => by
      cases term
      case subst targetBody targetValue =>
        simp only [relabel, matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched ⊢
        obtain ⟨bodyFound, bodyMatched, valueFound, valueMatched, merged⟩ := matched
        rw [mergeBindingsWith_beq] at merged
        obtain ⟨bodyValued, valueValued⟩ := valued_of_mergeBindings merged valued
        obtain ⟨⟨bodyFound', bodyIn, bodyValued'⟩, bodyRead⟩ := transfer_pattern capture body targetBody
          (path ++ [0]) (depth + 1) bodyFound bodyMatched bodyValued
          (fun entry inside => reads entry (by simp only [spineOccurrences, List.mem_append]; exact .inl inside))
        obtain ⟨⟨valueFound', valueIn, valueValued'⟩, valueRead⟩ := transfer_pattern capture value targetValue
          (path ++ [1]) depth valueFound valueMatched valueValued
          (fun entry inside => reads entry (by simp only [spineOccurrences, List.mem_append]; exact .inr inside))
        obtain ⟨found', merged', valued'⟩ := mergeBindings_some_of_valued bodyFound' valueFound' secondValues
          bodyValued' valueValued'
        refine ⟨⟨found', ⟨bodyFound', bodyIn, valueFound', valueIn, by rw [mergeBindingsWith_beq]; exact merged'⟩,
          valued'⟩, fun entry inside => ?_⟩
        simp only [spineOccurrences, List.mem_append] at inside
        rcases inside with inBody | inValue
        · exact bodyRead entry inBody
        · exact valueRead entry inValue
      all_goals simp [relabel, matchPatternReading] at matched
  | .collection kind elements rest, term, path, depth, found, matched, valued, reads => by
      cases term
      case collection actualKind targets actualRest =>
        simp only [relabel] at matched ⊢
        by_cases sameKind : kind = actualKind
        · subst sameKind
          by_cases vector : kind = .vec
          · subst vector
            cases rest with
            | none =>
                rw [matchPatternReading_vector] at matched ⊢
                obtain ⟨transferred, readAll⟩ := transfer_args capture elements targets path depth 0 found matched
                  valued (fun entry inside => reads entry
                    (by simp only [spineOccurrences, List.mem_append]; exact .inl inside))
                refine ⟨transferred, fun entry inside => readAll entry ?_⟩
                simpa [spineOccurrences] using inside
            | some name =>
                rw [matchPatternReading_vectorRest] at matched ⊢
                simp only [relabelList_length, List.mem_filterMap] at matched ⊢
                obtain ⟨front, frontMatched, restMerged⟩ := matched
                obtain ⟨read, restReads, merged⟩ := Option.bind_eq_some_iff.mp restMerged
                rw [mergeBindingsWith_beq] at merged
                obtain ⟨frontValued, restValued⟩ := valued_of_mergeBindings merged valued
                have readValue : read = firstValues name := restValued name read List.mem_cons_self
                subst readValue
                have restEntry : (⟨⟨name, .left, path ++ [elements.length], captureSpine (capture name) depth⟩,
                    depth, some .vec⟩ : SpineOccurrence) ∈
                    spineOccurrences capture .left path depth (.collection .vec elements (some name)) := by
                  simp [spineOccurrences]
                have secondRest : second name (path ++ [elements.length]) depth
                    (.collection .vec (targets.drop elements.length) none) = some (secondValues name) :=
                  reads _ restEntry _ restReads
                obtain ⟨⟨front', frontIn, frontValued'⟩, frontRead⟩ := transfer_args capture elements
                  (targets.take elements.length) path depth 0 front frontMatched frontValued
                  (fun entry inside => reads entry
                    (by simp only [spineOccurrences, List.mem_append]; exact .inl inside))
                obtain ⟨found', merged', valued'⟩ := mergeBindings_some_of_valued front' [(name, secondValues name)]
                  secondValues frontValued' (by
                    intro x v inside
                    simp only [List.mem_singleton, Prod.mk.injEq] at inside
                    obtain ⟨rfl, rfl⟩ := inside
                    rfl)
                refine ⟨⟨found', ⟨front', frontIn, ?_⟩, valued'⟩, fun entry inside => ?_⟩
                · rw [secondRest, Option.bind_some, mergeBindingsWith_beq]
                  exact merged'
                · simp only [spineOccurrences, List.mem_append, Option.toList_some, List.map_cons, List.map_nil,
                    List.mem_singleton] at inside
                  rcases inside with inFront | rfl
                  · exact frontRead entry inFront
                  · exact ⟨_, restReads⟩
          · rw [matchPatternReading_bag _ _ _ _ vector] at matched ⊢
            obtain ⟨transferred, readAll⟩ := transfer_bag capture elements rest kind targets path depth 0 found
              matched valued (fun entry inside => reads entry (by simpa [spineOccurrences] using inside))
            exact ⟨transferred, fun entry inside => readAll entry (by simpa [spineOccurrences] using inside)⟩
        · rw [matchPatternReading_kinds _ _ _ _ sameKind] at matched
          cases matched
      all_goals simp [relabel, matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- **A match of renamed patterns transfers**, the `index`-th at child address `index`. -/
theorem transfer_args {first second : OccurrenceReading} {firstRename secondRename : String → ℕ → String}
    {firstValues secondValues : String → Pattern} (capture : String → ℕ) :
    ∀ (patterns terms : List Pattern) (path : List ℕ) (depth index : ℕ) (found : Bindings),
      found ∈ matchArgsReading (· == ·) first path depth index (relabelList firstRename depth patterns) terms →
      BindingsValued found firstValues →
      (∀ entry ∈ spineOccurrencesList capture .left path depth index patterns, ∀ met,
        ReadsAs first firstRename firstValues entry met → ReadsAs second secondRename secondValues entry met) →
      (∃ found' ∈ matchArgsReading (· == ·) second path depth index (relabelList secondRename depth patterns) terms,
        BindingsValued found' secondValues) ∧
      ∀ entry ∈ spineOccurrencesList capture .left path depth index patterns, ∃ met,
        ReadsAs first firstRename firstValues entry met
  | [], [], _, _, _, found, matched, _, _ => by
      simp only [relabelList, matchArgsReading, List.mem_singleton] at matched ⊢
      subst matched
      exact ⟨⟨[], rfl, fun _ _ inside => absurd inside List.not_mem_nil⟩,
        fun _ inside => by simp [spineOccurrencesList] at inside⟩
  | [], _ :: _, _, _, _, _, matched, _, _ => by simp [relabelList, matchArgsReading] at matched
  | _ :: _, [], _, _, _, _, matched, _, _ => by simp [relabelList, matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, found, matched, valued, reads => by
      simp only [relabelList, matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched ⊢
      obtain ⟨head, headMatched, tail, tailMatched, merged⟩ := matched
      rw [mergeBindingsWith_beq] at merged
      obtain ⟨headValued, tailValued⟩ := valued_of_mergeBindings merged valued
      obtain ⟨⟨head', headIn, headValued'⟩, headRead⟩ := transfer_pattern capture pattern term (path ++ [index])
        depth head headMatched headValued
        (fun entry inside => reads entry (by simp only [spineOccurrencesList, List.mem_append]; exact .inl inside))
      obtain ⟨⟨tail', tailIn, tailValued'⟩, tailRead⟩ := transfer_args capture patterns terms path depth (index + 1)
        tail tailMatched tailValued
        (fun entry inside => reads entry (by simp only [spineOccurrencesList, List.mem_append]; exact .inr inside))
      obtain ⟨found', merged', valued'⟩ := mergeBindings_some_of_valued head' tail' secondValues headValued'
        tailValued'
      refine ⟨⟨found', ⟨head', headIn, tail', tailIn, by rw [mergeBindingsWith_beq]; exact merged'⟩, valued'⟩,
        fun entry inside => ?_⟩
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with inHead | inTail
      · exact headRead entry inHead
      · exact tailRead entry inTail
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- **A match of a renamed bag transfers**: both matches choose the elements in one order, and read the remaining
elements at the rest. -/
theorem transfer_bag {first second : OccurrenceReading} {firstRename secondRename : String → ℕ → String}
    {firstValues secondValues : String → Pattern} (capture : String → ℕ) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List ℕ)
      (depth index : ℕ) (found : Bindings),
      found ∈ matchBagReading (· == ·) first path depth index (relabelList firstRename depth patterns) rest kind
        terms →
      BindingsValued found firstValues →
      (∀ entry ∈ spineOccurrencesList capture .left path depth index patterns ++ rest.toList.map (fun name =>
          (⟨⟨name, .left, path ++ [index + patterns.length], captureSpine (capture name) depth⟩, depth, some kind⟩ :
            SpineOccurrence)), ∀ met,
        ReadsAs first firstRename firstValues entry met → ReadsAs second secondRename secondValues entry met) →
      (∃ found' ∈ matchBagReading (· == ·) second path depth index (relabelList secondRename depth patterns) rest
          kind terms, BindingsValued found' secondValues) ∧
      ∀ entry ∈ spineOccurrencesList capture .left path depth index patterns ++ rest.toList.map (fun name =>
          (⟨⟨name, .left, path ++ [index + patterns.length], captureSpine (capture name) depth⟩, depth, some kind⟩ :
            SpineOccurrence)), ∃ met, ReadsAs first firstRename firstValues entry met
  | [], none, kind, terms, path, depth, index, found, matched, _, _ => by
      simp only [relabelList, matchBagReading] at matched ⊢
      refine ⟨⟨found, matched, ?_⟩, fun entry inside => by simp [spineOccurrencesList] at inside⟩
      split at matched
      · simp only [List.mem_singleton] at matched
        subst matched
        exact fun _ _ inside => absurd inside List.not_mem_nil
      · cases matched
  | [], some name, kind, terms, path, depth, index, found, matched, valued, reads => by
      simp only [relabelList, matchBagReading, readBinding] at matched ⊢
      cases firstReads : first name (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [firstReads] at matched
      | some read =>
          simp only [firstReads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          have value : read = firstValues name := valued _ _ List.mem_cons_self
          subst value
          have restEntry : (⟨⟨name, .left, path ++ [index + ([] : List Pattern).length],
              captureSpine (capture name) depth⟩, depth, some kind⟩ : SpineOccurrence) ∈
              spineOccurrencesList capture .left path depth index [] ++ (some name).toList.map (fun name =>
                (⟨⟨name, .left, path ++ [index + ([] : List Pattern).length], captureSpine (capture name) depth⟩,
                  depth, some kind⟩ : SpineOccurrence)) := by
            simp
          have here : second name (path ++ [index]) depth (.collection kind terms none) = some (secondValues name) :=
            reads _ restEntry _ firstReads
          refine ⟨⟨[(name, secondValues name)], by simp [here], ?_⟩, fun entry inside => ?_⟩
          · intro x v inside
            simp only [List.mem_singleton, Prod.mk.injEq] at inside
            obtain ⟨rfl, rfl⟩ := inside
            rfl
          · simp only [spineOccurrencesList, List.nil_append, Option.toList_some, List.map_cons, List.map_nil,
              List.mem_singleton] at inside
            subst inside
            exact ⟨_, firstReads⟩
  | pattern :: patterns, rest, kind, terms, path, depth, index, found, matched, valued, reads => by
      simp only [relabelList, matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched ⊢
      obtain ⟨⟨term, selected⟩, chosen, head, headMatched, tail, tailMatched, merged⟩ := matched
      rw [mergeBindingsWith_beq] at merged
      obtain ⟨headValued, tailValued⟩ := valued_of_mergeBindings merged valued
      have lengths : index + (patterns.length + 1) = index + 1 + patterns.length := by omega
      obtain ⟨⟨head', headIn, headValued'⟩, headRead⟩ := transfer_pattern capture pattern term (path ++ [index])
        depth head headMatched headValued
        (fun entry inside => reads entry (by
          simp only [spineOccurrencesList, List.mem_append]
          exact .inl (.inl inside)))
      obtain ⟨⟨tail', tailIn, tailValued'⟩, tailRead⟩ := transfer_bag capture patterns rest kind
        (terms.eraseIdx selected) path depth (index + 1) tail tailMatched tailValued
        (fun entry inside => reads entry (by
          simp only [spineOccurrencesList, List.mem_append, List.length_cons] at inside ⊢
          rw [lengths]
          rcases inside with inElements | inRest
          · exact .inl (.inr inElements)
          · exact .inr inRest))
      obtain ⟨found', merged', valued'⟩ := mergeBindings_some_of_valued head' tail' secondValues headValued'
        tailValued'
      refine ⟨⟨found', ⟨(term, selected), chosen, head', headIn, tail', tailIn,
        by rw [mergeBindingsWith_beq]; exact merged'⟩, valued'⟩, fun entry inside => ?_⟩
      simp only [spineOccurrencesList, List.mem_append, List.length_cons] at inside
      rw [lengths] at inside
      rcases inside with (inHead | inElements) | inRest
      · exact headRead entry inHead
      · exact tailRead entry (List.mem_append_left _ inElements)
      · exact tailRead entry (List.mem_append_right _ inRest)
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-! ### What a match through a reading binds -/

mutual
/-- **A match through a reading that keeps data binds each name once, only names of the pattern, and data at
data.** -/
theorem reading_facts {reading : OccurrenceReading}
    (keeps : ∀ name path depth value read, isData value = true → reading name path depth value = some read →
      isData read = true) :
    ∀ (pattern term : Pattern) (path : List ℕ) (depth : ℕ) (found : Bindings),
      found ∈ matchPatternReading (· == ·) reading path depth pattern term →
      MatchesAndInstances.Functional found ∧
        ∀ x v, (x, v) ∈ found → x ∈ names pattern ∧ (isData term = true → isData v = true)
  | .fvar name, term, path, depth, found, matched => by
      simp only [matchPatternReading, readBinding] at matched
      cases reads : reading name path depth term with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          refine ⟨MatchesAndInstances.functional_single _ _, fun x v inside => ?_⟩
          simp only [List.mem_singleton, Prod.mk.injEq] at inside
          obtain ⟨rfl, rfl⟩ := inside
          exact ⟨by simp [names], fun data => keeps _ _ _ _ _ data reads⟩
  | .bvar _, term, _, _, found, matched => by
      cases term
      case bvar =>
        simp only [matchPatternReading] at matched
        split at matched
        · simp only [List.mem_singleton] at matched
          subst matched
          exact ⟨MatchesAndInstances.functional_nil, fun _ _ inside => absurd inside List.not_mem_nil⟩
        · cases matched
      all_goals simp [matchPatternReading] at matched
  | .apply _ arguments, term, path, depth, found, matched => by
      cases term
      case apply actualLabel targets =>
        simp only [matchPatternReading] at matched
        split at matched
        · obtain ⟨functional, keys⟩ := readingArgs_facts keeps arguments targets path depth 0 found matched
          refine ⟨functional, fun x v inside => ⟨by simpa only [names] using (keys x v inside).1, fun data => ?_⟩⟩
          simp only [isData] at data
          exact (keys x v inside).2 data
        · cases matched
      all_goals simp [matchPatternReading] at matched
  | .lambda _ body, term, path, depth, found, matched => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [matchPatternReading] at matched
        obtain ⟨functional, keys⟩ := reading_facts keeps body targetBody (path ++ [0]) (depth + 1) found matched
        refine ⟨functional, fun x v inside => ⟨by simpa only [names] using (keys x v inside).1, fun data => ?_⟩⟩
        simp only [isData, Bool.and_eq_true] at data
        exact (keys x v inside).2 data.2
      all_goals simp [matchPatternReading] at matched
  | .multiLambda arity _ body, term, path, depth, found, matched => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        simp only [matchPatternReading] at matched
        split at matched
        · obtain ⟨functional, keys⟩ := reading_facts keeps body targetBody (path ++ [0]) (depth + arity) found
            matched
          refine ⟨functional, fun x v inside => ⟨by simpa only [names] using (keys x v inside).1, fun data => ?_⟩⟩
          simp only [isData, Bool.and_eq_true] at data
          exact (keys x v inside).2 data.2
        · cases matched
      all_goals simp [matchPatternReading] at matched
  | .subst body value, term, path, depth, found, matched => by
      cases term
      case subst targetBody targetValue =>
        simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨bodyFound, bodyMatched, valueFound, valueMatched, merged⟩ := matched
        rw [mergeBindingsWith_beq] at merged
        obtain ⟨bodyFunctional, bodyKeys⟩ := reading_facts keeps body targetBody (path ++ [0]) (depth + 1)
          bodyFound bodyMatched
        obtain ⟨valueFunctional, valueKeys⟩ := reading_facts keeps value targetValue (path ++ [1]) depth valueFound
          valueMatched
        refine ⟨bodyFunctional.merge merged valueFunctional, fun x v inside => ?_⟩
        simp only [names, List.mem_append, isData, Bool.and_eq_true]
        rcases MatchesAndInstances.mem_of_mergeBindings merged inside with inBody | inValue
        · exact ⟨.inl (bodyKeys x v inBody).1, fun data => (bodyKeys x v inBody).2 data.1⟩
        · exact ⟨.inr (valueKeys x v inValue).1, fun data => (valueKeys x v inValue).2 data.2⟩
      all_goals simp [matchPatternReading] at matched
  | .collection kind elements rest, term, path, depth, found, matched => by
      cases term
      case collection actualKind targets actualRest =>
        by_cases sameKind : kind = actualKind
        · subst sameKind
          by_cases vector : kind = .vec
          · subst vector
            cases rest with
            | none =>
                rw [matchPatternReading_vector] at matched
                obtain ⟨functional, keys⟩ := readingArgs_facts keeps elements targets path depth 0 found matched
                refine ⟨functional, fun x v inside => ⟨by simpa [names] using (keys x v inside).1,
                  fun data => ?_⟩⟩
                simp only [isData, Bool.and_eq_true] at data
                exact (keys x v inside).2 data.2
            | some name =>
                rw [matchPatternReading_vectorRest] at matched
                simp only [List.mem_filterMap] at matched
                obtain ⟨front, frontMatched, restMerged⟩ := matched
                obtain ⟨read, reads, merged⟩ := Option.bind_eq_some_iff.mp restMerged
                rw [mergeBindingsWith_beq] at merged
                obtain ⟨frontFunctional, frontKeys⟩ := readingArgs_facts keeps elements _ path depth 0 front
                  frontMatched
                refine ⟨frontFunctional.merge merged (MatchesAndInstances.functional_single _ _),
                  fun x v inside => ?_⟩
                simp only [names, List.mem_append, Option.toList_some, List.mem_singleton, isData, Bool.and_eq_true]
                rcases MatchesAndInstances.mem_of_mergeBindings merged inside with inFront | inRest
                · exact ⟨.inl (frontKeys x v inFront).1, fun data => (frontKeys x v inFront).2
                    (isDataList_iff.mpr fun t member => isDataList_iff.mp data.2 t (List.mem_of_mem_take member))⟩
                · simp only [List.mem_singleton, Prod.mk.injEq] at inRest
                  obtain ⟨rfl, rfl⟩ := inRest
                  refine ⟨.inr rfl, fun data => keeps _ _ _ _ _ ?_ reads⟩
                  simp only [isData, Option.isNone_none, Bool.true_and]
                  exact isDataList_iff.mpr fun t member => isDataList_iff.mp data.2 t (List.mem_of_mem_drop member)
          · rw [matchPatternReading_bag _ _ _ _ vector] at matched
            obtain ⟨functional, keys⟩ := readingBag_facts keeps elements rest kind targets path depth 0 found matched
            refine ⟨functional, fun x v inside => ⟨by simpa [names] using (keys x v inside).1, fun data => ?_⟩⟩
            simp only [isData, Bool.and_eq_true] at data
            exact (keys x v inside).2 data.2
        · rw [matchPatternReading_kinds _ _ _ _ sameKind] at matched
          cases matched
      all_goals simp [matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

theorem readingArgs_facts {reading : OccurrenceReading}
    (keeps : ∀ name path depth value read, isData value = true → reading name path depth value = some read →
      isData read = true) :
    ∀ (patterns terms : List Pattern) (path : List ℕ) (depth index : ℕ) (found : Bindings),
      found ∈ matchArgsReading (· == ·) reading path depth index patterns terms →
      MatchesAndInstances.Functional found ∧
        ∀ x v, (x, v) ∈ found → x ∈ namesList patterns ∧ (isDataList terms = true → isData v = true)
  | [], [], _, _, _, found, matched => by
      simp only [matchArgsReading, List.mem_singleton] at matched
      subst matched
      exact ⟨MatchesAndInstances.functional_nil, fun _ _ inside => absurd inside List.not_mem_nil⟩
  | [], _ :: _, _, _, _, _, matched => by simp [matchArgsReading] at matched
  | _ :: _, [], _, _, _, _, matched => by simp [matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, found, matched => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨head, headMatched, tail, tailMatched, merged⟩ := matched
      rw [mergeBindingsWith_beq] at merged
      obtain ⟨headFunctional, headKeys⟩ := reading_facts keeps pattern term (path ++ [index]) depth head headMatched
      obtain ⟨tailFunctional, tailKeys⟩ := readingArgs_facts keeps patterns terms path depth (index + 1) tail
        tailMatched
      refine ⟨headFunctional.merge merged tailFunctional, fun x v inside => ?_⟩
      simp only [namesList, List.mem_append, isDataList, Bool.and_eq_true]
      rcases MatchesAndInstances.mem_of_mergeBindings merged inside with inHead | inTail
      · exact ⟨.inl (headKeys x v inHead).1, fun data => (headKeys x v inHead).2 data.1⟩
      · exact ⟨.inr (tailKeys x v inTail).1, fun data => (tailKeys x v inTail).2 data.2⟩
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

theorem readingBag_facts {reading : OccurrenceReading}
    (keeps : ∀ name path depth value read, isData value = true → reading name path depth value = some read →
      isData read = true) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List ℕ)
      (depth index : ℕ) (found : Bindings),
      found ∈ matchBagReading (· == ·) reading path depth index patterns rest kind terms →
      MatchesAndInstances.Functional found ∧
        ∀ x v, (x, v) ∈ found → x ∈ namesList patterns ++ rest.toList ∧ (isDataList terms = true → isData v = true)
  | [], none, _, terms, _, _, _, found, matched => by
      simp only [matchBagReading] at matched
      split at matched
      · simp only [List.mem_singleton] at matched
        subst matched
        exact ⟨MatchesAndInstances.functional_nil, fun _ _ inside => absurd inside List.not_mem_nil⟩
      · cases matched
  | [], some name, kind, terms, path, depth, index, found, matched => by
      simp only [matchBagReading, readBinding] at matched
      cases reads : reading name (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          refine ⟨MatchesAndInstances.functional_single _ _, fun x v inside => ?_⟩
          simp only [List.mem_singleton, Prod.mk.injEq] at inside
          obtain ⟨rfl, rfl⟩ := inside
          refine ⟨by simp [namesList], fun data => keeps _ _ _ _ _ ?_ reads⟩
          simp only [isData, Option.isNone_none, Bool.true_and]
          exact data
  | pattern :: patterns, rest, kind, terms, path, depth, index, found, matched => by
      simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨term, selected⟩, chosen, head, headMatched, tail, tailMatched, merged⟩ := matched
      rw [mergeBindingsWith_beq] at merged
      obtain ⟨headFunctional, headKeys⟩ := reading_facts keeps pattern term (path ++ [index]) depth head headMatched
      obtain ⟨tailFunctional, tailKeys⟩ := readingBag_facts keeps patterns rest kind (terms.eraseIdx selected) path
        depth (index + 1) tail tailMatched
      refine ⟨headFunctional.merge merged tailFunctional, fun x v inside => ?_⟩
      simp only [namesList, List.mem_append]
      rcases MatchesAndInstances.mem_of_mergeBindings merged inside with inHead | inTail
      · exact ⟨.inl (.inl (headKeys x v inHead).1), fun data =>
          (headKeys x v inHead).2 (isDataList_iff.mp data term (List.fst_mem_of_mem_zipIdx chosen))⟩
      · obtain ⟨named, dataTail⟩ := tailKeys x v inTail
        refine ⟨?_, fun data => dataTail (isDataList_iff.mpr fun t member =>
          isDataList_iff.mp data t (List.mem_of_mem_eraseIdx member))⟩
        rcases List.mem_append.mp named with inPatterns | inRest
        · exact .inl (.inr inPatterns)
        · exact .inr inRest
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-- **The capture convention reads data from data**: it lowers indices. -/
theorem captureReading_keeps (left : Pattern) :
    ∀ name path depth value read, isData value = true → captureReading left name path depth value = some read →
      isData read = true := by
  intro name path depth value read data reads
  simp only [captureReading] at reads
  split at reads
  · rw [← lowerBVars?_eq_some_iff.mp reads, MatchesAndInstances.isData_liftBVars] at data
    exact data
  · cases reads

/-! ### The names of a read left side -/

mutual
  /-- The names of a renamed pattern are the names its occurrences carry. -/
  theorem names_relabel (rename : String → ℕ → String) (capture : String → ℕ) (site : RulePatternSite) :
      ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern),
        names (relabel rename depth pattern) = (spineOccurrences capture site path depth pattern).map (entryName rename)
    | _, _, .bvar _ => rfl
    | _, _, .fvar _ => rfl
    | path, depth, .apply _ arguments => by
        simp only [relabel, names, spineOccurrences]
        exact namesList_relabelList rename capture site path depth 0 arguments
    | path, depth, .lambda _ body => by
        simp only [relabel, names, spineOccurrences]
        exact names_relabel rename capture site (path ++ [0]) (depth + 1) body
    | path, depth, .multiLambda arity _ body => by
        simp only [relabel, names, spineOccurrences]
        exact names_relabel rename capture site (path ++ [0]) (depth + arity) body
    | path, depth, .subst body value => by
        simp only [relabel, names, spineOccurrences, List.map_append]
        rw [names_relabel rename capture site (path ++ [0]) (depth + 1) body,
          names_relabel rename capture site (path ++ [1]) depth value]
    | path, depth, .collection kind elements rest => by
        simp only [relabel, names, spineOccurrences, List.map_append]
        rw [namesList_relabelList rename capture site path depth 0 elements]
        cases rest <;> rfl

  theorem namesList_relabelList (rename : String → ℕ → String) (capture : String → ℕ) (site : RulePatternSite) :
      ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern),
        namesList (relabelList rename depth patterns) =
          (spineOccurrencesList capture site path depth index patterns).map (entryName rename)
    | _, _, _, [] => rfl
    | path, depth, index, pattern :: patterns => by
        simp only [relabelList, namesList, spineOccurrencesList, List.map_append]
        rw [names_relabel rename capture site (path ++ [index]) depth pattern,
          namesList_relabelList rename capture site path depth (index + 1) patterns]
end

theorem names_eq_occurrences (capture : String → ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ)
    (pattern : Pattern) :
    names pattern = (spineOccurrences capture site path depth pattern).map (entryName fun name _ => name) := by
  conv_lhs => rw [← relabel_self depth pattern]
  exact names_relabel _ capture site path depth pattern

mutual
  /-- A renaming that keeps a metavariable at its capture depth keeps its name. -/
  theorem mem_names_relabel {rename : String → ℕ → String} {name : String} {capture : ℕ}
      (fixed : rename name capture = name) :
      ∀ (depth : ℕ) (pattern : Pattern), captureDepth name depth pattern = some capture →
        name ∈ names (relabel rename depth pattern)
    | depth, .fvar other, found => by
        simp only [captureDepth] at found
        split at found
        · rename_i same
          have named : other = name := by simpa using same
          subst named
          simp only [Option.some.injEq] at found
          subst found
          simp [relabel, names, fixed]
        · cases found
    | _, .bvar _, found => by simp [captureDepth] at found
    | depth, .apply _ arguments, found => by
        simp only [captureDepth] at found
        simp only [relabel, names]
        exact mem_namesList_relabelList fixed depth arguments found
    | depth, .lambda _ body, found => by
        simp only [captureDepth] at found
        simp only [relabel, names]
        exact mem_names_relabel fixed (depth + 1) body found
    | depth, .multiLambda arity _ body, found => by
        simp only [captureDepth] at found
        simp only [relabel, names]
        exact mem_names_relabel fixed (depth + arity) body found
    | depth, .subst body value, found => by
        simp only [captureDepth] at found
        simp only [relabel, names, List.mem_append]
        cases bodyFound : captureDepth name (depth + 1) body with
        | some k =>
            simp only [bodyFound, Option.some.injEq] at found
            subst found
            exact .inl (mem_names_relabel fixed (depth + 1) body bodyFound)
        | none =>
            simp only [bodyFound] at found
            exact .inr (mem_names_relabel fixed depth value found)
    | depth, .collection _ elements rest, found => by
        simp only [captureDepth] at found
        simp only [relabel, names, List.mem_append]
        cases elementsFound : captureDepthList name depth elements with
        | some k =>
            simp only [elementsFound, Option.some.injEq] at found
            subst found
            exact .inl (mem_namesList_relabelList fixed depth elements elementsFound)
        | none =>
            simp only [elementsFound] at found
            cases rest with
            | none => cases found
            | some restName =>
                simp only at found
                split at found
                · rename_i same
                  have named : restName = name := by simpa using same
                  subst named
                  exact .inr (by simp)
                · cases found

  theorem mem_namesList_relabelList {rename : String → ℕ → String} {name : String} {capture : ℕ}
      (fixed : rename name capture = name) :
      ∀ (depth : ℕ) (patterns : List Pattern), captureDepthList name depth patterns = some capture →
        name ∈ namesList (relabelList rename depth patterns)
    | _, [], found => by simp [captureDepthList] at found
    | depth, pattern :: patterns, found => by
        simp only [captureDepthList] at found
        simp only [relabelList, namesList, List.mem_append]
        cases patternFound : captureDepth name depth pattern with
        | some k =>
            simp only [patternFound, Option.some.injEq] at found
            subst found
            exact .inl (mem_names_relabel fixed depth pattern patternFound)
        | none =>
            simp only [patternFound] at found
            exact .inr (mem_namesList_relabelList fixed depth patterns found)
end

/-- **A read left side keeps every metavariable**, at its binding occurrence. -/
theorem mem_names_readLeft_of_mem {left : Pattern} {avoid : List String} {name : String}
    (inside : name ∈ names left) : name ∈ names (readLeft left avoid) := by
  rw [names_eq_occurrences (captureAt left) .left [] 0 left] at inside
  obtain ⟨entry, member, named⟩ := List.mem_map.mp inside
  rw [entryName_self] at named
  subst named
  exact mem_names_relabel (rename := readRename left avoid) (by simp [readRename]) 0 left
    (captureDepth_eq_captureAt member)

/-- **The names of a read left side** are its metavariables and the fresh names of its occurrences off their capture
depths. -/
theorem mem_names_readLeft {left : Pattern} {avoid : List String} {name : String}
    (inside : name ∈ names (readLeft left avoid)) :
    name ∈ names left ∨ ∃ pair ∈ offPairs left, name = readName avoid pair.1 pair.2 := by
  rw [readLeft, names_relabel _ (captureAt left) .left [] 0 left] at inside
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
  have original : entry.occurrence.name ∈ names left := by
    rw [names_eq_occurrences (captureAt left) .left [] 0 left]
    exact List.mem_map.mpr ⟨entry, member, entryName_self entry⟩
  cases kind : entry.restKind with
  | some _ => exact .inl (by simpa [entryName, kind] using original)
  | none =>
      simp only [entryName, kind, readRename]
      split
      · exact .inl original
      · rename_i off
        exact .inr ⟨_, mem_offPairs.mpr ⟨entry, member, kind, off, rfl⟩, rfl⟩

theorem readName_mem_names {left : Pattern} {avoid : List String} {pair : String × ℕ} (inside : pair ∈ offPairs left) :
    readName avoid pair.1 pair.2 ∈ names (readLeft left avoid) := by
  obtain ⟨entry, member, kind, off, rfl⟩ := mem_offPairs.mp inside
  rw [readLeft, names_relabel _ (captureAt left) .left [] 0 left]
  exact List.mem_map.mpr ⟨entry, member, by simp [entryName, kind, readRename, off]⟩

/-! ### Reference matches as plain matches of a read left side -/

/-- **A plain match of a read left side whose fresh names lower to their metavariables is a reference match**, at one
valuation. -/
theorem read_sound {left : Pattern} {avoid : List String} (rests : restsAtCapture left = true)
    {valuation : String → Pattern}
    (reads : ∀ pair ∈ offPairs left, captureAt left pair.1 ≤ pair.2 ∧
      valuation (readName avoid pair.1 pair.2) = liftBVars 0 (pair.2 - captureAt left pair.1) (valuation pair.1))
    {s : Pattern} {found : Bindings} (matched : MatchRel (readLeft left avoid) s found)
    (valued : BindingsValued found valuation) :
    ∃ initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s, BindingsValued initial valuation := by
  have plain : found ∈ matchPatternReading (· == ·) identityReading [] 0 (relabel (readRename left avoid) 0 left) s := by
    rw [matchPatternReading_identity]
    exact matchPattern_iff_matchRel.mpr matched
  have hyp : ∀ entry ∈ spineOccurrences (captureAt left) .left [] 0 left, ∀ met,
      ReadsAs identityReading (readRename left avoid) valuation entry met →
      ReadsAs (captureReading left) (fun name _ => name) valuation entry met := by
    intro entry inside met readsFirst
    have captured := captureDepth_eq_captureAt inside
    simp only [ReadsAs, identityReading, Option.some.injEq] at readsFirst
    simp only [ReadsAs]
    cases kind : entry.restKind with
    | some _ =>
        have atCapture : captureAt left entry.occurrence.name = entry.depth := by
          have here := List.all_eq_true.mp rests entry inside
          simpa [kind] using here
        simp only [entryName, kind] at readsFirst ⊢
        rw [readsFirst]
        exact captureReading_at_capture (by rw [captured, atCapture]) _
    | none =>
        simp only [entryName, kind, readRename] at readsFirst ⊢
        by_cases atCapture : captureAt left entry.occurrence.name = entry.depth
        · rw [ite_eq_left atCapture] at readsFirst
          rw [readsFirst]
          exact captureReading_at_capture (by rw [captured, atCapture]) _
        · rw [ite_eq_right atCapture] at readsFirst
          obtain ⟨below, lifted⟩ := reads _ (mem_offPairs.mpr ⟨entry, inside, kind, atCapture, rfl⟩)
          rw [readsFirst, lifted]
          exact (captureReading_eq_some_iff below).mpr rfl
  obtain ⟨transferred, -⟩ := transfer_pattern (captureAt left) left s [] 0 found plain valued hyp
  rw [relabel_self] at transferred
  exact transferred

/-- **A reference match is a plain match of a read left side**, at a valuation whose fresh names lift their
metavariables; and no occurrence of the matched left side sits above its capture depth. -/
theorem read_complete {left : Pattern} {avoid : List String} (rests : restsAtCapture left = true)
    {valuation : String → Pattern}
    (reads : ∀ pair ∈ offPairs left,
      valuation (readName avoid pair.1 pair.2) = liftBVars 0 (pair.2 - captureAt left pair.1) (valuation pair.1))
    {s : Pattern} {initial : Bindings}
    (matched : initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s)
    (valued : BindingsValued initial valuation) :
    (∃ found, MatchRel (readLeft left avoid) s found ∧ BindingsValued found valuation) ∧
      ∀ pair ∈ offPairs left, captureAt left pair.1 ≤ pair.2 := by
  have reference : initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0
      (relabel (fun name _ => name) 0 left) s := by
    rw [relabel_self]
    exact matched
  have hyp : ∀ entry ∈ spineOccurrences (captureAt left) .left [] 0 left, ∀ met,
      ReadsAs (captureReading left) (fun name _ => name) valuation entry met →
      ReadsAs identityReading (readRename left avoid) valuation entry met := by
    intro entry inside met readsFirst
    have captured := captureDepth_eq_captureAt inside
    simp only [ReadsAs, identityReading, Option.some.injEq] at readsFirst ⊢
    cases kind : entry.restKind with
    | some _ =>
        have atCapture : captureAt left entry.occurrence.name = entry.depth := by
          have here := List.all_eq_true.mp rests entry inside
          simpa [kind] using here
        simp only [entryName, kind] at readsFirst ⊢
        rw [captureReading_at_capture (by rw [captured, atCapture]) met] at readsFirst
        exact Option.some.inj readsFirst
    | none =>
        simp only [entryName, kind, readRename] at readsFirst ⊢
        by_cases atCapture : captureAt left entry.occurrence.name = entry.depth
        · rw [ite_eq_left atCapture]
          rw [captureReading_at_capture (by rw [captured, atCapture]) met] at readsFirst
          exact Option.some.inj readsFirst
        · rw [ite_eq_right atCapture, reads _ (mem_offPairs.mpr ⟨entry, inside, kind, atCapture, rfl⟩)]
          by_cases below : captureAt left entry.occurrence.name ≤ entry.depth
          · exact ((captureReading_eq_some_iff below).mp readsFirst).symm
          · rw [captureReading_above (Nat.lt_of_not_le below)] at readsFirst
            cases readsFirst
  obtain ⟨⟨found, foundIn, foundValued⟩, readAll⟩ := transfer_pattern (captureAt left) left s [] 0 initial
    reference valued hyp
  rw [matchPatternReading_identity] at foundIn
  refine ⟨⟨found, matchPattern_sound foundIn, foundValued⟩, fun pair inside => ?_⟩
  obtain ⟨entry, member, kind, -, rfl⟩ := mem_offPairs.mp inside
  obtain ⟨met, readsMet⟩ := readAll entry member
  simp only [ReadsAs, entryName, kind] at readsMet
  by_contra above
  rw [captureReading_above (Nat.lt_of_not_le above)] at readsMet
  cases readsMet

/-- **The values of the fresh names of a left side**: each its metavariable's value lifted across the binders it sits
under beyond its capture. -/
def offValues (left : Pattern) (avoid : List String) (values : String → Pattern) : Bindings :=
  (offPairs left).map fun pair =>
    (readName avoid pair.1 pair.2, liftBVars 0 (pair.2 - captureAt left pair.1) (values pair.1))

theorem find?_offValues {left : Pattern} {avoid : List String} {values : String → Pattern} {pair : String × ℕ}
    (inside : pair ∈ offPairs left) :
    (offValues left avoid values).find? (·.1 == readName avoid pair.1 pair.2) =
      some (readName avoid pair.1 pair.2, liftBVars 0 (pair.2 - captureAt left pair.1) (values pair.1)) := by
  have present : ((offValues left avoid values).find? (·.1 == readName avoid pair.1 pair.2)).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, List.mem_map.mpr ⟨pair, inside, rfl⟩, by simp⟩
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp present
  have hit := List.find?_some found
  obtain ⟨other, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  obtain ⟨sameName, sameDepth⟩ := readName_inj (beq_iff_eq.mp hit)
  obtain ⟨x, e⟩ := pair
  obtain ⟨x', e'⟩ := other
  simp only at sameName sameDepth
  subst sameName
  subst sameDepth
  exact found

theorem mem_offValues {left : Pattern} {avoid : List String} {values : String → Pattern} {key : String}
    {value : Pattern} (inside : (key, value) ∈ offValues left avoid values) :
    ∃ pair ∈ offPairs left, key = readName avoid pair.1 pair.2 := by
  obtain ⟨pair, member, same⟩ := List.mem_map.mp inside
  exact ⟨pair, member, (Prod.mk.inj same).1.symm⟩

/-! ### Reference triples -/

/-- **A reference triple instance from data passes its premises at data bindings, binds what its left side and
premises bind, and its target is data when it closes its splices**, its left side read by the capture convention. -/
theorem readTriple_data (dataRows : DataRows relEnv language)
    {left right : Pattern} {premises : List Premise} (shape : TripleShape left right premises)
    (rows : OpenRows relEnv language (names left) premises)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closes : BagSettled final (kindedRests right)) :
    BindingsExtends initial final ∧ DataOn final ∧
      Hold relEnv language S (captureSitesOf left premises) DataOn final (names left) premises ∧
      (∀ x v, (x, v) ∈ final → x ∈ boundAfter (names left) premises) ∧
      ∀ {t : Pattern}, applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t → isData t = true := by
  obtain ⟨last, flows⟩ := shape.flows
  obtain ⟨covered, settled, bags⟩ := ReferenceRestMatching.matchPatternReading_binds
    (ReferenceRestMatching.captureReading_preservesClosedCollections left) left matched
  obtain ⟨-, facts⟩ := reading_facts (captureReading_keeps left) left s [] 0 initial matched
  obtain ⟨above, -, finalKeys, finalData, hold⟩ := premises_sound dataRows keeps flows rows nested covered
    (fun x v inside => (facts x v inside).1)
    (fun x v found => (facts x v (List.mem_of_find?_eq_some found)).2 data) settled bags passed
  refine ⟨above, finalData, hold, ?_, fun instance_ => Instantiation.moved_instance_data finalData _ 0 right
    shape.rightCanonical (bagSettled_kindedRests.mp closes).1 (bagSettled_kindedRests.mp closes).2 instance_⟩
  rw [← Flows.last_eq flows]
  exact finalKeys

end OffCapture

/-- **Steps of data that close their splices are data**, by the size of their witnesses. -/
theorem stepValid_data (dataRows : DataRows relEnv language)
    (readable : ∀ rule ∈ language.rewrites, captureReadable rule = true)
    (shapes : ∀ rule ∈ language.rewrites, TripleShape rule.left rule.right rule.premises)
    (rows : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises) :
    ∀ (n : ℕ) {witness : Witness} {s t : Pattern}, sizeOf witness < n → isData s = true →
      StepValid relEnv language s witness t → closes language witness = true → isData t = true
  | 0, _, _, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, _, _, _, small, data, valid, closed => by
      cases valid with
      | rule found matched passed reduced =>
        rename_i index rule initial final witnesses
        have member := List.mem_iff_getElem?.mpr ⟨index, found⟩
        rw [ruleReduct?_of_captureReadable (readable rule member)] at reduced
        obtain ⟨top, nested⟩ := (closes_rule_iff found passed).mp closed
        rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal, matchRule_of_captureReadable (readable rule member)] at matched
        exact (readTriple_data dataRows (shapes rule member) (rows rule member)
          (S := fun u v => ∃ w, sizeOf w < n ∧ StepValid relEnv language u w v ∧ closes language w = true)
          (fun _ _ uData ⟨_, wSmall, wValid, wClosed⟩ => stepValid_data dataRows readable shapes rows n wSmall
            uData wValid wClosed) data
          (fun step inside u v stepped =>
            ⟨step, by have := nested_lt (index := index) (initial := initial) inside; omega, stepped,
              nested step inside⟩)
          matched passed top).2.2.2.2 reduced

/-- **Steps of data from a source whose splices close are data.** -/
theorem step_data (dataRows : DataRows relEnv language)
    (readable : ∀ rule ∈ language.rewrites, captureReadable rule = true)
    (shapes : ∀ rule ∈ language.rewrites, TripleShape rule.left rule.right rule.premises)
    (rows : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises) {s t : Pattern}
    (closing : SplicesClose relEnv language s) (data : isData s = true) (stepped : Step relEnv language s t) :
    isData t = true := by
  obtain ⟨witness, valid⟩ := stepped
  exact stepValid_data dataRows readable shapes rows (sizeOf witness + 1) (Nat.lt_succ_self _) data valid
    (closing witness t valid)

end Mettapedia.GSLT.Compilation.Uniform.StepPremises

#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.premises_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.premises_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.step_data
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.splicesClose_of_within
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.step_iff_read
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.read_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.read_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.readTriple_data
