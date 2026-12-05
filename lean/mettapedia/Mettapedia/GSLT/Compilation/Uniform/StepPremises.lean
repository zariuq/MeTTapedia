import Mettapedia.GSLT.Compilation.Uniform.QueryPremises
import Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
import Mettapedia.GSLT.Compilation.Uniform.ReferenceRestMatching
import Batteries.Tactic.OpenPrivate
import Mettapedia.GSLT.Compilation.Uniform.Instantiation
import Mettapedia.OSLF.MeTTaIL.ReferenceStep
import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderTyping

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

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.StepPremises

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.OSLF.MeTTaIL.Substitution (checkFreshness)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (StepValid PremiseValid PremisesValid ForAllValid Witness Step stepDepth
  ruleReduct?_of_readsByCapture readsByCapture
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

variable (relEnv : RelationEnv) (language : LanguageDef) in
/-- **What a premise states**, for a relation `S` of steps and binding sites `sites`, under the bindings of an
instance, with the names `visible` bound before it. Its inputs are read at the visible names, a name not bound yet
standing for itself: a query's arguments match a row its relation offers for the arguments read so, every name
the match binds read as the bindings read it; its step source,
instantiated scope-correctly at its depth, is related by `S` to a term its target matches, reading every name as the
bindings do; its freshness condition holds; and for each
element of its collection the body holds, at the body's binding sites (`bodySites`), under bindings of the kind `good`
that agree, on the parameter and the visible names, with the bindings and the parameter bound to the element. -/
def PremiseHolds (S : Pattern → Pattern → Prop) (sites : Pattern) (good : Bindings → Prop) :
    List String → Bindings → Premise → Prop
  | visible, bindings, .relationQuery relation arguments =>
      ∃ row ∈ queryRows relEnv language relation (arguments.map (applyBindings (restrict bindings visible))),
        ∃ found, MatchArgsRel arguments row found ∧ BindingsValued found (lookupOrFvar bindings)
  | visible, bindings, .freshness condition => FreshHolds (restrict bindings visible) condition
  | visible, bindings, .congruence source target =>
      ∃ candidate, S (applyBindingsScoped sites (restrict bindings visible)
          (stepDepth sites (.congruence source target)) source) candidate ∧
        ∃ found, MatchRel target candidate found ∧ BindingsValued found (lookupOrFvar bindings)
  | visible, bindings, .scopedStep step =>
      ∃ candidate, S (applyBindingsScoped sites (restrict bindings visible) (stepDepth sites (.scopedStep step))
          step.source) candidate ∧ ∃ found, MatchRel step.target candidate found ∧
        BindingsValued found (lookupOrFvar bindings)
  | visible, bindings, .forAll collection parameter body =>
      ∃ kind elements, lookupOrFvar (restrict bindings visible) collection = .collection kind elements none ∧
        ∀ element ∈ elements, ∃ result : Bindings, good result ∧
          (∀ name ∈ parameter :: visible,
            lookupOrFvar result name = lookupOrFvar (bindParameter bindings parameter element) name) ∧
          PremiseHolds S (bodySites sites collection parameter) good (scopeOf visible parameter) result body

variable (relEnv : RelationEnv) (language : LanguageDef) in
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

variable (relEnv : RelationEnv) (language : LanguageDef) in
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

theorem openRows_of_closed {relEnv : RelationEnv} {language : LanguageDef} {bound : List String}
    {premises : List Premise} (closed : openQueries bound premises = []) : OpenRows relEnv language bound premises := by
  intro query inside
  rw [closed] at inside
  exact absurd inside List.not_mem_nil

theorem OpenRows.tail {relEnv : RelationEnv} {language : LanguageDef} {bound : List String} {premise : Premise}
    {premises : List Premise} (rows : OpenRows relEnv language bound (premise :: premises)) :
    OpenRows relEnv language (nextBound bound premise) premises :=
  fun query inside => rows query (List.mem_append_right _ inside)

theorem OpenRows.body {relEnv : RelationEnv} {language : LanguageDef} {bound : List String}
    {collection parameter : String} {body : Premise} {premises : List Premise}
    (rows : OpenRows relEnv language bound (.forAll collection parameter body :: premises)) :
    OpenRows relEnv language (scopeOf bound parameter) [body] :=
  fun query inside => rows query (List.mem_append_left _ (by simpa [openQueries, premiseOpenQueries] using inside))

theorem OpenRows.here {relEnv : RelationEnv} {language : LanguageDef} {bound : List String} {relation : String}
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
theorem openRows_eq {relEnv : RelationEnv} {language : LanguageDef}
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

open private resolveFreshVarName from Mettapedia.OSLF.MeTTaIL.Engine in
theorem resolve_iff (bindings : Bindings) (varName name : String) :
    resolveFreshVarName bindings varName = some name ↔ lookupOrFvar bindings varName = .fvar name := by
  simp only [resolveFreshVarName, Bindings.lookup, lookupOrFvar, applyBindings]
  cases bindings.find? (·.1 == varName) with
  | none => simp
  | some entry =>
      obtain ⟨key, value⟩ := entry
      cases value <;> simp

open private resolveFreshVarName from Mettapedia.OSLF.MeTTaIL.Engine in
/-- **The evaluator passes a freshness condition** exactly when it holds, and keeps the bindings. -/
theorem fresh_mem {relEnv : RelationEnv} {language : LanguageDef} {bindings result : Bindings}
    {condition : FreshnessCondition} :
    result ∈ premiseStepWithEnv relEnv language bindings (.freshness condition) ↔
      result = bindings ∧ FreshHolds bindings condition := by
  simp only [premiseStepWithEnv]
  constructor
  · intro inside
    split at inside
    · rename_i name resolved
      split at inside
      · rename_i checked
        exact ⟨List.mem_singleton.mp inside, name, (resolve_iff bindings condition.varName name).mp resolved, checked⟩
      · exact absurd inside List.not_mem_nil
    · exact absurd inside List.not_mem_nil
  · rintro ⟨rfl, name, looked, checked⟩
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

variable {relEnv : RelationEnv} {language : LanguageDef}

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
      ∃ candidate, S (applyBindingsScoped sites (restrict bindings visible) (stepDepth sites premise) source)
          candidate ∧ ∃ found, MatchRel target candidate found ∧ BindingsValued found (lookupOrFvar bindings) := by
  cases premise <;> simp_all [stepEndpoints, PremiseHolds]

theorem PremiseHolds.mono {S S' : Pattern → Pattern → Prop} (wider : ∀ u v, S u v → S' u v) {sites : Pattern}
    {good good' : Bindings → Prop} (better : ∀ bindings, good bindings → good' bindings) :
    ∀ {visible : List String} {bindings : Bindings} (premise : Premise),
      PremiseHolds relEnv language S sites good visible bindings premise →
      PremiseHolds relEnv language S' sites good' visible bindings premise
  | _, _, .relationQuery _ _, holds => holds
  | _, _, .freshness _, holds => holds
  | _, _, .congruence _ _, holds => holds.imp fun _ found => ⟨wider _ _ found.1, found.2⟩
  | _, _, .scopedStep _, holds => holds.imp fun _ found => ⟨wider _ _ found.1, found.2⟩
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
  | step endpoints _ _ _ => cases premise <;> simp_all [isBase, stepEndpoints]
  | forAll _ _ => simp [isBase] at base

/-- **A witness of a step premise** steps the source, instantiated scope-correctly at the premise's depth, to a
candidate that the target matches. -/
theorem premiseValid_step {sites : Pattern} {bindings result : Bindings} {premise : Premise} {source target : Pattern}
    {witness : Witness} (endpoints : stepEndpoints premise = some (source, target))
    (valid : PremiseValid relEnv language sites bindings premise witness result) :
    ∃ step candidate matched, witness = .premiseStep step candidate matched result ∧
      StepValid relEnv language (applyBindingsScoped sites bindings (stepDepth sites premise) source) step candidate ∧
      matched ∈ matchPattern target candidate ∧ mergeBindings bindings matched = some result := by
  cases valid with
  | base base _ => cases premise <;> simp_all [isBase, stepEndpoints]
  | step endpoints' stepped matched merged =>
      rw [endpoints] at endpoints'
      simp only [Option.some.injEq, Prod.mk.injEq] at endpoints'
      obtain ⟨rfl, rfl⟩ := endpoints'
      exact ⟨_, _, _, rfl, stepped, matched, merged⟩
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
  | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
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
      | step _ stepped _ _ => exact ⟨_, _, stepped⟩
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
          obtain ⟨rfl, -⟩ := fresh_mem.mp member
          exact extends_refl _
      | relationQuery relation arguments =>
          obtain ⟨_, _, _, _, merged⟩ := mem_query.mp member
          exact fun _ _ held => mergeBindings_subsumed_left merged held
      | congruence _ _ => simp [isBase] at base
      | scopedStep _ => simp [isBase] at base
      | forAll _ _ _ => simp [isBase] at base
  | step _ _ _ merged => exact fun _ _ held => mergeBindings_subsumed_left merged held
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
  def closes (language : LanguageDef) : Witness → Bool
    | .rule index initial witnesses =>
        (match language.rewrites[index]? with
          | some rule => bagsSettled (finalOf initial witnesses) (kindedRests rule.right)
          | none => false) && premisesClose language witnesses
    | _ => false

  /-- Whether every step some premise witnesses take closes its splices. -/
  def premisesClose (language : LanguageDef) : List Witness → Bool
    | [] => true
    | witness :: witnesses => premiseCloses language witness && premisesClose language witnesses

  /-- Whether every step a premise witness takes closes its splices. -/
  def premiseCloses (language : LanguageDef) : Witness → Bool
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
      obtain ⟨step, candidate, matched, rfl, stepped, matchedIn, merged⟩ := premiseValid_step endpoints head
      have seedNext := fun name value held => mergeBindings_subsumed_left merged (x := name) (v := value) held
      have matchedNext : BindingsExtends matched next := fun _ _ held => mergeBindings_subsumed_right merged held
      have sourceData : isData (applyBindingsScoped sites seed (stepDepth sites premise) source) = true :=
        Instantiation.scoped_data values sites _ source sourceCanonical
          (fun rest inside => (restsSettled rest inside).elim (settled rest) (bagsSettled (rest, .vec)))
          (fun pair inside => bagsSettled pair (bagsWithin pair inside))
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
      have sourceIs : applyBindingsScoped sites (restrict final bound) (stepDepth sites premise) source =
          applyBindingsScoped sites seed (stepDepth sites premise) source :=
        Instantiation.applyBindingsScoped_agree sites _ source fun name _ =>
          (lookupOrFvar_point keys (fun _ member => lookup_of_extends covered seedFinal member) name).symm
      refine ⟨seedFinal, finalCovered, finalKeys, finalData, (premiseHolds_step endpoints).mpr
        ⟨candidate, by rw [sourceIs]; exact related', matched, related,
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
    have sourceIs : applyBindingsScoped sites seed (stepDepth sites premise) source =
        applyBindingsScoped sites (restrict witness bound) (stepDepth sites premise) source :=
      Instantiation.applyBindingsScoped_agree sites _ source fun name _ =>
        lookupOrFvar_point keys (fun _ member => lookup_of_valued valued covered member) name
    obtain ⟨candidate, ⟨step, stepped⟩, found, related, foundValued⟩ := (premiseHolds_step endpoints).mp hold.1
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
      .cons (.step endpoints (sourceIs ▸ stepped) (matchPattern_iff_matchRel.mpr related) merged) rest,
      finalCovered, finalKeys, finalValued⟩
  | @fresh _ _ bound last condition premises _ _ _ ih =>
    intro seed covered keys valued hold
    obtain ⟨final, witnesses, found, finalCovered, finalKeys, finalValued⟩ :=
      ih witness settled restsBound covered keys valued hold.2
    refine ⟨final, .base seed :: witnesses, .cons (.base rfl (fresh_mem.mpr ⟨rfl, ?_⟩)) found, finalCovered,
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
binding sites, and the right side instantiated scope-correctly by what they bound is the target. -/
def TripleAt (left right : Pattern) (premises : List Premise) (s t : Pattern) : Prop :=
  ∃ initial final witnesses, MatchRel left s initial ∧
    PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
      applyBindingsScoped (captureSitesOf left premises) final 0 right = t

/-- The plain triple compiler reads equal subterms for a repeated metavariable
on the left, and constructs the right side at its capture sites. These are
independent conditions on a binding declaration. -/
def captureCompatible (rule : RewriteRule) : Bool :=
  DirectLeftMatching.admits rule && readsByCapture rule

theorem captureCompatible_match {rule : RewriteRule} (ok : captureCompatible rule = true)
    (source : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule rule source = matchPattern rule.left source :=
  DirectLeftMatching.matchRule_eq_matchPattern (Bool.and_eq_true_iff.mp ok).1 source

theorem captureCompatible_reduct {rule : RewriteRule} (ok : captureCompatible rule = true) :
    readsByCapture rule = true := (Bool.and_eq_true_iff.mp ok).2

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
      rw [ruleReduct?_of_readsByCapture (captureCompatible_reduct (byCapture rule member))] at reduced
      cases reduced
      rw [captureCompatible_match (byCapture rule member)] at matched
      exact ⟨rule, member, initial, final, witnesses, matchPattern_sound matched, passed, rfl⟩
  · rintro ⟨rule, member, initial, final, witnesses, matched, passed, rfl⟩
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    exact ⟨_, .rule found (by rw [captureCompatible_match (byCapture rule member)]; exact matchPattern_iff_matchRel.mpr matched)
      passed (ruleReduct?_of_readsByCapture (captureCompatible_reduct (byCapture rule member)) final)⟩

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
      isData (applyBindingsScoped (captureSitesOf left premises) final 0 right) = true := by
  obtain ⟨last, flows⟩ := shape.flows
  obtain ⟨covered, settled, bags⟩ := MatchesAndInstances.match_binds left matched
  obtain ⟨above, -, -, finalData, hold⟩ := premises_sound dataRows keeps flows rows nested covered
    (MatchesAndInstances.match_functional left matched).2 (MatchesAndInstances.match_data left data matched) settled
    bags passed
  exact ⟨above, finalData, hold, Instantiation.scoped_data finalData _ 0 right shape.rightCanonical
    (bagSettled_kindedRests.mp closes).1 (bagSettled_kindedRests.mp closes).2⟩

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

/-- **Steps of data that close their splices are data**, by the size of their witnesses. -/
theorem stepValid_data (dataRows : DataRows relEnv language)
    (byCapture : ∀ rule ∈ language.rewrites, captureCompatible rule = true)
    (shapes : ∀ rule ∈ language.rewrites, TripleShape rule.left rule.right rule.premises)
    (rows : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises) :
    ∀ (n : ℕ) {witness : Witness} {s t : Pattern}, sizeOf witness < n → isData s = true →
      StepValid relEnv language s witness t → closes language witness = true → isData t = true
  | 0, _, _, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, _, _, _, small, data, valid, closed => by
      cases valid with
      | rule found matched passed reduced =>
        rename_i index rule initial final witnesses
        rw [ruleReduct?_of_readsByCapture (captureCompatible_reduct (byCapture rule (List.mem_iff_getElem?.mpr ⟨index, found⟩)))] at reduced
        cases reduced
        obtain ⟨top, nested⟩ := (closes_rule_iff found passed).mp closed
        rw [captureCompatible_match (byCapture rule (List.mem_iff_getElem?.mpr ⟨index, found⟩))] at matched
        exact (triple_data dataRows (shapes rule (List.mem_iff_getElem?.mpr ⟨index, found⟩))
          (rows rule (List.mem_iff_getElem?.mpr ⟨index, found⟩))
          (S := fun u v => ∃ w, sizeOf w < n ∧ StepValid relEnv language u w v ∧ closes language w = true)
          (fun _ _ uData ⟨_, wSmall, wValid, wClosed⟩ => stepValid_data dataRows byCapture shapes rows n wSmall
            uData wValid wClosed) data
          (fun step inside u v stepped =>
            ⟨step, by have := nested_lt (index := index) (initial := initial) inside; omega, stepped,
              nested step inside⟩)
          (matchPattern_sound matched) passed top).2.2.2

/-- **Steps of data from a source whose splices close are data.** -/
theorem step_data (dataRows : DataRows relEnv language)
    (byCapture : ∀ rule ∈ language.rewrites, captureCompatible rule = true)
    (shapes : ∀ rule ∈ language.rewrites, TripleShape rule.left rule.right rule.premises)
    (rows : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises) {s t : Pattern}
    (closing : SplicesClose relEnv language s) (data : isData s = true) (stepped : Step relEnv language s t) :
    isData t = true := by
  obtain ⟨witness, valid⟩ := stepped
  exact stepValid_data dataRows byCapture shapes rows (sizeOf witness + 1) (Nat.lt_succ_self _) data valid
    (closing witness t valid)

end Mettapedia.GSLT.Compilation.Uniform.StepPremises

#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.premises_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.premises_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.step_data
#print axioms Mettapedia.GSLT.Compilation.Uniform.StepPremises.splicesClose_of_within
