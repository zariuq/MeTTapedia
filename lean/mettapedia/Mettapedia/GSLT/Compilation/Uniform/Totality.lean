module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquations

/-!
# The compiler is total on the well-formed presentations it reads

A presentation is **well-formed** (`WellFormed`) when it validates and the sorted theory reads every rule and equation
of it:

* **a rule** (`RuleWellFormed`): matching sorts its instances on closed object terms
  (`SortedRewriting.MatchSorted`, over the binder contexts with no collection-typed binder). Its sides and premises are
  typed, each premise under binders as many as the depth at which it steps, its instance variables are bound by its
  left side or a premise (a variable only quantified bodies bind is
  bound inside its body, once per element, and is no instance variable), its step premises read only what is bound
  before them, and its right rests splice;
* **an equation** (`EquationWellFormed`): read by the ordinary matcher (`readsRaw`), each orientation that binds its
  variables matches sorted at its sorts, at the scope its sides give (`TypedEquations.OrientationsMatchSorted`), its
  premises with it; read under its binding declaration, it declares distinct names: the bindings matching an object
  term against a side typed against the declaration are then sorted at the scope of the typing
  (`TypedEquations.declaredBindings_sorted`).

None of these conditions mentions the compiler: each says that the sorted theory gives the declaration its meaning.

A presentation is **compilable** (`Compilable`) when the compiler reads the shape of each of its rules and equations:

* **a rule** (`RuleCompilable`): its premises' patterns carry no binder display names, as those of every canonical
  presentation do (`premiseCanonical_eraseBinderMetadata`); its freshness tests read only rests that matching bound to
  collections of their kinds (`freshFlows`): a test is not matched again, and a rest bound otherwise is read by its
  name, not by its value; and under a binding declaration, both sides agree with the capture convention
  (`StepPremises.captureCompatible`), the reading of its compiled triple, while a rule without one agrees with it by
  its typing (`captureCompatible_of_ruleTyping`). A rule whose binding declaration is not the capture convention is
  refused (`DemandRules.ruleClause`);
* **an equation** (`EquationCompilable`): an orientation of it has clauses (`EquationRules.orientationEmitted`): it
  binds the variables of its instances and is typed at a sort its sides determine. An equation no orientation of which
  is typed and binds its variables has no sorted instance (`EquationSorts.bindsDeclared_of_sorted`), and the compiler
  compiles no equation to no generator. Read by the ordinary matcher, its premises' patterns carry no binder display
  names, and the freshness tests of each orientation with clauses read only matched rests. Read under its binding
  declaration, the clauses under the declaration read each orientation with clauses
  (`EquationRules.orientationDeclaredReads`): the equation is premise-free, its sides hold no rest and no explicit
  substitution and the same names, its produced side is canonical, and each occurrence of a metavariable there is a
  renaming of its value.

**The theorem** (`clausesOf_total`): the clauses of a well-formed, compilable presentation are computed for every
supply, with no refusal; `compile_total` states it for the compiler's entry point, which compiles the canonical
presentation. Paired with the correctness theorems, the compiled program of such a presentation derives exactly the
reference steps on typed terms (`wellFormed_step_iff_typed`), and its run reaches exactly what the sorted GSLT reaches
modulo its equations (`wellFormed_reach_iff`). Both ask more. The step asks that the presentation decide the element
types of its collections (`CollectionChoiceDeterministic`), read its rules by capture (`ReferenceProfile`), and type
its redexes at the source's sort over a family of contexts (`SortedRewriting.TypesRedexesAt`), with a relation
environment that answers requests of data with data and offers rows of object terms of the declared argument types.
The reach asks besides that the presentation type its redexes at a set of sorts holding the place's sort
(`SortedRewriting.TypesRedexesOn`), read its equations on object terms at those sorts
(`TypedEquations.EquationsOnObjects`), be run over a supply for the names its converses choose
(`TypedEquations.SuppliesChoices`), and be read in a context of a family closed under the binders of the place
(`TypedEquations.BindersClosed`).

**The proof** reads each check of the compiler off the typing:

* the lowerings of patterns (`matchRow_some`, `requestRow_some`, `buildRow_some`) succeed when no bag or set rest is a
  vector rest the clause carries as a list, and a typing declares each name at one collection kind
  (`declared_of_typed`, `kind_unique`); the goals of an instantiation all have converses (`buildRow_reversible`);
* the premises are of the shapes the compiler reads (`premises_flows`): a step premise's source reads only rests
  matched before it, of the kinds the typing declares, and so does a freshness test;
* every rest of a right side is a rest of the left side of its kind, or a name the left side or a premise binds
  (`MatchSorted.declaredBound`);
* the clauses under a binding declaration carry no rest as a list, so they are lowered whenever the declaration reads
  the orientation (`declaredTriple_some`, `declaredConverse_some`);
* an equation has an orientation with clauses, so it is neither unsorted, untyped nor unbound, and only the
  orientations with clauses are read.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.Totality

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic
open RootRewritesOnTheStep (labelCode symTerm appTerm)
open DemandTransformation (Goal Clause)
open OrderedMatching (names namesList)
open MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList)
open CollectionMatching (matchRow matchRows pickGoals)
open Requests (requestRow? requestRows?)
open Instantiation (buildRow buildRows buildConverse? buildConverses lifted)
open StepPremises (kindedRests kindedRestsList Flows boundAfter nextBound scopeOf)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope readsRaw)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule orientedRule_premises)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (rootSorts candidates)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (MetaContext ScopedHasType captureContext captureContext_sound
  ruleUseContext ruleUseContext_sound instanceContext premiseContext instanceContext_premiseContext RuleTyping
  PremiseTyping StepPremiseTyping MatchSorted
  readsFrom flowsFrom premiseRests restNames restNamesList stepSource? mem_of_ofList_eq_some
  collectionFreeContexts)
open DemandRules (premiseGoal premiseGoals premiseFlows? flows? stepChecked spliceable tripleChecked tripleClause
  converseClause stepGoals forAllGoals quantifiedAt Quantified)

/-! ## The lowerings succeed when no name is both a list and a bag -/

mutual
  /-- A pattern is matched whenever none of its bag or set rests is carried as a vector rest's list. -/
  theorem matchRow_some {rests avoid : List String} : ∀ (p : Pattern) (next : ℕ),
      (∀ pair ∈ bagRests p, pair.1 ∉ rests) → ∃ found, matchRow rests avoid next p = some found
    | .fvar _, _, _ => ⟨_, rfl⟩
    | .bvar _, _, _ => ⟨_, rfl⟩
    | .apply _ arguments, next, apart => by
        obtain ⟨found, is⟩ := matchRows_some (rests := rests) (avoid := avoid) arguments next (symTerm 0)
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [matchRow, is]; rfl⟩
    | .collection .vec elements none, next, apart => by
        obtain ⟨found, is⟩ := matchRows_some (rests := rests) (avoid := avoid) elements next (symTerm 0)
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [matchRow, is]; rfl⟩
    | .collection .vec elements (some rest), next, apart => by
        by_cases inRests : rest ∈ rests
        · obtain ⟨found, is⟩ := matchRows_some (rests := rests) (avoid := avoid) elements next
            (.var (labelCode rest)) (by simpa [bagRests] using apart)
          exact ⟨_, by simp [matchRow, inRests, is]; rfl⟩
        · obtain ⟨found, is⟩ := matchRows_some (rests := rests) (avoid := avoid) elements (next + 1)
            (.var (CollectionMatching.listUnknown avoid next)) (by simpa [bagRests] using apart)
          exact ⟨_, by simp [matchRow, inRests, is]; rfl⟩
    | .collection .hashBag elements rest, next, apart => by
        have outside : rest.all (fun name => !rests.contains name) = true := by
          cases rest with
          | none => rfl
          | some name =>
              have := apart (name, .hashBag) (by simp [bagRests])
              simpa using this
        obtain ⟨found, is⟩ := pickGoals_some (rests := rests) (avoid := avoid) (next + 1) .hashBag
          (.var (CollectionMatching.listUnknown avoid next)) elements rest
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp only [matchRow, outside, ite_true, is, Option.map_some]; rfl⟩
    | .collection .hashSet elements rest, next, apart => by
        have outside : rest.all (fun name => !rests.contains name) = true := by
          cases rest with
          | none => rfl
          | some name =>
              have := apart (name, .hashSet) (by simp [bagRests])
              simpa using this
        obtain ⟨found, is⟩ := pickGoals_some (rests := rests) (avoid := avoid) (next + 1) .hashSet
          (.var (CollectionMatching.listUnknown avoid next)) elements rest
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp only [matchRow, outside, ite_true, is, Option.map_some]; rfl⟩
    | .lambda _ body, next, apart => by
        obtain ⟨found, is⟩ := matchRow_some (rests := rests) (avoid := avoid) body next
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [matchRow, is]; rfl⟩
    | .multiLambda _ _ body, next, apart => by
        obtain ⟨found, is⟩ := matchRow_some (rests := rests) (avoid := avoid) body next
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [matchRow, is]; rfl⟩
    | .subst body value, next, apart => by
        obtain ⟨bodyFound, bodyIs⟩ := matchRow_some (rests := rests) (avoid := avoid) body next
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        obtain ⟨valueFound, valueIs⟩ := matchRow_some (rests := rests) (avoid := avoid) value bodyFound.2.2
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp [matchRow, bodyIs, valueIs]; rfl⟩

  theorem matchRows_some {rests avoid : List String} : ∀ (ps : List Pattern) (next : ℕ) (close : Tm),
      (∀ pair ∈ bagRestsList ps, pair.1 ∉ rests) → ∃ found, matchRows rests avoid next ps close = some found
    | [], _, _, _ => ⟨_, rfl⟩
    | p :: ps, next, close, apart => by
        obtain ⟨head, headIs⟩ := matchRow_some (rests := rests) (avoid := avoid) p next
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        obtain ⟨tail, tailIs⟩ := matchRows_some (rests := rests) (avoid := avoid) ps head.2.2 close
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        exact ⟨_, by simp [matchRows, headIs, tailIs]; rfl⟩

  theorem pickGoals_some {rests avoid : List String} : ∀ (next : ℕ) (kind : CollType) (list : Tm)
      (elements : List Pattern) (rest : Option String), (∀ pair ∈ bagRestsList elements, pair.1 ∉ rests) →
      ∃ found, pickGoals rests avoid next kind list elements rest = some found
    | _, _, _, [], _, _ => ⟨_, rfl⟩
    | next, kind, list, element :: elements, rest, apart => by
        obtain ⟨head, headIs⟩ := matchRow_some (rests := rests) (avoid := avoid) element next
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        obtain ⟨tail, tailIs⟩ := pickGoals_some (rests := rests) (avoid := avoid) (head.2.2 + 1) kind
          (.var (CollectionMatching.listUnknown avoid head.2.2)) elements rest
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        exact ⟨_, by simp [pickGoals, headIs, tailIs]; rfl⟩
end

mutual
  /-- A pattern is asked whenever none of its bag or set rests bound before is carried as a vector rest's list. -/
  theorem requestRow_some {rests avoid bound : List String} : ∀ (p : Pattern) (next : ℕ),
      (∀ pair ∈ bagRests p, pair.1 ∈ bound → pair.1 ∉ rests) →
      ∃ found, requestRow? rests avoid bound next p = some found
    | .fvar _, _, _ => ⟨_, rfl⟩
    | .bvar _, _, _ => ⟨_, rfl⟩
    | .apply _ arguments, next, apart => by
        obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) arguments next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [requestRow?, is]; rfl⟩
    | .collection .vec elements none, next, apart => by
        obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [requestRow?, is]; rfl⟩
    | .collection .vec elements (some rest), next, apart => by
        have inner : ∀ pair ∈ bagRestsList elements, pair.1 ∈ bound → pair.1 ∉ rests := by
          simpa [bagRests] using apart
        by_cases inRests : rest ∈ rests
        · obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
            (.var (labelCode rest)) inner
          exact ⟨_, by simp [requestRow?, inRests, is]; rfl⟩
        · by_cases inBound : rest ∈ bound
          · obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements
              (next + 1) (.var (CollectionMatching.listUnknown avoid next)) inner
            exact ⟨_, by simp [requestRow?, inRests, inBound, is]; rfl⟩
          · obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
              (symTerm 0) inner
            exact ⟨_, by simp [requestRow?, inRests, inBound, is]; rfl⟩
    | .collection .hashBag elements none, next, apart => by
        obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [requestRow?, is]; rfl⟩
    | .collection .hashBag elements (some rest), next, apart => by
        have inner : ∀ pair ∈ bagRestsList elements, pair.1 ∈ bound → pair.1 ∉ rests :=
          fun pair inside => apart pair (by simp [bagRests, inside])
        by_cases inBound : rest ∈ bound
        · have outside : rest ∉ rests := apart (rest, .hashBag) (by simp [bagRests]) inBound
          obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements
            (next + 1) (.var (CollectionMatching.listUnknown avoid next)) inner
          exact ⟨_, by simp [requestRow?, inBound, outside, is]; rfl⟩
        · obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
            (symTerm 0) inner
          exact ⟨_, by simp [requestRow?, inBound, is]; rfl⟩
    | .collection .hashSet elements none, next, apart => by
        obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [requestRow?, is]; rfl⟩
    | .collection .hashSet elements (some rest), next, apart => by
        have inner : ∀ pair ∈ bagRestsList elements, pair.1 ∈ bound → pair.1 ∉ rests :=
          fun pair inside => apart pair (by simp [bagRests, inside])
        by_cases inBound : rest ∈ bound
        · have outside : rest ∉ rests := apart (rest, .hashSet) (by simp [bagRests]) inBound
          obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements
            (next + 1) (.var (CollectionMatching.listUnknown avoid next)) inner
          exact ⟨_, by simp [requestRow?, inBound, outside, is]; rfl⟩
        · obtain ⟨found, is⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) elements next
            (symTerm 0) inner
          exact ⟨_, by simp [requestRow?, inBound, is]; rfl⟩
    | .lambda _ body, next, apart => by
        obtain ⟨found, is⟩ := requestRow_some (rests := rests) (avoid := avoid) (bound := bound) body next
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [requestRow?, is]; rfl⟩
    | .multiLambda _ _ body, next, apart => by
        obtain ⟨found, is⟩ := requestRow_some (rests := rests) (avoid := avoid) (bound := bound) body next
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [requestRow?, is]; rfl⟩
    | .subst body value, next, apart => by
        obtain ⟨bodyFound, bodyIs⟩ := requestRow_some (rests := rests) (avoid := avoid) (bound := bound) body next
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        obtain ⟨valueFound, valueIs⟩ := requestRow_some (rests := rests) (avoid := avoid) (bound := bound) value
          bodyFound.2.2 (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp [requestRow?, bodyIs, valueIs]; rfl⟩

  theorem requestRows_some {rests avoid bound : List String} : ∀ (ps : List Pattern) (next : ℕ) (close : Tm),
      (∀ pair ∈ bagRestsList ps, pair.1 ∈ bound → pair.1 ∉ rests) →
      ∃ found, requestRows? rests avoid bound next ps close = some found
    | [], _, _, _ => ⟨_, rfl⟩
    | p :: ps, next, close, apart => by
        obtain ⟨head, headIs⟩ := requestRow_some (rests := rests) (avoid := avoid) (bound := bound) p next
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        obtain ⟨tail, tailIs⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) ps head.2.2 close
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        exact ⟨_, by simp [requestRows?, headIs, tailIs]; rfl⟩
end

mutual
  /-- A pattern is instantiated whenever none of its bag or set rests is carried as a vector rest's list. -/
  theorem buildRow_some {rests avoid : List String} {sites : Pattern} : ∀ (p : Pattern) (depth next : ℕ),
      (∀ pair ∈ bagRests p, pair.1 ∉ rests) → ∃ found, buildRow rests avoid sites depth next p = some found
    | .fvar _, _, _, _ => ⟨_, rfl⟩
    | .bvar _, _, _, _ => ⟨_, rfl⟩
    | .apply _ arguments, depth, next, apart => by
        obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth arguments next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [buildRow, is]; rfl⟩
    | .lambda _ body, depth, next, apart => by
        obtain ⟨found, is⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) body (depth + 1) next
          (by simpa [bagRests] using apart)
        exact ⟨_, by simp [buildRow, is]; rfl⟩
    | .multiLambda arity _ body, depth, next, apart => by
        obtain ⟨found, is⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) body (depth + arity)
          next (by simpa [bagRests] using apart)
        exact ⟨_, by simp [buildRow, is]; rfl⟩
    | .subst body value, depth, next, apart => by
        obtain ⟨bodyFound, bodyIs⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) body
          (depth + 1) next (fun pair inside => apart pair (by simp [bagRests, inside]))
        obtain ⟨valueFound, valueIs⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) value depth
          bodyFound.2.2 (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp [buildRow, bodyIs, valueIs]; rfl⟩
    | .collection .vec elements none, depth, next, apart => by
        obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [buildRow, is]; rfl⟩
    | .collection .vec elements (some rest), depth, next, apart => by
        have inner : ∀ pair ∈ bagRestsList elements, pair.1 ∉ rests := by simpa [bagRests] using apart
        by_cases inRests : rest ∈ rests
        · obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements
            (next + 1) (Instantiation.moved true sites rest depth (labelCode rest)
              (CollectionMatching.listUnknown avoid next)).1 inner
          exact ⟨_, by simp [buildRow, inRests, is]; rfl⟩
        · obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements
            (next + 2) (Instantiation.moved true sites rest depth
              (CollectionMatching.listUnknown avoid next) (CollectionMatching.listUnknown avoid (next + 1))).1 inner
          exact ⟨_, by simp [buildRow, inRests, is]; rfl⟩
    | .collection .hashBag elements none, depth, next, apart => by
        obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [buildRow, is]; rfl⟩
    | .collection .hashBag elements (some rest), depth, next, apart => by
        have outside : rest ∉ rests := apart (rest, .hashBag) (by simp [bagRests])
        obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements
          (next + 2) (Instantiation.moved true sites rest depth
            (CollectionMatching.listUnknown avoid next) (CollectionMatching.listUnknown avoid (next + 1))).1
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp [buildRow, outside, is]; rfl⟩
    | .collection .hashSet elements none, depth, next, apart => by
        obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements next
          (symTerm 0) (by simpa [bagRests] using apart)
        exact ⟨_, by simp [buildRow, is]; rfl⟩
    | .collection .hashSet elements (some rest), depth, next, apart => by
        have outside : rest ∉ rests := apart (rest, .hashSet) (by simp [bagRests])
        obtain ⟨found, is⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth elements
          (next + 2) (Instantiation.moved true sites rest depth
            (CollectionMatching.listUnknown avoid next) (CollectionMatching.listUnknown avoid (next + 1))).1
          (fun pair inside => apart pair (by simp [bagRests, inside]))
        exact ⟨_, by simp [buildRow, outside, is]; rfl⟩

  theorem buildRows_some {rests avoid : List String} {sites : Pattern} : ∀ (depth : ℕ) (ps : List Pattern)
      (next : ℕ) (close : Tm), (∀ pair ∈ bagRestsList ps, pair.1 ∉ rests) →
      ∃ found, buildRows rests avoid sites depth next ps close = some found
    | _, [], _, _, _ => ⟨_, rfl⟩
    | depth, p :: ps, next, close, apart => by
        obtain ⟨head, headIs⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) p depth next
          (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        obtain ⟨tail, tailIs⟩ := buildRows_some (rests := rests) (avoid := avoid) (sites := sites) depth ps head.2.2
          close (fun pair inside => apart pair (by simp [bagRestsList, inside]))
        exact ⟨_, by simp [buildRows, headIs, tailIs]; rfl⟩
end

/-! ## The goals of an instantiation have converses -/

theorem buildConverse_lifting {relation : ℕ}
    (lifting : relation = ScopeClauses.liftRelation ∨ relation = ScopeClauses.liftListRelation) (a b output : Tm) :
    ∃ converse, buildConverse? (.ask relation (appTerm a b) output) = some converse := by
  rcases lifting with rfl | rfl
  · exact ⟨_, by simp [buildConverse?, Instantiation.splitRow?_appTerm]; rfl⟩
  · exact ⟨_, by simp [buildConverse?, Instantiation.splitRow?_appTerm,
      show ScopeClauses.liftListRelation ≠ ScopeClauses.liftRelation by decide]; rfl⟩

theorem lifted_reversible {relation : ℕ}
    (lifting : relation = ScopeClauses.liftRelation ∨ relation = ScopeClauses.liftListRelation)
    (shift source fresh : ℕ) :
    ∀ g ∈ (lifted relation shift source fresh).2, ∃ converse, buildConverse? g = some converse := by
  intro g inside
  unfold lifted at inside
  split at inside
  · exact absurd inside List.not_mem_nil
  · rw [List.mem_singleton] at inside
    subst inside
    exact buildConverse_lifting lifting _ _ _

theorem buildConverse_lowering {relation : ℕ}
    (lowering : relation = ScopeClauses.lowerRelation ∨ relation = ScopeClauses.lowerListRelation) (a b output : Tm) :
    ∃ converse, buildConverse? (.ask relation (appTerm a b) output) = some converse := by
  rcases lowering with rfl | rfl
  · exact ⟨_, by simp [buildConverse?, Instantiation.splitRow?_appTerm,
      show ScopeClauses.lowerRelation ≠ ScopeClauses.liftRelation by decide,
      show ScopeClauses.lowerRelation ≠ ScopeClauses.liftListRelation by decide]; rfl⟩
  · exact ⟨_, by simp [buildConverse?, Instantiation.splitRow?_appTerm,
      show ScopeClauses.lowerListRelation ≠ ScopeClauses.liftRelation by decide,
      show ScopeClauses.lowerListRelation ≠ ScopeClauses.liftListRelation by decide,
      show ScopeClauses.lowerListRelation ≠ ScopeClauses.lowerRelation by decide]; rfl⟩

/-- A moved value's goal, a lift or a lowering, has a converse. -/
theorem moved_reversible {list : Bool} {sites : Pattern} {name : String} {depth source fresh : ℕ} :
    ∀ g ∈ (Instantiation.moved list sites name depth source fresh).2,
      ∃ converse, buildConverse? g = some converse := by
  rcases Instantiation.moveOf_relation list sites name depth with lifting | lowering
  · exact lifted_reversible lifting _ _ _
  · intro g inside
    unfold Instantiation.moved lifted at inside
    split at inside
    · exact absurd inside List.not_mem_nil
    · rw [List.mem_singleton] at inside
      subst inside
      exact buildConverse_lowering lowering _ _ _

theorem unwrap_reversible (input output : Tm) :
    ∃ converse, buildConverse? (.ask CollectionMatching.unwrapRelation input output) = some converse :=
  ⟨_, by simp [buildConverse?, show CollectionMatching.unwrapRelation ≠ ScopeClauses.liftRelation by decide,
    show CollectionMatching.unwrapRelation ≠ ScopeClauses.liftListRelation by decide]; rfl⟩

theorem instantiate_reversible (depthRow value body output : Tm) :
    ∃ converse, buildConverse? (.ask ScopeClauses.instantiateRelation (UnificationClauses.triple depthRow value body)
      output) = some converse :=
  ⟨_, Instantiation.buildConverse_instantiate depthRow value body output⟩

mutual
  /-- **Every goal of an instantiation has a converse**: lifting is read back by lowering, lowering by lifting back,
  unwrapping by wrapping, and instantiating by choosing the value and abstracting over it. -/
  theorem buildRow_reversible {rests avoid : List String} {sites : Pattern} :
      ∀ (p : Pattern) {depth next next' : ℕ} {t : Tm} {goals : List Goal},
        buildRow rests avoid sites depth next p = some (t, goals, next') →
        ∀ g ∈ goals, ∃ converse, buildConverse? g = some converse
    | .fvar name, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨-, rfl, -⟩ := lowered
        exact moved_reversible
    | .bvar _, _, _, _, _, _, lowered => by
        simp only [buildRow, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨-, rfl, -⟩ := lowered
        exact fun _ inside => absurd inside List.not_mem_nil
    | .apply _ arguments, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_reversible arguments found
    | .lambda _ body, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRow_reversible body found
    | .multiLambda _ _ body, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRow_reversible body found
    | .subst body value, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, middle⟩, bodyFound, ⟨valueRow, valueGoals, last⟩, valueFound, -, rfl, -⟩ :=
          lowered
        intro g inside
        simp only [List.mem_append, List.mem_singleton] at inside
        rcases inside with (inBody | inValue) | rfl
        · exact buildRow_reversible body bodyFound g inBody
        · exact buildRow_reversible value valueFound g inValue
        · exact instantiate_reversible _ _ _ _
    | .collection .vec elements none, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_reversible elements found
    | .collection .vec elements (some rest), depth, next, _, _, _, lowered => by
        simp only [buildRow] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
          intro g inside
          rcases List.mem_append.mp inside with inLift | inElements
          · exact moved_reversible g inLift
          · exact buildRows_reversible elements found g inElements
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
          intro g inside
          rcases List.mem_cons.mp inside with rfl | inRest
          · exact unwrap_reversible _ _
          · rcases List.mem_append.mp inRest with inLift | inElements
            · exact moved_reversible g inLift
            · exact buildRows_reversible elements found g inElements
    | .collection .hashBag elements none, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_reversible elements found
    | .collection .hashBag elements (some rest), depth, next, _, _, _, lowered => by
        simp only [buildRow] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
          intro g inside
          rcases List.mem_cons.mp inside with rfl | inRest
          · exact unwrap_reversible _ _
          · rcases List.mem_append.mp inRest with inLift | inElements
            · exact moved_reversible g inLift
            · exact buildRows_reversible elements found g inElements
        · cases lowered
    | .collection .hashSet elements none, depth, next, _, _, _, lowered => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_reversible elements found
    | .collection .hashSet elements (some rest), depth, next, _, _, _, lowered => by
        simp only [buildRow] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, -, rfl, -⟩ := lowered
          intro g inside
          rcases List.mem_cons.mp inside with rfl | inRest
          · exact unwrap_reversible _ _
          · rcases List.mem_append.mp inRest with inLift | inElements
            · exact moved_reversible g inLift
            · exact buildRows_reversible elements found g inElements
        · cases lowered

  theorem buildRows_reversible {rests avoid : List String} {sites : Pattern} {depth : ℕ} :
      ∀ (ps : List Pattern) {next next' : ℕ} {close list : Tm} {goals : List Goal},
        buildRows rests avoid sites depth next ps close = some (list, goals, next') →
        ∀ g ∈ goals, ∃ converse, buildConverse? g = some converse
    | [], _, _, _, _, _, lowered => by
        simp only [buildRows, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨-, rfl, -⟩ := lowered
        exact fun _ inside => absurd inside List.not_mem_nil
    | p :: ps, next, _, _, _, _, lowered => by
        simp only [buildRows, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨head, headGoals, middle⟩, headFound, ⟨tail, tailGoals, last⟩, tailFound, -, rfl, -⟩ := lowered
        intro g inside
        rcases List.mem_append.mp inside with inHead | inTail
        · exact buildRow_reversible p headFound g inHead
        · exact buildRows_reversible ps tailFound g inTail
end

theorem buildConverses_some : ∀ {goals : List Goal},
    (∀ g ∈ goals, ∃ converse, buildConverse? g = some converse) →
    ∃ inverse, buildConverses goals = some inverse
  | [], _ => ⟨[], rfl⟩
  | g :: goals, reversible => by
      obtain ⟨later, laterIs⟩ := buildConverses_some fun other inside => reversible other
        (List.mem_cons_of_mem _ inside)
      obtain ⟨converse, converseIs⟩ := reversible g List.mem_cons_self
      exact ⟨_, by simp [buildConverses, laterIs, converseIs]; rfl⟩

/-! ## Premises, triples and their checks -/

/-- **The bag and set rests a premise lowers**: of its query's arguments, its freshness term, its step's source and
target, and inside a quantified premise's body. -/
def premiseBagRests : Premise → List (String × CollType)
  | .relationQuery _ arguments => bagRestsList arguments
  | .freshness condition => bagRests condition.term
  | .congruence source target => bagRests source ++ bagRests target
  | .scopedStep step => bagRests step.source ++ bagRests step.target
  | .forAll _ parameter body => (premiseBagRests body).filter (·.1 ≠ parameter)

theorem premiseGoal_some {sites : Pattern} : ∀ (premise : Premise) {rests avoid bound : List String} {next : ℕ},
    (∀ pair ∈ premiseBagRests premise, pair.1 ∉ rests) →
      ∃ found, premiseGoal rests avoid sites bound next premise = some found
  | .relationQuery _ arguments, rests, avoid, bound, next, apart => by
      obtain ⟨request, requestIs⟩ := requestRows_some (rests := rests) (avoid := avoid) (bound := bound) arguments
        next (symTerm 0) (fun pair inside _ => apart pair inside)
      obtain ⟨matched, matchedIs⟩ := matchRows_some (rests := rests) (avoid := avoid) arguments request.2.2
        (symTerm 0) apart
      exact ⟨_, by simp [premiseGoal, requestIs, matchedIs]; rfl⟩
  | .freshness condition, rests, avoid, bound, next, apart => by
      obtain ⟨request, requestIs⟩ := requestRow_some (rests := rests) (avoid := avoid) (bound := bound)
        condition.term next (fun pair inside _ => apart pair inside)
      exact ⟨_, by simp [premiseGoal, requestIs]; rfl⟩
  | .congruence source target, rests, avoid, bound, next, apart => by
      obtain ⟨built, builtIs⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) source
        (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepDepth sites (.congruence source target)) next
        (fun pair inside => apart pair (List.mem_append_left _ inside))
      obtain ⟨matched, matchedIs⟩ := matchRow_some (rests := rests) (avoid := avoid) target built.2.2
        (fun pair inside => apart pair (List.mem_append_right _ inside))
      exact ⟨_, by simp [premiseGoal, stepGoals, builtIs, matchedIs]; rfl⟩
  | .scopedStep step, rests, avoid, bound, next, apart => by
      obtain ⟨built, builtIs⟩ := buildRow_some (rests := rests) (avoid := avoid) (sites := sites) step.source
        (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepDepth sites (.scopedStep step)) next
        (fun pair inside => apart pair (List.mem_append_left _ inside))
      obtain ⟨matched, matchedIs⟩ := matchRow_some (rests := rests) (avoid := avoid) step.target built.2.2
        (fun pair inside => apart pair (List.mem_append_right _ inside))
      exact ⟨_, by simp [premiseGoal, stepGoals, builtIs, matchedIs]; rfl⟩
  | .forAll collection parameter body, rests, avoid, bound, next, apart => by
      obtain ⟨inner, innerIs⟩ := premiseGoal_some
        (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.bodySites sites collection parameter) body
        (rests := (quantifiedAt rests (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bodySites sites collection parameter)
          bound parameter body).rests)
        (avoid := (quantifiedAt rests (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bodySites sites collection parameter)
          bound parameter body).avoid) (bound := scopeOf bound parameter) (next := 1)
        (fun pair inside outside => by
          obtain ⟨inRests, differ⟩ := List.mem_filter.mp outside
          exact apart pair (List.mem_filter.mpr ⟨inside, differ⟩) inRests)
      exact ⟨_, by simp [premiseGoal, innerIs]; rfl⟩

theorem premiseGoals_some {rests avoid : List String} {sites : Pattern} : ∀ (premises : List Premise)
    {bound : List String} {next : ℕ}, (∀ premise ∈ premises, ∀ pair ∈ premiseBagRests premise, pair.1 ∉ rests) →
      ∃ found, premiseGoals rests avoid sites bound next premises = some found
  | [], _, _, _ => ⟨_, rfl⟩
  | premise :: premises, bound, next, apart => by
      obtain ⟨here, hereIs⟩ := premiseGoal_some (sites := sites) premise (rests := rests) (avoid := avoid)
        (bound := bound) (next := next) (apart premise List.mem_cons_self)
      obtain ⟨later, laterIs⟩ := premiseGoals_some (rests := rests) (avoid := avoid) (sites := sites) premises
        (bound := nextBound bound premise) (next := here.2)
        fun other inside => apart other (List.mem_cons_of_mem _ inside)
      exact ⟨_, by simp [premiseGoals, hereIs, laterIs]; rfl⟩

/-- **Premises read in their shapes pass the compiler's check of them.** -/
theorem flows_some_of_flows {settled : List String} {bags : List (String × CollType)} {bound : List String}
    {premises : List Premise} {last : List String} (flows : Flows settled bags bound premises last) :
    flows? settled bags bound premises = some last := by
  induction flows with
  | nil => rfl
  | query canonical _ ih => simp [flows?, premiseFlows?, canonical, ih]
  | @step settled bags bound last premise source target premises endpoints canonical vectors bagsIn _ ih =>
      have checked : stepChecked settled bags source = true := by
        simp only [stepChecked, canonical, Bool.true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          List.contains_iff_mem]
        exact ⟨vectors, bagsIn⟩
      cases premise with
      | congruence source' target' =>
          simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq]
            at endpoints
          obtain ⟨rfl, rfl⟩ := endpoints
          simp [flows?, premiseFlows?, checked, ih]
      | scopedStep step =>
          simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq]
            at endpoints
          obtain ⟨rfl, rfl⟩ := endpoints
          simp [flows?, premiseFlows?, checked, ih]
      | _ => simp [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints] at endpoints
  | @fresh settled bags bound last condition premises canonical closed _ ih =>
      have checked : (condition.term.hasCanonicalBinderMetadata && (kindedRests condition.term).all fun pair =>
          !bound.contains pair.1 || bags.contains pair || (pair.2 == .vec && settled.contains pair.1)) = true := by
        simp only [canonical, Bool.true_and, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq]
        intro pair inside
        by_cases inBound : pair.1 ∈ bound
        · rcases closed pair inside inBound with inBags | vector
          · exact .inl (.inr inBags)
          · exact .inr vector
        · exact .inl (.inl (by simpa using inBound))
      simp only [flows?, premiseFlows?, checked, ite_true, Option.bind_some]
      exact ih
  | forAll _ _ ihBody ih =>
      simp only [flows?, Option.bind_eq_some_iff] at ihBody
      obtain ⟨next, nextIs, -⟩ := ihBody
      simp only [flows?, premiseFlows?, nextIs, Option.map_some, Option.bind_some]
      exact ih

theorem tripleClause_some {relation : ℕ} {left right : Pattern} {premises : List Premise}
    (leftApart : ∀ pair ∈ bagRests left, pair.1 ∉ vectorRests left)
    (premisesApart : ∀ premise ∈ premises, ∀ pair ∈ premiseBagRests premise, pair.1 ∉ vectorRests left)
    (rightApart : ∀ pair ∈ bagRests right, pair.1 ∉ vectorRests left) :
    ∃ c, tripleClause relation left right premises = some c := by
  obtain ⟨matched, matchedIs⟩ := matchRow_some (rests := vectorRests left)
    (avoid := DemandRules.tripleNames left right premises) left 0 leftApart
  obtain ⟨body, bodyIs⟩ := premiseGoals_some (rests := vectorRests left)
    (avoid := DemandRules.tripleNames left right premises)
    (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf left premises) premises (bound := names left)
    (next := matched.2.2) premisesApart
  obtain ⟨built, builtIs⟩ := buildRow_some (rests := vectorRests left)
    (avoid := DemandRules.tripleNames left right premises)
    (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf left premises) right 0 body.2 rightApart
  exact ⟨_, by simp [tripleClause, matchedIs, bodyIs, builtIs]; rfl⟩

theorem converseClause_some {relation : ℕ} {left right : Pattern} {premises : List Premise}
    (leftApart : ∀ pair ∈ bagRests left, pair.1 ∉ vectorRests left)
    (premisesApart : ∀ premise ∈ premises, ∀ pair ∈ premiseBagRests premise, pair.1 ∉ vectorRests left)
    (rightApart : ∀ pair ∈ bagRests right, pair.1 ∉ vectorRests left) :
    ∃ c, converseClause relation left right premises = some c := by
  obtain ⟨built, builtIs⟩ := buildRow_some (rests := vectorRests left)
    (avoid := DemandRules.tripleNames left right premises)
    (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf left premises) right 0 0 rightApart
  obtain ⟨converses, conversesIs⟩ := buildConverses_some (buildRow_reversible right builtIs)
  obtain ⟨body, bodyIs⟩ := premiseGoals_some (rests := vectorRests left)
    (avoid := DemandRules.tripleNames left right premises)
    (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf left premises) premises (bound := names left)
    (next := built.2.2) premisesApart
  obtain ⟨other, otherIs⟩ := matchRow_some (rests := vectorRests left)
    (avoid := DemandRules.tripleNames left right premises) left body.2 leftApart
  exact ⟨_, by simp [converseClause, builtIs, conversesIs, bodyIs, otherIs]; rfl⟩

/-- **A triple of the shape the compiler reads, whose lowering succeeds, is not refused.** -/
theorem tripleChecked_ok {lower : ℕ → Pattern → Pattern → List Premise → Option Clause} {relation : ℕ}
    {name : String} {left right : Pattern} {premises : List Premise} {last : List String}
    (canonical : right.hasCanonicalBinderMetadata = true)
    (splices : ∀ pair ∈ kindedRests right, spliceable left (boundAfter (names left) premises) pair = true)
    (flows : Flows (vectorRests left) (bagRests left) (names left) premises last) {c : Clause}
    (lowered : lower relation left right premises = some c) :
    tripleChecked lower relation name left right premises = .ok c := by
  unfold tripleChecked
  rw [ite_eq_left canonical, ite_eq_left (List.all_eq_true.mpr splices), flows_some_of_flows flows, lowered]

/-! ## Triples under binding declarations -/

/-- **The clause of a triple under a declaration is lowered whenever the declaration reads the rule**: its rows carry
no rest as a list, so matching its matched side and instantiating its rewritten produced side succeed. -/
theorem declaredTriple_some {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec}
    (reads : DeclaredTriples.declaredReads rule spec = true) :
    ∃ c, DeclaredTriples.declaredTriple relation rule spec = some c := by
  obtain ⟨-, -, -, -, -, -, -, -, renamed, renamedIs⟩ := DeclaredTriples.declaredReads_parts reads
  obtain ⟨matched, matchedIs⟩ := matchRow_some (rests := []) (avoid := DeclaredTriples.declaredNames rule)
    rule.left 0 fun _ _ => List.not_mem_nil
  obtain ⟨built, builtIs⟩ := buildRow_some (rests := []) (avoid := DeclaredTriples.declaredNames rule)
    (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf rule.left [])
    (DeclaredTriples.producedOccurrences rule).1 0 matched.2.2 fun _ _ => List.not_mem_nil
  exact ⟨_, by simp [DeclaredTriples.declaredTriple, renamedIs, matchedIs, builtIs]; rfl⟩

/-- **The converse clause of a triple under a declaration is lowered whenever the declaration reads the rule**: the
goals instantiating its produced side have converses, and its rows carry no rest as a list. -/
theorem declaredConverse_some {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec}
    (reads : DeclaredTriples.declaredReads rule spec = true) :
    ∃ c, DeclaredTriples.declaredConverse relation rule spec = some c := by
  obtain ⟨-, -, -, -, -, -, -, -, renamed, renamedIs⟩ := DeclaredTriples.declaredReads_parts reads
  obtain ⟨built, builtIs⟩ := buildRow_some (rests := []) (avoid := DeclaredTriples.declaredNames rule)
    (sites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf rule.left [])
    (DeclaredTriples.producedOccurrences rule).1 0 0 fun _ _ => List.not_mem_nil
  obtain ⟨converses, conversesIs⟩ := buildConverses_some (buildRow_reversible _ builtIs)
  obtain ⟨other, otherIs⟩ := matchRow_some (rests := []) (avoid := DeclaredTriples.declaredNames rule)
    rule.left built.2.2 fun _ _ => List.not_mem_nil
  exact ⟨_, by simp [DeclaredTriples.declaredConverse, renamedIs, builtIs, conversesIs, otherIs]; rfl⟩

/-! ## Names, rests and their kinds -/

mutual
  theorem names_eq_freeFvarNames : ∀ p : Pattern, names p = p.freeFvarNames
    | .bvar _ => by simp [names, Pattern.freeFvarNames]
    | .fvar _ => by simp [names, Pattern.freeFvarNames]
    | .apply _ arguments => by
        simp only [names, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap,
          namesList_eq_flatMap arguments]
    | .lambda _ body => by simp only [names, Pattern.freeFvarNames, names_eq_freeFvarNames body]
    | .multiLambda _ _ body => by simp only [names, Pattern.freeFvarNames, names_eq_freeFvarNames body]
    | .subst body value => by
        simp only [names, Pattern.freeFvarNames, names_eq_freeFvarNames body, names_eq_freeFvarNames value]
    | .collection _ elements _ => by
        simp only [names, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap,
          namesList_eq_flatMap elements]

  theorem namesList_eq_flatMap : ∀ ps : List Pattern, namesList ps = ps.flatMap Pattern.freeFvarNames
    | [] => rfl
    | p :: ps => by simp only [namesList, List.flatMap_cons, names_eq_freeFvarNames p, namesList_eq_flatMap ps]
end

theorem mem_kindedRestsList {pair : String × CollType} :
    ∀ {ps : List Pattern}, pair ∈ kindedRestsList ps ↔ ∃ p ∈ ps, pair ∈ kindedRests p
  | [] => by simp [kindedRestsList, vectorRestsList, bagRestsList]
  | p :: ps => by
      have later := mem_kindedRestsList (pair := pair) (ps := ps)
      simp only [kindedRestsList, kindedRests, vectorRestsList, bagRestsList, List.map_append, List.mem_append,
        List.mem_cons, exists_eq_or_imp] at later ⊢
      constructor
      · rintro ((inHead | inTail) | inHeadBags | inTailBags)
        · exact .inl (.inl inHead)
        · exact .inr (later.mp (.inl inTail))
        · exact .inl (.inr inHeadBags)
        · exact .inr (later.mp (.inr inTailBags))
      · rintro ((inHead | inHeadBags) | inTail)
        · exact .inl (.inl inHead)
        · exact .inr (.inl inHeadBags)
        · rcases later.mpr inTail with inVectors | inBags
          · exact .inl (.inr inVectors)
          · exact .inr (.inr inBags)

mutual
  /-- **A bag or set rest is not a vector's.** -/
  theorem bagRests_kind : ∀ {p : Pattern} {pair : String × CollType}, pair ∈ bagRests p → pair.2 ≠ .vec
    | .bvar _, _, inside => by simp [bagRests] at inside
    | .fvar _, _, inside => by simp [bagRests] at inside
    | .apply _ arguments, _, inside => bagRestsList_kind (by simpa [bagRests] using inside)
    | .lambda _ body, _, inside => bagRests_kind (by simpa [bagRests] using inside)
    | .multiLambda _ _ body, _, inside => bagRests_kind (by simpa [bagRests] using inside)
    | .subst body value, _, inside => by
        simp only [bagRests, List.mem_append] at inside
        exact inside.elim bagRests_kind bagRests_kind
    | .collection .vec elements _, _, inside => bagRestsList_kind (by simpa [bagRests] using inside)
    | .collection .hashBag elements rest, _, inside => by
        simp only [bagRests, List.mem_append] at inside
        rcases inside with inElements | inRest
        · exact bagRestsList_kind inElements
        · cases rest <;> simp_all
    | .collection .hashSet elements rest, _, inside => by
        simp only [bagRests, List.mem_append] at inside
        rcases inside with inElements | inRest
        · exact bagRestsList_kind inElements
        · cases rest <;> simp_all

  theorem bagRestsList_kind : ∀ {ps : List Pattern} {pair : String × CollType}, pair ∈ bagRestsList ps →
      pair.2 ≠ .vec
    | [], _, inside => by simp [bagRestsList] at inside
    | p :: ps, _, inside => by
        simp only [bagRestsList, List.mem_append] at inside
        exact inside.elim bagRests_kind bagRestsList_kind
end

mutual
  /-- **Every rest of a pattern is a rest of one of its kinds.** -/
  theorem kinded_of_restNames : ∀ {p : Pattern} {name : String}, name ∈ restNames p →
      ∃ kind, (name, kind) ∈ kindedRests p
    | .bvar _, _, inside => by simp [restNames] at inside
    | .fvar _, _, inside => by simp [restNames] at inside
    | .apply _ arguments, _, inside => by
        obtain ⟨kind, found⟩ := kindedList_of_restNamesList (by simpa [restNames] using inside)
        exact ⟨kind, by simpa [kindedRests, kindedRestsList, vectorRests, bagRests] using found⟩
    | .lambda _ body, _, inside => by
        obtain ⟨kind, found⟩ := kinded_of_restNames (by simpa [restNames] using inside)
        exact ⟨kind, by simpa [kindedRests, vectorRests, bagRests] using found⟩
    | .multiLambda _ _ body, _, inside => by
        obtain ⟨kind, found⟩ := kinded_of_restNames (by simpa [restNames] using inside)
        exact ⟨kind, by simpa [kindedRests, vectorRests, bagRests] using found⟩
    | .subst body value, _, inside => by
        simp only [restNames, List.mem_append] at inside
        rcases inside with inBody | inValue
        · obtain ⟨kind, found⟩ := kinded_of_restNames inBody
          refine ⟨kind, ?_⟩
          simp only [kindedRests, vectorRests, bagRests, List.map_append, List.mem_append] at found ⊢
          tauto
        · obtain ⟨kind, found⟩ := kinded_of_restNames inValue
          refine ⟨kind, ?_⟩
          simp only [kindedRests, vectorRests, bagRests, List.map_append, List.mem_append] at found ⊢
          tauto
    | .collection kind elements rest, _, inside => by
        simp only [restNames, List.mem_append] at inside
        rcases inside with inElements | inRest
        · obtain ⟨other, found⟩ := kindedList_of_restNamesList inElements
          refine ⟨other, ?_⟩
          simp only [kindedRestsList, List.mem_append] at found
          cases kind <;> simp only [kindedRests, vectorRests, bagRests, List.map_append, List.mem_append] <;> tauto
        · cases rest with
          | none => simp at inRest
          | some restName =>
              simp only [Option.toList_some, List.mem_singleton] at inRest
              subst inRest
              refine ⟨kind, ?_⟩
              cases kind <;> simp [kindedRests, vectorRests, bagRests]

  theorem kindedList_of_restNamesList : ∀ {ps : List Pattern} {name : String},
      name ∈ restNamesList ps → ∃ kind, (name, kind) ∈ kindedRestsList ps
    | [], _, inside => by simp [restNamesList] at inside
    | p :: ps, _, inside => by
        simp only [restNamesList, List.mem_append] at inside
        rcases inside with inHead | inTail
        · obtain ⟨kind, found⟩ := kinded_of_restNames inHead
          exact ⟨kind, mem_kindedRestsList.mpr ⟨p, List.mem_cons_self, found⟩⟩
        · obtain ⟨kind, found⟩ := kindedList_of_restNamesList inTail
          obtain ⟨q, qIn, inQ⟩ := mem_kindedRestsList.mp found
          exact ⟨kind, mem_kindedRestsList.mpr ⟨q, List.mem_cons_of_mem _ qIn, inQ⟩⟩
end

/-- **A typed pattern's rests are declared at their kinds**, in a type context the metavariable context answers from. -/
theorem declared_of_typed {language : LanguageDef.Source} {metaContext : MetaContext} {context : List (String × TypeExpr)}
    (sound : ∀ binders name type, metaContext binders name = some type →
      FreeTypeContext.ofList context name = some type)
    {binders : List TypeExpr} {p : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language metaContext binders p type) :
    ∀ pair ∈ kindedRests p, ∃ element, FreeTypeContext.ofList context pair.1 = some (.collection pair.2 element) :=
  fun pair inside => by
    obtain ⟨_, element, found⟩ := TypedCorrespondence.kindedRests_declared typed pair inside
    exact ⟨element, sound _ _ _ found⟩

theorem kind_unique {context : List (String × TypeExpr)} {name : String} {first second : CollType}
    {firstElement secondElement : TypeExpr}
    (one : FreeTypeContext.ofList context name = some (.collection first firstElement))
    (two : FreeTypeContext.ofList context name = some (.collection second secondElement)) : first = second := by
  rw [one] at two
  simp only [Option.some.injEq, TypeExpr.collection.injEq] at two
  exact two.1

/-! ## What the compiler reads of a premise -/

/-- **The patterns a premise reads carry no binder display names**: its query's arguments, its freshness term and its
step's source, inside a quantified premise's body too, as those of a canonical presentation do
(`LanguageDef.Source.eraseBinderMetadata`). -/
def premiseCanonical : Premise → Bool
  | .relationQuery _ arguments => Pattern.hasCanonicalBinderMetadataList arguments
  | .freshness condition => condition.term.hasCanonicalBinderMetadata
  | .congruence source _ => source.hasCanonicalBinderMetadata
  | .scopedStep step => step.source.hasCanonicalBinderMetadata
  | .forAll _ _ body => premiseCanonical body

/-- The rests a premise matches, with their kinds: those of its query's arguments, or of its step's target. -/
def premiseKindedRests : Premise → List (String × CollType)
  | .relationQuery _ arguments => kindedRestsList arguments
  | .congruence _ target => kindedRests target
  | .scopedStep step => kindedRests step.target
  | _ => []

/-- **A freshness test reads only rests matched before it, with their kinds**, from the names bound before it and the
rests matched so far with their kinds; a quantified premise's body reads so with its parameter bound, and not as a
rest. A test is not matched again, and a rest bound to no closed collection of its kind is read by its name, not by its
value (`Match.applyBindings`): a test reads a function of an instance's values only through rests that matching bound
to collections of their kinds. -/
def freshReads (names : List String) (kinded : List (String × CollType)) : Premise → Bool
  | .freshness condition => (kindedRests condition.term).all fun pair => !names.contains pair.1 || kinded.contains pair
  | .forAll _ parameter body => freshReads (parameter :: names) (kinded.filter (·.1 != parameter)) body
  | _ => true

/-- **Each freshness test reads only rests matched before it**, from the names bound before the first premise and the
rests matched so far. -/
def freshFlows : List String → List (String × CollType) → List Premise → Bool
  | _, _, [] => true
  | names, kinded, premise :: premises => freshReads names kinded premise &&
      freshFlows (names ++ (LanguageDef.Source.premiseProducedFvarNames []) premise) (kinded ++ premiseKindedRests premise) premises

/-! ## The shapes a typing gives the compiler -/

theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ a ∈ as, ∃ b, R a b
  | _, _, .nil, _, inside => absurd inside List.not_mem_nil
  | _, _, .cons here later, a, inside =>
      (List.mem_cons.mp inside).elim (fun same => same ▸ ⟨_, here⟩) (forall₂_left later a)

theorem flows_cons {settled : List String} {bags : List (String × CollType)} {bound last : List String}
    {premise : Premise} {premises : List Premise}
    (here : Flows settled bags bound [premise] (nextBound bound premise))
    (later : Flows settled (bags ++ premiseKindedRests premise) (nextBound bound premise) premises last) :
    Flows settled bags bound (premise :: premises) last := by
  cases premise with
  | relationQuery relation arguments =>
      cases here with
      | query canonical rest =>
          cases rest
          exact .query canonical later
      | step endpoints => simp [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints] at endpoints
  | congruence source target =>
      cases here with
      | step endpoints canonical vectors bagsIn rest =>
          simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq]
            at endpoints
          obtain ⟨rfl, rfl⟩ := endpoints
          cases rest
          exact .step rfl canonical vectors bagsIn later
  | scopedStep step =>
      cases here with
      | step endpoints canonical vectors bagsIn rest =>
          simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq]
            at endpoints
          obtain ⟨rfl, rfl⟩ := endpoints
          cases rest
          exact .step rfl canonical vectors bagsIn later
  | freshness condition =>
      cases here with
      | fresh canonical closed rest =>
          cases rest
          exact .fresh canonical closed (by simpa [premiseKindedRests, nextBound] using later)
      | step endpoints => simp [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints] at endpoints
  | forAll collection parameter body =>
      cases here with
      | forAll bodyFlows rest =>
          cases rest
          exact .forAll bodyFlows (by simpa [premiseKindedRests, nextBound] using later)
      | step endpoints => simp [Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepEndpoints] at endpoints

theorem mem_nextBound_iff {bound namesS : List String} (same : ∀ x, x ∈ bound ↔ x ∈ namesS) (premise : Premise) :
    ∀ x, x ∈ nextBound bound premise ↔ x ∈ namesS ++ (LanguageDef.Source.premiseProducedFvarNames []) premise := by
  intro x
  cases premise <;>
    simp [nextBound, LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames, same, names_eq_freeFvarNames,
      namesList_eq_flatMap]

theorem mem_boundAfter_iff : ∀ {bound namesS : List String} (premises : List Premise),
    (∀ x, x ∈ bound ↔ x ∈ namesS) →
      ∀ x, x ∈ boundAfter bound premises ↔ x ∈ namesS ++ premises.flatMap (LanguageDef.Source.premiseProducedFvarNames [])
  | _, _, [], same, x => by simpa [boundAfter] using same x
  | bound, namesS, premise :: premises, same, x => by
      rw [boundAfter, mem_boundAfter_iff premises (mem_nextBound_iff same premise) x]
      simp [List.append_assoc]

theorem ofList_cons_ne {context : List (String × TypeExpr)} {parameter name : String} {element : TypeExpr}
    (differ : name ≠ parameter) :
    FreeTypeContext.ofList ((parameter, element) :: context) name = FreeTypeContext.ofList context name := by
  simp [FreeTypeContext.ofList, Ne.symm differ]

variable {language : LanguageDef.Source} {signatures : List LogicRelationDecl} {scope : BinderScope}

/-- The rests a typed premise matches are declared at their kinds. -/
theorem premiseKindedRests_declared {context : List (String × TypeExpr)} {binders : List TypeExpr}
    {premise : Premise} (typed : PremiseTyping language signatures scope context binders premise) :
    ∀ pair ∈ premiseKindedRests premise,
      ∃ element, FreeTypeContext.ofList context pair.1 = some (.collection pair.2 element) := by
  intro pair inside
  cases typed with
  | relationQuery _ argumentsTyped =>
      obtain ⟨argument, argumentIn, inArgument⟩ := mem_kindedRestsList.mp inside
      obtain ⟨_, argumentTyped⟩ := forall₂_left argumentsTyped argument argumentIn
      exact declared_of_typed captureContext_sound argumentTyped pair inArgument
  | congruence stepTyped => exact declared_of_typed captureContext_sound stepTyped.targetTyped pair inside
  | scopedStep stepTyped => exact declared_of_typed captureContext_sound stepTyped.targetTyped pair inside
  | freshness => simp [premiseKindedRests] at inside
  | forAll => simp [premiseKindedRests] at inside

/-- **A typed premise that reads only what is bound is of the shape the compiler reads it in**, and every bag or set
rest it lowers is apart from the vector rests the clause carries as lists, when the names bound, the rests matched
with their kinds and the vector rests carried as lists agree with the typing. -/
theorem premise_flows : ∀ (premise : Premise) {context : List (String × TypeExpr)} {binders : List TypeExpr}
    {namesS restsS : List String} {kinded : List (String × CollType)} {settled : List String}
    {bags : List (String × CollType)} {bound : List String},
    PremiseTyping language signatures scope context binders premise →
    readsFrom namesS restsS premise = true → freshReads namesS kinded premise = true →
    premiseCanonical premise = true → (∀ x, x ∈ bound ↔ x ∈ namesS) →
    (∀ pair ∈ kinded, (pair.2 = .vec ∧ pair.1 ∈ settled) ∨ pair ∈ bags) →
    (∀ pair ∈ kinded, ∃ element, FreeTypeContext.ofList context pair.1 = some (.collection pair.2 element)) →
    (∀ name ∈ restsS, ∃ kind, (name, kind) ∈ kinded) →
    (∀ name ∈ settled, (∃ element, FreeTypeContext.ofList context name = some (.collection .vec element)) ∧
      name ∈ namesS) →
    Flows settled bags bound [premise] (nextBound bound premise) ∧
      ∀ pair ∈ premiseBagRests premise, pair.1 ∉ settled := by
  intro premise
  induction premise with
  | relationQuery relation arguments =>
      intro context binders namesS restsS kinded settled bags bound typed _ _ canonical _ _ _ _ settledOk
      cases typed with
      | relationQuery _ argumentsTyped =>
          refine ⟨.query (by simpa [premiseCanonical] using canonical) .nil, fun pair inside inSettled => ?_⟩
          obtain ⟨argument, argumentIn, inArgument⟩ := mem_kindedRestsList.mp
            (show pair ∈ kindedRestsList arguments from List.mem_append_right _ inside)
          obtain ⟨_, argumentTyped⟩ := forall₂_left argumentsTyped argument argumentIn
          obtain ⟨_, declared⟩ := declared_of_typed captureContext_sound argumentTyped pair inArgument
          obtain ⟨_, vector⟩ := (settledOk pair.1 inSettled).1
          exact bagRestsList_kind inside (kind_unique declared vector)
  | freshness condition =>
      intro context binders namesS restsS kinded settled bags bound _ _ fresh canonical same known declared _
        settledOk
      have freshAll : ∀ (name : String) (kind : CollType), (name, kind) ∈ kindedRests condition.term →
          name ∉ namesS ∨ (name, kind) ∈ kinded := by
        simpa [freshReads] using fresh
      have readsAll : ∀ pair ∈ kindedRests condition.term, pair.1 ∈ namesS → pair ∈ kinded := by
        intro pair inside inNames
        rcases freshAll pair.1 pair.2 inside with outside | found
        · exact absurd inNames outside
        · exact found
      refine ⟨.fresh (by simpa [premiseCanonical] using canonical) (fun pair inside inBound => ?_) .nil,
        fun pair inside inSettled => ?_⟩
      · rcases known pair (readsAll pair inside ((same _).mp inBound)) with vector | inBags
        · exact .inr vector
        · exact .inl inBags
      · have inKinded := readsAll pair (List.mem_append_right _ inside) (settledOk pair.1 inSettled).2
        obtain ⟨_, kindIs⟩ := declared pair inKinded
        obtain ⟨_, vector⟩ := (settledOk pair.1 inSettled).1
        exact bagRests_kind inside (kind_unique kindIs vector)
  | congruence source target =>
      intro context binders namesS restsS kinded settled bags bound typed reads _ _ _ known declared restsKinded
        settledOk
      cases typed with
      | congruence stepTyped =>
          have restsIn : ∀ name ∈ restNames source, name ∈ restsS := by
            simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at reads
            exact reads.2
          have knownAt : ∀ pair ∈ kindedRests source, (pair.2 = .vec ∧ pair.1 ∈ settled) ∨ pair ∈ bags := by
            intro pair inside
            obtain ⟨kind, inKinded⟩ := restsKinded pair.1 (restsIn pair.1
              (TypedCorrespondence.kindedRests_restNames inside))
            obtain ⟨_, declaredKind⟩ := declared _ inKinded
            obtain ⟨_, sourceKind⟩ := declared_of_typed captureContext_sound stepTyped.sourceTyped pair inside
            obtain rfl : kind = pair.2 := kind_unique declaredKind sourceKind
            exact known _ inKinded
          refine ⟨.step rfl stepTyped.sourceCanonical (fun rest inside => ?_) (fun pair inside => ?_) .nil,
            fun pair inside inSettled => ?_⟩
          · rcases knownAt (rest, .vec) (List.mem_append_left _ (List.mem_map_of_mem inside)) with vector | inBags
            · exact .inl vector.2
            · exact .inr inBags
          · rcases knownAt pair (List.mem_append_right _ inside) with vector | inBags
            · exact absurd vector.1 (bagRests_kind inside)
            · exact inBags
          · obtain ⟨_, vector⟩ := (settledOk pair.1 inSettled).1
            rcases List.mem_append.mp inside with inSource | inTarget
            · obtain ⟨_, kindIs⟩ := declared_of_typed captureContext_sound stepTyped.sourceTyped pair
                (List.mem_append_right _ inSource)
              exact bagRests_kind inSource (kind_unique kindIs vector)
            · obtain ⟨_, kindIs⟩ := declared_of_typed captureContext_sound stepTyped.targetTyped pair
                (List.mem_append_right _ inTarget)
              exact bagRests_kind inTarget (kind_unique kindIs vector)
  | scopedStep step =>
      intro context binders namesS restsS kinded settled bags bound typed reads _ _ _ known declared restsKinded
        settledOk
      cases typed with
      | scopedStep stepTyped =>
          have restsIn : ∀ name ∈ restNames step.source, name ∈ restsS := by
            simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at reads
            exact reads.2
          have knownAt : ∀ pair ∈ kindedRests step.source, (pair.2 = .vec ∧ pair.1 ∈ settled) ∨ pair ∈ bags := by
            intro pair inside
            obtain ⟨kind, inKinded⟩ := restsKinded pair.1 (restsIn pair.1
              (TypedCorrespondence.kindedRests_restNames inside))
            obtain ⟨_, declaredKind⟩ := declared _ inKinded
            obtain ⟨_, sourceKind⟩ := declared_of_typed captureContext_sound stepTyped.sourceTyped pair inside
            obtain rfl : kind = pair.2 := kind_unique declaredKind sourceKind
            exact known _ inKinded
          refine ⟨.step rfl stepTyped.sourceCanonical (fun rest inside => ?_) (fun pair inside => ?_) .nil,
            fun pair inside inSettled => ?_⟩
          · rcases knownAt (rest, .vec) (List.mem_append_left _ (List.mem_map_of_mem inside)) with vector | inBags
            · exact .inl vector.2
            · exact .inr inBags
          · rcases knownAt pair (List.mem_append_right _ inside) with vector | inBags
            · exact absurd vector.1 (bagRests_kind inside)
            · exact inBags
          · obtain ⟨_, vector⟩ := (settledOk pair.1 inSettled).1
            rcases List.mem_append.mp inside with inSource | inTarget
            · obtain ⟨_, kindIs⟩ := declared_of_typed captureContext_sound stepTyped.sourceTyped pair
                (List.mem_append_right _ inSource)
              exact bagRests_kind inSource (kind_unique kindIs vector)
            · obtain ⟨_, kindIs⟩ := declared_of_typed captureContext_sound stepTyped.targetTyped pair
                (List.mem_append_right _ inTarget)
              exact bagRests_kind inTarget (kind_unique kindIs vector)
  | forAll collection parameter body bodyFlows =>
      intro context binders namesS restsS kinded settled bags bound typed reads fresh canonical same known declared
        restsKinded settledOk
      cases typed with
      | forAll _ _ bodyTyped =>
          obtain ⟨inner, apart⟩ := bodyFlows bodyTyped
            (namesS := parameter :: namesS) (restsS := restsS.filter (· != parameter))
            (kinded := kinded.filter (·.1 != parameter)) (settled := settled.filter (· ≠ parameter))
            (bags := bags.filter (·.1 ≠ parameter)) (bound := scopeOf bound parameter)
            (by simpa [readsFrom] using reads) (by simpa [freshReads] using fresh)
            (by simpa [premiseCanonical] using canonical)
            (fun x => by rw [StepPremises.mem_scopeOf, List.mem_cons, same])
            (fun pair inside => by
              simp only [List.mem_filter, bne_iff_ne, ne_eq] at inside
              rcases known pair inside.1 with ⟨isVec, inSettled⟩ | inBags
              · exact .inl ⟨isVec, List.mem_filter.mpr ⟨inSettled, by simpa using inside.2⟩⟩
              · exact .inr (List.mem_filter.mpr ⟨inBags, by simpa using inside.2⟩))
            (fun pair inside => by
              simp only [List.mem_filter, bne_iff_ne, ne_eq] at inside
              rw [ofList_cons_ne inside.2]
              exact declared pair inside.1)
            (fun name inside => by
              simp only [List.mem_filter, bne_iff_ne, ne_eq] at inside
              obtain ⟨kind, inKinded⟩ := restsKinded name inside.1
              exact ⟨kind, List.mem_filter.mpr ⟨inKinded, by simpa using inside.2⟩⟩)
            (fun name inside => by
              simp only [List.mem_filter, decide_eq_true_eq] at inside
              rw [ofList_cons_ne inside.2]
              exact ⟨(settledOk name inside.1).1, List.mem_cons_of_mem _ (settledOk name inside.1).2⟩)
          refine ⟨.forAll inner .nil, fun pair inside inSettled => ?_⟩
          simp only [premiseBagRests, List.mem_filter, decide_eq_true_eq] at inside
          exact apart pair inside.1 (List.mem_filter.mpr ⟨inSettled, by simpa using inside.2⟩)

/-- **Typed premises that read only what is bound are of the shapes the compiler reads them in**, from the left side's
names and rests, and every bag or set rest they lower is apart from the vector rests carried as lists. -/
theorem premises_flows : ∀ (premises : List Premise) {context : List (String × TypeExpr)}
    {namesS restsS : List String} {kinded : List (String × CollType)} {settled : List String}
    {bags : List (String × CollType)} {bound : List String},
    (∀ premise ∈ premises, ∃ binders, PremiseTyping language signatures scope context binders premise) →
    flowsFrom namesS restsS premises = true → freshFlows namesS kinded premises = true →
    (∀ premise ∈ premises, premiseCanonical premise = true) →
    (∀ x, x ∈ bound ↔ x ∈ namesS) →
    (∀ pair ∈ kinded, (pair.2 = .vec ∧ pair.1 ∈ settled) ∨ pair ∈ bags) →
    (∀ pair ∈ kinded, ∃ element, FreeTypeContext.ofList context pair.1 = some (.collection pair.2 element)) →
    (∀ name ∈ restsS, ∃ kind, (name, kind) ∈ kinded) →
    (∀ name ∈ settled, (∃ element, FreeTypeContext.ofList context name = some (.collection .vec element)) ∧
      name ∈ namesS) →
    Flows settled bags bound premises (boundAfter bound premises) ∧
      ∀ premise ∈ premises, ∀ pair ∈ premiseBagRests premise, pair.1 ∉ settled
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨.nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | premise :: premises, context, namesS, restsS, kinded, settled, bags, bound, typed, flows, fresh, shapes, same,
      known, declared, restsKinded, settledOk => by
      simp only [flowsFrom, freshFlows, Bool.and_eq_true] at flows fresh
      obtain ⟨binders, premiseTyped⟩ := typed premise List.mem_cons_self
      obtain ⟨here, hereApart⟩ := premise_flows premise premiseTyped flows.1 fresh.1
        (shapes premise List.mem_cons_self)
        same known declared restsKinded settledOk
      obtain ⟨later, laterApart⟩ := premises_flows premises (context := context)
        (namesS := namesS ++ (LanguageDef.Source.premiseProducedFvarNames []) premise) (restsS := restsS ++ premiseRests premise)
        (kinded := kinded ++ premiseKindedRests premise) (settled := settled)
        (bags := bags ++ premiseKindedRests premise) (bound := nextBound bound premise)
        (fun other inside => typed other (List.mem_cons_of_mem _ inside)) flows.2 fresh.2
        (fun other inside => shapes other (List.mem_cons_of_mem _ inside)) (mem_nextBound_iff same premise)
        (fun pair inside => by
          rcases List.mem_append.mp inside with inOld | inNew
          · rcases known pair inOld with vector | inBags
            · exact .inl vector
            · exact .inr (List.mem_append_left _ inBags)
          · exact .inr (List.mem_append_right _ inNew))
        (fun pair inside => by
          rcases List.mem_append.mp inside with inOld | inNew
          · exact declared pair inOld
          · exact premiseKindedRests_declared premiseTyped pair inNew)
        (fun name inside => by
          rcases List.mem_append.mp inside with inOld | inNew
          · obtain ⟨kind, found⟩ := restsKinded name inOld
            exact ⟨kind, List.mem_append_left _ found⟩
          · cases premise with
            | relationQuery _ arguments =>
                obtain ⟨kind, found⟩ := kindedList_of_restNamesList (by simpa [premiseRests] using inNew)
                exact ⟨kind, List.mem_append_right _ (by simpa [premiseKindedRests] using found)⟩
            | congruence _ target =>
                obtain ⟨kind, found⟩ := kinded_of_restNames (by simpa [premiseRests] using inNew)
                exact ⟨kind, List.mem_append_right _ (by simpa [premiseKindedRests] using found)⟩
            | scopedStep step =>
                obtain ⟨kind, found⟩ := kinded_of_restNames (by simpa [premiseRests] using inNew)
                exact ⟨kind, List.mem_append_right _ (by simpa [premiseKindedRests] using found)⟩
            | freshness _ => simp [premiseRests] at inNew
            | forAll _ _ _ => simp [premiseRests] at inNew)
        (fun name inside => ⟨(settledOk name inside).1, List.mem_append_left _ (settledOk name inside).2⟩)
      refine ⟨flows_cons here later, fun other inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | inLater
      · exact hereApart
      · exact laterApart other inLater

/-- **A rule that matching sorts at a typing is of the shape the compiler reads**, when its premises read canonical
patterns and its freshness tests read only matched rests: its triple and the triple's converse are lowered, and neither
is refused. -/
theorem triple_compiles {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {rule : RewriteRule}
    {type : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope type)
    (canonical : ∀ premise ∈ rule.premises, premiseCanonical premise = true)
    (fresh : freshFlows rule.left.freeFvarNames (kindedRests rule.left) rule.premises = true)
    (relation : ℕ) (name : String) :
    (∃ c, tripleChecked tripleClause relation name rule.left rule.right rule.premises = .ok c) ∧
      ∃ c, tripleChecked converseClause relation name rule.left rule.right rule.premises = .ok c := by
  have declaredLeft := declared_of_typed captureContext_sound sorted.typed.left
  have declaredRight := declared_of_typed ruleUseContext_sound sorted.typed.right
  have vectorDeclared : ∀ rest ∈ vectorRests rule.left, ∃ element,
      FreeTypeContext.ofList (instanceContext rule) rest = some (.collection .vec element) :=
    fun rest inside => declaredLeft (rest, .vec) (List.mem_append_left _ (List.mem_map_of_mem inside))
  have leftApart : ∀ pair ∈ bagRests rule.left, pair.1 ∉ vectorRests rule.left := by
    intro pair inside inVectors
    obtain ⟨_, kindIs⟩ := declaredLeft pair (List.mem_append_right _ inside)
    obtain ⟨_, vector⟩ := vectorDeclared pair.1 inVectors
    exact bagRests_kind inside (kind_unique kindIs vector)
  have rightApart : ∀ pair ∈ bagRests rule.right, pair.1 ∉ vectorRests rule.left := by
    intro pair inside inVectors
    obtain ⟨_, kindIs⟩ := declaredRight pair (List.mem_append_right _ inside)
    obtain ⟨_, vector⟩ := vectorDeclared pair.1 inVectors
    exact bagRests_kind inside (kind_unique kindIs vector)
  have same : ∀ x, x ∈ names rule.left ↔ x ∈ rule.left.freeFvarNames := by
    intro x
    rw [names_eq_freeFvarNames]
  obtain ⟨flows, premisesApart⟩ := premises_flows rule.premises (context := premiseContext rule)
    (namesS := rule.left.freeFvarNames) (restsS := restNames rule.left) (kinded := kindedRests rule.left)
    (settled := vectorRests rule.left) (bags := bagRests rule.left) (bound := names rule.left)
    (fun premise inside => (sorted.premisesTyped premise inside).imp fun _ typed => typed.1) sorted.flows fresh
    canonical same
    (fun pair inside => by
      rcases List.mem_append.mp inside with inVectors | inBags
      · obtain ⟨rest, member, rfl⟩ := List.mem_map.mp inVectors
        exact .inl ⟨rfl, member⟩
      · exact .inr inBags)
    (fun pair inside => (declaredLeft pair inside).imp fun _ found => instanceContext_premiseContext found)
    (fun name inside => kinded_of_restNames inside)
    (fun name inside => ⟨(vectorDeclared name inside).imp fun _ found => instanceContext_premiseContext found,
      (same name).mp (MatchesAndInstances.vectorRests_names rule.left inside)⟩)
  have splices : ∀ pair ∈ kindedRests rule.right,
      spliceable rule.left (boundAfter (names rule.left) rule.premises) pair = true := by
    intro pair inside
    obtain ⟨_, rightKind⟩ := declaredRight pair inside
    by_cases leftHas : ∃ kind, (pair.1, kind) ∈ kindedRests rule.left
    · obtain ⟨kind, inLeft⟩ := leftHas
      obtain ⟨_, leftKind⟩ := declaredLeft _ inLeft
      obtain rfl : kind = pair.2 := kind_unique leftKind rightKind
      have contained : pair ∈ kindedRests rule.left := inLeft
      simp [spliceable, contained]
    · have notAny : (kindedRests rule.left).any (·.1 == pair.1) = false := by
        simp only [List.any_eq_false, beq_iff_eq]
        intro other otherIn same
        exact leftHas ⟨other.2, by rw [← same]; exact otherIn⟩
      have entry := mem_of_ofList_eq_some rightKind
      have inBound : pair.1 ∈ boundAfter (names rule.left) rule.premises :=
        (mem_boundAfter_iff rule.premises same pair.1).mpr (sorted.declaredBound _ entry)
      simp [spliceable, notAny, inBound]
  obtain ⟨triple, tripleIs⟩ := tripleClause_some (relation := relation) leftApart premisesApart rightApart
  obtain ⟨converse, converseIs⟩ := converseClause_some (relation := relation) leftApart premisesApart rightApart
  exact ⟨⟨triple, tripleChecked_ok sorted.typed.canonical splices flows tripleIs⟩,
    ⟨converse, tripleChecked_ok sorted.typed.canonical splices flows converseIs⟩⟩

/-- **A rule without a binding declaration, typed by the capture convention, is read by it**: its matched side, typed
in a capture context, reads by capture (`CaptureDeclaredAgreement.leftByCapture_of_ruleTyping`). -/
theorem captureCompatible_of_ruleTyping {rule : RewriteRule} {type : TypeExpr} (undeclared : rule.bindings = none)
    (typed : RuleTyping language rule scope type) : StepPremises.captureCompatible rule = true := by
  have reads := Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.leftByCapture_of_ruleTyping typed
    fun _ declared => by rw [undeclared] at declared; cases declared
  simp [StepPremises.captureCompatible, DirectLeftMatching.admits, undeclared, reads]

/-! ## Well-formed presentations -/

/-- **A well-formed rule**, against relation signatures: matching sorts its instances on closed object terms
(`SortedRewriting.MatchSorted` at a scope and a type, over the binder contexts with no collection-typed binder). Its
sides are typed over the variables of its instances and its premises over the variables of its premises, its instance
variables are declared once and bound by its left side or a premise, its step premises read only what is bound
before them, and each rest of its right side splices. -/
structure RuleWellFormed (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (rule : RewriteRule) :
    Prop where
  sorted : ∃ scope type, MatchSorted signatures language FreeTypeContext.empty
    (collectionFreeContexts FreeTypeContext.empty) rule scope type

/-- **A well-formed equation**, against relation signatures: read by the ordinary matcher (`readsRaw`), each
orientation of it that binds its variables matches sorted at each of its sorts, at the scope its sides give there
(`TypedEquations.OrientationsMatchSorted`); read under its binding declaration, it declares distinct names. -/
structure EquationWellFormed (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (equation : Equation) :
    Prop where
  sorted : readsRaw equation = true →
    TypedEquations.OrientationsMatchSorted signatures language (collectionFreeContexts FreeTypeContext.empty) equation
  distinct : readsRaw equation = false → (equation.typeContext.map Prod.fst).Nodup

/-- **A well-formed presentation**, against relation signatures: it validates, and each of its rules and equations is
well-formed. -/
structure WellFormed (signatures : List LogicRelationDecl) (language : LanguageDef.Source) : Prop where
  valid : language.validate = []
  rules : ∀ rule ∈ language.rewrites, RuleWellFormed signatures language rule
  equations : ∀ equation ∈ language.equations, EquationWellFormed signatures language equation

/-! ## Compilable presentations -/

/-- **A rule the compiler reads**: its premises' patterns carry no binder display names, its freshness tests read only
rests matched before them, with their kinds. Under a binding declaration, its left occurrences must match directly and
its right side must use the capture reading (`StepPremises.captureCompatible`); without one, its typing gives it both
(`captureCompatible_of_ruleTyping`). -/
structure RuleCompilable (rule : RewriteRule) : Prop where
  canonical : ∀ premise ∈ rule.premises, premiseCanonical premise = true
  freshTests : freshFlows rule.left.freeFvarNames (kindedRests rule.left) rule.premises = true
  byCapture : rule.bindings.isSome = true → StepPremises.captureCompatible rule = true

/-- **An equation the compiler reads**: an orientation of it has clauses (`EquationRules.orientationEmitted`), binding
the variables of its instances and typed at a sort its sides determine. Read by the ordinary matcher, its premises'
patterns carry no binder display names, and the freshness tests of each orientation with clauses read only rests
matched before them, with their kinds. Read under its binding declaration, the clauses under the declaration read each
orientation with clauses (`EquationRules.orientationDeclaredReads`). -/
structure EquationCompilable (language : LanguageDef.Source) (equation : Equation) : Prop where
  emitted : ∃ orientation, EquationRules.orientationEmitted language equation orientation = true
  canonical : readsRaw equation = true → ∀ premise ∈ equation.premises, premiseCanonical premise = true
  freshTests : readsRaw equation = true → ∀ orientation,
    EquationRules.orientationEmitted language equation orientation = true →
      freshFlows (orientedRule equation orientation).left.freeFvarNames
        (kindedRests (orientedRule equation orientation).left) equation.premises = true
  declared : readsRaw equation = false → ∀ orientation,
    EquationRules.orientationEmitted language equation orientation = true →
      EquationRules.orientationDeclaredReads equation orientation = true

/-- **A presentation the compiler reads**: it reads each of its rules and equations. -/
structure Compilable (language : LanguageDef.Source) : Prop where
  rules : ∀ rule ∈ language.rewrites, RuleCompilable rule
  equations : ∀ equation ∈ language.equations, EquationCompilable language equation

/-! ## Totality -/

theorem ruleClauses_ok : ∀ {rules : List RewriteRule}, (∀ rule ∈ rules, RuleWellFormed signatures language rule) →
    (∀ rule ∈ rules, RuleCompilable rule) → ∃ cs, DemandRules.ruleClauses rules = .ok cs
  | [], _, _ => ⟨[], rfl⟩
  | rule :: rules, wellFormed, compilable => by
      obtain ⟨scope, type, sorted⟩ := (wellFormed rule List.mem_cons_self).sorted
      have read := compilable rule List.mem_cons_self
      obtain ⟨⟨c, here⟩, -⟩ := triple_compiles sorted read.canonical read.freshTests DemandRules.stepRelation rule.name
      obtain ⟨cs, later⟩ := ruleClauses_ok (fun other inside => wellFormed other (List.mem_cons_of_mem _ inside))
        fun other inside => compilable other (List.mem_cons_of_mem _ inside)
      have byCapture : StepPremises.captureCompatible rule = true := by
        cases declared : rule.bindings with
        | none => exact captureCompatible_of_ruleTyping declared sorted.typed
        | some _ => exact read.byCapture (by simp [declared])
      exact ⟨c :: cs, by simp [DemandRules.ruleClauses, DemandRules.ruleClause, here, later, byCapture]⟩

/-- **The triple of an orientation read under its declaration is lowered** whenever the clauses under the declaration
read the orientation. -/
theorem orientationTriple_declared {equation : Equation} {orientation : Orientation}
    (notRaw : readsRaw equation = false) (reads : EquationRules.orientationDeclaredReads equation orientation = true) :
    ∃ c, EquationRules.orientationTriple equation orientation = some c := by
  obtain ⟨spec, declaredIs, declaredReads⟩ := EquationRules.orientationDeclaredReads_spec reads
  unfold EquationRules.orientationTriple
  rw [ite_eq_right (by simp [notRaw]), declaredIs]
  exact declaredTriple_some declaredReads

/-- **The converse of an orientation read under its declaration is lowered** whenever the clauses under the
declaration read the orientation. -/
theorem orientationConverse_declared {equation : Equation} {orientation : Orientation}
    (notRaw : readsRaw equation = false) (reads : EquationRules.orientationDeclaredReads equation orientation = true) :
    ∃ c, EquationRules.orientationConverse equation orientation = some c := by
  obtain ⟨spec, declaredIs, declaredReads⟩ := EquationRules.orientationDeclaredReads_spec reads
  unfold EquationRules.orientationConverse
  rw [ite_eq_right (by simp [notRaw]), declaredIs]
  exact declaredConverse_some declaredReads

theorem orientationClauses_ok {equation : Equation} (wellFormed : EquationWellFormed signatures language equation)
    (compilable : EquationCompilable language equation) (orientation : Orientation) :
    ∃ cs, EquationRules.orientationClauses language equation orientation = .ok cs := by
  unfold EquationRules.orientationClauses
  split
  · rename_i emitted
    have parts := emitted
    simp only [EquationRules.orientationEmitted, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      at parts
    obtain ⟨binds, nonempty⟩ := parts
    obtain ⟨type, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    split
    · rename_i raw
      obtain ⟨⟨triple, tripleIs⟩, ⟨converse, converseIs⟩⟩ := triple_compiles
        (wellFormed.sorted raw orientation binds member) (by simpa using compilable.canonical raw)
        (by simpa using compilable.freshTests raw orientation emitted) EquationRules.equationRelation equation.name
      rw [orientedRule_premises] at tripleIs converseIs
      rw [tripleIs, converseIs]
      exact ⟨_, rfl⟩
    · rename_i notRaw
      have reads := compilable.declared (by simpa using notRaw) orientation emitted
      obtain ⟨triple, tripleIs⟩ := orientationTriple_declared (by simpa using notRaw) reads
      obtain ⟨converse, converseIs⟩ := orientationConverse_declared (by simpa using notRaw) reads
      rw [ite_eq_left reads, tripleIs, converseIs]
      exact ⟨_, rfl⟩
  · exact ⟨[], rfl⟩

theorem equationClauses_ok {equation : Equation} (wellFormed : EquationWellFormed signatures language equation)
    (compilable : EquationCompilable language equation) :
    ∃ cs, EquationRules.equationClauses language equation = .ok cs := by
  obtain ⟨orientation, emitted⟩ := compilable.emitted
  have parts := emitted
  simp only [EquationRules.orientationEmitted, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    at parts
  obtain ⟨type, member⟩ := List.exists_mem_of_ne_nil _ parts.2
  have candidate : type ∈ candidates language equation :=
    (List.mem_filter.mp member).1
  have determined : ((rootSorts language equation.typeContext equation.left).isNone &&
      (rootSorts language equation.typeContext equation.right).isNone) = false := by
    by_contra both
    simp only [Bool.not_eq_false, Bool.and_eq_true, Option.isNone_iff_eq_none] at both
    simp [candidates, both.1, both.2] at candidate
  have typedSomewhere : ((EquationSorts.orientationSorts language equation .forward).isEmpty &&
      (EquationSorts.orientationSorts language equation .reverse).isEmpty) = false := by
    cases orientation
    · simp [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem member)]
    · simp [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem member)]
  obtain ⟨forward, forwardIs⟩ := orientationClauses_ok wellFormed compilable .forward
  obtain ⟨reverse, reverseIs⟩ := orientationClauses_ok wellFormed compilable .reverse
  have nonempty : forward ++ reverse ≠ [] := by
    have here : ∀ {cs : List Clause}, EquationRules.orientationClauses language equation orientation = .ok cs →
        cs ≠ [] := by
      intro cs computed
      obtain ⟨-, -, triple, converse, -, -, rfl⟩ := (EquationRules.orientationClauses_spec computed).1 emitted
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨type, member, List.mem_cons_self⟩)
    cases orientation
    · exact fun empty => here forwardIs (List.append_eq_nil_iff.mp empty).1
    · exact fun empty => here reverseIs (List.append_eq_nil_iff.mp empty).2
  unfold EquationRules.equationClauses
  rw [ite_eq_right (by simp [determined]), ite_eq_right (by simp [typedSomewhere]), forwardIs, reverseIs]
  rcases clausesCase : forward ++ reverse with _ | ⟨c, cs⟩
  · exact absurd clausesCase nonempty
  · exact ⟨c :: cs, by simp [clausesCase]⟩

theorem allEquationClauses_ok : ∀ {equations : List Equation},
    (∀ equation ∈ equations, EquationWellFormed signatures language equation) →
    (∀ equation ∈ equations, EquationCompilable language equation) →
    ∃ cs, EquationRules.allEquationClauses language equations = .ok cs
  | [], _, _ => ⟨[], rfl⟩
  | equation :: equations, wellFormed, compilable => by
      obtain ⟨here, hereIs⟩ := equationClauses_ok (wellFormed equation List.mem_cons_self)
        (compilable equation List.mem_cons_self)
      obtain ⟨later, laterIs⟩ := allEquationClauses_ok
        (fun other inside => wellFormed other (List.mem_cons_of_mem _ inside))
        fun other inside => compilable other (List.mem_cons_of_mem _ inside)
      exact ⟨_, by simp [EquationRules.allEquationClauses, hereIs, laterIs]; rfl⟩

/-- **The compiler is total on the well-formed presentations it reads**: for every supply, the clauses of a
well-formed, compilable presentation are computed, with no refusal. -/
theorem clausesOf_total {language : LanguageDef.Source} (wellFormed : WellFormed signatures language)
    (compilable : Compilable language) (supply : List String) :
    ∃ program, EquationRules.clausesOf language supply = .ok program := by
  obtain ⟨rules, rulesIs⟩ := ruleClauses_ok wellFormed.rules compilable.rules
  obtain ⟨equations, equationsIs⟩ := allEquationClauses_ok wellFormed.equations compilable.equations
  exact ⟨_, by simp [EquationRules.clausesOf, rulesIs, equationsIs]; rfl⟩

/-- **The premises of a canonical presentation read canonical patterns.** -/
theorem premiseCanonical_eraseBinderMetadata : ∀ premise : Premise,
    premiseCanonical premise.eraseBinderMetadata = true
  | .relationQuery _ arguments => by
      simp only [Premise.eraseBinderMetadata, premiseCanonical, Pattern.hasCanonicalBinderMetadataList_eq_true_iff,
        List.mem_map]
      rintro _ ⟨argument, -, rfl⟩
      exact Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata argument
  | .freshness condition => Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata condition.term
  | .congruence source _ => Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata source
  | .scopedStep step => Pattern.eraseBinderMetadata_hasCanonicalBinderMetadata step.source
  | .forAll _ _ body => premiseCanonical_eraseBinderMetadata body

/-- **The compiler is total on the well-formed canonical presentations it reads**: the run of the clauses of a
language whose canonical presentation is well-formed and compilable is computed, with no refusal. -/
theorem compile_total {language : LanguageDef.Source}
    (wellFormed : WellFormed signatures language.eraseBinderMetadata)
    (compilable : Compilable language.eraseBinderMetadata) (supply : List String) :
    ∃ rules, EquationRules.compile language supply = .ok rules := by
  obtain ⟨program, computed⟩ := clausesOf_total wellFormed compilable supply
  exact ⟨_, by rw [EquationRules.compile_eq, computed]; rfl⟩

/-! ## Exact on typed terms -/

open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted CollectionChoiceDeterministic)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RowSorted TypesRedexesAt TypesRedexesOn ObjectTerm objectGSLT
  objectEquations relationArgTypes?)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)

/-- **A well-formed, compilable presentation compiles, and its compiled step is the reference step on typed
terms**: for every supply its clauses are computed, and from an object term of a sort at which the presentation types
its redexes, in a context of the family, the compiled relation of steps derives exactly the reference steps, to object
terms of the sort (`TypedCorrespondence.derives_step_iff_typed`). -/
theorem wellFormed_step_iff_typed {relEnv : RelationEnv} {free : FreeTypeContext} {contexts : Set (List TypeExpr)}
    (wellFormed : WellFormed signatures language) (compilable : Compilable language)
    (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language free argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ Mettapedia.OSLF.MeTTaIL.Engine.builtinRelationTuples language relation asked →
        RowSorted language free argTypes row)
    (dataRows : QueryPremises.DataRows relEnv language) {type : TypeExpr}
    (presentation : TypesRedexesAt signatures language free contexts type) (supply : List String) :
    ∃ program, EquationRules.clausesOf language supply = .ok program ∧
      ∀ {bound : List TypeExpr} {s : Pattern}, bound ∈ contexts → OpenPatternWellSorted language free bound type s →
        ∀ {w : NamesOnTheStep.Expr},
          DemandTransformation.Derives (DemandRules.premiseRelations relEnv language) program DemandRules.stepRelation
              (RootRewritesOnTheStep.encode s) w ↔
            ∃ t, w = RootRewritesOnTheStep.encode t ∧ Step relEnv language s t ∧
              OpenPatternWellSorted language free bound type t := by
  obtain ⟨program, computed⟩ := clausesOf_total wellFormed compilable supply
  exact ⟨program, computed, fun inContext sourceObject =>
    TypedCorrespondence.derives_step_iff_typed wellFormed.valid choice profile envRows builtinRows dataRows
      presentation (EquationRules.clausesOf_spec computed).1 inContext sourceObject⟩

/-- **A well-formed, compilable presentation compiles, and reachability by its compiled run is reachability in its
sorted GSLT modulo its equations**, on the object terms of a place (`TypedEquations.compiledReach_iff`). The
hypotheses: the presentation is well-formed and compilable, decides the element types of its collections, reads its
rules by capture, types its redexes at the sorts `sorts` over the contexts `contexts` and reads its equations on object
terms there; the relation environment answers requests of data with data and offers rows of object terms of the
declared argument types; the supply holds the constructors' labels wherever a converse chooses a name; and the place
has a sort of `sorts` and a context of the family, which is closed under the binders of the place. -/
theorem wellFormed_reach_iff {relEnv : RelationEnv} {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr}
    (wellFormed : WellFormed signatures language) (compilable : Compilable language)
    (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ Mettapedia.OSLF.MeTTaIL.Engine.builtinRelationTuples language relation asked →
        RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : QueryPremises.DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (onObjects : TypedEquations.EquationsOnObjects signatures language contexts sorts) {supply : List String}
    (supplied : TypedEquations.SuppliesChoices language supply) :
    ∃ program, EquationRules.clausesOf language supply = .ok program ∧
      ∀ {bound : List TypeExpr} {type : TypeExpr}, bound ∈ contexts → type ∈ sorts →
        TypedEquations.BindersClosed language type contexts → ∀ {s t : ObjectTerm language bound type},
        Relation.ReflTransGen
            (DemandTransformation.Moves (DemandRules.premiseRelations relEnv language) program EquationRules.moves)
            (EquationRules.placeRow bound type s.1) (EquationRules.placeRow bound type t.1) ↔
          ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises relEnv) language bound type).Step s u ∧
            (objectEquations (engineBasePremises relEnv) language bound type).r u t := by
  obtain ⟨program, computed⟩ := clausesOf_total wellFormed compilable supply
  exact ⟨program, computed, fun inContext sort closed =>
    TypedEquations.compiledReach_iff wellFormed.valid choice profile envRows builtinRows dataRows presentation
      onObjects supplied computed inContext sort closed⟩

end Mettapedia.GSLT.Compilation.Uniform.Totality
