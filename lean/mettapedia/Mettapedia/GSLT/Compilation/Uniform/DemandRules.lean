module

public import Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
public import Mettapedia.GSLT.Compilation.Uniform.StepPremises
public import Mettapedia.GSLT.Compilation.Uniform.Requests
public import Mettapedia.GSLT.Compilation.Uniform.CollectionMatching
public import Mettapedia.GSLT.Compilation.Uniform.DataClauses
public import Mettapedia.OSLF.MeTTaIL.ContextualStepFuel

/-!
# Rules as clauses

An authored rule is one clause of the relation of steps (`tripleClause`): its left side is matched, its premises are
goals, and its right side is instantiated by the capture convention at depth zero, from the rule's binding sites: each
value moves from the depth of its capture to the depth of its use, lifted where it is used deeper and lowered where it
is used shallower, and there is no instance where a value would leave a binder it uses. A bag or a set
on the left side is matched by picking its elements from its list, in turn; one on the right side is instantiated from
the lists its rests hold. Every input is read as the source reads it, at the names bound before it: the variable of a
name nothing has bound yet is replaced by the name itself (`literalize`). A query asks its relation for the rows of its
arguments read so (`Requests.requestRows?`): a bag or set rest nothing has bound yet is carried as an open tail, and
the elements of one bound before are spliced in, its list read off it by unwrapping. Its arguments are matched against
the row it gets, picking the elements of their bags and sets; a step premise
instantiates its source by the capture convention at the premise's depth, as the reference reads it, asks the relation
of steps, and matches its target against the answer the same way; a freshness condition is decided by the source's own freshness check. A name of the
right side that nothing binds is read as itself too. A rest of the right side that is a vector rest of the left side is
spliced in by its list; every other rest, of a vector, a bag or a set, by unwrapping the value of its name
(`CollectionMatching.unwrapRelation`, the list of a collection of a kind), so the clause fires only where that value is
a closed collection of the rest's kind.

A quantified premise asks a relation of its own (`forAllRelation`) about its collection's list, unwrapped whatever the
collection's kind, and the values of the names bound before it. That relation has two clauses per quantified premise (`Quantified.clauses`): none for no
elements, and for a first element its body's goals with the parameter bound to it, then the other elements. The
clauses are keyed by the premise's structure (`Quantified.key`), so equal keys mean equal clauses, and the body's
names stay inside it.

An instance of the clause whose goals hold is an instance of the triple whose premises have witnesses, at every term
(`triple_sound`); at data the converse holds for an instance that closes its splices (`triple_complete`), when the
relations answer data where they are asked (`QueryPremises.DataRows` for requests of data, `StepPremises.OpenRows` for
the rows a request with an open tail can match). So the least model of the rules' clauses is the reference step
relation at data whose steps close their splices (`derives_step_iff`, `StepPremises.SplicesClose`): every derivation
is an instance of a rule that closes its splices (`closedInstance_of_derivesAt`), so a step (`step_of_derivesAt`), and
every step of data that closes its splices, and whose premises' steps close theirs, is a derivation
(`derives_of_stepValid`). A step whose splice stays open is no datum, and no clause derives it.

The converse clause of a triple reads the triple backwards (`converseClause`): its input is an instance of the right side,
read back by the converses of the instantiation's goals (lowering for a lift, wrapping for an unwrap), and its output
is every term the left side matches. It relates exactly the instances of the triple taken back (`converse_sound`,
`converse_complete`).

A left side whose free-variable occurrences sit off their capture depths is read as the reference reads it
(`readTriple`): the clause matches each such occurrence under a fresh name and reads the name against the value of its
metavariable, lowered across the binders between them; an occurrence above its capture reads nothing
(`readTriple_sound`, `readTriple_complete`).
The compiler checks the shape a triple needs, by name (`tripleChecked`, `ruleClause`). A rule whose left occurrences
read the encountered subterms directly (`DirectLeftMatching.admits`), and whose right side, under a binding
declaration, is constructible at its capture sites (`ReferenceStep.readsByCapture`), has the triple's clause
(`StepPremises.captureCompatible`). A rule without a binding declaration whose rests sit at their capture depths has
the clause read at its capture depths (`StepPremises.captureReadable`). Any other rule is refused, as
`contextualMatch` when its right side reads by capture. Other requirements are a right side without binder names,
every rest of the right side a rest of the left side of its kind or a name bound before it that can be spliced in
(`spliceable`), and premises of the shapes they are read in (`flows?`). A rest of a query bound before it, of any
kind and however it was bound, is spliced into the request by unwrapping its value, and is matched again against the
row the query gets, so wherever the query holds it is a closed collection of its kind. A rest of a step premise's source
or of a freshness term is one the left side or an earlier premise bound to a closed collection of its kind, or a vector
rest of the left side.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.DemandRules

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar BindingsValued)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (StepValid PremisesValid Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness stepDepth stepEndpoints
  ruleReduct?_of_readsByCapture readsByCapture applyBindingsMoved?
  captureSitesOf bindParameter bodySites)
open RootRewritesOnTheStep (labelCode labelCode_injective symTerm appTerm encode encodeList encode_injective
  encodeList_inj optionRow)
open OrderedMatching (ordered isData isDataList names namesList restNames Settled DataOn
  Covers lookup_of_valued)
open OrderedRows (lower? inst_lower exists_witness Captured Holds unknowns_lower)
open RuleSyntax.Machines (unknowns)
open QueryPremises (DataRows queryRows)
open QueryRulesOnTheStep (valueRow)
open Mettapedia.OSLF.MeTTaIL.Substitution (checkFreshness)
open RuleSyntax.ComputedConditions (Relations)
open StepPremises (Flows Hold TripleShape triple_data nextBound scopeOf mem_scopeOf restrict boundAfter
  OpenRows openQueries closes SplicesClose closes_rule_iff kindedRests bagSettled_kindedRests kindedRestsList
  bagSettled_kindedRestsList kindedRests_names kindedRestsList_names)
open Requests (requestRow? requestRows? requestRow_sound requestRows_sound requestRow_complete requestRows_complete
  requestRow_scope requestRows_scope requestRow_moded requestRows_moded)
open DemandTransformation (Goal Clause goalHolds goalUnknowns goalInputs DerivesAt Derives InputsBound)
open MatchesAndInstances (vectorRests bagRests vectorRestsList bagRestsList BagSettled
  allNoExplicitSubst_of_binderFreeList canonicalList_of_binderFreeList)
open CollectionMatching (matchRow matchRows matchRows_sound matchRows_complete matchRows_scope matchRows_moded
  invertGoals CollectionProgram matchRow_sound matchRow_complete matchRow_scope
  matchRow_decodes matchRow_matching matchRow_moded matchRow_readBack invertGoals_hold mem_invertGoals_unknowns
  untouched_name holds_congr goals_agree InScope AgreeOutside)
open Instantiation (buildRow BuildClauses buildRow_sound buildRow_closes buildRow_complete buildRow_scope buildRow_moded)
open CollectionMatching (collectionTerm listUnknown listUnknown_ne listUnknown_injective unwrapRelation)
open UnificationClauses (triple)
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)

/-! ## The clause of a triple -/

/-- The relation of steps. -/
def stepRelation : ℕ := 0

/-- **The relations a rule's goals consult**: the queried relations, and freshness: the row of a name and the row
of a term in which the name does not occur free. The source's own freshness check decides it. -/
def premiseRelations (relEnv : RelationEnv) (language : LanguageDef.Source) : Relations :=
  fun f arguments value =>
    (∃ relation request row, f = labelCode relation ∧ arguments = [encodeList request] ∧ value = encodeList row ∧
      row ∈ queryRows relEnv language relation request) ∨
    ∃ name term, arguments = [encode (.fvar name), encode term] ∧ value = .sym 0 ∧
      checkFreshness { varName := name, term := term } = true

/-! ## Names read as themselves -/

/-- The row of a name read as itself. -/
def literalRow (name : String) : Tm := toTerm (encode (.fvar name))

/-- **Reading some names as themselves**: the variable of each becomes the name's row. -/
def literalSubst (unbound : List String) : Mettapedia.Logic.LP.Subst rowSig := fun x =>
  match unbound.find? (fun name => labelCode name == x) with
  | some name => literalRow name
  | none => .var x

/-- A row pattern with some names read as themselves. -/
def literalize (unbound : List String) (t : Tm) : Tm := (literalSubst unbound).applyTerm t

/-- A goal with some names read as themselves. -/
def literalGoal (unbound : List String) : Goal → Goal
  | .query condition => .query
      { name := condition.name
        arguments := condition.arguments.map (literalize unbound)
        value := literalize unbound condition.value }
  | .ask relation input output => .ask relation (literalize unbound input) (literalize unbound output)

/-- An instantiation with some names read as themselves. -/
def literalValues (θ : ℕ → Expr) (unbound : List String) : ℕ → Expr := fun x =>
  match unbound.find? (fun name => labelCode name == x) with
  | some name => encode (.fvar name)
  | none => θ x

theorem inst_applyTerm (θ : ℕ → Expr) (σ : Mettapedia.Logic.LP.Subst rowSig) :
    ∀ t : Tm, inst θ (σ.applyTerm t) = inst (fun x => inst θ (σ x)) t
  | .var _ => rfl
  | .const (.sym _) => rfl
  | .const (.name _) => rfl
  | .app .app ts => by
      show Expr.app (inst θ (σ.applyTerm (ts head))) (inst θ (σ.applyTerm (ts tail))) = _
      rw [inst_applyTerm θ σ (ts head), inst_applyTerm θ σ (ts tail)]
      rfl
  | .app .code ts => by
      show Expr.code (inst θ (σ.applyTerm (ts body))) = _
      rw [inst_applyTerm θ σ (ts body)]
      rfl

theorem inst_literalize (θ : ℕ → Expr) (unbound : List String) (t : Tm) :
    inst θ (literalize unbound t) = inst (literalValues θ unbound) t := by
  rw [literalize, inst_applyTerm]
  congr 1
  funext x
  simp only [literalSubst, literalValues]
  split
  · exact inst_toTerm θ _
  · rfl

theorem goalHolds_literal {R : Relations} {D : ℕ → Expr → Expr → Prop} {θ : ℕ → Expr} {unbound : List String} :
    ∀ g : Goal, goalHolds R D θ (literalGoal unbound g) ↔ goalHolds R D (literalValues θ unbound) g
  | .query condition => by
      simp only [literalGoal, goalHolds, List.map_map]
      rw [inst_literalize]
      have same : (inst θ ∘ literalize unbound) = inst (literalValues θ unbound) := funext (inst_literalize θ unbound)
      rw [same]
  | .ask relation input output => by simp only [literalGoal, goalHolds, inst_literalize]

theorem literalValues_of_mem {θ : ℕ → Expr} {unbound : List String} {name : String} (inside : name ∈ unbound) :
    literalValues θ unbound (labelCode name) = encode (.fvar name) := by
  simp only [literalValues]
  split
  · rename_i found foundIs
    have := List.find?_some foundIs
    simp only [beq_iff_eq] at this
    rw [labelCode_injective this]
  · rename_i absent
    rw [List.find?_eq_none] at absent
    exact absurd (absent name inside) (by simp)

@[simp] theorem literalValues_nil (θ : ℕ → Expr) : literalValues θ [] = θ := by
  funext x
  simp [literalValues]

theorem literalValues_of_not_mem {θ : ℕ → Expr} {unbound : List String} {x : ℕ}
    (outside : ∀ name ∈ unbound, labelCode name ≠ x) : literalValues θ unbound x = θ x := by
  simp only [literalValues]
  split
  · rename_i found foundIs
    have := List.find?_some foundIs
    simp only [beq_iff_eq] at this
    exact absurd this (outside found (List.mem_of_find?_eq_some foundIs))
  · rfl

theorem unknowns_literalize (unbound : List String) :
    ∀ (t : Tm) {x : ℕ}, x ∈ unknowns (literalize unbound t) → x ∈ unknowns t ∧ ∀ name ∈ unbound, labelCode name ≠ x
  | .var y, x, inside => by
      simp only [literalize, Mettapedia.Logic.LP.Subst.applyTerm_var, literalSubst] at inside
      split at inside
      · simp [literalRow, Instantiation.unknowns_toTerm] at inside
      · rename_i absent
        rw [List.find?_eq_none] at absent
        simp only [unknowns, List.mem_singleton] at inside
        subst inside
        refine ⟨List.mem_singleton_self _, fun name member same => ?_⟩
        have := absent name member
        simp [same] at this
  | .const _, _, inside => by simp [literalize, unknowns] at inside
  | .app .app ts, x, inside => by
      have split : unknowns (literalize unbound (.app .app ts)) =
          unknowns (literalize unbound (ts head)) ++ unknowns (literalize unbound (ts tail)) := rfl
      rw [split, List.mem_append] at inside
      rcases inside with inside | inside
      · obtain ⟨member, outside⟩ := unknowns_literalize unbound (ts head) inside
        exact ⟨List.mem_append_left _ member, outside⟩
      · obtain ⟨member, outside⟩ := unknowns_literalize unbound (ts tail) inside
        exact ⟨List.mem_append_right _ member, outside⟩
  | .app .code ts, x, inside => by
      have split : unknowns (literalize unbound (.app .code ts)) = unknowns (literalize unbound (ts body)) := rfl
      rw [split] at inside
      exact unknowns_literalize unbound (ts body) inside

/-- The names of a list that are not bound yet. -/
def unboundIn (bound mentioned : List String) : List String := mentioned.filter (· ∉ bound)

theorem mem_unboundIn {bound mentioned : List String} {name : String} :
    name ∈ unboundIn bound mentioned ↔ name ∈ mentioned ∧ name ∉ bound := by
  simp [unboundIn]

theorem mem_unknowns_literalize {unbound : List String} {t : Tm} {x : ℕ}
    (inside : x ∈ unknowns (literalize unbound t)) : x ∈ unknowns t :=
  (unknowns_literalize unbound t inside).1

theorem goalUnknowns_literal {unbound : List String} :
    ∀ (g : Goal) {x : ℕ}, x ∈ goalUnknowns (literalGoal unbound g) →
      x ∈ goalUnknowns g ∧ ∀ name ∈ unbound, labelCode name ≠ x
  | .query condition, x, inside => by
      simp only [literalGoal, goalUnknowns, List.mem_append, List.mem_flatMap, List.mem_map] at inside ⊢
      rcases inside with ⟨_, ⟨argument, member, rfl⟩, inArgument⟩ | inValue
      · obtain ⟨found, outside⟩ := unknowns_literalize unbound argument inArgument
        exact ⟨.inl ⟨argument, member, found⟩, outside⟩
      · obtain ⟨found, outside⟩ := unknowns_literalize unbound _ inValue
        exact ⟨.inr found, outside⟩
  | .ask _ input output, x, inside => by
      simp only [literalGoal, goalUnknowns, List.mem_append] at inside ⊢
      rcases inside with inInput | inOutput
      · obtain ⟨found, outside⟩ := unknowns_literalize unbound input inInput
        exact ⟨.inl found, outside⟩
      · obtain ⟨found, outside⟩ := unknowns_literalize unbound output inOutput
        exact ⟨.inr found, outside⟩

theorem mem_unknowns_literalize_of {unbound : List String} :
    ∀ (t : Tm) {x : ℕ}, x ∈ unknowns t → (∀ name ∈ unbound, labelCode name ≠ x) → x ∈ unknowns (literalize unbound t)
  | .var y, x, inside, outside => by
      simp only [unknowns, List.mem_singleton] at inside
      subst inside
      have absent : unbound.find? (fun name => labelCode name == x) = none := by
        rw [List.find?_eq_none]
        intro name member same
        exact outside name member (by simpa using same)
      show x ∈ unknowns ((literalSubst unbound) x)
      simp [literalSubst, absent]
  | .const _, _, inside, _ => by simp [unknowns] at inside
  | .app .app ts, x, inside, outside => by
      have split : unknowns (literalize unbound (.app .app ts)) =
          unknowns (literalize unbound (ts head)) ++ unknowns (literalize unbound (ts tail)) := rfl
      have split' : unknowns (.app .app ts : Tm) = unknowns (ts head) ++ unknowns (ts tail) := rfl
      rw [split]
      rw [split'] at inside
      rcases List.mem_append.mp inside with found | found
      · exact List.mem_append_left _ (mem_unknowns_literalize_of (ts head) found outside)
      · exact List.mem_append_right _ (mem_unknowns_literalize_of (ts tail) found outside)
  | .app .code ts, x, inside, outside => by
      have split : unknowns (literalize unbound (.app .code ts)) = unknowns (literalize unbound (ts body)) := rfl
      have split' : unknowns (.app .code ts : Tm) = unknowns (ts body) := rfl
      rw [split]
      rw [split'] at inside
      exact mem_unknowns_literalize_of (ts body) inside outside

theorem goalUnknowns_literal_of {unbound : List String} :
    ∀ (g : Goal) {x : ℕ}, x ∈ goalUnknowns g → (∀ name ∈ unbound, labelCode name ≠ x) →
      x ∈ goalUnknowns (literalGoal unbound g)
  | .query condition, x, inside, outside => by
      simp only [literalGoal, goalUnknowns, List.mem_append, List.mem_flatMap, List.mem_map] at inside ⊢
      rcases inside with ⟨argument, member, inArgument⟩ | inValue
      · exact .inl ⟨_, ⟨argument, member, rfl⟩, mem_unknowns_literalize_of argument inArgument outside⟩
      · exact .inr (mem_unknowns_literalize_of _ inValue outside)
  | .ask _ input output, x, inside, outside => by
      simp only [literalGoal, goalUnknowns, List.mem_append] at inside ⊢
      rcases inside with found | found
      · exact .inl (mem_unknowns_literalize_of input found outside)
      · exact .inr (mem_unknowns_literalize_of output found outside)

theorem goalInputs_literal {unbound : List String} :
    ∀ (g : Goal) {x : ℕ}, x ∈ goalInputs (literalGoal unbound g) →
      x ∈ goalInputs g ∧ ∀ name ∈ unbound, labelCode name ≠ x
  | .query condition, x, inside => by
      simp only [literalGoal, goalInputs, List.mem_flatMap, List.mem_map] at inside ⊢
      obtain ⟨_, ⟨argument, member, rfl⟩, inArgument⟩ := inside
      obtain ⟨found, outside⟩ := unknowns_literalize unbound argument inArgument
      exact ⟨⟨argument, member, found⟩, outside⟩
  | .ask _ input _, x, inside => by
      simp only [literalGoal, goalInputs] at inside ⊢
      exact unknowns_literalize unbound input inside

/-- **Reading names as themselves binds them**: goals moded once those names' unknowns are bound are moded without
them once the names are read as themselves. -/
theorem inputsBound_literal {unbound : List String} : ∀ {before : List ℕ} {goals : List Goal},
    InputsBound (before ++ unbound.map labelCode) goals → InputsBound before (goals.map (literalGoal unbound))
  | before, [], _ => .nil before
  | before, g :: goals, .cons first later => by
      refine .cons (fun x inside => ?_) (inputsBound_literal (InputsBound.mono ?_ later))
      · obtain ⟨found, outside⟩ := goalInputs_literal g inside
        rcases List.mem_append.mp (first x found) with inBefore | literal
        · exact inBefore
        · obtain ⟨name, member, rfl⟩ := List.mem_map.mp literal
          exact absurd rfl (outside name member)
      · intro x inside
        rcases List.mem_append.mp inside with front | inGoal
        · rcases List.mem_append.mp front with inBefore | literal
          · exact List.mem_append_left _ (List.mem_append_left _ inBefore)
          · exact List.mem_append_right _ literal
        · by_cases isLiteral : ∃ name ∈ unbound, labelCode name = x
          · obtain ⟨name, member, rfl⟩ := isLiteral
            exact List.mem_append_right _ (List.mem_map.mpr ⟨name, member, rfl⟩)
          · simp only [not_exists, not_and] at isLiteral
            exact List.mem_append_left _ (List.mem_append_right _ (goalUnknowns_literal_of g inGoal isLiteral))

/-- The relation of a quantified premise: it holds of a key, a list of elements and the values of a context. -/
def forAllRelation : ℕ := 35

/-- The names a premise mentions in its clause. -/
def premiseNamesOf : Premise → List String
  | .relationQuery _ arguments => namesList arguments
  | .freshness condition => condition.varName :: names condition.term
  | .congruence source target => names source ++ names target
  | .scopedStep step => names step.source ++ names step.target
  | .forAll collection _ _ => [collection]

/-- The names some premises mention. -/
def premiseNames (premises : List Premise) : List String := premises.flatMap premiseNamesOf

theorem premiseNamesOf_step {premise : Premise} {source target : Pattern}
    (endpoints : stepEndpoints premise = some (source, target)) :
    premiseNamesOf premise = names source ++ names target := by
  cases premise <;> simp_all [stepEndpoints, premiseNamesOf]

/-- **A premise as a pattern**: the parts the clauses of a quantified premise over it are read from. A scoped step
premise counts its binders. -/
def premiseKey : Premise → Pattern
  | .relationQuery relation arguments => .apply "query" [.fvar relation, .collection .vec arguments none]
  | .freshness condition => .apply "fresh" [.fvar condition.varName, condition.term]
  | .congruence source target => .apply "step" [source, target]
  | .scopedStep step => .apply "scoped" [.bvar step.binders.length, step.source, step.target]
  | .forAll collection parameter body => .apply "all" [.fvar collection, .fvar parameter, premiseKey body]

/-- Some names as a pattern. -/
def namesPattern (names : List String) : Pattern := .collection .vec (names.map .fvar) none

/-- **A quantified premise, as its clauses read it**: the rests of the clauses, the binding sites, the names its body
sees besides its parameter, its parameter, and its body. -/
structure Quantified where
  rests : List String
  sites : Pattern
  context : List String
  parameter : String
  body : Premise

/-- The quantified premise with a parameter and a body, in a clause with some rests and binding sites, at the names
bound before it. -/
def quantifiedAt (rests : List String) (sites : Pattern) (bound : List String) (parameter : String) (body : Premise) :
    Quantified :=
  { rests := rests.filter (· ≠ parameter), sites, context := bound.filter (· ≠ parameter), parameter, body }

/-- The key of a quantified premise's clauses: a constant row of everything they are read from. -/
def Quantified.key (q : Quantified) : Tm :=
  toTerm (encode (.apply "key" [q.sites, namesPattern q.rests, .fvar q.parameter, premiseKey q.body,
    namesPattern q.context]))

/-- The names a quantified premise's clauses mention; their fresh lists avoid them. -/
def Quantified.avoid (q : Quantified) : List String := q.parameter :: q.context ++ premiseNamesOf q.body

/-- The row of the values of some names. -/
def contextRow : List String → Tm
  | [] => symTerm 0
  | name :: names => appTerm (.var (labelCode name)) (contextRow names)

/-- **The goals of a step premise**: its source instantiated by the capture convention at the premise's depth, as the
reference reads it, with the names not bound before it read as themselves, a goal asking the relation of steps for what
the source steps to, and its target matched against that, picking the elements of its bags and sets from fresh lists;
with the next fresh unknown. -/
def stepGoals (rests avoid : List String) (sites : Pattern) (bound : List String) (next : ℕ) (premise : Premise)
    (source target : Pattern) : Option (List Goal × ℕ) :=
  (buildRow rests avoid sites (stepDepth sites premise) next source).bind fun built =>
    (matchRow rests avoid built.2.2 target).map fun matched =>
      (built.2.1.map (literalGoal (unboundIn bound (names source))) ++
        .ask stepRelation (literalize (unboundIn bound (names source)) built.1) matched.1 :: matched.2.1, matched.2.2)

/-- **The goals of a quantified premise**: the list of its collection, of whatever kind, unwrapped from the collection
unless the collection is a vector rest, already a list; and a goal asking the relation of the quantified premise for
its key, the list and the values of its context. The fresh unknown after the list's holds the collection's kind. -/
def forAllGoals (rests avoid bound : List String) (next : ℕ) (collection : String) (q : Quantified) : List Goal :=
  if collection ∈ rests then
    [.ask forAllRelation (triple q.key (.var (labelCode collection)) (contextRow q.context)) (symTerm 0)]
  else
    [.ask unwrapRelation (literalize (unboundIn bound [collection]) (.var (labelCode collection)))
        (appTerm (.var (listUnknown avoid (next + 1))) (.var (listUnknown avoid next))),
      .ask forAllRelation (triple q.key (.var (listUnknown avoid next)) (contextRow q.context)) (symTerm 0)]

/-- The goals of a premise, and the next fresh unknown, at the names bound before it, the others read as themselves:
a query asks its relation for the row of its arguments as it asks them, and its arguments are matched against the row it
gets, picking the elements of their bags and sets from fresh lists; a step premise asks the relation of steps; and a
freshness condition is a condition on freshness of its name in its term, the term read as a query's request is. -/
def premiseGoal (rests avoid : List String) (sites : Pattern) (bound : List String) (next : ℕ) :
    Premise → Option (List Goal × ℕ)
  | .relationQuery relation arguments => (requestRows? rests avoid bound next arguments (symTerm 0)).bind
      fun request => (matchRows rests avoid request.2.2 arguments (symTerm 0)).map fun matched =>
        (request.2.1.map (literalGoal (unboundIn bound (namesList arguments))) ++
          .query
            { name := labelCode relation
              arguments := [literalize (unboundIn bound (namesList arguments)) request.1]
              value := matched.1 } :: matched.2.1, matched.2.2)
  | .freshness condition => (requestRow? rests avoid bound next condition.term).map fun request =>
      (request.2.1.map (literalGoal (unboundIn bound (condition.varName :: names condition.term))) ++
        [.query
          { name := 0
            arguments := [literalize (unboundIn bound (condition.varName :: names condition.term))
                (.var (labelCode condition.varName)),
              literalize (unboundIn bound (condition.varName :: names condition.term)) request.1]
            value := symTerm 0 }], request.2.2)
  | .congruence source target => stepGoals rests avoid sites bound next (.congruence source target) source target
  | .scopedStep step => stepGoals rests avoid sites bound next (.scopedStep step) step.source step.target
  | .forAll collection parameter body =>
      (premiseGoal (quantifiedAt rests (bodySites sites collection parameter) bound parameter body).rests
          (quantifiedAt rests (bodySites sites collection parameter) bound parameter body).avoid (bodySites sites collection parameter)
          (scopeOf bound parameter) 1 body).map fun _ =>
        (forAllGoals rests avoid bound next collection (quantifiedAt rests (bodySites sites collection parameter) bound parameter body),
          next + 2)

/-- The goals of premises, in their order, and the next fresh unknown, from the names bound before the first. -/
def premiseGoals (rests avoid : List String) (sites : Pattern) : List String → ℕ → List Premise →
    Option (List Goal × ℕ)
  | _, next, [] => some ([], next)
  | bound, next, premise :: premises => (premiseGoal rests avoid sites bound next premise).bind fun here =>
      (premiseGoals rests avoid sites (nextBound bound premise) here.2 premises).map fun later =>
        (here.1 ++ later.1, later.2)

/-- The clause of a quantified premise for no elements. -/
def Quantified.nilClause (q : Quantified) : Clause :=
  { relation := forAllRelation, input := triple q.key (symTerm 0) (contextRow q.context), output := symTerm 0,
    body := [] }

/-- The clause of a quantified premise for a first element: the body's goals with the parameter bound to it, then the
other elements. -/
def Quantified.consClause (q : Quantified) (bodyGoals : List Goal) : Clause :=
  { relation := forAllRelation,
    input := triple q.key (appTerm (.var (labelCode q.parameter)) (.var (listUnknown q.avoid 0)))
      (contextRow q.context),
    output := symTerm 0,
    body := bodyGoals ++
      [.ask forAllRelation (triple q.key (.var (listUnknown q.avoid 0)) (contextRow q.context)) (symTerm 0)] }

/-- **The clauses of a quantified premise**: none for no elements, and for an element, its body's goals with the
parameter bound to it, then the rest. -/
def Quantified.clauses (q : Quantified) : Option (List Clause) :=
  (premiseGoal q.rests q.avoid q.sites (q.parameter :: q.context) 1 q.body).map fun bodyGoals =>
    [q.nilClause, q.consClause bodyGoals.1]

/-- The quantified premises of a premise at the names bound before it: its own, and those inside its body. -/
def premiseQuantified (rests : List String) (sites : Pattern) (bound : List String) : Premise → List Quantified
  | .relationQuery _ _ => []
  | .freshness _ => []
  | .congruence _ _ => []
  | .scopedStep _ => []
  | .forAll collection parameter body => quantifiedAt rests (bodySites sites collection parameter) bound parameter body ::
      premiseQuantified (rests.filter (· ≠ parameter)) (bodySites sites collection parameter) (scopeOf bound parameter) body

/-- The quantified premises of premises, from the names bound before the first. -/
def premisesQuantified (rests : List String) (sites : Pattern) : List String → List Premise → List Quantified
  | _, [] => []
  | bound, premise :: premises => premiseQuantified rests sites bound premise ++
      premisesQuantified rests sites (nextBound bound premise) premises

theorem premisesQuantified_cons {rests : List String} {sites : Pattern} {bound : List String} {premise : Premise}
    {premises : List Premise} :
    premisesQuantified rests sites bound (premise :: premises) =
      premiseQuantified rests sites bound premise ++ premisesQuantified rests sites (nextBound bound premise) premises :=
  rfl

/-- The clauses of quantified premises are clauses of a program. -/
def QuantifiedPresent (program : List Clause) (quantified : List Quantified) : Prop :=
  ∀ q ∈ quantified, ∀ cs, q.clauses = some cs → ∀ c ∈ cs, c ∈ program

theorem premiseGoals_single {rests avoid : List String} {sites : Pattern} {bound : List String} {next : ℕ}
    {premise : Premise} {result : List Goal × ℕ} (lowered : premiseGoal rests avoid sites bound next premise = some result) :
    premiseGoals rests avoid sites bound next [premise] = some result := by
  simp [premiseGoals, lowered]

theorem premiseGoal_step {rests avoid : List String} {sites : Pattern} {bound : List String} {next : ℕ}
    {premise : Premise} {source target : Pattern} (endpoints : stepEndpoints premise = some (source, target)) :
    premiseGoal rests avoid sites bound next premise = stepGoals rests avoid sites bound next premise source target := by
  cases premise <;> simp_all [stepEndpoints, premiseGoal]

/-! ## Quantified premises: lists, contexts and keys -/

theorem inst_contextRow_agree {θ θ' : ℕ → Expr} : ∀ {names : List String},
    inst θ (contextRow names) = inst θ' (contextRow names) → ∀ name ∈ names, θ (labelCode name) = θ' (labelCode name)
  | [], _, _, inside => absurd inside List.not_mem_nil
  | _ :: _, same, name, inside => by
      simp only [contextRow, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, Expr.app.injEq]
        at same
      rcases List.mem_cons.mp inside with rfl | later
      · exact same.1
      · exact inst_contextRow_agree same.2 name later

theorem inst_contextRow_congr {θ θ' : ℕ → Expr} : ∀ {names : List String},
    (∀ name ∈ names, θ (labelCode name) = θ' (labelCode name)) → inst θ (contextRow names) = inst θ' (contextRow names)
  | [], _ => rfl
  | _ :: _, agree => by
      simp only [contextRow, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown]
      rw [agree _ List.mem_cons_self, inst_contextRow_congr fun name inside => agree name (List.mem_cons_of_mem _ inside)]

theorem unknowns_contextRow : ∀ names : List String, unknowns (contextRow names) = names.map labelCode
  | [] => by simp [contextRow]
  | name :: names => by
      simp [contextRow, RootRewritesOnTheStep.unknowns_appTerm, unknowns_contextRow names]

theorem namesPattern_injective {first second : List String} (same : namesPattern first = namesPattern second) :
    first = second := by
  simp only [namesPattern, Pattern.collection.injEq, true_and, and_true] at same
  exact (List.map_injective_iff.mpr fun _ _ fvars => Pattern.fvar.inj fvars) same

theorem Quantified.key_same {θ θ' : ℕ → Expr} {q q' : Quantified} (same : inst θ' q'.key = inst θ q.key) :
    q'.rests = q.rests ∧ q'.sites = q.sites ∧ q'.context = q.context ∧ q'.parameter = q.parameter ∧
      premiseKey q'.body = premiseKey q.body := by
  simp only [Quantified.key, inst_toTerm] at same
  have patterns := encode_injective same
  simp only [Pattern.apply.injEq, true_and, List.cons.injEq, and_true, Pattern.fvar.injEq] at patterns
  obtain ⟨sites, rests, parameter, body, context⟩ := patterns
  exact ⟨namesPattern_injective rests, sites, namesPattern_injective context, parameter, body⟩

theorem premiseNamesOf_key {premise premise' : Premise} (same : premiseKey premise' = premiseKey premise) :
    premiseNamesOf premise' = premiseNamesOf premise := by
  cases premise <;> cases premise' <;> simp_all [premiseKey, premiseNamesOf]

/-- **A premise's goals are read off its key.** -/
theorem premiseGoal_key : ∀ {rests avoid : List String} {sites : Pattern} {bound : List String} {next : ℕ}
    (premise : Premise) {premise' : Premise}, premiseKey premise' = premiseKey premise →
      premiseGoal rests avoid sites bound next premise' = premiseGoal rests avoid sites bound next premise
  | _, _, _, _, _, .relationQuery _ _, premise', same => by
      cases premise' <;> simp_all [premiseKey]
  | _, _, _, _, _, .freshness condition, premise', same => by
      cases premise' with
      | freshness condition' =>
          obtain ⟨varName, term⟩ := condition
          obtain ⟨varName', term'⟩ := condition'
          simp_all [premiseKey]
      | _ => simp [premiseKey] at same
  | _, _, _, _, _, .congruence _ _, premise', same => by
      cases premise' <;> simp_all [premiseKey]
  | _, _, _, _, _, .scopedStep step, premise', same => by
      cases premise' with
      | scopedStep step' =>
          simp only [premiseKey, Pattern.apply.injEq, List.cons.injEq, Pattern.bvar.injEq, and_true, true_and]
            at same
          obtain ⟨length, source, target⟩ := same
          simp only [premiseGoal, stepGoals, stepDepth, length, source, target]
      | _ => simp [premiseKey] at same
  | rests, avoid, sites, bound, next, .forAll collection parameter body, premise', same => by
      cases premise' with
      | forAll collection' parameter' body' =>
          simp only [premiseKey, Pattern.apply.injEq, List.cons.injEq, Pattern.fvar.injEq, and_true, true_and]
            at same
          obtain ⟨collectionSame, parameterSame, bodySame⟩ := same
          rw [collectionSame, parameterSame]
          have avoidSame : (quantifiedAt rests (bodySites sites collection parameter) bound parameter body').avoid =
              (quantifiedAt rests (bodySites sites collection parameter) bound parameter body).avoid := by
            simp [Quantified.avoid, quantifiedAt, premiseNamesOf_key bodySame]
          have keySame : (quantifiedAt rests (bodySites sites collection parameter) bound parameter body').key =
              (quantifiedAt rests (bodySites sites collection parameter) bound parameter body).key := by
            simp [Quantified.key, quantifiedAt, bodySame]
          have goalsSame : forAllGoals rests avoid bound next collection
                (quantifiedAt rests (bodySites sites collection parameter) bound parameter body') =
              forAllGoals rests avoid bound next collection
                (quantifiedAt rests (bodySites sites collection parameter) bound parameter body) := by
            unfold forAllGoals
            rw [keySame]
            rfl
          simp only [premiseGoal]
          rw [avoidSame, goalsSame, premiseGoal_key body bodySame]
          rfl
      | _ => simp [premiseKey] at same

/-- **Quantified premises with the same key have the same clauses.** -/
theorem Quantified.clauses_of_key {q q' : Quantified} (rests : q'.rests = q.rests) (sites : q'.sites = q.sites)
    (context : q'.context = q.context) (parameter : q'.parameter = q.parameter)
    (body : premiseKey q'.body = premiseKey q.body) :
    q'.key = q.key ∧ q'.avoid = q.avoid ∧
      premiseGoal q'.rests q'.avoid q'.sites (q'.parameter :: q'.context) 1 q'.body =
        premiseGoal q.rests q.avoid q.sites (q.parameter :: q.context) 1 q.body := by
  obtain ⟨rests', sites', context', parameter', body'⟩ := q'
  obtain ⟨rests₀, sites₀, context₀, parameter₀, body₀⟩ := q
  simp only at rests sites context parameter body
  subst rests sites context parameter
  have avoidSame : (Quantified.mk rests' sites' context' parameter' body').avoid =
      (Quantified.mk rests' sites' context' parameter' body₀).avoid := by
    simp [Quantified.avoid, premiseNamesOf_key body]
  refine ⟨by simp [Quantified.key, body], avoidSame, ?_⟩
  rw [avoidSame]
  exact premiseGoal_key body₀ body

theorem derivesAt_unfold {R : Relations} {program : List Clause} {depth relation : ℕ} {x y : Expr}
    (derived : DerivesAt R program depth relation x y) :
    ∃ c ∈ program, c.relation = relation ∧ ∃ θ : ℕ → Expr, inst θ c.input = x ∧ inst θ c.output = y ∧
      ∀ g ∈ c.body, goalHolds R (DerivesAt R program depth) θ g := by
  cases depth with
  | zero => exact derived.elim
  | succ depth =>
      obtain ⟨c, member, relationIs, θ, input, output, goals⟩ := derived
      exact ⟨c, member, relationIs, θ, input, output, fun g inside => DemandTransformation.goalHolds_mono
        (fun _ _ _ held => DemandTransformation.DerivesAt.mono (Nat.le_succ _) held) (goals g inside)⟩

/-- **A relation of derivations that unfolds at quantified premises**: each of its facts of the relation of quantified
premises is an instance of a clause of the program whose goals hold in it. -/
def Unfolds (R : Relations) (program : List Clause) (D : ℕ → Expr → Expr → Prop) : Prop :=
  ∀ x y, D forAllRelation x y → ∃ c ∈ program, c.relation = forAllRelation ∧ ∃ θ : ℕ → Expr,
    inst θ c.input = x ∧ inst θ c.output = y ∧ ∀ g ∈ c.body, goalHolds R D θ g

theorem derivesAt_unfolds {R : Relations} {program : List Clause} (depth : ℕ) :
    Unfolds R program (DerivesAt R program depth) := fun _ _ derived => derivesAt_unfold derived

/-- **The clauses of quantified premises** in a program: every clause of the relation of quantified premises is a
clause of some quantified premise. -/
structure ForAllClauses (program : List Clause) : Prop where
  onlyForAlls : ∀ c ∈ program, c.relation = forAllRelation → ∃ (q : Quantified) (cs : List Clause),
    q.clauses = some cs ∧ c ∈ cs

/-- The names a triple mentions; its fresh lists avoid them. -/
def tripleNames (left right : Pattern) (premises : List Premise) : List String :=
  names left ++ names right ++ premiseNames premises

/-- The names of a triple's right side that nothing binds: read as themselves. -/
def rightUnbound (left right : Pattern) (premises : List Premise) : List String :=
  unboundIn (boundAfter (names left) premises) (names right)

/-- **The clause of a triple**: the left side is matched, the premises are goals, and the right side is
instantiated by the capture convention at depth zero, from the binding sites of the left side and the premises, a name
nothing binds read as itself. -/
def tripleClause (relation : ℕ) (left right : Pattern) (premises : List Premise) : Option Clause :=
  (matchRow (vectorRests left) (tripleNames left right premises) 0 left).bind fun matched =>
    (premiseGoals (vectorRests left) (tripleNames left right premises) (captureSitesOf left premises)
        (names left) matched.2.2 premises).bind fun body =>
      (buildRow (vectorRests left) (tripleNames left right premises) (captureSitesOf left premises) 0 body.2
          right).map fun built =>
        { relation, input := matched.1, output := literalize (rightUnbound left right premises) built.1,
          body := matched.2.1 ++ body.1 ++ built.2.1.map (literalGoal (rightUnbound left right premises)) }

theorem tripleClause_relation {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (lowered : tripleClause relation left right premises = some c) : c.relation = relation := by
  simp only [tripleClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowered
  rfl

/-- **The names a converse chooses**: the names of the matched side that the built side does not hold. -/
def freeNames (left right : Pattern) : List String := (names left).filter (· ∉ names right)

/-- The goal choosing a name over the supply: a list of data for a vector rest of the matched side, a datum
otherwise. -/
def freeGoal (left : Pattern) (name : String) : Goal :=
  if name ∈ vectorRests left then .ask DataClauses.datumListRelation DataClauses.unitTerm (.var (labelCode name))
  else .ask DataClauses.datumRelation DataClauses.unitTerm (.var (labelCode name))

/-- The goals choosing the names a converse chooses. -/
def freeGoals (left right : Pattern) : List Goal := (freeNames left right).map (freeGoal left)

/-- **The converse clause of a triple**: the right side instantiated by the capture convention, a name nothing binds
read as itself, is the input, read back by the converses of its instantiation's goals; the names of the left side the right side
does not hold are chosen over the supply; the premises are goals; and the left side is the output, read back from its
matching goals. The clause relates an instance of the right side to the terms that the left side matches. -/
def converseClause (relation : ℕ) (left right : Pattern) (premises : List Premise) : Option Clause :=
  (buildRow (vectorRests left) (tripleNames left right premises) (captureSitesOf left premises) 0 0 right).bind
    fun built => (Instantiation.buildConverses built.2.1).bind fun converses =>
      (premiseGoals (vectorRests left) (tripleNames left right premises) (captureSitesOf left premises)
          (names left) built.2.2 premises).bind fun body =>
        (matchRow (vectorRests left) (tripleNames left right premises) body.2 left).map fun other =>
          { relation, input := literalize (rightUnbound left right premises) built.1, output := other.1,
            body := converses.map (literalGoal (rightUnbound left right premises)) ++ freeGoals left right ++
              body.1 ++ invertGoals other.2.1 }

theorem converseClause_relation {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (lowered : converseClause relation left right premises = some c) : c.relation = relation := by
  simp only [converseClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := lowered
  rfl

/-! ## Witnesses -/

theorem holds_captured {rests : List String} {θ : ℕ → Expr} {witness : Bindings} {name : String}
    (holds : OrderedRows.Holds rests θ witness name) : Captured rests θ name := by
  unfold OrderedRows.Holds at holds
  unfold Captured
  split at holds
  · rename_i inRests
    rw [ite_eq_left inRests]
    obtain ⟨tail, _, listed⟩ := holds
    exact ⟨tail, listed⟩
  · rename_i outside
    rw [ite_eq_right outside]
    exact ⟨_, holds⟩

theorem holds_settled {rests : List String} {θ : ℕ → Expr} {witness : Bindings} {name : String}
    (holds : OrderedRows.Holds rests θ witness name) (inRests : name ∈ rests) :
    ∃ tail, witness.find? (·.1 == name) = some (name, .collection .vec tail none) := by
  unfold OrderedRows.Holds at holds
  rw [ite_eq_left inRests] at holds
  obtain ⟨tail, value, -⟩ := holds
  refine ⟨tail, ?_⟩
  cases found : witness.find? (·.1 == name) with
  | none => simp [lookupOrFvar, applyBindings, found] at value
  | some entry =>
      have keyed := OrderedMatching.find_named found
      rw [keyed] at found ⊢
      simp only [lookupOrFvar, applyBindings, found] at value
      rw [value]

/-- The instantiation that a witness determines, with the rests as lists. -/
noncomputable def valuesOf (rests : List String) (witness : Bindings) : ℕ → Expr :=
  Function.extend labelCode (valueRow rests witness) (fun _ => .sym 0)

theorem holds_valuesOf {rests : List String} {witness : Bindings} (settled : Settled witness rests) (name : String) :
    OrderedRows.Holds rests (valuesOf rests witness) witness name := by
  have valued : valuesOf rests witness (labelCode name) = valueRow rests witness name :=
    labelCode_injective.extend_apply _ _ name
  unfold OrderedRows.Holds
  split
  · rename_i inRests
    obtain ⟨tail, found⟩ := settled name inRests
    have value : lookupOrFvar witness name = .collection .vec tail none := by
      simp [lookupOrFvar, applyBindings, found]
    exact ⟨tail, value, by rw [valued, valueRow, ite_eq_left inRests, value]⟩
  · rename_i outside
    rw [valued, valueRow, ite_eq_right outside]

theorem Flows.bound_last {settled : List String} {bags : List (String × CollType)} :
    ∀ {bound : List String} {premises : List Premise} {last : List String},
      Flows settled bags bound premises last → ∀ name ∈ bound, name ∈ last
  | _, _, _, .nil, _, inside => inside
  | _, _, _, .query _ flows, name, inside => Flows.bound_last flows name (List.mem_append_left _ inside)
  | _, _, _, .step _ _ _ _ flows, name, inside => Flows.bound_last flows name (List.mem_append_left _ inside)
  | _, _, _, .fresh _ _ flows, name, inside => Flows.bound_last flows name inside
  | _, _, _, .forAll _ flows, name, inside => Flows.bound_last flows name inside

theorem encodeList_ne_fvar (items : List Pattern) (name : String) : encodeList items ≠ encode (.fvar name) := by
  cases items with
  | nil => simp [encodeList, encode]
  | cons item items =>
      simp only [encodeList, encode, ne_eq, Expr.app.injEq, not_and]
      intro same
      cases item <;> simp [encode] at same

/-- The value a witness gives a name, read off the instantiation, when the instantiation gives it a name. -/
theorem lookup_of_name_row {rests : List String} {θ : ℕ → Expr} {witness : Bindings} {name other : String}
    (holds : OrderedRows.Holds rests θ witness name) (row : θ (labelCode name) = encode (.fvar other)) :
    lookupOrFvar witness name = .fvar other := by
  unfold OrderedRows.Holds at holds
  split at holds
  · obtain ⟨tail, -, listed⟩ := holds
    exact absurd (listed.symm.trans row) (encodeList_ne_fvar tail other)
  · exact encode_injective (holds.symm.trans row)

/-- What a name holds is the same under bindings that agree on it. -/
theorem holds_of_agree {rests : List String} {θ : ℕ → Expr} {first second : Bindings} {name : String}
    (holds : Holds rests θ first name) (same : lookupOrFvar second name = lookupOrFvar first name) :
    Holds rests θ second name := by
  unfold OrderedRows.Holds at holds ⊢
  split at holds
  · rename_i inRests
    rw [ite_eq_left inRests]
    obtain ⟨tail, value, listed⟩ := holds
    exact ⟨tail, same.trans value, listed⟩
  · rename_i outside
    rw [ite_eq_right outside, same]
    exact holds

/-- What a name holds carries over to another instantiation and other bindings that give it the same value. -/
theorem holds_transfer {rests rests' : List String} {θ θ' : ℕ → Expr} {first second : Bindings} {name : String}
    (holds : Holds rests θ first name) (row : θ' (labelCode name) = θ (labelCode name))
    (same : lookupOrFvar second name = lookupOrFvar first name) (member : name ∈ rests' ↔ name ∈ rests) :
    Holds rests' θ' second name := by
  unfold OrderedRows.Holds at holds ⊢
  by_cases inRests : name ∈ rests
  · rw [ite_eq_left inRests] at holds
    rw [ite_eq_left (member.mpr inRests)]
    obtain ⟨tail, value, listed⟩ := holds
    exact ⟨tail, same.trans value, row.trans listed⟩
  · rw [ite_eq_right inRests] at holds
    rw [ite_eq_right fun inside => inRests (member.mp inside), row, holds, same]

/-- **Names read at the names bound so far**: at the instantiation that reads the names not bound yet as themselves,
each name a premise mentions holds at the bindings restricted to the bound names. -/
theorem holds_reading {rests : List String} {θ : ℕ → Expr} {witness reading : Bindings} {bound mentioned : List String}
    (restsBound : ∀ name ∈ rests, name ∈ bound) (boundHolds : ∀ name ∈ bound, OrderedRows.Holds rests θ witness name)
    (reads : ∀ name, lookupOrFvar reading name = if name ∈ bound then lookupOrFvar witness name else .fvar name)
    {name : String} (inside : name ∈ mentioned) :
    OrderedRows.Holds rests (literalValues θ (unboundIn bound mentioned)) reading name := by
  by_cases inBound : name ∈ bound
  · refine holds_transfer (boundHolds name inBound) (literalValues_of_not_mem fun other member same => ?_)
      (by rw [reads, ite_eq_left inBound]) Iff.rfl
    rw [labelCode_injective same] at member
    exact (mem_unboundIn.mp member).2 inBound
  · have notRest : name ∉ rests := fun inRests => inBound (restsBound name inRests)
    unfold OrderedRows.Holds
    rw [ite_eq_right notRest, literalValues_of_mem (mem_unboundIn.mpr ⟨inside, inBound⟩), reads, ite_eq_right inBound]

theorem holds_restrict {rests : List String} {θ : ℕ → Expr} {witness : Bindings} {bound mentioned : List String}
    (restsBound : ∀ name ∈ rests, name ∈ bound) (boundHolds : ∀ name ∈ bound, OrderedRows.Holds rests θ witness name)
    {name : String} (inside : name ∈ mentioned) :
    OrderedRows.Holds rests (literalValues θ (unboundIn bound mentioned)) (restrict witness bound) name :=
  holds_reading restsBound boundHolds (StepPremises.lookupOrFvar_restrict witness bound) inside

/-- **A literal reading changes nothing** where the names are already read as themselves. -/
theorem literalValues_eq {θ : ℕ → Expr} {unbound : List String}
    (literal : ∀ name ∈ unbound, θ (labelCode name) = encode (.fvar name)) : literalValues θ unbound = θ := by
  funext x
  simp only [literalValues]
  split
  · rename_i name found
    have isName := List.find?_some found
    simp only [beq_iff_eq] at isName
    subst isName
    exact (literal name (List.mem_of_find?_eq_some found)).symm
  · rfl

/-- **What a match found, before bindings that read its names as it found them**, reads as those bindings. -/
theorem lookupOrFvar_append_valued {found witness : Bindings} (valued : BindingsValued found (lookupOrFvar witness))
    (name : String) : lookupOrFvar (found ++ witness) name = lookupOrFvar witness name := by
  cases inFound : found.find? (·.1 == name) with
  | none => simp [lookupOrFvar, applyBindings, List.find?_append, inFound]
  | some entry =>
      rw [OrderedMatching.find_named inFound] at inFound
      rw [← valued name entry.2 (List.mem_of_find?_eq_some inFound)]
      simp [lookupOrFvar, applyBindings, List.find?_append, inFound]

/-- **What a name holds determines its value.** -/
theorem holds_lookup_unique {rests : List String} {θ : ℕ → Expr} {first second : Bindings} {name : String}
    (one : Holds rests θ first name) (two : Holds rests θ second name) :
    lookupOrFvar first name = lookupOrFvar second name := by
  unfold OrderedRows.Holds at one two
  by_cases inRests : name ∈ rests
  · rw [ite_eq_left inRests] at one two
    obtain ⟨tail, value, listed⟩ := one
    obtain ⟨tail', value', listed'⟩ := two
    rw [value, value', encodeList_inj _ _ (listed.symm.trans listed')]
  · rw [ite_eq_right inRests] at one two
    exact encode_injective (one.symm.trans two)

/-- **A value determines the row a name holds.** -/
theorem holds_row_unique {rests rests' : List String} {θ θ' : ℕ → Expr} {first second : Bindings} {name : String}
    (one : Holds rests θ first name) (two : Holds rests' θ' second name) (member : name ∈ rests' ↔ name ∈ rests)
    (same : lookupOrFvar second name = lookupOrFvar first name) : θ' (labelCode name) = θ (labelCode name) := by
  unfold OrderedRows.Holds at one two
  by_cases inRests : name ∈ rests
  · rw [ite_eq_left inRests] at one
    rw [ite_eq_left (member.mpr inRests)] at two
    obtain ⟨tail, value, listed⟩ := one
    obtain ⟨tail', value', listed'⟩ := two
    rw [same, value] at value'
    simp only [Pattern.collection.injEq, true_and, and_true] at value'
    rw [listed, listed', value']
  · rw [ite_eq_right inRests] at one
    rw [ite_eq_right fun inside => inRests (member.mp inside)] at two
    rw [one, two, same]

/-! ## The goals of premises -/

section Scope

variable {rests avoid : List String} {sites : Pattern}

theorem stepGoals_scope {bound : List String} {next next' : ℕ} {premise : Premise} {source target : Pattern}
    {goals : List Goal} (lowered : stepGoals rests avoid sites bound next premise source target = some (goals, next')) :
    next ≤ next' ∧ ∀ u ∈ goals.flatMap goalUnknowns, InScope avoid (names source ++ names target) next next' u := by
  simp only [stepGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
  obtain ⟨⟨sourceRow, sourceGoals, middle⟩, sourceLowered, ⟨targetRow, targetGoals, last⟩, targetLowered, rfl,
    rfl⟩ := lowered
  obtain ⟨sourceOrdered, sourceScope⟩ := buildRow_scope source sourceLowered
  obtain ⟨targetOrdered, targetScope⟩ := matchRow_scope target targetLowered
  have sourceSide : ∀ v, InScope avoid (names source) next middle v →
      InScope avoid (names source ++ names target) next last v := fun v within =>
    within.widen (fun _ inside => List.mem_append_left _ inside) le_rfl targetOrdered
  have targetSide : ∀ v, InScope avoid (names target) middle last v →
      InScope avoid (names source ++ names target) next last v := fun v within =>
    within.widen (fun _ inside => List.mem_append_right _ inside) sourceOrdered le_rfl
  refine ⟨le_trans sourceOrdered targetOrdered, fun u inside => ?_⟩
  simp only [List.flatMap_append, List.flatMap_cons, goalUnknowns, List.mem_append] at inside
  rcases inside with inSourceGoals | (inSourceRow | inTargetRow) | inTargetGoals
  · obtain ⟨g', gIn, inG⟩ := List.mem_flatMap.mp inSourceGoals
    obtain ⟨g, member, rfl⟩ := List.mem_map.mp gIn
    exact sourceSide u (sourceScope u
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, member, (goalUnknowns_literal g inG).1⟩)))
  · exact sourceSide u (sourceScope u (List.mem_append_left _ (mem_unknowns_literalize inSourceRow)))
  · exact targetSide u (targetScope u (List.mem_append_left _ inTargetRow))
  · exact targetSide u (targetScope u (List.mem_append_right _ inTargetGoals))

theorem mem_nextBound {bound : List String} {premise : Premise} {name : String}
    (inside : name ∈ nextBound bound premise) : name ∈ bound ∨ name ∈ premiseNamesOf premise := by
  cases premise <;> simp_all [nextBound, premiseNamesOf] <;> tauto

theorem premiseNames_later {bound : List String} {premise : Premise} {premises : List Premise} {name : String}
    (inside : name ∈ premiseNames premises ++ nextBound bound premise) :
    name ∈ premiseNames (premise :: premises) ++ bound := by
  simp only [premiseNames, List.flatMap_cons, List.mem_append] at inside ⊢
  rcases inside with inLater | inNext
  · exact .inl (.inr inLater)
  · rcases mem_nextBound inNext with inBound | inHere
    · exact .inr inBound
    · exact .inl (.inl inHere)

theorem premiseGoal_scope {bound : List String} {next next' : ℕ} {premise : Premise} {goals : List Goal}
    (lowered : premiseGoal rests avoid sites bound next premise = some (goals, next')) :
    next ≤ next' ∧ ∀ u ∈ goals.flatMap goalUnknowns, InScope avoid (premiseNamesOf premise ++ bound) next next' u := by
  suffices plain : next ≤ next' ∧ ∀ u ∈ goals.flatMap goalUnknowns,
      InScope avoid (premiseNamesOf premise ++ bound) next next' u from plain
  cases premise with
  | relationQuery relation arguments =>
      simp only [premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
      obtain ⟨⟨request, requestGoals, middle⟩, requestLowered, ⟨rowTerm, pickGoals, last⟩, rowLowered, rfl, rfl⟩ :=
        lowered
      obtain ⟨requestOrdered, requestScope⟩ := requestRows_scope arguments requestLowered
      obtain ⟨rowOrdered, rowScope⟩ := matchRows_scope arguments rowLowered
      have named : ∀ name ∈ namesList arguments,
          name ∈ premiseNamesOf (.relationQuery relation arguments) ++ bound :=
        fun name member => List.mem_append_left _ (by simpa [premiseNamesOf] using member)
      have requestSide : ∀ v, v ∈ unknowns request ++ requestGoals.flatMap goalUnknowns →
          InScope avoid (premiseNamesOf (.relationQuery relation arguments) ++ bound) next last v := by
        intro v inside
        rcases requestScope v inside with inClose | within
        · simp at inClose
        · exact within.widen named le_rfl rowOrdered
      have rowSide : ∀ v, v ∈ unknowns rowTerm ++ pickGoals.flatMap goalUnknowns →
          InScope avoid (premiseNamesOf (.relationQuery relation arguments) ++ bound) next last v := by
        intro v inside
        rcases rowScope v inside with inClose | within
        · simp at inClose
        · exact within.widen named requestOrdered le_rfl
      refine ⟨le_trans requestOrdered rowOrdered, fun u inside => ?_⟩
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, goalUnknowns,
        List.mem_append] at inside
      rcases inside with inRequestGoals | (inRequest | inRow) | inPicks
      · obtain ⟨g', gIn, inG⟩ := List.mem_flatMap.mp inRequestGoals
        obtain ⟨g, member, rfl⟩ := List.mem_map.mp gIn
        exact requestSide u
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, member, (goalUnknowns_literal g inG).1⟩))
      · exact requestSide u (List.mem_append_left _ (mem_unknowns_literalize inRequest))
      · exact rowSide u (List.mem_append_left _ inRow)
      · exact rowSide u (List.mem_append_right _ inPicks)
  | freshness condition =>
      simp only [premiseGoal, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
      obtain ⟨⟨termRow, termGoals, last⟩, termLowered, rfl, rfl⟩ := lowered
      obtain ⟨termOrdered, termScope⟩ := requestRow_scope condition.term termLowered
      have named : ∀ name ∈ names condition.term, name ∈ premiseNamesOf (.freshness condition) ++ bound :=
        fun name member => List.mem_append_left _ (by simp [premiseNamesOf, member])
      refine ⟨termOrdered, fun u inside => ?_⟩
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, goalUnknowns,
        RootRewritesOnTheStep.unknowns_symTerm, List.mem_append] at inside
      rcases inside with inTermGoals | inVar | inTerm
      · obtain ⟨g', gIn, inG⟩ := List.mem_flatMap.mp inTermGoals
        obtain ⟨g, member, rfl⟩ := List.mem_map.mp gIn
        exact (termScope u (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨g, member, (goalUnknowns_literal g inG).1⟩))).widen named le_rfl le_rfl
      · have isVar := mem_unknowns_literalize inVar
        simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at isVar
        subst isVar
        exact .inl ⟨condition.varName, by simp [premiseNamesOf], rfl⟩
      · exact (termScope u (List.mem_append_left _ (mem_unknowns_literalize inTerm))).widen named le_rfl le_rfl
  | congruence source target =>
      obtain ⟨ordered, scope⟩ := stepGoals_scope lowered
      exact ⟨ordered, fun u inside => (scope u inside).widen (fun _ member => List.mem_append_left _ member)
        le_rfl le_rfl⟩
  | scopedStep step =>
      obtain ⟨ordered, scope⟩ := stepGoals_scope lowered
      exact ⟨ordered, fun u inside => (scope u inside).widen (fun _ member => List.mem_append_left _ member)
        le_rfl le_rfl⟩
  | forAll collection parameter body =>
      simp only [premiseGoal, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
      obtain ⟨_, -, rfl, rfl⟩ := lowered
      refine ⟨by omega, fun u inside => ?_⟩
      unfold forAllGoals at inside
      split at inside
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, goalUnknowns, triple,
          RootRewritesOnTheStep.unknowns_appTerm, Quantified.key, Instantiation.unknowns_toTerm,
          DemandTransformation.unknowns_unknown, unknowns_contextRow, RootRewritesOnTheStep.unknowns_symTerm,
          List.nil_append, List.mem_append, List.mem_singleton, List.mem_map] at inside
        rcases inside with rfl | ⟨name, nameInside, rfl⟩
        · exact .inl ⟨collection, by simp [premiseNamesOf], rfl⟩
        · exact .inl ⟨name, List.mem_append_right _ (List.mem_filter.mp nameInside).1, rfl⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, goalUnknowns, triple,
          RootRewritesOnTheStep.unknowns_appTerm, Quantified.key, Instantiation.unknowns_toTerm,
          DemandTransformation.unknowns_unknown, unknowns_contextRow, RootRewritesOnTheStep.unknowns_symTerm,
          List.nil_append, List.mem_append, List.mem_singleton, List.mem_map] at inside
        rcases inside with (inInput | rfl | rfl) | rfl | ⟨name, nameInside, rfl⟩
        · have isVar := mem_unknowns_literalize inInput
          simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at isVar
          subst isVar
          exact .inl ⟨collection, by simp [premiseNamesOf], rfl⟩
        · exact .inr ⟨next + 1, by omega, by omega, rfl⟩
        · exact .inr ⟨next, le_rfl, by omega, rfl⟩
        · exact .inr ⟨next, le_rfl, by omega, rfl⟩
        · exact .inl ⟨name, List.mem_append_right _ (List.mem_filter.mp nameInside).1, rfl⟩

/-- **The goals of premises mention the premises' names and their own fresh lists.** -/
theorem premiseGoals_scope : ∀ {bound : List String} {premises : List Premise} {next next' : ℕ} {body : List Goal},
    premiseGoals rests avoid sites bound next premises = some (body, next') →
      next ≤ next' ∧ ∀ u ∈ body.flatMap goalUnknowns, InScope avoid (premiseNames premises ++ bound) next next' u
  | _, [], next, next', body, lowered => by
      simp only [premiseGoals, Option.some.injEq, Prod.mk.injEq] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      exact ⟨le_rfl, fun u inside => by simp at inside⟩
  | _, premise :: premises, next, next', body, lowered => by
      simp only [premiseGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨⟨here, middle⟩, hereLowered, ⟨later, last⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨hereOrdered, hereScope⟩ := premiseGoal_scope hereLowered
      obtain ⟨laterOrdered, laterScope⟩ := premiseGoals_scope laterLowered
      refine ⟨le_trans hereOrdered laterOrdered, fun u inside => ?_⟩
      simp only [List.flatMap_append, List.mem_append] at inside
      rcases inside with inHere | inLater
      · exact (hereScope u inHere).widen (fun name member => by
          simp only [premiseNames, List.flatMap_cons, List.mem_append] at member ⊢; tauto) le_rfl laterOrdered
      · exact (laterScope u inLater).widen (fun name member => by
          simp only [premiseNames, List.flatMap_cons, List.mem_append] at member ⊢
          rcases member with inPremises | inNext
          · exact .inl (.inr inPremises)
          · rcases mem_nextBound inNext with inBound | inHere
            · exact .inr inBound
            · exact .inl (.inl inHere)) hereOrdered le_rfl

end Scope

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List Clause}

/-- **Goals that hold at an instance are premises that hold**, under a witness the instance determines. -/
theorem goals_sound (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program) {rests avoid : List String}
    {sites : Pattern} {D : ℕ → Expr → Expr → Prop}
    (lift : ∀ r x y, D r x y → Derives (premiseRelations relEnv language) program r x y)
    (unfold : Unfolds (premiseRelations relEnv language) program D)
    {S : Pattern → Pattern → Prop} (steps : ∀ (u : Pattern) (w : Expr), D stepRelation (encode u) w → ∃ v, w = encode v ∧ S u v)
    {θ : ℕ → Expr} {settled : List String} {bags : List (String × CollType)} :
    ∀ {bound last : List String} {premises : List Premise} {next next' : ℕ} {body : List Goal},
      (∀ name ∈ rests, name ∈ bound) →
      Flows settled bags bound premises last → premiseGoals rests avoid sites bound next premises = some (body, next') →
      (∀ g ∈ body, goalHolds (premiseRelations relEnv language) D θ g) →
      ∀ witness : Bindings, (∀ name ∈ bound, Holds rests θ witness name) →
        ∃ larger : Bindings, (∀ name ∈ last, Holds rests θ larger name) ∧
          Hold relEnv language S sites (fun _ => True) larger bound premises
  | _, _, _, _, _, _, _, .nil, lowered, _, witness, holds => by
      simp only [premiseGoals, Option.some.injEq, Prod.mk.injEq] at lowered
      exact ⟨witness, holds, trivial⟩
  | bound, _, _, next, _, _, restsBound, .query (relation := relation) (arguments := arguments) _ flows,
      lowered, goals, witness, holds => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨request, requestGoals, middle⟩, requestLowered, ⟨rowTerm, pickGoals, middle'⟩, rowLowered, rfl⟩,
        ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have requestHold : ∀ g ∈ requestGoals, goalHolds (premiseRelations relEnv language)
          (Derives (premiseRelations relEnv language) program)
          (literalValues θ (unboundIn bound (namesList arguments))) g :=
        fun g inside => DemandTransformation.goalHolds_mono lift ((goalHolds_literal g).mp
          (goals _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, inside, rfl⟩)))))
      obtain ⟨relation', request', row, named, requestIs, valueIs, inRows⟩ | ⟨_, _, never, -⟩ :=
        goals (.query
            { name := labelCode relation
              arguments := [literalize (unboundIn bound (namesList arguments)) request]
              value := rowTerm })
          (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      swap
      · simp at never
      obtain rfl : relation = relation' := labelCode_injective named
      have pickHold : ∀ g ∈ pickGoals, goalHolds (premiseRelations relEnv language)
          (Derives (premiseRelations relEnv language) program) θ g :=
        fun g inside => DemandTransformation.goalHolds_mono lift
          (goals g (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ inside))))
      obtain ⟨heads, tail, rowIs, -, closed, captured, matching⟩ :=
        matchRows_sound collections.sound arguments rowLowered valueIs pickHold
      obtain rfl : tail = [] := by cases tail <;> simp_all [encodeList]
      rw [List.append_nil] at rowIs
      subst rowIs
      obtain ⟨nextWitness, nextHolds⟩ := exists_witness (rests := rests) (θ := θ) (bound ++ namesList arguments)
        fun name inside => (List.mem_append.mp inside).elim (fun inBound => holds_captured (holds name inBound))
          (captured name)
      obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps
        (fun name inside => List.mem_append_left _ (restsBound name inside)) flows laterLowered
        (fun g inside => goals g (List.mem_append_right _ inside)) nextWitness nextHolds
      obtain ⟨found, foundMatched, foundValued, -⟩ := matching larger fun name inside =>
        largerHolds name (Flows.bound_last flows name (List.mem_append_right _ inside))
      have requestAt := requestRows_sound build arguments requestLowered
        (θ := literalValues θ (unboundIn bound (namesList arguments))) (witness := restrict larger bound)
        (fun name inside => holds_restrict restsBound
          (fun other member => largerHolds other (Flows.bound_last flows other (List.mem_append_left _ member)))
          inside)
        (fun pair _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside])
        (fun rest _ _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside]) requestHold (tail := [])
        (by simp [encodeList])
      rw [List.append_nil] at requestAt
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, inst_literalize] at requestIs
      obtain rfl : request' = arguments.map (applyBindings (restrict larger bound)) :=
        encodeList_inj _ _ (requestIs.symm.trans requestAt)
      exact ⟨larger, largerHolds, ⟨row, inRows, found, foundMatched, foundValued⟩, hold⟩
  | bound, _, _, next, _, _, restsBound, .step (premise := premise) (source := source) (target := target) endpoints
      _ _ _ flows, lowered, goals, witness, holds => by
      simp only [premiseGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨⟨here, middle⟩, hereLowered, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [StepPremises.nextBound_step endpoints] at laterLowered
      rw [premiseGoal_step endpoints] at hereLowered
      simp only [stepGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hereLowered
      obtain ⟨⟨sourceRow, sourceGoals, middle'⟩, sourceLowered, ⟨targetRow, targetGoals, middle''⟩, targetLowered, rfl,
        rfl⟩ := hereLowered
      have sourceHold : ∀ g ∈ sourceGoals, goalHolds (premiseRelations relEnv language)
          (Derives (premiseRelations relEnv language) program) (literalValues θ (unboundIn bound (names source))) g :=
        fun g inside => DemandTransformation.goalHolds_mono lift ((goalHolds_literal g).mp
          (goals (literalGoal (unboundIn bound (names source)) g) (by
            simp only [List.mem_append, List.mem_map]
            exact .inl (.inl ⟨g, inside, rfl⟩))))
      obtain ⟨instantiated, moved, sourceIs⟩ := buildRow_sound build source sourceLowered
          (fun name inside => holds_restrict restsBound holds inside) sourceHold
      have asked := goals (.ask stepRelation (literalize (unboundIn bound (names source)) sourceRow) targetRow)
        (by simp)
      simp only [goalHolds, inst_literalize] at asked
      rw [sourceIs] at asked
      obtain ⟨v, targetIs, stepped⟩ := steps _ _ asked
      have targetHold : ∀ g ∈ targetGoals, goalHolds (premiseRelations relEnv language)
          (Derives (premiseRelations relEnv language) program) θ g :=
        fun g inside => DemandTransformation.goalHolds_mono lift (goals g (by simp [inside]))
      obtain ⟨captured, matching⟩ := matchRow_sound collections.sound target targetLowered targetIs targetHold
      obtain ⟨nextWitness, nextHolds⟩ := exists_witness (rests := rests) (θ := θ) (bound ++ names target)
        fun name inside => (List.mem_append.mp inside).elim (fun inBound => holds_captured (holds name inBound))
          (captured name)
      obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps
        (fun name inside => List.mem_append_left _ (restsBound name inside)) flows laterLowered
        (fun g inside => goals g (by simp [inside])) nextWitness nextHolds
      obtain ⟨instantiatedLarger, movedLarger, sourceLarger⟩ := buildRow_sound build source sourceLowered
          (fun name inside => holds_restrict restsBound
          (fun other member => largerHolds other (Flows.bound_last flows other (List.mem_append_left _ member)))
          inside) sourceHold
      have sameInstance : instantiatedLarger = instantiated := encode_injective (sourceLarger.symm.trans sourceIs)
      obtain ⟨found, foundMatched, foundValued, -⟩ := matching larger fun name inside =>
        largerHolds name (Flows.bound_last flows name (List.mem_append_right _ inside))
      refine ⟨larger, largerHolds, (StepPremises.premiseHolds_step endpoints).mpr
        ⟨instantiated, sameInstance ▸ movedLarger, v, stepped, found, foundMatched, foundValued⟩,
        by rw [StepPremises.nextBound_step endpoints]; exact hold⟩
  | bound, _, _, next, _, _, restsBound, .fresh (condition := condition) _ _ flows, lowered, goals, witness,
      holds => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨termRow, termGoals, middle⟩, termLowered, rfl⟩, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have termHold : ∀ g ∈ termGoals, goalHolds (premiseRelations relEnv language)
          (Derives (premiseRelations relEnv language) program)
          (literalValues θ (unboundIn bound (condition.varName :: names condition.term))) g :=
        fun g inside => DemandTransformation.goalHolds_mono lift ((goalHolds_literal g).mp
          (goals _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, inside, rfl⟩)))))
      obtain ⟨_, _, _, _, never, -⟩ | ⟨name, term, argumentsAre, -, fresh⟩ :=
        goals (.query
            { name := 0
              arguments := [literalize (unboundIn bound (condition.varName :: names condition.term))
                  (.var (labelCode condition.varName)),
                literalize (unboundIn bound (condition.varName :: names condition.term)) termRow]
              value := symTerm 0 }) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
      · simp at never
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, inst_literalize,
        DemandTransformation.inst_unknown] at argumentsAre
      obtain ⟨varIs, termIs⟩ := argumentsAre
      obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps restsBound flows
        laterLowered (fun g inside => goals g (List.mem_append_right _ inside)) witness holds
      have boundLarger : ∀ name ∈ bound, Holds rests θ larger name :=
        fun name inside => largerHolds name (Flows.bound_last flows name inside)
      refine ⟨larger, largerHolds, ⟨name, lookup_of_name_row
        (holds_restrict (mentioned := condition.varName :: names condition.term) restsBound boundLarger
          List.mem_cons_self) varIs, ?_⟩, hold⟩
      have termAt := requestRow_sound build condition.term termLowered
        (θ := literalValues θ (unboundIn bound (condition.varName :: names condition.term)))
        (witness := restrict larger bound)
        (fun other inside => holds_restrict restsBound boundLarger (List.mem_cons_of_mem _ inside))
        (fun pair _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside])
        (fun rest _ _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside]) termHold
      rw [termIs] at termAt
      rw [← encode_injective termAt]
      exact fresh
  | bound, _, _, next, _, _, restsBound, .forAll (collection := collection) (parameter := parameter)
      (body := premiseBody) bodyFlows flows, lowered, goals, witness, holds => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨bodyGoals, bodyNext⟩, bodyLowered, rfl⟩, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨q, qIs⟩ : ∃ q, quantifiedAt rests (bodySites sites collection parameter) bound parameter premiseBody = q := ⟨_, rfl⟩
      rw [qIs] at bodyLowered goals
      have qRests : q.rests = rests.filter (· ≠ parameter) := by rw [← qIs]; rfl
      have qSites : q.sites = (bodySites sites collection parameter) := by rw [← qIs]; rfl
      have qContext : q.context = bound.filter (· ≠ parameter) := by rw [← qIs]; rfl
      have qParameter : q.parameter = parameter := by rw [← qIs]; rfl
      have qBody : q.body = premiseBody := by rw [← qIs]; rfl
      have bodyAt : premiseGoal q.rests q.avoid q.sites (q.parameter :: q.context) 1 q.body =
          some (bodyGoals, bodyNext) := by
        rw [qSites, qParameter, qContext, qBody]
        exact bodyLowered
      obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps restsBound flows
        laterLowered
        (fun g inside => goals g (List.mem_append_right _ inside)) witness holds
      have boundHolds : ∀ name ∈ bound, Holds rests θ larger name :=
        fun name inside => largerHolds name (Flows.bound_last flows name inside)
      -- the collection's elements, and the fact that the quantified premise holds of them
      obtain ⟨kind, elements, looked, listDerived⟩ : ∃ kind elements,
          lookupOrFvar (restrict larger bound) collection = .collection kind elements none ∧
          D forAllRelation (.app (.app (inst θ q.key) (encodeList elements)) (inst θ (contextRow q.context)))
            (.sym 0) := by
        by_cases collectionBound : collection ∉ bound
        · have notRest : collection ∉ rests := fun inRests => collectionBound (restsBound collection inRests)
          have listed := goals (.ask unwrapRelation
            (literalize (unboundIn bound [collection]) (.var (labelCode collection)))
            (appTerm (.var (listUnknown avoid (next + 1))) (.var (listUnknown avoid next))))
            (List.mem_append_left _ (by simp [forAllGoals, notRest]))
          simp only [goalHolds, inst_literalize, DemandTransformation.inst_unknown,
            literalValues_of_mem (mem_unboundIn.mpr ⟨List.mem_singleton_self collection, collectionBound⟩)] at listed
          obtain ⟨kind, list, collectionRow, -⟩ := CollectionMatching.unwrap_inv build.onlyUnwraps (lift _ _ _ listed)
          obtain ⟨_, valueIs, -⟩ := PatternRows.encode_closed_inv collectionRow.symm
          cases valueIs
        rw [not_not] at collectionBound
        rw [StepPremises.lookupOrFvar_restrict, ite_eq_left collectionBound]
        have unboundNone : unboundIn bound [collection] = [] := by simp [unboundIn, collectionBound]
        have held := boundHolds collection collectionBound
        unfold OrderedRows.Holds at held
        by_cases inRests : collection ∈ rests
        · rw [ite_eq_left inRests] at held
          obtain ⟨tail, value, listed⟩ := held
          have asked := goals (.ask forAllRelation (triple q.key (.var (labelCode collection)) (contextRow q.context))
            (symTerm 0)) (List.mem_append_left _ (by simp [forAllGoals, inRests]))
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            RootRewritesOnTheStep.inst_symTerm] at asked
          rw [listed] at asked
          exact ⟨.vec, tail, value, asked⟩
        · rw [ite_eq_right inRests] at held
          have listed := goals (.ask unwrapRelation
            (literalize (unboundIn bound [collection]) (.var (labelCode collection)))
            (appTerm (.var (listUnknown avoid (next + 1))) (.var (listUnknown avoid next))))
            (List.mem_append_left _ (by simp [forAllGoals, inRests]))
          have asked := goals (.ask forAllRelation (triple q.key (.var (listUnknown avoid next)) (contextRow q.context))
            (symTerm 0)) (List.mem_append_left _ (by simp [forAllGoals, inRests]))
          rw [unboundNone] at listed
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            RootRewritesOnTheStep.inst_symTerm, inst_literalize, literalValues_nil] at listed asked
          obtain ⟨kind, list, collectionRow, outputIs⟩ :=
            CollectionMatching.unwrap_inv build.onlyUnwraps (lift _ _ _ listed)
          simp only [Expr.app.injEq] at outputIs
          rw [← outputIs.2] at collectionRow
          obtain ⟨elements, valueIs, listIs⟩ := PatternRows.encode_closed_inv (collectionRow.symm.trans held)
          rw [listIs] at asked
          exact ⟨kind, elements, valueIs, asked⟩
      -- each element: the clause for a first element holds of it, and its body's goals are its premise
      have chain : ∀ items : List Pattern,
          D forAllRelation (.app (.app (inst θ q.key) (encodeList items)) (inst θ (contextRow q.context))) (.sym 0) →
          ∀ element ∈ items, ∃ result : Bindings, True ∧
            (∀ name ∈ parameter :: bound,
              lookupOrFvar result name = lookupOrFvar (bindParameter larger parameter element) name) ∧
            StepPremises.PremiseHolds relEnv language S (bodySites sites collection parameter) (fun _ => True) (scopeOf bound parameter)
              result premiseBody := by
        intro items
        induction items with
        | nil => exact fun _ element inside => absurd inside List.not_mem_nil
        | cons head tail ih =>
          intro derived element inside
          obtain ⟨c, member, isForAll, θc, input, -, clauseGoals⟩ := unfold _ _ derived
          obtain ⟨q', cs, clausesAre, inClauses⟩ := forAlls.onlyForAlls c member isForAll
          simp only [Quantified.clauses, Option.map_eq_some_iff] at clausesAre
          obtain ⟨bodyGoals', bodyLowered', rfl⟩ := clausesAre
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inClauses
          rcases inClauses with rfl | rfl
          · simp [Quantified.nilClause, triple, encodeList] at input
          simp only [Quantified.consClause, triple, RootRewritesOnTheStep.inst_appTerm,
            DemandTransformation.inst_unknown, encodeList, Expr.app.injEq] at input
          simp only [Quantified.consClause] at clauseGoals
          obtain ⟨⟨keyIs, headIs, tailIs⟩, contextIs⟩ := input
          obtain ⟨restsSame, sitesSame, contextSame, parameterSame, bodySame⟩ := Quantified.key_same keyIs
          obtain ⟨-, -, goalsSame⟩ :=
            Quantified.clauses_of_key restsSame sitesSame contextSame parameterSame bodySame
          have sameGoals : bodyGoals' = (bodyGoals, bodyNext) :=
            Option.some.inj (bodyLowered'.symm.trans (goalsSame.trans bodyAt))
          subst sameGoals
          rcases List.mem_cons.mp inside with same | later
          · rw [same]
            rw [parameterSame, qParameter] at headIs
            rw [contextSame] at contextIs
            have contextAgree := inst_contextRow_agree contextIs
            have bodyWitness : ∀ name ∈ scopeOf bound parameter,
                Holds q.rests θc (bindParameter larger parameter head) name := by
              intro name inScope
              by_cases named : name = parameter
              · rw [named]
                unfold OrderedRows.Holds
                rw [ite_eq_right (show parameter ∉ q.rests by rw [qRests]; simp), StepPremises.lookupOrFvar_bindParameter,
                  ite_eq_left rfl]
                exact headIs
              · have inBound : name ∈ bound := (mem_scopeOf.mp inScope).resolve_left named
                exact holds_transfer (boundHolds name inBound)
                  (contextAgree name (by rw [qContext]; simp [inBound, named]))
                  (by rw [StepPremises.lookupOrFvar_bindParameter, ite_eq_right named])
                  (by rw [qRests]; simp [named])
            have bodyRests : ∀ name ∈ q.rests, name ∈ scopeOf bound parameter := fun name inside => by
              rw [qRests] at inside
              exact mem_scopeOf.mpr (.inr (restsBound name (List.mem_filter.mp inside).1))
            obtain ⟨result, resultHolds, resultHold⟩ := goals_sound collections build forAlls lift unfold steps
              bodyRests bodyFlows
              (premiseGoals_single bodyLowered) (fun g inBody => clauseGoals g (List.mem_append_left _ inBody))
              (bindParameter larger parameter head) bodyWitness
            refine ⟨result, trivial, fun name named => ?_, resultHold.1⟩
            have inScope : name ∈ scopeOf bound parameter := mem_scopeOf.mpr (List.mem_cons.mp named)
            exact holds_lookup_unique (resultHolds name (Flows.bound_last bodyFlows name inScope))
              (bodyWitness name inScope)
          · have tailAsked := clauseGoals (.ask forAllRelation (triple q'.key (.var (listUnknown q'.avoid 0))
              (contextRow q'.context)) (symTerm 0)) (List.mem_append_right _ List.mem_cons_self)
            simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
              RootRewritesOnTheStep.inst_symTerm] at tailAsked
            rw [keyIs, tailIs, contextIs] at tailAsked
            exact ih tailAsked element later
      exact ⟨larger, largerHolds, ⟨kind, elements, looked, chain elements listDerived⟩, hold⟩

/-- **Restoring the names read as themselves**: an instantiation that agrees with the literal reading outside some
fresh unknowns is the literal reading of one that agrees with the original outside them. -/
theorem literal_reconcile {avoid unbound : List String} {next next' : ℕ} {θ θ₀ : ℕ → Expr}
    (named : ∀ name ∈ unbound, name ∈ avoid) (agree : AgreeOutside avoid next next' (literalValues θ unbound) θ₀) :
    ∃ θ', AgreeOutside avoid next next' θ θ' ∧ literalValues θ' unbound = θ₀ := by
  refine ⟨fun x => match unbound.find? (fun name => labelCode name == x) with
    | some _ => θ x
    | none => θ₀ x, fun u untouched => ?_, funext fun x => ?_⟩
  · simp only
    split
    · rfl
    · rename_i absent
      rw [agree u untouched]
      simp only [literalValues, absent]
  · simp only [literalValues]
    split
    · rename_i name found
      have isName := List.find?_some found
      simp only [beq_iff_eq] at isName
      subst isName
      have same := agree (labelCode name) (untouched_name (named name (List.mem_of_find?_eq_some found)) _ _)
      rw [same, literalValues_of_mem (List.mem_of_find?_eq_some found)]
    · rfl

/-- **Premises that hold are goals that hold**, at an instantiation that a witness determines on the names and that
gives the premises' fresh lists their values. -/
theorem goals_complete (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program) (dataRows : DataRows relEnv language) {S : Pattern → Pattern → Prop}
    (steps : ∀ u v, isData u = true → S u v →
      Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v))
    (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    {rests avoid : List String} {sites : Pattern} {witness : Bindings} (dataOn : DataOn witness)
    {settled : List String} {bags : List (String × CollType)} (settledOn : Settled witness settled)
    (bagsOn : BagSettled witness bags) :
    ∀ {bound last : List String} {premises : List Premise} {next next' : ℕ} {body : List Goal},
      Flows settled bags bound premises last → premiseGoals rests avoid sites bound next premises = some (body, next') →
      (∀ name ∈ settled, name ∈ bound) → (∀ pair ∈ bags, pair.1 ∈ bound) → (∀ name ∈ rests, name ∈ bound) →
      QuantifiedPresent program (premisesQuantified rests sites bound premises) →
      (∀ name ∈ premiseNames premises ++ bound, name ∈ avoid) → OpenRows relEnv language bound premises →
      Hold relEnv language S sites DataOn witness bound premises →
      ∀ {θ : ℕ → Expr}, (∀ name ∈ avoid, Holds rests θ witness name) →
      ∃ θ', AgreeOutside avoid next next' θ θ' ∧
        ∀ g ∈ body, goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program)
          θ' g
  | _, _, _, _, _, _, .nil, lowered, _, _, _, _, _, _, _, θ, _ => by
      simp only [premiseGoals, Option.some.injEq, Prod.mk.injEq] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      exact ⟨θ, AgreeOutside.refl θ, fun _ inside => absurd inside List.not_mem_nil⟩
  | bound, _, _, next, _, _, .query (relation := relation) (arguments := arguments) canonical flows,
      lowered, settledBound, bagsBound, restsBound, present, named, rows, hold, θ, agree => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨request, requestGoals, middle⟩, requestLowered, ⟨rowTerm, pickGoals, middle'⟩, rowLowered, rfl⟩,
        ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have argumentsNamed : ∀ name ∈ namesList arguments, name ∈ avoid :=
        fun name inside => named name (by simp [premiseNames, premiseNamesOf, inside])
      have unboundNamed : ∀ name ∈ unboundIn bound (namesList arguments), name ∈ avoid :=
        fun name inside => argumentsNamed name (mem_unboundIn.mp inside).1
      have boundHolds : ∀ name ∈ bound, Holds rests θ witness name :=
        fun name inside => agree name (named name (List.mem_append_right _ inside))
      obtain ⟨row, inRows, found, foundMatched, foundValued⟩ := hold.1
      -- every rest of the arguments is matched again against the row, so it is a closed collection of its kind
      have restsClosed : BagSettled witness (kindedRestsList arguments) :=
        StepPremises.bagSettled_of_valued (bagSettled_kindedRestsList.mpr
          ⟨(MatchesAndInstances.matchList_binds arguments foundMatched).2.1,
            (MatchesAndInstances.matchList_binds arguments foundMatched).2.2⟩) foundValued
      have vectorsClosed := (bagSettled_kindedRestsList.mp restsClosed).1
      have bagsClosed := (bagSettled_kindedRestsList.mp restsClosed).2
      have rowData : isDataList row = true := by
        by_cases closed : (kindedRestsList arguments).all (fun pair => bound.contains pair.1) = true
        · have inBound : ∀ pair ∈ kindedRestsList arguments, pair.1 ∈ bound :=
            fun pair inside => by simpa using List.all_eq_true.mp closed pair inside
          exact dataRows relation _ row inRows (MatchesAndInstances.instanceList_data
            (StepPremises.dataOn_restrict dataOn bound) arguments canonical
            (StepPremises.settled_restrict vectorsClosed fun rest inside =>
              inBound (rest, .vec) (List.mem_append_left _ (List.mem_map_of_mem inside)))
            (StepPremises.bagSettled_restrict bagsClosed fun pair inside =>
              inBound pair (List.mem_append_right _ inside)))
        · refine rows.here closed (restrict witness bound) (StepPremises.dataOn_restrict dataOn bound)
            (fun x v inside => by
              simp only [restrict, List.mem_filter, decide_eq_true_eq] at inside
              exact inside.2) row inRows found foundMatched fun name inBound value inside => ?_
          rw [foundValued name value inside, StepPremises.lookupOrFvar_restrict, ite_eq_left inBound]
      -- the request, at the names bound before
      obtain ⟨θ₀, agree₀, requestIs, requestHold⟩ := requestRows_complete
        (θ := literalValues θ (unboundIn bound (namesList arguments))) build arguments requestLowered argumentsNamed
        (witness := restrict witness bound)
        (fun pair inside inBound => by
          obtain ⟨tail, foundPair⟩ := bagsClosed pair inside
          exact ⟨tail, by rw [StepPremises.find?_restrict, ite_eq_left inBound]; exact foundPair⟩)
        (fun pair _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside])
        (fun rest inside _ inBound => by
          obtain ⟨tail, foundPair⟩ := vectorsClosed rest inside
          exact ⟨tail, by rw [StepPremises.find?_restrict, ite_eq_left inBound]; exact foundPair⟩)
        (fun rest _ _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside])
        (fun name inside => holds_restrict restsBound boundHolds inside) (tail := []) (by simp [encodeList])
        (fun u inside => by simp at inside)
      obtain ⟨θ₁, agree₁, literalIs⟩ := literal_reconcile unboundNamed agree₀
      -- the row, matched at bindings that hold what the match found and read as the witness does
      obtain ⟨θ₂, agree₂, rowIs, pickHold⟩ := matchRows_complete collections.included arguments rowLowered
        argumentsNamed foundMatched rowData (witness := found ++ witness)
        (fun name value inside => by rw [List.find?_append, inside]; rfl) (θ := θ₁)
        (fun name inside => holds_of_agree
          (holds_congr (agree₁ _ (untouched_name (argumentsNamed name inside) _ _))
            (agree name (argumentsNamed name inside)))
          (lookupOrFvar_append_valued foundValued name)) (tail := []) (by simp [encodeList])
        (fun u inside => by simp at inside)
      have agreeLater : ∀ name ∈ avoid, Holds rests θ₂ witness name := fun name inside =>
        holds_congr ((agree₂ _ (untouched_name inside _ _)).trans (agree₁ _ (untouched_name inside _ _)))
          (agree name inside)
      obtain ⟨θ₃, agree₃, laterHold⟩ := goals_complete collections build forAlls dataRows steps keeps dataOn settledOn
        (fun pair inside => (List.mem_append.mp inside).elim (bagsOn pair) (restsClosed pair)) flows laterLowered
        (fun name inside => List.mem_append_left _ (settledBound name inside))
        (fun pair inside => (List.mem_append.mp inside).elim (fun inBags => List.mem_append_left _
          (bagsBound pair inBags)) fun inArguments => List.mem_append_right _ (kindedRestsList_names inArguments))
        (fun name inside => List.mem_append_left _ (restsBound name inside))
        (fun q inside => present q (List.mem_append_right _ inside))
        (fun name inside => named name (premiseNames_later inside)) rows.tail hold.2 agreeLater
      obtain ⟨requestOrdered, requestScope⟩ := requestRows_scope arguments requestLowered
      obtain ⟨rowOrdered, rowScope⟩ := matchRows_scope arguments rowLowered
      obtain ⟨laterOrdered, -⟩ := premiseGoals_scope laterLowered
      have requestStays : ∀ u ∈ unknowns request ++ requestGoals.flatMap goalUnknowns,
          literalValues θ₃ (unboundIn bound (namesList arguments)) u = θ₀ u := by
        intro u inside
        rw [← literalIs]
        simp only [literalValues]
        split
        · rfl
        · rcases requestScope u inside with inClose | within
          · simp at inClose
          · exact (agree₃ u (within.untouched argumentsNamed (.inl rowOrdered))).trans
              (agree₂ u (within.untouched argumentsNamed (.inl le_rfl)))
      have rowStays : ∀ u ∈ unknowns rowTerm ++ pickGoals.flatMap goalUnknowns, θ₃ u = θ₂ u := by
        intro u inside
        rcases rowScope u inside with inClose | within
        · simp at inClose
        · exact agree₃ u (within.untouched argumentsNamed (.inl le_rfl))
      refine ⟨θ₃, (agree₁.trans agree₂ requestOrdered rowOrdered).trans agree₃ (le_trans requestOrdered rowOrdered)
        laterOrdered, fun g inside => ?_⟩
      rcases List.mem_append.mp inside with inHere | inLater
      · rcases List.mem_append.mp inHere with inRequest | inQuery
        · obtain ⟨g₀, g₀In, rfl⟩ := List.mem_map.mp inRequest
          exact (goalHolds_literal g₀).mpr
            (goals_agree (fun u inU => requestStays u (List.mem_append_right _ inU)) requestHold g₀ g₀In)
        · rcases List.mem_cons.mp inQuery with rfl | inPicks
          · refine .inl ⟨relation, _, row, rfl, ?_, ?_, inRows⟩
            · simp only [List.map_cons, List.map_nil, inst_literalize, List.cons.injEq, and_true]
              rw [DemandTransformation.inst_agree request fun u inU => requestStays u (List.mem_append_left _ inU),
                requestIs, List.append_nil]
            · rw [DemandTransformation.inst_agree rowTerm fun u inU => rowStays u (List.mem_append_left _ inU), rowIs,
                List.append_nil]
          · exact goals_agree (fun u inU => rowStays u (List.mem_append_right _ inU)) pickHold g inPicks
      · exact laterHold g inLater
  | bound, _, _, next, _, _, .step (premise := premise) (source := source) (target := target) endpoints
      sourceCanonical restsSettled bagsWithin flows, lowered, settledBound, bagsBound, restsBound, present, named,
      rows, hold, θ, agree => by
      simp only [premiseGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨⟨here, middle⟩, hereLowered, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [StepPremises.nextBound_step endpoints] at laterLowered
      rw [premiseGoal_step endpoints] at hereLowered
      simp only [stepGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hereLowered
      obtain ⟨⟨sourceRow, sourceGoals, middle'⟩, sourceLowered, ⟨targetRow, targetGoals, middle''⟩, targetLowered, rfl,
        rfl⟩ := hereLowered
      have endpointsNamed : ∀ name ∈ names source ++ names target, name ∈ avoid := by
        intro name inside
        apply named name
        simp only [premiseNames, List.flatMap_cons, List.mem_append, premiseNamesOf_step endpoints]
        exact .inl (.inl (List.mem_append.mp inside))
      have sourceNamed : ∀ name ∈ names source, name ∈ avoid :=
        fun name inside => endpointsNamed name (List.mem_append_left _ inside)
      have targetNamed : ∀ name ∈ names target, name ∈ avoid :=
        fun name inside => endpointsNamed name (List.mem_append_right _ inside)
      have unboundNamed : ∀ name ∈ unboundIn bound (names source), name ∈ avoid := fun name inside =>
        sourceNamed name (mem_unboundIn.mp inside).1
      have boundHolds : ∀ name ∈ bound, Holds rests θ witness name := fun name inside =>
        agree name (named name (List.mem_append_right _ inside))
      obtain ⟨instantiated, moved, candidate, stepped, found, foundMatched, foundValued⟩ :=
        (StepPremises.premiseHolds_step endpoints).mp hold.1
      have sourceData : isData instantiated = true :=
        Instantiation.moved_instance_data (StepPremises.dataOn_restrict dataOn bound) sites _ source sourceCanonical
          (StepPremises.settled_restrict
            (fun rest inside => (restsSettled rest inside).elim (settledOn rest) (bagsOn (rest, .vec)))
            fun rest inside => (restsSettled rest inside).elim (settledBound rest) (bagsBound (rest, .vec)))
          (StepPremises.bagSettled_restrict (fun pair inside => bagsOn pair (bagsWithin pair inside))
            fun pair inside => bagsBound pair (bagsWithin pair inside)) moved
      -- the source, instantiated at the names bound before
      obtain ⟨θ₀, agree₀, sourceIs, sourceHold⟩ := buildRow_complete
        (θ := literalValues θ (unboundIn bound (names source))) build source sourceLowered sourceNamed
        (StepPremises.settled_restrict
          (fun rest inside => (restsSettled rest inside).elim (settledOn rest) (bagsOn (rest, .vec)))
          fun rest inside => (restsSettled rest inside).elim (settledBound rest) (bagsBound (rest, .vec)))
        (StepPremises.bagSettled_restrict (fun pair inside => bagsOn pair (bagsWithin pair inside))
          fun pair inside => bagsBound pair (bagsWithin pair inside))
        (fun name inside => holds_restrict restsBound boundHolds inside) moved
      obtain ⟨θ₁, agree₁, literalIs⟩ := literal_reconcile unboundNamed agree₀
      -- the target, matched against what the source steps to
      obtain ⟨θt, agreeT, targetIs, targetHold⟩ := matchRow_complete collections.included target targetLowered
        targetNamed foundMatched (keeps _ _ sourceData stepped) (witness := found ++ witness)
        (fun name value inside => by rw [List.find?_append, inside]; rfl)
        (fun name inside => holds_of_agree
          (holds_congr (agree₁ _ (untouched_name (targetNamed name inside) _ _)) (agree name (targetNamed name inside)))
          (lookupOrFvar_append_valued foundValued name))
      have agreeLater : ∀ name ∈ avoid, Holds rests θt witness name := fun name inside =>
        holds_congr ((agreeT _ (untouched_name inside _ _)).trans (agree₁ _ (untouched_name inside _ _)))
          (agree name inside)
      obtain ⟨θ₂, agree₂, laterHold⟩ := goals_complete collections build forAlls dataRows steps keeps dataOn settledOn
        (fun pair inside => (List.mem_append.mp inside).elim (bagsOn pair)
          (StepPremises.bagSettled_of_valued (bagSettled_kindedRests.mpr
            ⟨(MatchesAndInstances.match_binds target foundMatched).2.1,
              (MatchesAndInstances.match_binds target foundMatched).2.2⟩) foundValued pair)) flows laterLowered
        (fun name inside => List.mem_append_left _ (settledBound name inside))
        (fun pair inside => (List.mem_append.mp inside).elim (fun inBags => List.mem_append_left _
          (bagsBound pair inBags)) fun inTarget => List.mem_append_right _ (kindedRests_names inTarget))
        (fun name inside => List.mem_append_left _ (restsBound name inside))
        (fun q inside => present q (by
          rw [premisesQuantified_cons, StepPremises.nextBound_step endpoints]
          exact List.mem_append_right _ inside))
        (fun name inside => named name (premiseNames_later (by
          rw [StepPremises.nextBound_step endpoints]
          exact inside))) (by rw [← StepPremises.nextBound_step endpoints]; exact rows.tail)
        (by rw [← StepPremises.nextBound_step endpoints]; exact hold.2) agreeLater
      obtain ⟨sourceOrdered, sourceScope⟩ := buildRow_scope source sourceLowered
      obtain ⟨targetOrdered, targetScope⟩ := matchRow_scope target targetLowered
      obtain ⟨laterOrdered, -⟩ := premiseGoals_scope laterLowered
      have sourceStays : ∀ u ∈ unknowns sourceRow ++ sourceGoals.flatMap goalUnknowns,
          literalValues θ₂ (unboundIn bound (names source)) u = θ₀ u := by
        intro u inside
        rw [← literalIs]
        simp only [literalValues]
        split
        · rfl
        · exact (agree₂ u ((sourceScope u inside).untouched sourceNamed (.inl targetOrdered))).trans
            (agreeT u ((sourceScope u inside).untouched sourceNamed (.inl le_rfl)))
      have targetStays : ∀ u ∈ unknowns targetRow ++ targetGoals.flatMap goalUnknowns, θ₂ u = θt u :=
        fun u inside => agree₂ u ((targetScope u inside).untouched targetNamed (.inl le_rfl))
      refine ⟨θ₂, (agree₁.trans agreeT sourceOrdered targetOrdered).trans agree₂ (le_trans sourceOrdered targetOrdered)
        laterOrdered, fun g inside => ?_⟩
      simp only [List.append_assoc, List.mem_append, List.mem_cons] at inside
      rcases inside with inSource | (rfl | inTarget) | inLater
      · obtain ⟨g₀, g₀In, rfl⟩ := List.mem_map.mp inSource
        exact (goalHolds_literal g₀).mpr
          (goals_agree (fun u inU => sourceStays u (List.mem_append_right _ inU)) sourceHold g₀ g₀In)
      · simp only [goalHolds, inst_literalize]
        rw [DemandTransformation.inst_agree sourceRow fun u inU => sourceStays u (List.mem_append_left _ inU),
          sourceIs, DemandTransformation.inst_agree targetRow fun u inU => targetStays u (List.mem_append_left _ inU),
          targetIs]
        exact steps _ _ sourceData stepped
      · exact goals_agree (fun u inU => targetStays u (List.mem_append_right _ inU)) targetHold g inTarget
      · exact laterHold g inLater
  | bound, _, _, next, _, _, .fresh (condition := condition) _ closedTerm flows, lowered, settledBound, bagsBound,
      restsBound, present, named, rows, hold, θ, agree => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨termRow, termGoals, middle⟩, termLowered, rfl⟩, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have conditionNamed : ∀ name ∈ condition.varName :: names condition.term, name ∈ avoid := by
        intro name inside
        apply named name
        simp only [premiseNames, List.flatMap_cons, premiseNamesOf, List.mem_append]
        exact .inl (.inl inside)
      have termNamed : ∀ name ∈ names condition.term, name ∈ avoid :=
        fun name inside => conditionNamed name (List.mem_cons_of_mem _ inside)
      have unboundNamed : ∀ name ∈ unboundIn bound (condition.varName :: names condition.term), name ∈ avoid :=
        fun name inside => conditionNamed name (mem_unboundIn.mp inside).1
      have boundHolds : ∀ name ∈ bound, Holds rests θ witness name :=
        fun name inside => agree name (named name (List.mem_append_right _ inside))
      have closedAt : ∀ pair ∈ kindedRests condition.term, pair.1 ∈ bound →
          ∃ tail, witness.find? (·.1 == pair.1) = some (pair.1, .collection pair.2 tail none) := by
        intro pair inside inBound
        rcases closedTerm pair inside inBound with inBags | ⟨isVec, inSettled⟩
        · exact bagsOn pair inBags
        · obtain ⟨tail, found⟩ := settledOn pair.1 inSettled
          exact ⟨tail, by rw [isVec]; exact found⟩
      -- the term, read at the names bound before
      obtain ⟨θ₀, agree₀, termIs, termHold⟩ := requestRow_complete
        (θ := literalValues θ (unboundIn bound (condition.varName :: names condition.term))) build condition.term
        termLowered termNamed (witness := restrict witness bound)
        (fun pair inside inBound => by
          obtain ⟨tail, foundPair⟩ := closedAt pair (List.mem_append_right _ inside) inBound
          exact ⟨tail, by rw [StepPremises.find?_restrict, ite_eq_left inBound]; exact foundPair⟩)
        (fun pair _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside])
        (fun rest inside _ inBound => by
          obtain ⟨tail, foundPair⟩ := closedAt (rest, .vec) (List.mem_append_left _ (List.mem_map_of_mem inside))
            inBound
          exact ⟨tail, by rw [StepPremises.find?_restrict, ite_eq_left inBound]; exact foundPair⟩)
        (fun rest _ _ outside => by rw [StepPremises.find?_restrict, ite_eq_right outside])
        (fun name inside => holds_restrict restsBound boundHolds (List.mem_cons_of_mem _ inside))
      obtain ⟨θ₁, agree₁, literalIs⟩ := literal_reconcile unboundNamed agree₀
      have agreeLater : ∀ name ∈ avoid, Holds rests θ₁ witness name := fun name inside =>
        holds_congr (agree₁ _ (untouched_name inside _ _)) (agree name inside)
      obtain ⟨θ₂, agree₂, laterHold⟩ := goals_complete collections build forAlls dataRows steps keeps dataOn settledOn
        bagsOn flows laterLowered settledBound bagsBound restsBound
        (fun q inside => present q (List.mem_append_right _ inside))
        (fun name inside => named name (premiseNames_later inside)) rows.tail hold.2 agreeLater
      obtain ⟨termOrdered, termScope⟩ := requestRow_scope condition.term termLowered
      obtain ⟨laterOrdered, -⟩ := premiseGoals_scope laterLowered
      have agreeAll : AgreeOutside avoid next last' θ θ₂ := agree₁.trans agree₂ termOrdered laterOrdered
      have termStays : ∀ u ∈ unknowns termRow ++ termGoals.flatMap goalUnknowns,
          literalValues θ₂ (unboundIn bound (condition.varName :: names condition.term)) u = θ₀ u := by
        intro u inside
        rw [← literalIs]
        simp only [literalValues]
        split
        · rfl
        · exact agree₂ u ((termScope u inside).untouched termNamed (.inl le_rfl))
      refine ⟨θ₂, agreeAll, fun g inside => ?_⟩
      rcases List.mem_append.mp inside with inHere | inLater
      · rcases List.mem_append.mp inHere with inTerm | inQuery
        · obtain ⟨g₀, g₀In, rfl⟩ := List.mem_map.mp inTerm
          exact (goalHolds_literal g₀).mpr
            (goals_agree (fun u inU => termStays u (List.mem_append_right _ inU)) termHold g₀ g₀In)
        · rw [List.mem_singleton] at inQuery
          subst inQuery
          obtain ⟨name, looked, fresh⟩ := hold.1
          have boundHolds₂ : ∀ name ∈ bound, Holds rests θ₂ witness name := fun name inside =>
            holds_congr (agreeAll _ (untouched_name (named name (List.mem_append_right _ inside)) _ _))
              (agree name (named name (List.mem_append_right _ inside)))
          have varHolds := holds_restrict (mentioned := condition.varName :: names condition.term) restsBound
            boundHolds₂ List.mem_cons_self
          have nameRow : literalValues θ₂ (unboundIn bound (condition.varName :: names condition.term))
              (labelCode condition.varName) = encode (.fvar name) := by
            unfold OrderedRows.Holds at varHolds
            split at varHolds
            · obtain ⟨tail, value, -⟩ := varHolds
              rw [value] at looked
              cases looked
            · rw [varHolds, looked]
          refine .inr ⟨name, applyBindings (restrict witness bound) condition.term, ?_, rfl, fresh⟩
          simp only [List.map_cons, List.map_nil, inst_literalize, DemandTransformation.inst_unknown, nameRow]
          rw [DemandTransformation.inst_agree termRow fun u inU => termStays u (List.mem_append_left _ inU), termIs]
      · exact laterHold g inLater
  | bound, _, _, next, _, _, .forAll (collection := collection) (parameter := parameter) (body := premiseBody)
      bodyFlows flows, lowered, settledBound, bagsBound, restsBound, present, named,
      rows, hold, θ, agree => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨bodyGoals, bodyNext⟩, bodyLowered, rfl⟩, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have presentHere := present (quantifiedAt rests (bodySites sites collection parameter) bound parameter premiseBody)
        (by rw [premisesQuantified_cons]; exact List.mem_append_left _ List.mem_cons_self)
      have presentBody : QuantifiedPresent program
          (premisesQuantified (rests.filter (· ≠ parameter)) (bodySites sites collection parameter) (scopeOf bound parameter)
            [premiseBody]) :=
        fun q' inside => present q' (by
          rw [premisesQuantified_cons]
          refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
          simpa [premisesQuantified] using inside)
      obtain ⟨q, qIs⟩ : ∃ q, quantifiedAt rests (bodySites sites collection parameter) bound parameter premiseBody = q := ⟨_, rfl⟩
      rw [qIs] at bodyLowered presentHere ⊢
      have qRests : q.rests = rests.filter (· ≠ parameter) := by rw [← qIs]; rfl
      have qSites : q.sites = (bodySites sites collection parameter) := by rw [← qIs]; rfl
      have qContext : q.context = bound.filter (· ≠ parameter) := by rw [← qIs]; rfl
      have qParameter : q.parameter = parameter := by rw [← qIs]; rfl
      have qBody : q.body = premiseBody := by rw [← qIs]; rfl
      have qAvoid : q.avoid = parameter :: bound.filter (· ≠ parameter) ++ premiseNamesOf premiseBody := by
        rw [← qIs]; rfl
      rw [← qRests] at presentBody
      have bodyAt : premiseGoal q.rests q.avoid q.sites (q.parameter :: q.context) 1 q.body =
          some (bodyGoals, bodyNext) := by
        rw [qSites, qParameter, qContext, qBody]
        exact bodyLowered
      have clausesAre : q.clauses = some [q.nilClause, q.consClause bodyGoals] := by
        simp [Quantified.clauses, bodyAt]
      have nilIn : q.nilClause ∈ program := presentHere _ clausesAre _ List.mem_cons_self
      have consIn : q.consClause bodyGoals ∈ program :=
        presentHere _ clausesAre _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨kind, elements, lookedAt, each⟩ := hold.1
      have collectionBound : collection ∈ bound := by
        by_contra outside
        rw [StepPremises.lookupOrFvar_restrict, ite_eq_right outside] at lookedAt
        cases lookedAt
      have looked : lookupOrFvar witness collection = .collection kind elements none := by
        rw [StepPremises.lookupOrFvar_restrict, ite_eq_left collectionBound] at lookedAt
        exact lookedAt
      have unboundNone : unboundIn bound [collection] = [] := by simp [unboundIn, collectionBound]
      have collectionAvoid : collection ∈ avoid :=
        named collection (List.mem_append_left _ (by simp [premiseNames, premiseNamesOf]))
      -- the later premises, with the list unknown given the elements
      have agree₁ : AgreeOutside avoid next (next + 2) θ
          (Function.update (Function.update θ (listUnknown avoid next) (encodeList elements))
            (listUnknown avoid (next + 1)) (.sym (collectionCode kind))) :=
        fun u untouched => by
          rw [Function.update_of_ne (untouched (next + 1) (by omega) (by omega)),
            Function.update_of_ne (untouched next le_rfl (by omega))]
      obtain ⟨θ', agree', laterHold⟩ := goals_complete collections build forAlls dataRows steps keeps dataOn settledOn
        bagsOn flows laterLowered settledBound bagsBound restsBound
        (fun q' inside => present q' (List.mem_append_right _ inside))
        (fun name inside => named name (premiseNames_later inside)) rows.tail hold.2
        fun name inside => holds_congr (agree₁ _ (untouched_name inside _ _)) (agree name inside)
      obtain ⟨laterOrdered, -⟩ := premiseGoals_scope laterLowered
      have agreeAll : AgreeOutside avoid next last' θ θ' := agree₁.trans agree' (by omega) laterOrdered
      have θ'Name : ∀ name ∈ avoid, θ' (labelCode name) = θ (labelCode name) :=
        fun name inside => agreeAll _ (untouched_name inside _ _)
      have θ'List : θ' (listUnknown avoid next) = encodeList elements := by
        rw [agree' _ fun k low _ same => by have := listUnknown_injective avoid same; omega,
          Function.update_of_ne fun same => by have := listUnknown_injective avoid same; omega, Function.update_self]
      have θ'Kind : θ' (listUnknown avoid (next + 1)) = .sym (collectionCode kind) := by
        rw [agree' _ fun k low _ same => by have := listUnknown_injective avoid same; omega, Function.update_self]
      have contextOf : ∀ name ∈ q.context, name ∈ bound ∧ name ≠ parameter := fun name inside => by
        rw [qContext] at inside
        obtain ⟨inBound, differ⟩ := List.mem_filter.mp inside
        exact ⟨inBound, by simpa using differ⟩
      -- the quantified premise's clauses derive it for every list of its elements
      have chain : ∀ items : List Pattern, (∀ element ∈ items, element ∈ elements) →
          Derives (premiseRelations relEnv language) program forAllRelation
            (.app (.app (inst θ' q.key) (encodeList items)) (inst θ' (contextRow q.context))) (.sym 0) := by
        intro items
        induction items with
        | nil =>
          intro _
          have clause := DemandTransformation.derives_of_clause (R := premiseRelations relEnv language) nilIn θ'
            fun g inside => by
            simp [Quantified.nilClause] at inside
          simpa [Quantified.nilClause, triple, encodeList] using clause
        | cons head tail ih =>
          intro within
          have tailDerived := ih fun element inside => within element (List.mem_cons_of_mem _ inside)
          obtain ⟨result, resultData, resultAgree, resultHolds⟩ := each head (within head List.mem_cons_self)
          have resultSettled : Settled result (settled.filter (· ≠ parameter)) := fun rest restInside => by
            obtain ⟨inSettled, differ⟩ := List.mem_filter.mp restInside
            have differ : rest ≠ parameter := by simpa using differ
            obtain ⟨tail', found⟩ := settledOn rest inSettled
            have value : lookupOrFvar witness rest = .collection .vec tail' none := by
              simp [lookupOrFvar, applyBindings, found]
            have atResult := resultAgree rest (List.mem_cons_of_mem _ (settledBound rest inSettled))
            rw [StepPremises.lookupOrFvar_bindParameter, ite_eq_right differ, value] at atResult
            exact ⟨tail', CollectionMatching.find_of_lookup_collection atResult⟩
          have resultBags : BagSettled result (bags.filter (·.1 ≠ parameter)) := fun pair pairInside => by
            obtain ⟨inBags, differ⟩ := List.mem_filter.mp pairInside
            have differ : pair.1 ≠ parameter := by simpa using differ
            obtain ⟨tail', found⟩ := bagsOn pair inBags
            have value : lookupOrFvar witness pair.1 = .collection pair.2 tail' none := by
              simp [lookupOrFvar, applyBindings, found]
            have atResult := resultAgree pair.1 (List.mem_cons_of_mem _ (bagsBound pair inBags))
            rw [StepPremises.lookupOrFvar_bindParameter, ite_eq_right differ, value] at atResult
            exact ⟨tail', CollectionMatching.find_of_lookup_collection atResult⟩
          have restsResult : Settled result q.rests := fun rest restInside => by
            rw [qRests] at restInside
            obtain ⟨inRests, differ⟩ := List.mem_filter.mp restInside
            have differ' : rest ≠ parameter := by simpa using differ
            have held := agree rest (named rest (List.mem_append_right _ (restsBound rest inRests)))
            unfold OrderedRows.Holds at held
            rw [ite_eq_left inRests] at held
            obtain ⟨tail', value, -⟩ := held
            have atResult := resultAgree rest (List.mem_cons_of_mem _ (restsBound rest inRests))
            rw [StepPremises.lookupOrFvar_bindParameter, ite_eq_right differ', value] at atResult
            exact ⟨tail', CollectionMatching.find_of_lookup_collection atResult⟩
          have bodyNamed : ∀ name ∈ premiseNamesOf premiseBody ++ scopeOf bound parameter, name ∈ q.avoid := by
            intro name inside
            rw [qAvoid]
            simp only [List.mem_append, mem_scopeOf, List.mem_cons, List.mem_filter, decide_eq_true_eq] at inside ⊢
            by_cases same : name = parameter
            · exact .inl (.inl same)
            · tauto
          obtain ⟨θb, agreeB, bodyHold⟩ := goals_complete collections build forAlls dataRows steps keeps resultData
            resultSettled resultBags bodyFlows (premiseGoals_single bodyLowered)
            (fun name inside => mem_scopeOf.mpr (.inr (settledBound name (List.mem_filter.mp inside).1)))
            (fun pair inside => mem_scopeOf.mpr (.inr (bagsBound pair (List.mem_filter.mp inside).1)))
            (fun name inside => mem_scopeOf.mpr (.inr (restsBound name (by
              rw [qRests] at inside
              exact (List.mem_filter.mp inside).1))))
            presentBody (fun name inside => bodyNamed name (by simpa [premiseNames] using inside)) rows.body
            ⟨resultHolds, trivial⟩ fun name _ => holds_valuesOf restsResult name
          obtain ⟨θc, θcIs⟩ : ∃ θc : ℕ → Expr, θc = Function.update θb (listUnknown q.avoid 0) (encodeList tail) :=
            ⟨_, rfl⟩
          have θcList : θc (listUnknown q.avoid 0) = encodeList tail := by rw [θcIs, Function.update_self]
          have θcName : ∀ name ∈ q.avoid, θc (labelCode name) = valuesOf q.rests result (labelCode name) :=
            fun name inside => by
              rw [θcIs, Function.update_of_ne (listUnknown_ne inside 0).symm, agreeB _ (untouched_name inside _ _)]
          have bodyScope := (premiseGoal_scope bodyLowered).2
          have θcBody : ∀ g ∈ bodyGoals, ∀ u ∈ goalUnknowns g, θb u = θc u := fun g inside u inU => by
            have untouched := (bodyScope u (List.mem_flatMap.mpr ⟨g, inside, inU⟩)).untouched bodyNamed
              (.inr le_rfl) 0 le_rfl Nat.one_pos
            rw [θcIs, Function.update_of_ne untouched]
          have keySame : inst θc q.key = inst θ' q.key := by simp only [Quantified.key, inst_toTerm]
          have headSame : θc (labelCode q.parameter) = encode head := by
            have parameterAvoid : q.parameter ∈ q.avoid := by rw [qAvoid, qParameter]; simp
            rw [θcName _ parameterAvoid, qParameter]
            have held := holds_valuesOf restsResult parameter
            unfold OrderedRows.Holds at held
            rw [ite_eq_right (show parameter ∉ q.rests by rw [qRests]; simp)] at held
            rw [held, resultAgree parameter List.mem_cons_self, StepPremises.lookupOrFvar_bindParameter, ite_eq_left rfl]
          have contextSame : inst θc (contextRow q.context) = inst θ' (contextRow q.context) :=
            inst_contextRow_congr fun name inside => by
              obtain ⟨inBound, differ⟩ := contextOf name inside
              have inAvoid : name ∈ avoid := named name (List.mem_append_right _ inBound)
              have inBodyAvoid : name ∈ q.avoid := by rw [qAvoid]; simp [inBound, differ]
              rw [θcName name inBodyAvoid, θ'Name name inAvoid]
              exact holds_row_unique (agree name inAvoid) (holds_valuesOf restsResult name)
                (by rw [qRests]; simp [differ])
                (by rw [resultAgree name (List.mem_cons_of_mem _ inBound), StepPremises.lookupOrFvar_bindParameter,
                  ite_eq_right differ])
          have clause := DemandTransformation.derives_of_clause (R := premiseRelations relEnv language) consIn θc
            fun g inside => by
            simp only [Quantified.consClause, List.mem_append, List.mem_singleton] at inside
            rcases inside with inBody | rfl
            · exact DemandTransformation.goalHolds_congr g (θcBody g inBody) (bodyHold g inBody)
            · simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
                RootRewritesOnTheStep.inst_symTerm]
              rw [keySame, θcList, contextSame]
              exact tailDerived
          simp only [Quantified.consClause, triple, RootRewritesOnTheStep.inst_appTerm,
            DemandTransformation.inst_unknown, RootRewritesOnTheStep.inst_symTerm] at clause
          rw [keySame, headSame, θcList, contextSame] at clause
          exact clause
      have forAllDerived := chain elements fun _ inside => inside
      refine ⟨θ', agreeAll, fun g inside => ?_⟩
      rcases List.mem_append.mp inside with inHere | inLater
      · by_cases inRests : collection ∈ rests
        · simp only [forAllGoals, ite_eq_left inRests, List.mem_singleton] at inHere
          subst inHere
          have held := agree collection collectionAvoid
          unfold OrderedRows.Holds at held
          rw [ite_eq_left inRests] at held
          obtain ⟨tail, value, listed⟩ := held
          rw [looked] at value
          simp only [Pattern.collection.injEq, and_true] at value
          obtain ⟨-, rfl⟩ := value
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            RootRewritesOnTheStep.inst_symTerm]
          rw [θ'Name collection collectionAvoid, listed]
          exact forAllDerived
        · simp only [forAllGoals, ite_eq_right inRests, List.mem_cons, List.not_mem_nil, or_false] at inHere
          rcases inHere with rfl | rfl
          · have held := agree collection collectionAvoid
            unfold OrderedRows.Holds at held
            rw [ite_eq_right inRests, looked] at held
            simp only [goalHolds, unboundNone, inst_literalize, literalValues_nil, DemandTransformation.inst_unknown,
              RootRewritesOnTheStep.inst_appTerm]
            rw [θ'Name collection collectionAvoid, held, θ'List, θ'Kind, CollectionMatching.encode_collection]
            exact CollectionMatching.unwrap_complete build.unwraps (encodeList elements)
          · simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
              RootRewritesOnTheStep.inst_symTerm]
            rw [θ'List]
            exact forAllDerived
      · exact laterHold g inLater

/-! ## A triple and its clause -/

/-- **The left side and the premises of a clause instance whose goals hold**: the source matches, and the premises
have witnesses, under bindings the instantiation determines. -/
theorem matched_sound (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program)
    {left right : Pattern} {premises : List Premise} (shape : TripleShape left right premises)
    {next middle : ℕ} {inputRow : Tm} {matchGoals body : List Goal}
    (inputLowered : matchRow (vectorRests left) (tripleNames left right premises) 0 left =
      some (inputRow, matchGoals, next))
    (bodyLowered : premiseGoals (vectorRests left) (tripleNames left right premises)
      (captureSitesOf left premises) (names left) next premises = some (body, middle))
    {D : ℕ → Expr → Expr → Prop}
    (lift : ∀ r x y, D r x y → Derives (premiseRelations relEnv language) program r x y)
    (unfold : Unfolds (premiseRelations relEnv language) program D)
    (steps : ∀ (u : Pattern) (w : Expr), D stepRelation (encode u) w → ∃ v, w = encode v ∧ Step relEnv language u v)
    {θ : ℕ → Expr} {s : Pattern} (input : inst θ inputRow = encode s)
    (matchHold : ∀ g ∈ matchGoals, goalHolds (premiseRelations relEnv language) D θ g)
    (bodyHold : ∀ g ∈ body, goalHolds (premiseRelations relEnv language) D θ g) :
    ∃ larger initial final witnesses,
      (∀ name ∈ boundAfter (names left) premises, Holds (vectorRests left) θ larger name) ∧
      MatchRel left s initial ∧
      PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
      ∀ name, lookupOrFvar final name =
        if name ∈ boundAfter (names left) premises then lookupOrFvar larger name else .fvar name := by
  obtain ⟨captured, matching⟩ := matchRow_sound collections.sound left inputLowered input
    fun g inside => DemandTransformation.goalHolds_mono lift (matchHold g inside)
  obtain ⟨last, flows⟩ := shape.flows
  obtain ⟨witness, holds⟩ := exists_witness (rests := vectorRests left) (θ := θ) (names left) captured
  obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    flows
    bodyLowered bodyHold witness holds
  have leftHolds : ∀ name ∈ names left, Holds (vectorRests left) θ larger name :=
    fun name inside => largerHolds name (Flows.bound_last flows name inside)
  obtain ⟨initial, matched, valued, covered⟩ := matching larger leftHolds
  have settled : Settled larger (vectorRests left) := fun rest inside =>
    holds_settled (leftHolds rest (MatchesAndInstances.vectorRests_names left inside)) inside
  obtain ⟨final, witnesses, passed, finalCovered, finalKeys, finalValued⟩ :=
    StepPremises.premises_complete larger settled
      (fun rest inside => MatchesAndInstances.vectorRests_names left inside) flows covered
      (MatchesAndInstances.match_functional left matched).2 valued hold
  rw [← StepPremises.Flows.last_eq flows]
  exact ⟨larger, initial, final, witnesses, largerHolds, matched, passed, fun name =>
    (StepPremises.lookupOrFvar_point finalKeys (fun _ member => lookup_of_valued finalValued finalCovered member)
      name).trans (StepPremises.lookupOrFvar_restrict larger last name)⟩

/-- **An instance of a triple's clause is an instance of the triple that closes its splices**, at every term. -/
theorem triple_sound (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program) {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (shape : TripleShape left right premises) (lowered : tripleClause relation left right premises = some c)
    {D : ℕ → Expr → Expr → Prop}
    (lift : ∀ r x y, D r x y → Derives (premiseRelations relEnv language) program r x y)
    (unfold : Unfolds (premiseRelations relEnv language) program D)
    (steps : ∀ (u : Pattern) (w : Expr), D stepRelation (encode u) w → ∃ v, w = encode v ∧ Step relEnv language u v)
    {θ : ℕ → Expr} {s : Pattern} (input : inst θ c.input = encode s)
    (goals : ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) D θ g) :
    ∃ t, inst θ c.output = encode t ∧ ∃ initial final witnesses, MatchRel left s initial ∧
      PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
      applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t ∧
        BagSettled final (kindedRests right) := by
  simp only [tripleClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, matchGoals, next⟩, inputLowered, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, buildGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at input goals bodyLowered outputLowered ⊢
  obtain ⟨larger, initial, final, witnesses, lastHolds, matched, passed, reads⟩ :=
    matched_sound collections build forAlls shape inputLowered bodyLowered lift unfold steps input
      (fun g inside => goals g (List.mem_append_left _ (List.mem_append_left _ inside)))
      (fun g inside => goals g (List.mem_append_left _ (List.mem_append_right _ inside)))
  have restsLast : ∀ name ∈ vectorRests left, name ∈ boundAfter (names left) premises := by
    obtain ⟨last, flows⟩ := shape.flows
    rw [← StepPremises.Flows.last_eq flows]
    exact fun name inside => Flows.bound_last flows name (MatchesAndInstances.vectorRests_names left inside)
  have buildHold : ∀ g ∈ buildGoals, goalHolds (premiseRelations relEnv language)
      (Derives (premiseRelations relEnv language) program) (literalValues θ (rightUnbound left right premises)) g :=
    fun g inside => DemandTransformation.goalHolds_mono lift ((goalHolds_literal g).mp
      (goals (literalGoal (rightUnbound left right premises) g)
        (List.mem_append_right _ (List.mem_map.mpr ⟨g, inside, rfl⟩))))
  obtain ⟨t, instance_, outputIs⟩ := buildRow_sound (witness := final) build right outputLowered
    (fun name inside => holds_reading restsLast lastHolds reads inside) buildHold
  have closesHere := bagSettled_kindedRests.mpr (buildRow_closes (witness := final) build right outputLowered
    (fun name inside => holds_reading restsLast lastHolds reads inside) buildHold)
  exact ⟨t, by rw [inst_literalize]; exact outputIs, initial, final, witnesses, matched, passed, instance_,
    closesHere⟩

/-- **The left side and the premises of a triple instance at data are a clause instance whose matching and premise
goals hold**, which every later change at the right side's own fresh lists keeps. -/
theorem matched_complete (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program)
    (dataRows : DataRows relEnv language) {left right : Pattern} {premises : List Premise}
    (shape : TripleShape left right premises) (rows : OpenRows relEnv language (names left) premises)
    (present : QuantifiedPresent program
      (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises))
    {next middle : ℕ} {inputRow : Tm} {matchGoals body : List Goal}
    (inputLowered : matchRow (vectorRests left) (tripleNames left right premises) 0 left =
      some (inputRow, matchGoals, next))
    (bodyLowered : premiseGoals (vectorRests left) (tripleNames left right premises)
      (captureSitesOf left premises) (names left) next premises = some (body, middle))
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    (steps : ∀ u v, isData u = true → S u v →
      Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v))
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepPremises.StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : MatchRel left s initial)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closesHere : BagSettled final (kindedRests right))
    {last : ℕ} {P : (ℕ → Expr) → Prop}
    (later : ∀ θ₂ : ℕ → Expr, (∀ name ∈ names right, Holds (vectorRests left) θ₂ final name) →
      ∃ θ₃, AgreeOutside (tripleNames left right premises) middle last θ₂ θ₃ ∧ P θ₃) :
    ∃ θ₃ : ℕ → Expr, inst θ₃ inputRow = encode s ∧
      (∀ g ∈ matchGoals ++ body, goalHolds (premiseRelations relEnv language)
        (Derives (premiseRelations relEnv language) program) θ₃ g) ∧ P θ₃ := by
  obtain ⟨above, finalData, hold, -⟩ := triple_data dataRows shape rows keeps data nested matched passed closesHere
  obtain ⟨-, settledLeft, bagsLeft⟩ := MatchesAndInstances.match_binds left matched
  have agree := holds_valuesOf (settledLeft.extends_ above)
  obtain ⟨lastNames, flows⟩ := shape.flows
  have leftNamed : ∀ name ∈ names left, name ∈ tripleNames left right premises :=
    fun name inside => by simp [tripleNames, inside]
  have rightNamed : ∀ name ∈ names right, name ∈ tripleNames left right premises :=
    fun name inside => by simp [tripleNames, inside]
  have premisesNamed : ∀ name ∈ premiseNames premises ++ names left, name ∈ tripleNames left right premises :=
    fun name inside => by simp only [tripleNames, List.mem_append] at inside ⊢; tauto
  obtain ⟨θ₁, agree₁, inputIs, matchHold⟩ := matchRow_complete collections.included left inputLowered leftNamed
    matched data above fun name _ => agree name
  obtain ⟨θ₂, agree₂, premisesHold⟩ := goals_complete collections build forAlls dataRows steps keeps finalData
    (settledLeft.extends_ above) (bagsLeft.extends_ above) flows bodyLowered
    (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    (fun pair inside => MatchesAndInstances.bagRests_names left inside)
    (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    present premisesNamed rows hold
    fun name inside => holds_congr (agree₁ _ (untouched_name inside _ _)) (agree name)
  obtain ⟨θ₃, agree₃, holdsLater⟩ := later θ₂ fun name inside =>
    holds_congr ((agree₂ _ (untouched_name (rightNamed name inside) _ _)).trans
      (agree₁ _ (untouched_name (rightNamed name inside) _ _))) (agree name)
  obtain ⟨matchOrdered, matchScope⟩ := matchRow_scope left inputLowered
  obtain ⟨bodyOrdered, bodyScope⟩ := premiseGoals_scope bodyLowered
  have matchStays : ∀ u ∈ unknowns inputRow ++ matchGoals.flatMap goalUnknowns, θ₃ u = θ₁ u := fun u inside =>
    (agree₃ u ((matchScope u inside).untouched leftNamed (.inl bodyOrdered))).trans
      (agree₂ u ((matchScope u inside).untouched leftNamed (.inl le_rfl)))
  have bodyStays : ∀ u ∈ body.flatMap goalUnknowns, θ₃ u = θ₂ u := fun u inside =>
    agree₃ u ((bodyScope u inside).untouched premisesNamed (.inl le_rfl))
  refine ⟨θ₃, ?_, fun g inside => ?_, holdsLater⟩
  · rw [← inputIs]
    exact DemandTransformation.inst_agree inputRow fun u inU => matchStays u (List.mem_append_left _ inU)
  · rcases List.mem_append.mp inside with inMatch | inBody
    · exact goals_agree (fun u inU => matchStays u (List.mem_append_right _ inU)) matchHold g inMatch
    · exact goals_agree bodyStays premisesHold g inBody

/-- **At data, an instance of a triple is an instance of its clause.** -/
theorem triple_complete (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program)
    (dataRows : DataRows relEnv language) {relation : ℕ} {left right : Pattern} {premises : List Premise}
    {c : Clause} (shape : TripleShape left right premises) (rows : OpenRows relEnv language (names left) premises)
    (present : QuantifiedPresent program
      (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises))
    (lowered : tripleClause relation left right premises = some c)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    (steps : ∀ u v, isData u = true → S u v →
      Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v))
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepPremises.StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : MatchRel left s initial)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closesHere : BagSettled final (kindedRests right)) {t : Pattern}
    (instance_ : applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode s ∧ inst θ c.output = encode t ∧
      ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program)
        θ g := by
  simp only [tripleClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, matchGoals, next⟩, inputLowered, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, buildGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at bodyLowered outputLowered ⊢
  have finalKeys := StepPremises.triple_keys dataRows shape rows keeps data nested matched passed
  have rightNamed : ∀ name ∈ names right, name ∈ tripleNames left right premises :=
    fun name inside => by simp [tripleNames, inside]
  have restsOut : ∀ name ∈ rightUnbound left right premises, name ∉ vectorRests left := by
    intro name inside inRests
    obtain ⟨last, flows⟩ := shape.flows
    have := Flows.bound_last flows name (MatchesAndInstances.vectorRests_names left inRests)
    rw [StepPremises.Flows.last_eq flows] at this
    exact (mem_unboundIn.mp inside).2 this
  obtain ⟨θ, inputIs, firstHold, outputIs, buildHold⟩ := matched_complete collections build forAlls dataRows
    shape rows present inputLowered bodyLowered keeps steps data nested matched passed closesHere
    (P := fun θ₃ => inst θ₃ (literalize (rightUnbound left right premises) outputRow) = encode t ∧
      ∀ g ∈ buildGoals, goalHolds (premiseRelations relEnv language)
        (Derives (premiseRelations relEnv language) program) θ₃ (literalGoal (rightUnbound left right premises) g))
    fun θ₂ rightHolds => by
      obtain ⟨θ₃, agree₃, rowIs, goalsHold⟩ := buildRow_complete build right outputLowered rightNamed
        (bagSettled_kindedRests.mp closesHere).1 (bagSettled_kindedRests.mp closesHere).2 rightHolds instance_
      have literal : literalValues θ₃ (rightUnbound left right premises) = θ₃ := by
        refine literalValues_eq fun name inside => ?_
        have inRight := (mem_unboundIn.mp inside).1
        have held := rightHolds name inRight
        unfold OrderedRows.Holds at held
        rw [ite_eq_right (restsOut name inside)] at held
        rw [agree₃ _ (untouched_name (rightNamed name inRight) _ _), held,
          StepPremises.lookupOrFvar_absent fun v member => (mem_unboundIn.mp inside).2 (finalKeys name v member)]
      exact ⟨θ₃, agree₃, by rw [inst_literalize, literal]; exact rowIs,
        fun g inside => (goalHolds_literal g).mpr (by rw [literal]; exact goalsHold g inside)⟩
  refine ⟨θ, inputIs, outputIs, fun g inside => ?_⟩
  rcases List.mem_append.mp inside with inFirst | inBuild
  · exact firstHold g inFirst
  · obtain ⟨g₀, g₀In, rfl⟩ := List.mem_map.mp inBuild
    exact buildHold g₀ g₀In

/-! ## The converse of a triple -/

theorem subset_boundAfter : ∀ {bound : List String} (premises : List Premise) {name : String},
    name ∈ bound → name ∈ boundAfter bound premises
  | _, [], _, inside => inside
  | _, premise :: premises, _, inside => subset_boundAfter premises (by cases premise <;> simp [nextBound, inside])

theorem not_mem_left_of_rightUnbound {left right : Pattern} {premises : List Premise} {name : String}
    (inside : name ∈ rightUnbound left right premises) : name ∉ names left :=
  fun inLeft => (mem_unboundIn.mp inside).2 (subset_boundAfter premises inLeft)

theorem mem_freeNames {left right : Pattern} {name : String} :
    name ∈ freeNames left right ↔ name ∈ names left ∧ name ∉ names right := by
  simp [freeNames]

/-- **Captured unknowns are one witness**, which binds only them. -/
theorem exists_witness_keys {rests : List String} {θ : ℕ → Expr} : ∀ (wanted : List String),
    (∀ name ∈ wanted, OrderedRows.Captured rests θ name) →
    ∃ witness : Bindings, (∀ name ∈ wanted, Holds rests θ witness name) ∧ ∀ x v, (x, v) ∈ witness → x ∈ wanted
  | [], _ => ⟨[], by simp, fun _ _ inside => absurd inside List.not_mem_nil⟩
  | first :: others, captured => by
      obtain ⟨witness, holds, keys⟩ := exists_witness_keys others fun name member => captured name (by simp [member])
      have here := captured first (by simp)
      have value : ∃ bound, Holds rests θ ((first, bound) :: witness) first := by
        unfold OrderedRows.Captured at here
        split at here
        · rename_i inRests
          obtain ⟨tail, listed⟩ := here
          exact ⟨.collection .vec tail none, by simp [OrderedRows.Holds, inRests, lookupOrFvar, applyBindings, listed]⟩
        · rename_i outside
          obtain ⟨bound, encoded⟩ := here
          exact ⟨bound, by simp [OrderedRows.Holds, outside, lookupOrFvar, applyBindings, encoded]⟩
      obtain ⟨bound, firstHolds⟩ := value
      refine ⟨(first, bound) :: witness, fun name member => ?_, fun x v inside => ?_⟩
      · by_cases same : first = name
        · subst same
          exact firstHolds
        · have later : name ∈ others := (List.mem_cons.mp member).resolve_left fun equal => same equal.symm
          simpa [OrderedRows.Holds, lookupOrFvar, applyBindings, same] using holds name later
      · rcases List.mem_cons.mp inside with same | later
        · simp only [Prod.mk.injEq] at same
          exact same.1 ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keys x v later)

variable (relEnv language) in
/-- **An instance of a triple whose choices are over the supply**: the values of the names of its matched side that
its other side lacks, and the values its other side substitutes, which reading the other side back does not recover. -/
def TripleWithin (supply : List String) (left right : Pattern) (premises : List Premise) (s t : Pattern) : Prop :=
  ∃ initial final witnesses, MatchRel left s initial ∧
    PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
    applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t ∧
    (∀ name ∈ freeNames left right, ∀ label ∈ DataClauses.labelsOf (lookupOrFvar initial name), label ∈ supply) ∧
    ∀ v ∈ Instantiation.substValues (captureSitesOf left premises) final 0 right,
      ∀ label ∈ DataClauses.labelsOf v, label ∈ supply

/-- What a chosen name's goal states at an instance: its value is a list of data, or a datum, over the supply. -/
theorem freeGoal_holds {supply : List String} (data : DataClauses.DataProgram supply program)
    {left : Pattern} {name : String} {θ : ℕ → Expr}
    (holds : goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program) θ
      (freeGoal left name)) :
    ∃ value : Pattern, Holds (vectorRests left) θ [(name, value)] name ∧ isData value = true ∧
      ∀ label ∈ DataClauses.labelsOf value, label ∈ supply := by
  unfold freeGoal at holds
  split at holds
  · rename_i inRests
    obtain ⟨tail, tailIs, tailData, tailSupplied⟩ := (DataClauses.datumList_iff data).mp holds
    refine ⟨.collection .vec tail none, ?_, by simpa [isData] using tailData,
      fun label inside => tailSupplied label (by simpa [DataClauses.labelsOf] using inside)⟩
    unfold OrderedRows.Holds
    rw [ite_eq_left inRests]
    exact ⟨tail, by simp [lookupOrFvar, applyBindings], by simpa [DemandTransformation.inst_unknown] using tailIs⟩
  · rename_i outside
    obtain ⟨value, valueIs, valueData, valueSupplied⟩ := (DataClauses.datum_iff data).mp holds
    refine ⟨value, ?_, valueData, valueSupplied⟩
    unfold OrderedRows.Holds
    rw [ite_eq_right outside]
    simpa [lookupOrFvar, applyBindings, DemandTransformation.inst_unknown] using valueIs

/-- **An instance of a triple's converse clause from data reads an instance of the right side back to a term of data
that the left side matches, related by the triple, with the chosen names over the supply.** -/
theorem converse_sound (collections : CollectionProgram program) (build : BuildClauses program)
    (converses : Instantiation.ConverseClauses program) (forAlls : ForAllClauses program)
    {supply : List String} (data : DataClauses.DataProgram supply program)
    {relation : ℕ} {left right : Pattern} {premises : List Premise}
    {c : Clause} (shape : TripleShape left right premises)
    (lowered : converseClause relation left right premises = some c) {D : ℕ → Expr → Expr → Prop}
    (lift : ∀ r x y, D r x y → Derives (premiseRelations relEnv language) program r x y)
    (unfold : Unfolds (premiseRelations relEnv language) program D)
    (steps : ∀ (u : Pattern) (w : Expr), D stepRelation (encode u) w → ∃ v, w = encode v ∧ Step relEnv language u v)
    {θ : ℕ → Expr} {s : Pattern} (sData : isData s = true) (input : inst θ c.input = encode s)
    (goals : ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) D θ g) :
    ∃ t, inst θ c.output = encode t ∧ isData t = true ∧
      TripleWithin relEnv language supply left right premises t s := by
  simp only [converseClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, buildGoals, next⟩, inputLowered, inverse, inverseFound, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, leftGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at input goals ⊢
  have holdsAt : ∀ g ∈ inverse.map (literalGoal (rightUnbound left right premises)) ++ freeGoals left right ++ body ++
      invertGoals leftGoals, goalHolds (premiseRelations relEnv language)
        (Derives (premiseRelations relEnv language) program) θ g :=
    fun g inside => DemandTransformation.goalHolds_mono lift (goals g inside)
  -- the instance of the right side, read back at the literal reading
  have inverseHold : ∀ g ∈ inverse, goalHolds (premiseRelations relEnv language)
      (Derives (premiseRelations relEnv language) program)
      (literalValues θ (rightUnbound left right premises)) g := by
    intro g inside
    refine (goalHolds_literal g).mp (holdsAt _ ?_)
    simp only [List.mem_append, List.mem_map]
    exact .inl (.inl (.inl ⟨g, inside, rfl⟩))
  have buildHold := Instantiation.buildConverses_sound build converses inverseFound inverseHold
  have read := Instantiation.substitutionsRead_of_converses converses data inverseFound inverseHold
  rw [inst_literalize] at input
  have captured := Instantiation.buildRow_captures build right inputLowered inverseFound input buildHold read
  have rightData := Instantiation.buildRow_data build right inputLowered inverseFound input sData buildHold read
  -- the chosen names
  have chosen : ∀ name ∈ freeNames left right, ∃ value : Pattern,
      Holds (vectorRests left) θ [(name, value)] name ∧ isData value = true ∧
        ∀ label ∈ DataClauses.labelsOf value, label ∈ supply := by
    intro name free
    refine freeGoal_holds data (holdsAt _ ?_)
    simp only [List.mem_append, freeGoals, List.mem_map]
    exact .inl (.inl (.inr ⟨name, free, rfl⟩))
  have literalSame : ∀ name ∈ names left, literalValues θ (rightUnbound left right premises) (labelCode name) =
      θ (labelCode name) := fun name inLeft =>
    literalValues_of_not_mem fun other inside same => not_mem_left_of_rightUnbound inside
      (labelCode_injective same ▸ inLeft)
  -- one witness of what is read back and what is chosen
  obtain ⟨witness, holds, keys⟩ := exists_witness_keys (rests := vectorRests left)
    (θ := literalValues θ (rightUnbound left right premises))
    ((names right).filter (· ∉ rightUnbound left right premises) ++ freeNames left right) fun name inside => by
      rcases List.mem_append.mp inside with readBack | free
      · exact captured name (List.mem_filter.mp readBack).1
      · obtain ⟨value, held, -, -⟩ := chosen name free
        exact holds_captured (holds_congr (literalSame name (mem_freeNames.mp free).1) held)
  have wanted_left : ∀ name ∈ names left,
      name ∈ (names right).filter (· ∉ rightUnbound left right premises) ++ freeNames left right := by
    intro name inLeft
    by_cases inRight : name ∈ names right
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨inRight, by
        simpa using fun inside => not_mem_left_of_rightUnbound inside inLeft⟩)
    · exact List.mem_append_right _ (mem_freeNames.mpr ⟨inLeft, inRight⟩)
  have rightHolds : ∀ name ∈ names right,
      Holds (vectorRests left) (literalValues θ (rightUnbound left right premises)) witness name := by
    intro name inRight
    by_cases literal : name ∈ rightUnbound left right premises
    · have notRest : name ∉ vectorRests left := fun inRests =>
        not_mem_left_of_rightUnbound literal (MatchesAndInstances.vectorRests_names left inRests)
      have absent : ∀ v, (name, v) ∉ witness := fun v inside => by
        rcases List.mem_append.mp (keys name v inside) with readBack | free
        · exact absurd literal (by simpa using (List.mem_filter.mp readBack).2)
        · exact not_mem_left_of_rightUnbound literal (mem_freeNames.mp free).1
      unfold OrderedRows.Holds
      rw [ite_eq_right notRest, literalValues_of_mem literal, StepPremises.lookupOrFvar_absent absent]
    · exact holds name (List.mem_append_left _ (List.mem_filter.mpr ⟨inRight, by simpa using literal⟩))
  obtain ⟨source, sourceInstance, sourceIs⟩ := buildRow_sound build right inputLowered rightHolds buildHold
  have sIs : applyBindingsMoved? (captureSitesOf left premises) witness 0 right = some s := by
    rw [sourceInstance, encode_injective (input.symm.trans sourceIs)]
  -- the premises
  obtain ⟨lastNames, flows⟩ := shape.flows
  have leftWitness : ∀ name ∈ names left, Holds (vectorRests left) θ witness name :=
    fun name inLeft => holds_congr (literalSame name inLeft).symm (holds name (wanted_left name inLeft))
  obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    flows
    bodyLowered (fun g inside => goals g (List.mem_append_left _ (List.mem_append_right _ inside))) witness
    leftWitness
  have leftHolds : ∀ name ∈ names left, Holds (vectorRests left) θ larger name :=
    fun name inside => largerHolds name (Flows.bound_last flows name inside)
  have leftHold := (invertGoals_hold collections (matchRow_matching left outputLowered)).mp
    fun g inside => holdsAt g (List.mem_append_right _ inside)
  obtain ⟨t, outputIs⟩ := matchRow_decodes collections.sound left outputLowered leftHold
    fun name inside => holds_captured (leftHolds name inside)
  have chosenValue : ∀ name ∈ freeNames left right, ∃ value : Pattern, lookupOrFvar larger name = value ∧
      isData value = true ∧ ∀ label ∈ DataClauses.labelsOf value, label ∈ supply := by
    intro name free
    obtain ⟨value, held, valueData, valueSupplied⟩ := chosen name free
    refine ⟨value, ?_, valueData, valueSupplied⟩
    rw [holds_lookup_unique (leftHolds name (mem_freeNames.mp free).1) (leftWitness name (mem_freeNames.mp free).1)]
    have same := holds_lookup_unique (leftWitness name (mem_freeNames.mp free).1)
      (holds_congr rfl held)
    rw [same]
    simp [lookupOrFvar, applyBindings]
  have valueData : ∀ name ∈ names left, isData (lookupOrFvar larger name) = true := by
    intro name inside
    by_cases inRight : name ∈ names right
    · have readBack : name ∉ rightUnbound left right premises := fun literal =>
        not_mem_left_of_rightUnbound literal inside
      rw [holds_lookup_unique (leftHolds name inside) (leftWitness name inside)]
      have held := holds name (wanted_left name inside)
      have dataHeld := rightData name inRight
      unfold OrderedRows.Holds at held
      unfold Instantiation.DataHeld at dataHeld
      split at held
      · rename_i inRests
        rw [ite_eq_left inRests] at dataHeld
        obtain ⟨tail, value, listed⟩ := held
        rw [value]
        simp [isData, dataHeld tail listed]
      · rename_i outside
        rw [ite_eq_right outside] at dataHeld
        exact dataHeld _ held
    · obtain ⟨value, rfl, valueData, -⟩ := chosenValue name (mem_freeNames.mpr ⟨inside, inRight⟩)
      exact valueData
  have tData := CollectionMatching.matchRow_data collections.sound left outputLowered outputIs leftHold leftHolds
    valueData
  obtain ⟨-, leftMatches⟩ := matchRow_sound collections.sound left outputLowered outputIs leftHold
  obtain ⟨initial, matched, valued, covered⟩ := leftMatches larger leftHolds
  have settled : Settled larger (vectorRests left) := fun rest inside =>
    holds_settled (leftHolds rest (MatchesAndInstances.vectorRests_names left inside)) inside
  obtain ⟨final, witnesses, passed, finalCovered, finalKeys, finalValued⟩ :=
    StepPremises.premises_complete larger settled
      (fun rest inside => MatchesAndInstances.vectorRests_names left inside) flows covered
      (MatchesAndInstances.match_functional left matched).2 valued hold
  have agreeRight : ∀ name ∈ names right, lookupOrFvar final name = lookupOrFvar witness name := by
    intro name inside
    by_cases inLast : name ∈ lastNames
    · rw [lookup_of_valued finalValued finalCovered inLast]
      have readBack : name ∉ rightUnbound left right premises := fun literal =>
        (mem_unboundIn.mp literal).2 (by rw [← StepPremises.Flows.last_eq flows]; exact inLast)
      exact holds_lookup_unique (largerHolds name inLast)
        (holds_congr (literalValues_of_not_mem fun other member same =>
          readBack (by rw [← labelCode_injective same]; exact member)).symm
          (holds name (List.mem_append_left _ (List.mem_filter.mpr ⟨inside, by simpa using readBack⟩))))
    · have literal : name ∈ rightUnbound left right premises :=
        mem_unboundIn.mpr ⟨inside, by rw [← StepPremises.Flows.last_eq flows]; exact inLast⟩
      have absent : ∀ v, (name, v) ∉ witness := fun v member => by
        rcases List.mem_append.mp (keys name v member) with readBack | free
        · exact absurd literal (by simpa using (List.mem_filter.mp readBack).2)
        · exact not_mem_left_of_rightUnbound literal (mem_freeNames.mp free).1
      rw [StepPremises.lookupOrFvar_absent fun v member => inLast (finalKeys name v member),
        StepPremises.lookupOrFvar_absent absent]
  refine ⟨t, outputIs, tData, initial, final, witnesses, matched, passed,
    by rw [← sIs]; exact Instantiation.applyBindingsMoved?_agree _ 0 right agreeRight,
    fun name free label inside => ?_, fun v inside label member => ?_⟩
  · obtain ⟨value, valueIs, -, valueSupplied⟩ := chosenValue name free
    rw [lookup_of_valued valued covered (mem_freeNames.mp free).1, valueIs] at inside
    exact valueSupplied label inside
  · rw [Instantiation.substValues_agree _ 0 right agreeRight] at inside
    obtain ⟨-, substituted⟩ := Instantiation.buildRow_substituted build right inputLowered rightHolds buildHold
    obtain ⟨depthRow, value, body, out, instMember, valueIs⟩ := substituted v inside
    have chosenHolds := inverseHold _ (Instantiation.converses_of_instantiate inverseFound instMember).1
    simp only [goalHolds, DataClauses.unitTerm, RootRewritesOnTheStep.inst_symTerm, valueIs] at chosenHolds
    obtain ⟨p, pIs, -, pSupplied⟩ := (DataClauses.datum_iff data).mp chosenHolds
    rw [encode_injective pIs] at member
    exact pSupplied label member

/-- **At data, an instance of a triple read backwards, its chosen names over the supply, is an instance of its
converse clause.** -/
theorem converse_complete (collections : CollectionProgram program) (build : BuildClauses program)
    (converses : Instantiation.ConverseClauses program) (forAlls : ForAllClauses program)
    {supply : List String} (data : DataClauses.DataProgram supply program)
    (dataRows : DataRows relEnv language) {relation : ℕ}
    {left right : Pattern} {premises : List Premise} {c : Clause} (shape : TripleShape left right premises)
    (rows : OpenRows relEnv language (names left) premises)
    (present : QuantifiedPresent program
      (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises))
    (lowered : converseClause relation left right premises = some c)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    (steps : ∀ u v, isData u = true → S u v →
      Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v))
    {t : Pattern} (tData : isData t = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepPremises.StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : MatchRel left t initial)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closesHere : BagSettled final (kindedRests right))
    (supplied : ∀ name ∈ freeNames left right, ∀ label ∈ DataClauses.labelsOf (lookupOrFvar initial name),
      label ∈ supply)
    (substituted : ∀ v ∈ Instantiation.substValues (captureSitesOf left premises) final 0 right,
      ∀ label ∈ DataClauses.labelsOf v, label ∈ supply) {s : Pattern}
    (instance_ : applyBindingsMoved? (captureSitesOf left premises) final 0 right = some s) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode s ∧ inst θ c.output = encode t ∧
      ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program)
        θ g := by
  simp only [converseClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, buildGoals, next⟩, inputLowered, inverse, inverseFound, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, leftGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at bodyLowered outputLowered ⊢
  obtain ⟨above, finalData, hold, -⟩ := triple_data dataRows shape rows keeps tData nested matched passed closesHere
  have finalKeys := StepPremises.triple_keys dataRows shape rows keeps tData nested matched passed
  obtain ⟨initialCovered, settledLeft, bagsLeft⟩ := MatchesAndInstances.match_binds left matched
  have agree := holds_valuesOf (settledLeft.extends_ above)
  obtain ⟨lastNames, flows⟩ := shape.flows
  have leftNamed : ∀ name ∈ names left, name ∈ tripleNames left right premises :=
    fun name inside => by simp [tripleNames, inside]
  have rightNamed : ∀ name ∈ names right, name ∈ tripleNames left right premises :=
    fun name inside => by simp [tripleNames, inside]
  have premisesNamed : ∀ name ∈ premiseNames premises ++ names left, name ∈ tripleNames left right premises :=
    fun name inside => by simp only [tripleNames, List.mem_append] at inside ⊢; tauto
  obtain ⟨θ₁, agree₁, inputIs, buildHold⟩ := buildRow_complete build right inputLowered rightNamed
    (bagSettled_kindedRests.mp closesHere).1 (bagSettled_kindedRests.mp closesHere).2 (fun name _ => agree name)
    instance_
  have rightHeld : ∀ name ∈ names right, Holds (vectorRests left) θ₁ final name :=
    fun name inside => holds_congr (agree₁ _ (untouched_name (rightNamed name inside) _ _)) (agree name)
  have chosen : ∀ value, Goal.ask DataClauses.datumRelation DataClauses.unitTerm value ∈ inverse →
      goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program) θ₁
        (.ask DataClauses.datumRelation DataClauses.unitTerm value) := by
    intro value member
    obtain ⟨depthRow, body, out, instMember⟩ := Instantiation.datum_of_converses inverseFound member
    obtain ⟨fromGoals, -⟩ := Instantiation.buildRow_substituted build right inputLowered rightHeld buildHold
    obtain ⟨v, vIn, vIs⟩ := fromGoals instMember
    simp only [goalHolds, DataClauses.unitTerm, RootRewritesOnTheStep.inst_symTerm, vIs]
    exact (DataClauses.datum_iff data).mpr ⟨v, rfl, Instantiation.substValues_data finalData _ 0 right
      shape.rightCanonical (bagSettled_kindedRests.mp closesHere).1 (bagSettled_kindedRests.mp closesHere).2 v vIn,
      substituted v vIn⟩
  have inverseHold := Instantiation.buildConverses_complete build converses
    (Instantiation.buildRow_goals right inputLowered) inverseFound buildHold chosen
  obtain ⟨θ₂, agree₂, premisesHold⟩ := goals_complete collections build forAlls dataRows steps keeps finalData
    (settledLeft.extends_ above) (bagsLeft.extends_ above) flows bodyLowered
    (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    (fun pair inside => MatchesAndInstances.bagRests_names left inside)
    (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    present premisesNamed rows hold fun name inside => holds_congr (agree₁ _ (untouched_name inside _ _)) (agree name)
  obtain ⟨θ₃, agree₃, outputIs, leftHold⟩ := matchRow_complete collections.included left outputLowered leftNamed
    matched tData above fun name inside =>
      holds_congr ((agree₂ _ (untouched_name (leftNamed name inside) _ _)).trans
        (agree₁ _ (untouched_name (leftNamed name inside) _ _))) (agree name)
  obtain ⟨buildOrdered, buildScope⟩ := buildRow_scope right inputLowered
  obtain ⟨bodyOrdered, bodyScope⟩ := premiseGoals_scope bodyLowered
  have inputStays : ∀ u ∈ unknowns inputRow ++ buildGoals.flatMap goalUnknowns, θ₃ u = θ₁ u := fun u inside =>
    (agree₃ u ((buildScope u inside).untouched rightNamed (.inl bodyOrdered))).trans
      (agree₂ u ((buildScope u inside).untouched rightNamed (.inl le_rfl)))
  have bodyStays : ∀ u ∈ body.flatMap goalUnknowns, θ₃ u = θ₂ u := fun u inside =>
    agree₃ u ((bodyScope u inside).untouched premisesNamed (.inl le_rfl))
  -- a name's row at the end is its row under the instance's bindings
  have nameRow : ∀ name ∈ names left ++ names right, θ₃ (labelCode name) = θ₁ (labelCode name) := by
    intro name inside
    rcases List.mem_append.mp inside with inLeft | inRight
    · exact (agree₃ _ (untouched_name (leftNamed name inLeft) _ _)).trans
        (agree₂ _ (untouched_name (leftNamed name inLeft) _ _))
    · exact (agree₃ _ (untouched_name (rightNamed name inRight) _ _)).trans
        (agree₂ _ (untouched_name (rightNamed name inRight) _ _))
  have literal : literalValues θ₃ (rightUnbound left right premises) = θ₃ := by
    refine literalValues_eq fun name inside => ?_
    have inRight := (mem_unboundIn.mp inside).1
    have notRest : name ∉ vectorRests left := fun inRests =>
      not_mem_left_of_rightUnbound inside (MatchesAndInstances.vectorRests_names left inRests)
    have held := holds_congr (agree₁ _ (untouched_name (rightNamed name inRight) _ _)) (agree name)
    unfold OrderedRows.Holds at held
    rw [ite_eq_right notRest] at held
    rw [nameRow name (List.mem_append_right _ inRight), held,
      StepPremises.lookupOrFvar_absent fun v member => (mem_unboundIn.mp inside).2 (finalKeys name v member)]
  refine ⟨θ₃, ?_, outputIs, fun g inside => ?_⟩
  · rw [inst_literalize, literal, ← inputIs]
    exact DemandTransformation.inst_agree inputRow fun u inU => inputStays u (List.mem_append_left _ inU)
  · simp only [List.mem_append] at inside
    rcases inside with ((inInverse | inFree) | inBody) | inLeft
    · obtain ⟨g₀, g₀In, rfl⟩ := List.mem_map.mp inInverse
      rw [goalHolds_literal, literal]
      exact goals_agree (fun u inU => inputStays u (List.mem_append_right _
        (Instantiation.buildConverses_unknowns inverseFound u inU))) inverseHold g₀ g₀In
    · obtain ⟨name, free, rfl⟩ := List.mem_map.mp inFree
      obtain ⟨inLeft, -⟩ := mem_freeNames.mp free
      have valueIs : lookupOrFvar final name = lookupOrFvar initial name :=
        (OrderedMatching.lookup_of_extends initialCovered above inLeft).symm
      have held := holds_congr ((nameRow name (List.mem_append_left _ inLeft)).trans
        (agree₁ _ (untouched_name (leftNamed name inLeft) _ _))) (agree name)
      unfold freeGoal
      split
      · rename_i inRests
        unfold OrderedRows.Holds at held
        rw [ite_eq_left inRests] at held
        obtain ⟨tail, value, listed⟩ := held
        have tailData : isDataList tail = true := by
          have := Instantiation.lookupOrFvar_data finalData name
          rw [value] at this
          simpa [isData] using this
        simp only [goalHolds, DemandTransformation.inst_unknown, DataClauses.unitTerm,
          RootRewritesOnTheStep.inst_symTerm]
        rw [listed]
        exact DataClauses.datumList_complete data tail tailData fun label member =>
          supplied name free label (by rw [← valueIs, value]; simpa [DataClauses.labelsOf] using member)
      · rename_i outside
        unfold OrderedRows.Holds at held
        rw [ite_eq_right outside] at held
        simp only [goalHolds, DemandTransformation.inst_unknown, DataClauses.unitTerm,
          RootRewritesOnTheStep.inst_symTerm]
        rw [held]
        exact DataClauses.datum_complete data _ (Instantiation.lookupOrFvar_data finalData name)
          fun label member => supplied name free label (by rw [← valueIs]; exact member)
    · exact goals_agree bodyStays premisesHold g inBody
    · exact (invertGoals_hold collections (matchRow_matching left outputLowered)).mpr leftHold g inLeft

/-! ## A triple's clause is moded -/

/-- **What each premise goal needs is bound when it is reached**, and what the premises bind is bound at the end. -/
theorem goals_moded {rests avoid : List String} {sites : Pattern} {settled : List String}
    {bags : List (String × CollType)} :
    ∀ {bound last : List String} {premises : List Premise} {next next' : ℕ} {body : List Goal},
      (∀ name ∈ rests, name ∈ bound) →
      Flows settled bags bound premises last → premiseGoals rests avoid sites bound next premises = some (body, next') →
      ∀ before : List ℕ, (∀ name ∈ bound, labelCode name ∈ before) →
        InputsBound before body ∧ ∀ name ∈ last, labelCode name ∈ before ++ body.flatMap goalUnknowns
  | _, _, _, _, _, _, _, .nil, lowered, before, boundIn => by
      simp only [premiseGoals, Option.some.injEq, Prod.mk.injEq] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      exact ⟨.nil before, fun name inside => by simpa using boundIn name inside⟩
  | bound, _, _, next, _, _, restsBound, .query (relation := relation) (arguments := arguments) _ flows, lowered,
      before, boundIn => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨request, requestGoals, middle⟩, requestLowered, ⟨rowTerm, pickGoals, middle'⟩, rowLowered, rfl⟩,
        ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨requestFlows, requestRow⟩ := requestRows_moded arguments requestLowered
        (before := before ++ (unboundIn bound (namesList arguments)).map labelCode)
        (fun name inside => List.mem_append_left _ (boundIn name inside))
        (fun name inside outside => List.mem_append_right _
          (List.mem_map.mpr ⟨name, mem_unboundIn.mpr ⟨inside, outside⟩, rfl⟩))
      have literalFlows : InputsBound before
          (requestGoals.map (literalGoal (unboundIn bound (namesList arguments)))) :=
        inputsBound_literal requestFlows
      obtain ⟨queryGoal, queryGoalIs⟩ : ∃ g : Goal, g = .query
          { name := labelCode relation
            arguments := [literalize (unboundIn bound (namesList arguments)) request]
            value := rowTerm } := ⟨_, rfl⟩
      rw [← queryGoalIs]
      have queryFlows : InputsBound
          (before ++ (requestGoals.map (literalGoal (unboundIn bound (namesList arguments)))).flatMap goalUnknowns)
          [queryGoal] := by
        refine .cons (fun x inside => ?_) (.nil _)
        simp only [queryGoalIs, goalInputs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at inside
        obtain ⟨found, outside⟩ := unknowns_literalize _ request inside
        rcases requestRow x found with inClose | bound' | ⟨name, inArguments, notBound, rfl⟩
        · simp at inClose
        · rcases List.mem_append.mp bound' with front | inGoals
          · rcases List.mem_append.mp front with inBefore | literal
            · exact List.mem_append_left _ inBefore
            · obtain ⟨name, member, rfl⟩ := List.mem_map.mp literal
              exact absurd rfl (outside name member)
          · obtain ⟨g, gIn, inG⟩ := List.mem_flatMap.mp inGoals
            exact List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨literalGoal _ g, List.mem_map.mpr ⟨g, gIn, rfl⟩, goalUnknowns_literal_of g inG outside⟩)
        · exact absurd rfl (outside name (mem_unboundIn.mpr ⟨inArguments, notBound⟩))
      obtain ⟨pickFlows, pickNamed⟩ := matchRows_moded arguments rowLowered
        (bound := (before ++ (requestGoals.map (literalGoal (unboundIn bound (namesList arguments)))).flatMap
          goalUnknowns) ++ [queryGoal].flatMap goalUnknowns) fun u inside =>
          List.mem_append_right _ (by simp [queryGoalIs, goalUnknowns, inside])
      have hereFlows : InputsBound before
          (requestGoals.map (literalGoal (unboundIn bound (namesList arguments))) ++ queryGoal :: pickGoals) :=
        literalFlows.append (queryFlows.append pickFlows)
      obtain ⟨laterFlows, lastBound⟩ := goals_moded (fun name inside => List.mem_append_left _ (restsBound name inside))
        flows laterLowered (before ++ (requestGoals.map (literalGoal (unboundIn bound (namesList arguments))) ++
          queryGoal :: pickGoals).flatMap goalUnknowns)
        fun name inside => by
          rcases List.mem_append.mp inside with inBound | inArguments
          · exact List.mem_append_left _ (boundIn name inBound)
          · have here := pickNamed name inArguments
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append] at here ⊢
            tauto
      refine ⟨InputsBound.append hereFlows laterFlows, fun name inside => ?_⟩
      simpa [List.flatMap_append, List.append_assoc] using lastBound name inside
  | bound, _, _, next, _, _, restsBound, .step (premise := premise) (source := source) (target := target) endpoints
      _ _ _ flows, lowered, before, boundIn => by
      simp only [premiseGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨⟨here, middle⟩, hereLowered, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [StepPremises.nextBound_step endpoints] at laterLowered
      rw [premiseGoal_step endpoints] at hereLowered
      simp only [stepGoals, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hereLowered
      obtain ⟨⟨sourceRow, sourceGoals, middle'⟩, sourceLowered, ⟨targetRow, targetGoals, middle''⟩, targetLowered, rfl,
        rfl⟩ := hereLowered
      obtain ⟨sourceFlows, sourceRowBound⟩ := buildRow_moded source sourceLowered
        (bound := before ++ (unboundIn bound (names source)).map labelCode)
        fun name inside => by
          by_cases inBound : name ∈ bound
          · exact List.mem_append_left _ (boundIn name inBound)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨name, mem_unboundIn.mpr ⟨inside, inBound⟩, rfl⟩)
      obtain ⟨askGoal, askGoalIs⟩ : ∃ g : Goal,
          g = .ask stepRelation (literalize (unboundIn bound (names source)) sourceRow) targetRow := ⟨_, rfl⟩
      rw [← askGoalIs]
      have askFlows : ∀ x ∈ goalInputs askGoal,
          x ∈ before ++ (sourceGoals.map (literalGoal (unboundIn bound (names source)))).flatMap goalUnknowns := by
        intro x inside
        simp only [askGoalIs, goalInputs] at inside
        obtain ⟨found, outside⟩ := unknowns_literalize _ sourceRow inside
        rcases List.mem_append.mp (sourceRowBound x found) with front | inGoals
        · rcases List.mem_append.mp front with inBefore | literal
          · exact List.mem_append_left _ inBefore
          · obtain ⟨name, member, rfl⟩ := List.mem_map.mp literal
            exact absurd rfl (outside name member)
        · obtain ⟨g, gIn, inG⟩ := List.mem_flatMap.mp inGoals
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨literalGoal _ g, List.mem_map.mpr ⟨g, gIn, rfl⟩, goalUnknowns_literal_of g inG outside⟩)
      obtain ⟨targetFlows, targetNamed⟩ := matchRow_moded target targetLowered
        (bound := (before ++ (sourceGoals.map (literalGoal (unboundIn bound (names source)))).flatMap goalUnknowns) ++
          goalUnknowns askGoal) fun u inside => List.mem_append_right _ (by simp [askGoalIs, goalUnknowns, inside])
      have hereFlows : InputsBound before (sourceGoals.map (literalGoal (unboundIn bound (names source))) ++
          askGoal :: targetGoals) :=
        InputsBound.append (inputsBound_literal sourceFlows) (.cons askFlows targetFlows)
      obtain ⟨laterFlows, lastBound⟩ := goals_moded (fun name inside => List.mem_append_left _ (restsBound name inside))
        flows laterLowered
        (before ++ (sourceGoals.map (literalGoal (unboundIn bound (names source))) ++
          askGoal :: targetGoals).flatMap goalUnknowns)
        fun name inside => by
          rcases List.mem_append.mp inside with inBound | inTarget
          · exact List.mem_append_left _ (boundIn name inBound)
          · have here := targetNamed name inTarget
            simp only [List.flatMap_append, List.flatMap_cons, List.mem_append] at here ⊢
            tauto
      refine ⟨InputsBound.append hereFlows laterFlows, fun name inside => ?_⟩
      simpa [List.flatMap_append, List.append_assoc] using lastBound name inside
  | bound, _, _, next, _, _, restsBound, .fresh (condition := condition) _ _ flows, lowered, before, boundIn => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨⟨termRow, termGoals, middle⟩, termLowered, rfl⟩, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨termFlows, termRowIn⟩ := requestRow_moded condition.term termLowered
        (before := before ++ (unboundIn bound (condition.varName :: names condition.term)).map labelCode)
        (fun name inside => List.mem_append_left _ (boundIn name inside))
        (fun name inside outside => List.mem_append_right _
          (List.mem_map.mpr ⟨name, mem_unboundIn.mpr ⟨List.mem_cons_of_mem _ inside, outside⟩, rfl⟩))
      have literalFlows : InputsBound before
          (termGoals.map (literalGoal (unboundIn bound (condition.varName :: names condition.term)))) :=
        inputsBound_literal termFlows
      obtain ⟨queryGoal, queryGoalIs⟩ : ∃ g : Goal, g = .query
          { name := 0
            arguments := [literalize (unboundIn bound (condition.varName :: names condition.term))
                (.var (labelCode condition.varName)),
              literalize (unboundIn bound (condition.varName :: names condition.term)) termRow]
            value := symTerm 0 } := ⟨_, rfl⟩
      rw [← queryGoalIs]
      have queryFlows : InputsBound
          (before ++ (termGoals.map (literalGoal (unboundIn bound (condition.varName :: names condition.term)))).flatMap
            goalUnknowns) [queryGoal] := by
        refine .cons (fun x inside => ?_) (.nil _)
        simp only [queryGoalIs, goalInputs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at inside
        rcases inside with inVar | inTerm
        · obtain ⟨found, outside⟩ := unknowns_literalize _ _ inVar
          simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at found
          subst found
          by_cases inBound : condition.varName ∈ bound
          · exact List.mem_append_left _ (boundIn _ inBound)
          · exact absurd rfl (outside _ (mem_unboundIn.mpr ⟨List.mem_cons_self, inBound⟩))
        · obtain ⟨found, outside⟩ := unknowns_literalize _ _ inTerm
          rcases termRowIn x found with bound' | ⟨name, inNames, notBound, rfl⟩
          · rcases List.mem_append.mp bound' with front | inGoals
            · rcases List.mem_append.mp front with inBefore | literal
              · exact List.mem_append_left _ inBefore
              · obtain ⟨name, member, rfl⟩ := List.mem_map.mp literal
                exact absurd rfl (outside name member)
            · obtain ⟨g, gIn, inG⟩ := List.mem_flatMap.mp inGoals
              exact List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨literalGoal _ g, List.mem_map.mpr ⟨g, gIn, rfl⟩, goalUnknowns_literal_of g inG outside⟩)
          · exact absurd rfl (outside name (mem_unboundIn.mpr ⟨List.mem_cons_of_mem _ inNames, notBound⟩))
      obtain ⟨laterFlows, lastBound⟩ := goals_moded restsBound flows laterLowered
        (before ++ (termGoals.map (literalGoal (unboundIn bound (condition.varName :: names condition.term))) ++
          [queryGoal]).flatMap goalUnknowns)
        fun name inside => List.mem_append_left _ (boundIn name inside)
      refine ⟨InputsBound.append (literalFlows.append queryFlows) laterFlows, fun name inside => ?_⟩
      simpa [List.flatMap_append, List.append_assoc] using lastBound name inside
  | boundNames, _, _, next, _, _, restsBound, .forAll (collection := collection) (parameter := parameter)
      (body := premiseBody) _ flows, lowered, before, boundIn => by
      simp only [premiseGoals, premiseGoal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨_, ⟨_, -, rfl⟩, ⟨later, last'⟩, laterLowered, same⟩ := lowered
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have hereFlows : InputsBound before (forAllGoals rests avoid boundNames next collection
          (quantifiedAt rests (bodySites sites collection parameter) boundNames parameter premiseBody)) := by
        unfold forAllGoals
        split
        · rename_i inRests
          refine .cons (fun x inside => ?_) (.nil _)
          simp only [goalInputs, triple, RootRewritesOnTheStep.unknowns_appTerm, Quantified.key,
            Instantiation.unknowns_toTerm, DemandTransformation.unknowns_unknown, unknowns_contextRow,
            List.nil_append, List.mem_append, List.mem_singleton, List.mem_map] at inside
          rcases inside with rfl | ⟨name, nameInside, rfl⟩
          · exact boundIn _ (restsBound _ inRests)
          · exact boundIn name (List.mem_filter.mp nameInside).1
        · refine .cons (fun x inside => ?_) (.cons (fun x inside => ?_) (.nil _))
          · simp only [goalInputs] at inside
            obtain ⟨found, outside⟩ := unknowns_literalize _ _ inside
            simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at found
            subst found
            by_cases inBound : collection ∈ boundNames
            · exact boundIn _ inBound
            · exact absurd rfl (outside _ (mem_unboundIn.mpr ⟨List.mem_singleton_self _, inBound⟩))
          · simp only [goalInputs, triple, RootRewritesOnTheStep.unknowns_appTerm, Quantified.key,
              Instantiation.unknowns_toTerm, DemandTransformation.unknowns_unknown, unknowns_contextRow,
              List.nil_append, List.mem_append, List.mem_singleton, List.mem_map] at inside
            rcases inside with rfl | ⟨name, nameInside, rfl⟩
            · simp [goalUnknowns]
            · exact List.mem_append_left _ (boundIn name (List.mem_filter.mp nameInside).1)
      obtain ⟨laterFlows, lastBound⟩ := goals_moded restsBound flows laterLowered
        (before ++ (forAllGoals rests avoid boundNames next collection
          (quantifiedAt rests (bodySites sites collection parameter) boundNames parameter premiseBody)).flatMap goalUnknowns)
        fun name inside => List.mem_append_left _ (boundIn name inside)
      refine ⟨InputsBound.append hereFlows laterFlows, fun name inside => ?_⟩
      simpa [List.flatMap_append, List.append_assoc] using lastBound name inside

/-- **The clause of a triple of the shape is moded.** -/
theorem tripleClause_moded {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (shape : TripleShape left right premises) (lowered : tripleClause relation left right premises = some c) :
    DemandTransformation.Moded c := by
  simp only [tripleClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, matchGoals, next⟩, inputLowered, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, buildGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at bodyLowered outputLowered ⊢
  obtain ⟨lastNames, flows⟩ := shape.flows
  obtain ⟨matchFlows, leftNamed⟩ := matchRow_moded left inputLowered (bound := unknowns inputRow) fun _ inside => inside
  obtain ⟨premiseFlows, lastBound⟩ := goals_moded (fun name inside => MatchesAndInstances.vectorRests_names left inside) flows bodyLowered
    (unknowns inputRow ++ matchGoals.flatMap goalUnknowns) leftNamed
  obtain ⟨buildFlows, outputBound⟩ := buildRow_moded right outputLowered
    (bound := unknowns inputRow ++ matchGoals.flatMap goalUnknowns ++ body.flatMap goalUnknowns ++
      (rightUnbound left right premises).map labelCode)
    fun name inside => by
      by_cases inLast : name ∈ boundAfter (names left) premises
      · rw [← StepPremises.Flows.last_eq flows] at inLast
        exact List.mem_append_left _ (lastBound name inLast)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨name, mem_unboundIn.mpr ⟨inside, inLast⟩, rfl⟩)
  refine DemandTransformation.moded_of_inputsBound ((matchFlows.append premiseFlows).append ?_) fun x inside => ?_
  · simpa [List.flatMap_append, List.append_assoc] using inputsBound_literal buildFlows
  · obtain ⟨found, outside⟩ := unknowns_literalize _ outputRow inside
    have here := outputBound x found
    simp only [List.flatMap_append, List.mem_append] at here ⊢
    rcases here with ((((inInput | inMatch) | inBody) | literal) | inBuild)
    · exact .inl inInput
    · exact .inr (.inl (.inl inMatch))
    · exact .inr (.inl (.inr inBody))
    · obtain ⟨name, member, rfl⟩ := List.mem_map.mp literal
      exact absurd rfl (outside name member)
    · obtain ⟨g, gIn, inG⟩ := List.mem_flatMap.mp inBuild
      exact .inr (.inr (List.mem_flatMap.mpr
        ⟨literalGoal _ g, List.mem_map.mpr ⟨g, gIn, rfl⟩, goalUnknowns_literal_of g inG outside⟩))

/-- The goals choosing names read nothing. -/
theorem freeGoals_inputsBound {left right : Pattern} (before : List ℕ) : InputsBound before (freeGoals left right) := by
  unfold freeGoals
  induction freeNames left right generalizing before with
  | nil => exact .nil _
  | cons name names ih =>
      refine .cons (fun x inside => ?_) (ih _)
      unfold freeGoal at inside
      split at inside <;> simp [goalInputs, DataClauses.unitTerm, RootRewritesOnTheStep.symTerm,
        RuleSyntax.Machines.unknowns] at inside

/-- The goals choosing names bind them. -/
theorem freeGoals_bind {left right : Pattern} {name : String} (free : name ∈ freeNames left right) :
    labelCode name ∈ (freeGoals left right).flatMap goalUnknowns := by
  refine List.mem_flatMap.mpr ⟨freeGoal left name, List.mem_map.mpr ⟨name, free, rfl⟩, ?_⟩
  unfold freeGoal
  split <;> simp [goalUnknowns, DemandTransformation.unknowns_unknown]

/-- **The converse clause of a triple of the shape is moded.** -/
theorem converseClause_moded {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (shape : TripleShape left right premises)
    (lowered : converseClause relation left right premises = some c) : DemandTransformation.Moded c := by
  simp only [converseClause, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, buildGoals, next⟩, inputLowered, inverse, inverseFound, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, leftGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at bodyLowered outputLowered ⊢
  obtain ⟨lastNames, flows⟩ := shape.flows
  obtain ⟨inverseFlows, rightNamed⟩ := Instantiation.buildRow_converses right inputLowered inverseFound
    (bound := unknowns (literalize (rightUnbound left right premises) inputRow) ++
      (rightUnbound left right premises).map labelCode) fun u inside => by
      by_cases isLiteral : ∃ name ∈ rightUnbound left right premises, labelCode name = u
      · obtain ⟨name, member, rfl⟩ := isLiteral
        exact List.mem_append_right _ (List.mem_map.mpr ⟨name, member, rfl⟩)
      · simp only [not_exists, not_and] at isLiteral
        exact List.mem_append_left _ (mem_unknowns_literalize_of inputRow inside isLiteral)
  have literalFlows := inputsBound_literal inverseFlows
  set readBack := unknowns (literalize (rightUnbound left right premises) inputRow) ++
    (inverse.map (literalGoal (rightUnbound left right premises))).flatMap goalUnknowns with readBackIs
  have leftBound : ∀ name ∈ names left, labelCode name ∈ readBack ++ (freeGoals left right).flatMap goalUnknowns := by
    intro name inLeft
    by_cases inRight : name ∈ names right
    · have notLiteral : ∀ other ∈ rightUnbound left right premises, labelCode other ≠ labelCode name :=
        fun other member same => not_mem_left_of_rightUnbound member (labelCode_injective same ▸ inLeft)
      refine List.mem_append_left _ ?_
      rcases List.mem_append.mp (rightNamed name inRight) with front | inInverse
      · rcases List.mem_append.mp front with inRow | literal
        · exact List.mem_append_left _ inRow
        · obtain ⟨other, member, same⟩ := List.mem_map.mp literal
          exact absurd same (notLiteral other member)
      · obtain ⟨g, gIn, inG⟩ := List.mem_flatMap.mp inInverse
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨literalGoal _ g, List.mem_map.mpr ⟨g, gIn, rfl⟩, goalUnknowns_literal_of g inG notLiteral⟩)
    · exact List.mem_append_right _ (freeGoals_bind (mem_freeNames.mpr ⟨inLeft, inRight⟩))
  obtain ⟨premiseFlows, lastBound⟩ := goals_moded (fun name inside => MatchesAndInstances.vectorRests_names left inside) flows bodyLowered
    (readBack ++ (freeGoals left right).flatMap goalUnknowns) leftBound
  obtain ⟨leftFlows, outputBound⟩ := matchRow_readBack left outputLowered
    (bound := readBack ++ (freeGoals left right).flatMap goalUnknowns ++ body.flatMap goalUnknowns)
    fun name inside => lastBound name (Flows.bound_last flows name inside)
  have combined : InputsBound (unknowns (literalize (rightUnbound left right premises) inputRow))
      (inverse.map (literalGoal (rightUnbound left right premises)) ++ freeGoals left right ++ body ++
        invertGoals leftGoals) := by
    refine ((literalFlows.append (freeGoals_inputsBound _)).append ?_).append ?_
    · simpa [readBackIs, List.flatMap_append, List.append_assoc] using premiseFlows
    · simpa [readBackIs, List.flatMap_append, List.append_assoc] using leftFlows
  refine DemandTransformation.moded_of_inputsBound combined fun x inside => ?_
  · have here := outputBound x inside
    simp only [readBackIs, List.flatMap_append, List.mem_append, mem_invertGoals_unknowns] at here ⊢
    tauto

/-! ## The clauses of quantified premises -/

theorem premiseQuantified_step {rests : List String} {sites : Pattern} {bound : List String} {premise : Premise}
    {source target : Pattern} (endpoints : stepEndpoints premise = some (source, target)) :
    premiseQuantified rests sites bound premise = [] := by
  cases premise <;> simp_all [stepEndpoints, premiseQuantified]

/-- **Every quantified premise's body flows** from its parameter and the names bound before it. -/
theorem quantified_flows {settled : List String} {bags : List (String × CollType)} {sites : Pattern} :
    ∀ {rests bound last : List String} {premises : List Premise}, (∀ name ∈ rests, name ∈ bound) →
      Flows settled bags bound premises last → ∀ q ∈ premisesQuantified rests sites bound premises,
        (∀ name ∈ q.rests, name ∈ q.parameter :: q.context) ∧
          ∃ settled' bags' inner, Flows settled' bags' (q.parameter :: q.context) [q.body] inner
  | _, _, _, _, _, .nil, q, inside => by simp [premisesQuantified] at inside
  | _, _, _, _, restsBound, .query _ flows, q, inside =>
      quantified_flows (fun name member => List.mem_append_left _ (restsBound name member)) flows q inside
  | _, _, _, _, restsBound, .step endpoints _ _ _ flows, q, inside => by
      rw [premisesQuantified_cons, premiseQuantified_step endpoints, List.nil_append,
        StepPremises.nextBound_step endpoints] at inside
      exact quantified_flows (fun name member => List.mem_append_left _ (restsBound name member)) flows q inside
  | _, _, _, _, restsBound, .fresh _ _ flows, q, inside => quantified_flows restsBound flows q inside
  | rests, bound, _, _, restsBound, .forAll (parameter := parameter) bodyFlows flows, q, inside => by
      rw [premisesQuantified_cons] at inside
      simp only [premiseQuantified, List.cons_append, List.mem_cons, List.mem_append] at inside
      rcases inside with rfl | inBody | inLater
      · refine ⟨fun name member => ?_, _, _, _, bodyFlows⟩
        simp only [quantifiedAt, List.mem_filter, decide_eq_true_eq] at member
        exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨restsBound name member.1, by simpa using member.2⟩)
      · exact quantified_flows (rests := rests.filter (· ≠ parameter))
          (fun name member => mem_scopeOf.mpr (.inr (restsBound name (List.mem_filter.mp member).1))) bodyFlows q
          (by simpa [premisesQuantified] using inBody)
      · exact quantified_flows restsBound flows q inLater

/-- **The clauses of a quantified premise are moded** when its body flows from its parameter and its context. -/
theorem quantified_moded {settled : List String} {bags : List (String × CollType)} {q : Quantified}
    (restsIn : ∀ name ∈ q.rests, name ∈ q.parameter :: q.context)
    {inner : List String} (flows : Flows settled bags (q.parameter :: q.context) [q.body] inner)
    {cs : List Clause} (lowered : q.clauses = some cs) : ∀ c ∈ cs, DemandTransformation.Moded c := by
  simp only [Quantified.clauses, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨bodyGoals, bodyNext⟩, bodyLowered, rfl⟩ := lowered
  intro c inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact DemandTransformation.moded_of_inputsBound (.nil _) fun x inside => by
      simp [Quantified.nilClause] at inside
  · have inputIs : unknowns (q.consClause bodyGoals).input =
        labelCode q.parameter :: listUnknown q.avoid 0 :: q.context.map labelCode := by
      simp [Quantified.consClause, triple, Quantified.key, Instantiation.unknowns_toTerm, unknowns_contextRow]
    obtain ⟨bodyFlows, -⟩ := goals_moded restsIn flows (premiseGoals_single bodyLowered)
      (unknowns (q.consClause bodyGoals).input) fun name inside => by
        rw [inputIs]
        rcases List.mem_cons.mp inside with rfl | inContext
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem inContext))
    refine DemandTransformation.moded_of_inputsBound ?_ fun x inside => by simp [Quantified.consClause] at inside
    refine bodyFlows.append (.cons (fun x inside => ?_) (.nil _))
    refine List.mem_append_left _ ?_
    rw [inputIs]
    simp only [goalInputs, triple, RootRewritesOnTheStep.unknowns_appTerm, Quantified.key,
      Instantiation.unknowns_toTerm, DemandTransformation.unknowns_unknown, unknowns_contextRow, List.nil_append,
      List.mem_append, List.mem_singleton] at inside
    rcases inside with rfl | inContext
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inContext)

theorem quantified_relation {q : Quantified} {cs : List Clause} (lowered : q.clauses = some cs) :
    ∀ c ∈ cs, c.relation = forAllRelation := by
  simp only [Quantified.clauses, Option.map_eq_some_iff] at lowered
  obtain ⟨_, -, rfl⟩ := lowered
  intro c inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl <;> rfl

/-- **The clauses of a triple's quantified premises.** -/
def quantifiedClauses (left : Pattern) (premises : List Premise) : List Clause :=
  (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises).flatMap
    fun q => q.clauses.getD []

theorem quantifiedClauses_present {program : List Clause} {left : Pattern} {premises : List Premise}
    (included : ∀ c ∈ quantifiedClauses left premises, c ∈ program) :
    QuantifiedPresent program
      (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises) :=
  fun q inside cs clausesAre c member =>
    included c (List.mem_flatMap.mpr ⟨q, inside, by rw [clausesAre]; exact member⟩)

theorem quantifiedClauses_origin {left : Pattern} {premises : List Premise} {c : Clause}
    (inside : c ∈ quantifiedClauses left premises) :
    ∃ q ∈ premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises,
      ∃ cs, q.clauses = some cs ∧ c ∈ cs := by
  obtain ⟨q, qIn, member⟩ := List.mem_flatMap.mp inside
  cases clausesAre : q.clauses with
  | none =>
      rw [clausesAre] at member
      exact absurd member List.not_mem_nil
  | some cs =>
      rw [clausesAre] at member
      exact ⟨q, qIn, cs, clausesAre, member⟩

theorem quantifiedClauses_moded {left right : Pattern} {premises : List Premise}
    (shape : TripleShape left right premises) :
    ∀ c ∈ quantifiedClauses left premises, DemandTransformation.Moded c := by
  obtain ⟨last, flows⟩ := shape.flows
  intro c inside
  obtain ⟨q, qIn, cs, clausesAre, member⟩ := quantifiedClauses_origin inside
  obtain ⟨restsIn, settled', bags', inner, bodyFlows⟩ :=
    quantified_flows (fun name inside => MatchesAndInstances.vectorRests_names left inside) flows q qIn
  exact quantified_moded restsIn bodyFlows clausesAre c member

/-- **The clauses of rules' quantified premises**: each quantified premise's own clauses. -/
def quantifiedPremiseClauses (rules : List RewriteRule) : List Clause :=
  rules.flatMap fun rule => quantifiedClauses rule.left rule.premises

theorem quantifiedPremiseClauses_relation {rules : List RewriteRule} {c : Clause}
    (inside : c ∈ quantifiedPremiseClauses rules) :
    (∃ rule ∈ rules, c ∈ quantifiedClauses rule.left rule.premises) ∧ c.relation = forAllRelation := by
  obtain ⟨rule, ruleIn, member⟩ := List.mem_flatMap.mp inside
  obtain ⟨q, -, cs, clausesAre, cIn⟩ := quantifiedClauses_origin member
  exact ⟨⟨rule, ruleIn, member⟩, quantified_relation clausesAre c cIn⟩

/-! ## A left side read at its capture depths

A left side whose free-variable occurrences sit off their capture depths is read as the reference reads it
(`ReferenceStep.captureReading`): the clause matches each such occurrence under a fresh name
(`StepPremises.readLeft`), and a goal relates the fresh name to the value of its metavariable (`readGoal`). An
occurrence below its capture holds the value lifted across the binders between them, so the value is the occurrence
lowered across them (`ScopeClauses.lower_iff`); an occurrence above its capture reads nothing, so its goal asks a bound
that never holds (`ScopeClauses.atMost_sound`). A left side with no such occurrence has the triple's clause. -/

section ReadTriple

open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureReading)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (BindingsExtends)

/-- The row of a name's value, as the match of a left side reads it: a vector rest's list as a vector, any other
name's unknown. -/
def nameRow (rests : List String) (name : String) : Tm :=
  if name ∈ rests then OrderedRows.vectorTerm (.var (labelCode name)) else .var (labelCode name)

theorem lower?_fvar (rests : List String) (name : String) : lower? rests (.fvar name) = some (nameRow rests name) := by
  simp [lower?, nameRow]

theorem inst_nameRow {rests : List String} {θ : ℕ → Expr} {witness : Bindings} {name : String}
    (holds : Holds rests θ witness name) : inst θ (nameRow rests name) = encode (lookupOrFvar witness name) :=
  inst_lower (.fvar name) (lower?_fvar rests name) fun other inside => by
    simp only [names, List.mem_singleton] at inside
    subst inside
    exact holds

theorem find?_append_of_absent {first second : Bindings} {name : String} (absent : ∀ value, (name, value) ∉ first) :
    (first ++ second).find? (·.1 == name) = second.find? (·.1 == name) := by
  have nothing : first.find? (·.1 == name) = none := List.find?_eq_none.mpr fun entry inside same => absent entry.2 (by
    have equal : entry.1 = name := by simpa using same
    rw [← equal]
    exact inside)
  simp [List.find?_append, nothing]

theorem lookupOrFvar_append_of_absent {first second : Bindings} {name : String}
    (absent : ∀ value, (name, value) ∉ first) : lookupOrFvar (first ++ second) name = lookupOrFvar second name := by
  simp only [lookupOrFvar, applyBindings, find?_append_of_absent absent]

theorem lookupOrFvar_of_find? {bindings : Bindings} {name key : String} {value : Pattern}
    (found : bindings.find? (·.1 == name) = some (key, value)) : lookupOrFvar bindings name = value := by
  simp only [lookupOrFvar, applyBindings, found]

theorem lookupOrFvar_append_of_fvar {first second : Bindings} {name : String}
    (outside : lookupOrFvar second name = .fvar name) :
    lookupOrFvar (first ++ second) name = lookupOrFvar first name := by
  cases found : first.find? (·.1 == name) with
  | none =>
      have absent : ∀ value, (name, value) ∉ first := fun value inside => by
        have refused := List.find?_eq_none.mp found _ inside
        simp at refused
      rw [lookupOrFvar_append_of_absent absent, outside]
      simp only [lookupOrFvar, applyBindings, found]
  | some entry =>
      obtain ⟨key, value⟩ := entry
      rw [lookupOrFvar_of_find? found]
      simp only [lookupOrFvar, applyBindings, List.find?_append, found, Option.some_or]

/-- Bindings whose values a witness's lookups give, at names the witness binds, are extended by the witness. -/
theorem extends_of_valued {found witness : Bindings} (valued : BindingsValued found (lookupOrFvar witness))
    (keyed : ∀ x v, (x, v) ∈ found → ∃ w, witness.find? (·.1 == x) = some (x, w)) :
    BindingsExtends found witness := by
  intro x v present
  have inside := List.mem_of_find?_eq_some present
  obtain ⟨w, located⟩ := keyed x v inside
  rw [located, valued x v inside, lookupOrFvar_of_find? located]

/-- **What a premise states is kept by bindings of other names**, which it neither sees nor mentions. -/
theorem premiseHolds_append {S : Pattern → Pattern → Prop} {sites : Pattern} {good : Bindings → Prop}
    {visible : List String} {extra bindings : Bindings} {premise : Premise}
    (outside : ∀ x v, (x, v) ∈ extra → x ∉ visible ∧ x ∉ premiseNamesOf premise)
    (holds : StepPremises.PremiseHolds relEnv language S sites good visible bindings premise) :
    StepPremises.PremiseHolds relEnv language S sites good visible (extra ++ bindings) premise := by
  have restricted : restrict (extra ++ bindings) visible = restrict bindings visible := by
    simp only [restrict, List.filter_append]
    rw [List.filter_eq_nil_iff.mpr fun entry inside => by simpa using (outside entry.1 entry.2 inside).1,
      List.nil_append]
  have looked : ∀ name ∈ premiseNamesOf premise, lookupOrFvar (extra ++ bindings) name = lookupOrFvar bindings name :=
    fun name named => lookupOrFvar_append_of_absent fun v inside => (outside name v inside).2 named
  have seen : ∀ name ∈ visible, lookupOrFvar (extra ++ bindings) name = lookupOrFvar bindings name :=
    fun name inVisible => lookupOrFvar_append_of_absent fun v inside => (outside name v inside).1 inVisible
  cases premise with
  | relationQuery relation arguments =>
      obtain ⟨row, rowIn, found, matched, valued⟩ := holds
      refine ⟨row, by rw [restricted]; exact rowIn, found, matched, fun x v inside => ?_⟩
      rw [looked x ((MatchesAndInstances.matchList_functional arguments matched).2 x v inside)]
      exact valued x v inside
  | freshness condition =>
      show StepPremises.FreshHolds _ condition
      rw [restricted]
      exact holds
  | congruence source target =>
      obtain ⟨instantiated, built, candidate, stepped, found, matched, valued⟩ := holds
      refine ⟨instantiated, by rw [restricted]; exact built, candidate, stepped, found, matched, fun x v inside => ?_⟩
      rw [looked x (List.mem_append_right _ ((MatchesAndInstances.match_functional target matched).2 x v inside))]
      exact valued x v inside
  | scopedStep step =>
      obtain ⟨instantiated, built, candidate, stepped, found, matched, valued⟩ := holds
      refine ⟨instantiated, by rw [restricted]; exact built, candidate, stepped, found, matched, fun x v inside => ?_⟩
      rw [looked x (List.mem_append_right _ ((MatchesAndInstances.match_functional step.target matched).2 x v inside))]
      exact valued x v inside
  | forAll collection parameter body =>
      obtain ⟨kind, elements, collected, each⟩ := holds
      refine ⟨kind, elements, by rw [restricted]; exact collected, fun element inside => ?_⟩
      obtain ⟨result, isGood, agree, bodyHolds⟩ := each element inside
      refine ⟨result, isGood, fun name named => ?_, bodyHolds⟩
      rw [agree name named, StepPremises.lookupOrFvar_bindParameter, StepPremises.lookupOrFvar_bindParameter]
      by_cases same : name = parameter
      · rw [ite_eq_left same, ite_eq_left same]
      · rw [ite_eq_right same, ite_eq_right same]
        exact (seen name ((List.mem_cons.mp named).resolve_left same)).symm

/-- **What premises state is kept by bindings of other names**, which none of them sees or mentions. -/
theorem hold_append {S : Pattern → Pattern → Prop} {sites : Pattern} {good : Bindings → Prop}
    {extra bindings : Bindings} :
    ∀ {bound : List String} {premises : List Premise},
      (∀ x v, (x, v) ∈ extra → x ∉ bound ∧ x ∉ premiseNames premises) →
      Hold relEnv language S sites good bindings bound premises →
      Hold relEnv language S sites good (extra ++ bindings) bound premises
  | _, [], _, _ => trivial
  | _, premise :: _, outside, held => by
      have apart : ∀ x v, (x, v) ∈ extra → x ∉ premiseNamesOf premise ∧ x ∉ premiseNames _ := fun x v inside => by
        have named := (outside x v inside).2
        simp only [premiseNames, List.flatMap_cons, List.mem_append, not_or] at named
        exact named
      exact ⟨premiseHolds_append (fun x v inside => ⟨(outside x v inside).1, (apart x v inside).1⟩) held.1,
        hold_append (fun x v inside => ⟨fun inNext => (mem_nextBound inNext).elim (outside x v inside).1
          (apart x v inside).1, (apart x v inside).2⟩) held.2⟩

theorem inputsBound_of_inputs : ∀ {bound : List ℕ} {goals : List Goal},
    (∀ g ∈ goals, ∀ x ∈ goalInputs g, x ∈ bound) → InputsBound bound goals
  | bound, [], _ => .nil bound
  | _, g :: _, inside => .cons (inside g List.mem_cons_self) (inputsBound_of_inputs fun g' member x inX =>
      List.mem_append_left _ (inside g' (List.mem_cons_of_mem _ member) x inX))

theorem mem_names_of_offPairs {left : Pattern} {pair : String × ℕ} (inside : pair ∈ StepPremises.offPairs left) :
    pair.1 ∈ names left := by
  obtain ⟨entry, member, -, -, rfl⟩ := StepPremises.mem_offPairs.mp inside
  rw [StepPremises.names_eq_occurrences (StepPremises.captureAt left) .left [] 0 left]
  exact List.mem_map.mpr ⟨entry, member, StepPremises.entryName_self entry⟩

/-- **The goal reading a left occurrence off its capture depth**, under its fresh name: at or below its capture the
value of its metavariable is the occurrence lowered across the binders between them; above it, a bound that never
holds. -/
def readGoal (rests : List String) (left : Pattern) (avoid : List String) (pair : String × ℕ) : Goal :=
  if StepPremises.captureAt left pair.1 ≤ pair.2 then
    .ask ScopeClauses.lowerRelation
      (triple (RootRewritesOnTheStep.numeralTerm 0)
        (RootRewritesOnTheStep.numeralTerm (pair.2 - StepPremises.captureAt left pair.1))
        (.var (labelCode (StepPremises.readName avoid pair.1 pair.2))))
      (nameRow rests pair.1)
  else
    .ask ScopeClauses.atMostRelation
      (appTerm (RootRewritesOnTheStep.numeralTerm (StepPremises.captureAt left pair.1))
        (RootRewritesOnTheStep.numeralTerm pair.2)) (symTerm 0)

/-- The names a triple read at its capture depths mentions: those of its read left side, then the triple's. -/
def readNames (left right : Pattern) (premises : List Premise) : List String :=
  names (StepPremises.readLeft left (tripleNames left right premises)) ++ tripleNames left right premises

/-- **The clause of a triple read at its capture depths.** A left side with every free-variable occurrence at its
capture depth has the triple's clause. Otherwise the clause matches the read left side, whose occurrences off their
capture depths carry fresh names, and reads each fresh name against its metavariable before the premises' goals. -/
def readTriple (relation : ℕ) (left right : Pattern) (premises : List Premise) : Option Clause :=
  if StepPremises.offPairs left = [] then tripleClause relation left right premises
  else
    (matchRow (vectorRests left) (readNames left right premises) 0
        (StepPremises.readLeft left (tripleNames left right premises))).bind fun matched =>
      (premiseGoals (vectorRests left) (readNames left right premises) (captureSitesOf left premises)
          (names left) matched.2.2 premises).bind fun body =>
        (buildRow (vectorRests left) (readNames left right premises) (captureSitesOf left premises) 0 body.2
            right).map fun built =>
          { relation, input := matched.1, output := literalize (rightUnbound left right premises) built.1,
            body := matched.2.1 ++
              (StepPremises.offPairs left).map (readGoal (vectorRests left) left (tripleNames left right premises)) ++
              body.1 ++ built.2.1.map (literalGoal (rightUnbound left right premises)) }

/-- A left side with no occurrence off its capture depth is read by the triple's clause. -/
theorem readTriple_of_offPairs {relation : ℕ} {left right : Pattern} {premises : List Premise}
    (off : StepPremises.offPairs left = []) :
    readTriple relation left right premises = tripleClause relation left right premises := by
  rw [readTriple, ite_eq_left off]

theorem readTriple_relation {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (lowered : readTriple relation left right premises = some c) : c.relation = relation := by
  unfold readTriple at lowered
  split at lowered
  · exact tripleClause_relation lowered
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
    obtain ⟨_, _, _, _, _, _, rfl⟩ := lowered
    rfl

theorem readTriple_moded {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (shape : TripleShape left right premises) (lowered : readTriple relation left right premises = some c) :
    DemandTransformation.Moded c := by
  unfold readTriple at lowered
  split at lowered
  · exact tripleClause_moded shape lowered
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, matchGoals, next⟩, inputLowered, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, buildGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at bodyLowered outputLowered ⊢
  obtain ⟨lastNames, flows⟩ := shape.flows
  obtain ⟨matchFlows, leftNamed⟩ := matchRow_moded _ inputLowered (bound := unknowns inputRow) fun _ inside => inside
  have readFlows : InputsBound (unknowns inputRow ++ matchGoals.flatMap goalUnknowns)
      ((StepPremises.offPairs left).map (readGoal (vectorRests left) left (tripleNames left right premises))) := by
    refine inputsBound_of_inputs fun g inside x inX => ?_
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inside
    unfold readGoal at inX
    split at inX
    · simp only [goalInputs, triple, RootRewritesOnTheStep.unknowns_appTerm,
        RootRewritesOnTheStep.unknowns_numeralTerm, DemandTransformation.unknowns_unknown, List.nil_append,
        List.mem_singleton] at inX
      subst inX
      exact leftNamed _ (StepPremises.readName_mem_names member)
    · simp [goalInputs] at inX
  have grow : ∀ u ∈ unknowns inputRow ++ matchGoals.flatMap goalUnknowns, u ∈ unknowns inputRow ++
      (matchGoals ++ (StepPremises.offPairs left).map
        (readGoal (vectorRests left) left (tripleNames left right premises))).flatMap goalUnknowns := by
    intro u inside
    simp only [List.flatMap_append, List.mem_append] at inside ⊢
    tauto
  obtain ⟨premiseFlows, lastBound⟩ := goals_moded (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    flows bodyLowered
    (unknowns inputRow ++ (matchGoals ++ (StepPremises.offPairs left).map
      (readGoal (vectorRests left) left (tripleNames left right premises))).flatMap goalUnknowns)
    fun name inside => grow _ (leftNamed name (StepPremises.mem_names_readLeft_of_mem inside))
  obtain ⟨buildFlows, outputBound⟩ := buildRow_moded right outputLowered
    (bound := unknowns inputRow ++ (matchGoals ++ (StepPremises.offPairs left).map
      (readGoal (vectorRests left) left (tripleNames left right premises))).flatMap goalUnknowns ++
        body.flatMap goalUnknowns ++ (rightUnbound left right premises).map labelCode)
    fun name inside => by
      by_cases inLast : name ∈ boundAfter (names left) premises
      · rw [← StepPremises.Flows.last_eq flows] at inLast
        exact List.mem_append_left _ (lastBound name inLast)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨name, mem_unboundIn.mpr ⟨inside, inLast⟩, rfl⟩)
  refine DemandTransformation.moded_of_inputsBound (((matchFlows.append readFlows).append premiseFlows).append ?_)
    fun x inside => ?_
  · simpa [List.flatMap_append, List.append_assoc] using inputsBound_literal buildFlows
  · obtain ⟨found, outside⟩ := unknowns_literalize _ outputRow inside
    have here := outputBound x found
    have literalOut : x ∉ (rightUnbound left right premises).map labelCode := fun literal => by
      obtain ⟨name, member, rfl⟩ := List.mem_map.mp literal
      exact absurd rfl (outside name member)
    have buildIn : x ∈ buildGoals.flatMap goalUnknowns →
        x ∈ (buildGoals.map (literalGoal (rightUnbound left right premises))).flatMap goalUnknowns :=
      fun inBuild => by
        obtain ⟨g, gIn, inG⟩ := List.mem_flatMap.mp inBuild
        exact List.mem_flatMap.mpr
          ⟨literalGoal _ g, List.mem_map.mpr ⟨g, gIn, rfl⟩, goalUnknowns_literal_of g inG outside⟩
    simp only [List.flatMap_append, List.mem_append] at here ⊢
    tauto

/-- **The left side and the premises of an instance of a read clause whose goals hold**: the source is read at the
left side's capture depths, and the premises have witnesses, under bindings the instantiation determines. -/
theorem readMatched_sound (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program)
    {left right : Pattern} {premises : List Premise} (shape : TripleShape left right premises)
    (rests : StepPremises.restsAtCapture left = true)
    {next middle : ℕ} {inputRow : Tm} {matchGoals body : List Goal}
    (inputLowered : matchRow (vectorRests left) (readNames left right premises) 0
      (StepPremises.readLeft left (tripleNames left right premises)) = some (inputRow, matchGoals, next))
    (bodyLowered : premiseGoals (vectorRests left) (readNames left right premises)
      (captureSitesOf left premises) (names left) next premises = some (body, middle))
    {D : ℕ → Expr → Expr → Prop}
    (lift : ∀ r x y, D r x y → Derives (premiseRelations relEnv language) program r x y)
    (unfold : Unfolds (premiseRelations relEnv language) program D)
    (steps : ∀ (u : Pattern) (w : Expr), D stepRelation (encode u) w → ∃ v, w = encode v ∧ Step relEnv language u v)
    {θ : ℕ → Expr} {s : Pattern} (input : inst θ inputRow = encode s)
    (matchHold : ∀ g ∈ matchGoals, goalHolds (premiseRelations relEnv language) D θ g)
    (readHold : ∀ g ∈ (StepPremises.offPairs left).map
        (readGoal (vectorRests left) left (tripleNames left right premises)),
      goalHolds (premiseRelations relEnv language) D θ g)
    (bodyHold : ∀ g ∈ body, goalHolds (premiseRelations relEnv language) D θ g) :
    ∃ larger initial final witnesses,
      (∀ name ∈ boundAfter (names left) premises, Holds (vectorRests left) θ larger name) ∧
      initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s ∧
      PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
      ∀ name, lookupOrFvar final name =
        if name ∈ boundAfter (names left) premises then lookupOrFvar larger name else .fvar name := by
  obtain ⟨captured, matching⟩ := matchRow_sound collections.sound _ inputLowered input
    fun g inside => DemandTransformation.goalHolds_mono lift (matchHold g inside)
  obtain ⟨last, flows⟩ := shape.flows
  obtain ⟨witness, holds⟩ := exists_witness (rests := vectorRests left) (θ := θ) (names left)
    fun name inside => captured name (StepPremises.mem_names_readLeft_of_mem inside)
  obtain ⟨larger, largerHolds, hold⟩ := goals_sound collections build forAlls lift unfold steps
    (fun name inside => MatchesAndInstances.vectorRests_names left inside) flows bodyLowered bodyHold witness holds
  have leftHolds : ∀ name ∈ names left, Holds (vectorRests left) θ larger name :=
    fun name inside => largerHolds name (Flows.bound_last flows name inside)
  obtain ⟨extra, extraHolds, extraKeys⟩ := exists_witness_keys (rests := vectorRests left) (θ := θ)
    ((StepPremises.offPairs left).map fun pair => StepPremises.readName (tripleNames left right premises) pair.1 pair.2)
    fun name inside => by
      obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inside
      exact captured _ (StepPremises.readName_mem_names member)
  have fresh : ∀ {name : String}, name ∈ names left → ∀ pair : String × ℕ,
      StepPremises.readName (tripleNames left right premises) pair.1 pair.2 ≠ name := fun inside pair same =>
    StepPremises.readName_not_mem _ pair.1 pair.2 (by rw [same]; simp [tripleNames, inside])
  have leftAgree : ∀ name ∈ names left,
      lookupOrFvar (extra ++ restrict larger (names left)) name = lookupOrFvar larger name := fun name inside => by
    rw [lookupOrFvar_append_of_absent fun v member => ?_, StepPremises.lookupOrFvar_restrict, ite_eq_left inside]
    obtain ⟨pair, -, same⟩ := List.mem_map.mp (extraKeys name v member)
    exact fresh inside pair same
  have readAgree : ∀ pair : String × ℕ,
      lookupOrFvar (extra ++ restrict larger (names left))
          (StepPremises.readName (tripleNames left right premises) pair.1 pair.2) =
        lookupOrFvar extra (StepPremises.readName (tripleNames left right premises) pair.1 pair.2) := fun pair => by
    refine lookupOrFvar_append_of_fvar ?_
    rw [StepPremises.lookupOrFvar_restrict, ite_eq_right fun inside => fresh inside pair rfl]
  have jointHolds : ∀ name ∈ names (StepPremises.readLeft left (tripleNames left right premises)),
      Holds (vectorRests left) θ (extra ++ restrict larger (names left)) name := fun name inside => by
    rcases StepPremises.mem_names_readLeft inside with inLeft | ⟨pair, member, rfl⟩
    · exact holds_of_agree (leftHolds name inLeft) (leftAgree name inLeft)
    · exact holds_of_agree (extraHolds _ (List.mem_map.mpr ⟨pair, member, rfl⟩)) (readAgree pair)
  obtain ⟨found, matchedRead, foundValued, -⟩ := matching _ jointHolds
  have reads : ∀ pair ∈ StepPremises.offPairs left, StepPremises.captureAt left pair.1 ≤ pair.2 ∧
      lookupOrFvar (extra ++ restrict larger (names left))
          (StepPremises.readName (tripleNames left right premises) pair.1 pair.2) =
        liftBVars 0 (pair.2 - StepPremises.captureAt left pair.1)
          (lookupOrFvar (extra ++ restrict larger (names left)) pair.1) := by
    intro pair member
    have held := readHold _ (List.mem_map.mpr ⟨pair, member, rfl⟩)
    unfold readGoal at held
    split at held
    · rename_i below
      refine ⟨below, ?_⟩
      have readHolds := jointHolds _ (StepPremises.readName_mem_names (avoid := tripleNames left right premises) member)
      unfold OrderedRows.Holds at readHolds
      rw [ite_eq_right fun inRests => fresh (MatchesAndInstances.vectorRests_names left inRests) pair rfl] at readHolds
      simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_numeralTerm,
        DemandTransformation.inst_unknown, readHolds,
        inst_nameRow (jointHolds _ (StepPremises.mem_names_readLeft_of_mem (mem_names_of_offPairs member)))] at held
      obtain ⟨lowered, loweredIs, same⟩ := (ScopeClauses.lower_iff build.lowers 0 _ _).mp (lift _ _ _ held)
      rw [← encode_injective same] at loweredIs
      exact (Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?_eq_some_iff.mp loweredIs).symm
    · rename_i above
      simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_numeralTerm] at held
      obtain ⟨depth, derived⟩ := lift _ _ _ held
      exact absurd (ScopeClauses.atMost_sound build.scope depth _ _ _ derived) above
  obtain ⟨initial, matched, initialValued⟩ := StepPremises.read_sound rests reads matchedRead foundValued
  obtain ⟨covered, -, -⟩ := ReferenceRestMatching.matchPatternReading_binds
    (ReferenceRestMatching.captureReading_preservesClosedCollections left) left matched
  obtain ⟨-, facts⟩ := StepPremises.reading_facts (StepPremises.captureReading_keeps left) left s [] 0 initial matched
  have settled : Settled larger (vectorRests left) := fun rest inside =>
    holds_settled (leftHolds rest (MatchesAndInstances.vectorRests_names left inside)) inside
  obtain ⟨final, witnesses, passed, finalCovered, finalKeys, finalValued⟩ :=
    StepPremises.premises_complete larger settled
      (fun rest inside => MatchesAndInstances.vectorRests_names left inside) flows covered
      (fun x v inside => (facts x v inside).1)
      (fun x v inside => (initialValued x v inside).trans (leftAgree x (facts x v inside).1)) hold
  rw [← StepPremises.Flows.last_eq flows]
  exact ⟨larger, initial, final, witnesses, largerHolds, matched, passed, fun name =>
    (StepPremises.lookupOrFvar_point finalKeys (fun _ member => lookup_of_valued finalValued finalCovered member)
      name).trans (StepPremises.lookupOrFvar_restrict larger last name)⟩

/-- **An instance of a read clause is an instance of the triple, read at its capture depths, that closes its
splices**, at every term. -/
theorem readTriple_sound (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program) {relation : ℕ} {left right : Pattern} {premises : List Premise} {c : Clause}
    (shape : TripleShape left right premises) (rests : StepPremises.restsAtCapture left = true)
    (lowered : readTriple relation left right premises = some c)
    {D : ℕ → Expr → Expr → Prop}
    (lift : ∀ r x y, D r x y → Derives (premiseRelations relEnv language) program r x y)
    (unfold : Unfolds (premiseRelations relEnv language) program D)
    (steps : ∀ (u : Pattern) (w : Expr), D stepRelation (encode u) w → ∃ v, w = encode v ∧ Step relEnv language u v)
    {θ : ℕ → Expr} {s : Pattern} (input : inst θ c.input = encode s)
    (goals : ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) D θ g) :
    ∃ t, inst θ c.output = encode t ∧ ∃ initial final witnesses,
      initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s ∧
      PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final ∧
      applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t ∧
        BagSettled final (kindedRests right) := by
  unfold readTriple at lowered
  split at lowered
  · rename_i off
    obtain ⟨t, outputIs, initial, final, witnesses, matched, passed, built, closes⟩ :=
      triple_sound collections build forAlls shape lowered lift unfold steps input goals
    refine ⟨t, outputIs, initial, final, witnesses, ?_, passed, built, closes⟩
    rw [StepPremises.captureReading_match_of_atCapture (StepPremises.atCapture_of_offPairs rests off)]
    exact Mettapedia.OSLF.MeTTaIL.MatchSpec.matchPattern_iff_matchRel.mpr matched
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, matchGoals, next⟩, inputLowered, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, buildGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at input goals bodyLowered outputLowered ⊢
  obtain ⟨larger, initial, final, witnesses, lastHolds, matched, passed, reads⟩ :=
    readMatched_sound collections build forAlls shape rests inputLowered bodyLowered lift unfold steps input
      (fun g inside => goals g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ inside))))
      (fun g inside => goals g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inside))))
      (fun g inside => goals g (List.mem_append_left _ (List.mem_append_right _ inside)))
  have restsLast : ∀ name ∈ vectorRests left, name ∈ boundAfter (names left) premises := by
    obtain ⟨last, flows⟩ := shape.flows
    rw [← StepPremises.Flows.last_eq flows]
    exact fun name inside => Flows.bound_last flows name (MatchesAndInstances.vectorRests_names left inside)
  have buildHold : ∀ g ∈ buildGoals, goalHolds (premiseRelations relEnv language)
      (Derives (premiseRelations relEnv language) program) (literalValues θ (rightUnbound left right premises)) g :=
    fun g inside => DemandTransformation.goalHolds_mono lift ((goalHolds_literal g).mp
      (goals (literalGoal (rightUnbound left right premises) g)
        (List.mem_append_right _ (List.mem_map.mpr ⟨g, inside, rfl⟩))))
  obtain ⟨t, instance_, outputIs⟩ := buildRow_sound (witness := final) build right outputLowered
    (fun name inside => holds_reading restsLast lastHolds reads inside) buildHold
  have closesHere := bagSettled_kindedRests.mpr (buildRow_closes (witness := final) build right outputLowered
    (fun name inside => holds_reading restsLast lastHolds reads inside) buildHold)
  exact ⟨t, by rw [inst_literalize]; exact outputIs, initial, final, witnesses, matched, passed, instance_,
    closesHere⟩

/-- **The left side, read at its capture depths, and the premises of a triple instance at data are an instance of the
read clause whose matching, reading and premise goals hold**, which every later change at the right side's own fresh
lists keeps. -/
theorem readMatched_complete (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program)
    (dataRows : DataRows relEnv language) {left right : Pattern} {premises : List Premise}
    (shape : TripleShape left right premises) (rests : StepPremises.restsAtCapture left = true)
    (rows : OpenRows relEnv language (names left) premises)
    (present : QuantifiedPresent program
      (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises))
    {next middle : ℕ} {inputRow : Tm} {matchGoals body : List Goal}
    (inputLowered : matchRow (vectorRests left) (readNames left right premises) 0
      (StepPremises.readLeft left (tripleNames left right premises)) = some (inputRow, matchGoals, next))
    (bodyLowered : premiseGoals (vectorRests left) (readNames left right premises)
      (captureSitesOf left premises) (names left) next premises = some (body, middle))
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    (steps : ∀ u v, isData u = true → S u v →
      Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v))
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepPremises.StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closesHere : BagSettled final (kindedRests right))
    {last : ℕ} {P : (ℕ → Expr) → Prop}
    (later : ∀ θ₂ : ℕ → Expr, (∀ name ∈ names right, Holds (vectorRests left) θ₂ final name) →
      ∃ θ₃, AgreeOutside (readNames left right premises) middle last θ₂ θ₃ ∧ P θ₃) :
    ∃ θ₃ : ℕ → Expr, inst θ₃ inputRow = encode s ∧
      (∀ g ∈ matchGoals ++ (StepPremises.offPairs left).map
          (readGoal (vectorRests left) left (tripleNames left right premises)) ++ body,
        goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program) θ₃ g) ∧
      P θ₃ := by
  obtain ⟨above, finalData, hold, -, -⟩ :=
    StepPremises.readTriple_data dataRows shape rows keeps data nested matched passed closesHere
  obtain ⟨covered, settledLeft, bagsLeft⟩ := ReferenceRestMatching.matchPatternReading_binds
    (ReferenceRestMatching.captureReading_preservesClosedCollections left) left matched
  obtain ⟨functional, facts⟩ :=
    StepPremises.reading_facts (StepPremises.captureReading_keeps left) left s [] 0 initial matched
  obtain ⟨lastNames, flows⟩ := shape.flows
  have leftIn : ∀ name ∈ names left, name ∈ tripleNames left right premises :=
    fun name inside => by simp [tripleNames, inside]
  have offOut : ∀ {name : String}, name ∈ tripleNames left right premises → ∀ v,
      (name, v) ∉ StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) :=
    fun inside v member => by
      obtain ⟨pair, -, same⟩ := StepPremises.mem_offValues member
      exact StepPremises.readName_not_mem _ pair.1 pair.2 (same ▸ inside)
  have oldFind : ∀ name ∈ tripleNames left right premises,
      (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final).find?
        (·.1 == name) = final.find? (·.1 == name) := fun name inside => find?_append_of_absent (offOut inside)
  have oldAgree : ∀ name ∈ tripleNames left right premises,
      lookupOrFvar (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final)
        name = lookupOrFvar final name := fun name inside => lookupOrFvar_append_of_absent (offOut inside)
  have readFind : ∀ pair ∈ StepPremises.offPairs left,
      (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final).find?
          (·.1 == StepPremises.readName (tripleNames left right premises) pair.1 pair.2) =
        some (StepPremises.readName (tripleNames left right premises) pair.1 pair.2,
          liftBVars 0 (pair.2 - StepPremises.captureAt left pair.1) (lookupOrFvar final pair.1)) :=
    fun pair member => by rw [List.find?_append, StepPremises.find?_offValues member, Option.some_or]
  have finalFind : ∀ name ∈ names left, ∃ value, final.find? (·.1 == name) = some (name, value) :=
    fun name inside => (covered name inside).imp fun value found => above name value found
  have initialValued : BindingsValued initial
      (lookupOrFvar (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final)) :=
    fun x v inside => by
      rw [oldAgree x (leftIn x (facts x v inside).1)]
      exact (lookupOrFvar_of_find? (above x v (functional x v inside))).symm
  obtain ⟨⟨found, matchedRead, foundValued⟩, below⟩ := StepPremises.read_complete
    (avoid := tripleNames left right premises) rests (fun pair member => by
      rw [lookupOrFvar_of_find? (readFind pair member), oldAgree pair.1 (leftIn _ (mem_names_of_offPairs member))])
    matched initialValued
  have extendsW : BindingsExtends found
      (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final) :=
    extends_of_valued foundValued fun x v inside => by
      rcases StepPremises.mem_names_readLeft ((MatchesAndInstances.match_functional _ matchedRead).2 x v inside) with
        inLeft | ⟨pair, member, rfl⟩
      · obtain ⟨value, located⟩ := finalFind x inLeft
        exact ⟨value, (oldFind x (leftIn x inLeft)).trans located⟩
      · exact ⟨_, readFind pair member⟩
  have settledW : Settled (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final)
      (vectorRests left) := fun rest inside => by
    rw [oldFind rest (leftIn rest (MatchesAndInstances.vectorRests_names left inside))]
    exact settledLeft.extends_ above rest inside
  have bagsW : BagSettled (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final)
      (bagRests left) := fun pair inside => by
    rw [oldFind pair.1 (leftIn _ (MatchesAndInstances.bagRests_names left inside))]
    exact bagsLeft.extends_ above pair inside
  have dataW : DataOn (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final) :=
    fun name value located => by
      rw [List.find?_append] at located
      cases here : (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final)).find?
          (·.1 == name) with
      | none =>
          rw [here, Option.none_or] at located
          exact finalData name value located
      | some entry =>
          rw [here, Option.some_or, Option.some.injEq] at located
          subst located
          obtain ⟨pair, member, same⟩ := List.mem_map.mp (List.mem_of_find?_eq_some here)
          simp only [Prod.mk.injEq] at same
          rw [← same.2, MatchesAndInstances.isData_liftBVars]
          obtain ⟨w, wFound⟩ := finalFind pair.1 (mem_names_of_offPairs member)
          rw [lookupOrFvar_of_find? wFound]
          exact finalData _ _ wFound
  have agree := holds_valuesOf settledW
  obtain ⟨θ₁, agree₁, inputIs, matchHold⟩ := matchRow_complete collections.included _ inputLowered
    (fun name inside => List.mem_append_left _ inside) matchedRead data extendsW fun name _ => agree name
  have holdW := hold_append (extra := StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final))
    (fun x v inside => by
      obtain ⟨pair, -, rfl⟩ := StepPremises.mem_offValues inside
      exact ⟨fun inLeft => StepPremises.readName_not_mem (tripleNames left right premises) pair.1 pair.2
          (leftIn _ inLeft),
        fun inPremises => StepPremises.readName_not_mem (tripleNames left right premises) pair.1 pair.2
          (List.mem_append_right _ inPremises)⟩) hold
  have named : ∀ name ∈ tripleNames left right premises, name ∈ readNames left right premises :=
    fun name inside => List.mem_append_right _ inside
  have premisesNamed : ∀ name ∈ premiseNames premises ++ names left, name ∈ readNames left right premises :=
    fun name inside => named name (by simp only [tripleNames, List.mem_append] at inside ⊢; tauto)
  obtain ⟨θ₂, agree₂, premisesHold⟩ := goals_complete collections build forAlls dataRows steps keeps dataW
    settledW bagsW flows bodyLowered
    (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    (fun pair inside => MatchesAndInstances.bagRests_names left inside)
    (fun name inside => MatchesAndInstances.vectorRests_names left inside)
    present premisesNamed rows holdW
    fun name inside => holds_congr (agree₁ _ (untouched_name inside _ _)) (agree name)
  have rightNamed : ∀ name ∈ names right, name ∈ readNames left right premises :=
    fun name inside => named name (by simp [tripleNames, inside])
  obtain ⟨θ₃, agree₃, holdsLater⟩ := later θ₂ fun name inside =>
    holds_of_agree (holds_congr ((agree₂ _ (untouched_name (rightNamed name inside) _ _)).trans
      (agree₁ _ (untouched_name (rightNamed name inside) _ _))) (agree name))
      (oldAgree name (by simp [tripleNames, inside])).symm
  obtain ⟨matchOrdered, matchScope⟩ := matchRow_scope _ inputLowered
  obtain ⟨bodyOrdered, bodyScope⟩ := premiseGoals_scope bodyLowered
  have leftNamed : ∀ name ∈ names (StepPremises.readLeft left (tripleNames left right premises)),
      name ∈ readNames left right premises := fun name inside => List.mem_append_left _ inside
  have matchStays : ∀ u ∈ unknowns inputRow ++ matchGoals.flatMap goalUnknowns, θ₃ u = θ₁ u := fun u inside =>
    (agree₃ u ((matchScope u inside).untouched leftNamed (.inl bodyOrdered))).trans
      (agree₂ u ((matchScope u inside).untouched leftNamed (.inl le_rfl)))
  have bodyStays : ∀ u ∈ body.flatMap goalUnknowns, θ₃ u = θ₂ u := fun u inside =>
    agree₃ u ((bodyScope u inside).untouched premisesNamed (.inl le_rfl))
  have labelsIn := (matchRow_moded _ inputLowered (bound := unknowns inputRow) fun _ inside => inside).2
  have stays : ∀ name ∈ names (StepPremises.readLeft left (tripleNames left right premises)),
      Holds (vectorRests left) θ₃
        (StepPremises.offValues left (tripleNames left right premises) (lookupOrFvar final) ++ final) name :=
    fun name inside => holds_congr ((matchStays _ (labelsIn name inside)).trans
      (agree₁ _ (untouched_name (leftNamed name inside) _ _))) (agree name)
  refine ⟨θ₃, ?_, fun g inside => ?_, holdsLater⟩
  · rw [← inputIs]
    exact DemandTransformation.inst_agree inputRow fun u inU => matchStays u (List.mem_append_left _ inU)
  · rcases List.mem_append.mp inside with inside | inBody
    · rcases List.mem_append.mp inside with inMatch | inRead
      · exact goals_agree (fun u inU => matchStays u (List.mem_append_right _ inU)) matchHold g inMatch
      · obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inRead
        unfold readGoal
        rw [ite_eq_left (below pair member)]
        have readHolds := stays _ (StepPremises.readName_mem_names (avoid := tripleNames left right premises) member)
        unfold OrderedRows.Holds at readHolds
        rw [ite_eq_right fun inRests => StepPremises.readName_not_mem _ _ _
          (leftIn _ (MatchesAndInstances.vectorRests_names left inRests)),
          lookupOrFvar_of_find? (readFind pair member)] at readHolds
        simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_numeralTerm,
          DemandTransformation.inst_unknown, readHolds,
          inst_nameRow (stays _ (StepPremises.mem_names_readLeft_of_mem (mem_names_of_offPairs member))),
          oldAgree pair.1 (leftIn _ (mem_names_of_offPairs member))]
        exact (ScopeClauses.lower_iff build.lowers 0 _ _).mpr
          ⟨_, Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?_liftBVars 0 _ _, rfl⟩
    · exact goals_agree bodyStays premisesHold g inBody

/-- **At data, an instance of a triple read at its capture depths is an instance of its read clause.** -/
theorem readTriple_complete (collections : CollectionProgram program) (build : BuildClauses program)
    (forAlls : ForAllClauses program)
    (dataRows : DataRows relEnv language) {relation : ℕ} {left right : Pattern} {premises : List Premise}
    {c : Clause} (shape : TripleShape left right premises) (rests : StepPremises.restsAtCapture left = true)
    (rows : OpenRows relEnv language (names left) premises)
    (present : QuantifiedPresent program
      (premisesQuantified (vectorRests left) (captureSitesOf left premises) (names left) premises))
    (lowered : readTriple relation left right premises = some c)
    {S : Pattern → Pattern → Prop} (keeps : ∀ u v, isData u = true → S u v → isData v = true)
    (steps : ∀ u v, isData u = true → S u v →
      Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v))
    {s : Pattern} (data : isData s = true) {initial final : Bindings} {witnesses : List Witness}
    (nested : ∀ step, (∃ witness ∈ witnesses, StepPremises.StepWithin step witness) →
      ∀ u v, StepValid relEnv language u step v → S u v)
    (matched : initial ∈ matchPatternReading (· == ·) (captureReading left) [] 0 left s)
    (passed : PremisesValid relEnv language (captureSitesOf left premises) initial premises witnesses final)
    (closesHere : BagSettled final (kindedRests right)) {t : Pattern}
    (instance_ : applyBindingsMoved? (captureSitesOf left premises) final 0 right = some t) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode s ∧ inst θ c.output = encode t ∧
      ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program)
        θ g := by
  unfold readTriple at lowered
  split at lowered
  · rename_i off
    rw [StepPremises.captureReading_match_of_atCapture (StepPremises.atCapture_of_offPairs rests off)] at matched
    exact triple_complete collections build forAlls dataRows shape rows present lowered keeps steps data nested
      (matchPattern_sound matched) passed closesHere instance_
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨⟨inputRow, matchGoals, next⟩, inputLowered, ⟨body, middle⟩, bodyLowered,
    ⟨outputRow, buildGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at bodyLowered outputLowered ⊢
  have finalKeys :=
    (StepPremises.readTriple_data dataRows shape rows keeps data nested matched passed closesHere).2.2.2.1
  have rightNamed : ∀ name ∈ names right, name ∈ readNames left right premises :=
    fun name inside => List.mem_append_right _ (by simp [tripleNames, inside])
  have restsOut : ∀ name ∈ rightUnbound left right premises, name ∉ vectorRests left := by
    intro name inside inRests
    obtain ⟨last, flows⟩ := shape.flows
    have := Flows.bound_last flows name (MatchesAndInstances.vectorRests_names left inRests)
    rw [StepPremises.Flows.last_eq flows] at this
    exact (mem_unboundIn.mp inside).2 this
  obtain ⟨θ, inputIs, firstHold, outputIs, buildHold⟩ := readMatched_complete collections build forAlls dataRows
    shape rests rows present inputLowered bodyLowered keeps steps data nested matched passed closesHere
    (P := fun θ₃ => inst θ₃ (literalize (rightUnbound left right premises) outputRow) = encode t ∧
      ∀ g ∈ buildGoals, goalHolds (premiseRelations relEnv language)
        (Derives (premiseRelations relEnv language) program) θ₃ (literalGoal (rightUnbound left right premises) g))
    fun θ₂ rightHolds => by
      obtain ⟨θ₃, agree₃, rowIs, goalsHold⟩ := buildRow_complete build right outputLowered rightNamed
        (bagSettled_kindedRests.mp closesHere).1 (bagSettled_kindedRests.mp closesHere).2 rightHolds instance_
      have literal : literalValues θ₃ (rightUnbound left right premises) = θ₃ := by
        refine literalValues_eq fun name inside => ?_
        have inRight := (mem_unboundIn.mp inside).1
        have held := rightHolds name inRight
        unfold OrderedRows.Holds at held
        rw [ite_eq_right (restsOut name inside)] at held
        rw [agree₃ _ (untouched_name (rightNamed name inRight) _ _), held,
          StepPremises.lookupOrFvar_absent fun v member => (mem_unboundIn.mp inside).2 (finalKeys name v member)]
      exact ⟨θ₃, agree₃, by rw [inst_literalize, literal]; exact rowIs,
        fun g inside => (goalHolds_literal g).mpr (by rw [literal]; exact goalsHold g inside)⟩
  refine ⟨θ, inputIs, outputIs, fun g inside => ?_⟩
  rcases List.mem_append.mp inside with inFirst | inBuild
  · exact firstHold g inFirst
  · obtain ⟨g₀, g₀In, rfl⟩ := List.mem_map.mp inBuild
    exact buildHold g₀ g₀In

end ReadTriple

/-! ## The rules as clauses -/

/-- **The clauses of a language's rules** in a program: the program has the collection clauses and the clauses an
instantiation asks, every rule is read at its capture depths and has the shape and its read clause, and every clause
of the relation of steps is a rule's. -/
structure RuleClauses (language : LanguageDef.Source) (program : List Clause) : Prop where
  collections : CollectionProgram program
  build : BuildClauses program
  byCapture : ∀ rule ∈ language.rewrites, StepPremises.captureReadable rule = true
  shape : ∀ rule ∈ language.rewrites, TripleShape rule.left rule.right rule.premises
  clause : ∀ rule ∈ language.rewrites, ∃ c ∈ program,
    readTriple stepRelation rule.left rule.right rule.premises = some c
  onlyRules : ∀ c ∈ program, c.relation = stepRelation → ∃ rule ∈ language.rewrites,
    readTriple stepRelation rule.left rule.right rule.premises = some c
  forAlls : ForAllClauses program
  quantified : ∀ rule ∈ language.rewrites, QuantifiedPresent program
    (premisesQuantified (vectorRests rule.left) (captureSitesOf rule.left rule.premises) (names rule.left)
      rule.premises)

/-- **Every derivation of the relation of steps is an instance of a rule that closes its splices**: the unwrapping
goal of each bag or set rest its right side splices reads the rest as a closed collection of its kind. -/
theorem closedInstance_of_derivesAt (clauses : RuleClauses language program) :
    ∀ (depth : ℕ) {s : Pattern} {w : Expr},
      DerivesAt (premiseRelations relEnv language) program depth stepRelation (encode s) w →
        ∃ t, w = encode t ∧ ∃ rule ∈ language.rewrites, ∃ initial final witnesses,
          initial ∈ Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule rule s ∧
          PremisesValid relEnv language (captureSitesOf rule.left rule.premises) initial rule.premises witnesses
            final ∧
          applyBindingsMoved? (captureSitesOf rule.left rule.premises) final 0 rule.right = some t ∧
          BagSettled final (kindedRests rule.right)
  | 0, _, _, derived => derived.elim
  | depth + 1, _, _, derived => by
      obtain ⟨c, member, isStep, θ, input, output, goals⟩ := derived
      obtain ⟨rule, ruleIn, lowered⟩ := clauses.onlyRules c member isStep
      obtain ⟨t, outputIs, initial, final, witnesses, matched, closed⟩ := readTriple_sound clauses.collections
        clauses.build clauses.forAlls (clauses.shape rule ruleIn)
        (StepPremises.restsAtCapture_of_captureReadable (clauses.byCapture rule ruleIn)) lowered
        (fun _ _ _ asked => ⟨depth, asked⟩) (derivesAt_unfolds depth)
        (fun _ _ asked => by
          obtain ⟨v, rfl, other, otherIn, initial, final, witnesses, matched, passed, built, -⟩ :=
            closedInstance_of_derivesAt clauses depth asked
          rw [StepPremises.matchRule_of_captureReadable (clauses.byCapture other otherIn)] at matched
          exact ⟨v, rfl, (StepPremises.step_iff_read clauses.byCapture).mpr ⟨other, otherIn, initial, final,
            witnesses, matched, passed, built⟩⟩) input goals
      rw [← StepPremises.matchRule_of_captureReadable (clauses.byCapture rule ruleIn)] at matched
      exact ⟨t, output.symm.trans outputIs, rule, ruleIn, initial, final, witnesses, matched, closed⟩

/-- **Every derivation of the relation of steps is a reference step.** -/
theorem step_of_derivesAt (clauses : RuleClauses language program) (depth : ℕ) {s : Pattern} {w : Expr}
    (derived : DerivesAt (premiseRelations relEnv language) program depth stepRelation (encode s) w) :
    ∃ t, w = encode t ∧ Step relEnv language s t := by
  obtain ⟨t, rfl, rule, ruleIn, initial, final, witnesses, matched, passed, built, -⟩ :=
    closedInstance_of_derivesAt clauses depth derived
  rw [StepPremises.matchRule_of_captureReadable (clauses.byCapture rule ruleIn)] at matched
  exact ⟨t, rfl, (StepPremises.step_iff_read clauses.byCapture).mpr ⟨rule, ruleIn, initial, final, witnesses,
    matched, passed, built⟩⟩

/-- **Every reference step of data that closes its splices is a derivation of the relation of steps**, by the size of
its witness. -/
theorem derives_of_stepValid (dataRows : DataRows relEnv language)
    (rows : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises)
    (clauses : RuleClauses language program) :
    ∀ (n : ℕ) {witness : Witness} {s t : Pattern}, sizeOf witness < n → isData s = true →
      StepValid relEnv language s witness t → closes language witness = true →
      Derives (premiseRelations relEnv language) program stepRelation (encode s) (encode t)
  | 0, _, _, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, _, _, _, small, data, valid, closed => by
      cases valid with
      | rule found matched passed reduced =>
        rename_i index rule initial final witnesses
        obtain ⟨top, nested⟩ := (closes_rule_iff found passed).mp closed
        have ruleIn := List.mem_iff_getElem?.mpr ⟨index, found⟩
        rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal,
          StepPremises.matchRule_of_captureReadable (clauses.byCapture rule ruleIn)] at matched
        rw [StepPremises.ruleReduct?_of_captureReadable (clauses.byCapture rule ruleIn)] at reduced
        obtain ⟨c, member, lowered⟩ := clauses.clause rule ruleIn
        obtain ⟨θ, input, output, goals⟩ := readTriple_complete clauses.collections clauses.build clauses.forAlls
          dataRows (clauses.shape rule ruleIn)
          (StepPremises.restsAtCapture_of_captureReadable (clauses.byCapture rule ruleIn)) (rows rule ruleIn)
          (clauses.quantified rule ruleIn) lowered
          (S := fun u v => ∃ w, sizeOf w < n ∧ StepValid relEnv language u w v ∧ closes language w = true)
          (fun _ _ uData ⟨_, wSmall, wValid, wClosed⟩ =>
            StepPremises.stepValid_data dataRows clauses.byCapture clauses.shape rows n wSmall uData wValid wClosed)
          (fun _ _ uData ⟨_, wSmall, wValid, wClosed⟩ =>
            derives_of_stepValid dataRows rows clauses n wSmall uData wValid wClosed)
          data (fun step inside u v stepped =>
            ⟨step, by have := StepPremises.nested_lt (index := index) (initial := initial) inside; omega, stepped,
              nested step inside⟩)
          matched passed top reduced
        have clause := DemandTransformation.derives_of_clause member θ goals
        rw [readTriple_relation lowered, input, output] at clause
        exact clause

/-- **At data whose steps close their splices, the least model of the rules' clauses is the reference step
relation.** Every derivation is a reference step, with no condition: the unwrapping of each spliced rest witnesses its
closed collection. Every reference step from such a source is a derivation. Every source of a language whose right
rests are rests of its left sides of the same kind closes its splices (`StepPremises.splicesClose_of_within`). -/
theorem derives_step_iff (dataRows : DataRows relEnv language)
    (rows : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises)
    (clauses : RuleClauses language program) {s : Pattern} (closing : SplicesClose relEnv language s)
    (data : isData s = true) {w : Expr} :
    Derives (premiseRelations relEnv language) program stepRelation (encode s) w ↔
      ∃ t, w = encode t ∧ Step relEnv language s t := by
  constructor
  · rintro ⟨depth, derived⟩
    exact step_of_derivesAt clauses depth derived
  · rintro ⟨t, rfl, witness, valid⟩
    exact derives_of_stepValid dataRows rows clauses (sizeOf witness + 1) (Nat.lt_succ_self _) data valid
      (closing witness t valid)

/-! ## Checking a triple -/

/-- Whether a step premise's source is of the shape it is read in; its target is only matched. -/
def stepChecked (settled : List String) (bags : List (String × CollType)) (source : Pattern) : Bool :=
  source.hasCanonicalBinderMetadata &&
    (vectorRests source).all (fun rest => settled.contains rest || bags.contains (rest, .vec)) &&
    (bagRests source).all (fun pair => bags.contains pair)

/-- Whether a premise is of the shape it is read in, and the rests bound to closed collections of their kinds and the
names bound after it. A query's arguments carry no binder names, and what it binds joins the rests with their kinds;
a step premise's source and a freshness term read only rests bound so, or vector rests of the left side. A quantified
premise's body is read from the names bound before it and the parameter, which shadows a rest of the same name there;
what the body binds stays inside it. -/
def premiseFlows? (settled : List String) :
    List (String × CollType) → List String → Premise → Option (List (String × CollType) × List String)
  | bags, bound, .relationQuery _ arguments =>
      if Pattern.hasCanonicalBinderMetadataList arguments then
        some (bags ++ kindedRestsList arguments, bound ++ namesList arguments)
      else none
  | bags, bound, .congruence source target =>
      if stepChecked settled bags source then some (bags ++ kindedRests target, bound ++ names target) else none
  | bags, bound, .scopedStep step =>
      if stepChecked settled bags step.source then some (bags ++ kindedRests step.target, bound ++ names step.target)
      else none
  | bags, bound, .freshness condition =>
      if condition.term.hasCanonicalBinderMetadata && (kindedRests condition.term).all (fun pair =>
          !bound.contains pair.1 || bags.contains pair || (pair.2 == .vec && settled.contains pair.1)) then
        some (bags, bound)
      else none
  | bags, bound, .forAll _ parameter body =>
      (premiseFlows? (settled.filter (· ≠ parameter)) (bags.filter (·.1 ≠ parameter)) (scopeOf bound parameter)
        body).map fun _ => (bags, bound)

/-- Whether every premise is of the shape it is read in, and what is bound at the end. -/
def flows? (settled : List String) : List (String × CollType) → List String → List Premise → Option (List String)
  | _, bound, [] => some bound
  | bags, bound, premise :: premises =>
      (premiseFlows? settled bags bound premise).bind fun next => flows? settled next.1 next.2 premises

theorem premiseFlows_spec {settled : List String} :
    ∀ {premise : Premise} {bags : List (String × CollType)} {bound : List String}
      {next : List (String × CollType) × List String}, premiseFlows? settled bags bound premise = some next →
      ∀ {premises : List Premise} {last : List String}, Flows settled next.1 next.2 premises last →
        Flows settled bags bound (premise :: premises) last
  | .relationQuery relation arguments, bags, bound, next, computed => by
      intro later
      simp only [premiseFlows?] at computed
      split at computed
      · rename_i checked
        simp only [Option.some.injEq] at computed
        subst computed
        exact .query checked later
      · cases computed
  | .congruence source target, bags, bound, next, computed => by
      intro later
      simp only [premiseFlows?] at computed
      split at computed
      · rename_i checked
        simp only [Option.some.injEq] at computed
        subst computed
        simp only [stepChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
        exact .step rfl checked.1.1 checked.1.2 checked.2 later
      · cases computed
  | .scopedStep step, bags, bound, next, computed => by
      intro later
      simp only [premiseFlows?] at computed
      split at computed
      · rename_i checked
        simp only [Option.some.injEq] at computed
        subst computed
        simp only [stepChecked, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
        exact .step rfl checked.1.1 checked.1.2 checked.2 later
      · cases computed
  | .freshness condition, bags, bound, next, computed => by
      intro later
      simp only [premiseFlows?] at computed
      split at computed
      · rename_i checked
        simp only [Option.some.injEq] at computed
        subst computed
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true',
          beq_iff_eq] at checked
        refine .fresh checked.1 (fun pair inside inBound => ?_) later
        rcases checked.2 pair inside with (outside | inBags) | vector
        · exact absurd (List.contains_iff_mem.mpr inBound) (by rw [outside]; decide)
        · exact .inl inBags
        · exact .inr vector
      · cases computed
  | .forAll collection parameter body, bags, bound, next, computed => by
      intro later
      simp only [premiseFlows?, Option.map_eq_some_iff] at computed
      obtain ⟨inner, bodyComputed, rfl⟩ := computed
      exact .forAll (premiseFlows_spec bodyComputed .nil) later

theorem flows_spec {settled : List String} :
    ∀ {premises : List Premise} {bags : List (String × CollType)} {bound last : List String},
      flows? settled bags bound premises = some last → Flows settled bags bound premises last
  | [], bags, bound, last, computed => by
      simp only [flows?, Option.some.injEq] at computed
      subst computed
      exact .nil
  | premise :: premises, bags, bound, last, computed => by
      simp only [flows?, Option.bind_eq_some_iff] at computed
      obtain ⟨next, here, later⟩ := computed
      exact premiseFlows_spec here (flows_spec later)

/-- **Whether a rest of a right side can be spliced in**, with its kind: a rest of the left side of its kind, or a name
bound before the right side, by the left side or a premise, that the left side does not match as a rest of another
kind. A vector rest of the left side is spliced in by its list; every other rest by the name's value, and its splice
closes when that value is a closed collection of the rest's kind. -/
def spliceable (left : Pattern) (bound : List String) (pair : String × CollType) : Bool :=
  (kindedRests left).contains pair || (bound.contains pair.1 && !(kindedRests left).any (·.1 == pair.1))

/-- A rule can require a left reading no clause gives (`contextualMatch`): a rule with a binding declaration whose
left occurrences do not read the encountered subterms directly, or a rule without one with a rest off its capture
depth. It can also require a produced-side reading outside the clause compiler (`declaredBinding`). Equations can
also require a binding reading outside their declared renaming and preimage clauses. An equation
is refused with `equationSort` when neither of its sides determines the sort it is read at, so no finite set of typed
generators reads it, with `equationUntyped` when no orientation of it is typed at the sorts its sides determine, and
with `equationUnbound` when each orientation typed there leaves a variable of its instances unbound: in both cases its
generators would read nothing. -/
inductive Refusal where
  | premises (name : String)
  | binderNames (name : String)
  | restOfResult (name : String)
  | declaredBinding (name : String)
  | contextualMatch (name : String)
  | equationSort (name : String)
  | equationUntyped (name : String)
  | equationUnbound (name : String)
  deriving DecidableEq, Repr

/-- **A triple's clause under a lowering, after the checks of its shape**, refused by the declaration's name. -/
def tripleChecked (lower : ℕ → Pattern → Pattern → List Premise → Option Clause)
    (relation : ℕ) (name : String) (left right : Pattern) (premises : List Premise) : Except Refusal Clause :=
  if right.hasCanonicalBinderMetadata then
    if (kindedRests right).all (spliceable left (boundAfter (names left) premises)) then
      match flows? (vectorRests left) (bagRests left) (names left) premises, lower relation left right premises with
      | some _, some c => .ok c
      | _, _ => .error (.premises name)
    else .error (.restOfResult name)
  else .error (.binderNames name)

theorem tripleChecked_spec {lower : ℕ → Pattern → Pattern → List Premise → Option Clause} {relation : ℕ}
    {name : String} {left right : Pattern} {premises : List Premise} {c : Clause}
    (checked : tripleChecked lower relation name left right premises = .ok c) :
    TripleShape left right premises ∧ lower relation left right premises = some c := by
  unfold tripleChecked at checked
  split at checked
  · rename_i canonical
    split at checked
    · split at checked
      · rename_i last c' flowsOk lowered
        cases checked
        exact ⟨⟨canonical, last, flows_spec flowsOk⟩, lowered⟩
      · cases checked
    · cases checked
  · cases checked

/-- Compile a rule: by the triple's clause when its left occurrences read the encountered subterms directly and its
right side agrees with the capture convention, and by the clause of the triple read at its capture depths when it has
no binding declaration and its rests sit at their capture depths. Any other rule is refused with its name. -/
def ruleClause (rule : RewriteRule) : Except Refusal Clause :=
  if StepPremises.captureCompatible rule then tripleChecked tripleClause stepRelation rule.name rule.left rule.right rule.premises
  else if StepPremises.captureReadable rule then
    tripleChecked readTriple stepRelation rule.name rule.left rule.right rule.premises
  else .error (if readsByCapture rule then .contextualMatch rule.name else .declaredBinding rule.name)

theorem ruleClause_spec {rule : RewriteRule} {c : Clause} (checked : ruleClause rule = .ok c) :
    StepPremises.captureReadable rule = true ∧ TripleShape rule.left rule.right rule.premises ∧
      readTriple stepRelation rule.left rule.right rule.premises = some c := by
  unfold ruleClause at checked
  split at checked
  · rename_i compatible
    obtain ⟨shape, lowered⟩ := tripleChecked_spec checked
    refine ⟨StepPremises.captureReadable_of_captureCompatible compatible, shape, ?_⟩
    rw [readTriple, ite_eq_left (StepPremises.offPairs_eq_nil_of_captureCompatible compatible)]
    exact lowered
  · split at checked
    · rename_i readable
      exact ⟨readable, tripleChecked_spec checked⟩
    · cases checked

/-- The clauses of some rules, in their order. -/
def ruleClauses : List RewriteRule → Except Refusal (List Clause)
  | [] => .ok []
  | rule :: rules =>
      match ruleClause rule, ruleClauses rules with
      | .ok c, .ok cs => .ok (c :: cs)
      | .error reason, _ => .error reason
      | .ok _, .error reason => .error reason

theorem ruleClauses_spec : ∀ {rules : List RewriteRule} {cs : List Clause}, ruleClauses rules = .ok cs →
    (∀ rule ∈ rules, StepPremises.captureReadable rule = true ∧ TripleShape rule.left rule.right rule.premises ∧
      ∃ c ∈ cs, readTriple stepRelation rule.left rule.right rule.premises = some c) ∧
      ∀ c ∈ cs, ∃ rule ∈ rules, readTriple stepRelation rule.left rule.right rule.premises = some c
  | [], cs, computed => by
      simp only [ruleClauses, Except.ok.injEq] at computed
      subst computed
      exact ⟨fun _ inside => absurd inside List.not_mem_nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | rule :: rules, cs, computed => by
      unfold ruleClauses at computed
      split at computed
      · rename_i c cs' here later
        cases computed
        obtain ⟨byCapture, shape, lowered⟩ := ruleClause_spec here
        obtain ⟨laterRules, laterClauses⟩ := ruleClauses_spec later
        refine ⟨fun r inside => ?_, fun c' inside => ?_⟩
        · rcases List.mem_cons.mp inside with rfl | inRules
          · exact ⟨byCapture, shape, c, List.mem_cons_self, lowered⟩
          · obtain ⟨rByCapture, rShape, c', cIn, rLowered⟩ := laterRules r inRules
            exact ⟨rByCapture, rShape, c', List.mem_cons_of_mem _ cIn, rLowered⟩
        · rcases List.mem_cons.mp inside with rfl | inClauses
          · exact ⟨rule, List.mem_cons_self, lowered⟩
          · obtain ⟨r, rIn, rLowered⟩ := laterClauses c' inClauses
            exact ⟨r, List.mem_cons_of_mem _ rIn, rLowered⟩
      · cases computed
      · cases computed

/-! ## A rule read across a binder

`f(x, λ. x) ⟶ x` uses its metavariable outside a binder and under it, so its two occurrences of `x` need different
indices under the binder: the plain clause would accept the captured term `f(#0, λ. #0)` and miss the instance
`f(#0, λ. #1)`. Read at its capture depths, the rule steps on the instance and not on the capture. -/

section AcrossBinder

open Mettapedia.OSLF.MeTTaIL.ReferenceStep.AcrossBinderControls (acrossBinder capturedSource instanceSource
  reference_refuses_capture reference_reads_instance)

/-- **`f(x, λ. x) ⟶ x` compiles through its reading at its capture depths**: the triple's own clause refuses it, the
read clause accepts it. -/
theorem acrossBinder_compiles : StepPremises.captureCompatible acrossBinder = false ∧
    StepPremises.captureReadable acrossBinder = true ∧ ∃ c, ruleClause acrossBinder = .ok c :=
  ⟨by decide +kernel, by decide +kernel, ⟨_, rfl⟩⟩

/-- **`f(#0, λ. #1)` steps to `#0`** in every program of the clauses of a language whose one rule is `f(x, λ. x) ⟶ x`:
its occurrence under the binder lowers across it to the value of the first. -/
theorem acrossBinder_steps (dataRows : DataRows relEnv language) (rules : language.rewrites = [acrossBinder])
    (clauses : RuleClauses language program) :
    Derives (premiseRelations relEnv language) program stepRelation (encode instanceSource) (encode (.bvar 0)) := by
  refine (derives_step_iff dataRows (fun rule inside => ?_) clauses ?_ (by decide +kernel)).mpr ⟨.bvar 0, rfl, ?_⟩
  · rw [rules, List.mem_singleton] at inside
    subst inside
    exact StepPremises.openRows_of_closed rfl
  · exact StepPremises.splicesClose_of_within (fun rule inside pair member => by
      rw [rules, List.mem_singleton] at inside
      subst inside
      rw [show kindedRests acrossBinder.right = [] from rfl] at member
      exact absurd member List.not_mem_nil) instanceSource
  · refine (StepPremises.step_iff_read clauses.byCapture).mpr ⟨acrossBinder, by simp [rules], [("x", .bvar 0)],
      [("x", .bvar 0)], [], ?_, .nil _, by decide +kernel⟩
    rw [← StepPremises.matchRule_of_captureReadable (by decide +kernel), reference_reads_instance]
    exact List.mem_singleton_self _

/-- **`f(#0, λ. #0)` has no step** in any program of the clauses of a language whose one rule is `f(x, λ. x) ⟶ x`:
its second `#0` is the binder's own variable, which no lowering reads. -/
theorem acrossBinder_refuses_capture (rules : language.rewrites = [acrossBinder])
    (clauses : RuleClauses language program) (w : Expr) :
    ¬ Derives (premiseRelations relEnv language) program stepRelation (encode capturedSource) w := by
  rintro ⟨depth, derived⟩
  obtain ⟨t, -, rule, ruleIn, initial, final, witnesses, matched, -⟩ :=
    closedInstance_of_derivesAt clauses depth derived
  rw [rules, List.mem_singleton] at ruleIn
  subst ruleIn
  rw [reference_refuses_capture] at matched
  exact List.not_mem_nil matched

end AcrossBinder

end Mettapedia.GSLT.Compilation.Uniform.DemandRules

#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.derives_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.readTriple_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.readTriple_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.readTriple_moded
#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.acrossBinder_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.acrossBinder_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.DemandRules.acrossBinder_refuses_capture
