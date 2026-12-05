import Mettapedia.OSLF.MeTTaIL.ContextualStepFuel
import Mettapedia.OSLF.MeTTaIL.ReferenceMatching

/-!
# The reference step relation

One step of a language is a finite derivation: an authored rule fires on a term, and each of its
premises has evidence. The evidence is data (`Witness`), so steps can be told apart, stored and
checked by computation. The relation (`Step`) is the existence of a valid witness (`StepValid`), and
`checkStep` decides validity (`checkStep_eq_some_iff`).

A witness records:
- for a rule step: the position of the rule in the language, the bindings from matching its left
  side by the rule's reading (`matchRule`), and the evidence for its premises, in order;
- for a freshness or relation premise: the bindings it produces, which the language's evaluator
  (`premiseStepWithEnv`) must offer;
- for a step premise (a congruence, or a step under premise-local binders): the witness of the step
  of the instantiated source, its target, the bindings from matching the premise target against it,
  and the merged bindings;
- for a quantified premise: the evidence for its body at each element of the collection.

**Matching.** A rule's left side is matched as the inverse of its instantiation (`matchRule`): each metavariable
is bound to its value at its binding occurrence, and every other occurrence of it must meet that value's instance
there, so repeated occurrences are compared as contextual values, not as raw subterms.

**Scopes.** Every instantiation is scope-correct. A metavariable has a capture depth: the number of
binders above its first binding site, in the rule's left side or in an earlier premise target
(`captureSites`). A rule's reduct is its right side instantiated under the rule's binding declaration
(`ruleReduct?`, `DeclaredInstantiation.declaredReduct?`): each occurrence receives the arguments the declaration
states, so a declaration that permutes or selects binders is read as it states. A rule without a declaration has
the capture convention's: a value is shifted from its capture depth to the depth where it is used
(`applyBindingsScoped`), which is instantiation under `CaptureBindingSpec.captureBindingSpec`
(`ruleReduct?_captureBindingSpec`). A step premise steps at depth `max k c` (`stepDepth`), where `k` is the
number of its local binders and `c` the capture depth of its source metavariable:
- when `c ≤ k`, the source moves under the local binders and is lifted by `k - c`;
- when `c > k`, the source is stepped where it was captured, as an open term.
A congruence premise is the case `k = 0`, and so is a scoped premise without binders. The target's
metavariables are captured at the step depth.

**Quantified premises.** `forAll collection parameter body` holds when the metavariable `collection`
is bound to a closed collection and, at each element, the body holds with `parameter` bound to it
(`bindParameter`, which every evaluator of premises shares). What the body binds stays inside it: the
premise passes its bindings on unchanged. The parameter denotes an element of the collection, and the
element was captured where the collection was, so the body reads its binding sites with the parameter
captured at the collection's depth (`bodySites`).
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution

/-- **Evidence for a step or a premise**, as data. -/
inductive Witness where
  /-- A freshness or relation premise, with the bindings it produces. -/
  | base (result : Bindings)
  /-- A step premise: the witness of the step of the instantiated source to `candidate`, the bindings
  from matching the premise target against it, and the merged bindings. -/
  | premiseStep (step : Witness) (candidate : Pattern) (matched result : Bindings)
  /-- A rule step: the rule's position in the language, the bindings from matching its left side, and
  the evidence for its premises. -/
  | rule (index : ℕ) (initial : Bindings) (premises : List Witness)
  /-- A quantified premise: evidence for its body at each element of the collection, in order. -/
  | forAll (bodies : List Witness)
  deriving Repr

/-- The premises the language's evaluator decides. -/
def isBase : Premise → Bool
  | .freshness _ | .relationQuery _ _ => true
  | _ => false

/-! ## Scopes -/

/-- The depth at which a step premise's source is stepped in place: the capture depth of its source
metavariable, or zero for any other source. -/
def inPlaceDepth (sites : Pattern) : Pattern → ℕ
  | .fvar x => (captureDepth x 0 sites).getD 0
  | _ => 0

/-- **The depth at which a step premise steps**: the larger of its number of local binders and the
in-place depth of its source. -/
def stepDepth (sites : Pattern) : Premise → ℕ
  | .congruence source _ => inPlaceDepth sites source
  | .scopedStep premise => max premise.binders.length (inPlaceDepth sites premise.source)
  | _ => 0

/-- The binding sites a premise adds after the ones in `sites`: a step premise's target at its step
depth, and a relation query's arguments. -/
def premiseSites (sites : List Pattern) : Premise → List Pattern
  | .congruence source target =>
      [.multiLambda (stepDepth (.apply "" sites) (.congruence source target)) [] target]
  | .scopedStep premise => [.multiLambda (stepDepth (.apply "" sites) (.scopedStep premise)) [] premise.target]
  | .relationQuery _ arguments => arguments
  | _ => []

/-- **Where a schema binds its metavariables**: the side it matches, then each premise's binding
sites, in order. A metavariable's capture depth is read at its first binding site. -/
def captureSitesOf (matched : Pattern) (premises : List Premise) : Pattern :=
  .apply "" (premises.foldl (fun sites premise => sites ++ premiseSites sites premise) [matched])

/-- Where a rule binds its metavariables. -/
def captureSites (rule : RewriteRule) : Pattern := captureSitesOf rule.left rule.premises

/-- The binding sites of a schema begin with its matched side. -/
theorem captureSitesOf_head (matched : Pattern) (premises : List Premise) :
    ∃ rest, captureSitesOf matched premises = .apply "" (matched :: rest) := by
  have grows : ∀ (premises : List Premise) (rest : List Pattern), ∃ rest',
      premises.foldl (fun sites premise => sites ++ premiseSites sites premise) (matched :: rest) =
        matched :: rest' := by
    intro premises
    induction premises with
    | nil => intro rest; exact ⟨rest, rfl⟩
    | cons premise premises inner =>
        intro rest
        exact inner (rest ++ premiseSites (matched :: rest) premise)
  obtain ⟨rest, same⟩ := grows premises []
  exact ⟨rest, by rw [captureSitesOf, same]⟩

/-- **A metavariable of the matched side is captured at its first occurrence there.** -/
theorem captureDepth_captureSitesOf {matched : Pattern} {premises : List Premise} {name : String}
    {path : List Nat} (found : DeclaredInstantiation.firstOccurrence? name matched = some path) :
    captureDepth name 0 (captureSitesOf matched premises) = captureDepth name 0 matched := by
  obtain ⟨rest, same⟩ := captureSitesOf_head matched premises
  obtain ⟨depth, captured⟩ :=
    Option.isSome_iff_exists.mp (DeclaredInstantiation.captureDepth_of_firstOccurrence? (depth := 0) found)
  rw [same]
  simp [captureDepth, captureDepthList, captured]

/-- The capture depth of a metavariable of a rule, at its binding sites. -/
def captureOf (rule : RewriteRule) (name : String) : ℕ := (captureDepth name 0 (captureSites rule)).getD 0

/-- **A rule read by the capture convention**: one without a declaration, or one whose declaration gives each
occurrence of its right side the capture spine of its capture, and its metavariable all its capture binders, in
order, at its binding occurrence, each used under at least as many binders as it was captured under. -/
def readsByCapture (rule : RewriteRule) : Bool :=
  match rule.bindings with
  | none => true
  | some spec =>
      (CaptureBindingSpec.spineOccurrences (captureOf rule) .right [] 0 rule.right).all fun entry =>
        RuleBinding.arguments? rule spec entry.occurrence.name .right entry.occurrence.path ==
            some (CaptureBindingSpec.captureSpine (captureOf rule entry.occurrence.name) entry.depth) &&
          DeclaredInstantiation.bindingArguments? rule spec (captureOf rule entry.occurrence.name)
              entry.occurrence.name ==
            some (CaptureBindingSpec.captureSpine (captureOf rule entry.occurrence.name)
              (captureOf rule entry.occurrence.name)) &&
          (captureDepth entry.occurrence.name 0 (captureSites rule)).isSome &&
          decide (captureOf rule entry.occurrence.name ≤ entry.depth)

/-- **The reduct of a rule** at its final bindings: its right side instantiated under its binding declaration, at
its binding sites. A rule without a declaration, or with one that reads by the capture convention (`readsByCapture`),
is read by the scope-correct applier, every value shifted from its capture depth to the depth of its use
(`applyBindingsScoped`). A rule with any other declaration has its declared reduct at the support of its bindings
(`DeclaredInstantiation.declaredReduct?`): the scoped instantiation at their contextual values, which gives no reduct
when a bound value is no instance of its binding occurrence. Both are the second-order instantiation of the right
side at the declaration, so on bindings that cover the right side the declared reduct of a declaration that reads by
capture is the applier's (`declaredReduct?_of_readsByCapture`), and which of the two is read there is not visible. -/
def ruleReduct? (rule : RewriteRule) (bindings : Bindings) : Option Pattern :=
  match rule.bindings with
  | some spec =>
      if readsByCapture rule then some (applyBindingsScoped (captureSites rule) bindings 0 rule.right)
      else DeclaredInstantiation.declaredReduct? rule spec (captureSites rule)
        (DeclaredInstantiation.support (captureSites rule) bindings) bindings
  | none => some (applyBindingsScoped (captureSites rule) bindings 0 rule.right)

theorem ruleReduct?_of_undeclared {rule : RewriteRule} (undeclared : rule.bindings = none) (bindings : Bindings) :
    ruleReduct? rule bindings = some (applyBindingsScoped (captureSites rule) bindings 0 rule.right) := by
  simp [ruleReduct?, undeclared]

/-- **A rule read by the capture convention has the capture convention's reduct.** -/
theorem ruleReduct?_of_readsByCapture {rule : RewriteRule} (reads : readsByCapture rule = true)
    (bindings : Bindings) :
    ruleReduct? rule bindings = some (applyBindingsScoped (captureSites rule) bindings 0 rule.right) := by
  unfold ruleReduct?
  split
  · rw [ite_eq_left reads]
  · rfl

/-- **A rule whose declaration does not read by capture has its declared reduct.** -/
theorem ruleReduct?_of_declared {rule : RewriteRule} {spec : RuleBindingSpec} (declared : rule.bindings = some spec)
    (notByCapture : readsByCapture rule = false) (bindings : Bindings) :
    ruleReduct? rule bindings = DeclaredInstantiation.declaredReduct? rule spec (captureSites rule)
      (DeclaredInstantiation.support (captureSites rule) bindings) bindings := by
  simp only [ruleReduct?, declared, notByCapture, Bool.false_eq_true, ite_false]

/-- Whether a rule reads by capture reads its sides, binding sites and declaration. -/
theorem readsByCapture_congr {rule other : RewriteRule} (left : rule.left = other.left)
    (right : rule.right = other.right) (sites : captureSites rule = captureSites other)
    (declared : rule.bindings = other.bindings) : readsByCapture rule = readsByCapture other := by
  have captures : captureOf rule = captureOf other := by
    funext name
    simp only [captureOf, sites]
  unfold readsByCapture
  rw [declared]
  cases other.bindings with
  | none => rfl
  | some spec =>
      simp only [captures, sites, right, DeclaredInstantiation.bindingArguments?_congr left spec,
        CaptureBindingSpec.arguments?_congr (first := rule) (second := other) (site := .right)
          (by simp only [RuleBinding.sitePattern?, right]) spec]

/-- **A reduct reads a rule's sides, binding sites and declaration**, not its name, its variables' sorts or
anything else of its premises. -/
theorem ruleReduct?_congr {rule other : RewriteRule} (left : rule.left = other.left) (right : rule.right = other.right)
    (sites : captureSites rule = captureSites other) (declared : rule.bindings = other.bindings) :
    ruleReduct? rule = ruleReduct? other := by
  have reads := readsByCapture_congr left right sites declared
  funext bindings
  unfold ruleReduct?
  rw [declared]
  cases other.bindings with
  | none => simp only [sites, right]
  | some spec =>
      simp only [reads, sites, right]
      split
      · rfl
      · exact DeclaredInstantiation.declaredReduct?_congr left right spec _ _ _

/-- **The capture declaration reads by capture.** For a rule with distinct metavariable names, each metavariable of
whose right side is declared, captured under as many binders as its sorts give it and used under at least as many,
the rule with `captureBindingSpec rule sorts` reads by the capture convention. -/
theorem readsByCapture_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr}
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (reads : ∀ entry ∈ CaptureBindingSpec.spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      entry.occurrence.name ∈ rule.typeContext.map Prod.fst ∧
        captureDepth entry.occurrence.name 0 (captureSites rule) = some (sorts entry.occurrence.name).length ∧
        (sorts entry.occurrence.name).length ≤ entry.depth) :
    readsByCapture { rule with bindings := some (CaptureBindingSpec.captureBindingSpec rule sorts) } = true := by
  have captures : ∀ entry ∈ CaptureBindingSpec.spineOccurrences (fun name => (sorts name).length) .right [] 0
      rule.right, captureOf rule entry.occurrence.name = (sorts entry.occurrence.name).length := by
    intro entry inside
    simp only [captureOf, (reads entry inside).2.1, Option.getD_some]
  have sameOccurrences := CaptureBindingSpec.spineOccurrences_congr (first := captureOf rule)
    (second := fun name => (sorts name).length) .right [] 0 rule.right captures
  show (CaptureBindingSpec.spineOccurrences (captureOf rule) .right [] 0 rule.right).all (fun entry =>
      RuleBinding.arguments? rule (CaptureBindingSpec.captureBindingSpec rule sorts) entry.occurrence.name .right
          entry.occurrence.path ==
        some (CaptureBindingSpec.captureSpine (captureOf rule entry.occurrence.name) entry.depth) &&
      DeclaredInstantiation.bindingArguments? rule (CaptureBindingSpec.captureBindingSpec rule sorts)
          (captureOf rule entry.occurrence.name) entry.occurrence.name ==
        some (CaptureBindingSpec.captureSpine (captureOf rule entry.occurrence.name)
          (captureOf rule entry.occurrence.name)) &&
      (captureDepth entry.occurrence.name 0 (captureSites rule)).isSome &&
      decide (captureOf rule entry.occurrence.name ≤ entry.depth)) = true
  rw [sameOccurrences]
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro entry inside
  obtain ⟨declared, captured, fits⟩ := reads entry inside
  have captureIs : captureOf rule entry.occurrence.name = (sorts entry.occurrence.name).length :=
    captures entry inside
  refine ⟨⟨⟨?_, ?_⟩, by simp [captured]⟩, by rw [captureIs]; exact fits⟩
  · rw [captureIs]
    exact CaptureBindingSpec.arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside declared
  · rw [captureIs]
    exact DeclaredInstantiation.bindingArguments?_captureBindingSpec distinct declared fun path found => by
      rw [← captureDepth_captureSitesOf (premises := rule.premises) found]
      exact captured

/-- **Declaring the capture convention keeps a rule's meaning.** For a rule without a declaration, with distinct
metavariable names, each metavariable of whose right side is declared, captured under as many binders as its sorts
give it and used under at least as many, the reduct under `captureBindingSpec rule sorts` is the reduct the rule has
without a declaration. -/
theorem ruleReduct?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr} {bindings : Bindings}
    (undeclared : rule.bindings = none) (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (reads : ∀ entry ∈ CaptureBindingSpec.spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      entry.occurrence.name ∈ rule.typeContext.map Prod.fst ∧
        captureDepth entry.occurrence.name 0 (captureSites rule) = some (sorts entry.occurrence.name).length ∧
        (sorts entry.occurrence.name).length ≤ entry.depth) :
    ruleReduct? { rule with bindings := some (CaptureBindingSpec.captureBindingSpec rule sorts) } bindings =
      ruleReduct? rule bindings := by
  rw [ruleReduct?_of_readsByCapture (readsByCapture_captureBindingSpec distinct reads),
    ruleReduct?_of_undeclared undeclared]
  rfl

/-- **Bindings that cover a rule's right side**: each metavariable occurring there is bound, and a rest to a closed
collection of its kind. -/
def CoverRight (rule : RewriteRule) (bindings : Bindings) : Prop :=
  ∀ entry ∈ CaptureBindingSpec.spineOccurrences (captureOf rule) .right [] 0 rule.right,
    ∃ value, bindings.lookup entry.occurrence.name = some value ∧
      ∀ kind, entry.restKind = some kind → ∃ elements, value = .collection kind elements none

/-- **On bindings that cover the right side, the declared reduct of a declaration that reads by capture is the
capture convention's**: both instantiate the right side at the capture spec. -/
theorem declaredReduct?_of_readsByCapture {rule : RewriteRule} {spec : RuleBindingSpec} {bindings : Bindings}
    (declared : rule.bindings = some spec) (reads : readsByCapture rule = true) (covers : CoverRight rule bindings) :
    DeclaredInstantiation.declaredReduct? rule spec (captureSites rule)
        (DeclaredInstantiation.support (captureSites rule) bindings) bindings =
      some (applyBindingsScoped (captureSites rule) bindings 0 rule.right) := by
  simp only [readsByCapture, declared, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at reads
  set support := DeclaredInstantiation.support (captureSites rule) bindings
  set assigned := DeclaredInstantiation.assignment rule spec (captureSites rule) support bindings
  have perEntry : ∀ entry ∈ CaptureBindingSpec.spineOccurrences (captureOf rule) .right [] 0 rule.right,
      ∃ contextual, CaptureBindingSpec.ReadsAsApplier rule spec support assigned (captureSites rule) (captureOf rule)
          entry contextual ∧
        ((CaptureBindingSpec.assignedValues assigned).find? (·.1 == entry.occurrence.name)).map (·.2) =
          (bindings.find? (·.1 == entry.occurrence.name)).map (·.2) := by
    intro entry inside
    obtain ⟨⟨⟨arguments, binding⟩, captured⟩, fits⟩ := reads entry inside
    obtain ⟨value, bound, spliced⟩ := covers entry inside
    obtain ⟨dependencies, declaredSorts, lengths⟩ := RuleBinding.arguments?_length arguments
    have arity : dependencies.length = captureOf rule entry.occurrence.name := by
      simpa using lengths.symm
    obtain ⟨entryFound, foundIs, valueIs⟩ :
        ∃ found, bindings.find? (·.1 == entry.occurrence.name) = some found ∧ found.2 = value := by
      unfold Bindings.lookup at bound
      cases found : bindings.find? (·.1 == entry.occurrence.name) with
      | none => simp [found] at bound
      | some pair => exact ⟨pair, rfl, by simpa [found] using bound⟩
    have member := List.mem_of_find?_eq_some foundIs
    have named : entryFound.1 = entry.occurrence.name := by simpa using List.find?_some foundIs
    have reach := DeclaredInstantiation.reach_le_support (sites := captureSites rule) member
    rw [named, valueIs] at reach
    have read := DeclaredInstantiation.contextualValue?_captureSpine (rule := rule) (sites := captureSites rule)
      (ambient := support) (value := value) declaredSorts binding arity reach
    have assignedIs : ScopedRuleMatching.lookup assigned entry.occurrence.name =
        some ⟨dependencies, support, value⟩ := by
      rw [DeclaredInstantiation.lookup_assignment, foundIs]
      simpa [← named, valueIs] using read
    refine ⟨⟨dependencies, support, value⟩, ⟨arguments, assignedIs, arity, rfl, ?_, ?_, fits, ?_⟩, ?_⟩
    · exact (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by
        have := reach
        simp only [captureOf] at this ⊢
        omega)
    · obtain ⟨depth, found⟩ := Option.isSome_iff_exists.mp captured
      simp [captureOf, found]
    · exact spliced
    · rw [CaptureBindingSpec.find?_assignedValues, foundIs]
      simp only [ScopedRuleMatching.lookup, Option.map_eq_some_iff] at assignedIs
      obtain ⟨pair, pairFound, pairValue⟩ := assignedIs
      simp [pairFound, pairValue, valueIs]
  unfold DeclaredInstantiation.declaredReduct? ScopedRuleMatching.reduct? ScopedRuleMatching.instantiateAt?
  rw [CaptureBindingSpec.instantiateWith?_eq_applyBindingsScoped [] 0 rule.right
    fun entry inside => (perEntry entry inside).imp fun _ held => held.1]
  congr 1
  exact CaptureBindingSpec.applyBindingsScoped_congr (captureOf rule) .right [] 0 rule.right
    fun entry inside => (perEntry entry inside).elim fun _ held => held.2

/-- **The binding sites of a quantified body**: those of the premise, with the parameter captured where
its collection is, ahead of every other site, so it shadows an earlier binding site of its name as
`bindParameter` shadows its value. A collection with no binding site is read at the root, as
`inPlaceDepth` reads a source. -/
def bodySites (sites : Pattern) (collection parameter : String) : Pattern :=
  .apply "" [.multiLambda ((captureDepth collection 0 sites).getD 0) [] (.fvar parameter), sites]

/-- The source and target of a step premise. -/
def stepEndpoints : Premise → Option (Pattern × Pattern)
  | .congruence source target => some (source, target)
  | .scopedStep premise => some (premise.source, premise.target)
  | _ => none

/-! ## Internal boundary policies -/

/-- The presentation policy keeps the literal internal premise boundaries. An equational policy
licenses ordinary matching at an explicitly equivalent presentation; it does not authorize a
normalizer, a typing transport, or a change to the outer rule matcher. A presented policy reads every
internal boundary through listed presentations of terms: a premise steps a listed presentation of its
child, its target is matched against a listed presentation of the result, and a relation's answers are
matched as listed presentations; the relation is asked about the instantiated arguments, as under the
other policies. A reading that presents each term one way lists one presentation. -/
inductive InternalBoundaryPolicy where
  | presentation
  | equational (theory : Setoid Pattern)
  | presented (present : Pattern → List Pattern)

/-- Ordinary target matching at a presentation related by the selected source theory. -/
def PresentedMatch (theory : Setoid Pattern) (schema value : Pattern) (bindings : Bindings) : Prop :=
  ∃ presented, theory.r value presented ∧ bindings ∈ matchPattern schema presented

/-- A relation query takes an actual provider or builtin tuple, chooses an equivalent tuple
presentation, and uses the ordinary argument matcher and binding merge. Provider dispatch still
receives the original instantiated request. -/
def PresentedQuery (theory : Setoid Pattern) (relEnv : RelationEnv) (language : LanguageDef)
    (bindings : Bindings) (relation : String) (arguments : List Pattern) (result : Bindings) : Prop :=
  ∃ tuple ∈ builtinRelationTuples language relation (arguments.map (applyBindings bindings)) ++
      relEnv.tuples relation (arguments.map (applyBindings bindings)),
    ∃ presented, List.Forall₂ theory.r tuple presented ∧
      ∃ extension ∈ matchRelationArgs bindings arguments presented,
        mergeBindings bindings extension = some result

/-- A relation query through listed presentations: the relation is asked about the instantiated
arguments, and each answer is matched, at listed presentations of its values, by the ordinary argument
matcher and merged. -/
def presentedQueryStep (present : Pattern → List Pattern) (relEnv : RelationEnv) (language : LanguageDef)
    (bindings : Bindings) (relation : String) (arguments : List Pattern) : List Bindings :=
  let request := arguments.map (applyBindings bindings)
  (builtinRelationTuples language relation request ++ relEnv.tuples relation request).flatMap fun tuple =>
    (List.sections (tuple.map present)).flatMap fun presented =>
      (matchRelationArgs bindings arguments presented).filterMap fun extension =>
        mergeBindings bindings extension

/-! ## Validity -/

mutual
/-- **A valid premise witness**: in a rule with binding sites `sites`, the premise holds from
`bindings`, producing `result`. -/
inductive PremiseValid (relEnv : RelationEnv) (language : LanguageDef) :
    Pattern → Bindings → Premise → Witness → Bindings →
      optParam InternalBoundaryPolicy .presentation → Prop
  | base {sites : Pattern} {bindings result : Bindings} {premise : Premise} :
      isBase premise = true → result ∈ premiseStepWithEnv relEnv language bindings premise →
      PremiseValid relEnv language sites bindings premise (.base result) result
  | step {sites : Pattern} {bindings matched result : Bindings} {premise : Premise}
      {source target candidate : Pattern} {step : Witness} :
      stepEndpoints premise = some (source, target) →
      StepValid relEnv language (applyBindingsScoped sites bindings (stepDepth sites premise) source) step candidate →
      matched ∈ matchPattern target candidate → mergeBindings bindings matched = some result →
      PremiseValid relEnv language sites bindings premise (.premiseStep step candidate matched result) result
  | forAll {sites : Pattern} {bindings : Bindings} {collection parameter : String} {body : Premise}
      {kind : CollType} {elements : List Pattern} {bodies : List Witness} :
      bindings.lookup collection = some (.collection kind elements none) →
      ForAllValid relEnv language (bodySites sites collection parameter) bindings parameter body elements bodies →
      PremiseValid relEnv language sites bindings (.forAll collection parameter body) (.forAll bodies) bindings
  | equationalFreshness {theory : Setoid Pattern} {sites : Pattern} {bindings result : Bindings}
      {condition : FreshnessCondition} :
      result ∈ premiseStepWithEnv relEnv language bindings (.freshness condition) →
      PremiseValid relEnv language sites bindings (.freshness condition) (.base result) result
        (.equational theory)
  | equationalQuery {theory : Setoid Pattern} {sites : Pattern} {bindings result : Bindings}
      {relation : String} {arguments : List Pattern} :
      PresentedQuery theory relEnv language bindings relation arguments result →
      PremiseValid relEnv language sites bindings (.relationQuery relation arguments) (.base result) result
        (.equational theory)
  | equationalStep {theory : Setoid Pattern} {sites : Pattern} {bindings matched result : Bindings}
      {premise : Premise} {source target redex contractum candidate : Pattern} {step : Witness} :
      stepEndpoints premise = some (source, target) →
      theory.r (applyBindingsScoped sites bindings (stepDepth sites premise) source) redex →
      StepValid relEnv language redex step contractum (.equational theory) →
      theory.r contractum candidate →
      PresentedMatch theory target candidate matched →
      mergeBindings bindings matched = some result →
      PremiseValid relEnv language sites bindings premise (.premiseStep step candidate matched result) result
        (.equational theory)
  | equationalForAll {theory : Setoid Pattern} {sites : Pattern} {bindings : Bindings}
      {collection parameter : String} {body : Premise} {kind : CollType} {elements : List Pattern}
      {bodies : List Witness} :
      bindings.lookup collection = some (.collection kind elements none) →
      ForAllValid relEnv language (bodySites sites collection parameter) bindings parameter body elements bodies
        (.equational theory) →
      PremiseValid relEnv language sites bindings (.forAll collection parameter body) (.forAll bodies) bindings
        (.equational theory)
  | presentedFreshness {present : Pattern → List Pattern} {sites : Pattern} {bindings result : Bindings}
      {condition : FreshnessCondition} :
      result ∈ premiseStepWithEnv relEnv language bindings (.freshness condition) →
      PremiseValid relEnv language sites bindings (.freshness condition) (.base result) result
        (.presented present)
  | presentedQuery {present : Pattern → List Pattern} {sites : Pattern} {bindings result : Bindings}
      {relation : String} {arguments : List Pattern} :
      result ∈ presentedQueryStep present relEnv language bindings relation arguments →
      PremiseValid relEnv language sites bindings (.relationQuery relation arguments) (.base result) result
        (.presented present)
  | presentedStep {present : Pattern → List Pattern} {sites : Pattern} {bindings matched result : Bindings}
      {premise : Premise} {source target redex contractum candidate : Pattern} {step : Witness} :
      stepEndpoints premise = some (source, target) →
      redex ∈ present (applyBindingsScoped sites bindings (stepDepth sites premise) source) →
      StepValid relEnv language redex step contractum (.presented present) →
      candidate ∈ present contractum → matched ∈ matchPattern target candidate →
      mergeBindings bindings matched = some result →
      PremiseValid relEnv language sites bindings premise (.premiseStep step candidate matched result) result
        (.presented present)
  | presentedForAll {present : Pattern → List Pattern} {sites : Pattern} {bindings : Bindings}
      {collection parameter : String} {body : Premise} {kind : CollType} {elements : List Pattern}
      {bodies : List Witness} :
      bindings.lookup collection = some (.collection kind elements none) →
      ForAllValid relEnv language (bodySites sites collection parameter) bindings parameter body elements bodies
        (.presented present) →
      PremiseValid relEnv language sites bindings (.forAll collection parameter body) (.forAll bodies) bindings
        (.presented present)

/-- **Valid evidence for a quantified body at each element**, read at the body's binding sites: the body
holds once the parameter is bound to the element. What the body binds stays inside it. -/
inductive ForAllValid (relEnv : RelationEnv) (language : LanguageDef) :
    Pattern → Bindings → String → Premise → List Pattern → List Witness →
      optParam InternalBoundaryPolicy .presentation → Prop
  | nil {sites : Pattern} {bindings : Bindings} {parameter : String} {body : Premise} :
      ForAllValid relEnv language sites bindings parameter body [] []
  | cons {sites : Pattern} {bindings result : Bindings} {parameter : String} {body : Premise}
      {element : Pattern} {elements : List Pattern} {witness : Witness} {witnesses : List Witness} :
      PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result →
      ForAllValid relEnv language sites bindings parameter body elements witnesses →
      ForAllValid relEnv language sites bindings parameter body (element :: elements) (witness :: witnesses)
  | equationalNil {theory : Setoid Pattern} {sites : Pattern} {bindings : Bindings} {parameter : String}
      {body : Premise} :
      ForAllValid relEnv language sites bindings parameter body [] [] (.equational theory)
  | equationalCons {theory : Setoid Pattern} {sites : Pattern} {bindings result : Bindings}
      {parameter : String} {body : Premise} {element : Pattern} {elements : List Pattern}
      {witness : Witness} {witnesses : List Witness} :
      PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
        (.equational theory) →
      ForAllValid relEnv language sites bindings parameter body elements witnesses (.equational theory) →
      ForAllValid relEnv language sites bindings parameter body (element :: elements) (witness :: witnesses)
        (.equational theory)
  | presentedNil {present : Pattern → List Pattern} {sites : Pattern} {bindings : Bindings} {parameter : String}
      {body : Premise} :
      ForAllValid relEnv language sites bindings parameter body [] [] (.presented present)
  | presentedCons {present : Pattern → List Pattern} {sites : Pattern} {bindings result : Bindings}
      {parameter : String} {body : Premise} {element : Pattern} {elements : List Pattern}
      {witness : Witness} {witnesses : List Witness} :
      PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
        (.presented present) →
      ForAllValid relEnv language sites bindings parameter body elements witnesses (.presented present) →
      ForAllValid relEnv language sites bindings parameter body (element :: elements) (witness :: witnesses)
        (.presented present)

/-- **Valid witnesses for a list of premises**, threading the bindings. -/
inductive PremisesValid (relEnv : RelationEnv) (language : LanguageDef) :
    Pattern → Bindings → List Premise → List Witness → Bindings →
      optParam InternalBoundaryPolicy .presentation → Prop
  | nil {sites : Pattern} (bindings : Bindings) : PremisesValid relEnv language sites bindings [] [] bindings
  | cons {sites : Pattern} {initial middle final : Bindings} {premise : Premise} {premises : List Premise}
      {witness : Witness} {witnesses : List Witness} :
      PremiseValid relEnv language sites initial premise witness middle →
      PremisesValid relEnv language sites middle premises witnesses final →
      PremisesValid relEnv language sites initial (premise :: premises) (witness :: witnesses) final
  | equationalNil {theory : Setoid Pattern} {sites : Pattern} (bindings : Bindings) :
      PremisesValid relEnv language sites bindings [] [] bindings (.equational theory)
  | equationalCons {theory : Setoid Pattern} {sites : Pattern} {initial middle final : Bindings}
      {premise : Premise} {premises : List Premise} {witness : Witness} {witnesses : List Witness} :
      PremiseValid relEnv language sites initial premise witness middle (.equational theory) →
      PremisesValid relEnv language sites middle premises witnesses final (.equational theory) →
      PremisesValid relEnv language sites initial (premise :: premises) (witness :: witnesses) final
        (.equational theory)
  | presentedNil {present : Pattern → List Pattern} {sites : Pattern} (bindings : Bindings) :
      PremisesValid relEnv language sites bindings [] [] bindings (.presented present)
  | presentedCons {present : Pattern → List Pattern} {sites : Pattern} {initial middle final : Bindings}
      {premise : Premise} {premises : List Premise} {witness : Witness} {witnesses : List Witness} :
      PremiseValid relEnv language sites initial premise witness middle (.presented present) →
      PremisesValid relEnv language sites middle premises witnesses final (.presented present) →
      PremisesValid relEnv language sites initial (premise :: premises) (witness :: witnesses) final
        (.presented present)

/-- **A valid step witness**: the rule at `index` matches the source (`matchRule`), its premises hold, and the
target is its reduct at the final bindings (`ruleReduct?`). -/
inductive StepValid (relEnv : RelationEnv) (language : LanguageDef) :
    Pattern → Witness → Pattern → optParam InternalBoundaryPolicy .presentation → Prop
  | rule {source target : Pattern} {index : ℕ} {rule : RewriteRule} {initial final : Bindings}
      {witnesses : List Witness} :
      language.rewrites[index]? = some rule →
      initial ∈ matchRule rule source →
      PremisesValid relEnv language (captureSites rule) initial rule.premises witnesses final →
      ruleReduct? rule final = some target →
      StepValid relEnv language source (.rule index initial witnesses) target
  | equationalRule {theory : Setoid Pattern} {source target : Pattern} {index : ℕ} {rule : RewriteRule}
      {initial final : Bindings} {witnesses : List Witness} :
      language.rewrites[index]? = some rule →
      initial ∈ matchRule rule source →
      PremisesValid relEnv language (captureSites rule) initial rule.premises witnesses final
        (.equational theory) →
      ruleReduct? rule final = some target →
      StepValid relEnv language source (.rule index initial witnesses) target (.equational theory)
  | presentedRule {present : Pattern → List Pattern} {source target : Pattern} {index : ℕ} {rule : RewriteRule}
      {initial final : Bindings} {witnesses : List Witness} :
      language.rewrites[index]? = some rule →
      initial ∈ matchRule rule source →
      PremisesValid relEnv language (captureSites rule) initial rule.premises witnesses final
        (.presented present) →
      ruleReduct? rule final = some target →
      StepValid relEnv language source (.rule index initial witnesses) target (.presented present)
end

/-- The same reference source family with an explicitly selected internal boundary policy. -/
def StepWith (policy : InternalBoundaryPolicy) (relEnv : RelationEnv) (language : LanguageDef)
    (source target : Pattern) : Prop :=
  ∃ witness, StepValid relEnv language source witness target policy

/-- **The reference step relation**: some witness is valid. -/
def Step (relEnv : RelationEnv) (language : LanguageDef) (source target : Pattern) : Prop :=
  ∃ witness, StepValid relEnv language source witness target

theorem stepWith_presentation (relEnv : RelationEnv) (language : LanguageDef) (source target : Pattern) :
    StepWith .presentation relEnv language source target ↔ Step relEnv language source target := Iff.rfl

/-! ## Checking a witness -/

variable (relEnv : RelationEnv) (language : LanguageDef)

mutual
/-- Check a step witness at a source, computing its target. -/
def checkStep (source : Pattern) : Witness → Option Pattern
  | .rule index initial witnesses =>
      match language.rewrites[index]? with
      | none => none
      | some rule =>
          if initial ∈ matchRule rule source then
            (checkPremises (captureSites rule) initial rule.premises witnesses).bind (ruleReduct? rule)
          else none
  | _ => none

/-- Check the witnesses of a list of premises, computing the final bindings. -/
def checkPremises (sites : Pattern) (bindings : Bindings) : List Premise → List Witness → Option Bindings
  | [], [] => some bindings
  | premise :: premises, witness :: witnesses =>
      match checkPremise sites bindings premise witness with
      | none => none
      | some middle => checkPremises sites middle premises witnesses
  | _, _ => none

/-- Check a premise witness, computing the bindings it produces. -/
def checkPremise (sites : Pattern) (bindings : Bindings) : Premise → Witness → Option Bindings
  | premise, .base result =>
      if isBase premise = true ∧ result ∈ premiseStepWithEnv relEnv language bindings premise then some result
      else none
  | premise, .premiseStep step candidate matched result =>
      match stepEndpoints premise with
      | none => none
      | some (source, target) =>
          if checkStep (applyBindingsScoped sites bindings (stepDepth sites premise) source) step = some candidate ∧
              matched ∈ matchPattern target candidate ∧ mergeBindings bindings matched = some result then
            some result
          else none
  | .forAll collection parameter body, .forAll bodies =>
      match bindings.lookup collection with
      | some (.collection _ elements none) =>
          if checkForAll (bodySites sites collection parameter) bindings parameter body elements bodies = true then
            some bindings
          else none
      | _ => none
  | _, _ => none

/-- Check the evidence for a quantified body at each element. -/
def checkForAll (sites : Pattern) (bindings : Bindings) (parameter : String) (body : Premise) :
    List Pattern → List Witness → Bool
  | [], [] => true
  | element :: elements, witness :: witnesses =>
      (checkPremise sites (bindParameter bindings parameter element) body witness).isSome &&
        checkForAll sites bindings parameter body elements witnesses
  | _, _ => false
end

/-! ## The checker decides validity -/

mutual
theorem checkStep_eq_some_iff : ∀ (witness : Witness) {source target : Pattern},
    checkStep relEnv language source witness = some target ↔ StepValid relEnv language source witness target
  | .rule index initial witnesses, source, target => by
    constructor
    · intro checked
      simp only [checkStep] at checked
      split at checked
      · cases checked
      · rename_i rule found
        split at checked
        · rename_i matched
          obtain ⟨final, premisesChecked, reduced⟩ := Option.bind_eq_some_iff.mp checked
          exact .rule found matched ((checkPremises_eq_some_iff witnesses).mp premisesChecked) reduced
        · cases checked
    · intro valid
      cases valid with
      | rule found matched premises reduced =>
        simp only [checkStep, found, matched, ↓reduceIte,
          (checkPremises_eq_some_iff witnesses).mpr premises, Option.bind_some, reduced]
  | .base _, _, _ => by
    simp only [checkStep, reduceCtorEq, false_iff]
    intro valid
    cases valid
  | .premiseStep _ _ _ _, _, _ => by
    simp only [checkStep, reduceCtorEq, false_iff]
    intro valid
    cases valid
  | .forAll _, _, _ => by
    simp only [checkStep, reduceCtorEq, false_iff]
    intro valid
    cases valid

theorem checkPremises_eq_some_iff : ∀ (witnesses : List Witness) {sites : Pattern} {bindings final : Bindings}
    {premises : List Premise},
    checkPremises relEnv language sites bindings premises witnesses = some final ↔
      PremisesValid relEnv language sites bindings premises witnesses final
  | [], sites, bindings, final, premises => by
    cases premises with
    | nil =>
      simp only [checkPremises, Option.some.injEq]
      constructor
      · rintro rfl
        exact .nil bindings
      · intro valid
        cases valid
        rfl
    | cons premise premises =>
      simp only [checkPremises, reduceCtorEq, false_iff]
      intro valid
      cases valid
  | witness :: witnesses, sites, bindings, final, premises => by
    cases premises with
    | nil =>
      simp only [checkPremises, reduceCtorEq, false_iff]
      intro valid
      cases valid
    | cons premise premises =>
      simp only [checkPremises]
      constructor
      · intro checked
        split at checked
        · cases checked
        · rename_i middle premiseChecked
          exact .cons ((checkPremise_eq_some_iff witness).mp premiseChecked)
            ((checkPremises_eq_some_iff witnesses).mp checked)
      · intro valid
        cases valid with
        | cons first rest =>
          rw [(checkPremise_eq_some_iff witness).mpr first]
          exact (checkPremises_eq_some_iff witnesses).mpr rest

theorem checkPremise_eq_some_iff : ∀ (witness : Witness) {sites : Pattern} {bindings result : Bindings}
    {premise : Premise},
    checkPremise relEnv language sites bindings premise witness = some result ↔
      PremiseValid relEnv language sites bindings premise witness result
  | .base produced, sites, bindings, result, premise => by
    simp only [checkPremise]
    constructor
    · intro checked
      split at checked
      · rename_i holds
        cases checked
        exact .base holds.1 holds.2
      · cases checked
    · intro valid
      cases valid with
      | base baseCase member => simp [baseCase, member]
  | .premiseStep step candidate matched produced, sites, bindings, result, premise => by
    simp only [checkPremise]
    constructor
    · intro checked
      split at checked
      · cases checked
      · rename_i source target endpoints
        split at checked
        · rename_i holds
          cases checked
          exact .step endpoints ((checkStep_eq_some_iff step).mp holds.1) holds.2.1 holds.2.2
        · cases checked
    · intro valid
      cases valid with
      | step endpoints stepped matchedMember merged =>
        rw [endpoints]
        simp only
        rw [ite_eq_left ⟨(checkStep_eq_some_iff step).mpr stepped, matchedMember, merged⟩]
  | .rule _ _ _, sites, bindings, result, premise => by
    cases premise <;> simp only [checkPremise, reduceCtorEq, false_iff] <;> intro valid <;> cases valid
  | .forAll bodies, sites, bindings, result, premise => by
    cases premise with
    | forAll collection parameter body =>
      simp only [checkPremise]
      constructor
      · intro checked
        split at checked
        · rename_i kind elements found
          split at checked
          · rename_i bodiesChecked
            cases checked
            exact .forAll found ((checkForAll_eq_true_iff bodies).mp bodiesChecked)
          · cases checked
        · cases checked
      · intro valid
        cases valid with
        | forAll found bodiesValid =>
          rw [found]
          simp only [(checkForAll_eq_true_iff bodies).mpr bodiesValid, ↓reduceIte]
    | freshness _ =>
      simp only [checkPremise, reduceCtorEq, false_iff]
      intro valid
      cases valid
    | relationQuery _ _ =>
      simp only [checkPremise, reduceCtorEq, false_iff]
      intro valid
      cases valid
    | congruence _ _ =>
      simp only [checkPremise, reduceCtorEq, false_iff]
      intro valid
      cases valid
    | scopedStep _ =>
      simp only [checkPremise, reduceCtorEq, false_iff]
      intro valid
      cases valid

theorem checkForAll_eq_true_iff : ∀ (bodies : List Witness) {sites : Pattern} {bindings : Bindings}
    {parameter : String} {body : Premise} {elements : List Pattern},
    checkForAll relEnv language sites bindings parameter body elements bodies = true ↔
      ForAllValid relEnv language sites bindings parameter body elements bodies
  | [], sites, bindings, parameter, body, elements => by
    cases elements with
    | nil =>
      simp only [checkForAll, true_iff]
      exact .nil
    | cons _ _ =>
      simp only [checkForAll, Bool.false_eq_true, false_iff]
      intro valid
      cases valid
  | witness :: witnesses, sites, bindings, parameter, body, elements => by
    cases elements with
    | nil =>
      simp only [checkForAll, Bool.false_eq_true, false_iff]
      intro valid
      cases valid
    | cons element elements =>
      simp only [checkForAll, Bool.and_eq_true, Option.isSome_iff_exists]
      constructor
      · rintro ⟨⟨result, checked⟩, rest⟩
        exact .cons ((checkPremise_eq_some_iff witness).mp checked) ((checkForAll_eq_true_iff witnesses).mp rest)
      · intro valid
        cases valid with
        | cons head tail =>
          exact ⟨⟨_, (checkPremise_eq_some_iff witness).mpr head⟩, (checkForAll_eq_true_iff witnesses).mpr tail⟩
end

/-- **A step is decided by checking its witness.** -/
theorem step_iff_exists_check {source target : Pattern} :
    Step relEnv language source target ↔ ∃ witness, checkStep relEnv language source witness = some target :=
  ⟨fun ⟨witness, valid⟩ => ⟨witness, (checkStep_eq_some_iff relEnv language witness).mpr valid⟩,
    fun ⟨witness, checked⟩ => ⟨witness, (checkStep_eq_some_iff relEnv language witness).mp checked⟩⟩

/-! ## Literal specialization and explicit equation boundaries -/

variable {relEnv language}

private theorem tuple_presented_refl (theory : Setoid Pattern) (tuple : List Pattern) :
    List.Forall₂ theory.r tuple tuple := by
  induction tuple with
  | nil => exact .nil
  | cons value rest ih => exact .cons (theory.iseqv.refl value) ih

private theorem tuple_eq_of_presented {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second)
    {first second : List Pattern} (related : List.Forall₂ theory.r first second) : first = second := by
  induction related with
  | nil => rfl
  | cons same rest ih => exact congrArg₂ List.cons ((literal _ _).mp same) ih

theorem PresentedMatch.of_literal (theory : Setoid Pattern) {schema value : Pattern} {bindings : Bindings}
    (matched : bindings ∈ matchPattern schema value) : PresentedMatch theory schema value bindings :=
  ⟨value,theory.iseqv.refl value,matched⟩

theorem PresentedMatch.iff_literal {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second)
    {schema value : Pattern} {bindings : Bindings} :
    PresentedMatch theory schema value bindings ↔ bindings ∈ matchPattern schema value := by
  constructor
  · rintro ⟨presented,same,matched⟩
    cases (literal _ _).mp same
    exact matched
  · exact PresentedMatch.of_literal theory

theorem PresentedQuery.of_literal (theory : Setoid Pattern) {bindings result : Bindings}
    {relation : String} {arguments : List Pattern}
    (member : result ∈ relationQueryStep relEnv language bindings relation arguments) :
    PresentedQuery theory relEnv language bindings relation arguments result := by
  simp only [relationQueryStep,List.mem_flatMap,List.mem_filterMap] at member
  obtain ⟨tuple,provided,extension,matched,merged⟩ := member
  exact ⟨tuple,provided,tuple,tuple_presented_refl theory tuple,extension,matched,merged⟩

theorem PresentedQuery.iff_literal {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second)
    {bindings result : Bindings} {relation : String} {arguments : List Pattern} :
    PresentedQuery theory relEnv language bindings relation arguments result ↔
      result ∈ relationQueryStep relEnv language bindings relation arguments := by
  constructor
  · rintro ⟨tuple,provided,presented,same,extension,matched,merged⟩
    cases tuple_eq_of_presented literal same
    simp only [relationQueryStep,List.mem_flatMap,List.mem_filterMap]
    exact ⟨tuple,provided,extension,matched,merged⟩
  · exact PresentedQuery.of_literal theory

mutual
/-- A literal witness remains valid for an explicit equational internal policy. The original
provider dispatch, witnesses, final bindings and outer rule match are retained. -/
theorem stepValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witness : Witness) {source target : Pattern},
    StepValid relEnv language source witness target →
      StepValid relEnv language source witness target (.equational theory)
  | .rule _ _ witnesses, _, _, valid => by
      cases valid with
      | rule found matched premises reduced =>
          exact .equationalRule found matched (premisesValid_equational_of_presentation theory witnesses premises)
            reduced
  | .base _, _, _, valid => by cases valid
  | .premiseStep _ _ _ _, _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem premiseValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witness : Witness) {sites : Pattern} {initial final : Bindings} {premise : Premise},
    PremiseValid relEnv language sites initial premise witness final →
      PremiseValid relEnv language sites initial premise witness final (.equational theory)
  | .base _, _, _, _, premise, valid => by
      cases valid with
      | base baseCase member =>
          cases premise with
          | freshness condition => exact .equationalFreshness member
          | relationQuery relation arguments =>
              exact .equationalQuery (PresentedQuery.of_literal theory member)
          | _ => cases baseCase
  | .premiseStep step candidate _ _, _, _, _, _, valid => by
      cases valid with
      | step endpoints stepped matched merged =>
          exact .equationalStep endpoints (theory.iseqv.refl _)
            (stepValid_equational_of_presentation theory step stepped) (theory.iseqv.refl _)
            (PresentedMatch.of_literal theory matched) merged
  | .forAll bodies, _, _, _, _, valid => by
      cases valid with
      | forAll selected body =>
          exact .equationalForAll selected (forAllValid_equational_of_presentation theory bodies body)
  | .rule _ _ _, _, _, _, _, valid => by cases valid

theorem premisesValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witnesses : List Witness) {sites : Pattern} {initial final : Bindings} {premises : List Premise},
    PremisesValid relEnv language sites initial premises witnesses final →
      PremisesValid relEnv language sites initial premises witnesses final (.equational theory)
  | [], _, _, _, _, valid => by
      cases valid
      exact .equationalNil _
  | witness :: witnesses, _, _, _, _, valid => by
      cases valid with
      | cons first rest =>
          exact .equationalCons (premiseValid_equational_of_presentation theory witness first)
            (premisesValid_equational_of_presentation theory witnesses rest)

theorem forAllValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witnesses : List Witness) {sites : Pattern} {bindings : Bindings} {parameter : String}
      {body : Premise} {elements : List Pattern},
    ForAllValid relEnv language sites bindings parameter body elements witnesses →
      ForAllValid relEnv language sites bindings parameter body elements witnesses (.equational theory)
  | [], _, _, _, _, _, valid => by
      cases valid
      exact .equationalNil
  | witness :: witnesses, _, _, _, _, _, valid => by
      cases valid with
      | cons first rest =>
          exact .equationalCons (premiseValid_equational_of_presentation theory witness first)
            (forAllValid_equational_of_presentation theory witnesses rest)
end

mutual
/-- If the selected source theory is equality, the equational policy has exactly the literal
witnesses. This includes recursive child steps and local quantifier rebinding. -/
theorem stepValid_presentation_of_equational {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) :
    ∀ (witness : Witness) {source target : Pattern},
    StepValid relEnv language source witness target (.equational theory) →
      StepValid relEnv language source witness target
  | .rule _ _ witnesses, _, _, valid => by
      cases valid with
      | equationalRule found matched premises reduced =>
          exact .rule found matched (premisesValid_presentation_of_equational literal witnesses premises) reduced
  | .base _, _, _, valid => by cases valid
  | .premiseStep _ _ _ _, _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem premiseValid_presentation_of_equational {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) :
    ∀ (witness : Witness) {sites : Pattern} {initial final : Bindings} {premise : Premise},
    PremiseValid relEnv language sites initial premise witness final (.equational theory) →
      PremiseValid relEnv language sites initial premise witness final
  | .base _, _, _, _, _, valid => by
      cases valid with
      | equationalFreshness member => exact .base rfl member
      | equationalQuery query => exact .base rfl ((PresentedQuery.iff_literal literal).mp query)
  | .premiseStep step candidate _ _, _, _, _, _, valid => by
      cases valid with
      | equationalStep endpoints before stepped after matched merged =>
          have ordinaryStep := stepValid_presentation_of_equational literal step stepped
          rw [← (literal _ _).mp before,(literal _ _).mp after] at ordinaryStep
          exact .step endpoints ordinaryStep ((PresentedMatch.iff_literal literal).mp matched) merged
  | .forAll bodies, _, _, _, _, valid => by
      cases valid with
      | equationalForAll selected body =>
          exact .forAll selected (forAllValid_presentation_of_equational literal bodies body)
  | .rule _ _ _, _, _, _, _, valid => by cases valid

theorem premisesValid_presentation_of_equational {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) :
    ∀ (witnesses : List Witness) {sites : Pattern} {initial final : Bindings} {premises : List Premise},
    PremisesValid relEnv language sites initial premises witnesses final (.equational theory) →
      PremisesValid relEnv language sites initial premises witnesses final
  | [], _, _, _, _, valid => by
      cases valid
      exact .nil _
  | witness :: witnesses, _, _, _, _, valid => by
      cases valid with
      | equationalCons first rest =>
          exact .cons (premiseValid_presentation_of_equational literal witness first)
            (premisesValid_presentation_of_equational literal witnesses rest)

theorem forAllValid_presentation_of_equational {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) :
    ∀ (witnesses : List Witness) {sites : Pattern} {bindings : Bindings} {parameter : String}
      {body : Premise} {elements : List Pattern},
    ForAllValid relEnv language sites bindings parameter body elements witnesses (.equational theory) →
      ForAllValid relEnv language sites bindings parameter body elements witnesses
  | [], _, _, _, _, _, valid => by
      cases valid
      exact .nil
  | witness :: witnesses, _, _, _, _, _, valid => by
      cases valid with
      | equationalCons first rest =>
          exact .cons (premiseValid_presentation_of_equational literal witness first)
            (forAllValid_presentation_of_equational literal witnesses rest)
end

theorem stepWith_equational_of_presentation (theory : Setoid Pattern) {source target : Pattern}
    (stepped : Step relEnv language source target) : StepWith (.equational theory) relEnv language source target := by
  obtain ⟨witness,valid⟩ := stepped
  exact ⟨witness,stepValid_equational_of_presentation theory witness valid⟩

theorem stepWith_equational_iff_presentation {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) {source target : Pattern} :
    StepWith (.equational theory) relEnv language source target ↔ Step relEnv language source target :=
  ⟨fun ⟨witness,valid⟩ => ⟨witness,stepValid_presentation_of_equational literal witness valid⟩,
    stepWith_equational_of_presentation theory⟩

#print axioms stepWith_presentation
#print axioms PresentedMatch.of_literal
#print axioms PresentedMatch.iff_literal
#print axioms PresentedQuery.of_literal
#print axioms PresentedQuery.iff_literal
#print axioms stepValid_equational_of_presentation
#print axioms premiseValid_equational_of_presentation
#print axioms premisesValid_equational_of_presentation
#print axioms forAllValid_equational_of_presentation
#print axioms stepValid_presentation_of_equational
#print axioms premiseValid_presentation_of_equational
#print axioms premisesValid_presentation_of_equational
#print axioms forAllValid_presentation_of_equational
#print axioms stepWith_equational_of_presentation
#print axioms stepWith_equational_iff_presentation

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
