module

public import Mettapedia.OSLF.MeTTaIL.ContextualStepFuel
public import Mettapedia.OSLF.MeTTaIL.PremiseQueries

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
  (`Guard.observe`) reads at the indicated argument positions;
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
A congruence premise is the case `k = 0`, and so is a scoped premise without binders. The source is instantiated
by the capture convention (`applyBindingsMoved?`): each value is moved from its capture depth to the depth where the
source uses it, lifted when the use is deeper and lowered when it is shallower, and the premise has no instance when a
value uses a binder it would leave. The target's metavariables are captured at the step depth; a quantified premise
steps at the depth of its body (`premiseStepDepth?`).

**Quantified premises.** `forAll collection parameter body` holds when the metavariable `collection`
is bound to a closed collection and, at each element, the body holds with `parameter` bound to it
(`bindParameter`, which every evaluator of premises shares). What the body binds stays inside it: the
premise passes its bindings on unchanged. The parameter denotes an element of the collection, and the
element was captured where the collection was, so the body reads its binding sites with the parameter
captured at the collection's depth (`bodySites`).
-/


@[expose] public section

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

/-- **The produced side uses every value under at least its capture binders**: each metavariable the matched side
captures is used under as many binders as it was captured under, or more. -/
def keepsCaptures (matched produced : Pattern) : Bool :=
  (CaptureBindingSpec.spineOccurrences (fun _ => 0) .right [] 0 produced).all fun entry =>
    (captureDepth entry.occurrence.name 0 matched).all fun captured => decide (captured ≤ entry.depth)

theorem applyBindingsMoved?_apply (lhs : Pattern) (bindings : Bindings) (d : ℕ) (label : String)
    (arguments : List Pattern) :
    applyBindingsMoved? lhs bindings d (.apply label arguments) =
      (applyBindingsMovedList? lhs bindings d arguments).map (.apply label) := by
  simp only [applyBindingsMoved?]

theorem applyBindingsMoved?_collection (lhs : Pattern) (bindings : Bindings) (d : ℕ) (kind : CollType)
    (elements : List Pattern) (rest : Option String) :
    applyBindingsMoved? lhs bindings d (.collection kind elements rest) =
      (applyBindingsMovedList? lhs bindings d elements).bind fun es =>
        (restSpliceMoved? lhs bindings d kind rest).map fun spliced => .collection kind (es ++ spliced.1) spliced.2 := by
  simp only [applyBindingsMoved?]

theorem applyBindingsMovedList?_nil (lhs : Pattern) (bindings : Bindings) (d : ℕ) :
    applyBindingsMovedList? lhs bindings d [] = some [] := by
  simp only [applyBindingsMovedList?]

theorem applyBindingsMovedList?_cons (lhs : Pattern) (bindings : Bindings) (d : ℕ) (pattern : Pattern)
    (patterns : List Pattern) :
    applyBindingsMovedList? lhs bindings d (pattern :: patterns) =
      (applyBindingsMoved? lhs bindings d pattern).bind fun q =>
        (applyBindingsMovedList? lhs bindings d patterns).map fun qs => q :: qs := by
  simp only [applyBindingsMovedList?]

private theorem mapM_moveBVars_of_le {capture use : ℕ} (le : capture ≤ use) :
    ∀ values : List Pattern,
      values.mapM (moveBVars capture use) = some (values.map (Substitution.liftBVars 0 (use - capture)))
  | [] => rfl
  | value :: values => by
      simp [List.mapM_cons, moveBVars, le, mapM_moveBVars_of_le le values]

mutual
/-- **When every use is at least as deep as its capture, instantiation by the capture convention is the scope-correct
applier.** -/
theorem applyBindingsMoved?_of_keeps {sites : Pattern} {bindings : Bindings} :
    ∀ (path : List Nat) (depth : ℕ) (pattern : Pattern),
      (∀ entry ∈ CaptureBindingSpec.spineOccurrences (fun _ => 0) .right path depth pattern,
        (captureDepth entry.occurrence.name 0 sites).all (fun captured => decide (captured ≤ entry.depth)) = true) →
      applyBindingsMoved? sites bindings depth pattern = some (applyBindingsScoped sites bindings depth pattern)
  | _, _, .bvar _, _ => rfl
  | path, depth, .fvar name, keeps => by
      have here := keeps _ (List.mem_singleton_self _)
      simp only [applyBindingsMoved?, applyBindingsScoped]
      cases bindings.find? (·.1 == name) with
      | none => rfl
      | some found =>
          obtain ⟨_, value⟩ := found
          simp only
          cases captured : captureDepth name 0 sites with
          | none => rfl
          | some dc =>
              simp only [captured, Option.all_some, decide_eq_true_eq] at here
              simp [moveBVars, here]
  | path, depth, .apply label arguments, keeps => by
      simp only [CaptureBindingSpec.spineOccurrences] at keeps
      simp only [applyBindingsMoved?, applyBindingsScoped,
        applyBindingsMovedList?_of_keeps path depth 0 arguments keeps, Option.map_some]
  | path, depth, .lambda _ body, keeps => by
      simp only [CaptureBindingSpec.spineOccurrences] at keeps
      simp only [applyBindingsMoved?, applyBindingsScoped,
        applyBindingsMoved?_of_keeps (path ++ [0]) (depth + 1) body keeps, Option.map_some]
  | path, depth, .multiLambda arity _ body, keeps => by
      simp only [CaptureBindingSpec.spineOccurrences] at keeps
      simp only [applyBindingsMoved?, applyBindingsScoped,
        applyBindingsMoved?_of_keeps (path ++ [0]) (depth + arity) body keeps, Option.map_some]
  | path, depth, .subst body replacement, keeps => by
      simp only [CaptureBindingSpec.spineOccurrences, List.mem_append] at keeps
      simp only [applyBindingsMoved?, applyBindingsScoped,
        applyBindingsMoved?_of_keeps (path ++ [1]) depth replacement (fun entry inside => keeps entry (.inr inside)),
        applyBindingsMoved?_of_keeps (path ++ [0]) (depth + 1) body (fun entry inside => keeps entry (.inl inside)),
        Option.bind_some, Option.map_some]
  | path, depth, .collection kind elements rest, keeps => by
      simp only [CaptureBindingSpec.spineOccurrences, List.mem_append] at keeps
      have elementsSame := applyBindingsMovedList?_of_keeps (sites := sites) (bindings := bindings) path depth 0
        elements fun entry inside => keeps entry (.inl inside)
      have restSame : restSpliceMoved? sites bindings depth kind rest = some (restSplice sites bindings depth kind rest) := by
        cases rest with
        | none => rfl
        | some name =>
            have here := keeps ⟨⟨name, .right, path ++ [elements.length], CaptureBindingSpec.captureSpine 0 depth⟩,
              depth, some kind⟩ (.inr (by simp))
            simp only [restSpliceMoved?, restSplice]
            cases bindings.find? (·.1 == name) with
            | none => rfl
            | some pair =>
                obtain ⟨key, value⟩ := pair
                cases value with
                | collection boundKind members tail =>
                    cases tail with
                    | some _ => rfl
                    | none =>
                        simp only
                        split
                        · cases captured : captureDepth name 0 sites with
                          | none => rfl
                          | some dc =>
                              simp only [captured, Option.all_some, decide_eq_true_eq] at here
                              simp [mapM_moveBVars_of_le here]
                        · rfl
                | bvar _ => rfl
                | fvar _ => rfl
                | apply _ _ => rfl
                | lambda _ _ => rfl
                | multiLambda _ _ _ => rfl
                | subst _ _ => rfl
      simp only [applyBindingsMoved?, applyBindingsScoped, elementsSame, restSame, Option.bind_some, Option.map_some]

/-- When every use is at least as deep as its capture, along a list. -/
theorem applyBindingsMovedList?_of_keeps {sites : Pattern} {bindings : Bindings} :
    ∀ (path : List Nat) (depth index : ℕ) (patterns : List Pattern),
      (∀ entry ∈ CaptureBindingSpec.spineOccurrencesList (fun _ => 0) .right path depth index patterns,
        (captureDepth entry.occurrence.name 0 sites).all (fun captured => decide (captured ≤ entry.depth)) = true) →
      applyBindingsMovedList? sites bindings depth patterns = some (applyBindingsScopedList sites bindings depth patterns)
  | _, _, _, [], _ => rfl
  | path, depth, index, pattern :: patterns, keeps => by
      simp only [CaptureBindingSpec.spineOccurrencesList, List.mem_append] at keeps
      simp only [applyBindingsMovedList?, applyBindingsScopedList,
        applyBindingsMoved?_of_keeps (path ++ [index]) depth pattern (fun entry inside => keeps entry (.inl inside)),
        applyBindingsMovedList?_of_keeps path depth (index + 1) patterns (fun entry inside => keeps entry (.inr inside)),
        Option.bind_some, Option.map_some]
end

mutual
/-- **Instantiation by the capture convention reads only the capture depths and the values of the metavariables that
occur.** -/
theorem applyBindingsMoved?_congr {first second : Pattern} {firstBindings secondBindings : Bindings} :
    ∀ (path : List Nat) (depth : ℕ) (pattern : Pattern),
      (∀ entry ∈ CaptureBindingSpec.spineOccurrences (fun _ => 0) .right path depth pattern,
        captureDepth entry.occurrence.name 0 first = captureDepth entry.occurrence.name 0 second ∧
          firstBindings.find? (·.1 == entry.occurrence.name) = secondBindings.find? (·.1 == entry.occurrence.name)) →
      applyBindingsMoved? first firstBindings depth pattern = applyBindingsMoved? second secondBindings depth pattern
  | _, _, .bvar _, _ => rfl
  | path, depth, .fvar name, agree => by
      have here := agree _ (List.mem_singleton_self _)
      simp only [applyBindingsMoved?, here.1, here.2]
  | path, depth, .apply label arguments, agree => by
      simp only [CaptureBindingSpec.spineOccurrences] at agree
      simp only [applyBindingsMoved?, applyBindingsMovedList?_congr path depth 0 arguments agree]
  | path, depth, .lambda _ body, agree => by
      simp only [CaptureBindingSpec.spineOccurrences] at agree
      simp only [applyBindingsMoved?, applyBindingsMoved?_congr (path ++ [0]) (depth + 1) body agree]
  | path, depth, .multiLambda arity _ body, agree => by
      simp only [CaptureBindingSpec.spineOccurrences] at agree
      simp only [applyBindingsMoved?, applyBindingsMoved?_congr (path ++ [0]) (depth + arity) body agree]
  | path, depth, .subst body replacement, agree => by
      simp only [CaptureBindingSpec.spineOccurrences, List.mem_append] at agree
      simp only [applyBindingsMoved?,
        applyBindingsMoved?_congr (path ++ [1]) depth replacement (fun entry inside => agree entry (.inr inside)),
        applyBindingsMoved?_congr (path ++ [0]) (depth + 1) body (fun entry inside => agree entry (.inl inside))]
  | path, depth, .collection kind elements rest, agree => by
      simp only [CaptureBindingSpec.spineOccurrences, List.mem_append] at agree
      have elementsSame := applyBindingsMovedList?_congr (first := first) (second := second)
        (firstBindings := firstBindings) (secondBindings := secondBindings) path depth 0 elements
        fun entry inside => agree entry (.inl inside)
      have restSame : restSpliceMoved? first firstBindings depth kind rest =
          restSpliceMoved? second secondBindings depth kind rest := by
        cases rest with
        | none => rfl
        | some name =>
            have here := agree ⟨⟨name, .right, path ++ [elements.length], CaptureBindingSpec.captureSpine 0 depth⟩,
              depth, some kind⟩ (.inr (by simp))
            simp only [restSpliceMoved?, here.1, here.2]
      simp only [applyBindingsMoved?, elementsSame, restSame]

/-- Instantiation by the capture convention reads only the metavariables that occur, along a list. -/
theorem applyBindingsMovedList?_congr {first second : Pattern} {firstBindings secondBindings : Bindings} :
    ∀ (path : List Nat) (depth index : ℕ) (patterns : List Pattern),
      (∀ entry ∈ CaptureBindingSpec.spineOccurrencesList (fun _ => 0) .right path depth index patterns,
        captureDepth entry.occurrence.name 0 first = captureDepth entry.occurrence.name 0 second ∧
          firstBindings.find? (·.1 == entry.occurrence.name) = secondBindings.find? (·.1 == entry.occurrence.name)) →
      applyBindingsMovedList? first firstBindings depth patterns =
        applyBindingsMovedList? second secondBindings depth patterns
  | _, _, _, [], _ => rfl
  | path, depth, index, pattern :: patterns, agree => by
      simp only [CaptureBindingSpec.spineOccurrencesList, List.mem_append] at agree
      simp only [applyBindingsMovedList?,
        applyBindingsMoved?_congr (path ++ [index]) depth pattern (fun entry inside => agree entry (.inl inside)),
        applyBindingsMovedList?_congr path depth (index + 1) patterns (fun entry inside => agree entry (.inr inside))]
end

/-- **A produced side that keeps its captures is instantiated by the scope-correct applier.** -/
theorem applyBindingsMoved?_of_keepsCaptures {sites produced : Pattern} (keeps : keepsCaptures sites produced = true)
    (bindings : Bindings) :
    applyBindingsMoved? sites bindings 0 produced = some (applyBindingsScoped sites bindings 0 produced) :=
  applyBindingsMoved?_of_keeps [] 0 produced (List.all_eq_true.mp keeps)

/-- **Binding sites that capture every metavariable at the root keep every capture.** -/
theorem keepsCaptures_of_captureDepth_zero {sites : Pattern}
    (zero : ∀ name depth, captureDepth name 0 sites = some depth → depth = 0) (produced : Pattern) :
    keepsCaptures sites produced = true := by
  simp only [keepsCaptures, List.all_eq_true]
  intro entry _
  cases captured : captureDepth entry.occurrence.name 0 sites with
  | none => rfl
  | some depth => simp [zero _ _ captured]

/-- **Binding sites without a binder keep every capture**: each metavariable is captured at the root. -/
theorem keepsCaptures_of_binderFree {sites : Pattern} (free : binderFree sites = true) (produced : Pattern) :
    keepsCaptures sites produced = true := by
  simp only [keepsCaptures, List.all_eq_true]
  intro entry _
  cases captured : captureDepth entry.occurrence.name 0 sites with
  | none => rfl
  | some depth =>
      have zero := captureDepth_of_binderFree entry.occurrence.name 0 sites free depth captured
      simp [zero]

/-- Patterns each free of binders form a list free of binders. -/
theorem binderFreeList_of_mem : ∀ {patterns : List Pattern},
    (∀ pattern ∈ patterns, binderFree pattern = true) → binderFreeList patterns = true
  | [], _ => rfl
  | pattern :: patterns, each => by
      simp only [binderFreeList, Bool.and_eq_true]
      exact ⟨each pattern List.mem_cons_self, binderFreeList_of_mem fun other member =>
        each other (List.mem_cons_of_mem _ member)⟩

/-- **The binding sites of a schema whose premises are relation queries** are its matched side and the queries'
arguments, in order. -/
theorem captureSitesOf_queries (matched : Pattern) (queries : List (String × List Pattern)) :
    captureSitesOf matched (queries.map fun query => .relationQuery query.1 query.2) =
      .apply "" (matched :: queries.flatMap Prod.snd) := by
  have grows : ∀ (queries : List (String × List Pattern)) (sites : List Pattern),
      (queries.map fun query => Premise.relationQuery query.1 query.2).foldl
        (fun sites premise => sites ++ premiseSites sites premise) sites = sites ++ queries.flatMap Prod.snd := by
    intro queries
    induction queries with
    | nil => intro sites; simp
    | cons query queries ih =>
        intro sites
        simp only [List.map_cons, List.foldl_cons]
        rw [show premiseSites sites (Premise.relationQuery query.1 query.2) = query.2 from rfl, ih,
          List.flatMap_cons, List.append_assoc]
  simp only [captureSitesOf, grows, List.singleton_append]

/-- **A rule without premises whose left side has no binder keeps its captures.** -/
theorem keepsCaptures_of_premiseFree {rule : RewriteRule} (none : rule.premises = [])
    (free : binderFree rule.left = true) : keepsCaptures (captureSites rule) rule.right = true :=
  keepsCaptures_of_binderFree (by simp [captureSites, captureSitesOf, none, binderFree, binderFreeList, free]) _

/-- **A rule read by the scope-correct applier**: one without a declaration whose right side uses every value under at
least its capture binders (`keepsCaptures`), or one whose declaration gives each occurrence of its right side the
capture spine of its capture, and its metavariable all its capture binders, in order, at its binding occurrence, each
used under at least as many binders as it was captured under. -/
def readsByCapture (rule : RewriteRule) : Bool :=
  match rule.bindings with
  | none => keepsCaptures (captureSites rule) rule.right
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

/-! ## Inputs of calls

A rule parameter may occur for the first time in a step request. The
child then determines a value in the caller's frame. All later premises
must use that value. A witness already records the bindings returned
by the premise, so replay can read the solution there and check it
against both endpoints. No name search is required during replay.

The literal reading is useful for closed requests and as the semantics
of presentations in which an unassigned name denotes itself. Choosing
representatives at an internal boundary is independent of this choice.
-/

inductive Inputs where
  | literal
  | schematic
  deriving DecidableEq

namespace Inputs

/-- Repeated captures hold one open term. The presentation can attach
different display names to separate occurrences. Keep the concrete
value of the first occurrence when comparing the later ones. -/
def equality : Inputs → Pattern → Pattern → Bool
  | .literal => (· == ·)
  | .schematic => Frame.agrees

/-- Read an occurrence at its binding site. The same movement applies
to a later match and a returned value. At a shallower occurrence the
term is lifted back, including any references to the ambient context. -/
def atBinding (sites : Pattern) : OccurrenceReading :=
  fun name _ depth => moveBVars depth ((captureDepth name 0 sites).getD 0)

def leftValue (input : Inputs) (r : RewriteRule) : OccurrenceReading :=
  match input, r.bindings with
  | .schematic, none => atBinding r.left
  | .schematic, some b => fun x =>
    if RuleBinding.implicitCapture r b x then atBinding r.left x else ruleReading r x
  | .literal,_ => ruleReading r

abbrev matchLeft (input : Inputs) (r : RewriteRule) (s : Pattern) : List Bindings :=
  matchPatternReading input.equality (input.leftValue r) [] 0 r.left s

abbrev combine (input : Inputs) := mergeBindingsWith input.equality

@[simp] theorem combine_literal (bs xs : Bindings) :
    Inputs.literal.combine bs xs = mergeBindings bs xs := rfl

@[simp] theorem left_literal (r : RewriteRule) (s : Pattern) :
    Inputs.literal.matchLeft r s = matchRule r s := rfl

/-- Fixed calculations read unscoped values. The public reading gives
each guard the same frame as a recursive call at this position. -/
def scope : Inputs → Frame → Option Frame
  | .literal, _ => none
  | .schematic, f => some f

/-- The order comes from occurrences in the requested term. Only new
names can be supplied. A repeated occurrence shares its first value. -/
def missing (bs : Bindings) (source : Pattern) : List String :=
  (source.freeFvarNames.filter fun x => (bs.lookup x).isNone).eraseDups

def additions (names : List String) (result : Bindings) : Option Bindings :=
  names.mapM fun x => (result.lookup x).map (fun p => (x,p))

def enter? (input : Inputs) (bs : Bindings) (source : Pattern) (result : Bindings) : Option Bindings :=
  match input with
  | .literal => some bs
  | .schematic => do
    let extra ← additions (missing bs source) result
    mergeBindings bs extra

def next (input : Inputs) : Frame → Frame :=
  match input with
  | .literal => id
  | .schematic => fun f => {f with address := f.address.map Address.next}

def level (input : Inputs) : Frame → Premise → Nat :=
  match input with
  | .literal => fun f => stepDepth f.sites
  | .schematic => fun f p =>
    let stated := match p with
      | .scopedStep premise => f.depth + premise.binders.length
      | _ => f.depth
    if f.address.any Address.appliedSource then stated
    else if f.depth = 0 then stepDepth f.sites p
    else max stated (stepDepth f.sites p)

def send (input : Inputs) : Frame → Bindings → Nat → Pattern → Option Pattern :=
  match input with
  | .literal => fun f => applyBindingsMoved? f.sites
  | .schematic => fun f bs d s =>
    match f.address with
    | none => applyBindingsMoved? f.sites bs d s
    | some _ => f.instantiate 0 bs [] d s

abbrev request? (input : Inputs) (sites : Frame) (bs : Bindings) (d : Nat)
    (source : Pattern) (result : Bindings) : Option Pattern := do
  let known ← input.enter? bs source result
  input.send sites known d source

abbrev resolve? (input : Inputs) (bs : Bindings) (source : Pattern) (matched result : Bindings) :
    Option Bindings :=
  match input with
  | .literal => mergeBindings bs matched
  | .schematic => do
    let known ← input.enter? bs source result
    input.combine known matched

/-- Earlier binding sites have priority. A parameter first used inside a
request is at depth zero in the caller, even under a local abstraction.
The ordinary binder movement then keeps that abstraction private. -/
def inputSites (p : Premise) : List Pattern :=
  match stepEndpoints p with
  | none => []
  | some (s,_) => s.freeFvarNames.map Pattern.fvar

def sitesOf (input : Inputs) (lhs : Pattern) (ps : List Premise) : Pattern :=
  match input with
  | .literal => captureSitesOf lhs ps
  | .schematic => .apply "" (ps.foldl
      (fun seen p => seen ++ inputSites p ++ premiseSites seen p) [lhs])

def sites (input : Inputs) (r : RewriteRule) : Pattern :=
  match input with
  | .literal => captureSites r
  | .schematic =>
    let observed := input.sitesOf r.left r.premises
    match dependencySites r with
    | [] => observed
    | roots => .apply "" (roots ++ [observed])

def start (input : Inputs) (r : RewriteRule) : Frame :=
  match input with
  | .literal => ⟨captureSites r,none,0⟩
  | .schematic => ⟨input.sites r, Address.start r, 0⟩

def localSites (input : Inputs) : Frame → String → String → Premise → Frame :=
  match input with
  | .literal => fun outer collection parameter _ => ⟨bodySites outer.sites collection parameter,none,0⟩
  | .schematic => fun outer collection parameter p =>
    let here := bodySites outer.sites collection parameter
    let d := max outer.depth ((captureDepth collection 0 outer.sites).getD 0)
    let localInput := if d = 0 then inputSites p else
      (inputSites p).map (Pattern.multiLambda d [])
    let localAnswers := if d = 0 then premiseSites [here] p else
      match p with
      | .congruence s t => [.multiLambda (max d (inPlaceDepth here s)) [] t]
      | .scopedStep step => [.multiLambda (max (d + step.binders.length) (inPlaceDepth here step.source)) [] step.target]
      | .relationQuery _ args => args.map (Pattern.multiLambda d [])
      | _ => []
    ⟨.apply "" (here :: (localInput ++ localAnswers)), outer.address.map (Address.under parameter), d⟩

/-- An assigned head is applied to the arguments written at this occurrence.
Only a new binding has to be recovered by inverting the argument list. -/
abbrev outputs (input : Inputs) (sites : Frame) (depth : Nat) (target value : Pattern)
    (entered : Option Bindings) : List Bindings :=
  match input with
  | .literal => matchPattern target value
  | .schematic =>
    match sites.address with
    | none => matchPatternReading Frame.agrees (atBinding sites.sites) [] depth target value
    | some _ =>
      match entered with
      | none => []
      | some bs => matchPatternReading Frame.agrees (sites.compareAt bs 1) [] depth target value

end Inputs

/-- The order on conditions is the order in which their bindings
become available. A closed pattern spine can be installed once. A
result using other actual arguments needs the final assignment. -/
def computedResult (r : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  !readsByCapture r && (
    r.right.freeFvarNames.any (RuleBinding.implicitCapture r spec) ||
    spec.occurrences.any fun u =>
      u.site == .right && u.arguments.any fun p => !p.freeFvarNames.isEmpty)

def outputFrame (r : RewriteRule) (spec : RuleBindingSpec) : Frame :=
  ⟨Inputs.schematic.sites r, some {rule := r, spec}, 0⟩

/-- **The reduct of a rule** at its final bindings: its right side instantiated under its binding declaration, at
its binding sites. A rule without a declaration is read by the capture convention: each value is moved from its
capture depth to the depth of its use, and there is no reduct when a value would leave a binder it uses
(`applyBindingsMoved?`); when every use is at least as deep as its capture, this is the scope-correct applier
(`applyBindingsScoped`). A rule whose declaration reads by the capture convention (`readsByCapture`) is read by the
scope-correct applier. A rule with any other declaration has its declared reduct at the support of its bindings
(`DeclaredInstantiation.declaredReduct?`): the scoped instantiation at their contextual values, which gives no reduct
when a bound value is no instance of its binding occurrence. Both are the second-order instantiation of the right
side at the declaration, so on bindings that cover the right side the declared reduct of a declaration that reads by
capture is the applier's (`declaredReduct?_of_readsByCapture`), and which of the two is read there is not visible. For a schematic request the
binding declaration is interpreted at all the sites of the rule, including the first uses of inputs. -/
def ruleReduct? (rule : RewriteRule) (bindings : Bindings) (input : Inputs := .literal) : Option Pattern :=
  match input with
  | .literal =>
    match rule.bindings with
    | some spec =>
        if readsByCapture rule then some (applyBindingsScoped (captureSites rule) bindings 0 rule.right)
        else DeclaredInstantiation.declaredReduct? rule spec (captureSites rule)
          (DeclaredInstantiation.support (captureSites rule) bindings) bindings
    | none => applyBindingsMoved? (captureSites rule) bindings 0 rule.right
  | .schematic =>
    let here := Inputs.schematic.sites rule
    match rule.bindings with
    | none => applyBindingsMoved? here bindings 0 rule.right
    | some spec =>
      if computedResult rule spec then (outputFrame rule spec).finish bindings [] 0 rule.right
      else DeclaredInstantiation.declaredReduct? rule spec here
        (DeclaredInstantiation.support here bindings) bindings

/-- **A rule without a declaration whose binding sites have no binder reads by the capture convention.** -/
theorem readsByCapture_of_binderFree {rule : RewriteRule} (undeclared : rule.bindings = none)
    (free : binderFree (captureSites rule) = true) : readsByCapture rule = true := by
  simp only [readsByCapture, undeclared]
  exact keepsCaptures_of_binderFree free _

/-- **A rule without a declaration is instantiated by the capture convention.** -/
theorem ruleReduct?_of_undeclared_moved {rule : RewriteRule} (undeclared : rule.bindings = none)
    (bindings : Bindings) : ruleReduct? rule bindings = applyBindingsMoved? (captureSites rule) bindings 0 rule.right := by
  simp [ruleReduct?, undeclared]

/-- **A rule without a declaration whose uses keep their captures has the scope-correct applier's reduct.** -/
theorem ruleReduct?_of_undeclared {rule : RewriteRule} (undeclared : rule.bindings = none)
    (keeps : keepsCaptures (captureSites rule) rule.right = true) (bindings : Bindings) :
    ruleReduct? rule bindings = some (applyBindingsScoped (captureSites rule) bindings 0 rule.right) := by
  rw [ruleReduct?_of_undeclared_moved undeclared]
  exact applyBindingsMoved?_of_keepsCaptures keeps bindings

/-- **A rule read by the capture convention has the capture convention's reduct.** -/
theorem ruleReduct?_of_readsByCapture {rule : RewriteRule} (reads : readsByCapture rule = true)
    (bindings : Bindings) :
    ruleReduct? rule bindings = some (applyBindingsScoped (captureSites rule) bindings 0 rule.right) := by
  cases decl : rule.bindings with
  | some spec => simp only [ruleReduct?, decl, reads, ite_true]
  | none =>
    simp only [readsByCapture, decl] at reads
    exact ruleReduct?_of_undeclared decl reads bindings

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
  | none => rw [sites, right]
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

mutual
private theorem spineOccurrences_depths (first second : String → ℕ) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : ℕ) (pattern : Pattern),
      (CaptureBindingSpec.spineOccurrences first site path depth pattern).map (fun e => (e.occurrence.name, e.depth)) =
        (CaptureBindingSpec.spineOccurrences second site path depth pattern).map
          (fun e => (e.occurrence.name, e.depth))
  | _, _, .bvar _ => rfl
  | _, _, .fvar _ => rfl
  | path, depth, .apply _ arguments => by
      simp only [CaptureBindingSpec.spineOccurrences]
      exact spineOccurrencesList_depths first second site path depth 0 arguments
  | path, depth, .lambda _ body => by
      simp only [CaptureBindingSpec.spineOccurrences]
      exact spineOccurrences_depths first second site (path ++ [0]) (depth + 1) body
  | path, depth, .multiLambda arity _ body => by
      simp only [CaptureBindingSpec.spineOccurrences]
      exact spineOccurrences_depths first second site (path ++ [0]) (depth + arity) body
  | path, depth, .subst body replacement => by
      simp only [CaptureBindingSpec.spineOccurrences, List.map_append,
        spineOccurrences_depths first second site (path ++ [0]) (depth + 1) body,
        spineOccurrences_depths first second site (path ++ [1]) depth replacement]
  | path, depth, .collection kind elements rest => by
      simp only [CaptureBindingSpec.spineOccurrences, List.map_append,
        spineOccurrencesList_depths first second site path depth 0 elements, List.map_map]
      rfl

private theorem spineOccurrencesList_depths (first second : String → ℕ) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : ℕ) (patterns : List Pattern),
      (CaptureBindingSpec.spineOccurrencesList first site path depth index patterns).map
          (fun e => (e.occurrence.name, e.depth)) =
        (CaptureBindingSpec.spineOccurrencesList second site path depth index patterns).map
          (fun e => (e.occurrence.name, e.depth))
  | _, _, _, [] => rfl
  | path, depth, index, pattern :: patterns => by
      simp only [CaptureBindingSpec.spineOccurrencesList, List.map_append,
        spineOccurrences_depths first second site (path ++ [index]) depth pattern,
        spineOccurrencesList_depths first second site path depth (index + 1) patterns]
end

/-- **A rule read by the scope-correct applier uses every value at least as deep as its capture**, with a declaration
or without. -/
theorem keepsCaptures_of_readsByCapture {rule : RewriteRule} (reads : readsByCapture rule = true) :
    keepsCaptures (captureSites rule) rule.right = true := by
  unfold readsByCapture at reads
  split at reads
  · exact reads
  · simp only [keepsCaptures, List.all_eq_true]
    intro entry inside
    have paired : (entry.occurrence.name, entry.depth) ∈
        (CaptureBindingSpec.spineOccurrences (captureOf rule) .right [] 0 rule.right).map
          (fun e => (e.occurrence.name, e.depth)) := by
      rw [← spineOccurrences_depths (fun _ => 0) _ .right [] 0 rule.right]
      exact List.mem_map.mpr ⟨entry, inside, rfl⟩
    obtain ⟨other, otherInside, same⟩ := List.mem_map.mp paired
    have held := List.all_eq_true.mp reads other otherInside
    simp only [Bool.and_eq_true, decide_eq_true_eq] at held
    obtain ⟨⟨_, captured⟩, fits⟩ := held
    simp only [Prod.mk.injEq] at same
    obtain ⟨depth, found⟩ := Option.isSome_iff_exists.mp captured
    rw [← same.1, found]
    simp only [captureOf, found, Option.getD_some] at fits
    simpa [← same.2] using fits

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
  have keeps : keepsCaptures (captureSites rule) rule.right = true := by
    simp only [keepsCaptures, List.all_eq_true]
    intro entry inside
    have paired : (entry.occurrence.name, entry.depth) ∈
        (CaptureBindingSpec.spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right).map
          (fun e => (e.occurrence.name, e.depth)) := by
      rw [← spineOccurrences_depths (fun _ => 0) _ .right [] 0 rule.right]
      exact List.mem_map.mpr ⟨entry, inside, rfl⟩
    obtain ⟨other, otherInside, same⟩ := List.mem_map.mp paired
    obtain ⟨-, captured, fits⟩ := reads other otherInside
    simp only [Prod.mk.injEq] at same
    rw [← same.1, captured]
    simpa [← same.2] using fits
  rw [ruleReduct?_of_readsByCapture (readsByCapture_captureBindingSpec distinct reads),
    ruleReduct?_of_undeclared undeclared keeps]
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

/-- **The depth at which a premise steps**: a step premise's step depth (`stepDepth`), and a quantified premise's
that of its body at the body's binding sites (`bodySites`); a relation query and a freshness test step nothing. -/
def premiseStepDepth? (sites : Pattern) : Premise → Option ℕ
  | .congruence source target => some (stepDepth sites (.congruence source target))
  | .scopedStep premise => some (stepDepth sites (.scopedStep premise))
  | .forAll collection parameter body => premiseStepDepth? (bodySites sites collection parameter) body
  | .relationQuery _ _ => none
  | .freshness _ => none

/-! ## Binding sites at the root -/

/-- **A premise that adds binding sites only at the root**: a step premise with no local binder whose target has no
binder, a relation query whose arguments have none, or a premise that adds no site. -/
def addsRootSites : Premise → Bool
  | .congruence _ target => binderFree target
  | .scopedStep premise => premise.binders.isEmpty && binderFree premise.target
  | .relationQuery _ arguments => binderFreeList arguments
  | .freshness _ => true
  | .forAll _ _ _ => true

theorem captureDepthList_some_mem {name : String} {depth found : ℕ} :
    ∀ {patterns : List Pattern}, captureDepthList name depth patterns = some found →
      ∃ pattern ∈ patterns, captureDepth name depth pattern = some found
  | [], listed => by simp [captureDepthList] at listed
  | pattern :: patterns, listed => by
      simp only [captureDepthList] at listed
      split at listed
      · rename_i here
        cases listed
        exact ⟨pattern, List.mem_cons_self, here⟩
      · obtain ⟨other, inside, there⟩ := captureDepthList_some_mem listed
        exact ⟨other, List.mem_cons_of_mem _ inside, there⟩

theorem binderFree_of_mem_binderFreeList {pattern : Pattern} :
    ∀ {patterns : List Pattern}, binderFreeList patterns = true → pattern ∈ patterns → binderFree pattern = true
  | [], _, inside => absurd inside List.not_mem_nil
  | head :: tail, free, inside => by
      simp only [binderFreeList, Bool.and_eq_true] at free
      rcases List.mem_cons.mp inside with rfl | later
      · exact free.1
      · exact binderFree_of_mem_binderFreeList free.2 later

/-- A source read at sites that capture at the root is stepped at the root. -/
theorem inPlaceDepth_root {sites : List Pattern}
    (atRoot : ∀ site ∈ sites, ∀ name depth, captureDepth name 0 site = some depth → depth = 0) (source : Pattern) :
    inPlaceDepth (.apply "" sites) source = 0 := by
  cases source with
  | fvar x =>
      simp only [inPlaceDepth, captureDepth]
      cases found : captureDepthList x 0 sites with
      | none => rfl
      | some depth =>
          obtain ⟨site, inside, there⟩ := captureDepthList_some_mem found
          simpa using atRoot site inside x depth there
  | _ => rfl

/-- **A premise adding sites at the root, after sites at the root, adds them at the root.** -/
theorem premiseSites_root {sites : List Pattern}
    (atRoot : ∀ site ∈ sites, ∀ name depth, captureDepth name 0 site = some depth → depth = 0) {premise : Premise}
    (adds : addsRootSites premise = true) :
    ∀ site ∈ premiseSites sites premise, ∀ name depth, captureDepth name 0 site = some depth → depth = 0 := by
  intro site inside name depth captured
  cases premise with
  | congruence source target =>
      simp only [premiseSites, stepDepth, inPlaceDepth_root atRoot, List.mem_singleton] at inside
      subst inside
      simp only [captureDepth, Nat.add_zero] at captured
      exact captureDepth_of_binderFree name 0 target adds depth captured
  | scopedStep premise =>
      simp only [addsRootSites, Bool.and_eq_true, List.isEmpty_iff] at adds
      simp only [premiseSites, stepDepth, inPlaceDepth_root atRoot, adds.1, List.length_nil, Nat.max_self,
        List.mem_singleton] at inside
      subst inside
      simp only [captureDepth, Nat.add_zero] at captured
      exact captureDepth_of_binderFree name 0 premise.target adds.2 depth captured
  | relationQuery relation arguments =>
      exact captureDepth_of_binderFree name 0 site (binderFree_of_mem_binderFreeList adds inside) depth captured
  | freshness _ => simp [premiseSites] at inside
  | forAll _ _ _ => simp [premiseSites] at inside

/-- **A schema without binders, with premises adding sites at the root, captures every metavariable at the root.** -/
theorem captureSitesOf_root {matched : Pattern} {premises : List Premise} (free : binderFree matched = true)
    (rooted : premises.all addsRootSites = true) :
    ∀ name depth, captureDepth name 0 (captureSitesOf matched premises) = some depth → depth = 0 := by
  have grows : ∀ (premises : List Premise) (sites : List Pattern),
      (∀ site ∈ sites, ∀ name depth, captureDepth name 0 site = some depth → depth = 0) →
      premises.all addsRootSites = true →
      ∀ site ∈ premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites,
        ∀ name depth, captureDepth name 0 site = some depth → depth = 0 := by
    intro premises
    induction premises with
    | nil => intro sites atRoot _; simpa using atRoot
    | cons premise premises inner =>
        intro sites atRoot all
        simp only [List.all_cons, Bool.and_eq_true] at all
        refine inner _ (fun site inside => ?_) all.2
        rcases List.mem_append.mp inside with old | new
        · exact atRoot site old
        · exact premiseSites_root atRoot all.1 site new
  intro name depth captured
  simp only [captureSitesOf, captureDepth] at captured
  obtain ⟨site, inside, there⟩ := captureDepthList_some_mem captured
  refine grows premises [matched] (fun site inside => ?_) rooted site inside name depth there
  rw [List.mem_singleton] at inside
  subst inside
  exact fun name depth => captureDepth_of_binderFree name 0 _ free depth

/-- **Sites at the root stay there in a quantified body**: the parameter is captured where its collection is. -/
theorem bodySites_root {sites : Pattern} (rooted : ∀ name depth, captureDepth name 0 sites = some depth → depth = 0)
    (collection parameter : String) :
    ∀ name depth, captureDepth name 0 (bodySites sites collection parameter) = some depth → depth = 0 := by
  have collectionRoot : (captureDepth collection 0 sites).getD 0 = 0 := by
    cases found : captureDepth collection 0 sites with
    | none => rfl
    | some depth => simpa using rooted collection depth found
  intro name depth captured
  simp only [bodySites, captureDepth] at captured
  obtain ⟨site, inside, there⟩ := captureDepthList_some_mem captured
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · simp only [captureDepth, collectionRoot, Nat.add_zero] at there
    exact captureDepth_of_binderFree name 0 (.fvar parameter) rfl depth there
  · exact rooted name depth there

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
def PresentedQuery (theory : Setoid Pattern) (relEnv : RelationEnv) (language : LanguageDef.Source)
    (bindings : Bindings) (relation : String) (arguments : List Pattern) (result : Bindings)
    (scope : Option Frame := none) : Prop :=
  ∃ tuple ∈ Guard.provided scope relEnv language bindings relation arguments,
    ∃ presented, List.Forall₂ theory.r tuple presented ∧
      ∃ extension ∈ Guard.accept scope bindings arguments presented,
        mergeBindings bindings extension = some result

/-- A relation query through listed presentations: the relation is asked about the instantiated
arguments, and each answer is matched, at listed presentations of its values, by the ordinary argument
matcher and merged. -/
def presentedQueryStep (present : Pattern → List Pattern) (relEnv : RelationEnv) (language : LanguageDef.Source)
    (bindings : Bindings) (relation : String) (arguments : List Pattern)
    (scope : Option Frame := none) : List Bindings :=
  (Guard.provided scope relEnv language bindings relation arguments).flatMap fun tuple =>
    (List.sections (tuple.map present)).flatMap fun presented =>
      (Guard.accept scope bindings arguments presented).filterMap fun extension =>
        mergeBindings bindings extension

namespace Inputs

/-! ## Validity -/

mutual
/-- **A valid premise witness**: in a rule with binding sites `sites`, the premise holds from
`bindings`, producing `result`. -/
inductive PremiseValid (input : Inputs) (relEnv : RelationEnv) (language : LanguageDef.Source) :
    Frame → Bindings → Premise → Witness → Bindings →
      optParam InternalBoundaryPolicy .presentation → Prop
  | base {sites : Frame} {bindings result : Bindings} {premise : Premise} :
      isBase premise = true → result ∈ Guard.observe (input.scope sites) relEnv language bindings premise →
      PremiseValid input relEnv language sites bindings premise (.base result) result
  | step {sites : Frame} {bindings matched result : Bindings} {premise : Premise}
      {source target instantiated candidate : Pattern} {step : Witness} :
      stepEndpoints premise = some (source, target) →
      input.request? sites bindings (input.level sites premise) source result = some instantiated →
      StepValid input relEnv language instantiated step candidate →
      matched ∈ input.outputs sites (input.level sites premise) target candidate (input.enter? bindings source result) →
      input.resolve? bindings source matched result = some result →
      PremiseValid input relEnv language sites bindings premise (.premiseStep step candidate matched result) result
  | forAll {sites : Frame} {bindings : Bindings} {collection parameter : String} {body : Premise}
      {kind : CollType} {elements : List Pattern} {bodies : List Witness} :
      bindings.lookup collection = some (.collection kind elements none) →
      ForAllValid input relEnv language (input.localSites sites collection parameter body) bindings parameter body elements bodies →
      PremiseValid input relEnv language sites bindings (.forAll collection parameter body) (.forAll bodies) bindings
  | equationalFreshness {theory : Setoid Pattern} {sites : Frame} {bindings result : Bindings}
      {condition : FreshnessCondition} :
      result ∈ Guard.observe (input.scope sites) relEnv language bindings (.freshness condition) →
      PremiseValid input relEnv language sites bindings (.freshness condition) (.base result) result
        (.equational theory)
  | equationalQuery {theory : Setoid Pattern} {sites : Frame} {bindings result : Bindings}
      {relation : String} {arguments : List Pattern} :
      PresentedQuery theory relEnv language bindings relation arguments result (input.scope sites) →
      PremiseValid input relEnv language sites bindings (.relationQuery relation arguments) (.base result) result
        (.equational theory)
  | equationalStep {theory : Setoid Pattern} {sites : Frame} {bindings matched result : Bindings}
      {premise : Premise} {source target instantiated redex contractum candidate : Pattern} {step : Witness} :
      stepEndpoints premise = some (source, target) →
      input.request? sites bindings (input.level sites premise) source result = some instantiated →
      theory.r instantiated redex →
      StepValid input relEnv language redex step contractum (.equational theory) →
      theory.r contractum candidate →
      (∃ shown, theory.r candidate shown ∧ matched ∈ input.outputs sites (input.level sites premise) target shown
        (input.enter? bindings source result)) →
      input.resolve? bindings source matched result = some result →
      PremiseValid input relEnv language sites bindings premise (.premiseStep step candidate matched result) result
        (.equational theory)
  | equationalForAll {theory : Setoid Pattern} {sites : Frame} {bindings : Bindings}
      {collection parameter : String} {body : Premise} {kind : CollType} {elements : List Pattern}
      {bodies : List Witness} :
      bindings.lookup collection = some (.collection kind elements none) →
      ForAllValid input relEnv language (input.localSites sites collection parameter body) bindings parameter body elements bodies
        (.equational theory) →
      PremiseValid input relEnv language sites bindings (.forAll collection parameter body) (.forAll bodies) bindings
        (.equational theory)
  | presentedFreshness {present : Pattern → List Pattern} {sites : Frame} {bindings result : Bindings}
      {condition : FreshnessCondition} :
      result ∈ Guard.observe (input.scope sites) relEnv language bindings (.freshness condition) →
      PremiseValid input relEnv language sites bindings (.freshness condition) (.base result) result
        (.presented present)
  | presentedQuery {present : Pattern → List Pattern} {sites : Frame} {bindings result : Bindings}
      {relation : String} {arguments : List Pattern} :
      result ∈ presentedQueryStep present relEnv language bindings relation arguments (input.scope sites) →
      PremiseValid input relEnv language sites bindings (.relationQuery relation arguments) (.base result) result
        (.presented present)
  | presentedStep {present : Pattern → List Pattern} {sites : Frame} {bindings matched result : Bindings}
      {premise : Premise} {source target instantiated redex contractum candidate : Pattern} {step : Witness} :
      stepEndpoints premise = some (source, target) →
      input.request? sites bindings (input.level sites premise) source result = some instantiated →
      redex ∈ present instantiated →
      StepValid input relEnv language redex step contractum (.presented present) →
      candidate ∈ present contractum →
      matched ∈ input.outputs sites (input.level sites premise) target candidate (input.enter? bindings source result) →
      input.resolve? bindings source matched result = some result →
      PremiseValid input relEnv language sites bindings premise (.premiseStep step candidate matched result) result
        (.presented present)
  | presentedForAll {present : Pattern → List Pattern} {sites : Frame} {bindings : Bindings}
      {collection parameter : String} {body : Premise} {kind : CollType} {elements : List Pattern}
      {bodies : List Witness} :
      bindings.lookup collection = some (.collection kind elements none) →
      ForAllValid input relEnv language (input.localSites sites collection parameter body) bindings parameter body elements bodies
        (.presented present) →
      PremiseValid input relEnv language sites bindings (.forAll collection parameter body) (.forAll bodies) bindings
        (.presented present)

/-- **Valid evidence for a quantified body at each element**, read at the body's binding sites: the body
holds once the parameter is bound to the element. What the body binds stays inside it. -/
inductive ForAllValid (input : Inputs) (relEnv : RelationEnv) (language : LanguageDef.Source) :
    Frame → Bindings → String → Premise → List Pattern → List Witness →
      optParam InternalBoundaryPolicy .presentation → Prop
  | nil {sites : Frame} {bindings : Bindings} {parameter : String} {body : Premise} :
      ForAllValid input relEnv language sites bindings parameter body [] []
  | cons {sites : Frame} {bindings result : Bindings} {parameter : String} {body : Premise}
      {element : Pattern} {elements : List Pattern} {witness : Witness} {witnesses : List Witness} :
      PremiseValid input relEnv language sites (bindParameter bindings parameter element) body witness result →
      ForAllValid input relEnv language sites bindings parameter body elements witnesses →
      ForAllValid input relEnv language sites bindings parameter body (element :: elements) (witness :: witnesses)
  | equationalNil {theory : Setoid Pattern} {sites : Frame} {bindings : Bindings} {parameter : String}
      {body : Premise} :
      ForAllValid input relEnv language sites bindings parameter body [] [] (.equational theory)
  | equationalCons {theory : Setoid Pattern} {sites : Frame} {bindings result : Bindings}
      {parameter : String} {body : Premise} {element : Pattern} {elements : List Pattern}
      {witness : Witness} {witnesses : List Witness} :
      PremiseValid input relEnv language sites (bindParameter bindings parameter element) body witness result
        (.equational theory) →
      ForAllValid input relEnv language sites bindings parameter body elements witnesses (.equational theory) →
      ForAllValid input relEnv language sites bindings parameter body (element :: elements) (witness :: witnesses)
        (.equational theory)
  | presentedNil {present : Pattern → List Pattern} {sites : Frame} {bindings : Bindings} {parameter : String}
      {body : Premise} :
      ForAllValid input relEnv language sites bindings parameter body [] [] (.presented present)
  | presentedCons {present : Pattern → List Pattern} {sites : Frame} {bindings result : Bindings}
      {parameter : String} {body : Premise} {element : Pattern} {elements : List Pattern}
      {witness : Witness} {witnesses : List Witness} :
      PremiseValid input relEnv language sites (bindParameter bindings parameter element) body witness result
        (.presented present) →
      ForAllValid input relEnv language sites bindings parameter body elements witnesses (.presented present) →
      ForAllValid input relEnv language sites bindings parameter body (element :: elements) (witness :: witnesses)
        (.presented present)

/-- **Valid witnesses for a list of premises**, threading the bindings. -/
inductive PremisesValid (input : Inputs) (relEnv : RelationEnv) (language : LanguageDef.Source) :
    Frame → Bindings → List Premise → List Witness → Bindings →
      optParam InternalBoundaryPolicy .presentation → Prop
  | nil {sites : Frame} (bindings : Bindings) : PremisesValid input relEnv language sites bindings [] [] bindings
  | cons {sites : Frame} {initial middle final : Bindings} {premise : Premise} {premises : List Premise}
      {witness : Witness} {witnesses : List Witness} :
      PremiseValid input relEnv language sites initial premise witness middle →
      PremisesValid input relEnv language (input.next sites) middle premises witnesses final →
      PremisesValid input relEnv language sites initial (premise :: premises) (witness :: witnesses) final
  | equationalNil {theory : Setoid Pattern} {sites : Frame} (bindings : Bindings) :
      PremisesValid input relEnv language sites bindings [] [] bindings (.equational theory)
  | equationalCons {theory : Setoid Pattern} {sites : Frame} {initial middle final : Bindings}
      {premise : Premise} {premises : List Premise} {witness : Witness} {witnesses : List Witness} :
      PremiseValid input relEnv language sites initial premise witness middle (.equational theory) →
      PremisesValid input relEnv language (input.next sites) middle premises witnesses final (.equational theory) →
      PremisesValid input relEnv language sites initial (premise :: premises) (witness :: witnesses) final
        (.equational theory)
  | presentedNil {present : Pattern → List Pattern} {sites : Frame} (bindings : Bindings) :
      PremisesValid input relEnv language sites bindings [] [] bindings (.presented present)
  | presentedCons {present : Pattern → List Pattern} {sites : Frame} {initial middle final : Bindings}
      {premise : Premise} {premises : List Premise} {witness : Witness} {witnesses : List Witness} :
      PremiseValid input relEnv language sites initial premise witness middle (.presented present) →
      PremisesValid input relEnv language (input.next sites) middle premises witnesses final (.presented present) →
      PremisesValid input relEnv language sites initial (premise :: premises) (witness :: witnesses) final
        (.presented present)

/-- **A valid step witness**: the rule at `index` matches the source (`matchRule`), its premises hold, and the
target is its reduct at the final bindings (`ruleReduct?`). -/
inductive StepValid (input : Inputs) (relEnv : RelationEnv) (language : LanguageDef.Source) :
    Pattern → Witness → Pattern → optParam InternalBoundaryPolicy .presentation → Prop
  | rule {source target : Pattern} {index : ℕ} {rule : RewriteRule} {initial final : Bindings}
      {witnesses : List Witness} :
      language.rewrites[index]? = some rule →
      initial ∈ input.matchLeft rule source →
      PremisesValid input relEnv language (input.start rule) initial rule.premises witnesses final →
      ruleReduct? rule final input = some target →
      StepValid input relEnv language source (.rule index initial witnesses) target
  | equationalRule {theory : Setoid Pattern} {source target : Pattern} {index : ℕ} {rule : RewriteRule}
      {initial final : Bindings} {witnesses : List Witness} :
      language.rewrites[index]? = some rule →
      initial ∈ input.matchLeft rule source →
      PremisesValid input relEnv language (input.start rule) initial rule.premises witnesses final
        (.equational theory) →
      ruleReduct? rule final input = some target →
      StepValid input relEnv language source (.rule index initial witnesses) target (.equational theory)
  | presentedRule {present : Pattern → List Pattern} {source target : Pattern} {index : ℕ} {rule : RewriteRule}
      {initial final : Bindings} {witnesses : List Witness} :
      language.rewrites[index]? = some rule →
      initial ∈ input.matchLeft rule source →
      PremisesValid input relEnv language (input.start rule) initial rule.premises witnesses final
        (.presented present) →
      ruleReduct? rule final input = some target →
      StepValid input relEnv language source (.rule index initial witnesses) target (.presented present)
end

end Inputs

def Inputs.StepWith (input : Inputs) (policy : InternalBoundaryPolicy)
    (relEnv : RelationEnv) (language : LanguageDef.Source) (source target : Pattern) : Prop :=
  ∃ witness, input.StepValid relEnv language source witness target policy

/-! The specialization with fixed inputs is used to study the bounded
list algorithm. Its replies require a separate scope check before
they can serve as evidence for the reference step. -/
namespace Fixed

abbrev StepValid := @Inputs.StepValid .literal
abbrev PremiseValid (relEnv : RelationEnv) (language : LanguageDef.Source) (sites : Pattern)
    (bs : Bindings) (p : Premise) (w : Witness) (final : Bindings)
    (policy : InternalBoundaryPolicy := .presentation) : Prop :=
  Inputs.PremiseValid .literal relEnv language ⟨sites,none,0⟩ bs p w final policy
abbrev PremisesValid (relEnv : RelationEnv) (language : LanguageDef.Source) (sites : Pattern)
    (bs : Bindings) (ps : List Premise) (ws : List Witness) (final : Bindings)
    (policy : InternalBoundaryPolicy := .presentation) : Prop :=
  Inputs.PremisesValid .literal relEnv language ⟨sites,none,0⟩ bs ps ws final policy
abbrev ForAllValid (relEnv : RelationEnv) (language : LanguageDef.Source) (sites : Pattern)
    (bs : Bindings) (x : String) (p : Premise) (xs : List Pattern) (ws : List Witness)
    (policy : InternalBoundaryPolicy := .presentation) : Prop :=
  Inputs.ForAllValid .literal relEnv language ⟨sites,none,0⟩ bs x p xs ws policy

abbrev StepWith := Inputs.StepWith .literal
abbrev Step := StepWith .presentation

end Fixed

/-- The reference judgments share the contextual witness of each
parameter introduced at a request across the whole derivation. -/
abbrev StepValid := @Inputs.StepValid .schematic
abbrev PremiseValid := @Inputs.PremiseValid .schematic
abbrev PremisesValid := @Inputs.PremisesValid .schematic
abbrev ForAllValid := @Inputs.ForAllValid .schematic

abbrev StepValid.rule := @Inputs.StepValid.rule .schematic
abbrev PremiseValid.base := @Inputs.PremiseValid.base .schematic
abbrev PremiseValid.step := @Inputs.PremiseValid.step .schematic
abbrev PremiseValid.forAll := @Inputs.PremiseValid.forAll .schematic
abbrev PremisesValid.nil := @Inputs.PremisesValid.nil .schematic
abbrev PremisesValid.cons := @Inputs.PremisesValid.cons .schematic
abbrev ForAllValid.nil := @Inputs.ForAllValid.nil .schematic
abbrev ForAllValid.cons := @Inputs.ForAllValid.cons .schematic

/-- The same reference source family with an explicitly selected internal boundary policy. -/
def StepWith (policy : InternalBoundaryPolicy) (relEnv : RelationEnv) (language : LanguageDef.Source)
    (source target : Pattern) : Prop :=
  ∃ witness, StepValid relEnv language source witness target policy

/-- **The reference step relation**: some witness is valid. -/
def Step (relEnv : RelationEnv) (language : LanguageDef.Source) (source target : Pattern) : Prop :=
  ∃ witness, StepValid relEnv language source witness target

theorem stepWith_presentation (relEnv : RelationEnv) (language : LanguageDef.Source) (source target : Pattern) :
    StepWith .presentation relEnv language source target ↔ Step relEnv language source target := Iff.rfl

/-! ## Checking a witness -/

namespace Inputs

variable (input : Inputs) (relEnv : RelationEnv) (language : LanguageDef.Source)

mutual
/-- Check a step witness at a source, computing its target. -/
def checkStep (source : Pattern) : Witness → Option Pattern
  | .rule index initial witnesses =>
      match language.rewrites[index]? with
      | none => none
      | some rule =>
          if initial ∈ input.matchLeft rule source then
            (checkPremises (input.start rule) initial rule.premises witnesses).bind fun final =>
              ruleReduct? rule final input
          else none
  | _ => none

/-- Check the witnesses of a list of premises, computing the final bindings. -/
def checkPremises (sites : Frame) (bindings : Bindings) : List Premise → List Witness → Option Bindings
  | [], [] => some bindings
  | premise :: premises, witness :: witnesses =>
      match checkPremise sites bindings premise witness with
      | none => none
      | some middle => checkPremises (input.next sites) middle premises witnesses
  | _, _ => none

/-- Check a premise witness, computing the bindings it produces. -/
def checkPremise (sites : Frame) (bindings : Bindings) : Premise → Witness → Option Bindings
  | premise, .base result =>
      if isBase premise = true ∧ result ∈ Guard.observe (input.scope sites) relEnv language bindings premise then some result
      else none
  | premise, .premiseStep step candidate matched result =>
      match stepEndpoints premise with
      | none => none
      | some (source, target) =>
          match input.request? sites bindings (input.level sites premise) source result with
          | none => none
          | some instantiated =>
              if checkStep instantiated step = some candidate ∧
                  matched ∈ input.outputs sites (input.level sites premise) target candidate (input.enter? bindings source result) ∧
                  input.resolve? bindings source matched result = some result then
                some result
              else none
  | .forAll collection parameter body, .forAll bodies =>
      match bindings.lookup collection with
      | some (.collection _ elements none) =>
          if checkForAll (input.localSites sites collection parameter body) bindings parameter body
              elements bodies = true then
            some bindings
          else none
      | _ => none
  | _, _ => none

/-- Check the evidence for a quantified body at each element. -/
def checkForAll (sites : Frame) (bindings : Bindings) (parameter : String) (body : Premise) :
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
    checkStep input relEnv language source witness = some target ↔ StepValid input relEnv language source witness target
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

theorem checkPremises_eq_some_iff : ∀ (witnesses : List Witness) {sites : Frame} {bindings final : Bindings}
    {premises : List Premise},
    checkPremises input relEnv language sites bindings premises witnesses = some final ↔
      PremisesValid input relEnv language sites bindings premises witnesses final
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

theorem checkPremise_eq_some_iff : ∀ (witness : Witness) {sites : Frame} {bindings result : Bindings}
    {premise : Premise},
    checkPremise input relEnv language sites bindings premise witness = some result ↔
      PremiseValid input relEnv language sites bindings premise witness result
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
        · cases checked
        · rename_i instantiated moved
          split at checked
          · rename_i holds
            cases checked
            exact .step endpoints moved ((checkStep_eq_some_iff step).mp holds.1) holds.2.1 holds.2.2
          · cases checked
    · intro valid
      cases valid with
      | step endpoints moved stepped matchedMember merged =>
        rw [endpoints]
        simp only [moved]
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

theorem checkForAll_eq_true_iff : ∀ (bodies : List Witness) {sites : Frame} {bindings : Bindings}
    {parameter : String} {body : Premise} {elements : List Pattern},
    checkForAll input relEnv language sites bindings parameter body elements bodies = true ↔
      ForAllValid input relEnv language sites bindings parameter body elements bodies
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

/-- Checking records the same derivation for both ways of interpreting inputs. -/
theorem step_iff_exists_check {source target : Pattern} :
    input.StepWith .presentation relEnv language source target ↔
      ∃ witness, input.checkStep relEnv language source witness = some target :=
  exists_congr fun w => (checkStep_eq_some_iff input relEnv language w).symm

end Inputs

#print axioms Inputs.step_iff_exists_check

namespace Fixed

abbrev checkStep := Inputs.checkStep .literal
abbrev checkPremise (relEnv : RelationEnv) (language : LanguageDef.Source) (sites : Pattern) :=
  Inputs.checkPremise .literal relEnv language ⟨sites,none,0⟩
abbrev checkPremises (relEnv : RelationEnv) (language : LanguageDef.Source) (sites : Pattern) :=
  Inputs.checkPremises .literal relEnv language ⟨sites,none,0⟩
abbrev checkForAll (relEnv : RelationEnv) (language : LanguageDef.Source) (sites : Pattern) :=
  Inputs.checkForAll .literal relEnv language ⟨sites,none,0⟩

abbrev checkStep_eq_some_iff := @Inputs.checkStep_eq_some_iff .literal
theorem checkPremise_eq_some_iff (relEnv : RelationEnv) (language : LanguageDef.Source) : ∀ (witness : Witness) {sites : Pattern} {bindings result : Bindings}
    {premise : Premise},
    checkPremise relEnv language sites bindings premise witness = some result ↔
      PremiseValid relEnv language sites bindings premise witness result :=
  fun witness {sites} => Inputs.checkPremise_eq_some_iff .literal relEnv language witness (sites := ⟨sites,none,0⟩)
theorem checkPremises_eq_some_iff (relEnv : RelationEnv) (language : LanguageDef.Source) : ∀ (witnesses : List Witness) {sites : Pattern} {bindings final : Bindings}
    {premises : List Premise},
    checkPremises relEnv language sites bindings premises witnesses = some final ↔
      PremisesValid relEnv language sites bindings premises witnesses final :=
  fun witnesses {sites} => Inputs.checkPremises_eq_some_iff .literal relEnv language witnesses (sites := ⟨sites,none,0⟩)
theorem checkForAll_eq_true_iff (relEnv : RelationEnv) (language : LanguageDef.Source) : ∀ (bodies : List Witness) {sites : Pattern} {bindings : Bindings}
    {parameter : String} {body : Premise} {elements : List Pattern},
    checkForAll relEnv language sites bindings parameter body elements bodies = true ↔
      ForAllValid relEnv language sites bindings parameter body elements bodies :=
  fun bodies {sites} => Inputs.checkForAll_eq_true_iff .literal relEnv language bodies (sites := ⟨sites,none,0⟩)
theorem step_iff_exists_check (relEnv : RelationEnv) (language : LanguageDef.Source)
    {source target : Pattern} :
    Step relEnv language source target ↔ ∃ w, checkStep relEnv language source w = some target :=
  Inputs.step_iff_exists_check .literal relEnv language

end Fixed

abbrev checkStep := Inputs.checkStep .schematic
abbrev checkPremise := Inputs.checkPremise .schematic
abbrev checkPremises := Inputs.checkPremises .schematic
abbrev checkForAll := Inputs.checkForAll .schematic

variable (relEnv : RelationEnv) (language : LanguageDef.Source)

theorem checkStep_eq_some_iff : ∀ (witness : Witness) {source target : Pattern},
    checkStep relEnv language source witness = some target ↔ StepValid relEnv language source witness target :=
  @Inputs.checkStep_eq_some_iff .schematic relEnv language

theorem checkPremises_eq_some_iff : ∀ (witnesses : List Witness) {sites : Frame} {bindings final : Bindings}
    {premises : List Premise},
    checkPremises relEnv language sites bindings premises witnesses = some final ↔
      PremisesValid relEnv language sites bindings premises witnesses final :=
  @Inputs.checkPremises_eq_some_iff .schematic relEnv language

theorem checkPremise_eq_some_iff : ∀ (witness : Witness) {sites : Frame} {bindings result : Bindings}
    {premise : Premise},
    checkPremise relEnv language sites bindings premise witness = some result ↔
      PremiseValid relEnv language sites bindings premise witness result :=
  @Inputs.checkPremise_eq_some_iff .schematic relEnv language

theorem checkForAll_eq_true_iff : ∀ (bodies : List Witness) {sites : Frame} {bindings : Bindings}
    {parameter : String} {body : Premise} {elements : List Pattern},
    checkForAll relEnv language sites bindings parameter body elements bodies = true ↔
      ForAllValid relEnv language sites bindings parameter body elements bodies :=
  @Inputs.checkForAll_eq_true_iff .schematic relEnv language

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

theorem PresentedQuery.of_literal {scope : Option Frame} (theory : Setoid Pattern) {bindings result : Bindings}
    {relation : String} {arguments : List Pattern}
    (member : result ∈ Guard.observe scope relEnv language bindings (.relationQuery relation arguments)) :
    PresentedQuery theory relEnv language bindings relation arguments result scope := by
  simp only [Guard.read_query,Guard.query,List.mem_flatMap,List.mem_filterMap] at member
  obtain ⟨tuple,provided,extension,matched,merged⟩ := member
  exact ⟨tuple,provided,tuple,tuple_presented_refl theory tuple,extension,matched,merged⟩

theorem PresentedQuery.iff_literal {scope : Option Frame} {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second)
    {bindings result : Bindings} {relation : String} {arguments : List Pattern} :
    PresentedQuery theory relEnv language bindings relation arguments result scope ↔
      result ∈ Guard.observe scope relEnv language bindings (.relationQuery relation arguments) := by
  constructor
  · rintro ⟨tuple,provided,presented,same,extension,matched,merged⟩
    cases tuple_eq_of_presented literal same
    simp only [Guard.read_query,Guard.query,List.mem_flatMap,List.mem_filterMap]
    exact ⟨tuple,provided,extension,matched,merged⟩
  · exact PresentedQuery.of_literal theory

variable {input : Inputs}

mutual
/-- A literal witness remains valid for an explicit equational internal policy. The original
provider dispatch, witnesses, final bindings and outer rule match are retained. -/
theorem stepValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witness : Witness) {source target : Pattern},
    Inputs.StepValid input relEnv language source witness target →
      Inputs.StepValid input relEnv language source witness target (.equational theory)
  | .rule _ _ witnesses, _, _, valid => by
      cases valid with
      | rule found matched premises reduced =>
          exact .equationalRule found matched (premisesValid_equational_of_presentation theory witnesses premises)
            reduced
  | .base _, _, _, valid => by cases valid
  | .premiseStep _ _ _ _, _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem premiseValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witness : Witness) {sites : Frame} {initial final : Bindings} {premise : Premise},
    Inputs.PremiseValid input relEnv language sites initial premise witness final →
      Inputs.PremiseValid input relEnv language sites initial premise witness final (.equational theory)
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
      | step endpoints moved stepped matched merged =>
          exact .equationalStep endpoints moved (theory.iseqv.refl _)
            (stepValid_equational_of_presentation theory step stepped) (theory.iseqv.refl _)
            ⟨_, theory.iseqv.refl _, matched⟩ merged
  | .forAll bodies, _, _, _, _, valid => by
      cases valid with
      | forAll selected body =>
          exact .equationalForAll selected (forAllValid_equational_of_presentation theory bodies body)
  | .rule _ _ _, _, _, _, _, valid => by cases valid

theorem premisesValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witnesses : List Witness) {sites : Frame} {initial final : Bindings} {premises : List Premise},
    Inputs.PremisesValid input relEnv language sites initial premises witnesses final →
      Inputs.PremisesValid input relEnv language sites initial premises witnesses final (.equational theory)
  | [], _, _, _, _, valid => by
      cases valid
      exact .equationalNil _
  | witness :: witnesses, _, _, _, _, valid => by
      cases valid with
      | cons first rest =>
          exact .equationalCons (premiseValid_equational_of_presentation theory witness first)
            (premisesValid_equational_of_presentation theory witnesses rest)

theorem forAllValid_equational_of_presentation (theory : Setoid Pattern) :
    ∀ (witnesses : List Witness) {sites : Frame} {bindings : Bindings} {parameter : String}
      {body : Premise} {elements : List Pattern},
    Inputs.ForAllValid input relEnv language sites bindings parameter body elements witnesses →
      Inputs.ForAllValid input relEnv language sites bindings parameter body elements witnesses (.equational theory)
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
    Inputs.StepValid input relEnv language source witness target (.equational theory) →
      Inputs.StepValid input relEnv language source witness target
  | .rule _ _ witnesses, _, _, valid => by
      cases valid with
      | equationalRule found matched premises reduced =>
          exact .rule found matched (premisesValid_presentation_of_equational literal witnesses premises) reduced
  | .base _, _, _, valid => by cases valid
  | .premiseStep _ _ _ _, _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem premiseValid_presentation_of_equational {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) :
    ∀ (witness : Witness) {sites : Frame} {initial final : Bindings} {premise : Premise},
    Inputs.PremiseValid input relEnv language sites initial premise witness final (.equational theory) →
      Inputs.PremiseValid input relEnv language sites initial premise witness final
  | .base _, _, _, _, _, valid => by
      cases valid with
      | equationalFreshness member => exact .base rfl member
      | equationalQuery query => exact .base rfl ((PresentedQuery.iff_literal literal).mp query)
  | .premiseStep step candidate _ _, _, _, _, _, valid => by
      cases valid with
      | equationalStep endpoints moved before stepped after matched merged =>
          have ordinaryStep := stepValid_presentation_of_equational literal step stepped
          rw [← (literal _ _).mp before,(literal _ _).mp after] at ordinaryStep
          obtain ⟨shown, same, found⟩ := matched
          cases (literal _ _).mp same
          exact .step endpoints moved ordinaryStep found merged
  | .forAll bodies, _, _, _, _, valid => by
      cases valid with
      | equationalForAll selected body =>
          exact .forAll selected (forAllValid_presentation_of_equational literal bodies body)
  | .rule _ _ _, _, _, _, _, valid => by cases valid

theorem premisesValid_presentation_of_equational {theory : Setoid Pattern}
    (literal : ∀ first second, theory.r first second ↔ first = second) :
    ∀ (witnesses : List Witness) {sites : Frame} {initial final : Bindings} {premises : List Premise},
    Inputs.PremisesValid input relEnv language sites initial premises witnesses final (.equational theory) →
      Inputs.PremisesValid input relEnv language sites initial premises witnesses final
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
    ∀ (witnesses : List Witness) {sites : Frame} {bindings : Bindings} {parameter : String}
      {body : Premise} {elements : List Pattern},
    Inputs.ForAllValid input relEnv language sites bindings parameter body elements witnesses (.equational theory) →
      Inputs.ForAllValid input relEnv language sites bindings parameter body elements witnesses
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
