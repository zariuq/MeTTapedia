module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyMatching
public import Mettapedia.GSLT.Compilation.Correctness.ImplicitBindings
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedPremises
public import Mettapedia.GSLT.Compilation.EvaluationImplicitCapture
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.GSLT.Control.LocalStrategyCursor
public import Mettapedia.GSLT.Control.LocalStrategyRootMenus

/-!
# Authored scoped steps as sequential calls

A matched rule calls its premise at the binding depth of the source
occurrence. Each return matches the reply pattern and extends the
bindings for the next premise. A quantified premise calls the body
separately for every member, with its own local binding. The ordered enumeration of these call
bodies agrees with the source proof enumeration at each depth. Taking
their union covers all finite derivations, including recursive premises
whose input grows before it can return.

A relation call reads an ordered tuple from the entry interpretation. Its
return includes that tuple and the bindings obtained by matching it. The
read counts as a call in the walk and needs no recursive rule depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Hosting.Premises.CallReturn
open Enumeration (answersFrom bodyAnswers scan)
open PrivateCalls.Source
open EvaluationScopedPremiseDescent (tree tree_match_single)
open ScopedPremises (stepTree)

abbrev Request := RequestFor (List Pattern)
abbrev Code := Body Request Reply Empty

def initial (environment : Engine.RelationEnv) (language : LanguageDef.Source) : Request → List Reply
  | .step _ => []
  | .relation name known arguments => relationMenu environment language name known arguments

private theorem sites_extend (sites : List Pattern) (later : List Premise) :
    ∃ more, later.foldl (fun found p => found ++ premiseSites found p) sites = sites ++ more := by
  induction later generalizing sites with
  | nil => exact ⟨[], by simp⟩
  | cons p rest ih =>
    obtain ⟨more, added⟩ := ih (sites ++ premiseSites sites p)
    exact ⟨premiseSites sites p ++ more, by simpa [List.append_assoc] using added⟩

private theorem captureDepthList_append_of_some {name : String} {depth found : Nat}
    (first later : List Pattern) (seen : captureDepthList name depth first = some found) :
    captureDepthList name depth (first ++ later) = some found := by
  induction first with
  | nil => simp [captureDepthList] at seen
  | cons p rest ih =>
    cases matched : captureDepth name depth p with
    | none =>
      simp only [List.cons_append, captureDepthList, matched] at seen ⊢
      exact ih seen
    | some level =>
      simpa only [captureDepthList, List.cons_append, matched] using seen

/-- Once a call can read a captured variable, the later premises cannot
move its capture site. The prefix used to compile that call and the full
binding inventory used by the source checker give the same depth. -/
theorem captureDepth_after_prefix {name : String} {depth : Nat} (left : Pattern)
    (earlier later : List Premise)
    (seen : captureDepth name 0 (captureSitesOf left earlier) = some depth) :
    captureDepth name 0 (captureSitesOf left (earlier ++ later)) = some depth := by
  let sites := earlier.foldl (fun found p => found ++ premiseSites found p) [left]
  obtain ⟨more, added⟩ := sites_extend sites later
  change captureDepthList name 0 sites = some depth at seen
  change captureDepthList name 0 ((earlier ++ later).foldl
    (fun found p => found ++ premiseSites found p) [left]) = some depth
  rw [List.foldl_append]
  change captureDepthList name 0 (later.foldl (fun found p => found ++ premiseSites found p) sites) = some depth
  rw [added]
  exact captureDepthList_append_of_some sites more seen

def receive (known : Bindings) (output : Pattern) (reply : Answer) : Option (Witness × Bindings) := do
  let matched ← (matchPattern output reply.2).head?
  let extended ← mergeBindings known matched
  return (.premiseStep reply.1 reply.2 matched extended, extended)

def supportedPremise : Premise → Bool
  | .forAll _ _ body => supportedPremise body
  | .relationQuery .. => true
  | p => stepTree p

def stepBody (sites : Pattern) (current : Bindings) (p : Premise)
    (finish : Witness → Bindings → Code) : Code :=
  match stepEndpoints p with
  | none => .refuse
  | some (source, output) =>
    match applyBindingsMoved? sites current (stepDepth sites p) source with
    | none => .refuse
    | some subject => .invoke (.step subject) fun
      | .reduced reply => match receive current output reply with
        | none => .refuse
        | some (proof, next) => finish proof next
      | .related .. => .refuse

def premiseBody (sites : Pattern) (current : Bindings) :
    Premise → (Witness → Bindings → Code) → Code
  | .forAll collection parameter body, finish =>
    match current.lookup collection with
    | some (.collection _ elements none) =>
      Enumeration.traverse (fun element next =>
        premiseBody (bodySites sites collection parameter)
          (bindParameter current parameter element) body (fun proof _ => next proof))
        elements (fun proofs => finish (.forAll proofs) current)
    | _ => .refuse
  | .relationQuery name arguments, finish =>
    .invoke (.relation name current arguments) fun
      | .related _ next => finish (.base next) next
      | .reduced _ => .refuse
  | p, finish => stepBody sites current p finish

def premises (sites : Pattern) : List Premise → Bindings → (List Witness → Bindings → Code) → Code
  | [], current, finish => finish [] current
  | p :: rest, current, finish =>
    premiseBody sites current p fun proof next => premises sites rest next fun tail => finish (proof :: tail)

def ruleBody (rule : RewriteRule) (ordinal : Nat) (bindings : Bindings) : Code :=
  premises (captureSites rule) rule.premises bindings fun proven final =>
    match ruleReduct? rule final with
    | none => .refuse
    | some target => .yield (.reduced (.rule ordinal bindings proven, target))

def entries (environment : Engine.RelationEnv) (language : LanguageDef.Source) : Request → List (RuleId × Code)
  | .step subject => (List.range language.rewrites.length).flatMap fun index =>
      match language.rewrites[index]? with
      | none => []
      | some rule => (matchRule rule subject).zipIdx.map fun (bindings, matched) =>
        (.rewrite index matched, ruleBody rule index bindings)
  | .relation name known arguments =>
    (relationReplies environment language name known arguments).map fun (ordinal, reply) =>
      (ordinal, .yield reply)

def compile (environment : Engine.RelationEnv) (language : LanguageDef.Source) : Program Request Reply Empty RuleId :=
  Enumeration.program (entries environment language)

/-- Replay one relation citation at the retained tuple and match ordinals. -/
def readRelation (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (name : String) (known : Bindings) (arguments : List Pattern) (tuplePos matchPos : Nat) :
    Option (List Pattern × Bindings) := do
  let tuple ← (relationTuples environment language name known arguments)[tuplePos]?
  let extra ← (Engine.matchRelationArgs known arguments tuple)[matchPos]?
  let final ← mergeBindings known extra
  return (tuple, final)

theorem readRelation_exact (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (name : String) (known : Bindings) (arguments : List Pattern) (tuplePos matchPos : Nat)
    (tuple : List Pattern) (final : Bindings) :
    (compile environment language).entry (.relation name known arguments) (.relation name tuplePos matchPos)
      (.yield (.related tuple final)) ↔ readRelation environment language name known arguments tuplePos matchPos =
        some (tuple, final) := by
  simp only [compile, Enumeration.program, entries, relationReplies, List.mem_map, List.mem_flatMap,
    List.mem_filterMap, Option.map_eq_some_iff, readRelation,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨selected, i⟩, found, ⟨extra, j⟩, extend, result, merged, same⟩, aligned⟩
    rcases same with ⟨rfl, rfl⟩
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := aligned
    exact ⟨_, List.mk_mem_zipIdx_iff_getElem?.mp found,
      _, List.mk_mem_zipIdx_iff_getElem?.mp extend, _, merged, rfl⟩
  · rintro ⟨_, found, extra, extend, _, merged, rfl, rfl⟩
    refine ⟨(.relation name tuplePos matchPos, .related tuple final), ?_, ?_⟩
    · exact ⟨(tuple, tuplePos), List.mk_mem_zipIdx_iff_getElem?.mpr found,
        (extra, matchPos), List.mk_mem_zipIdx_iff_getElem?.mpr extend, final, merged, rfl⟩
    · exact ⟨rfl, rfl⟩

private theorem initial_admitted (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (request : Request) (reply : Reply) (found : reply ∈ initial environment language request) :
    ∃ id, (id, .yield reply) ∈ entries environment language request := by
  cases request with
  | step => simp [initial] at found
  | relation name known arguments =>
    obtain ⟨⟨ordinal, reply'⟩, seen, rfl⟩ := List.mem_map.mp found
    exact ⟨ordinal, List.mem_map.mpr ⟨_, seen, rfl⟩⟩

private theorem relation_answers (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (depth : Nat) (name : String) (known : Bindings) (arguments : List Pattern) :
    answersFrom (entries environment language) (initial environment language) depth
      (.relation name known arguments) = relationMenu environment language name known arguments := by
  cases depth with
  | zero => rfl
  | succ depth =>
    simp only [answersFrom, scan, entries, List.flatMap_map, relationMenu, bodyAnswers]
    rw [← List.map_eq_flatMap]

private theorem receive_exact (known : Bindings) (output : Pattern) (reply : Answer)
    (shape : tree output = true) :
    (receive known output reply).toList =
      (matchPattern output reply.2).filterMap fun matched =>
        (mergeBindings known matched).map fun result => (.premiseStep reply.1 reply.2 matched result, result) := by
  obtain ⟨found, matching⟩ := tree_match_single output reply.2 shape
  rw [receive, matching]
  cases found with
  | none => rfl
  | some matched => cases merged : mergeBindings known matched <;> simp [merged]

private theorem premise_answers (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Pattern → List Answer) (sites : Pattern) (current : Bindings)
    {premise : Premise} {source output : Pattern} (endpoints : stepEndpoints premise = some (source, output))
    (shape : tree output = true) :
    premiseAtUsing environment language call sites current premise =
      (applyBindingsMoved? sites current (stepDepth sites premise) source).toList.flatMap fun subject =>
        (call subject).flatMap fun reply => (receive current output reply).toList := by
  have read := fun reply => receive_exact current output reply shape
  cases premise <;> simp [stepEndpoints] at endpoints
  all_goals
    obtain ⟨rfl, rfl⟩ := endpoints
    simp only [premiseAtUsing, isBase, Bool.false_eq_true, ite_false, stepEndpoints, read]

private theorem stepBody_answers (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Request → List Reply) (reduce : Pattern → List Answer)
    (stepReturns : ∀ t, call (.step t) = (reduce t).map Reply.reduced)
    (sites : Pattern) (current : Bindings) {p : Premise}
    {source output : Pattern} (endpoints : stepEndpoints p = some (source, output))
    (shape : tree output = true) (finish : Witness → Bindings → Code) :
    bodyAnswers call (stepBody sites current p finish) =
      (premiseAtUsing environment language reduce sites current p).flatMap fun (proof, next) =>
        bodyAnswers call (finish proof next) := by
  simp only [stepBody, endpoints, premise_answers environment language reduce sites current endpoints shape]
  cases moved : applyBindingsMoved? sites current (stepDepth sites p) source with
  | none => rfl
  | some subject =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      bodyAnswers, stepReturns, List.flatMap_map, List.flatMap_assoc]
    apply List.flatMap_congr
    intro reply _
    cases emitted : receive current output reply with
    | none => rfl
    | some proof => simp

private theorem relationBody_answers (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Request → List Reply) (reduce : Pattern → List Answer)
    (name : String) (current : Bindings) (arguments : List Pattern) (sites : Pattern)
    (read : call (.relation name current arguments) = relationMenu environment language name current arguments)
    (finish : Witness → Bindings → Code) :
    bodyAnswers call (premiseBody sites current (.relationQuery name arguments) finish) =
      (premiseAtUsing environment language reduce sites current (.relationQuery name arguments)).flatMap
        fun (proof, next) => bodyAnswers call (finish proof next) := by
  simp only [premiseBody, bodyAnswers, read, relationMenu, relationReplies, List.flatMap_map,
    premiseAtUsing, isBase, ite_true, Engine.premiseStepWithEnv, Engine.relationQueryStep,
    relationTuples, List.flatMap_assoc]
  generalize Engine.builtinRelationTuples language name (arguments.map (applyBindings current)) ++
    environment.tuples name (arguments.map (applyBindings current)) = tuples
  conv_rhs => rw [← List.zipIdx_map_fst 0 tuples, List.flatMap_map]
  apply List.flatMap_congr
  intro tuple _
  simp only [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Engine.matchRelationArgs current arguments tuple.1),
    List.flatMap_map]
  apply List.flatMap_congr
  intro extra _
  cases mergeBindings current extra.1 <;> simp

structure Returns (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Request → List Reply) (reduce : Pattern → List Answer) : Prop where
  step : ∀ t, call (.step t) = (reduce t).map Reply.reduced
  relation : ∀ name known arguments,
    call (.relation name known arguments) = relationMenu environment language name known arguments

private theorem premiseBody_answers (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Request → List Reply) (reduce : Pattern → List Answer)
    (returns : Returns environment language call reduce) (sites : Pattern) (current : Bindings) (p : Premise)
    (supported : supportedPremise p = true) (finish : Witness → Bindings → Code) :
    bodyAnswers call (premiseBody sites current p finish) =
      (premiseAtUsing environment language reduce sites current p).flatMap fun (proof, next) =>
        bodyAnswers call (finish proof next) := by
  cases p with
  | forAll collection parameter body =>
    simp only [premiseBody, premiseAtUsing]
    split
    next kind elements found =>
      rw [found]
      rw [Enumeration.traverse_answers _ _ (fun member =>
        (premiseAtUsing environment language reduce (bodySites sites collection parameter)
          (bindParameter current parameter member) body).map Prod.fst)]
      · simp only [List.flatMap_map]
      · intro element next
        rw [premiseBody_answers environment language call reduce returns _ _ body supported]
        simp only [List.flatMap_map]
    next missing =>
      split
      next kind elements found => exact (missing kind elements found).elim
      next => rfl
  | freshness condition => simp [supportedPremise, stepTree, stepEndpoints] at supported
  | relationQuery relation arguments =>
    exact relationBody_answers environment language call reduce relation current arguments sites
      (returns.relation relation current arguments) finish
  | congruence source output =>
    exact stepBody_answers environment language call reduce returns.step sites current
      (p := .congruence source output) rfl supported finish
  | scopedStep step =>
    exact stepBody_answers environment language call reduce returns.step sites current
      (p := .scopedStep step) rfl supported finish
termination_by sizeOf p

private theorem supported_of_plan {p : Premise} {relations : List LogicRelationDecl}
    (supported : ScopedPremises.supported p relations = true) :
    supportedPremise p = true := by
  cases p <;> first | exact supported | rfl | simp [ScopedPremises.supported, stepTree, stepEndpoints] at supported

theorem premises_answers (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Request → List Reply) (reduce : Pattern → List Answer)
    (returns : Returns environment language call reduce) (sites : Pattern) (goals : List Premise)
    (supported : goals.all supportedPremise = true) (current : Bindings)
    (finish : List Witness → Bindings → Code) :
    bodyAnswers call (premises sites goals current finish) =
      (premisesAtUsing environment language reduce sites current goals).flatMap fun (proofs, result) =>
        bodyAnswers call (finish proofs result) := by
  induction goals generalizing current finish with
  | nil => simp [premises, premisesAtUsing]
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at supported
    simp only [premises, premisesAtUsing,
      premiseBody_answers environment language call reduce returns sites current p supported.1,
      List.flatMap_assoc, List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨proof, next⟩ _
    exact ih supported.2 next (fun tail => finish (proof :: tail))

theorem answersAt_eq_stepsAt (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (supported : ∀ rule ∈ language.rewrites, rule.premises.all supportedPremise = true)
    (depth : Nat) (subject : Pattern) :
    answersFrom (entries environment language) (initial environment language) depth (.step subject) =
      (stepsAt environment language depth subject).map Reply.reduced := by
  induction depth generalizing subject with
  | zero => rfl
  | succ depth ih =>
    have returns : Returns environment language
        (answersFrom (entries environment language) (initial environment language) depth)
        (stepsAt environment language depth) :=
      ⟨ih, relation_answers environment language depth⟩
    simp only [answersFrom, scan, entries, stepsAt, List.flatMap_assoc, List.map_flatMap]
    apply List.flatMap_congr
    intro index _
    cases selected : language.rewrites[index]? with
    | none => rfl
    | some rule =>
      simp only [List.flatMap_map, List.map_flatMap]
      conv_rhs => rw [← List.zipIdx_map_fst 0 (matchRule rule subject), List.flatMap_map]
      apply List.flatMap_congr
      intro current _
      rw [ruleBody, premises_answers _ _ _ _ returns _ _ (supported rule (List.mem_of_getElem? selected)),
        List.filterMap_eq_flatMap_toList, List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨proofs, final⟩ _
      cases reduced : ruleReduct? rule final <;> simp [reduced, bodyAnswers]

/-- Every finite call walk returns an authored proof occurrence, and every
authored derivation of this fragment returns its witness through calls. -/
theorem compile_correct (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    (supported : ∀ rule ∈ language.rewrites, rule.premises.all supportedPremise = true)
    (subject target : Pattern) (proof : Witness) :
    (∃ trace, Walk (compile environment language) ⟨.call (.step subject), []⟩ trace
      ⟨.returned (.reduced (proof, target)), []⟩) ↔
      Fixed.StepValid environment language subject proof target := by
  rw [compile, Enumeration.walk_iff_finite_answers_from _ _ (initial_admitted environment language)]
  simp only [answersAt_eq_stepsAt environment language supported, List.mem_map, Reply.reduced.injEq,
    exists_eq_right]
  exact ⟨fun ⟨_, seen⟩ => stepValid_of_mem_stepsAt environment language seen,
    fun valid => ⟨proof.depth, mem_stepsAt_of_stepValid environment language valid le_rfl⟩⟩

theorem compile_correct_of_plans (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    {relations : List LogicRelationDecl}
    (plans : (i : Fin language.rewrites.length) → ScopedPremises.Plan language (language.rewrites.get i) relations)
    (subject target : Pattern) (proof : Witness) :
    (∃ trace, Walk (compile environment language) ⟨.call (.step subject), []⟩ trace
      ⟨.returned (.reduced (proof, target)), []⟩) ↔
      Fixed.StepValid environment language subject proof target := by
  apply compile_correct
  intro rule seen
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp seen
  exact List.all_eq_true.mpr (fun p member => supported_of_plan (List.all_eq_true.mp (plans i).supportedCalls p member))

open Control.LocalStrategy (Evaluates evaluates_withRootMenus_iff)

theorem returns_iff_step (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    {relations : List LogicRelationDecl}
    (plans : (i : Fin language.rewrites.length) → ScopedPremises.Plan language (language.rewrites.get i) relations)
    (subject : Pattern) (answer : Answer) :
    (compile environment language).derivable (.step subject) (.reduced answer) ↔
      Fixed.StepValid environment language subject answer.1 answer.2 :=
  (exists_congr (fun _ => (walk_iff _).symm)).trans
    (compile_correct_of_plans environment language plans subject answer.2 answer.1)

/-- Inferred capture declarations allow a typed compilation to use the
same complete proof tree, with the original rule ordinals and premise
witnesses retained. -/
theorem returns_iff_authored (environment : Engine.RelationEnv) (language : LanguageDef.Source)
    {relations : List LogicRelationDecl}
    (plans : (i : Fin (EvaluationImplicitCapture.language language).rewrites.length) →
      ScopedPremises.Plan (EvaluationImplicitCapture.language language)
        ((EvaluationImplicitCapture.language language).rewrites.get i) relations)
    (subject : Pattern) (answer : Answer) :
    (compile environment (EvaluationImplicitCapture.language language)).derivable
      (.step subject) (.reduced answer) ↔
      Fixed.StepValid environment language subject answer.1 answer.2 :=
  (returns_iff_step environment (EvaluationImplicitCapture.language language) plans subject answer).trans
    (EvaluationImplicitCapture.witness_exact language environment subject answer.2 answer.1)

/-- A completed resolver for the scoped call compilation supplies the
same source occurrences to the declared strategy, including when a
premise steps at an open term. The machine returns the same values and
ordered witnesses as the independent strategy relation. -/
theorem strategy_correct (p : EvaluationLocalWords.Strategies) (environment : Engine.RelationEnv)
    {relations : List LogicRelationDecl}
    (plans : (i : Fin p.presentation.rewrites.length) →
      ScopedPremises.Plan p.presentation (p.presentation.rewrites.get i) relations)
    (roots : Pattern → List Answer) (closed : Pattern → Bool)
    (returned : ∀ t answer, answer ∈ roots t ↔
      (compile environment p.presentation).derivable (.step t) (.reduced answer))
    (finished : ∀ t, roots t = [] → closed t = true)
    (source : Pattern → List Answer)
    (exactSource : ∀ t answer, answer ∈ source t ↔ Fixed.StepValid environment p.presentation t answer.1 answer.2)
    (mode : String) (term value : Pattern) (history : List Witness) :
    (let observed := p.interface roots closed
     ∃ log, Control.LocalStrategy.Cursor.Walk observed (.eval term (.nil : Control.LocalStrategy.Cursor.Saved observed mode mode))
       log (.ret value .nil) ∧ log.map Prod.snd = history) ↔
      Evaluates (p.interface source (fun _ => true)) mode term (p.word mode term) history value := by
  have menus (t : Pattern) (answer : Answer) : answer ∈ roots t ↔ answer ∈ source t :=
    (returned t answer).trans ((returns_iff_step environment p.presentation plans t answer).trans
      (exactSource t answer).symm)
  exact (Control.LocalStrategy.Cursor.returns_iff (p.interface roots closed) mode term value history).trans
    (evaluates_withRootMenus_iff (language := p.interface source (fun _ => true)) menus finished)

#print axioms compile_correct_of_plans
#print axioms returns_iff_authored
#print axioms strategy_correct

section Comparison

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

/-- On the fragment with single-valued reply matching, preserving the
ordered answer list also preserves repeated proofs. -/
theorem conservative (supported : ∀ rule ∈ lang.rewrites, rule.premises.all supportedPremise = true)
    (depth : Nat) (subject : Pattern) :
    replies env lang depth (.inl (.step subject)) =
      (answersFrom (entries env lang) (initial env lang) depth (.step subject)).map Sum.inl := by
  rw [replies_eq_stepsAt, answersAt_eq_stepsAt env lang supported, List.map_map]
  rfl

section Typed
open Correctness.CoreRewrites
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open ScopedStepInference (claim)

/-- At the types of an accepted presentation, reading the answers of the
sequential machine gives the same relation as actual contextual firings
on the one-rule-per-site compilation. -/
theorem returned_iff_transform (ok : acceptsBindings lang = true)
    {Γ : List TypeExpr} {ty : TypeExpr} {s : Term (signatureOf (withBindings lang)) Γ ty}
    (canonical : CanonicalObject s) (p : Pattern) :
    (∃ proof, (scopedCalls env lang).derivable (.inl (.step (erase s))) (answer (proof, p))) ↔
    (∃ t : Term (signatureOf (withBindings lang)) Γ ty,
      ((presentation (withBindings lang)).firings (label (withBindings lang))).calls.leastModel
        (claim (F := objectFrame (signatureOf (withBindings lang)))
          (includeTerm (noMetas (signatureOf (withBindings lang))) s)
          (includeTerm (noMetas (signatureOf (withBindings lang))) t)) () ∧ erase t = p) :=
  (returns_iff_source env lang (erase s) p).trans
    (transform_adequate_of_inferred_bindings env ok canonical p).symm

end Typed

#print axioms conservative
#print axioms returned_iff_transform

end Comparison

end Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
