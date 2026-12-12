module

public import Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
public import Mettapedia.GSLT.Compilation.Correctness.ImplicitBindings
public import Mettapedia.GSLT.Compilation.Correctness.CallFirings
public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

/-!
# Scoped calls with all matches of a reply

A premise asks for one step on its instantiated input. Each answer may
match the premise's output in several ways. Every match is a possible
continuation of the same call. The continuation merges the match with
the bindings in force at the call site, then executes the remaining
premises in order.

The extra local requests are finite observations. They neither consume
a level of recursion in the source theory nor create object rules. The
rule, match and tuple positions in a run distinguish equal alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Hosting.Premises.CallReturn
open Enumeration (bodyAnswers answersFrom scan)
open Correctness.ScopedPatterns (Template Port outputPattern)

/-- The two local operations in addition to the existing step and
relation requests. A match returns an extension, freshness a checked
binding environment. -/
inductive Inspection where
  | capture (output : Template Port) (value : Pattern)
  | fresh (current : Bindings) (condition : FreshnessCondition)

abbrev Question := Request ⊕ Inspection
abbrev Response := Reply ⊕ Bindings
abbrev Position := RuleId ⊕ Nat
abbrev Continuation := Body Question Response Empty

def Inspection.results : Inspection → List Bindings
  | .capture output value => Correctness.ScopedPatterns.run output value
  | .fresh current condition =>
    match Engine.resolveFreshVarName current condition.varName with
    | none => []
    | some name =>
      if Substitution.checkFreshness ⟨name, applyBindings current condition.term⟩ then [current] else []

def inspect (op : Inspection) (next : Bindings → Continuation) : Continuation :=
  .invoke (.inr op) fun
    | .inr bindings => next bindings
    | .inl _ => .refuse

/-- Only the outputs of the current call can extend its caller. -/
def onReply (current : Bindings) (output : Template Port) (reply : Answer)
    (next : Witness → Bindings → Continuation) : Continuation :=
  inspect (.capture output reply.2) fun matched =>
    match mergeBindings current matched with
    | some extended => next (.premiseStep reply.1 reply.2 matched extended) extended
    | none => .refuse

def callStep (sites : Pattern) (current : Bindings) (p : Premise)
    (next : Witness → Bindings → Continuation) : Continuation :=
  match stepEndpoints p with
  | none => .refuse
  | some (source, output) =>
    match applyBindingsMoved? sites current (stepDepth sites p) source with
    | none => .refuse
    | some input => .invoke (.inl (.step input)) fun
      | .inl (.reduced answer) => onReply current (outputPattern output) answer next
      | _ => .refuse

/-- Each member inherits the incoming bindings, and keeps its extensions
local. A nested quantifier follows the very same rule. -/
def readPremise (sites : Pattern) (current : Bindings) :
    Premise → (Witness → Bindings → Continuation) → Continuation
  | .forAll collection parameter body, next =>
    match current.lookup collection with
    | some (.collection _ members none) =>
      Enumeration.traverse (fun element more =>
        readPremise (bodySites sites collection parameter)
          (bindParameter current parameter element) body fun proof _ => more proof)
        members fun proofs => next (.forAll proofs) current
    | _ => .refuse
  | .freshness condition, next =>
    inspect (.fresh current condition) fun checked => next (.base checked) checked
  | .relationQuery name arguments, next =>
    .invoke (.inl (.relation name current arguments)) fun
      | .inl (.related _ extended) => next (.base extended) extended
      | _ => .refuse
  | p, next => callStep sites current p next

def readPremises (sites : Pattern) :
    List Premise → Bindings → (List Witness → Bindings → Continuation) → Continuation :=
  Correctness.CallFirings.visit (fun p current => readPremise sites current p)

def applyRule (rule : RewriteRule) (ordinal : Nat) (bindings : Bindings) : Continuation :=
  readPremises (captureSites rule) rule.premises bindings fun proven final =>
    match ruleReduct? rule final with
    | none => .refuse
    | some target => .yield (.inl (.reduced (.rule ordinal bindings proven, target)))

def alternatives (env : Engine.RelationEnv) (lang : LanguageDef) : Enumeration.Entries Question Response Position
  | .inl (.step subject) => (List.range lang.rewrites.length).flatMap fun index =>
    match lang.rewrites[index]? with
    | none => []
    | some rule => (matchRule rule subject).zipIdx.map fun (bindings, matched) =>
      (.inl (.rewrite index matched), applyRule rule index bindings)
  | .inl (.relation name current args) =>
    (relationReplies env lang name current args).map fun (ordinal, reply) => (.inl ordinal, .yield (.inl reply))
  | .inr op => op.results.zipIdx.map fun (bindings, i) => (.inr i, .yield (.inr bindings))

def scopedCalls (env : Engine.RelationEnv) (lang : LanguageDef) :=
  Enumeration.program (alternatives env lang)

def localReplies (env : Engine.RelationEnv) (lang : LanguageDef) : Question → List Response
  | .inl q => (initial env lang q).map Sum.inl
  | .inr op => op.results.map Sum.inr

def replies (env : Engine.RelationEnv) (lang : LanguageDef) :=
  answersFrom (alternatives env lang) (localReplies env lang)

variable (env : Engine.RelationEnv) (lang : LanguageDef)

theorem localReplies_admitted (q : Question) (reply : Response) (found : reply ∈ localReplies env lang q) :
    ∃ id, (id, .yield reply) ∈ alternatives env lang q := by
  rcases q with (subject | ⟨name, current, args⟩) | op
  · simp [localReplies, initial] at found
  · simp only [localReplies, initial, relationMenu, List.mem_map] at found
    obtain ⟨_, ⟨⟨ordinal, answer⟩, seen, rfl⟩, rfl⟩ := found
    exact ⟨.inl ordinal, List.mem_map.mpr ⟨_, seen, rfl⟩⟩
  · obtain ⟨bindings, inside, rfl⟩ := List.mem_map.mp found
    obtain ⟨i, seen⟩ := List.mem_iff_get.mp inside
    exact ⟨.inr i.val, List.mem_map.mpr ⟨(bindings, i.val),
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some seen), rfl⟩⟩

theorem replies_inspection (depth : Nat) (op : Inspection) :
    replies env lang depth (.inr op) = op.results.map Sum.inr := by
  cases depth with
  | zero => rfl
  | succ depth =>
    simp only [replies, answersFrom, scan, alternatives, List.flatMap_map, bodyAnswers]
    conv_rhs => rw [← List.zipIdx_map_fst 0 op.results, List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem replies_relation (depth : Nat) (name : String) (known : Bindings) (args : List Pattern) :
    replies env lang depth (.inl (.relation name known args)) =
      (relationMenu env lang name known args).map Sum.inl := by
  cases depth with
  | zero => rfl
  | succ depth =>
    simp only [replies, answersFrom, scan, alternatives, List.flatMap_map, bodyAnswers, relationMenu, List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem inspect_answers (depth : Nat) (op : Inspection) (next : Bindings → Continuation) :
    bodyAnswers (replies env lang depth) (inspect op next) =
      op.results.flatMap fun bs => bodyAnswers (replies env lang depth) (next bs) := by
  simp only [inspect, bodyAnswers, replies_inspection, List.flatMap_map]

/-- Exactly the continuations of every compatible match, in match order.
In particular failure of one merge cannot remove another answer. -/
theorem onReply_answers (depth : Nat) (known : Bindings) (output : Pattern) (reply : Answer)
    (next : Witness → Bindings → Continuation) :
    bodyAnswers (replies env lang depth) (onReply known (outputPattern output) reply next) =
      ((matchPattern output reply.2).filterMap fun matched =>
        (mergeBindings known matched).map fun extended =>
          (Witness.premiseStep reply.1 reply.2 matched extended, extended)).flatMap fun (w, bs) =>
            bodyAnswers (replies env lang depth) (next w bs) := by
  simp only [onReply, inspect_answers, Inspection.results, Correctness.ScopedPatterns.output_exact,
    List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  apply List.flatMap_congr
  intro matched _
  cases mergeBindings known matched <;> simp [bodyAnswers]

/-- At every depth the published relation tuples have their source order,
including repeated tuples and alternative matches within each tuple. -/
theorem readRelation_answers (depth : Nat) (current : Bindings) (name : String) (arguments : List Pattern)
    (sites : Pattern) (next : Witness → Bindings → Continuation) :
    bodyAnswers (replies env lang depth) (readPremise sites current (.relationQuery name arguments) next) =
      (premiseAtUsing env lang (stepsAt env lang depth) sites current (.relationQuery name arguments)).flatMap
        fun (proof, bs) => bodyAnswers (replies env lang depth) (next proof bs) := by
  simp only [readPremise, bodyAnswers, replies_relation, relationMenu, relationReplies, List.flatMap_map,
    premiseAtUsing, isBase, ite_true, Engine.premiseStepWithEnv, Engine.relationQueryStep,
    relationTuples, List.flatMap_assoc]
  generalize Engine.builtinRelationTuples lang name (arguments.map (applyBindings current)) ++
    env.tuples name (arguments.map (applyBindings current)) = tuples
  conv_rhs => rw [← List.zipIdx_map_fst 0 tuples, List.flatMap_map]
  apply List.flatMap_congr
  intro tuple _
  simp only [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Engine.matchRelationArgs current arguments tuple.1),
    List.flatMap_map]
  apply List.flatMap_congr
  intro extra _
  cases mergeBindings current extra.1 <;> simp

def answer (result : Answer) : Response := .inl (.reduced result)

section AtDepth

variable (depth : Nat)
  (lower : ∀ t, replies env lang depth (.inl (.step t)) = (stepsAt env lang depth t).map answer)

include lower in
theorem callStep_answers (sites : Pattern) (current : Bindings) {p : Premise}
    {source output : Pattern} (endpoints : stepEndpoints p = some (source, output))
    (next : Witness → Bindings → Continuation) :
    bodyAnswers (replies env lang depth) (callStep sites current p next) =
      (premiseAtUsing env lang (stepsAt env lang depth) sites current p).flatMap fun (proof, bs) =>
        bodyAnswers (replies env lang depth) (next proof bs) := by
  have move : premiseAtUsing env lang (stepsAt env lang depth) sites current p =
      (applyBindingsMoved? sites current (stepDepth sites p) source).toList.flatMap fun subject =>
        (stepsAt env lang depth subject).flatMap fun reply =>
          (matchPattern output reply.2).filterMap fun matched =>
            (mergeBindings current matched).map fun extended =>
              (Witness.premiseStep reply.1 reply.2 matched extended, extended) := by
    cases p <;> simp [stepEndpoints] at endpoints
    all_goals obtain ⟨rfl, rfl⟩ := endpoints; simp only [premiseAtUsing, isBase, Bool.false_eq_true, ite_false, stepEndpoints]
  simp only [move, callStep, endpoints]
  cases applyBindingsMoved? sites current (stepDepth sites p) source with
  | none => rfl
  | some subject =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      bodyAnswers, lower, List.flatMap_map, List.flatMap_assoc, answer, onReply_answers]

include lower in
theorem readPremise_answers (sites : Pattern) (current : Bindings) (p : Premise)
    (next : Witness → Bindings → Continuation) :
    bodyAnswers (replies env lang depth) (readPremise sites current p next) =
      (premiseAtUsing env lang (stepsAt env lang depth) sites current p).flatMap fun (proof, bs) =>
        bodyAnswers (replies env lang depth) (next proof bs) := by
  cases p with
  | freshness condition =>
    simp only [readPremise, inspect_answers, Inspection.results, premiseAtUsing, isBase, ite_true, List.flatMap_map,
      Engine.premiseStepWithEnv]
    cases Engine.resolveFreshVarName current condition.varName <;> rfl
  | relationQuery name arguments => exact readRelation_answers env lang depth current name arguments sites next
  | congruence s t => exact callStep_answers env lang depth lower sites current (p := .congruence s t) rfl next
  | scopedStep step => exact callStep_answers env lang depth lower sites current (p := .scopedStep step) rfl next
  | forAll collection parameter body =>
    simp only [readPremise, premiseAtUsing]
    split
    next kind elements found =>
      rw [found]
      rw [Enumeration.traverse_answers _ _ (fun member =>
        (premiseAtUsing env lang (stepsAt env lang depth) (bodySites sites collection parameter)
          (bindParameter current parameter member) body).map Prod.fst)]
      · simp only [List.flatMap_map]
      · intro element more
        rw [readPremise_answers (bodySites sites collection parameter)
          (bindParameter current parameter element) body]
        simp only [List.flatMap_map]
    next missing =>
      split
      next kind elements found => exact (missing kind elements found).elim
      next => rfl
termination_by sizeOf p

include lower in
theorem readPremises_answers (sites : Pattern) (ps : List Premise) (current : Bindings)
    (next : List Witness → Bindings → Continuation) :
    bodyAnswers (replies env lang depth) (readPremises sites ps current next) =
      (premisesAtUsing env lang (stepsAt env lang depth) sites current ps).flatMap fun (proofs, bs) =>
        bodyAnswers (replies env lang depth) (next proofs bs) := by
  induction ps generalizing current next with
  | nil => simp [readPremises, Correctness.CallFirings.visit, premisesAtUsing]
  | cons p tail ih =>
    simp only [readPremises, Correctness.CallFirings.visit, premisesAtUsing,
      readPremise_answers env lang depth lower, List.flatMap_assoc,
      List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨proof, bs⟩ _
    exact ih bs (fun proofs => next (proof :: proofs))

end AtDepth

/-- At every proof depth, equality of ordered lists with repetitions
and the actual evidence, for all five forms of premise. -/
theorem replies_eq_stepsAt (depth : Nat) (subject : Pattern) :
    replies env lang depth (.inl (.step subject)) = (stepsAt env lang depth subject).map answer := by
  induction depth generalizing subject with
  | zero => rfl
  | succ depth ih =>
    change scan (alternatives env lang) (replies env lang depth) _ = _
    simp only [scan, alternatives, stepsAt, List.flatMap_assoc, List.map_flatMap]
    apply List.flatMap_congr
    intro index _
    cases selected : lang.rewrites[index]? with
    | none => rfl
    | some rule =>
      simp only [List.flatMap_map, List.map_flatMap]
      conv_rhs => rw [← List.zipIdx_map_fst 0 (matchRule rule subject), List.flatMap_map]
      apply List.flatMap_congr
      intro current _
      rw [applyRule, readPremises_answers env lang depth ih, List.filterMap_eq_flatMap_toList, List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨proofs, final⟩ _
      cases reduced : ruleReduct? rule final <;> simp [reduced, bodyAnswers, answer]

/-- An arbitrary finite execution returns exactly a valid proof. -/
theorem walk_iff_valid (subject target : Pattern) (proof : Witness) :
    (∃ trace, Walk (scopedCalls env lang) ⟨.call (.inl (.step subject)), []⟩ trace
      ⟨.returned (answer (proof, target)), []⟩) ↔ StepValid env lang subject proof target := by
  rw [scopedCalls, Enumeration.walk_iff_finite_answers_from _ _ (localReplies_admitted env lang)]
  change (∃ n, answer (proof, target) ∈ replies env lang n (.inl (.step subject))) ↔ _
  simp only [replies_eq_stepsAt, List.mem_map, answer, Sum.inl.injEq, Reply.reduced.injEq,
    exists_eq_right]
  exact ⟨fun ⟨_, seen⟩ => stepValid_of_mem_stepsAt env lang seen,
    fun valid => ⟨proof.depth, mem_stepsAt_of_stepValid env lang valid le_rfl⟩⟩

#print axioms replies_eq_stepsAt
#print axioms walk_iff_valid

/-- On the fragment with single-valued reply matching, preserving the
ordered answer list also preserves repeated proofs. -/
theorem conservative (supported : ∀ rule ∈ lang.rewrites, rule.premises.all supportedPremise = true)
    (depth : Nat) (subject : Pattern) :
    replies env lang depth (.inl (.step subject)) =
      (answersFrom (entries env lang) (initial env lang) depth (.step subject)).map Sum.inl := by
  rw [replies_eq_stepsAt, answersAt_eq_stepsAt env lang supported, List.map_map]
  rfl

/-- A finite derivation, a completed call and the source checker agree
on the entire supplied witness, regardless of search order. -/
theorem returned_iff_checked (subject target : Pattern) (proof : Witness) :
    (scopedCalls env lang).derivable (.inl (.step subject)) (answer (proof, target)) ↔
      checkStep env lang subject proof = some target :=
  (exists_congr (fun _ => (walk_iff _).symm)).trans
    ((walk_iff_valid env lang subject target proof).trans (checkStep_eq_some_iff env lang proof).symm)

theorem returns_iff_source (subject target : Pattern) :
    (∃ proof, (scopedCalls env lang).derivable (.inl (.step subject)) (answer (proof, target))) ↔
      ReferenceStep.Step env lang subject target := by
  rw [step_iff_exists_check]
  exact exists_congr fun proof => returned_iff_checked env lang subject target proof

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

namespace Controls

def atom (name : String) : Pattern := .apply name []
def bag (members : List Pattern) : Pattern := .collection .hashBag members none
def selected : Pattern := .collection .hashBag [.fvar "x"] (some "rest")
def test (x : Pattern) : Pattern := .apply "Test" [x]

def offer (a b : Pattern) : RewriteRule :=
  { name := "Offer", typeContext := [], premises := [], left := atom "Menu", right := bag [a,b] }

def choose : RewriteRule :=
  { name := "Choose", typeContext := [("x", .base "Term"), ("rest", .collection .hashBag (.base "Term"))],
    premises := [.congruence (atom "Menu") selected], left := atom "Choose", right := .fvar "x" }

def selection (a b : Pattern) : LanguageDef :=
  LanguageDef.ofCore "Selection" [] [] [] [
    offer a b, choose,
    { name := "Pass", typeContext := [], premises := [], left := test (atom "B"), right := atom "Ok" },
    { choose with
      name := "Select", left := atom "Eligible",
      premises := choose.premises ++ [.congruence (test (.fvar "x")) (atom "Ok")] }]

def targets (lang : LanguageDef) (subject : Pattern) : List Pattern :=
  (replies Engine.RelationEnv.empty lang 2 (.inl (.step subject))).filterMap fun
    | .inl (.reduced (_, target)) => some target
    | _ => none

/-- In a bag of alternatives the second match can be the only one that
satisfies a later premise. Discarding it would lose a genuine answer. -/
theorem choose_both :
    targets (selection (atom "A") (atom "B")) (atom "Choose") = [atom "A",atom "B"] := by
  rw [targets, replies_eq_stepsAt]
  decide +kernel

theorem second_only :
    targets (selection (atom "A") (atom "B")) (atom "Eligible") = [atom "B"] := by
  rw [targets, replies_eq_stepsAt]
  decide +kernel

theorem neither :
    targets (selection (atom "A") (atom "C")) (atom "Eligible") = [] := by
  rw [targets, replies_eq_stepsAt]
  decide +kernel

theorem equal_alternatives :
    targets (selection (atom "B") (atom "B")) (atom "Eligible") = [atom "B",atom "B"] := by
  rw [targets, replies_eq_stepsAt]
  decide +kernel

end Controls

#print axioms conservative
#print axioms returned_iff_checked
#print axioms returned_iff_transform
#print axioms Controls.choose_both
#print axioms Controls.second_only
#print axioms Controls.neither
#print axioms Controls.equal_alternatives

namespace ToTransform

open Correctness.CallFirings

open Correctness.ScopedPatterns (Use build useBindings moved lowerAt input rhs emit)

/-- A single step instruction carries the optional typed local context.
The context matters even when the child sides have no free occurrences. -/
inductive Test where
  | step (context : Option (List TypeExpr × TypeExpr)) (source : Template Use) (target : Template Port)
  | fresh (condition : FreshnessCondition)
  | relation (name : String) (fields : List Pattern)
  | each (collection parameter : String) (body : Test)

def test (sites : Pattern) : Premise → Test
  | .congruence s t =>
    .step none (lowerAt (moved sites) [] (stepDepth sites (.congruence s t)) s) (outputPattern t)
  | .scopedStep p =>
    .step (some (p.binders, p.resultType))
      (lowerAt (moved sites) [] (stepDepth sites (.scopedStep p)) p.source) (outputPattern p.target)
  | .freshness c => .fresh c
  | .relationQuery name args => .relation name args
  | .forAll c x p => .each c x (test (bodySites sites c x) p)

def perform : Test → Bindings → (Witness → Bindings → Continuation) → Continuation
  | .step _ s t, current, next =>
    match build (useBindings current) s with
    | none => .refuse
    | some subject => .invoke (.inl (.step subject)) fun
      | .inl (.reduced result) => onReply current t result next
      | _ => .refuse
  | .fresh c, current, next =>
    inspect (.fresh current c) fun checked => next (.base checked) checked
  | .relation name args, current, next =>
    .invoke (.inl (.relation name current args)) fun
      | .inl (.related _ extended) => next (.base extended) extended
      | _ => .refuse
  | .each c x body, current, next =>
    match current.lookup c with
    | some (.collection _ members none) =>
      Enumeration.traverse (fun element more =>
        perform body (bindParameter current x element) fun proof _ => more proof)
        members fun proofs => next (.forAll proofs) current
    | _ => .refuse

theorem perform_test (sites : Pattern) (p : Premise) (current : Bindings)
    (next : Witness → Bindings → Continuation) :
    perform (test sites p) current next = readPremise sites current p next := by
  induction p generalizing sites current next with
  | freshness _ | relationQuery _ _ => rfl
  | congruence _ _ | scopedStep _ =>
    simp only [test, perform, Correctness.ScopedPatterns.build_moved, readPremise, callStep, stepEndpoints]
  | forAll c x body ih =>
    simp only [test, perform, readPremise, ih]

theorem visit_tests (sites : Pattern) (ps : List Premise) (current : Bindings)
    (next : List Witness → Bindings → Continuation) :
    visit perform (ps.map (test sites)) current next = readPremises sites ps current next := by
  unfold readPremises
  induction ps generalizing current next with
  | nil => rfl
  | cons p tail ih => simp only [List.map_cons, visit, perform_test, ih]

/-- A complete entry has data for one match, its ordered tests and one
result. No source rule is an argument to execution. -/
structure Code where
  left : Template Port
  tests : List Test
  right : Correctness.ScopedPatterns.Result

def encode (r : RewriteRule) : Code :=
  ⟨input r, r.premises.map (test (captureSites r)), rhs r⟩

def Code.start (code : Code) (i : Nat) (bs : Bindings) : Continuation :=
  visit perform code.tests bs fun proofs final =>
    match emit code.right final with
    | none => .refuse
    | some target => .yield (answer (.rule i bs proofs, target))

theorem start_encode (i : Nat) (r : RewriteRule) (bs : Bindings) :
    (encode r).start i bs = applyRule r i bs := by
  simp only [Code.start, encode, visit_tests, Correctness.ScopedPatterns.emit_exact, applyRule, answer]

/-- A rule is entered at the ordinal of its input match. No child answer
or proof of a later premise is available at entry. -/
abbrev Input (code : Code) := (s : Pattern) × Fin (Correctness.ScopedPatterns.run code.left s).length

def bindingsAt {code : Code} (p : Input code) : Bindings :=
  (Correctness.ScopedPatterns.run code.left p.1).get p.2

def lower (i : Nat) (code : Code) : Clause Question Response Position where
  Param := Input code
  request p := .inl (.step p.1)
  name p := .inl (.rewrite i p.2.val)
  Env := Bindings
  Port := Test
  Proof := Witness
  ports := code.tests
  start p := bindingsAt (code := code) p
  read := perform
  finish p proof final :=
    (emit code.right final).map fun target => answer (.rule i (bindingsAt (code := code) p) proof, target)

/-- Preserve every position in the vector, including identical ports. -/
theorem ports_preserved (i : Nat) (r : RewriteRule) :
    (lower i (encode r)).ports = r.premises.map (test (captureSites r)) := rfl

theorem lower_body (i : Nat) (code : Code) (a : Input code) :
    (lower i code).body a = code.start i (bindingsAt (code := code) a) := by
  unfold Clause.body Code.start
  congr 1
  funext proofs final
  simp only [lower]
  cases emit code.right final <;> rfl

/-- The only external operation supplies finite tuples for a relation. -/
abbrev Provider := String → List Pattern → List (List Pattern)

structure Image (size : Nat) where
  rules : Vector Code size
  query : Provider

variable {size : Nat}

def translate : Image lang.rewrites.length where
  rules := Vector.ofFn fun i => encode (lang.rewrites.get i)
  query name args := Engine.builtinRelationTuples lang name args ++ env.tuples name args

@[simp] theorem rule_at (i : Fin lang.rewrites.length) :
    (translate env lang).rules.get i = encode (lang.rewrites.get i) := by
  simp [translate, Vector.get]
  rfl

/-- Two families of primitive observations, independent of the number
of rewrite rules. They serve relation reads and local matching. -/
inductive Index (n : Nat)
  | rule (i : Fin n)
  | relation
  | inspection

abbrev RelationKey := String × Bindings × List Pattern

def queryResults (query : Provider) (name : String) (known : Bindings) (args : List Pattern) :
    List (RuleId × Reply) :=
  let fields := args.map Correctness.ScopedPatterns.field
  (query name (args.map (applyBindings known))).zipIdx.flatMap fun (values, ordinal) =>
    (Correctness.ScopedPatterns.tuple known fields values).zipIdx.filterMap fun (extra, matched) =>
      (mergeBindings known extra).map fun final => (.relation name ordinal matched, .related values final)

theorem query_exact (name : String) (known : Bindings) (args : List Pattern) :
    queryResults (translate env lang).query name known args = relationReplies env lang name known args := by
  simp only [queryResults, Correctness.ScopedPatterns.tuple_exact, translate, relationReplies, relationTuples]

def relationResults (query : Provider) (k : RelationKey) : List (Position × Response) :=
  (queryResults query k.1 k.2.1 k.2.2).map fun (i, v) => (.inl i, .inl v)

def localResults (op : Inspection) : List (Position × Response) :=
  op.results.zipIdx.map fun (bindings, i) => (.inr i, .inr bindings)

def instructions (image : Image size) : Index size → Clause Question Response Position
  | .rule i => lower i.val (image.rules.get i)
  | .relation => table (fun k : RelationKey => .inl (.relation k.1 k.2.1 k.2.2)) (relationResults image.query)
  | .inspection => table Sum.inr localResults

def clauses := instructions (translate env lang)

/-- The Transform program has one entry for each rewrite. Its five other
sites are shared across the whole language. -/
def compile := program (machine (clauses env lang))

/-- Executable enumeration reads the same compiled vector as the machine. -/
def menu (image : Image size) : Enumeration.Entries Question Response Position
  | .inl (.step subject) => (List.range size).flatMap fun i =>
    if h : i < size then
      let code := image.rules.get ⟨i,h⟩
      (Correctness.ScopedPatterns.run code.left subject).zipIdx.map fun (bs, j) =>
        (.inl (.rewrite i j), code.start i bs)
    else []
  | .inl (.relation name current args) =>
    (queryResults image.query name current args).map fun (ordinal, reply) => (.inl ordinal, .yield (.inl reply))
  | .inr op => op.results.zipIdx.map fun (bs, i) => (.inr i, .yield (.inr bs))

def initialReplies (image : Image size) : Question → List Response
  | .inl (.step _) => []
  | .inl (.relation name current args) =>
    ((queryResults image.query name current args).map Prod.snd).map Sum.inl
  | .inr op => op.results.map Sum.inr

def enumerate (image : Image size) := answersFrom (menu image) (initialReplies image)

theorem menu_exact : menu (translate env lang) = alternatives env lang := by
  funext q
  rcases q with (subject | ⟨name, current, args⟩) | op
  · rw [menu, alternatives]
    apply List.flatMap_congr
    intro i member
    have h := List.mem_range.mp member
    rw [dite_eq_left h, List.getElem?_eq_getElem h]
    simp only [rule_at, start_encode]
    simp only [encode, Correctness.ScopedPatterns.input_exact, List.get_eq_getElem]
  · simp only [menu, alternatives, query_exact]
  · rfl

theorem enumerate_eq_replies : enumerate (translate env lang) = replies env lang := by
  rw [enumerate, replies, menu_exact]
  congr 1
  funext q
  rcases q with (subject | ⟨name, current, args⟩) | op
  · rfl
  · simp only [initialReplies, query_exact, localReplies, initial, relationMenu]
  · rfl

theorem enumerate_exact (depth : Nat) (subject : Pattern) :
    enumerate (translate env lang) depth (.inl (.step subject)) = (stepsAt env lang depth subject).map answer :=
  by rw [enumerate_eq_replies, replies_eq_stepsAt]

#print axioms enumerate_exact

def Enters (c : Clause Question Response Position) (q : Question) (id : Position) (b : Continuation) : Prop :=
  ∃ a : c.Param, c.request a = q ∧ c.name a = id ∧ c.body a = b

theorem table_entry {Key : Type} (request : Key → Question) (menu : Key → List (Position × Response))
    (q : Question) (id : Position) (b : Continuation) :
    Enters (table request menu) q id b ↔
      ∃ k v, request k = q ∧ (id, v) ∈ menu k ∧ Body.yield v = b := by
  constructor
  · rintro ⟨⟨k, i⟩, eq, rfl, rfl⟩
    exact ⟨k, ((menu k).get i).2, eq, List.get_mem _ _, rfl⟩
  · rintro ⟨k, v, rfl, mem, rfl⟩
    obtain ⟨i, seen⟩ := List.mem_iff_get.mp mem
    refine ⟨⟨k,i⟩, rfl, ?_, ?_⟩
    · exact congrArg Prod.fst seen
    · exact congrArg (fun pair => Body.yield pair.2) seen

theorem code_entry (i : Nat) (code : Code) (q : Question) (id : Position) (b : Continuation) :
    Enters (lower i code) q id b ↔ ∃ subject, Sum.inl (.step subject) = q ∧
      (id,b) ∈ (Correctness.ScopedPatterns.run code.left subject).zipIdx.map (fun (bindings, matched) =>
        (Sum.inl (RuleId.rewrite i matched), code.start i bindings)) := by
  constructor
  · rintro ⟨a, rfl, rfl, rfl⟩
    refine ⟨a.1, rfl, List.mem_map.mpr ⟨(bindingsAt (code := code) a, a.2.val), ?_, ?_⟩⟩
    · apply List.mk_mem_zipIdx_iff_getElem?.mpr
      rw [List.getElem?_eq_getElem a.2.isLt]
      rfl
    · exact Prod.ext rfl (lower_body i code a).symm
  · rintro ⟨subject, rfl, member⟩
    obtain ⟨⟨bs, ordinal⟩, found, eq⟩ := List.mem_map.mp member
    obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp found)
    let a : Input code := ⟨subject, ⟨ordinal,bound⟩⟩
    have same : bindingsAt (code := code) a = bs := read
    refine ⟨a, rfl, congrArg Prod.fst eq, ?_⟩
    exact (lower_body i code a).trans ((congrArg (code.start i) same).trans (congrArg Prod.snd eq))

theorem lower_entry (i : Nat) (r : RewriteRule) (q : Question) (id : Position) (b : Continuation) :
    Enters (lower i (encode r)) q id b ↔ ∃ subject, Sum.inl (.step subject) = q ∧
      (id,b) ∈ (matchRule r subject).zipIdx.map (fun (bindings, matched) =>
        (Sum.inl (RuleId.rewrite i matched), applyRule r i bindings)) := by
  rw [code_entry]
  simp only [start_encode]
  change (∃ subject, Sum.inl (.step subject) = q ∧ (id,b) ∈
    (Correctness.ScopedPatterns.run (input r) subject).zipIdx.map (fun (bindings, matched) =>
      (Sum.inl (RuleId.rewrite i matched), applyRule r i bindings))) ↔ _
  simp only [Correctness.ScopedPatterns.input_exact]

theorem entry_iff (q : Question) (id : Position) (b : Continuation) :
    (calls (clauses env lang)).entry q id b ↔ (id, b) ∈ alternatives env lang q := by
  constructor
  · rintro ⟨index, inside⟩
    change Enters (clauses env lang index) q id b at inside
    cases index with
    | rule i =>
      simp only [clauses, instructions, rule_at] at inside
      obtain ⟨subject, rfl, member⟩ := (lower_entry _ _ _ _ _).mp inside
      rw [alternatives]
      exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
        by rw [List.getElem?_eq_getElem i.isLt]; exact member⟩
    | relation =>
      obtain ⟨⟨name, known, args⟩, value, rfl, member, rfl⟩ :=
        (table_entry _ (relationResults (translate env lang).query) _ _ _).mp inside
      simp only [relationResults, query_exact] at member
      obtain ⟨⟨label, result⟩, selected, eq⟩ := List.mem_map.mp member
      cases eq
      exact List.mem_map.mpr ⟨_, selected, rfl⟩
    | inspection =>
      obtain ⟨op, value, rfl, member, rfl⟩ :=
        (table_entry _ localResults _ _ _).mp inside
      obtain ⟨⟨bs, pos⟩, selected, eq⟩ := List.mem_map.mp member
      cases eq
      exact List.mem_map.mpr ⟨_, selected, rfl⟩
  · intro member
    rcases q with (subject | ⟨name, current, args⟩) | op
    · rw [alternatives] at member
      obtain ⟨index, within, inside⟩ := List.mem_flatMap.mp member
      let i : Fin lang.rewrites.length := ⟨index, List.mem_range.mp within⟩
      rw [List.getElem?_eq_getElem i.isLt] at inside
      refine ⟨.rule i, ?_⟩
      change Enters (clauses env lang (.rule i)) _ _ _
      simp only [clauses, instructions, rule_at]
      exact (lower_entry _ (lang.rewrites.get i) _ _ _).mpr ⟨subject, rfl, inside⟩
    · obtain ⟨⟨label, result⟩, selected, eq⟩ := List.mem_map.mp member
      cases eq
      refine ⟨.relation, ?_⟩
      change Enters (clauses env lang .relation) _ _ _
      refine (table_entry _ (relationResults (translate env lang).query) _ _ _).mpr
        ⟨(name,current,args), .inl result, rfl, ?_, rfl⟩
      simp only [relationResults, query_exact]
      exact List.mem_map.mpr ⟨(label, result), selected, rfl⟩
    · obtain ⟨⟨bs, pos⟩, selected, eq⟩ := List.mem_map.mp member
      cases eq
      refine ⟨.inspection, ?_⟩
      change Enters (clauses env lang .inspection) _ _ _
      refine (table_entry _ localResults _ _ _).mpr ⟨op, .inr bs, rfl, ?_, rfl⟩
      exact List.mem_map.mpr ⟨_, selected, rfl⟩

theorem calls_eq : calls (clauses env lang) = scopedCalls env lang := by
  have entriesEq : (calls (clauses env lang)).entry = (scopedCalls env lang).entry :=
    funext fun q => funext fun i => funext fun b => propext (entry_iff env lang q i b)
  exact congrArg (fun entry => Hosting.Premises.CallReturn.Program.mk entry Empty.elim false) entriesEq

/-- All five forms of premise, with any reply pattern. One direction
checks completed runs. The other constructs a run for every source
witness, with the same rule indices, bindings and ordered children. -/
theorem returns_iff_valid (subject target : Pattern) (proof : Witness) :
    Correctness.CallFirings.Returns (compile env lang) (.inl (.step subject)) (answer (proof, target)) ↔
      StepValid env lang subject proof target := by
  rw [compile, Correctness.CallFirings.returns_iff, calls_eq, returned_iff_checked, checkStep_eq_some_iff]

theorem returns_iff_step (subject target : Pattern) :
    (∃ proof, Correctness.CallFirings.Returns (compile env lang)
      (.inl (.step subject)) (answer (proof, target))) ↔
      ReferenceStep.Step env lang subject target :=
  exists_congr fun proof => returns_iff_valid env lang subject target proof

#print axioms calls_eq
#print axioms returns_iff_valid
#print axioms returns_iff_step

section Names

/-- A rule is cited by its position, so a change of display labels
can leave the whole computation unchanged. -/
theorem encode_name (r : RewriteRule) (newName : String) :
    encode {r with name := newName} = encode r := by
  cases r
  rfl

/-- Equal vectors of instructions give the same ordered answers, even
for two different presentations. Only the finite query provider and
the compiled vector enter this observation. -/
theorem enumerate_of_same_code (other : LanguageDef)
    (same : lang.rewrites.map encode = other.rewrites.map encode) :
    enumerate (translate env lang) = enumerate (translate env other) := by
  have lengthEq : lang.rewrites.length = other.rewrites.length := by
    simpa using congrArg List.length same
  let image : (n : Nat) → Vector Code n → Image n := fun _ rules =>
    ⟨rules, (translate env lang).query⟩
  let observe := fun (n : Nat) (rules : Vector Code n) => enumerate (image n rules)
  have congruent (n m : Nat) (eq : n = m) (left : Vector Code n) (right : Vector Code m)
      (each : ∀ i, left.get i = right.get (Fin.cast eq i)) : observe n left = observe m right := by
    subst m
    have e : left = right := by
      apply Vector.ext
      intro i first
      exact each ⟨i,first⟩
    rw [e]
  apply congruent _ _ lengthEq (translate env lang).rules (translate env other).rules
  intro i
  rw [rule_at, rule_at]
  have selected := congrArg (fun rs : List Code => rs[i.val]?) same
  simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < other.rewrites.length by rw [← lengthEq]; exact i.isLt),
    Option.map_some, Option.some.injEq, List.get_eq_getElem, Fin.val_cast] using selected

theorem enumerate_relabel (rename : RewriteRule → String) :
    enumerate (translate env {lang with «rewrites» := lang.rewrites.map fun r => {r with name := rename r}}) =
      enumerate (translate env lang) := by
  symm
  apply enumerate_of_same_code
  simp [List.map_map, Function.comp_def, encode_name]

#print axioms enumerate_relabel

end Names

end ToTransform

end Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
