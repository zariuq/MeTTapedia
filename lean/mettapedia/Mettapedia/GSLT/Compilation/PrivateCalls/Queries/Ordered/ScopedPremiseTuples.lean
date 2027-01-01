module

public import Mettapedia.GSLT.Compilation.EvaluationScopedPremiseDescent
public import Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuFrontier

/-! # Ordered tuples for descending scoped premises

The inputs are read once from the original match. Each tuple of child
proofs is then tested with the same ordered match extensions as the
source rule uses. Keeping those two operations separate preserves the
whole reply list, with its repeated proof occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.ScopedPremiseTuples

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep
open EvaluationScopedPremiseDescent (tree tree_match_single ruleAdmitted captured_request)
open RootMenuFrontier (joined premiseTuples MenuPrefix)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

structure Request where
  subject : Pattern
  target : Pattern

def Prepared (rule : RewriteRule) (subject : Pattern) (initial : Bindings)
    (premise : Premise) (request : Request) : Prop :=
  tree request.target = true ∧ sourceHeight request.subject < sourceHeight subject ∧
    ∃ source, stepEndpoints premise = some (source,request.target) ∧
      ∀ current, BindingsExtends initial current →
        applyBindingsMoved? (captureSites rule) current (stepDepth (captureSites rule) premise) source =
          some request.subject

abbrev Reply := Witness × Pattern
abbrev Frame := List Witness × Bindings

def checkReply (target : Pattern) (bindings : Bindings) (answer : Reply) : Option (Witness × Bindings) := do
  let matched ← (matchPattern target answer.2).head?
  let result ← mergeBindings bindings matched
  return (.premiseStep answer.1 answer.2 matched result,result)

theorem checkReply_extends {target : Pattern} {bindings : Bindings} {answer : Reply}
    {result : Witness × Bindings} (checked : checkReply target bindings answer = some result) :
    BindingsExtends bindings result.2 := by
  obtain ⟨matched,_,remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨after_,merge,ends⟩ := Option.bind_eq_some_iff.mp remaining
  have equal : (Witness.premiseStep answer.1 answer.2 matched after_,after_) = result :=
    Option.some.inj ends
  subst result
  exact fun _ _ held => mergeBindings_subsumed_left merge held

def checkTuple : Bindings → List Request → List Reply → Option Frame
  | bindings, [], [] => some ([],bindings)
  | bindings, request :: requests, reply :: replies => do
    let (witness,bindings) ← checkReply request.target bindings reply
    let (rest,bindings) ← checkTuple bindings requests replies
    return (witness :: rest,bindings)
  | _, _, _ => none

def checkedTuples (call : Pattern → List Reply) (bindings : Bindings) (requests : List Request) : List Frame :=
  (premiseTuples (requests.map fun req => call req.subject)).filterMap (checkTuple bindings requests)

private theorem respond {rule : RewriteRule} {subject : Pattern} {initial current : Bindings}
    {premise : Premise} {request : Request} (prepared : Prepared rule subject initial premise request)
    (extends_ : BindingsExtends initial current) (env : Engine.RelationEnv) (language : LanguageDef.Source)
    (call : Pattern → List Reply) :
    premiseAtUsing env language call (captureSites rule) current premise =
      (call request.subject).filterMap (checkReply request.target current) := by
  obtain ⟨candidate,target⟩ := request
  obtain ⟨shaped,_,source,endpoints,agrees⟩ := prepared
  have moved := agrees current extends_
  have one (answer : Reply) :
      ((matchPattern target answer.2).filterMap fun matched =>
        (mergeBindings current matched).map fun result => (.premiseStep answer.1 answer.2 matched result,result))
        = (checkReply target current answer).toList := by
    obtain ⟨found,match_⟩ := tree_match_single target answer.2 shaped
    rw [checkReply,match_]
    cases found with
    | none => rfl
    | some matched => cases read : mergeBindings current matched <;> simp [read]
  have exactList :
      (call candidate).flatMap (fun answer =>
        (matchPattern target answer.2).filterMap fun matched =>
          (mergeBindings current matched).map fun result => (.premiseStep answer.1 answer.2 matched result,result)) =
        (call candidate).filterMap (checkReply target current) := by
    rw [List.filterMap_eq_flatMap_toList]
    exact List.flatMap_congr (fun answer _ => one answer)
  cases premise <;> simp only [stepEndpoints] at endpoints <;> cases endpoints <;>
    simpa [premiseAtUsing,isBase,stepEndpoints,moved] using exactList

/-- Eager source checking and checking one complete tuple at a time
produce the same list. This equality preserves order and multiplicity. -/
theorem source_eq_checkedTuples {rule : RewriteRule} {subject : Pattern} {initial : Bindings}
    {premises : List Premise} {requests : List Request}
    (prepared : List.Forall₂ (Prepared rule subject initial) premises requests)
    (env : Engine.RelationEnv) (language : LanguageDef.Source) (call : Pattern → List Reply)
    (current : Bindings) (extends_ : BindingsExtends initial current) :
    premisesAtUsing env language call (captureSites rule) current premises =
      checkedTuples call current requests := by
  induction prepared generalizing current with
  | nil => rfl
  | @cons premise request premises requests first rest ih =>
    rw [premisesAtUsing,respond first extends_ env language call,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
    simp only [checkedTuples,List.map_cons,premiseTuples,joined,List.map_flatMap,List.map_map,
      List.filterMap_flatMap,List.filterMap_map,Function.comp_apply]
    apply List.flatMap_congr
    intro answer _
    cases checked : checkReply request.target current answer with
    | none =>
      simp [checked,checkTuple]
    | some reply =>
      have extends' : BindingsExtends initial reply.2 := fun _ _ held =>
        checkReply_extends checked _ _ (extends_ _ _ held)
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [ih reply.2 extends']
      simp [checkedTuples,checkTuple,checked,List.map_filterMap,Option.map_eq_bind]

/-- Checking a certified prefix of candidate tuples certifies the same
prefix of source continuations, with the original bindings at entry. -/
def sourcePrefix {rule : RewriteRule} {subject : Pattern} {initial : Bindings}
    {premises : List Premise} {requests : List Request}
    (prepared : List.Forall₂ (Prepared rule subject initial) premises requests)
    (env : Engine.RelationEnv) (language : LanguageDef.Source) (call : Pattern → List Reply)
    (prefix_ : MenuPrefix (premiseTuples (requests.map fun req => call req.subject))) :
    MenuPrefix (premisesAtUsing env language call (captureSites rule) initial premises) :=
  (source_eq_checkedTuples prepared env language call initial (fun _ _ held => held)).symm ▸
    prefix_.checked (checkTuple initial requests)

/-- The final reduct check converts a prefix of premise continuations
into the prefix of this declaration's root firings. -/
def sourceFiringPrefix {rule : RewriteRule} {subject : Pattern} {initial : Bindings}
    {premises : List Premise} {requests : List Request}
    (prepared : List.Forall₂ (Prepared rule subject initial) premises requests)
    (env : Engine.RelationEnv) (language : LanguageDef.Source) (call : Pattern → List Reply) (ordinal : Nat)
    (prefix_ : MenuPrefix (premiseTuples (requests.map fun req => call req.subject))) :
    MenuPrefix ((premisesAtUsing env language call (captureSites rule) initial premises).filterMap fun entry =>
      (ruleReduct? rule entry.2).map fun target => (Witness.rule ordinal initial entry.1,target)) :=
  (sourcePrefix prepared env language call prefix_).checked fun entry =>
    (ruleReduct? rule entry.2).map fun target => (Witness.rule ordinal initial entry.1,target)

theorem prepare_all {rule : RewriteRule} {subject : Pattern} {initial : Bindings}
    (admitted : ruleAdmitted rule = true) (matched : initial ∈ matchRule rule subject)
    (treeTargets : ∀ p ∈ rule.premises, ∀ {s t}, stepEndpoints p = some (s,t) → tree t = true) :
    ∃ requests, List.Forall₂ (Prepared rule subject initial) rule.premises requests := by
  have go (premises : List Premise) (inside : ∀ p ∈ premises, p ∈ rule.premises) :
      ∃ requests, List.Forall₂ (Prepared rule subject initial) premises requests := by
    induction premises with
    | nil => exact ⟨[],.nil⟩
    | cons first rest ih =>
      obtain ⟨requests,tail⟩ := ih (fun p found => inside p (List.mem_cons_of_mem _ found))
      have present := inside first List.mem_cons_self
      obtain ⟨source,target,value,endpoints,smaller,agrees⟩ := captured_request admitted present matched
      exact ⟨⟨value,target⟩ :: requests,
        .cons ⟨treeTargets first present endpoints,smaller,source,endpoints,agrees⟩ tail⟩
  exact go _ (fun _ found => found)

/-- A constructor's roster skips precisely declarations whose head
cannot match, even when the fields introduce binders. -/
theorem stepsAt_by_head (env : Engine.RelationEnv) (language : LanguageDef.Source)
    (rooted : ∀ rule ∈ language.rewrites, ∃ head fields, rule.left = .apply head fields ∧
      leftByCapture rule = true)
    (fuel : Nat) (head : String) (fields : List Pattern) :
    stepsAt env language (fuel + 1) (.apply head fields) =
      (RootMenuFrontier.headDeclarations language head).flatMap fun ordinal =>
        match language.rewrites[ordinal]? with
        | none => []
        | some rule =>
          (matchRule rule (.apply head fields)).flatMap fun initial =>
            (premisesAtUsing env language (stepsAt env language fuel) (captureSites rule)
              initial rule.premises).filterMap fun entry =>
                (ruleReduct? rule entry.2).map fun target => (.rule ordinal initial entry.1,target) := by
  let fire (ordinal : Nat) : List Reply :=
    match language.rewrites[ordinal]? with
    | none => []
    | some rule =>
      (matchRule rule (.apply head fields)).flatMap fun initial =>
        (premisesAtUsing env language (stepsAt env language fuel) (captureSites rule)
          initial rule.premises).filterMap fun entry =>
            (ruleReduct? rule entry.2).map fun target => (.rule ordinal initial entry.1,target)
  simp only [stepsAt]
  change (List.range language.rewrites.length).flatMap fire =
    (RootMenuFrontier.headDeclarations language head).flatMap fire
  have indices : language.rewrites.zipIdx.map Prod.snd = List.range language.rewrites.length := by
    rw [List.zipIdx_map_snd,List.range_eq_range']
  rw [← indices,List.flatMap_map,RootMenuFrontier.headDeclarations,
    List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  rintro ⟨rule,ordinal⟩ present
  have found : language.rewrites[ordinal]? = some rule := List.mk_mem_zipIdx_iff_getElem?.mp present
  obtain ⟨label,params,declared,captures⟩ := rooted rule (List.mem_of_getElem? found)
  by_cases same : label = head
  · simp [RootMenuFrontier.headDeclaration,declared,same]
  · have absent : matchRule rule (.apply head fields) = [] := by
      rw [matchRule_eq_matchPattern captures,declared]
      simp [matchPattern,same]
    simp [RootMenuFrontier.headDeclaration,declared,same,fire,found,absent]

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.ScopedPremiseTuples
