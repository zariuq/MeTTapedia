module

public import Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck
public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration
public import Mettapedia.Data.List.OptionMapM
public import Mettapedia.GSLT.Compilation.RecursiveGuestIsolation

/-! # Compiling structurally descending guest-step premises

A request names an input captured below the root of a first-order constructor
pattern. On each child reply its output is matched and merged with the branch's
bindings before the remaining requests resume. Distinct child proofs remain
separate even when they return the same term.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationPremiseMachine
open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep GeneralFirstOrderProjection
open Substitution (freeVars)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight sourceListHeight)

structure Request where
  input : String
  target : Pattern
  deriving Repr, DecidableEq

def readRequest : Premise → Option Request
  | .congruence (.fvar x) target => some ⟨x,target⟩
  | _ => none

def Request.premise (q : Request) : Premise := .congruence (.fvar q.input) q.target

theorem readRequest_iff (premise : Premise) (q : Request) :
    readRequest premise = some q ↔ premise = q.premise := by
  cases q with | mk x target =>
    cases premise <;> simp [readRequest,Request.premise]
    next s t => cases s <;> simp [eq_comm]

/-- Every recursive input was captured by this root match. A previous
premise may bind more variables but cannot manufacture the next input. -/
def descending (r : RewriteRule) (qs : List Request) : Bool :=
  (match r.left with | .apply .. => true | _ => false) &&
    checkFirstOrder r.left && leftByCapture r && qs.all (fun q => (freeVars r.left).contains q.input)

def requests? (r : RewriteRule) : Option (List Request) := do
  let qs ← r.premises.mapM readRequest
  if qs.isEmpty || descending r qs then return qs else none

structure Clause where
  rule : RewriteRule
  requests : List Request

def row? (r : RewriteRule) := (requests? r).map (Clause.mk r)

abbrev Table := List (Option Clause)
def table (l : LanguageDef.Source) : Table := l.rewrites.map row?

abbrev Answers := List (Witness × Pattern)
abbrev Frames := List (List Witness × Bindings)

/-- A suspended request receives each child derivation with the bindings
that resume this branch. -/
def replies (call : Pattern → Answers) (b : Bindings) (q : Request) : List (Witness × Bindings) :=
  (call (applyBindings b (.fvar q.input))).flatMap fun entry =>
    (matchPattern q.target entry.2).filterMap fun matched =>
      (mergeBindings b matched).map fun after_ => (.premiseStep entry.1 entry.2 matched after_,after_)

def resume (call : Pattern → Answers) (b : Bindings) : List Request → Frames
  | [] => [([],b)]
  | q :: qs => (replies call b q).flatMap fun e =>
    (resume call e.2 qs).map fun rest => (e.1 :: rest.1,rest.2)

def Clause.fire (c : Clause) (ordinal : Nat) (call : Pattern → Answers) (s : Pattern) : Answers :=
  (matchRule c.rule s).flatMap fun initial =>
    (resume call initial c.requests).filterMap fun (proof,final) =>
      (ruleReduct? c.rule final).map fun t => (.rule ordinal initial proof,t)

def scan (code : Table) (call : Pattern → Answers) (s : Pattern) : Answers :=
  (List.range code.length).flatMap fun i =>
    match code[i]?.join with
    | none => []
    | some row => row.fire i call s

def runAt (code : Table) : Nat → Pattern → Answers
  | 0,_ => []
  | n+1,s => scan code (runAt code n) s

/-- The maximum possible proof depth is computed from the question. All
recursive calls descend strictly in this measure on an admitted table. -/
def run (code : Table) (s : Pattern) := runAt code (sourceHeight s) s

def Admitted (l : LanguageDef.Source) : Prop := ∀ r ∈ l.rewrites, (requests? r).isSome

private theorem rendered {ps : List Premise} {qs : List Request} (ok : ps.mapM readRequest = some qs) :
    qs.map Request.premise = ps := by
  have paired := Mettapedia.Data.List.option_mapM_forall₂ readRequest ps qs ok
  clear ok
  induction paired with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,(readRequest_iff ..).mp h,ih]

theorem request_fields {r : RewriteRule} {qs : List Request} (h : requests? r = some qs) :
    qs.map Request.premise = r.premises ∧ (qs = [] ∨ descending r qs = true) := by
  unfold requests? at h
  obtain ⟨read,source,tail⟩ := Option.bind_eq_some_iff.mp h
  split at tail
  · rename_i valid
    cases tail
    exact ⟨rendered source,by simpa using valid⟩
  · contradiction

/-- Source syntax for a finite sequence of child requests. This condition
uses constructor shape, capture convention, and the variables of the input. -/
def Descending (r : RewriteRule) (qs : List Request) : Prop :=
  (∃ head args, r.left = .apply head args) ∧ FirstOrder r.left ∧ leftByCapture r = true ∧
  ∀ q ∈ qs, q.input ∈ freeVars r.left

open private checked_tree from Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

theorem descending_iff (r : RewriteRule) (qs : List Request) : descending r qs = true ↔ Descending r qs := by
  cases h : r.left <;> simp [descending,Descending,h,checked_tree,and_assoc]

theorem requests_iff (r : RewriteRule) (qs : List Request) :
    requests? r = some qs ↔ qs.map Request.premise = r.premises ∧ (qs = [] ∨ Descending r qs) := by
  constructor
  · intro h
    simpa [←descending_iff] using request_fields h
  · rintro ⟨syntax_,admitted⟩
    have read : (qs.map Request.premise).mapM readRequest = some qs := by
      clear syntax_ admitted
      induction qs with
      | nil => rfl
      | cons q qs ih => rw [List.map_cons,List.mapM_cons,(readRequest_iff ..).mpr rfl,ih]; rfl
    unfold requests?
    rw [←syntax_,read]
    obtain rfl | d := admitted
    · rfl
    · simp [(descending_iff ..).mpr d]

theorem resume_eq (l : LanguageDef.Source) (env : Engine.RelationEnv) (sites : Pattern) (call : Pattern → Answers)
    (qs : List Request) (b : Bindings) :
    resume call b qs = premisesAtUsing env l call sites b (qs.map Request.premise) := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih =>
    have input := instantiate_source sites b (premise := .congruence (.fvar q.input) q.target) rfl rfl
    simp only [resume,replies,List.map_cons,premisesAtUsing,Request.premise,premiseAtUsing,isBase,
      Bool.false_eq_true,ite_false,stepEndpoints,input,ih,Option.toList_some,List.flatMap_singleton]

theorem scan_eq (l : LanguageDef.Source) (env : Engine.RelationEnv) (good : Admitted l) (call : Pattern → Answers) (s : Pattern) :
    scan (table l) call s = (List.range l.rewrites.length).flatMap fun i =>
      match l.rewrites[i]? with
      | none => []
      | some r => (matchRule r s).flatMap fun initial =>
          (premisesAtUsing env l call (captureSites r) initial r.premises).filterMap fun entry =>
            (ruleReduct? r entry.2).map fun target => (.rule i initial entry.1,target) := by
  simp only [scan,table,List.length_map,List.getElem?_map]
  apply List.flatMap_congr
  intro i _
  cases found : l.rewrites[i]? with
  | none => rfl
  | some r =>
    obtain ⟨qs,valid⟩ := Option.isSome_iff_exists.mp (good r (List.mem_of_getElem? found))
    simp only [row?,valid,Option.map_some,Option.join_some,Clause.fire,resume_eq l env (captureSites r),
      (request_fields valid).1]

theorem runAt_eq (l : LanguageDef.Source) (env : Engine.RelationEnv) (good : Admitted l) (n : Nat) (s : Pattern) :
    runAt (table l) n s = stepsAt env l n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [runAt,funext ih]; exact scan_eq l env good _ s

/-- Scanning a term whose matching rules are unconditional needs no
assumption on the premises of the other rules. -/
theorem runAt_eq_of_unconditional (l : LanguageDef.Source) (env : Engine.RelationEnv) (fuel : Nat) (s : Pattern)
    (ready : ∀ r ∈ l.rewrites, ∀ b ∈ matchRule r s, r.premises = []) :
    runAt (table l) fuel s = stepsAt env l fuel s := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [runAt, stepsAt, scan, table, List.length_map, List.getElem?_map]
    apply List.flatMap_congr
    intro i _
    cases found : l.rewrites[i]? with
    | none => rfl
    | some rule =>
      by_cases empty : matchRule rule s = []
      · cases requests : requests? rule <;> simp [row?, requests, Clause.fire, empty]
      · obtain ⟨bindings, matched⟩ := List.exists_mem_of_ne_nil _ empty
        have premises := ready rule (List.mem_of_getElem? found) bindings matched
        have requests : requests? rule = some [] := by simp [requests?, premises, pure]
        simp [row?, requests, Clause.fire, resume, premisesAtUsing, premises]

end Mettapedia.GSLT.Compilation.EvaluationPremiseMachine
