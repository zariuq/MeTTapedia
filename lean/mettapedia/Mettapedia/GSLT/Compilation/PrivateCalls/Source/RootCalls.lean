module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallEnumeration
public import Mettapedia.OSLF.Framework.GeneralCanonicalQueryOccurrences

/-! # Productive root clauses with private returns

An entry binds the input of an authored rule. Each premise requests its
captured operand. Its private return matches the result, merges the new
bindings with the current branch, and passes the proof occurrence to the
rest of the body.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep GeneralFirstOrderProjection
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (matchPattern_length_le_one)
open Hosting.Premises.CallReturn
open EvaluationPremiseMachine (Request Clause Table Answers replies resume table)

abbrev Answer := Witness × Pattern
abbrev Code := Body Pattern Answer Empty
abbrev RuleId := Nat × Bindings
abbrev RootProgram := Program Pattern Answer Empty RuleId

def outputMatches (b : Bindings) (q : Request) (value : Pattern) : List (Bindings × Bindings) :=
  (matchPattern q.target value).filterMap fun matched =>
    (mergeBindings b matched).map (fun after_ => (matched,after_))

def matchOutput (b : Bindings) (q : Request) (value : Pattern) : Option (Bindings × Bindings) :=
  (outputMatches b q value).head?

def withProof (answer : Answer) (match_ : Bindings × Bindings) : Witness × Bindings :=
  (.premiseStep answer.1 answer.2 match_.1 match_.2,match_.2)

def mergeReply (b : Bindings) (q : Request) (answer : Answer) : Option (Witness × Bindings) :=
  (matchOutput b q answer.2).map (withProof answer)

private theorem single_reply (b : Bindings) (q : Request) (answer : Answer) :
    replies (fun _ => [answer]) b q = (outputMatches b q answer.2).map (withProof answer) := by
  simp [replies,outputMatches,withProof,List.map_filterMap,Option.map_map,Function.comp_def]

/-- Read the reply at the point where it is used. In particular a later
premise can constrain a variable that the previous reply has already bound. -/
def premises : List Request → Bindings → (List Witness → Bindings → Code) → Code
  | [],b,finish => finish [] b
  | q :: more,b,finish => .invoke (applyBindings b (.fvar q.input)) fun ans =>
    match mergeReply b q ans with
    | none => .refuse
    | some (used,after_) => premises more after_ (fun proofs final => finish (used :: proofs) final)

def clauseBody (c : Clause) (ordinal : Nat) (initial : Bindings) : Code :=
  premises c.requests initial fun proofs final =>
    match ruleReduct? c.rule final with
    | none => .refuse
    | some t => .yield (.rule ordinal initial proofs,t)

/-- Rule selection follows the source order. The only bindings chosen at
entry are those returned by matching the rule's input. -/
def entries (code : Table) (s : Pattern) : List (RuleId × Code) :=
  (List.range code.length).flatMap fun i =>
    match code[i]?.join with
    | none => []
    | some clause => (matchRule clause.rule s).map fun b => ((i,b),clauseBody clause i b)

def program (code : Table) : RootProgram where
  entry s id body := (id,body) ∈ entries code s
  holds := Empty.elim

export Enumeration (bodyAnswers)

def scan (code : Table) (call : Pattern → Answers) (s : Pattern) : Answers :=
  (entries code s).flatMap (fun entry => bodyAnswers call entry.2)

/-- The private return expects an ordinary constructor pattern, which
admits at most one merged substitution for a particular child occurrence. -/
def OrdinaryOutputs (code : Table) : Prop :=
  ∀ (i : Nat) (c : Clause), code[i]?.join = some c → ∀ q ∈ c.requests, FirstOrder q.target

theorem ordinaryOutputs_of_source {l : LanguageDef.Source} (source : ClosedPremises.Program l) :
    OrdinaryOutputs (table l) := by
  intro i c found q mentioned
  simp only [table,←source.inventory,List.getElem?_map] at found
  cases at_ : source.arms[i]? with
  | none => simp [at_] at found
  | some arm =>
    have same : (⟨arm.rule,arm.qs⟩ : Clause) = c := by
      simpa [at_,EvaluationPremiseMachine.row?,arm.requests] using found
    subst c
    exact arm.targets q mentioned

private theorem head_all {α : Type} (xs : List α) (small : xs.length ≤ 1) :
    xs.head?.toList = xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail => simp at small

private theorem mergeReply_exact {q : Request} (ordinary : FirstOrder q.target) (b : Bindings)
    (answer : Answer) : (mergeReply b q answer).toList = replies (fun _ => [answer]) b q := by
  have small : (outputMatches b q answer.2).length ≤ 1 :=
    (List.length_filterMap_le ..).trans (matchPattern_length_le_one ordinary answer.2)
  rw [single_reply]
  simp only [mergeReply,matchOutput,Option.toList_map,head_all _ small]

theorem premises_answers (call : Pattern → Answers) (qs : List Request) (b : Bindings)
    (ordinary : ∀ q ∈ qs, FirstOrder q.target) (finish : List Witness → Bindings → Code) :
    bodyAnswers call (premises qs b finish) =
      (resume call b qs).flatMap (fun (proofs,after_) => bodyAnswers call (finish proofs after_)) := by
  induction qs generalizing b finish with
  | nil => simp [premises,resume]
  | cons q qs ih =>
    simp only [premises,bodyAnswers,resume,replies,List.flatMap_assoc,List.flatMap_map]
    apply List.flatMap_congr
    intro child used
    have head := mergeReply_exact (ordinary q List.mem_cons_self) b child
    simp only [replies,List.flatMap_cons,List.flatMap_nil,List.append_nil] at head
    rw [←head]
    cases decoded : mergeReply b q child with
    | none => rfl
    | some reply =>
      obtain ⟨proof,bindings⟩ := reply
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact ih bindings (fun q' at_ => ordinary q' (List.mem_cons_of_mem q at_)) _

theorem clause_answers (call : Pattern → Answers) (clause : Clause) (ordinal : Nat) (initial : Bindings)
    (ordinary : ∀ q ∈ clause.requests, FirstOrder q.target) :
    bodyAnswers call (clauseBody clause ordinal initial) =
      (resume call initial clause.requests).filterMap fun (proofs,final) =>
        (ruleReduct? clause.rule final).map (fun t => (.rule ordinal initial proofs,t)) := by
  unfold clauseBody
  rw [premises_answers call _ _ ordinary,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  rintro ⟨proofs,final⟩ used
  cases reduced : ruleReduct? clause.rule final <;> simp [reduced,bodyAnswers]

/-- The ordered execution of the private bodies has the same proof word
and result for every occurrence of the reference root menu. -/
theorem scan_eq {code : Table} (ordinary : OrdinaryOutputs code) (call : Pattern → Answers) (s : Pattern) :
    scan code call s = EvaluationPremiseMachine.scan code call s := by
  simp only [scan,entries,EvaluationPremiseMachine.scan,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i used
  cases found : code[i]?.join with
  | none => rfl
  | some clause =>
    simp only [List.flatMap_map,EvaluationPremiseMachine.Clause.fire]
    apply List.flatMap_congr
    intro initial hit
    exact clause_answers call clause i initial (ordinary i clause found)

/-- This depth bounds recursive root calls. An observer must qualify the
bound before treating the returned list as a complete menu. -/
def runAt (code : Table) : Nat → Pattern → Answers
  | 0,_ => []
  | n+1,s => scan code (runAt code n) s

theorem runAt_eq {code : Table} (ordinary : OrdinaryOutputs code) (n : Nat) :
    runAt code n = EvaluationPremiseMachine.runAt code n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [runAt,ih,scan_eq ordinary]
    rfl

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
