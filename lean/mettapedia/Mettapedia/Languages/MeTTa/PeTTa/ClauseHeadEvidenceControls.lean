module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidence
public import Mettapedia.Machines.OrderedProtocol.ObservedAction

/-! # Controls for observing a head with multiple effects and answers
The original program actions only have a guest-effect constructor.
The second choice reads the world including the first answer's body
write; the last choice changes the world and refuses. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidenceControls
open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol
open MainlineClauseExecution
open MainlineBodyPlanning (Clause)
open MainlineOpenTypeGuard (Bindings)
open IntrinsicTypeFacts (TypeTerm signature named)
open ClauseHeadEvidence (Event Site decorateAll dropMarks enriched)
abbrev World := List String
abbrev GuestExit := MainlineOpenApplication.Exit World String
abbrev Cut := World
abbrev Mark := Event Cut
abbrev ProducerResult (T : Type) := Values World String T

inductive Op where
  | cooked | write (s : String) | require (s : String) | fail | cuts | raises | delays
inductive Goal where
  | primitive (op : Op)
  | choices

def act (opening : Nat → Nat) (op : Op) (b : Bindings) (s : Session World) :
    ObservedAction.Reply Bindings (Session World) GuestExit FiniteUnificationBoundary.Delay String :=
  match op with
  | .cooked =>
    match FiniteUnificationBoundary.check 32 [(b.applyTerm (.var (opening 0)),named "cooked")] with
    | .solved refined => ⟨s,[],.yield (Subst.comp refined b)⟩
    | .refused => ⟨s,[],.next⟩
    | .delayed reason => ⟨s,[],.pause reason⟩
  | .write e => ⟨{s with world := s.world ++ [e]},[e],.yield b⟩
  | .require e => ⟨s,[],if e ∈ s.world then .yield b else .next⟩
  | .fail => ⟨s,[],.next⟩
  | .cuts => ⟨s,[],.cutYield b⟩
  | .raises => ⟨s,[],.fault (.source "boom")⟩
  | .delays => ⟨s,[],.pause .graphReadbackNeeded⟩

def alternativeWords : List (List Op) :=
  [[.cooked,.write "first"],[.cooked,.require "published",.write "resumed"],[.write "failed",.fail]]

def interpret {T : Type} (emit : String → T) (opening : Nat → Nat) : Goal → ClauseKernel Bindings World String (ProducerResult T)
  | .primitive op => ObservedAction.invoke emit (act opening op)
  | .choices => alternatives (alternativeWords.map (execute (fun op => ObservedAction.invoke emit (act opening op))))

def engine {T : Type} (emit : String → T) : Services Goal Empty World String T where
  goal := interpret emit
  eta := fun _ e => nomatch e
  packPartial := fun c => IndependentTypeOutput.row (c.base :: c.bound)

theorem primitive_agreement :
    ClauseHeadEvidence.ServicesAgree (engine (Sum.inr : String → Sum Mark String)) (engine id) := by
  refine ⟨rfl,?_,fun _ e => nomatch e⟩
  intro opening g
  cases g with
  | primitive op => exact ObservedAction.invoke_sim _
  | choices =>
    apply Erasure.choices
    have sim (ws : List Op) : Erasure.Sim (dropMarks (C:=Cut) (E:=String))
        (execute (fun op => ObservedAction.invoke Sum.inr (act opening op)) ws)
        (execute (fun op => ObservedAction.invoke id (act opening op)) ws) := by
      simpa using Erasure.word (drop:=dropMarks (C:=Cut) (E:=String))
        (fun op => ObservedAction.invoke Sum.inr (act opening op))
        (fun op => ObservedAction.invoke id (act opening op)) id ws (fun op _ => ObservedAction.invoke_sim _)
    exact .cons (sim _) (.cons (sim _) (.cons (sim _) .nil))

def clause (name : String) (ps bs : List Goal) : Clause Goal Empty :=
  ⟨⟨name,[.var 0],ps,[]⟩,.evaluated,[],⟨bs,.value (named "yes"),[]⟩,.keep (.value (named "yes"))⟩

def sample := clause "f" [.choices] [.primitive (.write "published")]
def other := clause "other" [] []
def args : List TypeTerm := [.var 40]
def traced (cs : List (Clause Goal Empty)) (actuals := args) :=
  run 96 (enriched id actuals (engine (Sum.inr : String → Sum Mark String))) (decorateAll cs) [] []
    (named "f") actuals none
def source (cs : List (Clause Goal Empty)) (actuals := args) :=
  run 96 (engine id) cs [] [] (named "f") actuals none
def admissions (t : ProducerResult (Sum Mark String)) : List Mark :=
  t.effects.filterMap (fun x => match x with | .inl e => if e.site = .beforeBody then some e else none | _ => none)
def ports (t : ProducerResult (Sum Mark String)) : List (Nat × Site) :=
  t.effects.filterMap (fun x => match x with | .inl e => some (e.slot,e.site) | _ => none)

theorem full_observation :
    let t := traced [other,sample]
    (dropMarks t).effects = ["first","published","resumed","published","failed"] ∧
    (dropMarks t).answers.map (·.value) = [named "yes",named "yes"] ∧
    (admissions t).map (·.cut) = [["first"],["first","published","resumed"]] ∧
    (admissions t).map (fun e => e.projection.map Prod.fst) = [some [named "cooked"],some [named "cooked"]] ∧
    ports t = [(1,.goal 0 .call),(1,.goal 0 .yield),(1,.beforeBody),(1,.goal 0 .redo),
      (1,.goal 0 .yield),(1,.beforeBody),(1,.goal 0 .redo),(1,.goal 0 .next)] := by decide +kernel

theorem plain_is_unchanged (cs : List (Clause Goal Empty)) (actuals : List TypeTerm) :
    dropMarks (traced cs actuals) = source cs actuals :=
  ClauseHeadEvidence.run_erases primitive_agreement ..

/-- Drain the very same head while withholding its original body. There
is only one offer to hand to a second phase. The missing second offer
cannot be restored by preserving order or duplicates in the collected list. -/
theorem eager_collection_loses_an_offer :
    let justHead := {sample with body:={sample.body with goals:=[]}}
    (source [justHead]).effects = ["first","failed"] ∧
    (source [justHead]).answers.length = 1 ∧ (source [sample]).answers.length = 2 := by decide +kernel

/-- The caller deliberately does not invoke its retry continuation. -/
def takeFirst (cs : List (Clause Goal Empty)) (actuals := args) :=
  offer 96 (enriched id actuals (engine (Sum.inr : String → Sum Mark String))) (fun _ => decorateAll cs)
    [] (named "f") actuals none (fun a _ _ => .answer a .done) (fun _ => .done) (fun _ => .done)
    (fun e _ => .fault e) (fun reason s => .fault (.constraintDelay s.world reason)) ⟨[],0⟩

theorem first_does_not_spend_retry :
    let t := takeFirst [other,sample]
    (dropMarks t).effects = ["first","published"] ∧
    ports t = [(1,.goal 0 .call),(1,.goal 0 .yield),(1,.beforeBody)] := by decide +kernel

theorem separate_terminals :
    let test := fun op => traced [clause "f" [.primitive op] []]
    ports (test .raises) = [(0,.goal 0 .call),(0,.goal 0 .fault)] ∧
    ports (test .delays) = [(0,.goal 0 .call),(0,.goal 0 .pause)] ∧
    ports (test .cuts) = [(0,.goal 0 .call),(0,.goal 0 .yield),(0,.beforeBody),
      (0,.goal 0 .redo),(0,.goal 0 .saved)] ∧
    ports (test .fail) = [(0,.goal 0 .call),(0,.goal 0 .next)] := by decide +kernel

theorem no_admission_count_from_final_trace :
    ¬ ∃ decode : ProducerResult String → Nat, ∀ cs,
      decode (source cs) = (admissions (traced cs)).length := by
  rintro ⟨decode,counts⟩
  let before := [clause "f" [.primitive .fail] []]
  let after_ := [clause "f" [] [.primitive .fail]]
  let terminal : ProducerResult String → Bool := fun t => match t with | .done => true | _ => false
  have terminal_iff (t : ProducerResult String) : terminal t = true → t = .done := by cases t <;> simp [terminal]
  have ha := terminal_iff (source before) (by decide +kernel)
  have hb := terminal_iff (source after_) (by decide +kernel)
  have x := counts before
  have y := counts after_
  rw [ha] at x
  rw [hb] at y
  have hx : (admissions (traced before)).length = 0 := by decide +kernel
  have hy : (admissions (traced after_)).length = 1 := by decide +kernel
  omega

end Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidenceControls

