module

public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionFormation

/-!
# Questions at different vertices of an authored family

The diagram supplies the routes. Each endpoint or local assumption is
first checked at its own origin, then read at the common stage. A change
of index is prefixed to the path in the receiving diagram. The two
parts of that path are never inferred from the answer to a query.

For open sequents a stage may change the names and arities of the local
predicates. The actual assignments are sent through the same map as
the formal ones. The receiving context and the order of the hypotheses
must agree before they can be used together.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Receiving (Plan Hop positive)
open IndCompiler.Contextual
open LbnfDecode (Decode)
open SortReadback (bind_ok)

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

/-- A rendering of the route in the endpoint syntax. Kernel judgments
are formed directly from the typed arrivals in `receive`. -/
def endpoint (row : Atom) : Decode Atom := do
  let [site,t,x] ← fields "at" row | throw "expected a stage, sort and term"
  let (s,hops) ← D.routeFor site
  let _ ← Questions.between s.program t x t x
  throughHops hops (.expression [.symbol "endpoint",t,x])

def LocalCall.transport (f : LocalCall) (h : Hop) : Decode LocalCall := do
  let ctx ← f.context.mapM fun row => do
    let [x,t] ← fields "binding" row | throw "expected a local binding"
    return Atom.expression [.symbol "binding",x,← hopTypeImage h t]
  let assigns ← match f.assignments with
    | none => pure none
    | some xs => do
      let ys ← xs.mapM fun row => do
        let [x,t,v] ← fields "assign" row | throw "expected a formal assignment"
        return Atom.expression [.symbol "assign",x,← hopTypeImage h t,← hopObject h v]
      pure (some ys)
  return ⟨ctx,assigns,← hopStep h f.predicate⟩

def call (row : Atom) : Decode LocalCall := do
  let (site,q) ← Part.callAt row
  let (s,hops) ← D.routeFor site
  let _ ← Questions.sequent s.program q.context [] q.applied
  hops.foldlM LocalCall.transport q

def sequent (facts : List Atom) (goal : Atom) : Decode Atom := do
  let conclusion ← D.call goal
  let hs ← facts.mapM D.call
  unless hs.all (fun fact => fact.context == conclusion.context) do
    throw "the local contexts of the received hypotheses do not agree"
  return .expression [.symbol "sequent-at",.expression (.symbol "context" :: conclusion.context),
    .expression (.symbol "assumptions" :: hs.map LocalCall.applied),conclusion.applied]

def question (q : Atom) : Decode Atom := do
  match q with
  | .expression [.symbol "between",l,t] =>
    return .expression [.symbol "between",← D.endpoint l,← D.endpoint t]
  | .expression [.symbol "judgment-at",g] => D.sequent [] g
  | .expression [.symbol "sequent-at",hs,g] =>
    D.sequent (← fields "assumptions" hs) g
  | _ => throw "expected a positive question"

def questions : Atom → List Atom
  | .expression (.symbol "together" :: xs) => xs.flatMap questions
  | q => [q]

abbrev Request (s : Submission) := {q : s.Claim // positive s.program q}

/-- The order on endpoints is left to right. In a sequent keep the
goal first, followed by its assumptions in their written order. -/
inductive InquiryForm
  | between (left right : Part)
  | judgment (goal : Part) (facts : List Part)

namespace InquiryForm

def parse : Atom → Decode InquiryForm
  | .expression [.symbol "between",l,t] => return .between (← Part.pointAt l) (← Part.pointAt t)
  | .expression [.symbol "judgment-at",g] => return .judgment (← Part.statementAt g) []
  | .expression [.symbol "sequent-at",hs,g] => do
    let facts ← fields "assumptions" hs
    return .judgment (← Part.statementAt g) (← facts.mapM Part.statementAt)
  | _ => throw "expected a positive question"

def pieces : InquiryForm → List Part
  | .between l r => [l,r]
  | .judgment g hs => g :: hs

def combine {D : TypedDiagram r lookup plan} (a : InquiryForm) (b : D.Assembly) :
    Decode (DependentJudgments.Motion.Query D.receiver.program.root) :=
  match a with
  | .between .. => b.path
  | .judgment .. => b.judgment

theorem typed {D : TypedDiagram r lookup plan} {p : InquiryForm} {a : D.Assembly}
    {q : DependentJudgments.Motion.Query D.receiver.program.root}
    (formed : Assembly.gather D p.pieces = .ok a) (computed : p.combine a = .ok q) :
    DependentJudgments.Motion.Typed D.receiver.program.root q := by
  have well := Assembly.formed formed
  cases p with
  | between => exact Assembly.path_typed well computed
  | judgment => exact Assembly.judgment_typed well computed

end InquiryForm

/-- Only atoms written at the origins enter the language readers.
The receiving question uses the action on typed terms, including
the terms in formal assignments and every instance of each hypothesis. -/
def assemble (input : InquiryForm) : Decode (Request D.receiver) :=
  match seen : Assembly.gather D input.pieces with
  | .error msg => .error msg
  | .ok group =>
    match read : input.combine group with
    | .error msg => .error msg
    | .ok goal =>
      let p : D.receiver.Claim := ⟨goal,InquiryForm.typed seen read⟩
      if ok : positive D.receiver.program p then .ok ⟨p,ok⟩
      else .error "structural test in a positive batch"

theorem assembled {input : InquiryForm} {p : Request D.receiver}
    (ok : D.assemble input = .ok p) :
    ∃ group : D.Assembly, Assembly.gather D input.pieces = .ok group ∧
      group.parts.map (fun x => x.source) = input.pieces ∧
      input.combine group = .ok p.val.val ∧
      ∀ member ∈ group.parts, Positive.Route member.arrival.visit.via.action := by
  unfold assemble at ok
  split at ok <;> try contradiction
  rename_i group arrived
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  exact ⟨group,arrived,Assembly.sources arrived,by assumption,fun member _ =>
    member.arrival.visit.action member.arrival.authorized⟩

/-- A path at a single origin has one shared telescope. Transport the
whole typed question when its rigid names are unambiguous. Distinct
source sorts can introduce two objects with the same spelling. Those
are joined by name and receiving sort, like endpoints from two stages. -/
def pathNames (P : Program) (t x u y : Atom) :=
  (ProviderTables.freshNames P.root (.expression [.symbol "prove",
    .expression [.symbol "sorts",t,u],x,.symbol "~>*",y])).map Prod.snd

def direct (input : InquiryForm) : Decode (Option (Request D.receiver)) := do
  let .between (.endpoint s t x) (.endpoint r u y) := input | .ok none
  if s = r then
    let v ← D.depart s
    if v.certified D.rank then
      if (pathNames v.input.program t x u y).Nodup then
        let q ← Questions.between v.input.program t x u y
        let target := v.via.action.claim q
        if ok : positive D.receiver.program target then return some ⟨target,ok⟩
        else throw "expected a positive path"
      else .ok none
    else .error "the route lacks an image of a declaration"
  else .ok none

def receive (q : Atom) : Decode (Request D.receiver) := do
  let input ← InquiryForm.parse q
  if let some result ← D.direct input then return result
  D.assemble input

def OriginPath (input : InquiryForm) (p : Request D.receiver) : Prop :=
  ∃ s t x u y, input = .between (.endpoint s t x) (.endpoint s u y) ∧
    ∃ (v : D.Visit) (localAsk : v.input.Claim), D.depart s = .ok v ∧
      v.certified D.rank ∧ (pathNames v.input.program t x u y).Nodup ∧
      Questions.between v.input.program t x u y = .ok localAsk ∧
      p.val = v.via.action.claim localAsk

theorem at_origin {input : InquiryForm} {p : Request D.receiver}
    (ok : D.direct input = .ok (some p)) : D.OriginPath input p := by
  unfold direct at ok
  split at ok
  split at ok
  rename_i a t x b u y same
  obtain rfl : a = b := same
  obtain ⟨v,atSite,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  split at ok
  obtain ⟨localAsk,read,ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases Option.some.inj (Except.ok.inj ok)
  exact ⟨a,t,x,u,y,rfl,v,localAsk,atSite,by assumption,by assumption,read,rfl⟩
  all_goals cases ok

theorem received {q : Atom} {p : Request D.receiver} (ok : D.receive q = .ok p) :
    ∃ input : InquiryForm, InquiryForm.parse q = .ok input ∧
      (D.OriginPath input p ∨ ∃ group : D.Assembly,
        Assembly.gather D input.pieces = .ok group ∧
        group.parts.map (fun x => x.source) = input.pieces ∧
        input.combine group = .ok p.val.val ∧
        ∀ member ∈ group.parts, Positive.Route member.arrival.visit.via.action) := by
  obtain ⟨input,read,ok⟩ := bind_ok ok
  obtain ⟨v,route,ok⟩ := bind_ok ok
  refine ⟨input,read,?_⟩
  cases v with
  | none => exact .inr (D.assembled ok)
  | some z =>
    cases Except.ok.inj ok
    exact .inl (D.at_origin route)

theorem direct_path {s t x u y : Atom} {v : D.Visit} {q : v.input.Claim}
    {p : Request D.receiver} (names : (pathNames v.input.program t x u y).Nodup)
    (start : D.depart s = .ok v) (read : Questions.between v.input.program t x u y = .ok q)
    (ok : D.receive (.expression [.symbol "between",.expression [.symbol "at",s,t,x],
      .expression [.symbol "at",s,u,y]]) = .ok p) :
    p.val = v.via.action.claim q := by
  have parsed : InquiryForm.parse (.expression [.symbol "between",.expression [.symbol "at",s,t,x],
      .expression [.symbol "at",s,u,y]]) = .ok (.between (.endpoint s t x) (.endpoint s u y)) := rfl
  obtain ⟨input,got,ok⟩ := bind_ok ok
  cases Except.ok.inj (parsed.symm.trans got)
  obtain ⟨answer,found,ok⟩ := bind_ok ok
  simp only [direct,ite_true,start,names,read,bind,Except.bind] at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  cases Except.ok.inj found
  cases Except.ok.inj ok
  rfl

theorem direct_answer {s t x u y : Atom} {v : D.Visit} {q : v.input.Claim}
    {p : Request D.receiver} (names : (pathNames v.input.program t x u y).Nodup)
    (start : D.depart s = .ok v) (read : Questions.between v.input.program t x u y = .ok q)
    (ok : D.receive (.expression [.symbol "between",.expression [.symbol "at",s,t,x],
      .expression [.symbol "at",s,u,y]]) = .ok p) :
    Positive.Family.answers D.receiver.program p.val ↔
      Positive.Family.answers D.receiver.program (v.via.action.claim q) := by
  rw [D.direct_path names start read ok]

#print axioms direct_answer

def batch (q : Atom) := (questions q).mapM D.receive

theorem ordered {q : Atom} {qs : List (Request D.receiver)} (ok : D.batch q = .ok qs) :
    qs.length = (questions q).length ∧
    ∀ k (h : k < (questions q).length), ∃ p, qs[k]? = some p ∧
      D.receive ((questions q)[k]) = .ok p := by
  have paired := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok
  have len := paired.length_eq.symm
  refine ⟨len,fun k h => ?_⟩
  have bound : k < qs.length := by simpa [len] using h
  exact ⟨qs[k],List.getElem?_eq_getElem bound,(List.forall₂_iff_get.mp paired).2 k h bound⟩

#print axioms received
#print axioms ordered

end TypedDiagram
end Mettapedia.GSLT.FamilyInterpretation
