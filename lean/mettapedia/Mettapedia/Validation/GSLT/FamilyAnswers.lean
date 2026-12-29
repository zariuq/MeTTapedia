module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Generators
public import Mettapedia.Validation.GSLT.ReceiptAbstractions
public import Mettapedia.Validation.GSLT.JudgmentAnswers

/-!
# Replay of receiving proofs from family search

Recover the leg for each input from the written diagram and compare it
with the submitted visit. The receiving installation is shared by the
batch. The maps of the source theory have a separate obligation in
`Readings.GeneratorImages`. No local receipt confers authority over an
entire diagram.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Validation.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

/-- Local path replies carry their own service environment. A second
reading of the same theory with different facts is a different stage. -/
structure LocalAnswer where
  origin : Vertex
  installed : Submission
  answer : MovementParameters.OpenProof installed.program

def checkLocal (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (q : Inquiry) (reply : Atom) : Decode LocalAnswer := do
  let .expression [.symbol "fixed",diagram] := q.listing | throw "expected a fixed diagram"
  let ⟨_,d⟩ ← readSquare diagram
  unless d.shape.arrows.isEmpty do throw "the reply needs transport"
  let v := d.vertices.entries[d.tip]
  let .expression [.symbol "between",.expression [.symbol "at",s,a,x],
    .expression [.symbol "at",t,b,y]] := q.question | throw "expected two typed endpoints"
  unless (← vertex s) == v && (← vertex t) == v do throw "the endpoints are not local"
  let .expression [.symbol "Ok",.expression [.symbol "prove",sort,u,.symbol "~>*",z,w]] := reply
    | throw "expected a checked path"
  let expected := if a == b then a else Atom.expression [.symbol "sorts",a,b]
  unless expected == sort && x == u && y == z do throw "the submitted path changes its endpoints"
  let stage ← submit r lookup v.site
  let proof ← ReceiptGraph.checkMovement stage.program v.site.tables
    (.expression [.symbol "prove",sort,x,.symbol "~>*",y]) w
  return ⟨v,stage,proof⟩

namespace Receiving

open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

variable {n : Nat} (plan : Plan n)

def route (start leg : Atom) : Decode (List Hop) := do
  let source ← vertex start
  let some (_,i,lead) := plan.origins.find? (fun row => row.1 == source)
    | throw "unknown source stage"
  let path ← (plan.square.route i).mapM fun j => do
    let some link := plan.maps[j]? | throw "missing generator"
    pure link
  let actions := lead ++ path
  let hops ← fields "via" leg
  unless actions.length == hops.length do throw "the visit changes the length of the route"
  let mut current := source
  for (link,hop) in actions.zip hops do
    let [t,m] ← fields "to" hop | throw "expected a receiving stage and its map"
    unless link.before == current && link.after == (← vertex t) && link.label == m do
      throw "the visit changed a stage or an interpretation"
    current := link.after
  unless current == plan.square.vertices.entries[plan.square.tip] do
    throw "the visit missed the common stage"
  return actions

def object (h : Hop) : Atom → Decode Atom
  | .expression (.grounded (.string head) :: xs) => do
    let args ← xs.mapM (object h)
    match h.ops.lookup head with
    | none => return .expression (text head :: args)
    | some op => ReceiptAbstractions.image op args
  | .expression [.expression [.symbol "Free",.grounded (.string s)],word] =>
    return .expression [.expression [.symbol "Free",text ((h.sorts.lookup s).getD s)],word]
  | .expression xs => do return .expression (← xs.mapM (object h))
  | v => return v

def typeImage (h : Hop) : Atom → Decode Atom
  | .grounded (.string name) => return text ((h.sorts.lookup name).getD name)
  | .expression (.grounded (.string name) :: args) => do
    let k := text ((h.sorts.lookup name).getD name)
    return .expression (k :: (← args.mapM (object h)))
  | .expression xs => do return .expression (← xs.mapM (typeImage h))
  | x => return x

def through (path : List Hop) (field : Atom) : Decode Atom := do
  let mut image := field
  for link in path do
    image ← match image with
      | .expression [.symbol "endpoint",s,v] =>
        pure (.expression [.symbol "endpoint",← typeImage link s,← object link v])
      | .expression (.symbol pred :: args) => do
        let actual ← args.mapM (object link)
        match link.modes.lookup pred with
        | none => pure (.expression (.symbol pred :: actual))
        | some h => do
          unless h.arity == actual.length do throw "wrong number of judgment arguments"
          let ports ← match h.terms with
            | none => pure actual
            | some ts => ts.mapM fun op => ReceiptAbstractions.image op actual
          pure (.expression (.symbol h.name :: ports))
      | _ => throw "malformed observation"
  return image

def visit (s : Atom) (piece : Atom) : Decode (List Hop) := do
  let [tip,leg] ← fields "visit" piece | throw "expected a single visit"
  unless (← plan.square.vertices.index tip) == plan.square.tip do throw "the receipt names a different receiver"
  route plan s leg

def endpoint (a leg : Atom) : Decode (Atom × Atom) := do
  let [s,t,x] ← fields "at" a | throw "missing typed observation"
  let path ← route plan s leg
  let .expression [_,u,y] ← through path (.expression [.symbol "endpoint",t,x])
    | throw "invalid endpoint image"
  return (u,y)

variable (P : Program)

def verified (v : ContextualMovement.Verified P) : MovementParameters.OpenProof P :=
  ⟨[],v.claim,v.lines,v.accepted⟩

def movement (left right probe proof : Atom) : Decode (MovementParameters.OpenProof P) := do
  let [tip,l,r] ← fields "probe" probe | throw "expected two visits to one stage"
  unless (← plan.square.vertices.index tip) == plan.square.tip do throw "wrong common stage"
  let (t,x) ← endpoint plan left l
  let (u,y) ← endpoint plan right r
  let [a,b,.symbol "~>*",c,h] ← fields "prove" proof | throw "expected a path receipt"
  let ty := if t == u then t else Atom.expression [.symbol "sorts",t,u]
  unless a == ty && b == x && c == y do throw "the path answers different endpoints"
  ReceiptGraph.checkMovement P plan.square.vertices.entries[plan.square.tip].site.tables
    (.expression [.symbol "prove",ty,x,.symbol "~>*",y]) h

def judgment (input leg proof : Atom) : Decode (MovementParameters.OpenProof P) := do
  let [s,call] ← fields "at" input | throw "expected a judgment at a stage"
  let image ← through (← visit plan s leg) call
  let request := Atom.expression [.symbol "read-judgment",proof,.expression [.symbol "conclusion",image]]
  return verified P (← ReceiptGraph.recheck P request)

/-- Frame assignments substitute for the rigid variables of a caller.
Inserted terms are checked in the receiving frame, independently of
whether the source goal happens to use an assigned slot. -/
def substitute (args : List (String × Atom)) : Atom → Atom
  | .symbol v => (args.lookup v).getD (.symbol v)
  | .expression xs => .expression (xs.map (substitute args))
  | v => v

def telescope (rows : List Atom) : Decode (ReceiptGraph.Scope P) := do
  for x in rows do
    unless (ReceiptGraph.bindingName x).isSome do throw "expected a caller binding"
  rows.foldlM (ReceiptGraph.extend P []) (← ReceiptGraph.ambient P [])

def applyFrame (path : List Hop) (claim frame : Atom) : Decode (List Atom × Atom) := do
  let image ← through path claim
  match frame with
  | .expression (.symbol "into" :: scope :: rows) =>
    let bindings ← fields "context" scope
    let dest ← telescope P bindings
    let mut previous := []
    for row in rows do
      let [.symbol name,ty,value] ← fields "assign" row | throw "bad assignment"
      if previous.any (fun p : String × Atom => p.1 == name) then throw "two assignments for one slot"
      let mut a := ty
      for link in path do
        a ← typeImage link a
      let u ← MovementReceipt.typeOf P.root dest.env.size dest.env.names (substitute previous a)
      let _ ← MovementReceipt.endpoint P.root dest.env.context dest.env.names u value
      previous := (name,value) :: previous
    return (bindings,substitute previous image)
  | _ =>
    let bindings ← fields "context" frame
    let _ ← telescope P bindings
    return (bindings,image)

def sequent (hs target legs proof : Atom) : Decode (MovementParameters.OpenProof P) := do
  let assumptions ← fields "assumptions" hs
  let paths ← fields "visits" legs
  unless paths.length == assumptions.length + 1 do throw "wrong number of sequent legs"
  let mut points : Array (List Atom × String × List Atom) := #[]
  let mut frames : List (Atom × Atom) := []
  for (point,leg) in (assumptions ++ [target]).zip paths do
    let (s,frame,claim) ← match ← fields "at" point with
      | [s,call] => pure (s,Atom.expression [.symbol "context"],call)
      | [s,a,call] => pure (s,a,call)
      | _ => throw "malformed sequent point"
    if let some prev := frames.lookup s then
      unless prev == frame do throw "two substitutions at one origin"
    frames := (s,frame) :: frames
    let (scope,body) ← applyFrame P (← visit plan s leg) claim frame
    let .expression (.symbol name :: args) := body | throw "invalid judgment"
    points := points.push (scope,name,args)
  let some (ctx,name,args) := points.back? | throw "missing conclusion"
  unless points.all (·.1 == ctx) do throw "images use different contexts"
  let extra : ReceiptGraph.Supplied := points.pop.toList.map Prod.snd
  let mut caller ← telescope P ctx
  for (label,xs) in extra do
    caller ← ReceiptGraph.extendWith P [] extra caller
      (.expression [.symbol "given",.expression (.symbol label :: xs)])
  let goal ← ReceiptGraph.readGoal P caller (← ReceiptGraph.ordinal P name) args
  let (actual,p) ← ReceiptGraph.graph P [] (← SharedReceipt.unpack proof) none
    (caller.shape.filterMap id) extra
  unless actual.scope.shape.filterMap id == caller.shape.filterMap id do
    throw "the sequent is open over a different set of names"
  return verified P (← ContextualMovement.check P goal.claim (← ContextualMovement.displayAs P goal.claim p))

def piece (q receipt : Atom) : Decode (MovementParameters.OpenProof P) := do
  let [probe,evidence] ← fields "at-probe" receipt | throw "expected a visit and proof"
  match q with
  | .expression [.symbol "between",l,r] => movement plan P l r probe evidence
  | .expression [.symbol "judgment-at",a] => judgment plan P a probe evidence
  | .expression [.symbol "sequent-at",hs,t] => sequent plan P hs t probe evidence
  | _ => throw "expected a positive path, judgment or sequent"

structure Batch (r : ModuleGrammar.Reader) (lookup : String → Option Document) where
  target : Vertex
  stage : Submission
  selected : submit r lookup target.site = .ok stage
  answers : List (MovementParameters.OpenProof stage.program)

def read (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (q : Inquiry) (receipt : Atom) : Decode (Batch r lookup) := do
  let [plan] ← fields "fixed" q.listing | throw "expected a fixed presentation"
  let [probe,asked,instanceAt,answers] ← fields "found" receipt | throw "expected a found answer"
  let [round,budget] ← fields "probe-at" probe | throw "missing probe"
  let [rank,offset,stages] ← fields "instance" instanceAt | throw "missing family instance"
  let _ ← MovementReceipt.natural budget
  unless (← MovementReceipt.natural round) == (← MovementReceipt.natural rank) +
      (← MovementReceipt.natural offset) && (← MovementReceipt.natural rank) == 0 do
    throw "the fixed diagram has a different position"
  unless asked == q.question && plan == stages do throw "different family or question"
  let ⟨_,parsed⟩ ← diagram r lookup plan
  let v := parsed.square.vertices.entries[parsed.square.tip]
  match h : submit r lookup v.site with
  | .error msg => throw msg
  | .ok stage =>
    let check := piece parsed stage.program
    let items ← match q.question with
      | .expression (.symbol "together" :: xs) => do
        let ys ← fields "together" answers
        unless !xs.isEmpty && xs.length == ys.length do throw "missing or surplus family answer"
        (xs.zip ys).mapM fun (a,b) => check a b
      | _ => pure [← check q.question answers]
    return ⟨v,stage,h,items⟩

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem executes {r : ModuleGrammar.Reader} {lookup : String → Option Document}
    (b : Batch r lookup) :
    load r lookup b.target.site = .ok b.stage.stage ∧ b.stage.Witnessed ∧
    ∀ result ∈ b.answers,
      (∃ i, b.stage.program.code.issue (result.hypotheses,result.claim) i = some result.lines) ∧
      RuleExecution.proves b.stage.program.system X a prior result.hypotheses result.claim ∧
      b.stage.program.consequence (· ∈ result.hypotheses) result.claim.val := by
  refine ⟨?_,b.stage.witnessed,fun answer _ => MovementParameters.under_executes _ X a prior answer⟩
  rw [← submit_agrees,b.selected]
  rfl

#print axioms executes

end Receiving
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
