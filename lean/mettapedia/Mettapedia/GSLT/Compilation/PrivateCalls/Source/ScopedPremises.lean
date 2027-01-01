module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules
public import Mettapedia.GSLT.Compilation.EvaluationScopedPremiseDescent

/-! # Scoped step premises in authored rules

Each call uses the declared binder context and the captures available at
that point. The reply adds bindings for the following premise and carries
its witness under the same scope. The finite root scanner can also check
strict descent when it needs a bound from the size of the subject.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedPremises

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ScopedRootRules (Capture Operand InputPlan compileInput lower captureIndex captureTerm form render
  abstraction readConstructor assemble carrierChecks)
open EvaluationScopedPremiseDescent (descendants tree)

/-- The reply of a step premise has at most one match with its target
pattern. Tree targets may contain bindings and repeated captures. -/
def stepTree (premise : Premise) : Bool :=
  (stepEndpoints premise).any fun (_, output) => tree output

structure StepCall where
  context : List TypeExpr
  sort : TypeExpr
  input : Operand
  output : Operand

structure MemberCall where
  kind : CollType
  collection : Operand
  member : Operand

structure RelationRead where
  name : String
  arguments : List Operand

inductive Call where
  | step (next : StepCall)
  | member (next : MemberCall)
  | relation (next : RelationRead)

def relationSignature (relations : List LogicRelationDecl) (name : String) : Option LogicRelationDecl :=
  if name == "eq" || name == "collection-member" then none
  else
    match relations.filter (·.name == name) with
    | [declaration] => some declaration
    | _ => none

/-- A relation supplied as a finite interpretation is read from the
current space. Its signature fixes the sort of every query position. -/
def supported (premise : Premise) (relations : List LogicRelationDecl := []) : Bool :=
  match premise with
  | .relationQuery name arguments =>
    (name == "collection-member" && arguments.length == 2) ||
      (relationSignature relations name).any (·.argTypes.length == arguments.length)
  | _ => stepTree premise

structure Plan (language : LanguageDef.Source) (source : RewriteRule) (relations : List LogicRelationDecl := []) where
  origin : InputPlan language source
  calls : List Call
  callCount : calls.length = source.premises.length
  supportedCalls : source.premises.all (fun p => supported p relations) = true
  result : Operand

private def scopeOf (language : LanguageDef.Source) (captures : List Capture) (premise : Premise) :
    Except String (List TypeExpr × TypeExpr × Pattern × Pattern) := do
  match premise with
  | .congruence (.fvar name) target =>
    let some index := captureIndex captures name | throw s!"{name}: step input is unavailable"
    let some capture := captures[index]? | throw "invalid premise capture"
    return (capture.context,capture.sort,.fvar name,target)
  | .congruence (.apply head fields) target =>
    let (_,decl) ← readConstructor language head
    return ([],.base decl.category,.apply head fields,target)
  | .scopedStep step => return (step.binders,step.resultType,step.source,step.target)
  | _ => throw "expected a step premise on a captured part"

private def relationArguments (language : LanguageDef.Source) (captures : List Capture) :
    List TypeExpr → List Pattern → Except String (List Operand × List Capture)
  | [], [] => pure ([],captures)
  | sort :: sorts, pattern :: patterns => do
    let first ← lower language .left .empty [] sort captures pattern
    let (others, found) ← relationArguments language first.captures sorts patterns
    return (first.term :: others, found)
  | _, _ => throw "relation query arity disagrees with its declaration"

private def compileCall (language : LanguageDef.Source) (bindingSites : Pattern) (sites : List (Nat × Pattern))
    (requireDescent : Bool) (relations : List LogicRelationDecl)
    (captures : List Capture) (premise : Premise) : Except String (Call × List Capture) := do
  if let .relationQuery "collection-member" [.fvar name,pattern] := premise then
    let some index := captureIndex captures name | throw "membership needs a bound collection"
    let some capture := captures[index]? | throw "invalid collection capture"
    let .collection kind element := capture.sort | throw "membership needs a declared collection sort"
    unless kind == .hashSet || kind == .vec do throw "membership needs its declared carrier"
    let collection ← lower language .right .empty [] capture.sort captures (.fvar name)
    let member ← lower language .left .empty [] element captures pattern
    return (.member ⟨kind,collection.term,member.term⟩,member.captures)
  if let .relationQuery name arguments := premise then
    if name == "eq" then throw "an equation premise needs the theory's equality"
    if name == "collection-member" then throw "membership needs a bound collection and a member pattern"
    let some declaration := relationSignature relations name
      | throw s!"no interpretation is supplied for relation {name}"
    let (operands, found) ← relationArguments language captures declaration.argTypes arguments
    return (.relation ⟨name, operands⟩, found)
  let (context,sort,input,output) ← scopeOf language captures premise
  let depth := stepDepth bindingSites premise
  unless context.length == depth do
    throw "step input must be read at its declared scope"
  if requireDescent then
    unless sites.contains (depth,input.eraseBinderMetadata) do
      throw "step input must be a strict part of the matched term"
  let request ← lower language .right .empty context sort captures input
  let response ← lower language .left .empty context sort captures output
  return (.step ⟨context,sort,request.term,response.term⟩,response.captures)

private def compileCalls (language : LanguageDef.Source) (bindingSites : Pattern) (sites : List (Nat × Pattern))
    (requireDescent : Bool) (relations : List LogicRelationDecl)
    (captures : List Capture) : (premises : List Premise) →
    Except String ({calls : List Call // calls.length = premises.length} × List Capture)
  | [] => .ok (⟨[],rfl⟩,captures)
  | premise :: rest => do
    let (first,next) ← compileCall language bindingSites sites requireDescent relations captures premise
    let (later,bindings) ← compileCalls language bindingSites sites requireDescent relations next rest
    return (⟨first :: later.val, by simp [later.property]⟩,bindings)

@[no_expose] def compile (language : LanguageDef.Source) (source : RewriteRule) (requireDescent : Bool := true)
    (relations : List LogicRelationDecl := []) : Except String (Plan language source relations) := do
  let origin ← compileInput language source
  let (calls,bindings) ← (compileCalls language (captureSites source) (descendants 0 source.left.eraseBinderMetadata)
    requireDescent relations origin.captures source.premises).mapError fun reason => s!"{source.name}: {reason}"
  let claims := bindings.map fun capture => (capture.name,capture.sort)
  unless source.typeContext.all (fun declared => claims.contains declared) do
    throw s!"{source.name}: captures disagree with declared source types"
  let output ← ScopedRootRules.conclusion language source origin.sort bindings
  if ready : source.premises.all (fun p => supported p relations) = true then
    return ⟨origin,calls.val,calls.property,ready,output.term⟩
  else throw s!"{source.name}: a scoped step expects a constructor and binder pattern in its reply"

private def proofName (index : Nat) : String := s!"$r{index}"

private def closeContext (context : List TypeExpr) (body : String) : String :=
  (List.range context.length).foldr abstraction body

private def proofOperand (call : StepCall) (index : Nat) : String :=
  closeContext call.context (form (proofName index) ((List.range call.context.length).map ScopedRootRules.localName))

/-- Each child proof is explicitly marked among the receipt's ordered
ports. Its payload is reclosed over the premise's local names. -/
private def wrappedProof (call : Call) (index : Nat) : String :=
  match call with
  | .step step => form "PcPremise" [proofOperand step index]
  | .member read => form "PcRelation" [render .right 0 read.collection,render .right 0 read.member]
  | .relation read => form "PcRelation" (read.arguments.map (render .right 0))

def relationAtom (name : String) (fields : List String) : String :=
  form ("PcRelation" ++ ScopedRootRules.externalName name) fields

private def StepCall.paper (call : StepCall) (index : Nat) : String :=
  let depth := call.context.length
  let names := fun i => if i < depth then s!"$local{index}_{i}" else ScopedRootRules.localName i
  let opens := (List.range depth).map names
  let output := ScopedRootRules.renderWith .left names depth call.output
  let text := form "guest-step" [ScopedRootRules.renderWith .right names depth call.input,output,
    form (proofName index) opens]
  opens.foldr (fun fresh body => form "fresh" [fresh,body]) text

private def Call.paper (call : Call) (index : Nat) : String :=
  match call with
  | .step next => next.paper index
  | .member clause => form "read" [render .left 0 clause.member,":in",render .right 0 clause.collection,
      ":carrier",if clause.kind == .hashSet then "set" else "PcVector"]
  | .relation clause => form "read" [relationAtom clause.name (clause.arguments.map (render .left 0))]

def Plan.width {l : LanguageDef.Source} {r : RewriteRule} {relations : List LogicRelationDecl}
    (plan : Plan l r relations) : Nat :=
  plan.origin.captures.length + plan.calls.length

@[no_expose] def Plan.paper {l : LanguageDef.Source} {r : RewriteRule} {relations : List LogicRelationDecl}
    (plan : Plan l r relations) (ordinal : Nat)
    (label judgment : String) (selectors : List String := []) : String :=
  let captures := plan.origin.captures.zipIdx.map fun (capture,index) => render .right 0 (captureTerm capture index)
  let evidence := form (guestProofTag ordinal) (captures ++ plan.calls.zipIdx.map fun (call,index) => wrappedProof call index)
  let result := assemble [] plan.result
  form "infer" ([label] ++ carrierChecks plan.origin.captures ++
    plan.calls.zipIdx.map (fun (call,index) => call.paper index) ++ result.goals ++ ["---",
    form judgment (selectors ++ [render .left 0 plan.origin.term,result.value,evidence])])

private def packedCalls (terms : List String) : String :=
  match terms with
  | [] => "PcEnd"
  | [last] => last
  | first :: rest => form "PcJoinCons" [first,packedCalls rest]

/-- Project the same clause into a matched plan and a check of one
ordered reply tuple. All requests read the initial match. Each reply
pattern can add captures used by subsequent patterns and the result. -/
@[no_expose] def Plan.joinPaper {l : LanguageDef.Source} {r : RewriteRule} {relations : List LogicRelationDecl}
    (plan : Plan l r relations)
    (ordinal : Nat) (single : Bool) : List String := Id.run do
  let calls := plan.calls.filterMap fun call => match call with | .step step => some step | _ => none
  if calls.length != plan.calls.length then return []
  let captures := plan.origin.captures.zipIdx.map fun (capture,index) => render .left 0 (captureTerm capture index)
  let proof := form (guestProofTag ordinal) (captures ++ plan.calls.zipIdx.map fun (call,index) => wrappedProof call index)
  let result := render .right 0 plan.result
  let matched := render .left 0 plan.origin.term
  let offer := fun requests task =>
    let response := form "PcJoinPlan" [guestProofTag ordinal,requests,task]
    let conclusion := if single then form "guest-roster" [matched,response]
      else form "guest-plan" [guestProofTag ordinal,matched,response]
    form "infer" [s!"join-plan-{ordinal}","---",conclusion]
  if calls.isEmpty then return [offer "PcEnd" (form "PcJoinDone" [result,proof])]
  else
    let child := fun (call : StepCall) =>
      let input := render .right call.context.length call.input
      match call.context.length with
      | 0 => input
      | 1 => form "PcCallScope" [closeContext call.context input]
      | arity => form "PcCallScope" [toString arity,closeContext call.context input]
    let tuple := packedCalls (calls.zipIdx.map fun (call,index) =>
      form "PcJoinReply" [closeContext call.context (render .left call.context.length call.output),proofOperand call index])
    let frame := form s!"PcJoinFrame{ordinal}" captures
    return [offer (packedCalls (calls.map child)) frame,
      form "infer" [s!"join-fill-{ordinal}","---",form "guest-fill" [frame,tuple,result,proof]]]

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedPremises
