module

public import Mettapedia.Validation.GSLT.MovementReceiptReplay

/-!
# Judgment derivations with computed parents

Read an ordered derivation together with its evidence references. A
computed node must repeat its exact operands and witness in the evidence
table. A closed nullary inference uses its declared predicate position
and its original inference ordinal. Each parent must already have been
checked in this graph. Repeated references insert repeated calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementReceipt

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open LbnfDecode (Decode)
open Motion (Theory Query Record Ticket)

variable (T : Motion.Theory)

abbrev Result := (q : Query T) × Checked T q

def judgment (name : String) : Decode (Query T) := do
  let some q := readCall T.entry T.judgments (n := 0) (fun _ => none) ⟨name,[]⟩
    | throw s!"unknown closed judgment {name}"
  return ⟨0,.nil,[],.judgment q⟩

def inferences : List T.Index :=
  (List.finRange T.source.sites.length).filter fun i =>
    match (T.original i).statement with
    | .inference _ => true
    | .movement _ => false

def inferenceAt (label : String) (predicate ordinal : Nat) (children : List (Block T)) :
    Decode (Block T) := do
  let some i := (inferences T)[ordinal]? | throw "no such inference ordinal"
  let .inference r := (T.original i).statement | throw "movement in inference position"
  unless r.name == label do throw "the evidence label differs from the inference"
  let some j := T.judgments[predicate]? | throw "no such judgment position"
  unless j.header.name == r.conclusion.head do throw "the inference concludes a different judgment"
  let some ticket := Motion.issue T (Motion.allowance T.entry) i .nil [] []
    | throw "unsupported or ill-typed inference arguments"
  cite T (← judgment T j.header.name) ticket children

def prior (rows : List (Block T)) : Nat → Decode (Block T)
  | 0 => throw "evidence references start at one"
  | i+1 => match rows[i]? with
    | some row => return row
    | none => throw "a parent is missing or refers forward"

def computed (sequent ordinal proof : Atom) : Decode (Block T) := do
  let .expression [.symbol "sequent",slot,.expression (.symbol "arguments" :: fields),
      .symbol "arguments",.expression [.symbol "context"]] := sequent
    | throw "unexpected computed sequent or scope"
  unless (← natural slot) = T.judgments.length ∧ (← natural ordinal) = (inferences T).length do
    throw "the computed slot is not the selected one"
  let .expression [.symbol "prove",sorts,x,op,y,_] := proof | throw "missing computation"
  unless fields = [sorts,x,op,y] do throw "the computation changed its sequent"
  movement T proof

def node (rows : List (Block T)) (entry evidence : Atom) : Decode (Block T × List Nat) := do
  let .expression (.symbol "evidence" :: key :: .symbol label ::
      .expression (.symbol "parents" :: refs) :: more) := evidence | throw "malformed evidence row"
  unless (← natural key) = rows.length + 1 do throw "wrong evidence position"
  let indices ← refs.mapM natural
  let parents ← indices.mapM (prior T rows)
  match entry with
  | .expression [.symbol "computed",sequent,index,proof] =>
    unless label == "prove" && refs.isEmpty && more == [.expression [.symbol "proof",proof]] do
      throw "the computed evidence and derivation differ"
    return (← computed T sequent index proof,indices)
  | .expression [.symbol "inference",
      .expression [.symbol "sequent",slot,.symbol "arguments",.symbol "arguments",
        .expression [.symbol "context"]],index,.expression [.symbol "fresh",a,b],
      .expression (.symbol "parents" :: links),.expression [.symbol "reads"],
      .expression [.symbol "members"]] =>
    unless (← natural a) = 0 ∧ (← natural b) = 0 do throw "a local name escaped its scope"
    unless links == refs && more.isEmpty do throw "inconsistent inference parents"
    return (← inferenceAt T label (← natural slot) (← natural index) parents,indices)
  | _ => throw "unsupported judgment node or scope"

def graph (nodes evidence : List Atom) : Decode (Block T) := do
  unless nodes.length = evidence.length do throw "missing evidence or unclaimed node"
  let mut rows := []
  let mut used := []
  for (n,item) in nodes.zip evidence do
    let (row,refs) ← node T rows n item
    rows := rows ++ [row]
    used := refs ++ used
  let some result := rows.getLast? | throw "empty derivation"
  unless (List.range (rows.length-1)).all (fun i => used.contains (i+1)) do
    throw "unreachable evidence row"
  return result

/-- A refusal reports the observed answer status. Only a returned
positive judgment can yield a dependent derivation. -/
def answer (name : String) (q : Query T) (trace : List Atom) : Decode (Option (Checked T q)) := do
  if trace = [.expression [.symbol "queried",.symbol name,.symbol "refused"]] then return none
  let .expression [.symbol "answer",.symbol answer,.symbol "arguments",
      .expression [.symbol "evidence",id]] ::
    .expression (.symbol "derivation" :: nodes) :: rest := trace
    | throw "expected a single answered derivation"
  unless answer == name && (← natural id) == nodes.length do throw "wrong answer reference"
  unless rest.getLast? = some (.expression [.symbol "queried",.symbol name,.symbol "answered"]) do
    throw "wrong judgment status"
  return some (← verify T q (← graph T nodes rest.dropLast))

def derive (name : String) (trace : List Atom) : Decode (Option (Result T)) := do
  let q ← judgment T name
  let checked ← answer T name q trace
  return checked.map fun reply => ⟨q,reply⟩

theorem derive_sound {name : String} {trace : List Atom} {r : Result T}
    (seen : derive T name trace = .ok (some r)) :
    judgment T name = .ok r.1 ∧ T.Formed ∧ Motion.TypedDerives T r.1 := by
  unfold derive at seen
  obtain ⟨q,read,next⟩ := SortReadback.bind_ok seen
  obtain ⟨out,_,result⟩ := SortReadback.bind_ok next
  cases out with
  | none => cases result
  | some claim =>
    cases result
    exact ⟨read,claim.sound⟩

/-- The direct proof output omits its request. Recover the operands
from the actual submitted goal and check the returned rewrite against it. -/
def direct (request : Atom) (trace : List Atom) : Decode (Result T) := do
  let .expression [.symbol "prove",sorts,x,op,y] := request | throw "malformed proof request"
  let [witness,.expression [.symbol "proof",.symbol "proved",.expression [.symbol "work",work]]] :=
      trace | throw "expected one proved movement"
  let _ ← natural work
  let p ← movement T (.expression [.symbol "prove",sorts,x,op,y,witness])
  return ⟨p.1,← verify T p.1 p⟩

private theorem same_record {q : Query T} {p : Block T} {r : Checked T q}
    (ok : verify T q p = .ok r) : r.record = p.2 := by
  unfold verify at ok
  repeat' first | contradiction | split at ok
  cases ok
  rfl

theorem direct_sound {sorts x op y witness work : Atom} {r : Result T}
    (seen : direct T (.expression [.symbol "prove",sorts,x,op,y])
      [witness,.expression [.symbol "proof",.symbol "proved",
      .expression [.symbol "work",work]]] = .ok r) :
    movement T (.expression [.symbol "prove",sorts,x,op,y,witness]) = .ok (r.1,r.2.record) ∧
      T.Formed ∧ Motion.TypedDerives T r.1 := by
  unfold direct at seen
  obtain ⟨_,_,next⟩ := SortReadback.bind_ok seen
  obtain ⟨p,read,last⟩ := SortReadback.bind_ok next
  obtain ⟨v,checked,result⟩ := SortReadback.bind_ok last
  cases result
  exact ⟨by rw [show v.record = _ from same_record T checked]; exact read,v.sound⟩

#print axioms derive_sound
#print axioms direct_sound

end Mettapedia.Validation.GSLT.MovementReceipt
