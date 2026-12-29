module

public import Mettapedia.Validation.GSLT.JudgmentAnswers
public import Mettapedia.Validation.GSLT.MovementParameters
public import Mettapedia.GSLT.Compilation.Correctness.FieldRefutation

/-!
# Negative observations of a finite frontier

A failed proof search alone gives no frontier. Require two complete
enumerations, one over all target sorts and one for the requested
sort. Check the observed edges and their proofs against the installed
rules. The exclusion theorem concerns these reported observations.
Completeness of the native enumerator is a separate question.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReceiptFrontier

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open MovementParameters (Key Parameters OpenProof)
open MovementReceipt (natural)

def frontier (kind : String) (rows : List Atom) : Decode (List Atom) := do
  let some (.expression [.symbol op,.symbol "complete",.expression [.symbol "work",used]]) := rows.getLast?
    | throw "no complete enumeration"
  unless kind == op do throw "unexpected enumeration"
  let _ ← natural used
  return rows.dropLast

def premise : Atom → Option Atom × Atom
  | .expression [.symbol "under",hs,goal] => (some hs,goal)
  | other => (none,other)

def givenAt (hs : Option Atom) (goal : Atom) :=
  match hs with
  | none => goal
  | some h => Atom.expression [.symbol "under",h,goal]

structure Edge where
  sorts : Atom
  source : Atom
  target : Atom
  proof : Atom

def edge : Atom → Decode Edge
  | .expression [.symbol "edge",.expression [.symbol "prove",s,u,.symbol "~>",v,p]] =>
    return ⟨s,u,v,p⟩
  | _ => throw "malformed outgoing edge"

variable (P : Program)

structure Evidence (n : Nat) where
  result : Motion.Endpoint n
  issued : OpenProof P

def endpoints (keys : List Key) (env : Parameters) (ss x y : Atom) :
    Decode (Motion.Endpoint env.size × Motion.Endpoint env.size) := do
  let enter := MovementParameters.opened P.root keys 0
  let a ← enter ss
  let b ← enter x
  let c ← enter y
  let (s,t) ← MovementReceipt.endsAt P.root env.size env.names a b c
  let (_,u) ← MovementReceipt.endpoint P.root env.context env.names s b
  let (_,v) ← MovementReceipt.endpoint P.root env.context env.names t c
  return (u,v)

def checkEdge (keys : List Key) (env : Parameters) (start : Motion.Endpoint env.size)
    (tables : List Atom) (hs : Option Atom) (e : Edge) : Decode (Evidence P env.size) := do
  let (x,y) ← endpoints P keys env e.sorts e.source e.target
  unless start = x do throw "edge from a different subject"
  let request := givenAt hs (.expression [.symbol "prove",e.sorts,e.source,.symbol "~>",e.target])
  return ⟨y,← ReceiptGraph.checkMovement P tables request e.proof⟩

structure Exclusion where
  size : Nat
  context : Context size
  wanted : Motion.Endpoint size
  mismatch : Option (List Nat)
  refutes : ∀ path, mismatch = some path →
    ¬ DependentFormation.Answers (program P.root.entry) (Check.field context wanted.value wanted.type).answer
  rows : List (Evidence P size)
  absent : wanted ∉ rows.map Evidence.result

def check (tables : List Atom) (request : Atom) (outgoing successors : List Atom) :
    Decode (Exclusion P) := do
  let (hs,body) := premise request
  let .expression [.symbol "prove",sorts,x,.symbol "~>",y] := body
    | throw "a one-step frontier can only exclude a single step"
  let pre := if hs.isSome then "conditional-" else ""
  let all ← frontier (pre ++ "outgoing") outgoing
  let restricted ← frontier (pre ++ "successors") successors
  let es ← all.mapM edge
  let keys := MovementParameters.freshNames P.root
    (.expression (request :: (tables ++ es.map Edge.target)))
  let env ← MovementParameters.parameters P keys
  let enter := MovementParameters.opened P.root keys 0
  let l ← enter x
  let r ← enter y
  let (a,b) ← MovementReceipt.endsAt P.root env.size env.names (← enter sorts) l r
  let (_,start) ← MovementReceipt.endpoint P.root env.context env.names a l
  let (_,value) ← MovementReceipt.value P.root env.size env.names r
  let wanted : Motion.Endpoint env.size := ⟨b,value⟩
  let problem := Check.field env.context value b
  let bad := conflict P.root.entry (Motion.allowance P.root.entry) problem
  if bad.isNone then
    let _ ← MovementReceipt.endpoint P.root env.context env.names b r
  let rows ← es.mapM (checkEdge P keys env start tables hs)
  let projected : List (Motion.Endpoint env.size × Atom) := (es.zip rows).filterMap fun (e,r) =>
    if r.result.type = wanted.type then
      some (r.result,e.proof)
    else none
  -- Outgoing edges use de Bruijn indices. A successor can retain the
  -- author's binder names. Read both in the same telescope before
  -- comparing the lists, including their proof occurrences.
  let seen : List (Motion.Endpoint env.size × Atom) ← restricted.mapM fun v => do
    let .expression [.symbol "successor",value,proof] := v | throw "malformed successor"
    let r ← checkEdge P keys env start tables hs ⟨sorts,x,value,proof⟩
    return (r.result,proof)
  unless projected.Perm seen do throw "the two complete listings disagree"
  if h : wanted ∉ rows.map Evidence.result then
    return ⟨env.size,env.context,wanted,bad,fun _ e =>
      Conflict.refutes P.root.entry (conflict_sound P.root.entry e).1,rows,h⟩
  else throw "an excluded answer occurs in the complete listing"

universe u
variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem excludes (f : Exclusion P) :
    ∀ e ∈ f.rows, e.result ≠ f.wanted ∧
      RuleExecution.proves P.system X a prior e.issued.hypotheses e.issued.claim := by
  intro e mem
  exact ⟨fun eq => f.absent (List.mem_map.mpr ⟨e,mem,eq⟩),
    (MovementParameters.under_executes P X a prior e.issued).2.1⟩

#print axioms excludes

end Mettapedia.Validation.GSLT.ReceiptFrontier
