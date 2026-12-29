module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortJobs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# Replaying the three selected query interfaces

The first and second stages are checked independently and as a
composite. Every occurrence has a separate equality derivation. The
Box proof at the nested argument has to cross two abstraction nodes.
A wrong binder path or a missing copy cannot be repaired by an
equality of endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Converting (Ledger Proof)
open Native.Copying.Fields (receive submit)

structure Choices (s t u : Declaration) where
  grant : (sites s).Site
  issued : (sites t).Site
  publish : (sites u).Site

def choose (s t u : Declaration) : Option (Choices s t u) := do
  return ⟨← position s 1,← position t 1,← position u 2⟩

variable {s t u : Declaration}

def first (p : Choices s t u) (n : Bool) :=
  receive (input (under n b)) (sites s) (middle (under n d)) (sites t)
    many (fun _ => p.issued) (original p.grant (under n a) (under n b)) question
    (oldProof n) (newProof n) 0

def second (p : Choices s t u) (n : Bool) :=
  (first p n).bind fun mid =>
    receive (middle (under n d)) (sites t) (finalProvider (under n d)) (sites u)
      dropFields (fun _ => p.publish) mid question (newProof n) (finalProof n) 0

def direct (p : Choices s t u) (n : Bool) :=
  receive (input (under n b)) (sites s) (finalProvider (under n d)) (sites u)
    (many.comp dropFields) (fun _ => p.publish) (original p.grant (under n a) (under n b))
    question (oldProof n) (finalProof n) 0

def literal (p : Choices s t u) :=
  receive (input a) (sites s) (middle c) (sites t)
    many (fun _ => p.issued) (original p.grant a a) question [] [] 0

def unrepaired (p : Choices s t u) :=
  Native.Copying.Fields.submit (input b) (sites s) (middle d) (sites t)
    many (fun _ => p.issued) (original p.grant a b) question (oldProof false) (newProof false) 0

def tryWith (p : Choices s t u) (reply : Pattern) (proofs : Ledger) :=
  receive (input b) (sites s) (middle reply) (sites t)
    many (fun _ => p.issued) (original p.grant a b) question (oldProof false) proofs 0

def skipRight : Ledger := [(1,edge [0] d c),(2,edge [0,0,1] d c),(3,edge [] d c)]
def wrongScope : Ledger := [(1,pairProof false),(2,edge [0,1] d c),(3,edge [] d c)]

def exactFields (p : Choices s t u) (n : Bool) :=
  match first p n with
  | none => false
  | some step =>
    match Native.Copying.Fields.Action.queries step.proof with
    | [q] => decide (q.use = RelationReads.Use.mk "got" (outputs (under n c)) (outputs (under n d)) ∧
        q.shown = outputs (under n c) ∧ q.filled = outputs (under n c) ∧
        q.extra = [("x",under n c)])
    | _ => false

def readings (p : Choices s t u) :=
  [(first p false).isSome,(first p true).isSome,(second p false).isSome,(second p true).isSome,
    (direct p false).isSome,(direct p true).isSome,(literal p).isSome,unrepaired p,
    (tryWith p d skipRight).isSome,(tryWith p d wrongScope).isSome,(tryWith p c (newProof false)).isSome,
    exactFields p false,exactFields p true,decide (index (sites s) p.grant = 1),
    decide (index (sites t) p.issued = 1),decide (index (sites u) p.publish = 2)]

def inspect := do
  let l ← picked "Caller"
  let k ← picked "Receiver"
  let j ← picked "Published"
  return (choose l k j).map readings

def verdicts := [true,true,true,true,true,true,true,false,false,false,false,true,true,true,true,true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem tested : inspect = some (some verdicts) := by
  kernel_reflexivity

#print axioms tested

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
