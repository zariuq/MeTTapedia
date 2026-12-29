module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortGenerated
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# Repeated guards and quantified query alternatives

The first two calls are literal occurrences in the rule. The next
two occur under separate members of the same vector, both A.
Each source call may cite the literal or the convertible answer.
A conversion in a receiving field is compiled from its selected
occurrence even if its neighbors display equal arguments.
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
open Native.Copying.Fields (receive)

structure Word where
  left : Bool
  right : Bool
  head : Bool
  tail : Bool
  deriving DecidableEq

def abba := Word.mk false true true false
def baba := Word.mk true false true false
def abab := Word.mk false true false true

def Word.bits (w : Word) := [w.left,w.right,w.head,w.tail]

def callers : RelationEnv := ⟨fun name _ => if name = "want" then [[a,blue],[b,blue]] else []⟩
def recipients : RelationEnv :=
  ⟨fun name _ => if name = "got" then [outputs c,outputs d] else []⟩

def row (x : Bool) := if x then b else a
def vector (x : Pattern) := Pattern.collection .vec [x,x] none
def audit (x : Pattern) := Pattern.apply "Audit" [blue,vector x]
def prepared : Bindings := [("xs",vector a),("t",blue)]
def element := bindParameter prepared "x" a

def cited {I : Type} (bs : Bindings) (answer : Bool) : Receipt I :=
  .query ⟨⟨"want",[a,blue],[row answer,blue]⟩,[a,blue],[],[a,blue]⟩ bs

def job {I : Type} (i : I) (w : Word) : Native.Copying.Converting.Request I :=
  ⟨question,audit a,.rule i prepared [cited prepared w.left,cited prepared w.right,
    .each [cited element w.head,cited element w.tail]],finish⟩

def number (ps : List Proof) : Ledger := ps.zipIdx.map Prod.swap

def lower (w : Word) : Ledger :=
  number (w.bits.flatMap fun x => [if x then edge [] b a else Proof.refl,Proof.refl])

def upper (w : Word) : Ledger :=
  number (w.bits.flatMap fun x =>
    if x then (generated false).map Prod.snd else List.replicate 4 Proof.refl)

def issue {s t : Declaration} (i : (sites s).Site) (j : (sites t).Site) (w : Word) :=
  receive callers (sites s) recipients (sites t) many (fun _ => j)
    (job i w) question (lower w) (upper w) 0

def test (s t : Declaration) := do
  let i ← position s 2
  let j ← position t 2
  return [abba,baba,abab].map fun w => (issue (s := s) (t := t) i j w).isSome

def read := do
  let s ← picked "AuditSource"
  let t ← picked "AuditTarget"
  test s t

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem runs : read = some [true,true,true] := by kernel_reflexivity

#print axioms runs

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
