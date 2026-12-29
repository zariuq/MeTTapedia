module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedRival
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSubmittedConversions
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# The exact conversion instructions of ConvertedJobs

The root comparison at index one uses Join. Each actual selected
reply uses Alias at its own position, including both copies in
Front. A longer derivation is separately valid evidence of the same
join. It is not the selected certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj client server rival law)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Converting (Submission Proof submit certify)

def lowerProof := Proof.raw 0 b a
def replyProof := Proof.raw 0 d c
def middleProof := Proof.raw 1 pending resume
def longer := Proof.trans pending .refl middleProof

def selectedProof : Submission :=
  ⟨[(2,lowerProof),(6,lowerProof)],[(1,middleProof)],[(5,replyProof),(11,replyProof)],
    [(2,replyProof),(6,replyProof),(10,replyProof)]⟩

def alternative := {selectedProof with joins := [(1,longer)]}
def missingJoin := {selectedProof with joins := []}
def misplaced := {selectedProof with joins := [(0,middleProof)]}
def wrongLaw := {selectedProof with joins := [(1,Proof.raw 0 pending resume)]}
def wrongOrientation := {selectedProof with joins := [(1,middleProof.reverse)]}
def repeated := {selectedProof with joins := [(1,middleProof),(1,middleProof)]}
def incomplete := {selectedProof with targets := [(2,replyProof),(10,replyProof)]}

def runWith {s t : Declaration} (u : Choice s t) (data : Submission) :=
  submit client (sites s) server (sites t) (request u b) question (route u 1) data 0

def compare (s t : Declaration) := (choose s t).map fun u =>
  [selectedProof,alternative,missingJoin,misplaced,wrongLaw,wrongOrientation,repeated,incomplete].map
    (runWith u)

def verdicts := [true,true,false,false,false,false,false,false]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem tested_certificates : pair compare = some (some verdicts) := by
  kernel_reflexivity

theorem certificate_checks :
    runWith choices selectedProof ∧ runWith choices alternative ∧
    ¬ runWith choices missingJoin ∧ ¬ runWith choices misplaced ∧
    ¬ runWith choices wrongLaw ∧ ¬ runWith choices wrongOrientation ∧
    ¬ runWith choices repeated ∧ ¬ runWith choices incomplete := by
  have observed := tested_certificates
  have read : choose old.entry new.entry = some choices := (Option.some_get _).symm
  simp only [pair,client_eq,server_eq,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,compare,read,Option.map_some,verdicts,List.map_cons,List.map_nil,
    List.cons.injEq,and_true] at observed
  simp only [Bool.not_eq_true]
  exact observed

#print axioms tested_certificates
#print axioms certificate_checks

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
