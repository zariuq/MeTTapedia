module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceQueries
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceImages

/-!
# Competing proofs in the attestation example

A duplicated fact can be chosen independently at both premises. A
local hypothesis can be cited at either of two positions under the
fresh binder. These choices survive receipt inspection even though
the native call asks for just one tuple.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages.Derived.Ordered
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Blocks)

def a := constant "A"
def c := constant "C"
def z (x : Pattern) : Values := [("z",0,x)]
def leaf (i : Nat) : Receipt := .rule i [] []
def submit (index : Nat) (x : Pattern) (left localIndex right : Nat) : Receipt :=
  .rule index (z x) [leaf left,.hyp localIndex,leaf right]

def shift : Change where
  image := ⟨.templates [⟨"A",0,c,by decide +kernel⟩] (fun i => i+1),
     fun s => if s = "valid" then "accepted" else s⟩
  inference i := if i = 2 then 3 else i

def selectedTree := submit 2 a 0 0 1
def alternative := submit 2 a 1 1 0

def call : Call :=
  let b := [("x",a)]
  Call.mk 0 (.apply "Ask" [a]) (.rule 0 b [.base b]) (constant "Done")

namespace Phase

def framework (i : Phase) : Family :=
  ⟨i.blocks.flatMap Blocks.declarations,i.blocks.flatMap Blocks.inferences,
    native .empty i.stage.definition []⟩

theorem selected_family (i : Phase) :
    family i.stage.family (native .empty i.stage.definition []) = i.framework := by
  unfold family FormationLaws.declarations ModuleGrammar.Proofs.Assembly.inferences
  rw [blocks_eq]
  rfl

def value : Phase → Pattern
  | .start => a
  | _ => c

def head : Phase → String
  | .start => "valid"
  | _ => "accepted"

def target (i : Phase) : Answer := ⟨i.head,[i.value]⟩

def choices (i : Phase) : Family.Offers := fun _ => [[],z i.value]

def batch (i : Phase) := i.framework.query i.choices 2 i.target

def provider (i : Phase) := i.framework.provider i.batch

def sourceProofs (i : Phase) : List Receipt :=
  let leaves := if i = .grown then [0,1,4] else [0,1]
  let index := if i = .start then 2 else 3
  leaves.flatMap fun left => [0,1].flatMap fun localIndex =>
    leaves.map fun right => submit index i.value left localIndex right

theorem issued_proof (i : Phase) (p : Receipt) :
    p ∈ i.batch ↔ Family.Eligible i.choices 2 p ∧ i.framework.check p = some i.target :=
  i.framework.discover_iff ..

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem all_proofs (i : Phase) : i.batch = i.sourceProofs := by
  cases i <;> kernel_reflexivity

theorem counts : [batch .start, batch .later, batch .grown].map List.length = [8,8,18] := by
  rw [all_proofs,all_proofs,all_proofs]
  kernel_reflexivity

theorem carried : (batch .start).map shift.send = batch .later := by
  rw [all_proofs,all_proofs]
  kernel_reflexivity

end

end Phase

def localVisit (index : Nat) : Visit :=
  let localFact : Answer := ⟨"mark",[.bvar 0]⟩
  Visit.mk (.inl index) 0 1 [localFact,localFact] localFact

def desc (root i j k : Nat) (x : Pattern) (name : String) : Reading :=
  let base : Answer := ⟨"mark",[x]⟩
  let out : Answer := ⟨name,[x]⟩
  Reading.mk out [⟨.inr root,3,0,[],out⟩,⟨.inr i,0,0,[],base⟩,localVisit j,⟨.inr k,0,0,[],base⟩]

theorem inspected :
    (Phase.framework .start).inspect selectedTree = some (desc 2 0 0 1 a "valid") := by
  kernel_reflexivity

theorem moved :
    (Phase.framework .later).inspect (shift.send selectedTree) =
      some (desc 3 0 0 1 c "accepted") := by
  kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
