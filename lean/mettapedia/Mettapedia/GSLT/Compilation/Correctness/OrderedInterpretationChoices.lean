module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedSelection
public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptComposite

/-!
# Two different interpretations of the same installed source firing

Front can use either occurrence of Use twice if Back consumes the
other one. Both interpretations retain all declarations and replay
the identical typed target trees. Their ordered source positions
remain different, even before changing any equality certificate.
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

open Native.Copying.Converting (Packet Submission inside origins record)
abbrev Arrow := Native.Copying.Converting.Entry (sites old.entry).Site (sites new.entry).Site

def exchange (e : Arrow) : Arrow :=
  let choice := fun (i n : Nat) => if i = 1 then e.phase.copies i (1 - n) else e.phase.copies i n
  {e with phase := {e.phase with copies := choice}}

def flipped : Native.Copying.Converting.Path (sites old.entry).Site (sites new.entry).Site :=
  {path with entries := path.entries.map exchange}

theorem same_request (e : Arrow) (part : e ∈ path.entries) :
    (exchange e).request before original question = e.request before original question := by
  simp only [path,route,List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl | rfl <;>
    simp only [Native.Copying.Converting.Entry.request,original,request,child,
      exchange,Phase.receipt,Phase.records,ordinal.1,ordinal.2.1] <;> rfl

theorem identical_calls :
    flipped.erase.steps (original.call before) = path.erase.steps (original.call before) := by
  rw [call]
  rfl

theorem identical_inside :
    inside before flipped.erase original.proof = inside before path.erase original.proof := by
  simp only [original,request,child,inside,Native.Copying.Converting.sequence,ordinal.1,ordinal.2.1]
  rfl

theorem admitted_flip :
    Accepted client (sites old.entry) server (sites new.entry) (equivalentSetoid client old.definition)
      (equivalentSetoid server new.definition) original question flipped := by
  obtain ⟨prior,wired,left,right,joined,localChecks,each⟩ := accepted
  refine ⟨prior,wired,left,right,?_,?_,?_⟩
  · rw [show flipped.erase.steps (original.call (index (sites old.entry))) = _
      from identical_calls]
    exact joined
  · rw [show inside (index (sites old.entry)) flipped.erase original.proof = _
      from identical_inside]
    exact localChecks
  · intro e mem
    obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
    obtain ⟨visible,typed⟩ := each d part
    have same := same_request d part
    unfold before at same
    rw [Native.Copying.Converting.Consistent,same]
    refine ⟨?_,typed⟩
    rw [Native.Copying.Converting.Consistent] at visible
    rw [visible]
    have w : original.proof.witness (index (sites old.entry)) = requested.proof :=
      congrArg Call.proof (call b)
    rw [w]
    simp only [path,route,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl <;> rfl

def sourceOrdinals (p : report) :=
  p.records.map fun r => r.origins.map Prod.snd

theorem selected_origins (proofs : Submission) :
    sourceOrdinals (Native.Copying.Converting.issue before original path proofs) =
      [[[0,0],[0],[0]],[[1],[0]]] ∧
    sourceOrdinals (Native.Copying.Converting.issue before original flipped proofs) =
      [[[1,1],[0],[0]],[[0],[0]]] := by
  simp only [sourceOrdinals,Native.Copying.Converting.issue,flipped,path,route,List.map_cons,List.map_nil,
    Native.Copying.Converting.record,exchange,original,request,child,origins,
    Native.Copying.Converting.branches,ordinal.1,ordinal.2.1]
  exact ⟨rfl,rfl⟩

theorem distinguished (proofs other : Submission) :
    Native.Copying.Converting.issue before original path proofs ≠
      Native.Copying.Converting.issue before original flipped other := by
  intro eq
  have roles := congrArg sourceOrdinals eq
  rw [(selected_origins proofs).1,(selected_origins other).2] at roles
  contradiction

theorem equal_typed_trees (proofs other : Submission) :
    (Native.Copying.Converting.issue before original path proofs).records.map (·.proof) =
      (Native.Copying.Converting.issue before original flipped other).records.map (·.proof) := by
  simp only [Native.Copying.Converting.issue,flipped,List.map_map]
  apply List.map_congr_left
  intro e mem
  exact congrArg Native.Copying.Converting.Request.proof (same_request e mem).symm

theorem different_actions : path ≠ flipped := by
  intro same
  exact distinguished selectedProof selectedProof (congrArg
    (fun p => Native.Copying.Converting.issue before original p selectedProof) same)

#print axioms admitted_flip
#print axioms selected_origins
#print axioms distinguished
#print axioms equal_typed_trees
#print axioms different_actions

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
