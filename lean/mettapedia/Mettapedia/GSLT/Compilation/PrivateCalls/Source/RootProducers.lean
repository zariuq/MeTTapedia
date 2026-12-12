module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
import all Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls

/-! # Replaying one value producer with its child proofs

A producer records the terms returned at its ordered premise ports.
For pure constructor rules the bindings of the remainder of the body
depend on those terms. Each port still contributes its own choice of a
child receipt.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep GeneralFirstOrderProjection
open EvaluationPremiseMachine (Request Answers Frames replies resume)
open private single_reply mergeReply_exact from Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls (withProof)
open Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls (mergeReply)

structure PremiseMatch where
  input : Pattern
  output : Pattern
  matched : Bindings
  merged : Bindings

/-- Check the returned terms at a producer's ports in order, building
the binding environment from the initial input match and actual replies. -/
def producer : List Request → List Pattern → Bindings → Option (List PremiseMatch × Bindings)
  | [],[],b => some ([],b)
  | q :: qs,value :: values,b => do
    let (matched,merged) ← matchOutput b q value
    let (ports,final) ← producer qs values merged
    let port := ⟨applyBindings b (.fvar q.input),value,matched,merged⟩
    return (port :: ports,final)
  | _,_,_ => none

def portProofs (call : Pattern → Answers) (port : PremiseMatch) : List Witness :=
  ((call port.input).filter (fun answer => answer.2 == port.output)).map fun answer =>
    .premiseStep answer.1 port.output port.matched port.merged

def expand (call : Pattern → Answers) (final : Bindings) : List PremiseMatch → Frames
  | [] => [([],final)]
  | port :: ports => (portProofs call port).flatMap fun proof =>
    (expand call final ports).map fun rest => (proof :: rest.1,rest.2)

def candidate : Witness → Option Pattern
  | .premiseStep _ value _ _ => some value
  | _ => none

def hasReturns : List Witness → List Pattern → Bool
  | [],[] => true
  | proof :: ps,value :: values => candidate proof == some value && hasReturns ps values
  | _,_ => false

private def selected (call : Pattern → Answers) (b : Bindings) (q : Request) (v : Pattern) :
    List (Witness × Bindings) :=
  (replies call b q).filter (fun e => candidate e.1 == some v)

private theorem selected_eq (call : Pattern → Answers) (b : Bindings) (q : Request)
    (ordinary : FirstOrder q.target) (value : Pattern) :
    selected call b q value =
      match matchOutput b q value with
      | none => []
      | some (matched,merged) =>
        (portProofs call ⟨applyBindings b (.fvar q.input),value,matched,merged⟩).map
          (fun proof => (proof,merged)) := by
  have split : replies call b q = (call (applyBindings b (.fvar q.input))).flatMap
      (fun answer => replies (fun _ => [answer]) b q) := by
    simp [replies]
  unfold selected
  rw [split,List.filter_flatMap]
  cases same : matchOutput b q value with
  | none =>
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨proof,out⟩ inside
    by_cases equal : out = value
    · subst out
      rw [←mergeReply_exact ordinary,mergeReply,same]
      rfl
    · rw [single_reply,List.filter_map]
      simp [withProof,candidate,equal]
  | some bindings =>
    obtain ⟨matched,merged⟩ := bindings
    simp only [portProofs,List.map_map]
    conv_rhs => rw [←List.filterMap_eq_map',List.filterMap_filter,List.filterMap_eq_flatMap_toList]
    apply List.flatMap_congr
    rintro ⟨proof,out⟩ seen
    by_cases equal : out = value
    · subst out
      rw [←mergeReply_exact ordinary,mergeReply,same]
      simp [withProof,candidate]
    · rw [single_reply,List.filter_map]
      simp [withProof,candidate,equal]

private theorem resume_filter (call : Pattern → Answers) (b : Bindings) (q : Request) (qs : List Request)
    (value : Pattern) (values : List Pattern) :
    (resume call b (q :: qs)).filter (fun frame => hasReturns frame.1 (value :: values)) =
      (selected call b q value).flatMap (fun entry =>
        ((resume call entry.2 qs).filter (fun frame => hasReturns frame.1 values)).map
          (fun rest => (entry.1 :: rest.1,rest.2))) := by
  simp only [selected,resume,List.filter_flatMap,List.filter_map,Function.comp_def,hasReturns]
  induction replies call b q with
  | nil => rfl
  | cons a rest ih =>
    cases found : candidate a.1 == some value <;> simp [found,ih]

/-- Expanding the independent receipts at a producer's ports recovers the
exact ordered sublist for that producer's sequence of returned terms.
Equal ports are used with multiplicity. -/
theorem expand_producer (call : Pattern → Answers) (qs : List Request) (b : Bindings)
    (ordinary : ∀ q ∈ qs, FirstOrder q.target) (values : List Pattern) :
    (match producer qs values b with
      | none => []
      | some (ports,final) => expand call final ports) =
      (resume call b qs).filter (fun frame => hasReturns frame.1 values) := by
  induction qs generalizing b values with
  | nil => cases values <;> rfl
  | cons q qs ih =>
    cases values with
    | nil =>
      simp only [producer,resume,List.filter_flatMap]
      symm
      apply List.flatMap_eq_nil_iff.mpr
      intro reply seen
      simp [List.filter_map,hasReturns]
    | cons value values =>
      rw [resume_filter,selected_eq call b q (ordinary q List.mem_cons_self) value]
      cases fit : matchOutput b q value with
      | none => simp [producer,fit]
      | some bindings =>
        obtain ⟨matched,merged⟩ := bindings
        simp only [List.flatMap_map]
        have tail := ih merged (fun q' at_ => ordinary q' (List.mem_cons_of_mem q at_)) values
        cases later : producer qs values merged with
        | none =>
          rw [later] at tail
          change [] = _ at tail
          simp [producer,fit,later,bind,Option.bind,←tail]
        | some rest =>
          obtain ⟨ports,final⟩ := rest
          rw [later] at tail
          change expand call final ports = _ at tail
          simp [producer,fit,later,bind,Option.bind,expand,←tail]

theorem expand_count (call : Pattern → Answers) (final : Bindings) (ports : List PremiseMatch) :
    (expand call final ports).length = (ports.map (fun port => (portProofs call port).length)).prod := by
  induction ports with
  | nil => rfl
  | cons port ports ih =>
    simp [expand,List.length_flatMap,ih]

private theorem returns_unique (proofs : List Witness) (xs ys : List Pattern)
    (left : hasReturns proofs xs = true) (right : hasReturns proofs ys = true) : xs = ys := by
  induction proofs generalizing xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp_all [hasReturns]
  | cons first later ih =>
    cases xs with
    | nil => cases left
    | cons x xs =>
      cases ys with
      | nil => cases right
      | cons y ys =>
        simp only [hasReturns,Bool.and_eq_true,beq_iff_eq] at left right
        exact congrArg₂ List.cons (Option.some.inj (left.1.symm.trans right.1)) (ih xs ys left.2 right.2)

private theorem returns_present (call : Pattern → Answers) (qs : List Request) (b : Bindings)
    (frame : List Witness × Bindings) (member : frame ∈ resume call b qs) :
    ∃ values, hasReturns frame.1 values = true := by
  induction qs generalizing b frame with
  | nil =>
    obtain rfl : frame = ([],b) := List.mem_singleton.mp member
    exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨⟨proof,merged⟩,atReply,later⟩ := List.mem_flatMap.mp member
    obtain ⟨rest,used,rfl⟩ := List.mem_map.mp later
    obtain ⟨vals,good⟩ := ih merged rest used
    simp only [replies,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff] at atReply
    obtain ⟨answer,_,matched,_,final,_,eq⟩ := atReply
    obtain rfl : .premiseStep answer.1 answer.2 matched final = proof := congrArg Prod.fst eq
    exact ⟨answer.2 :: vals,by simp [hasReturns,candidate,good]⟩

/-- Every resumed proof occurrence belongs to exactly one producer vector.
Grouping by those vectors licenses sharing the underlying returned terms. -/
theorem unique_producer_vector (call : Pattern → Answers) (qs : List Request) (b : Bindings)
    (ordinary : ∀ q ∈ qs, FirstOrder q.target) (frame : List Witness × Bindings)
    (used : frame ∈ resume call b qs) :
    ∃! values, frame ∈ (match producer qs values b with
      | none => []
      | some (ports,final) => expand call final ports) := by
  obtain ⟨values,ready⟩ := returns_present call qs b frame used
  refine ⟨values,?_,?_⟩
  · change frame ∈ (match producer qs values b with
      | none => []
      | some (ports,final) => expand call final ports)
    rw [expand_producer call qs b ordinary]
    exact List.mem_filter.mpr ⟨used,ready⟩
  · intro other seen
    change frame ∈ (match producer qs other b with
      | none => []
      | some (ports,final) => expand call final ports) at seen
    rw [expand_producer call qs b ordinary] at seen
    exact returns_unique frame.1 other values (List.mem_filter.mp seen).2 ready

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
