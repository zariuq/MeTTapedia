module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedCertificates
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSelectedRecords

/-!
# Selecting one recorded derivation of the join

Two different derivations certify the same installed path. A caller
that requests the single use of Join refuses the longer derivation
and refuses a silent change of the reply tuple. Erasing those choices
still gives exactly the same ordered pair of native witnesses.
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

open Native.Copying.Converting (Packet Submission Record confirm_iff selectionEq)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)

local instance : DecidableEq (sites new.entry).Site := selectionEq new.entry.installation.receiver

abbrev report := Packet (sites new.entry).Site

def chosen := Native.Copying.Converting.issue before original path selectedProof
def other := Native.Copying.Converting.issue before original path alternative
def replaced := Native.Copying.Converting.issue before (request choices a) path selectedProof

def requestedRecord (p : report) :=
  Native.Copying.Converting.confirm client (sites old.entry) server (sites new.entry)
    original question path selectedProof p 0

theorem fixed (p : report) : requestedRecord p ↔ p = chosen :=
  confirm_iff.trans (and_iff_left certificate_checks.1)

theorem admitted : requestedRecord chosen := (fixed _).mpr rfl

theorem both_proved :
    Native.Copying.Converting.submit client (sites old.entry) server (sites new.entry)
      original question path selectedProof 0 ∧
    Native.Copying.Converting.submit client (sites old.entry) server (sites new.entry)
      original question path alternative 0 ∧ ¬requestedRecord other := by
  refine ⟨certificate_checks.1,certificate_checks.2.1,?_⟩
  intro valid
  have eq := congrArg (fun r : report => r.conversions.joins) ((fixed _).mp valid)
  change [(1,longer)] = [(1,middleProof)] at eq
  have same := (Prod.mk.inj (List.cons.inj eq).1).2
  cases same

def queries (p : report) := p.records.map fun r => r.proof.ports.queries

theorem actual_queries :
    queries chosen = [[answer,answer],[answer]] ∧
    queries replaced = [[⟨"recorded",[c],[c]⟩,⟨"recorded",[c],[c]⟩],[⟨"recorded",[c],[c]⟩]] := by
  simp only [queries,chosen,replaced,Native.Copying.Converting.issue,path,route,List.map_cons,List.map_nil,
    Native.Copying.Converting.record,original,request,child,Phase.receipt,Phase.records,
    ordinal.1,ordinal.2.1]
  exact ⟨rfl,rfl⟩

theorem wrong_answer : ¬ requestedRecord replaced := by
  intro yes
  have eq := congrArg queries ((fixed _).mp yes)
  rw [actual_queries.1,actual_queries.2] at eq
  exact (by decide +kernel : [[RelationReads.Use.mk "recorded" [c] [c],⟨"recorded",[c],[c]⟩],
    [⟨"recorded",[c],[c]⟩]] ≠ [[answer,answer],[answer]]) eq

theorem same_erasure :
    chosen.records.map (Record.call after) = [one,two] ∧
    other.records.map (Record.call after) = [one,two] ∧
    replaced.records.map (Record.call after) = [one,two] := by
  have eq : chosen.records.map (Record.call after) = [one,two] :=
    (Native.Copying.Converting.issued_calls accepted).trans steps
  refine ⟨eq,eq,?_⟩
  have same (e : Native.Copying.Converting.Entry (sites old.entry).Site (sites new.entry).Site)
      (inPath : e ∈ path.entries) :
      Native.Copying.Converting.Consistent (sites old.entry) (sites new.entry)
        (request choices a) question e := by
    refine Native.Copying.Converting.Consistent.aligned _ _ _ ?_
    intro i
    simp only [path,route,List.mem_cons,List.not_mem_nil,or_false] at inPath
    rcases inPath with rfl | rfl
    · change after (if before i = 0 then choices.check else choices.front) =
        if before i = 0 then 1 else 0
      split <;> first | exact ordinal.2.2.2.1 | exact ordinal.2.2.1
    · change after (if before i = 0 then choices.check else choices.back) =
        if before i = 0 then 1 else 2
      split <;> first | exact ordinal.2.2.2.1 | exact ordinal.2.2.2.2
  have produced :
      replaced.records.map (Record.call after) = path.erase.steps ((request choices a).call before) := by
    rw [replaced,Native.Copying.Converting.issue,List.map_map,Native.Copying.Interpretation.steps,
      Native.Copying.Converting.Path.erase,List.map_map]
    exact List.map_congr_left fun e mem => (same e mem).projection
  rw [produced,call]
  rfl

theorem issued_exact (p : report) (ok : requestedRecord p) (order : Nat → Bool)
    (frames : Control.FrameSet) :
    p.conversions = selectedProof ∧
    ContextualReduction.Trace
      (segment .equational order frames (new.result server).program)
      ((p.records.map (Record.call after)).map Native.Route.observation)
      (scope start) (scope stop) :=
  Native.Copying.Converting.confirmed ok (fun _ => rfl) (fun _ => rfl) order frames

#print axioms admitted
#print axioms both_proved
#print axioms wrong_answer
#print axioms same_erasure
#print axioms issued_exact

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
