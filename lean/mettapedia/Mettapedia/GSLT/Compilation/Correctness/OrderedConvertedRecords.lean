module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedEquations

/-!
# The two commitments and their three actual provider uses

The selected receipts distinguish D from the matching representative
Wrap(C), even though changing that selection does not alter a native
witness. The extra equation Pending = Resume is a boundary only.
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

open ConversionReads (Ports)
open Native.Copying.Converting (inside changes)

abbrev before := index (sites old.entry)
abbrev after := index (sites new.entry)

theorem ordinal :
    before choices.use = 0 ∧ before choices.launch = 1 ∧ after choices.front = 0 ∧
    after choices.check = 1 ∧ after choices.back = 2 := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := confirmed
  simp only [clientVisits,serverVisits,List.cons.injEq,and_true] at x y
  exact ⟨x.1,x.2,y⟩

def sourceChild := Witness.premiseStep (.rule 0 [] [.base []]) b [] []
def requested : Call := ⟨0,beginTerm,.rule 1 [] [sourceChild,sourceChild],endTerm⟩
def targetChild := Witness.premiseStep (.rule 1 [] [.base []]) d [] []
def one : Call := ⟨0,start,.rule 0 [] [targetChild,targetChild],pending⟩
def two : Call := ⟨0,resume,.rule 2 [] [targetChild],stop⟩

theorem call (reply : Pattern) : (request choices reply).call before = requested := by
  simp only [request,Native.Copying.Converting.Request.call,Receipt.witness,Receipt.witnesses,child,
    ordinal.1,ordinal.2.1]
  rfl

theorem steps : path.erase.steps (original.call before) = [one,two] := by
  rw [call]
  rfl

theorem positions :
    RuleObservations.positions requested.proof = [1,0,0] ∧
    RuleObservations.positions one.proof = [0,1,1] ∧
    RuleObservations.positions two.proof = [2,1] ∧
    changes start stop [one,two] = [(start,start),(pending,resume),(stop,stop)] := by
  decide +kernel

def answer := RelationReads.Use.mk "recorded" [c] [d]
def conversions := [(c,c),(d,d),(d,c),(d,d)]
def single : Ports := ⟨[answer],conversions⟩
def copied : Ports := ⟨[answer,answer],conversions ++ conversions⟩

theorem retained :
    first.image.ports (first.selected before original.proof).ports = copied ∧
    (last 1).image.ports ((last 1).selected before original.proof).ports = single := by
  simp only [original,request,child,Native.Copying.Phase.selected,Native.Copying.Phase.select,
    Native.Copying.Phase.receipt,Native.Copying.Phase.records,ordinal.1,ordinal.2.1]
  exact ⟨rfl,rfl⟩

def internalPairs := [(c,c),(d,d),(c,c),(d,d),(d,d),(d,c)]

theorem internal :
    (inside before path.erase original.proof).equalities = internalPairs ++ internalPairs := by
  simp only [original,request,child,inside,Native.Copying.Converting.sequence,ordinal.1,ordinal.2.1]
  rfl

theorem no_cover :
    (inside before (route choices 0).erase original.proof).covered = false := by
  simp only [original,request,child,inside,Native.Copying.Converting.sequence,ordinal.1,ordinal.2.1]
  rfl

theorem individual_origin :
    first.positions 1 2 = [0,0] ∧ (last 1).positions 1 2 = [1] ∧ (last 0).positions 1 2 = [0] ∧
    (route choices 0).erase.steps (original.call before) = [one,two] := by
  rw [call]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms steps
#print axioms positions
#print axioms retained
#print axioms internal
#print axioms no_cover
#print axioms individual_origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
