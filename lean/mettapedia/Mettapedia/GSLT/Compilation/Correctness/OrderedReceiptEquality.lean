module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSubmittedConversions

/-!
# Executable equality of complete observations

The comparison includes all conversion labels and all their
subderivations. An installed typed site is compared by its actual
position, annotations and supplied sorts. The corresponding decoder
makes this comparison injective even when two visits share a rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

open EngineCoded.Schematic.Uniform
open Conversion (Label Generator)

local instance : DecidableEq Witness := witnessEq

local instance : DecidableEq LawEvidence := fun a b => by
  cases a;cases b
  exact decidable_of_iff _ (eq_iff_iff.mp (LawEvidence.mk.injEq ..)).symm

local instance : DecidableEq Conversion.Generator := fun a b => by
  cases a <;> cases b <;> first
  | exact decidable_of_iff _ (eq_iff_iff.mp (Conversion.Generator.law.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Conversion.Generator.raw.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Conversion.Generator.assigned.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Conversion.Generator.declared.injEq ..)).symm
  | exact isFalse (fun h => nomatch h)

set_option maxHeartbeats 1200000 in
local instance : DecidableEq Label := fun a b => by
  cases a <;> cases b <;> first
  | exact isTrue rfl
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.trans.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.edge.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.rule.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.query.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.premiseStep.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.cons.injEq ..)).symm
  | exact decidable_of_iff _ (eq_iff_iff.mp (Label.modulo.injEq ..)).symm
  | exact isFalse (fun h => nomatch h)

mutual
def proofEq : (x y : Proof) → Decidable (x = y)
  | .infer a xs,.infer b ys => by
    letI := proofsEq xs ys
    exact decidable_of_iff _ (eq_iff_iff.mp (Proof.infer.injEq ..)).symm

def proofsEq : (xs ys : List Proof) → Decidable (xs = ys)
  | [],[] => isTrue rfl
  | [],_ :: _ | _ :: _,[] => isFalse (fun h => nomatch h)
  | x :: xs,y :: ys => by
    letI := proofEq x y
    letI := proofsEq xs ys
    exact decidable_of_iff _ (eq_iff_iff.mp (List.cons.injEq ..)).symm
end

instance : DecidableEq Proof := proofEq

instance : DecidableEq Submission := fun a b => by
  cases a;cases b
  exact decidable_of_iff _ (eq_iff_iff.mp (Submission.mk.injEq ..)).symm

local instance : DecidableEq Query := fun a b => by
  cases a;cases b
  exact decidable_of_iff _ (eq_iff_iff.mp (Query.mk.injEq ..)).symm

local instance : DecidableEq TypedConversion.Passage := fun a b => by
  cases a;cases b
  exact decidable_of_iff _ (eq_iff_iff.mp (TypedConversion.Passage.mk.injEq ..)).symm

variable {I : Type} [DecidableEq I]

mutual
def receiptEq : (x y : Receipt I) → Decidable (x = y)
  | .rule i b xs,.rule j c ys => by
    letI := receiptsEq xs ys
    exact decidable_of_iff _ (eq_iff_iff.mp (Receipt.rule.injEq ..)).symm
  | .fresh b,.fresh c => decidable_of_iff _ (eq_iff_iff.mp (Receipt.fresh.injEq ..)).symm
  | .query p b,.query q c => decidable_of_iff _ (eq_iff_iff.mp (Receipt.query.injEq ..)).symm
  | .call p x bs z,.call q y cs t => by
    letI := receiptEq x y
    exact decidable_of_iff _ (eq_iff_iff.mp (Receipt.call.injEq ..)).symm
  | .each xs,.each ys => by
    letI := receiptsEq xs ys
    exact decidable_of_iff _ (eq_iff_iff.mp (Receipt.each.injEq ..)).symm
  | .rule ..,.fresh .. | .rule ..,.query .. | .rule ..,.call .. | .rule ..,.each ..
  | .fresh ..,.rule .. | .fresh ..,.query .. | .fresh ..,.call .. | .fresh ..,.each ..
  | .query ..,.rule .. | .query ..,.fresh .. | .query ..,.call .. | .query ..,.each ..
  | .call ..,.rule .. | .call ..,.fresh .. | .call ..,.query .. | .call ..,.each ..
  | .each ..,.rule .. | .each ..,.fresh .. | .each ..,.query .. | .each ..,.call .. =>
    isFalse (fun h => nomatch h)

def receiptsEq : (xs ys : List (Receipt I)) → Decidable (xs = ys)
  | [],[] => isTrue rfl
  | [],_ :: _ | _ :: _,[] => isFalse (fun h => nomatch h)
  | x :: xs,y :: ys => by
    letI := receiptEq x y
    letI := receiptsEq xs ys
    exact decidable_of_iff _ (eq_iff_iff.mp (List.cons.injEq ..)).symm
end

variable {L : LanguageDef.Source} (R : TypedOccurrenceReader.Reading L)

theorem record_injective : Function.Injective (ModuleReplay.record R) := by
  intro x y same
  have one := (ModuleReplay.accept_iff R _ x).mpr same
  have two := (ModuleReplay.accept_iff R _ y).mpr rfl
  exact Option.some.inj (one.symm.trans two)

def offerEq : DecidableEq (ModuleReplay.Offer R) := fun x y => by
  cases x;cases y
  exact decidable_of_iff _ (eq_iff_iff.mp (ModuleReplay.Offer.mk.injEq ..)).symm

def selectionEq : DecidableEq R.Selection := fun x y =>
  letI := offerEq R
  decidable_of_iff (ModuleReplay.record R x = ModuleReplay.record R y)
    (record_injective R).eq_iff

#print axioms proofEq
#print axioms receiptEq
#print axioms selectionEq

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
