module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchImages
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Batch checks at the two certified applications

The first and last occurrence are equal members. Both are inspected
separately. Doubling a provider row preserves the issued proof but
alters the list of compatible explanations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.OperatorTemplates.Typing (signature)
open Native (Image)

def data := [a,b,a]
def trial := enclosed (sample data)
def fresh := apart (.fvar "external") b
def clash := apart (.fvar "external") (.fvar "external")

def each (l k : LanguageDef.Source) (leg : Phase) :=
  [signature l k (templates leg),
   Native.accepts .rows (image leg) source l target k trial,
   Native.accepts .native (image leg) source l doubled k trial,
   Native.accepts .rows (image leg) source l doubled k trial,
   Native.accepts .native (image leg) source l missing k trial,
   Native.accepts .rows (image leg) source l target k fresh,
   Native.accepts .native (image leg) source l target k clash]

def pair {α : Type} (inspect : LanguageDef.Source → LanguageDef.Source → α) := do
  let s ← picked "Source"
  let t ← picked "Target"
  return inspect s.language t.language

theorem pair_eq {α : Type} (inspect : LanguageDef.Source → LanguageDef.Source → α) :
    pair inspect = some (inspect input.definition output.definition) := by
  rw [pair,source_eq,target_eq]
  rfl

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem tests (leg : Phase) :
    each input.definition output.definition leg = [true,true,true,false,false,true,false] := by
  apply Option.some.inj
  rw [← pair_eq (fun l k => each l k leg)]
  cases leg <;> kernel_reflexivity

end

theorem accepted (leg : Phase) :
    signature input.definition output.definition (templates leg) ∧
    Native.accepts .rows (image leg) source input.definition target output.definition trial ∧
    Native.accepts .native (image leg) source input.definition doubled output.definition trial ∧
    ¬ Native.accepts .rows (image leg) source input.definition doubled output.definition trial ∧
    ¬ Native.accepts .native (image leg) source input.definition missing output.definition trial ∧
    Native.accepts .rows (image leg) source input.definition target output.definition fresh ∧
    ¬ Native.accepts .native (image leg) source input.definition target output.definition clash := by
  have hits := tests leg
  simp only [each,List.cons.injEq,and_true] at hits
  simpa only [Bool.not_eq_true] using hits

theorem programs (leg : Phase) (order : Nat → Bool) :
    ScopedContexts.fires .equational order (input.result source).program
      trial.start trial.proof trial.finish ∧
    let received := (image leg).plan.send trial
    ScopedContexts.fires .equational order (output.result target).program
      received.start received.proof received.finish :=
  Native.module_image input output trial source target (accepted leg).2.1
    order order .equational .equational

#print axioms tests
#print axioms programs

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch
