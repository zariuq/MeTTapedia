module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementRequests

/-!
# Applying the scope law at the actual guard reader

A premise without explicit occurrence addresses uses the capture
convention at every binder depth. The guard reader computes exactly
that substitution. Reading a tuple therefore transports the values or
fails at both ends, and freshness returns the corresponding assignment
at exactly the same uses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term args shift)

abbrev implicitFrame (u : Pattern) (n : ℕ) : Frame := ⟨u,none,n⟩

namespace ByCapture

variable (u : Pattern) (n port : ℕ) (bs : Bindings)

private theorem keeping (xs : List Pattern) : xs.mapM Passage.keep.act = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons,ih];rfl

theorem rest (k : CollType) (path : List Nat) (d : Nat) (tail : Option String) :
    (implicitFrame u n).rest port bs k path d tail = restSpliceMoved? u bs d k tail := by
  cases tail with
  | none => rfl
  | some x =>
    rw [Frame.rest,restSpliceMoved?]
    cases bs.find? (·.1 == x) with
    | none => rfl
    | some a =>
      obtain ⟨_,p⟩ := a
      cases p with
      | bvar i =>
        simp only [restContribution,Frame.sending,Frame.forward,atUse,implicitFrame,Bool.false_eq_true,↓reduceIte]
        cases captureDepth x 0 u with
        | none => rfl
        | some =>
          simp only [Frame.resolveUse,Passage.act,index_moved]
          rfl
      | collection z xs more =>
        cases more with
        | some => rfl
        | none =>
          simp only [restContribution,Frame.sending,Frame.forward,atUse,implicitFrame,Bool.false_eq_true,↓reduceIte]
          cases captureDepth x 0 u with
          | none => simp [Frame.resolveUse,keeping]
          | some => rfl
      | _ => rfl

mutual
theorem instantiate (path : List Nat) (d : Nat) :
    ∀ x : Pattern, (implicitFrame u n).instantiate port bs path d x = applyBindingsMoved? u bs d x
  | .bvar _ => rfl
  | .fvar x => by
    simp only [Frame.instantiate,applyBindingsMoved?,Frame.sending,Frame.forward,atUse,
      implicitFrame,Bool.false_eq_true,↓reduceIte]
    cases captureDepth x 0 u <;> cases bs.find? (·.1 == x) <;> rfl
  | .apply op xs => by rw [Frame.instantiate,applyBindingsMoved?,arguments]
  | .lambda _ _ | .multiLambda _ _ _ => by rw [Frame.instantiate,applyBindingsMoved?,instantiate]
  | .subst a b => by
    rw [Frame.instantiate,applyBindingsMoved?,instantiate,instantiate]
    cases applyBindingsMoved? u bs d b <;> cases applyBindingsMoved? u bs (d+1) a <;> rfl
  | .collection k xs tail => by
    rw [Frame.instantiate,applyBindingsMoved?,arguments,rest]
    cases applyBindingsMovedList? u bs d xs <;> cases restSpliceMoved? u bs d k tail <;> rfl
termination_by structural x => x

theorem arguments (path : List Nat) (d i : Nat) :
    ∀ xs : List Pattern, (implicitFrame u n).arguments port bs path d i xs =
      applyBindingsMovedList? u bs d xs
  | [] => rfl
  | x :: xs => by
    rw [Frame.arguments,applyBindingsMovedList?,instantiate,arguments]
    cases applyBindingsMoved? u bs d x <;> cases applyBindingsMovedList? u bs d xs <;> rfl
termination_by structural xs => xs
end

theorem offer (i : Nat) (xs : List Pattern) :
    (implicitFrame u n).offer bs i xs = xs.mapM (applyBindingsMoved? u bs n) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.offer,instantiate,ih,List.mapM_cons]

end ByCapture

section

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)

private theorem flatNames {p : Pattern → Pattern} {xs ys : List Pattern} {a : String}
    (ordered : ys.Perm (xs.map p))
    (each : ∀ x ∈ xs, a ∈ (p x).freeFvarNames ↔ a ∈ x.freeFvarNames) :
    a ∈ Pattern.freeFvarNamesList ys ↔ a ∈ Pattern.freeFvarNamesList xs := by
  rw [Pattern.freeFvarNamesList_eq_flatMap,Pattern.freeFvarNamesList_eq_flatMap]
  constructor
  · intro here
    obtain ⟨y,hy,hit⟩ := List.mem_flatMap.mp here
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (ordered.mem_iff.mp hy)
    exact List.mem_flatMap.mpr ⟨x,hx,(each _ hx).mp hit⟩
  · intro here
    obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp here
    exact List.mem_flatMap.mpr ⟨p x,ordered.mem_iff.mpr (List.mem_map_of_mem hx),
      (each _ hx).mpr hit⟩

include named in
theorem free_inputs (a : String) (p : Pattern) :
    a ∈ (term r.action p).freeFvarNames ↔ a ∈ p.freeFvarNames := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => rfl
  | happly c xs ih =>
    rw [r.acts named,Pattern.freeFvarNames,Pattern.freeFvarNames]
    exact flatNames (reorder.perm (by rw [List.length_map]; exact positions named _ _)) ih
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih
  | hsubst _ _ left right => simp only [term,Pattern.freeFvarNames,List.mem_append,left,right]
  | hcollection k xs rest ih =>
    rw [term,args,Pattern.freeFvarNames,Pattern.freeFvarNames,List.mem_append,List.mem_append]
    exact or_congr (flatNames (.refl _) ih) Iff.rfl

end

namespace Assignment

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {bs cs : Bindings} (h : Assignment r.action bs cs) {u v : Pattern}
  (place : ∀ x ∈ bs.map Prod.fst, captureDepth x 0 u = captureDepth x 0 v)

include named h

theorem subject (allSlots : ∀ x, captureDepth x 0 u = captureDepth x 0 v) (d : Nat) (x : Pattern) :
    Guard.subject (some (implicitFrame v d)) cs (term r.action x) =
      (Guard.subject (some (implicitFrame u d)) bs x).map (term r.action) := by
  have count := Guard.Support.capture_congr (u := v) (v := u)
    (fun z => (allSlots z).symm) (fun z => free_inputs r named z x)
  simp only [Guard.subject,Guard.Support.prepare,implicitFrame,count]
  cases Guard.Support.capture u x.freeFvarNames - d with
  | zero =>
    simp only [Guard.Support.read]
    rw [ByCapture.instantiate,ByCapture.instantiate]
    exact moved r named h (fun z _ => allSlots z) d x
  | succ k =>
    simp only [Guard.Support.read,← shift]
    rw [ByCapture.instantiate,ByCapture.instantiate,moved r named h (fun z _ => allSlots z)]
    simp only [Option.map_map,Function.comp_def,term]

include place in
theorem offer (d : Nat) (xs : List Pattern) :
    Guard.offer (some (implicitFrame v d)) cs (xs.map (term r.action)) =
      (Guard.offer (some (implicitFrame u d)) bs xs).map (List.map (term r.action)) := by
  rw [Guard.offer,Guard.offer,ByCapture.offer,ByCapture.offer]
  exact reorder.underMap _ _ _ _ _ (fun x _ => moved r named h place d x)

theorem fresh (allSlots : ∀ x, captureDepth x 0 u = captureDepth x 0 v) (d : Nat) (x : String) (p : Pattern) :
    Guard.fresh (some (implicitFrame v d)) cs ⟨x,term r.action p⟩ =
      (Guard.fresh (some (implicitFrame u d)) bs ⟨x,p⟩).map (fun _ => cs) := by
  have aligned : Located bs (implicitFrame u d) (implicitFrame v d) := ⟨rfl,fun z _ => allSlots z⟩
  simp only [Guard.fresh,subject r named h allSlots,name r named h aligned]
  cases Guard.subject (some (implicitFrame u d)) bs p <;>
    cases Guard.nameAt (some (implicitFrame u d)) bs x <;> try rfl
  simp only [Option.map_some,r.guard named]
  split <;> rfl

#print axioms subject
#print axioms offer
#print axioms fresh

end Assignment
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
