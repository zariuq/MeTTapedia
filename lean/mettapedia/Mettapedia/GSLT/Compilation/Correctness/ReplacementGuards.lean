module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementOrder
public import Mettapedia.OSLF.MeTTaIL.PremiseQueries

/-!
# Freshness and changes of scope under a parameter permutation

The image contains exactly the same free names and uses the same
bound variables. This controls both successful movement between
contexts and failure when a binder would escape.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Substitution (freeVars lowerBVars? lowerBVarsList? lowerBVars?_eq_some_iff)
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term args shift)

private theorem flat {p : Pattern → Pattern} {xs ys : List Pattern} {a : String}
    (ordered : ys.Perm (xs.map p))
    (each : ∀ x ∈ xs, a ∈ freeVars (p x) ↔ a ∈ freeVars x) :
    a ∈ ys.flatMap freeVars ↔ a ∈ xs.flatMap freeVars := by
  constructor
  · intro here
    obtain ⟨y,hy,hit⟩ := List.mem_flatMap.mp here
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (ordered.mem_iff.mp hy)
    exact List.mem_flatMap.mpr ⟨x,hx,(each _ hx).mp hit⟩
  · intro here
    obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp here
    exact List.mem_flatMap.mpr ⟨p x,ordered.mem_iff.mpr (List.mem_map_of_mem hx),
      (each _ hx).mpr hit⟩

private theorem lowers (i n : Nat) (xs : List Pattern) :
    (lowerBVarsList? i n xs).isSome ↔ ∀ x ∈ xs, (lowerBVars? i n x).isSome := by
  induction xs with
  | nil => simp [lowerBVarsList?]
  | cons x xs ih =>
    rw [lowerBVarsList?]
    cases e : lowerBVars? i n x <;> simp [e,ih]

private theorem lowerFields {p : Pattern → Pattern} {xs ys : List Pattern} {i n : Nat}
    (ordered : ys.Perm (xs.map p))
    (each : ∀ x ∈ xs, (lowerBVars? i n (p x)).isSome = (lowerBVars? i n x).isSome) :
    (lowerBVarsList? i n ys).isSome = (lowerBVarsList? i n xs).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [lowers,lowers]
  constructor
  · intro all x hx
    rw [← each x hx]
    exact all _ (ordered.mem_iff.mpr (List.mem_map_of_mem hx))
  · intro all y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (ordered.mem_iff.mp hy)
    rw [each _ hx]
    exact all x hx

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)

include named

theorem free (a : String) (p : Pattern) :
    a ∈ freeVars (term r.action p) ↔ a ∈ freeVars p := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => rfl
  | happly c xs ih =>
    rw [r.acts named,freeVars,freeVars]
    exact flat (reorder.perm (by rw [List.length_map]; exact positions named _ _)) ih
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simpa only [term,freeVars] using ih
  | hsubst _ _ left right => simp only [term,freeVars,List.mem_append,left,right]
  | hcollection k xs rest ih =>
    rw [term,args,freeVars,freeVars]
    exact flat (.refl _) ih

theorem lower_defined (p : Pattern) (i n : Nat) :
    (lowerBVars? i n (term r.action p)).isSome = (lowerBVars? i n p).isSome := by
  induction p using Pattern.inductionOn generalizing i with
  | hbvar | hfvar => rfl
  | happly c xs ih =>
    rw [r.acts named,lowerBVars?,lowerBVars?,Option.isSome_map,Option.isSome_map]
    exact lowerFields (reorder.perm (by rw [List.length_map]; exact positions named _ _))
      (fun x mem => ih x mem i)
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [term,lowerBVars?,Option.isSome_map,ih]
  | hsubst b v left right =>
    have both (x y : Option Pattern) :
        (x.bind fun a => y.map (Pattern.subst a)).isSome = (x.isSome && y.isSome) := by
      cases x <;> cases y <;> rfl
    simp only [term,lowerBVars?,both,left,right]
  | hcollection k xs rest ih =>
    rw [term,args,lowerBVars?,lowerBVars?,Option.isSome_map,Option.isSome_map]
    exact lowerFields (.refl _) (fun x mem => ih x mem i)

theorem lowering (p : Pattern) (i n : Nat) :
    lowerBVars? i n (term r.action p) = (lowerBVars? i n p).map (term r.action) := by
  cases h : lowerBVars? i n p with
  | none =>
    have no := r.lower_defined named p i n
    rw [h] at no
    cases t : lowerBVars? i n (term r.action p) with
    | none => rfl
    | some => rw [t] at no; contradiction
  | some x =>
    apply lowerBVars?_eq_some_iff.mpr
    rw [← shift,lowerBVars?_eq_some_iff.mp h]

theorem movement (c d : Nat) (p : Pattern) :
    moveBVars c d (term r.action p) = (moveBVars c d p).map (term r.action) := by
  unfold moveBVars
  split
  · simp only [Option.map_some,shift]
  · exact r.lowering named p _ _

theorem guard (p x : Pattern) :
    Guard.independent (term r.action p) (term r.action x) = Guard.independent p x := by
  cases x with
  | bvar i => exact r.lower_defined named p i 1
  | fvar a =>
    apply Bool.eq_iff_iff.mpr
    simp [term,Guard.independent,Substitution.checkFreshness,Substitution.isFresh,r.free named]
  | apply c xs => rw [r.acts named];rfl
  | _ => rfl

#print axioms movement
#print axioms guard

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Image
