module

public import Mettapedia.GSLT.Compilation.Correctness.NameApartness
public import Mettapedia.GSLT.Compilation.Correctness.FreeNames
public import Mettapedia.GSLT.Compilation.Correctness.SchematicFreshness
public import Mettapedia.OSLF.NativeTypes.Modal.NativeSubstitutionBoundary
public import Mettapedia.OSLF.NativeTypes.Modal.NativeFiringSubstitution

/-!
# Free-atom apartness in a changing ambient context

A permutation merely changes the spellings of atoms. Under object
substitution a previously unused free atom can enter through the image
of a used ambient slot. The exact support law below gives the largest
class of substitutions preserving the condition uniformly at one atom.
The native firing control has an independently well-sorted substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.NameApartness

open Mettapedia.OSLF.MeTTaIL Syntax ContextSubstitution
open Substitution (closeFVar freeVars lowerBVars? liftBVars)
open CanonicalBags (FreeIn freeIn_bvar freeIn_apply freeIn_lambda freeIn_multiLambda
  freeIn_subst freeIn_collection)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)

theorem free_iff (x : String) (p : Pattern) :
    permits p (.fvar x) ↔ x ∉ freeVars p := by
  rw [permits_eq]
  simp [ReferenceStep.Guard.independent, Substitution.checkFreshness, Substitution.isFresh]

theorem close_unused (x : String) (k : Nat) (p : Pattern) (h : x ∉ freeVars p) :
    closeFVar k x p = p := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar => simp [closeFVar]
  | hfvar y =>
    simp [freeVars] at h
    simp [closeFVar, Ne.symm h]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [freeVars] at h; simp [closeFVar, ih _ h]
  | hsubst _ _ first second =>
    simp [freeVars] at h
    simp [closeFVar, first _ h.1, second _ h.2]
  | happly _ ps ih | hcollection _ ps _ ih =>
    have fixed : ps.map (closeFVar k x) = ps := List.map_eq_self_iff.mpr fun t ht =>
      ih t ht k (fun hx => h (by rw [freeVars]; exact List.mem_flatMap.mpr ⟨t,ht,hx⟩))
    simp [closeFVar, fixed]

/-- On a free operand a successful removal returns the exact unmodified
subject, including binder labels and the original ambient positions. -/
theorem remove_free (x : String) (p : Pattern) :
    remove? p (.fvar x) = if x ∈ freeVars p then none else some p := by
  by_cases h : x ∈ freeVars p
  · have no := (free_iff x p).not.mpr (not_not.mpr h)
    rw [ite_eq_left h]
    cases e : remove? p (.fvar x) with
    | none => rfl
    | some v => exact (no (by simp [permits,e])).elim
  · rw [ite_eq_right h, remove?, abstractAt, close_unused, Substitution.lowerBVars?_liftBVars]
    rwa [SchematicFreshness.lift_freeVars]

theorem remove_permute (π : Equiv.Perm String) (p x : Pattern) :
    remove? (renameFVars π p) (renameFVars π x) =
      (remove? p x).map (renameFVars π) := by
  cases x with
  | bvar i => simpa only [renameFVars, remove?] using FreeNames.lower π i 1 p
  | fvar a =>
    simp only [renameFVars, remove_free, FreeNames.names]
    by_cases h : a ∈ freeVars p <;> simp [h]
  | _ => simp [renameFVars, remove?]

theorem permits_permute (π : Equiv.Perm String) (p x : Pattern) :
    permits (renameFVars π p) (renameFVars π x) = permits p x := by
  rw [permits, remove_permute, Option.isSome_map, permits]

private theorem lifted (σ : Assignment) (x : String) (k : Nat) (p : Pattern) :
    (∀ i, FreeIn i p → x ∉ freeVars (lift k σ i)) ↔
      ∀ i, FreeIn (i + k) p → x ∉ freeVars (σ i) := by
  constructor
  · intro h i used
    simpa [lift, SchematicFreshness.lift_freeVars] using h (i+k) used
  · intro h i used
    by_cases localSlot : i < k
    · simp [lift, localSlot, freeVars]
    · have eq := Nat.sub_add_cancel (Nat.le_of_not_gt localSlot)
      simpa [lift, localSlot, SchematicFreshness.lift_freeVars] using
        h (i-k) (eq.symm ▸ used : FreeIn (i-k+k) p)

theorem absence_substitute (σ : Assignment) (x : String) (p : Pattern) :
    x ∉ freeVars (substitute σ p) ↔
      x ∉ freeVars p ∧ ∀ i, FreeIn i p → x ∉ freeVars (σ i) := by
  induction p using Pattern.inductionOn generalizing σ with
  | hbvar i =>
    simp [substitute,freeVars,freeIn_bvar]
  | hfvar y =>
    simp only [substitute]
    exact ⟨fun h => ⟨h,fun _ e => nomatch e⟩, And.left⟩
  | hlambda _ _ ih =>
    simp only [substitute,freeVars,ih,lifted,freeIn_lambda]
  | hmultiLambda _ _ _ ih =>
    simp only [substitute,freeVars,ih,lifted,freeIn_multiLambda]
  | hsubst _ _ first second =>
    simp only [substitute,freeVars,List.mem_append,not_or,first,second,lifted,freeIn_subst]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,fun i used => used.elim (h.1.2 i) (h.2.2 i)⟩,
      fun h => ⟨⟨h.1.1,fun i used => h.2 i (Or.inl used)⟩,
        ⟨h.1.2,fun i used => h.2 i (Or.inr used)⟩⟩⟩
  | happly _ ps ih | hcollection _ ps _ ih =>
    simp only [substitute,substituteList_eq_map,freeVars,List.flatMap_map,
      List.mem_flatMap,freeIn_apply,freeIn_collection,not_exists,not_and]
    constructor
    · intro h
      constructor
      · exact fun p hp => ((ih p hp σ).mp (h p hp)).1
      · rintro i ⟨p,hp,used⟩
        exact ((ih p hp σ).mp (h p hp)).2 i used
    · intro h p hp
      exact (ih p hp σ).mpr ⟨h.1 p hp,fun i used => h.2 i ⟨p,hp,used⟩⟩

/-- This condition is necessary even when every original term is
well scoped. A one-variable subject tests each image separately. -/
theorem preserves_iff (σ : Assignment) (x : String) (depth : Nat) :
    (∀ p : Pattern, p.isWellScopedAt depth → permits p (.fvar x) →
      permits (substitute σ p) (.fvar x)) ↔
    ∀ i, i < depth → x ∉ freeVars (σ i) := by
  constructor
  · intro all i hi
    have old : permits (.bvar i) (.fvar x) := (free_iff _ _).mpr (by simp [freeVars])
    exact (free_iff _ _).mp (all (.bvar i) (by simp [Pattern.isWellScopedAt,hi]) old)
  · intro safe p fits old
    exact (free_iff _ _).mpr ((absence_substitute σ x p).mpr
      ⟨(free_iff _ _).mp old,fun i used => safe i (used.lt_of_scoped fits)⟩)


/-- The subcategory of substitutions that can be used without
rechecking any free-atom test in a retained interface. -/
structure Respects (kept : Set String) (source target : Nat) (σ : Assignment) : Prop where
  fits : WellScopedAssignment source target σ
  avoids : ∀ i, i < source → ∀ x ∈ kept, x ∉ freeVars (σ i)

namespace Respects

variable {kept : Set String} {a b c : Nat} {σ τ : Assignment}

theorem exact_criterion (fits : WellScopedAssignment a b σ) :
    Respects kept a b σ ↔ ∀ x ∈ kept, ∀ t : Pattern, t.isWellScopedAt a →
      permits (substitute σ t) (.fvar x) = permits t (.fvar x) := by
  constructor
  · intro respect x hx t ht
    apply Bool.eq_iff_iff.mpr
    rw [free_iff, free_iff, absence_substitute]
    exact ⟨And.left,fun h => ⟨h,fun i used => respect.avoids i (used.lt_of_scoped ht) x hx⟩⟩
  · intro holds
    exact ⟨fits, fun i h x hx =>
      (preserves_iff σ x a).mp (fun p hp => (holds x hx p hp).symm ▸ id) i h⟩

theorem identity (kept : Set String) (a : Nat) : Respects kept a a Pattern.bvar where
  fits := by intro i hi; simp [Pattern.isWellScopedAt,hi]
  avoids := by simp [freeVars]

theorem compose (first : Respects kept a b σ) (second : Respects kept b c τ) :
    Respects kept a c (fun i => substitute τ (σ i)) where
  fits i hi := substitute_wellScoped second.fits (first.fits i hi)
  avoids i hi x hx := (absence_substitute τ x (σ i)).mpr
    ⟨first.avoids i hi x hx, fun j used => second.avoids j (used.lt_of_scoped (first.fits i hi)) x hx⟩

theorem under_binders (h : Respects kept a b σ) (width : Nat) :
    Respects kept (a + width) (b + width) (lift width σ) where
  fits := h.fits.lift width
  avoids := by
    intro i hi x hx
    by_cases binder : i < width
    · simp [lift,binder,freeVars]
    · simpa only [lift, ite_eq_right binder, SchematicFreshness.lift_freeVars] using
        h.avoids (i-width) (by omega) x hx

end Respects

namespace Native

open GeneralPremise
open Mettapedia.OSLF.NativeTypes.Modal.NativeSubstitutionBoundary

/-- The guarded language itself separates sorted substitution from
substitution respecting the free-atom restriction. -/
theorem sorted_is_not_enough :
    ¬ (∀ (p : Pattern), p.isWellScopedAt 1 → permits p (.fvar "a") →
        permits (substitute (single (.fvar "a")) p) (.fvar "a")) ∧
    (∃ i trace captured completed history target, RootFiring environment [term] term
      (.bvar 0) i trace captured completed history target) ∧
    ¬ ∃ i trace captured completed history target, RootFiring environment [] term
      (substitute (single (.fvar "a")) (.bvar 0)) i trace captured completed history target := by
  refine ⟨?_, ⟨_,_,_,_,_,_,original_firing⟩, ?_⟩
  · intro all
    have absent := (preserves_iff _ _ _).mp all 0 (by decide)
    exact absent (by simp [single, freeVars])
  · rintro ⟨_,_,_,_,_,_,fired⟩
    exact no_substituted_firing fired


open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.NativeTypes.Modal

/-- Only existence of a root firing is observed. No correspondence of
output terms, proof histories, or declaration indices is required. -/
def fires (env : Environment) (Γ : List TypeExpr) (sort : TypeExpr) (p : Pattern) : Prop :=
  ∃ i trace captured completed history target, RootFiring env Γ sort
    p i trace captured completed history target

/-- Even a translation into another admitted native language cannot
both commute with this substitution and preserve and reflect firing.
The target can choose its own carrier, input representation and sorts. -/
theorem no_natural_replacement {out : Environment} (ready : NativeOperationalProfile.Admitted out)
    {Γ Δ : List TypeExpr} {sort : TypeExpr} {openTerm closedTerm : Pattern}
    (σ : TypedBoundAssignment out.language out.free Γ Δ)
    (canonical : ∀ i, (σ.assignment i).hasCanonicalBinderMetadata = true)
    (objects : ∀ i, isObjectPattern (σ.assignment i) = true)
    (commutes : substitute σ.assignment openTerm = closedTerm)
    (preserves : fires environment [term] term (.bvar 0) → fires out Γ sort openTerm)
    (reflects : fires out Δ sort closedTerm → fires environment [] term (.fvar "a")) : False := by
  obtain ⟨_,_,_,_,_,_,fired⟩ := preserves ⟨_,_,_,_,_,_,original_firing⟩
  have moved := NativeFiringSubstitution.firing_substitutes fired ready σ canonical objects
  rw [commutes] at moved
  obtain ⟨_,_,_,_,_,_,impossible⟩ := reflects ⟨_,_,_,_,_,_,moved⟩
  exact no_substituted_firing impossible

end Native

#print axioms Respects.exact_criterion
#print axioms Respects.compose
#print axioms Respects.under_binders
#print axioms Native.no_natural_replacement
#print axioms remove_permute
#print axioms absence_substitute
#print axioms preserves_iff
#print axioms Native.sorted_is_not_enough

end Mettapedia.GSLT.Compilation.Correctness.NameApartness
