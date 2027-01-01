module

public import Mettapedia.Machines.Places.SlotMask
public import Mettapedia.Languages.Megalodon.TermABTRefinement
public import Mettapedia.Languages.Megalodon.SourceScopeInvariant

/-!
# The argument needed by a Megalodon substitution

A variable above the replaced slot still has to move when the slot
does not occur. Only the identity of the replacement may be forgotten.
The test for this is exact on the term axis, including polymorphic
terms. There is no assumption that the replacement has closed types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.MegalodonSupport

open Mettapedia.Languages.Megalodon
open MathdataKernel (Tp)
open TermABTRefinement SourceScopeInvariant
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms
open SlotMask

theorem type_clear (a : Tp) (k : Nat) : freeAt (encodeType a) k = false := by
  induction a <;> simp_all [encodeType,freeAt,fieldsFreeAt]

/-- Variables under a type binder still occupy the same term position. -/
def used (k : Nat) : MathdataKernel.Tm → Bool
  | .db i => decide (i = k)
  | .prim _ | .named _ => false
  | .app x y | .imp x y => used k x || used k y
  | .lam _ b | .all _ b => used (k+1) b
  | .typeApp b _ | .typeLam b | .typeAll b => used k b

theorem used_eq (k : Nat) (t : MathdataKernel.Tm) : used k t = freeAt (encode t) k := by
  induction t generalizing k <;> simp_all [used,encode,freeAt,fieldsFreeAt,type_clear]

theorem unused {k : Nat} {t : MathdataKernel.Tm} (absent : used k t = false) (x y : MathdataKernel.Tm) :
    MathdataKernel.Tm.instantiateAt k x t = MathdataKernel.Tm.instantiateAt k y t := by
  induction t generalizing k x y with
  | db i =>
    have ne : i ≠ k := decide_eq_false_iff_not.mp absent
    simp [MathdataKernel.Tm.instantiateAt,ne]
  | prim | named => rfl
  | app _ _ a b | imp _ _ a b =>
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp absent
    simp only [MathdataKernel.Tm.instantiateAt,a l x y,b r x y]
  | lam _ _ a | all _ _ a => simp only [MathdataKernel.Tm.instantiateAt,a (k := k+1) absent x y]
  | typeApp _ _ a => simp only [MathdataKernel.Tm.instantiateAt,a (k := k) absent x y]
  | typeLam _ a | typeAll _ a =>
    simp only [MathdataKernel.Tm.instantiateAt,a (k := k) absent (MathdataKernel.Tm.typeShift 0 1 x) (MathdataKernel.Tm.typeShift 0 1 y)]

/-- Two closed, distinct primitives distinguish every demanded slot. -/
theorem separates (k : Nat) (t : MathdataKernel.Tm) :
    MathdataKernel.Tm.instantiateAt k (.prim 0) t = MathdataKernel.Tm.instantiateAt k (.prim 1) t ↔ used k t = false := by
  induction t generalizing k with
  | db i =>
    by_cases h : i = k
    · subst i; simp [MathdataKernel.Tm.instantiateAt,MathdataKernel.Tm.shift,used]
    · simp [MathdataKernel.Tm.instantiateAt,used,h]
  | prim | named => simp [MathdataKernel.Tm.instantiateAt,used]
  | app _ _ l r | imp _ _ l r => simp [MathdataKernel.Tm.instantiateAt,used,l,r]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih => simp [MathdataKernel.Tm.instantiateAt,used,ih]
  | typeLam _ ih | typeAll _ ih => simp [MathdataKernel.Tm.instantiateAt,used,MathdataKernel.Tm.typeShift,ih]

theorem independent (k : Nat) (t : MathdataKernel.Tm) :
    (∀ x y, MathdataKernel.Tm.instantiateAt k x t = MathdataKernel.Tm.instantiateAt k y t) ↔
      k ∉ SupportShape.support (encode t) := by
  rw [ContextRemoval.used,← used_eq, Bool.not_eq_true]
  exact ⟨fun all => (separates ..).mp (all _ _),unused⟩

/-- A direct implementation of the term-axis mask in the typed
language, with no traversal in the type fields. -/
def bitmap (width : Nat) : MathdataKernel.Tm → Mask
  | .db k => one width k
  | .prim _ | .named _ => empty
  | .app x y | .imp x y => merge (bitmap width x) (bitmap width y)
  | .lam _ b | .all _ b => under 1 (bitmap width b)
  | .typeApp b _ | .typeLam b | .typeAll b => bitmap width b

theorem tracked (width : Nat) (t : MathdataKernel.Tm) :
    Tracks width (freeAt (encode t)) (bitmap width t) := by
  rw [show freeAt (encode t) = fun i => used i t from funext fun i => (used_eq i t).symm]
  induction t with
  | db i => exact singleton width i
  | prim | named => exact ⟨Nat.two_pow_pos _,by simp [bitmap,empty],by simp [used]⟩
  | app _ _ h g | imp _ _ h g => exact h.merge g
  | lam _ _ h | all _ _ h => exact h.under 1
  | typeApp _ _ h | typeLam _ h | typeAll _ h => exact h

def saved (width k : Nat) (t replacement : MathdataKernel.Tm) : Option MathdataKernel.Tm :=
  let slots := bitmap width t
  if slots.full && decide (k < width) && !slots.word.testBit k then none else some replacement

theorem reuse {width k : Nat} {t x y : MathdataKernel.Tm} (same : saved width k t x = saved width k t y) :
    MathdataKernel.Tm.instantiateAt k x t = MathdataKernel.Tm.instantiateAt k y t := by
  unfold saved at same
  dsimp only at same
  split at same
  · rename_i clear
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at clear
    apply unused
    rw [used_eq]
    exact (tracked width t).miss clear.1.1 k clear.2
  · cases same; rfl

theorem surface {width k : Nat} {t x y : MathdataKernel.Tm} (scope : Protected t)
    (same : saved width k t x = saved width k t y) :
    SourceTermFragment.publicationSubstitute k x t =
      SourceTermFragment.publicationSubstitute k y t := by
  rw [publication_substitution_agrees scope,publication_substitution_agrees scope,reuse same]

theorem drop_survivor (x : MathdataKernel.Tm) :
    saved 63 0 (.db 1) x = none ∧ MathdataKernel.Tm.instantiateAt 0 x (.db 1) = .db 0 := by
  exact ⟨rfl,rfl⟩

theorem shifted_hole :
    let t := MathdataKernel.Tm.lam .prop (.db 63)
    saved 63 62 t (.prim 0) ≠ saved 63 62 t (.prim 1) ∧
    MathdataKernel.Tm.instantiateAt 62 (.prim 0) t ≠ MathdataKernel.Tm.instantiateAt 62 (.prim 1) t := by
  decide +kernel

end Mettapedia.Machines.Places.MegalodonSupport
