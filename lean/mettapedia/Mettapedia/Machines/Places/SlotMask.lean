module

public import Mettapedia.Machines.Places.ContextRemoval

/-!
# Exact low-slot bitmaps for arbitrary binding signatures

This policy records one bit per slot and records whether the bitmap
is complete. Unlike a residue mask, it discards a high slot. A set
bit is always a positive witness. A clear bit refutes presence only
under the completeness flag. A binding field shifts by its own depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SlotMask

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms

structure Mask where
  full : Bool
  word : Nat
  deriving DecidableEq

def empty : Mask := ⟨true,0⟩
def one (width k : Nat) : Mask := if k < width then ⟨true,2^k⟩ else ⟨false,0⟩
def merge (l r : Mask) : Mask := ⟨l.full && r.full,l.word ||| r.word⟩
def under (d : Nat) (m : Mask) : Mask :=
  if d = 0 then m else if m.full then ⟨true,m.word >>> d⟩ else ⟨false,0⟩

/-- Under-approximation with an explicit signal of exactness. -/
structure Tracks (width : Nat) (free : Nat → Bool) (m : Mask) : Prop where
  fits : m.word < 2 ^ width
  hit : ∀ i, m.word.testBit i → free i
  all : m.full → ∀ i, free i → m.word.testBit i

variable {width : Nat} {f g : Nat → Bool} {l r : Mask}

theorem Tracks.exact (h : Tracks width f l) (complete : l.full) (i : Nat) :
    l.word.testBit i = f i :=
  Bool.eq_iff_iff.mpr ⟨h.hit i,h.all complete i⟩

theorem Tracks.miss (h : Tracks width f l) (complete : l.full)
    (i : Nat) (clear : l.word.testBit i = false) : f i = false :=
  (h.exact complete i).symm.trans clear

theorem Tracks.merge (hl : Tracks width f l) (hr : Tracks width g r) :
    Tracks width (fun i => f i || g i) (SlotMask.merge l r) := by
  refine ⟨Nat.or_lt_two_pow hl.fits hr.fits,?_,?_⟩
  · intro i hit
    simp only [SlotMask.merge,Nat.testBit_or,Bool.or_eq_true] at hit ⊢
    exact hit.imp (hl.hit _) (hr.hit _)
  · intro full i
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp full
    simp only [SlotMask.merge,Nat.testBit_or,hl.exact a,hr.exact b,imp_self]

theorem Tracks.under (h : Tracks width f l) (d : Nat) :
    Tracks width (fun i => f (i+d)) (SlotMask.under d l) := by
  unfold SlotMask.under
  split
  next zero => subst d; exact h
  split
  next full =>
    refine ⟨lt_of_le_of_lt (Nat.shiftRight_le ..) h.fits,?_,?_⟩
    · simp [Nat.testBit_shiftRight,h.exact full,Nat.add_comm]
    · simp [Nat.testBit_shiftRight,h.exact full,Nat.add_comm]
  exact ⟨Nat.two_pow_pos _,by simp,by simp⟩

theorem singleton (width k : Nat) :
    Tracks width (fun i => decide (k = i)) (one width k) := by
  rw [one]
  split
  next low =>
    exact ⟨Nat.pow_lt_pow_right (by decide) low,by simp [Nat.testBit_two_pow],
      by simp [Nat.testBit_two_pow]⟩
  exact ⟨Nat.two_pow_pos _,by simp,by simp⟩

variable {H : Type}
mutual
def value (width : Nat) : Term H → Mask
  | .idx i => one width i
  | .node _ fields => children width fields

def children (width : Nat) : Fields H → Mask
  | .nil => empty
  | .cons d x xs => merge (under d (value width x)) (children width xs)
end

mutual
theorem tracks (width : Nat) : ∀ t : Term H, Tracks width (freeAt t) (value width t)
  | .idx k => singleton width k
  | .node _ fields => tracks_fields width fields

theorem tracks_fields (width : Nat) :
    ∀ fs : Fields H, Tracks width (fieldsFreeAt fs) (children width fs)
  | .nil => ⟨Nat.two_pow_pos _,by simp [children,empty],by simp [fieldsFreeAt]⟩
  | .cons d t rest => ((tracks width t).under d).merge (tracks_fields width rest)
end

theorem read_slot (width : Nat) (t : Term H) (i : Nat) (complete : (value width t).full) :
    (value width t).word.testBit i ↔ i ∈ SupportShape.support t := by
  rw [(tracks width t).exact complete,ContextRemoval.used]

/-- At the first position after the stored window a missing flag
can become a live low slot under one binder. -/
theorem hidden :
    let t : Term Unit := .node () (.cons 1 (.idx 63) .nil)
    (value 63 t).full = false ∧ (value 63 t).word.testBit 62 = false ∧
    freeAt t 62 = true := by decide +kernel

theorem misleading_zero :
    let x : Term Unit := .idx 0
    let y : Term Unit := .node () (.cons 1 (.idx 63) .nil)
    let pair := Term.node () (.cons 0 x (.cons 0 y .nil))
    (value 63 pair).full = false ∧ (value 63 pair).word.testBit 0 = true ∧
    (value 63 pair).word.testBit 62 = false ∧ freeAt pair 62 = true := by decide +kernel

end Mettapedia.Machines.Places.SlotMask
