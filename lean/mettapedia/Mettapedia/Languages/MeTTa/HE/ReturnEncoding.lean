module

public import Mettapedia.Languages.MeTTa.HE.ReturnDelivery
public import Mettapedia.Machines.ReferenceWidth

/-!
# Width and representation of HE return information

Ten positions are occupied. One intervening position distinguishes
argument shapes from returned alternatives. The literal flag format
and the minimum width of a dense encoding have different costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

namespace Mask

def tag : Mark → Nat
  | .absent => 0
  | .completed => 4
  | .raw => 8
  | .collected => 32
  | .stuck => 64
  | .literal => 256
  | .exact => 512

def flags (f : Flag → Bool) : Nat :=
  (f .scalar).toNat + 2 * (f .variableValue).toNat + 1024 * (f .emptyTuple).toNat

def write : Info → Nat
  | .unknown => 16
  | .cases f m => flags f ||| tag m

/-- Argument descriptors have bit seven set. -/
def argument (i : Fin 4) := 128 + i.val

theorem range (q : Info) : write q < 2048 ∧ (write q &&& 128) = 0 := by
  cases q with
  | unknown => decide
  | cases f m =>
    simp only [write,flags]
    cases f .scalar <;> cases f .variableValue <;> cases f .emptyTuple <;> cases m <;> decide

theorem distinct (q : Info) (i : Fin 4) : write q ≠ argument i := by
  have h : argument i &&& 128 = 128 := by revert i; decide
  intro eq
  have impossible := (range q).2
  rw [eq,h] at impossible
  contradiction

theorem high_bit :
    write (Info.flag .emptyTuple) = 1024 ∧
    write (Info.flag .emptyTuple) % 1024 = write ⊥ ∧
    Info.flag .emptyTuple ≠ ⊥ := by
  refine ⟨rfl,rfl,?_⟩
  intro eq
  have impossible : write (Info.flag .emptyTuple) = write ⊥ := congrArg _ eq
  change 1024 = 0 at impossible
  contradiction

def readFlag (w : Nat) : Flag → Bool
  | .scalar => w.testBit 0
  | .variableValue => w.testBit 1
  | .emptyTuple => w.testBit 10

def readTag (w : Nat) := w &&& 876

theorem read_after_write (f : Flag → Bool) (m : Mark) :
    (write (.cases f m) &&& 16) = 0 ∧
    readTag (write (.cases f m)) = tag m ∧ readFlag (write (.cases f m)) = f := by
  rw [funext_iff]
  simp only [write,flags,readFlag]
  generalize hs : f .scalar = s
  generalize hv : f .variableValue = v
  generalize he : f .emptyTuple = e
  have agree : ∀ i, f i = (match i with
      | .scalar => s | .variableValue => v | .emptyTuple => e) := by
    intro i; cases i <;> assumption
  simp only [agree]
  cases s <;> cases v <;> cases e <;> cases m <;>
    refine ⟨by decide,by decide,?_⟩ <;> intro i <;> cases i <;> decide

theorem injective : Function.Injective write := by
  intro x y eq
  cases x with
  | unknown =>
    cases y with
    | unknown => rfl
    | cases g n =>
      have bad := (read_after_write g n).1
      rw [← eq] at bad
      exact absurd bad (by decide)
  | cases f m =>
    obtain ⟨known,t,fs⟩ := read_after_write f m
    rw [eq] at known t fs
    cases y with
    | unknown => exact absurd known (by decide)
    | cases g n =>
      obtain ⟨_,u,gs⟩ := read_after_write g n
      have inj : Function.Injective tag := by intro a b; cases a <;> cases b <;> decide
      rw [← fs,gs,inj (t.symm.trans u)]

/-- Remove a redundant exact mark, then test for more than one
remaining marking. Zero is the neutral empty marking. -/
def normalize (x : Nat) : Option Nat :=
  let y := if x &&& 260 = 0 then x else x &&& 364
  if y &&& (y - 1) = 0 then some y else none

theorem markings (m n : Mark) :
    normalize (tag m ||| tag n) = (m.merge n).map tag := by
  cases m <;> cases n <;> decide

def join (x y : Nat) : Nat :=
  if x &&& 16 ≠ 0 ∨ y &&& 16 ≠ 0 then 16 else
  match normalize (readTag x ||| readTag y) with
  | some t => flags (readFlag x ⊔ readFlag y) ||| t
  | none => 16

theorem join_exact (x y : Info) : join (write x) (write y) = write (x ⊔ y) := by
  cases x with
  | unknown => rfl
  | cases f m =>
    cases y with
    | unknown =>
      obtain ⟨z,_,_⟩ := read_after_write f m
      rw [join,z,ite_eq_left (by right; decide)]
      rfl
    | cases g n =>
      obtain ⟨z,t,a⟩ := read_after_write f m
      obtain ⟨w,u,b⟩ := read_after_write g n
      rw [join,z,w,t,u,a,b,markings,ite_eq_right (by simp)]
      change _ = write (Info.combine _ _)
      cases eq : m.merge n <;> simp [Info.combine,eq,write]

open Mettapedia.Machines.SharedViewCost

theorem dense (n : Nat) :
    Fits Finset.univ write n ↔ 6 ≤ n := by
  rw [fits_iff,Finset.card_image_of_injective _ injective,Finset.card_univ,states]
  constructor
  · intro h
    by_contra insufficient
    have low : 2^n ≤ (2:Nat)^5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro h
    exact le_trans (show 57 ≤ (2:Nat)^6 by decide) (Nat.pow_le_pow_right (by decide) h)

end Mask

end Mettapedia.Languages.MeTTa.HE.Returns
