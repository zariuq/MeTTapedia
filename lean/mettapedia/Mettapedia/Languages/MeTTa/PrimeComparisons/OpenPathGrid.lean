module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathCommunity

/-!
# How many states describe the crossed views of an open batch?

The row observer and the column observer report on the same set of
requests. Both may ask any of their grouped substitution questions,
but neither may cancel a request. The input need not be a rectangle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathGrid

open OpenPathWithdrawal OpenPathCommunity
open scoped Classical

variable {n : ℕ} {X Y : Type*} (place : Fin n ≃ X × Y)

def row (p : Fin n) := (place p).1

def col (p : Fin n) := (place p).2

def both (S T : Set (Fin n)) :=
  Equivalent (grouped (row place)) ∅ S T ∧ Equivalent (grouped (col place)) ∅ S T

variable {S T : Set (Fin n)}

theorem projections :
    both place S T ↔
      row place '' S = row place '' T ∧ col place '' S = col place '' T := by
  simp [both,summary_iff,summary,liveNames]

abbrev Used (A : Type*) := {s : Set A // s ≠ ∅}

abbrev Code (A B : Type*) := Option (Used A × Used B)

noncomputable def encode (S : Set (Fin n)) : Code X Y :=
  if empty : S = ∅ then none
  else some (⟨row place '' S,mt Set.image_eq_empty.mp empty⟩,
             ⟨col place '' S,mt Set.image_eq_empty.mp empty⟩)

def display : Code X Y → Set (Fin n)
  | none => ∅
  | some (r,c) => {p | row place p ∈ r.val ∧ col place p ∈ c.val}

theorem exact_iff : encode place S = encode place T ↔ both place S T := by
  rw [projections]
  by_cases a : S = ∅ <;> by_cases b : T = ∅ <;>
    simp [encode,a,b,Subtype.ext_iff,eq_comm (a := (∅ : Set X)),Set.image_eq_empty]

theorem roundtrip (m : Code X Y) : encode place (display place m) = m := by
  rcases m with _|⟨r,c⟩
  · simp [display,encode]
  let U := display place (some (r,c))
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr r.property
  obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr c.property
  have realize (i) (hi : i ∈ r.val) (j) (hj : j ∈ c.val) :
      place.symm (i,j) ∈ U := by
    change row place _ ∈ r.val ∧ col place _ ∈ c.val
    simpa [row,col] using And.intro hi hj
  have rEq : row place '' U = r.val := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact hp.1
    exact fun i hi => ⟨_,realize i hi y hy,by simp [row]⟩
  have cEq : col place '' U = c.val := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact hp.2
    exact fun j hj => ⟨_,realize x hx j hj,by simp [col]⟩
  have nonempty : U ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_,realize x hx y hy⟩
  change encode place U = _
  simp [encode,nonempty,rEq,cEq]

variable [Fintype X] [Fintype Y]

theorem used (A : Type*) [Fintype A] :
    Fintype.card (Used A) = 2 ^ Fintype.card A - 1 := by
  unfold Used
  rw [Fintype.card_subtype_compl (fun s : Set A => s = ∅),Fintype.card_set]
  congr 1

def count (r c : ℕ) := (2^r - 1) * (2^c - 1) + 1

theorem states (A B : Type*) [Fintype A] [Fintype B] :
    Fintype.card (Code A B) = count (Fintype.card A) (Fintype.card B) := by
  unfold Code
  rw [Fintype.card_option,Fintype.card_prod,used,used,count]

theorem minimum {B : Type*} [Fintype B] (record : Set (Fin n) → B)
    (ok : ∀ U V, record U = record V → both place U V) :
    count (Fintype.card X) (Fintype.card Y) ≤ Fintype.card B := by
  rw [← states]
  apply Fintype.card_le_of_injective (fun m => record (display place m))
  intro i j eq
  have same := (exact_iff place).mpr (ok _ _ eq)
  rwa [roundtrip,roundtrip] at same

theorem attained :
    ∃ record : Set (Fin n) → Fin (count (Fintype.card X) (Fintype.card Y)),
      ∀ U V, record U = record V ↔ both place U V := by
  let e := Fintype.equivFinOfCardEq (states X Y)
  exact ⟨fun S => e (encode place S),fun U V =>
    e.injective.eq_iff.trans (exact_iff place)⟩

theorem two_by_two : count 2 2 = 10 ∧ count 2 2 < 2 ^ (2*2) := by decide

theorem one_column (r : ℕ) : count r 1 = 2^r := by
  have pos : 0 < 2^r := by positivity
  simp only [count,pow_one,Nat.reduceSub,mul_one]
  omega

end Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathGrid
